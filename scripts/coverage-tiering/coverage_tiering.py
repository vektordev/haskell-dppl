#!/usr/bin/env python3
"""Coverage-informed test tiering: which default-suite tests add cost but no coverage.

Offline tool, not part of ``stack test`` (docs-repo task
``coverage-informed-test-tiering``; docs/testing.md, "Coverage-informed
tiering"). It answers: if a unit of the default suite were moved to ``Slow``,
would the rest of the default suite still execute every piece of code it does?

Pipeline (each step is a subcommand; ``all`` runs them in order):

  build     Build both packages (library, exe, all three test suites) with HPC
            instrumentation into a separate stack work dir
            (``.stack-work-coverage``, in the root and in ``nest-ir/``), so the
            normal ``.stack-work`` is untouched.
  timings   Run the normal (uninstrumented) suite once with
            ``TASTY_HIDE_SUCCESSES=false NEST_FULL_TESTS=1`` and keep the log:
            the per-test times are the cost of each unit. ``--log FILE`` reuses
            an existing log of such a run instead. Run it on an idle machine.
  units     List the default tier of the three binaries (``-l``) and partition
            it into units: one per corpus program across every sweep its
            ``slow`` header would take it out of (in both frontend binaries),
            one per sweep that reads every program regardless, one per other
            test group (two levels deep), one per Corpus-binary property.
  run       Run the instrumented binary once per unit (``-p`` selecting exactly
            the unit's tests, ``NEST_FULL_TESTS=1``) with its own HPCTIXFILE,
            and record the unit's tick set (and which backends it ran).
            Child processes are covered too:
            ``haskell-dppl-exe`` (TestCLI) writes its own tix, and ``python3`` /
            the torch python run with pytrace.py's sitecustomize, which
            records the lines of
            pythonLib.py / pythonLibBatched.py executed. Julia is not covered
            (a shim only records that it ran).
            Resumable: units with a result are skipped unless ``--force``.
  analyze   Greedy weighted set cover over the units' tick sets (most new ticks
            per second of cost first, then a reverse-delete pass dropping cover
            units the rest already subsume). Units outside the cover are
            demotion candidates. Writes ``report.csv`` and ``report.md``.
  estimate  Optional: time the uninstrumented main binary with and without
            the candidates (``--top-cost N`` for the N most expensive), as a
            rough wall-time figure for whoever decides the moves.

With ``--slow`` (before the subcommand) ``timings`` and ``units`` also take
the Slow tier: each ``slow`` corpus program across the sweeps its header puts
it in, and each Slow-only group. ``analyze`` then reports what the Slow tier
executes that no default unit does, and the cheapest interpreter-only slow
units that would bring it into the default tier (promotion candidates). The
default analysis is unchanged by it.

Nothing is moved automatically: the report is for a human to decide from.

Usage (from anywhere; paths default to this checkout):

  scripts/coverage-tiering/coverage_tiering.py all -j 4
  scripts/coverage-tiering/coverage_tiering.py --slow all -j 3
  scripts/coverage-tiering/coverage_tiering.py run -j 4 --only 'corpus:dice'
  scripts/coverage-tiering/coverage_tiering.py analyze

Outputs land in ``.stack-work-coverage/tiering/`` (``--out`` to change).
A full run on a 4-core machine takes roughly an hour, most of it in ``run``.
"""

import argparse
import concurrent.futures as cf
import csv
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pytrace  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
WORK_DIR = ".stack-work-coverage"
MAIN_SUITE = "haskell-dppl-test"
CORPUS_SUITE = "haskell-dppl-test-corpus"
IR_SUITE = "nest-ir-test"
SUITES = (MAIN_SUITE, CORPUS_SUITE, IR_SUITE)
# The IR suite lives in the nest-ir package and runs from its directory (where
# the runtimes are), the frontend suites from the repository root.
SUITE_DIR = {MAIN_SUITE: "", CORPUS_SUITE: "", IR_SUITE: "nest-ir"}
EXE = "haskell-dppl-exe"
# The per-test recorder's own module: its ticks are the measurement's, not the suite's.
SELF = "CoverageAttribution"
TIER_ENV = ("NEST_SLOW_TESTS", "NEST_ASPIRATIONAL_TESTS", "NEST_SUPERSLOW_TESTS")
# A whole-corpus sweep is a test group with at least this many children named
# after corpus programs. Smaller per-program groups (BranchCountBackends' five
# hand-picked programs, say) are ordinary groups: a `.tst` slow header would
# not remove a program from them.
SWEEP_MIN_PROGRAMS = 10
# Units whose cost is below this are costed at it, so a free unit still has a
# finite coverage-per-second ratio.
MIN_COST = 0.005


def log(msg):
    print(msg, file=sys.stderr, flush=True)


# --------------------------------------------------------------------------
# build


def stack(args, repo, **kw):
    return subprocess.run(["stack"] + args, cwd=repo, **kw)


def cmd_build(a):
    r = stack(["--work-dir", WORK_DIR, "build", "--coverage", "--test", "--no-run-tests"], a.repo)
    if r.returncode != 0:
        sys.exit("coverage build failed")


def dist_dir(repo, work_dir=None, sub=""):
    d = os.path.join(repo, sub)
    args = (["--work-dir", work_dir] if work_dir else []) + ["path", "--dist-dir"]
    out = stack(args, d, capture_output=True, text=True, check=True).stdout.strip()
    return os.path.join(d, out)


def binary(repo, name, work_dir=WORK_DIR):
    p = os.path.join(dist_dir(repo, work_dir, SUITE_DIR.get(name, "")), "build", name, name)
    if not os.path.exists(p):
        sys.exit("missing %s (run the build step)" % p)
    return p


# --------------------------------------------------------------------------
# timings


LEAF = re.compile(r"^( *)(.*?):\s+(OK|FAIL)\b(?: \((\d+\.\d+)s\))?")
SPLIT_LEAF = re.compile(r"^( *)(.*?):\s{2,}\S")
STATUS = re.compile(r"^(OK|FAIL)\b(?: \((\d+\.\d+)s\))?")


PKG_PREFIX = re.compile(r"^([A-Za-z0-9-]+) *> ?")


def parse_timings(path, known):
    """Per-test seconds from a TASTY_HIDE_SUCCESSES=false ``stack test`` log.

    With more than one package, stack prefixes each line with ``<package>> ``
    and may interleave the packages' output, so each package's lines are
    parsed as a stream of their own.
    """
    streams = defaultdict(list)
    for raw in open(path, errors="replace"):
        m = PKG_PREFIX.match(raw)
        streams[m.group(1) if m else ""].append(raw[m.end():] if m else raw)
    times = {}
    for lines in streams.values():
        for t, v in parse_tree(lines, known).items():
            times[t] = times.get(t, 0.0) + v
    return times


def parse_tree(lines, known):
    """Per-test seconds from one test binary's TASTY_HIDE_SUCCESSES=false output.

    The log is an indented tree (two spaces per level). Group lines carry no
    status; leaf lines end in OK/FAIL and an optional time (tasty omits times
    below 0.01 s, taken as 0). Lines that are neither (QuickCheck output,
    stderr from tests) are skipped: a candidate group line is only pushed if
    some listed test starts with the name it would give.
    """
    # Every cut at a dot, since group names may contain dots themselves.
    prefixes = set()
    for t in known:
        prefixes.update(t[:i] for i, ch in enumerate(t) if ch == ".")
    times = {}
    stack_ = []  # (indent, name)
    pending = None  # a leaf whose status a test's stderr pushed onto the next line
    for raw in lines:
        line = raw.rstrip("\n")
        if not line.strip():
            continue
        if pending:
            m = STATUS.match(line)
            if m:
                times[pending] = times.get(pending, 0.0) + float(m.group(2) or 0.0)
                pending = None
                continue
        pending = None
        indent = len(line) - len(line.lstrip(" "))
        m = SPLIT_LEAF.match(line)
        if m and not LEAF.match(line):
            full = ".".join([n for i, n in stack_ if i < indent] + [m.group(2)])
            if full in known:
                pending = full
                continue
        m = LEAF.match(line)
        if m:
            # Only a known name moves the stack: a test name with a newline in
            # it ends in a "leaf" line at column 0 that must not empty it.
            kept = [(i, n) for i, n in stack_ if i < indent]
            full = ".".join([n for _, n in kept] + [m.group(2)])
            if full in known:
                stack_ = kept
                times[full] = times.get(full, 0.0) + float(m.group(4) or 0.0)
            continue
        if indent % 2:
            continue
        name = line.strip()
        cand = [n for i, n in stack_ if i < indent]
        full = ".".join(cand + [name])
        if full in prefixes:
            while stack_ and stack_[-1][0] >= indent:
                stack_.pop()
            stack_.append((indent, name))
    return times


def cmd_timings(a):
    os.makedirs(a.out, exist_ok=True)
    runs = [("timings.log", a.log, False)]
    if a.slow:
        runs.append(("timings-slow.log", a.slow_log, True))
    for name, reuse, slow in runs:
        dest = os.path.join(a.out, name)
        if reuse:
            shutil.copyfile(reuse, dest)
            continue
        stack(["build", "--test", "--no-run-tests"], a.repo, check=True)
        env = dict(os.environ, TASTY_HIDE_SUCCESSES="false", NEST_FULL_TESTS="1")
        for v in TIER_ENV:
            env.pop(v, None)
        if slow:
            env["NEST_SLOW_TESTS"] = "1"
        t0 = time.time()
        with open(dest, "w") as f:
            r = stack(["test"], a.repo, env=env, stdout=f, stderr=subprocess.STDOUT)
        log("timing run (%s): exit %d, %.0f s wall" % (name, r.returncode, time.time() - t0))
        if r.returncode != 0:
            sys.exit("the timing run was not green; costs from a red run are not trusted")


# --------------------------------------------------------------------------
# units


def list_tests(repo, suite, out_dir, slow=False):
    env = dict(os.environ)
    for v in TIER_ENV:
        env.pop(v, None)
    if slow:
        env["NEST_SLOW_TESTS"] = "1"
    # The instrumented binary writes a tix file even for -l; keep it out of the checkout.
    tix = os.path.join(out_dir, "list-%s.tix" % suite)
    env["HPCTIXFILE"] = tix
    out = subprocess.run([binary(repo, suite), "-l"], cwd=os.path.join(repo, SUITE_DIR[suite]),
                         env=env, capture_output=True, text=True, check=True).stdout
    if os.path.exists(tix):
        os.remove(tix)
    # A test name with a newline in it lists as two lines; the second is no
    # test path (it does not start with the root group) and is dropped.
    lines = [l for l in out.splitlines() if l.strip()]
    root = lines[0].split(".")[0] + "." if lines else ""
    return [l for l in lines if l.startswith(root)]


def corpus_programs(repo):
    """{program name: carries the `slow` header}."""
    progs = {}
    for root, _, files in os.walk(os.path.join(repo, "test", "cases")):
        for f in files:
            if f.endswith(".ppl"):
                tst = os.path.join(root, f[:-4] + ".tst")
                slow = os.path.exists(tst) and any(
                    re.match(r"slow\b", l) for l in open(tst, errors="replace"))
                progs[f[:-4]] = slow
    return progs


def partition(listing, progs):
    """Map each listed test to its unit.

    ``listing`` is [(suite, test, tier)], tier "default" or "slow" (a test only
    the Slow tier lists). A corpus program's unit holds the tests a `.tst` slow
    header moves: its tests in the header-controlled sweeps of its own tier. A
    sweep is header-controlled when at least SWEEP_MIN_PROGRAMS of its children
    are corpus programs and they are all `slow` or all not (SkipSlow/OnlySlow);
    a sweep mixing both reads the slow programs regardless (IgnoreSlow), so its
    tests are one unit for the sweep. Everything else is a group two levels
    deep (one unit per Corpus-binary property).
    """
    per_prefix = defaultdict(set)
    hits = {}
    for suite, t, tier in listing:
        c = t.split(".")
        for i in range(2, len(c)):
            if c[i] in progs:
                prefix = ".".join(c[:i])
                per_prefix[(prefix, tier)].add(c[i])
                hits[(suite, t)] = (prefix, c[i])
                break
    sweeps = set()
    for key, s in per_prefix.items():
        kinds = {progs[n] for n in s}
        if len(s) >= SWEEP_MIN_PROGRAMS and len(kinds) == 1:
            sweeps.add(key)
    units = {}

    def add(name, tier, suite, t):
        u = units.setdefault(name, {"tier": tier, "parts": defaultdict(list)})
        u["parts"][suite].append(t)

    for suite, t, tier in listing:
        h = hits.get((suite, t))
        if h and (h[0], tier) in sweeps and (tier == "slow") == progs[h[1]]:
            add("corpus:" + h[1], tier, suite, t)
            continue
        c = t.split(".")
        kind = "group:" if tier == "default" else "sgroup:"
        if h:
            # A sweep the header does not control: one unit for the sweep.
            add(kind + h[0], tier, suite, t)
        elif suite == CORPUS_SUITE and tier == "default":
            add("corpusbin:" + t, tier, suite, t)
        else:
            add(kind + ".".join(c[:3] if len(c) >= 4 else c[:2]), tier, suite, t)
    return units, sorted("%s [%s]" % k for k in sweeps)


def cmd_units(a):
    progs = corpus_programs(a.repo)
    listing = []
    lists = {}
    for suite in SUITES:
        d = list_tests(a.repo, suite, a.out)
        lists[suite] = d
        listing += [(suite, t, "default") for t in d]
        if a.slow:
            seen = set(d)
            s = list_tests(a.repo, suite, a.out, slow=True)
            lists[suite + "/slow"] = s
            listing += [(suite, t, "slow") for t in s if t not in seen]
    units, sweeps = partition(listing, progs)
    times = {}
    for name, tier in (("timings.log", "default"), ("timings-slow.log", "slow")):
        tl = os.path.join(a.out, name)
        if os.path.exists(tl):
            known = {t for _, t, ti in listing if ti == tier}
            for t, v in parse_timings(tl, known).items():
                times[(tier, t)] = v
    if times:
        missing = [t for _, t, ti in listing if (ti, t) not in times]
        if missing:
            log("%d listed tests have no time in the timing logs (costed 0), e.g. %s"
                % (len(missing), missing[:3]))
    doc = {"sweeps": sweeps, "units": {}}
    for n, u in sorted(units.items()):
        doc["units"][n] = {
            "tier": u["tier"],
            "parts": dict(u["parts"]),
            "cost": round(sum(times.get((u["tier"], t), 0.0)
                              for ts in u["parts"].values() for t in ts), 3),
        }
    json.dump(doc, open(os.path.join(a.out, "units.json"), "w"), indent=1)
    kinds = Counter((u["tier"], n.split(":")[0]) for n, u in units.items())
    log("%d units (%s) over %s; %d sweeps recognised"
        % (len(units), ", ".join("%d %s %s" % (c, ti, k) for (ti, k), c in sorted(kinds.items())),
           ", ".join("%d %s" % (len(v), k) for k, v in lists.items()), len(sweeps)))


def unit_tests(u):
    return [t for ts in u["parts"].values() for t in ts]


# --------------------------------------------------------------------------
# run


TIXMOD = re.compile(r'TixModule "([^"]*)" (\d+) (\d+) \[([^\]]*)\]')


def read_tix(path, into):
    """OR one tix file's hit ticks into ``into``: {module#hash: bitmask int}."""
    text = open(path).read()
    for name, h, n, counts in TIXMOD.findall(text):
        key = "%s#%s/%s" % (name, h, n)
        mask = 0
        for i, c in enumerate(counts.split(",")):
            if c and c != "0":
                mask |= 1 << i
        into[key] = into.get(key, 0) | mask


def read_py(path, into):
    for line in open(path):
        f, ln = line.strip().rsplit(":", 1)
        key = "py:" + f
        into[key] = into.get(key, 0) | (1 << int(ln))


def awk_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def write_shims(shim_dir, real_exe):
    os.makedirs(shim_dir, exist_ok=True)
    real_py = shutil.which("python3")
    torch_py = os.environ.get("NEST_TORCH_PYTHON") or os.path.expanduser(
        "~/.local/share/nest/torchvenv/bin/python")
    # pytrace.py's sitecustomize: the interpreter runs with its own arguments.
    site = os.path.join(shim_dir, "pysite")
    pytrace.write_sitecustomize(site)
    pypath = 'PYTHONPATH="%s${PYTHONPATH:+:$PYTHONPATH}"; export PYTHONPATH' % site
    shims = {
        # The exe is instrumented too: give each invocation its own tix file
        # (it would otherwise read the parent's, whose Main differs).
        EXE: '#!/bin/sh\nHPCTIXFILE="$NEST_COV_DIR/exe-$$.tix" exec %s "$@"\n' % real_exe,
        "python3": '#!/bin/sh\n: > "$NEST_COV_DIR/ran-python"\n%s\nexec %s "$@"\n'
                   % (pypath, real_py),
    }
    if os.path.exists(torch_py):
        shims["torch-python"] = ('#!/bin/sh\n: > "$NEST_COV_DIR/ran-torch"\n%s\nexec %s "$@"\n'
                                 % (pypath, torch_py))
    real_julia = shutil.which("julia")
    if real_julia:
        # Julia's runtime is not covered; the shim only records that a unit ran it.
        shims["julia"] = '#!/bin/sh\n: > "$NEST_COV_DIR/ran-julia"\nexec %s "$@"\n' % real_julia
    for n, body in shims.items():
        p = os.path.join(shim_dir, n)
        open(p, "w").write(body)
        os.chmod(p, 0o755)
    return os.path.join(shim_dir, "torch-python") if "torch-python" in shims else None


def worker_dir(repo, base, k):
    """A cwd per worker: symlinks to the checkout plus a private .stack-work,
    so concurrent runs don't share the impact-analysis manifest."""
    d = os.path.join(base, "w%d" % k)
    if not os.path.isdir(d):
        os.makedirs(os.path.join(d, ".stack-work"))
        for e in os.listdir(repo):
            if e.startswith(".stack-work") or e == ".git":
                continue
            if e == SUITE_DIR[IR_SUITE]:
                # The IR suite's manifests live in nest-ir/.stack-work: private too.
                sub = os.path.join(d, e)
                os.makedirs(os.path.join(sub, ".stack-work"))
                for f in os.listdir(os.path.join(repo, e)):
                    if not f.startswith(".stack-work"):
                        os.symlink(os.path.join(repo, e, f), os.path.join(sub, f))
                continue
            os.symlink(os.path.join(repo, e), os.path.join(d, e))
    return d


def safe_name(n):
    return re.sub(r"[^A-Za-z0-9_.-]", "_", n)


def base_env(a, cov, slow):
    env = dict(os.environ)
    for v in TIER_ENV + ("NEST_SKIP_TORCH", "NEST_SKIP_JULIA", "NEST_COV_PER_TEST", "NEST_COV_ONLY"):
        env.pop(v, None)
    if slow:
        env["NEST_SLOW_TESTS"] = "1"
    env.update(NEST_COV_DIR=cov, NEST_FULL_TESTS="1", TASTY_HIDE_SUCCESSES="true",
               PATH=a.shim_dir + os.pathsep + env["PATH"])
    if a.torch_shim:
        env["NEST_TORCH_PYTHON"] = a.torch_shim
    return env


def run_capped(args, cwd, env, timeout):
    """Run a test binary; past ``timeout`` send it one SIGINT, which the GHC
    RTS turns into an exception, so the process exits normally and still
    writes its tix (a kill would lose them). Returns (exit code, output)."""
    with subprocess.Popen(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True) as p:
        try:
            out, _ = p.communicate(timeout=timeout)
            return p.returncode, out
        except subprocess.TimeoutExpired:
            p.send_signal(signal.SIGINT)
            try:
                out, _ = p.communicate(timeout=120)
            except subprocess.TimeoutExpired:
                p.kill()
                out, _ = p.communicate()
            return "timeout", out or ""


SUMMARY = re.compile(r"All (\d+) tests passed|(\d+) out of (\d+) tests failed")


def read_side_files(d, ticks, markers):
    """OR the tix/pytrace files in ``d`` into ``ticks``; collect backend markers."""
    for f in os.listdir(d):
        p = os.path.join(d, f)
        if f.endswith(".tix"):
            read_tix(p, ticks)
        elif re.match(r"(\d+-)?py-", f):
            read_py(p, ticks)
        elif re.match(r"(\d+-)?ran-", f):
            markers.add(f.split("ran-", 1)[1])
        elif f == "hs.txt":
            for line in open(p):
                parts = line.split()
                if len(parts) == 4:
                    key = "%s#%s/%s" % (parts[0], parts[1], parts[2])
                    mask = 0
                    for i in parts[3].split(","):
                        mask |= 1 << int(i)
                    ticks[key] = ticks.get(key, 0) | mask


def run_part(a, name, suite, tests, slow, slot):
    """One unit's tests in one binary, in a process of their own."""
    cov = os.path.join(a.out, "tmp", "%s--%s" % (safe_name(name), suite))
    shutil.rmtree(cov, ignore_errors=True)
    os.makedirs(cov)
    env = base_env(a, cov, slow)
    env["HPCTIXFILE"] = os.path.join(cov, "%s.tix" % suite)
    pattern = " || ".join("$0 == " + awk_str(t) for t in tests)
    root = worker_dir(a.repo, os.path.join(a.out, "workers"), slot)
    t0 = time.time()
    code, out = run_capped([a.bins[suite], "-p", pattern, "+RTS", "-N%d" % a.cores, "-RTS"],
                           os.path.join(root, SUITE_DIR[suite]), env, a.timeout)
    ticks, markers = {}, set()
    read_side_files(cov, ticks, markers)
    m = SUMMARY.search(out)
    res = {"exit": code, "wall": round(time.time() - t0, 2),
           "summary": m.group(0) if m else "no summary (%s)" % suite,
           "backends": sorted(markers), "tail": out[-50000:] if code != 0 else "",
           "ticks": {k: format(v, "x") for k, v in ticks.items() if v}}
    json.dump(res, open(os.path.join(a.out, "parts", "%s--%s.json" % (safe_name(name), suite)), "w"))
    shutil.rmtree(cov, ignore_errors=True)
    return res


def run_shard(a, k, tests, slow, slot, tag):
    """Main-binary tests of many units in one process, ticks recorded per test
    (test/CoverageAttribution.hs): the binary's tree build costs too much to
    pay once per unit."""
    d = os.path.join(a.out, "pertest", "%s-%d" % (tag, k))
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    cov = os.path.join(d, "side")
    os.makedirs(cov)
    only = os.path.join(d, "only.txt")
    open(only, "w").write("\n".join(tests) + "\n")
    env = base_env(a, cov, slow)
    env.update(NEST_COV_PER_TEST=os.path.join(d, "tests"), NEST_COV_ONLY=only,
               HPCTIXFILE=os.path.join(d, "rest.tix"))
    root = worker_dir(a.repo, os.path.join(a.out, "workers"), slot)
    t0 = time.time()
    code, out = run_capped([a.bins[MAIN_SUITE], "-j", "1", "+RTS", "-N%d" % a.cores, "-RTS"],
                           root, env, a.shard_timeout)
    open(os.path.join(d, "output.txt"), "w").write(out)
    index = {}
    tdir = os.path.join(d, "tests")
    if os.path.isdir(tdir):
        for e in os.listdir(tdir):
            nf = os.path.join(tdir, e, "name")
            if e.startswith("test-") and os.path.exists(nf):
                index[open(nf).read()] = os.path.join(tdir, e)
    m = SUMMARY.search(out)
    res = {"exit": code, "wall": round(time.time() - t0, 2), "dir": d,
           "summary": m.group(0) if m else "no summary",
           "failed": sorted(set(re.findall(r"^\s*(.*?):\s+FAIL", out, re.M))),
           "tests": tests, "index": index}
    json.dump(res, open(os.path.join(a.out, "pertest", "%s-%d.json" % (tag, k)), "w"))
    return res


FAIL_LEAF = re.compile(r"^(\s*)(.*?):\s+FAIL\b")


def failures(out):
    """{failing test's leaf name: its message} from a tasty console log."""
    fails, cur, ind = {}, None, 0
    for line in out.splitlines():
        m = FAIL_LEAF.match(line)
        if m:
            cur, ind = m.group(2), len(m.group(1))
            fails[cur] = ""
            continue
        if cur is not None:
            if line.strip() and len(line) - len(line.lstrip(" ")) <= ind:
                cur = None
            else:
                fails[cur] += line.strip() + "\n"
    return fails


def benign(message):
    """A failure the instrumentation causes after the work is done: HPC's
    counters make code allocate more, so an allocation figure checked
    against the compile-cost ledger fails once the computation it measured
    has run (its ticks are whole). A cap that stopped a computation early is
    not benign: its ticks are cut short."""
    return "ledger" in message and "cap" not in message


def merge_unit(a, name, unit, shard_of):
    """A unit's result from its main-binary tests' records and its other parts."""
    ticks, markers = {}, set()
    codes, summaries, tails, wall = [], [], [], 0.0
    kinds = []  # "benign" / "truncating" per failing part
    main = unit["parts"].get(MAIN_SUITE, [])
    if main:
        recs = {}
        for t in main:
            sh = shard_of.get(t)
            if sh is None:
                return None
            recs.setdefault(id(sh), sh)
            d = sh["index"].get(t)
            if d:
                read_side_files(d, ticks, markers)
                tf = os.path.join(d, "time")
                if os.path.exists(tf):
                    wall += float(open(tf).read())
        fails = {}
        for sh in recs.values():
            if "fails" not in sh:
                sh["fails"] = failures(open(os.path.join(sh["dir"], "output.txt")).read())
            fails.update(sh["fails"])
        bad = [t for t in main if any(t == f or t.endswith("." + f) for f in fails)]
        msgs = [fails[f] for t in bad for f in fails if t == f or t.endswith("." + f)]
        if bad:
            kinds.append("benign" if all(benign(m_) for m_ in msgs) else "truncating")
        missing = [t for t in main if t not in shard_of[t]["index"]]
        # A shard that ended abnormally cuts short only the tests it did not record.
        code = next((sh["exit"] for sh in recs.values() if sh["exit"] not in (0, 1)), 0) \
            if missing else 0
        if bad:
            code = 1
        codes.append(code)
        summaries.append("%d main tests%s%s" % (len(main), ", %d named like a failing test"
                                                % len(bad) if bad else "",
                                                ", %d not recorded" % len(missing) if missing else ""))
        if bad:
            tails.append("failed: " + "; ".join(bad))
    for suite in sorted(unit["parts"]):
        if suite == MAIN_SUITE:
            continue
        p = os.path.join(a.out, "parts", "%s--%s.json" % (safe_name(name), suite))
        if not os.path.exists(p):
            return None
        r = json.load(open(p))
        for k, v in r["ticks"].items():
            ticks[k] = ticks.get(k, 0) | int(v, 16)
        markers.update(r["backends"])
        codes.append(r["exit"])
        summaries.append(r["summary"])
        wall += r["wall"]
        if r["tail"]:
            tails.append(r["tail"])
        if r["exit"] != 0:
            fm = list(failures(r["tail"]).values())
            kinds.append("benign" if r["exit"] == 1 and fm and all(benign(m_) for m_ in fm)
                         else "truncating")
    result = {
        "unit": name, "exit": next((c for c in codes if c != 0), 0), "wall": round(wall, 2),
        "summary": "; ".join(summaries), "backends": sorted(markers),
        "failure": ("truncating" if "truncating" in kinds else "benign") if kinds else "",
        "unrecorded": len(missing) if main else 0,
        "tail": "\n".join(tails),
        "ticks": {k: format(v, "x") for k, v in ticks.items() if v},
    }
    json.dump(result, open(os.path.join(a.out, "ticks", safe_name(name) + ".json"), "w"))
    return result


def cmd_run(a):
    units = json.load(open(os.path.join(a.out, "units.json")))["units"]
    for sub in ("ticks", "parts", "pertest"):
        os.makedirs(os.path.join(a.out, sub), exist_ok=True)
    a.bins = {s: binary(a.repo, s) for s in SUITES}
    a.shim_dir = os.path.join(a.out, "shims")
    a.torch_shim = write_shims(a.shim_dir, binary(a.repo, EXE))
    todo = []
    for n, u in units.items():
        if a.only and not re.search(a.only, n):
            continue
        if not a.force and os.path.exists(os.path.join(a.out, "ticks", safe_name(n) + ".json")):
            continue
        todo.append(n)
    tag = time.strftime("%Y%m%d-%H%M%S")
    jobs = []  # (sort key, kind, args)
    # Main-binary tests: per tier, units balanced over shards by cost.
    for tier_ in ("default", "slow"):
        mine = [n for n in todo if units[n].get("tier", "default") == tier_
                and units[n]["parts"].get(MAIN_SUITE)]
        if not mine:
            continue
        k = max(1, min(a.shards, len(mine)))
        load = [0.0] * k
        lists = [[] for _ in range(k)]
        for n in sorted(mine, key=lambda n: -units[n]["cost"]):
            i = load.index(min(load))
            load[i] += max(units[n]["cost"], MIN_COST)
            lists[i] += units[n]["parts"][MAIN_SUITE]
        for i, ts in enumerate(lists):
            jobs.append((-1e9 - load[i], "shard", ("%s-%s" % (tag, tier_), i, ts, tier_ == "slow")))
    for n in todo:
        for suite, ts in units[n]["parts"].items():
            if suite == MAIN_SUITE:
                continue
            if not a.force and os.path.exists(
                    os.path.join(a.out, "parts", "%s--%s.json" % (safe_name(n), suite))):
                continue
            jobs.append((-units[n]["cost"], "part",
                         (n, suite, ts, units[n].get("tier") == "slow")))
    # Shards first (they are the long pole), then the parts, longest first.
    jobs.sort(key=lambda j: j[0])
    log("%d units to run: %d main-binary shards, %d per-unit processes, %d workers"
        % (len(todo), sum(1 for j in jobs if j[1] == "shard"),
           sum(1 for j in jobs if j[1] == "part"), a.jobs))
    slots = list(range(a.jobs))
    done = 0
    t0 = time.time()
    shard_results = []

    def work(job, slot):
        kind, args = job[1], job[2]
        if kind == "shard":
            tag_, i, ts, slow = args
            return kind, "shard %s/%d (%d tests)" % (tag_, i, len(ts)), run_shard(a, i, ts, slow, slot, tag_)
        n, suite, ts, slow = args
        return kind, "%s [%s]" % (n, suite), run_part(a, n, suite, ts, slow, slot)

    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = {}
        pending = list(jobs)

        def submit():
            slot = slots.pop()
            futs[ex.submit(work, pending.pop(0), slot)] = slot

        while pending and slots:
            submit()
        while futs:
            for f in cf.as_completed(list(futs)):
                slots.append(futs.pop(f))
                kind, label, res = f.result()
                if kind == "shard":
                    shard_results.append(res)
                done += 1
                flag = "" if res["exit"] == 0 else "  [exit %s]" % res["exit"]
                log("[%d/%d %4.0fs] %s: %.1fs %s%s" % (done, len(jobs), time.time() - t0,
                                                     label, res["wall"], res["summary"], flag))
                if pending:
                    submit()
                break
    merge_all(a, units, todo)


def merge_all(a, units, names):
    # Every shard record on disk, newest last, so a resumed run finds older ones.
    shard_of = {}
    for f in sorted(os.listdir(os.path.join(a.out, "pertest"))):
        if f.endswith(".json"):
            sh = json.load(open(os.path.join(a.out, "pertest", f)))
            sh.setdefault("dir", os.path.join(a.out, "pertest", f[:-5]))
            for t in sh["tests"]:
                shard_of[t] = sh
    merged = sum(1 for n in names if merge_unit(a, n, units[n], shard_of) is not None)
    log("%d of %d units merged into ticks/" % (merged, len(names)))


def cmd_merge(a):
    """Rebuild every unit's result from the shard records and the parts."""
    units = json.load(open(os.path.join(a.out, "units.json")))["units"]
    merge_all(a, units, list(units))


# --------------------------------------------------------------------------
# analyze


def load_results(out, units):
    res = {}
    for n in units:
        safe = re.sub(r"[^A-Za-z0-9_.-]", "_", n)
        p = os.path.join(out, "ticks", safe + ".json")
        if os.path.exists(p):
            res[n] = json.load(open(p))
    return res


def to_bitsets(results):
    """Give every (module, tick) one bit position; each unit becomes one int."""
    width = {}
    for r in results.values():
        for k, v in r["ticks"].items():
            if k.startswith(SELF + "#"):
                continue
            width[k] = max(width.get(k, 0), int(v, 16).bit_length())
    offsets, pos = {}, 0
    for k in sorted(width):
        offsets[k] = pos
        pos += width[k]
    sets = {}
    for n, r in results.items():
        s = 0
        for k, v in r["ticks"].items():
            if k in offsets:
                s |= int(v, 16) << offsets[k]
        sets[n] = s
    return sets, offsets, width


def greedy_cover(sets, cost, universe, fixed):
    covered = 0
    chosen = []
    for n in fixed:
        covered |= sets[n]
        chosen.append(n)
    rest = [n for n in sets if n not in fixed]
    while covered != universe:
        best, best_ratio = None, -1.0
        for n in rest:
            gain = (sets[n] & ~covered).bit_count()
            if gain and gain / cost[n] > best_ratio:
                best, best_ratio = n, gain / cost[n]
        chosen.append(best)
        covered |= sets[best]
        rest.remove(best)
    # Reverse delete: drop the most expensive cover units the others subsume.
    for n in sorted([c for c in chosen if c not in fixed], key=lambda c: -cost[c]):
        others = 0
        for m in chosen:
            if m != n:
                others |= sets[m]
        if others == universe:
            chosen.remove(n)
    return chosen


def subsumers(target, cover, sets, limit=4):
    """A few cover units that together cover ``target``'s ticks, greedily."""
    need, picks = target, []
    while need and len(picks) < limit:
        best = max(cover, key=lambda m: (sets[m] & need).bit_count())
        got = (sets[best] & need).bit_count()
        if not got:
            break
        picks.append((best, got))
        need &= ~sets[best]
    return picks


def cmd_analyze(a):
    doc = json.load(open(os.path.join(a.out, "units.json")))
    units = doc["units"]
    results = load_results(a.out, units)
    missing = sorted(set(units) - set(results))
    failed = sorted(n for n, r in results.items() if r["exit"] != 0)
    usable = {n: r for n, r in results.items() if r["ticks"]}
    all_sets, offsets, width = to_bitsets(usable)
    tier = {n: units[n].get("tier", "default") for n in units}
    sets = {n: v for n, v in all_sets.items() if tier[n] == "default"}
    slow_sets = {n: v for n, v in all_sets.items() if tier[n] == "slow"}
    # A unit with no timing-log cost (the Slow tier, without `timings --slow`)
    # is costed at its instrumented run time, a proxy that only ranks the
    # promotion candidates.
    proxy = {n for n in all_sets if not units[n]["cost"] and tier[n] == "slow"}
    cost = {n: max(results[n]["wall"] if n in proxy else units[n]["cost"], MIN_COST)
            for n in all_sets}
    backends = {n: results[n].get("backends", []) for n in results}
    universe = 0
    for s in sets.values():
        universe |= s
    # Julia's runtime is invisible here, so a unit that runs Julia is never a
    # candidate; it seeds the cover instead.
    # Nor is a unit whose run failed in a way that may have cut its ticks short.
    truncated = {n for n in results if results[n].get("failure") == "truncating"
                 or results[n].get("unrecorded")
                 or (results[n]["exit"] != 0 and "failure" not in results[n])}
    fixed = sorted(n for n in sets
                   if "julia" in backends[n] or any(".Julia" in t for t in unit_tests(units[n]))
                   or n in truncated)
    cover = greedy_cover(sets, cost, universe, fixed)
    cover_set = set(cover)
    cand = sorted((n for n in sets if n not in cover_set), key=lambda n: -cost[n])

    # Ticks only one unit has: what demoting it would lose outright.
    once = multi = 0
    for s_ in sets.values():
        multi |= once & s_
        once = (once | s_) & ~multi
    unique = {n: (s_ & once).bit_count() for n, s_ in sets.items()}

    # The Corpus-binary properties draw their programs at random, so ticks
    # only they cover are covered by chance on any one run.
    steady = 0
    for n in cover:
        if not n.startswith("corpusbin:"):
            steady |= sets[n]
    by_chance = {n: (sets[n] & ~steady).bit_count() for n in cand}

    total_cost = sum(units[n]["cost"] for n in units if tier[n] == "default")
    # Known-issues pins guard a failure or a cost coming back, which ticks do
    # not see: flagged, not excluded.
    pins = set()
    for root, _, files in os.walk(os.path.join(a.repo, "test", "cases", "known-issues")):
        pins.update("corpus:" + f[:-4] for f in files if f.endswith(".ppl"))
    cand_cost = sum(units[n]["cost"] for n in cand)
    py_cov = sum((universe >> offsets[k] & ((1 << width[k]) - 1)).bit_count()
                 for k in width if k.startswith("py:"))
    py_mask = 0
    for k in width:
        if k.startswith("py:"):
            py_mask |= ((1 << width[k]) - 1) << offsets[k]

    # The Slow tier (units from `units --slow`): what it executes that the
    # default tier does not, and the cheapest interpreter-only slow units that
    # would bring those ticks into the default tier (promotion candidates).
    # Units that run a backend are not eligible: the default tier runs none
    # but the interpreter (docs/testing.md). Python lines are left out of the
    # promotion universe for the same reason.
    # Only the compiler's and the IR's own code counts here (the library
    # modules, package-qualified in the tix): a slow-only sweep's harness code
    # is executed by that sweep alone, so promoting a test to cover its own
    # harness would be circular. The harness's blind ticks are counted apart.
    lib_mask = harness_mask = 0
    for k in width:
        m = ((1 << width[k]) - 1) << offsets[k]
        if k.startswith("py:"):
            continue
        if "/" in k.split("#")[0] and "-testkit/" not in k:
            lib_mask |= m
        else:
            harness_mask |= m
    slow_union = 0
    for v in slow_sets.values():
        slow_union |= v
    blind_all = slow_union & ~universe & ~py_mask
    blind = blind_all & lib_mask
    slow_only = {n: (v & blind).bit_count() for n, v in slow_sets.items()}
    eligible = {n: v & blind for n, v in slow_sets.items()
                if not backends.get(n) and v & blind}
    reach = 0
    for v in eligible.values():
        reach |= v
    promote = greedy_cover(eligible, cost, reach, []) if eligible else []
    promote_set = set(promote)

    with open(os.path.join(a.out, "report.csv"), "w") as f:
        # cost_s: summed test time from the timing log; for a unit without one (a
        # Slow unit, without `timings --slow`), its instrumented run time.
        f.write("unit,tier,kind,tests,cost_s,in_cover,ticks,unique_ticks,random_only_ticks,"
                "slow_only_ticks,backends,known_issue,run_exit,subsumed_by\n")
        for n in sorted(units, key=lambda n: (tier[n] != "default", -units[n]["cost"])):
            u = units[n]
            s = all_sets.get(n, 0)
            sub = ""
            if n in sets and n not in cover_set:
                sub = "; ".join("%s(%d)" % (m, g) for m, g in subsumers(s, cover, sets))
            if tier[n] == "default":
                verdict = "fixed" if n in fixed else ("yes" if n in cover_set else "no")
            else:
                verdict = ("promote" if n in promote_set else
                           "backend" if backends.get(n) else "no")
            f.write('"%s",%s,%s,%d,%.3f,%s,%d,%d,%d,%d,%s,%s,%s,"%s"\n' % (
                n.replace('"', '""'), tier[n], n.split(":")[0], len(unit_tests(u)),
                cost[n] if n in proxy else u["cost"],
                verdict, s.bit_count(), unique.get(n, 0), by_chance.get(n, 0),
                slow_only.get(n, 0), "+".join(backends.get(n, [])),
                "yes" if n in pins else "",
                results[n]["exit"] if n in results else "missing", sub.replace('"', '""')))

    by_kind = defaultdict(lambda: [0, 0.0])
    for n in cand:
        by_kind[n.split(":")[0]][0] += 1
        by_kind[n.split(":")[0]][1] += units[n]["cost"]
    lines = []
    w = lines.append
    w("# Coverage-informed tiering report")
    w("")
    w("Generated by `scripts/coverage-tiering/coverage_tiering.py analyze` at %s."
      % time.strftime("%Y-%m-%d %H:%M"))
    w("")
    w("## Summary")
    w("")
    w("- Units: %d (%s); %d ran, %d missing, %d exited non-zero."
      % (len(units), ", ".join("%d %s" % (c, k) for k, c in
                               sorted(Counter("%s %s" % (tier[n], n.split(':')[0]) for n in units).items())),
         len(results), len(missing), len(failed)))
    w("- Tick universe (everything the default suite executes): %d HPC ticks in %d modules, "
      "plus %d distinct lines of pythonLib.py / pythonLibBatched.py."
      % (universe.bit_count() - py_cov, sum(1 for k in width if not k.startswith("py:")),
         py_cov))
    common = universe
    for s_ in sets.values():
        common &= s_
    w("- %d of those ticks are executed by every unit (process start-up: parsing the corpus, "
      "building the tree), so a unit's own contribution is its count minus that."
      % common.bit_count())
    w("- Summed test time of all default-tier units: %.1f s." % total_cost)
    w("- Cover: %d units (%d fixed: they run Julia, or their run failed in a way that may "
      "have cut their ticks short), %.1f s summed."
      % (len(cover), len(fixed), sum(units[n]["cost"] for n in cover)))
    w("- **Demotion candidates: %d units, %.1f s summed (%.0f%% of the total).** "
      "Every tick they execute is also executed by the cover."
      % (len(cand), cand_cost, 100 * cand_cost / total_cost if total_cost else 0))
    w("  This holds jointly, not just one at a time: the cover stays in the default tier, so "
      "demoting any subset of the candidates loses no tick.")
    for k, (c, s) in sorted(by_kind.items()):
        w("  - %s: %d units, %.1f s" % (k, c, s))
    pinned = [n for n in cand if n in pins]
    w("- %d of the candidates (%.1f s) are known-issues pins (`pin` below): a pin guards "
      "a failure, a refusal or a cost coming back, which ticks do not see."
      % (len(pinned), sum(units[n]["cost"] for n in pinned)))
    chancy = [n for n in cand if by_chance[n]]
    w("- %d of the candidates (%.1f s) have ticks that only a Corpus-binary property covers "
      "(`random_only_ticks` in the CSV, `rnd` below). Those properties draw programs at "
      "random, so that part of the cover holds by chance on any one run."
      % (len(chancy), sum(units[n]["cost"] for n in chancy)))
    w("")
    w("Summed test time is not wall time: the suite runs tests in parallel, so demoting "
      "X s of summed time saves roughly X / (cores in use) of wall time, less where the "
      "critical path is one long test.")
    w("")
    w("## Caveats")
    w("")
    w("- **Tick coverage is not value coverage.** Two corpus programs can take the same "
      "code paths and pin different numbers. A demoted unit still runs in `Slow` before "
      "every merge, so the risk is a later catch, not a lost one.")
    w("- **Julia's runtime is invisible.** `juliaLib.jl` is not covered, so units holding "
      "Julia checks are fixed in the cover. Demoting a corpus program with a `.tst` `slow` "
      "header also takes it out of the Julia shards, which this analysis cannot weigh.")
    w("- **Python's runtime is line coverage** of `pythonLib.py` and `pythonLibBatched.py` "
      "(pytrace.py), coarser than HPC's expression ticks.")
    w("- **The harness counts.** Ticks in the test modules (End2EndTesting, "
      "TestCaseParser, ...) are part of the universe, deliberately.")
    w("- **Randomness.** The Corpus-binary properties and the fuzz groups draw programs at "
      "random, so their tick sets vary from run to run; a unit covered only by such a unit "
      "is covered by chance.")
    w("- **Demoting a program shrinks the random pools.** The Corpus-binary properties and "
      "some sweeps draw from every program without a `slow` header, so a demoted program "
      "also leaves those pools. Their tick sets were measured with the full pool; re-run "
      "the analysis after a large demotion.")
    w("- **Population assertions are invisible.** A check that asserts a floor on how much "
      "of the corpus it saw, or names programs that must be in it, goes red when its "
      "programs are demoted, though no tick is lost. Run the default suite after applying "
      "a demotion (docs/testing.md, \"Population checks live in `Slow`\").")
    w("- **A corpus unit is what a `slow` header moves**: the program's tests in the sweeps "
      "that skip `slow` programs. Sweeps that read every program (`IgnoreSlow`: the "
      "compile-cost ledger, the duplication census, ...) keep running it either way, so "
      "their tests are in their group's unit, not the program's.")
    w("- **Greedy, not optimal.** Weighted set cover is NP-hard; the cover is greedy "
      "(new ticks per second) followed by a reverse-delete pass. A different cover can "
      "make a different set of candidates.")
    w("- **Staleness.** Coverage moves with the code. Re-run when the suite has grown "
      "materially, not on a schedule.")
    w("")
    w("## Candidates, most expensive first")
    w("")
    w("`subsumed by` lists up to four cover units that together cover the candidate's "
      "ticks, with the number of the candidate's ticks each contributes.")
    w("")
    w("| unit | tests | cost s | ticks | rnd | pin | subsumed by |")
    w("|---|---:|---:|---:|---:|---|---|")
    for n in cand[: a.top]:
        sub = ", ".join("`%s` (%d)" % (m, g) for m, g in subsumers(sets[n], cover, sets))
        w("| `%s` | %d | %.2f | %d | %d | %s | %s |" % (
            n, len(unit_tests(units[n])), units[n]["cost"], sets[n].bit_count(), by_chance[n],
            "pin" if n in pins else "", sub))
    if len(cand) > a.top:
        w("")
        w("%d more in `report.csv`." % (len(cand) - a.top))
    w("")
    w("## The most expensive cover units")
    w("")
    w("These stay. `unique` is the number of ticks no other unit executes.")
    w("")
    w("| unit | cost s | ticks | unique |")
    w("|---|---:|---:|---:|")
    for n in sorted(cover, key=lambda n: -cost[n])[:25]:
        w("| `%s` | %.2f | %d | %d |" % (n, units[n]["cost"], sets[n].bit_count(), unique.get(n, 0)))
    if slow_sets:
        nblind = blind.bit_count()
        breach = reach.bit_count()
        mods = Counter()
        for k in width:
            if k.startswith("py:"):
                continue
            c = (blind >> offsets[k] & ((1 << width[k]) - 1)).bit_count()
            if c:
                mods[k.split("#")[0].split("/")[-1]] += c
        w("")
        w("## The Slow tier: what the default tier does not execute")
        w("")
        w("Units of the Slow tier (`units --slow`): each `slow` corpus program across the "
          "sweeps its header puts it in (`End2End (slow)`, `Corpus (slow)`, ...), and each "
          "Slow-only group. %d slow units ran, %.1f s summed."
          % (len(slow_sets), sum(cost[n] for n in slow_sets)))
        w("")
        w("- **%d HPC ticks of the compiler and the IR (library modules) are executed by the "
          "Slow tier and by no default unit.** %d of them are reached by units that run no "
          "backend; the other %d only by units that run Python, Julia or torch, which the "
          "default tier does not run by design. A further %d ticks are the test harness's "
          "own (test-suite and testkit modules), mostly the code of Slow-only sweeps; they "
          "are not counted below." % (nblind, breach, nblind - breach,
                                       (blind_all & harness_mask).bit_count()))
        w("- **Promotion candidates: %d slow units, %.1f s summed**, the greedy cover of the "
          "%d interpreter-reachable ticks (`in_cover = promote` in the CSV). Promoting one "
          "means dropping its program's `slow` header (or moving the group out of `Slow`); "
          "in the default tier it then runs the default sweeps, not the slow twins measured "
          "here, so the gain is approximate."
          % (len(promote), sum(cost[n] for n in promote), breach))
        w("")
        w("Modules with the most such ticks:")
        w("")
        w("| library module | ticks only Slow executes |")
        w("|---|---:|")
        for m, c in mods.most_common(25):
            if c:
                w("| `%s` | %d |" % (m, c))
        w("")
        w("Promotion candidates, most new ticks first (`new` counts ticks no default unit "
          "executes; the greedy credits shared ticks to the first unit that takes them):")
        w("")
        if proxy:
            w("%d slow units have no timing-log cost and are costed at their instrumented "
              "run time (`cost s` below), several times their real cost." % len(proxy))
            w("")
        w("| unit | cost s | new | backends |")
        w("|---|---:|---:|---|")
        for n in sorted(promote, key=lambda n: -slow_only[n])[: a.top]:
            w("| `%s` | %.2f | %d | %s |" % (n, cost[n], slow_only[n],
                                            "+".join(backends.get(n, [])) or "-"))
        top_backend = sorted((n for n in slow_sets if backends.get(n) and slow_only[n]),
                             key=lambda n: -slow_only[n])[:15]
        if top_backend:
            w("")
            w("Backend-running slow units with the most ticks no default unit executes "
              "(not eligible; listed for a reader to judge):")
            w("")
            w("| unit | cost s | new | backends |")
            w("|---|---:|---:|---|")
            for n in top_backend:
                w("| `%s` | %.2f | %d | %s |" % (n, cost[n], slow_only[n],
                                                "+".join(backends[n])))
    partial = sorted((n for n in results if results[n].get("unrecorded")),
                     key=lambda n: (tier[n], n))
    if partial:
        w("")
        w("## Units measured in part")
        w("")
        w("Some of these units' main-binary tests have no record: their shard ended before "
          "them (stopped, or killed for memory), or the test's name holds a newline, which "
          "the listing splits. Their tick sets are a lower bound. A default-tier unit among "
          "them is fixed in the cover.")
        w("")
        for n in partial:
            w("- `%s` (%s): %d of %d main-binary tests unrecorded"
              % (n, tier[n], results[n]["unrecorded"], len(units[n]["parts"].get(MAIN_SUITE, []))))
    if failed or missing:
        w("")
        w("## Units that failed or did not run")
        w("")
        w("A non-zero exit still yields the ticks executed up to the end of the run "
          "(a unit past its timeout gets a SIGINT and keeps them; a kill for memory, -9, "
          "yields none). These are listed so a reader can judge them.")
        w("")
        w("`benign`: only allocation figures checked against the compile-cost ledger failed, "
          "after the work they measure ran (instrumented code allocates more). "
          "`truncating`: anything else; the unit is fixed in the cover.")
        w("")
        for n in failed:
            r = results[n]
            w("- `%s`: exit %s, %s, %s" % (n, r["exit"], r.get("failure") or "truncating",
                                         r["summary"] or "no summary"))
        for n in missing:
            w("- `%s`: no result" % n)
    open(os.path.join(a.out, "report.md"), "w").write("\n".join(lines) + "\n")
    log("cover %d units, %d candidates (%.1f s of %.1f s); report in %s"
        % (len(cover), len(cand), cand_cost, total_cost, a.out))


def cmd_estimate(a):
    """Wall time of the uninstrumented main binary with and without the candidates.

    The candidates are left out with a tasty pattern on the test names, which
    is what a `.tst` slow header would do for a corpus unit. Only the main
    binary is timed; the candidates' Corpus-binary tests are not. A rough
    figure for the human deciding the moves, not a measurement of a commit.
    """
    units = json.load(open(os.path.join(a.out, "units.json")))["units"]
    rows = [r for r in csv.DictReader(open(os.path.join(a.out, "report.csv")))
            if r["in_cover"] == "no" and r["tier"] == "default"]
    if a.top_cost:
        rows = sorted(rows, key=lambda r: -float(r["cost_s"]))[: a.top_cost]
    tests = [t for r in rows for t in units[r["unit"]]["parts"].get(MAIN_SUITE, [])]
    # One argument may not exceed 128 KiB, too little to list every test by
    # name. Most candidate tests end in their program's name, so match those
    # by last component, list the rest by name, and guard the few
    # non-candidate tests whose last component happens to be such a name.
    cand = set(tests)
    progs = {r["unit"].split(":", 1)[1] for r in rows if r["kind"] == "corpus"}
    every = [t for u in units.values() if u.get("tier", "default") == "default"
             for t in u["parts"].get(MAIN_SUITE, [])]
    by_last = lambda t: t.rsplit(".", 1)[-1]
    extras = sorted(t for t in cand if by_last(t) not in progs)
    guards = sorted(t for t in every if t not in cand and by_last(t) in progs)
    conds = []
    if progs:
        conds.append("((" + " || ".join("$NF == " + awk_str(n) for n in sorted(progs)) + ")"
                     + "".join(" && $0 != " + awk_str(t) for t in guards) + ")")
    conds += ["$0 == " + awk_str(t) for t in extras]
    pattern = "!(" + " || ".join(conds) + ")" if conds else "$0 != \"\""
    exe = binary(a.repo, MAIN_SUITE, work_dir=None)
    stack(["build", "--test", "--no-run-tests"], a.repo, check=True)
    # TestCLI runs the exe from PATH, as `stack test` arranges.
    env = dict(os.environ, NEST_FULL_TESTS="1",
               PATH=os.path.dirname(binary(a.repo, EXE, work_dir=None)) + os.pathsep
               + os.environ["PATH"])
    for v in ("NEST_SLOW_TESTS", "NEST_ASPIRATIONAL_TESTS", "NEST_SUPERSLOW_TESTS"):
        env.pop(v, None)

    def timed(args):
        t0 = time.time()
        r = subprocess.run([exe] + args, cwd=a.repo, env=env, capture_output=True, text=True)
        m = re.search(r"All (\d+) tests passed|(\d+) out of (\d+) tests failed", r.stdout)
        return time.time() - t0, m.group(0) if m else "exit %d" % r.returncode

    log("excluding %d candidate units (%d tests, %.1f s summed)"
        % (len(rows), len(tests), sum(float(r["cost_s"]) for r in rows)))
    listed = subprocess.run([exe, "-l", "-p", pattern], cwd=a.repo, env=env,
                            capture_output=True, text=True, check=True).stdout.split("\n")
    left = sum(1 for t in listed if t.strip())
    if left != len(every) - len(cand):
        sys.exit("the exclusion pattern selects %d tests, expected %d"
                 % (left, len(every) - len(cand)))
    for i in range(a.repeat):
        full = timed([])
        cut = timed(["-p", pattern])
        log("round %d: full %.0f s (%s); without candidates %.0f s (%s)"
            % (i + 1, full[0], full[1], cut[0], cut[1]))


# --------------------------------------------------------------------------


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--repo", default=REPO, help="the checkout to analyse (default: this one)")
    p.add_argument("--out", default=None, help="output dir (default: <repo>/%s/tiering)" % WORK_DIR)
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("build")
    t = sub.add_parser("timings")
    t.add_argument("--log", help="reuse an existing TASTY_HIDE_SUCCESSES=false NEST_FULL_TESTS=1 log")
    t.add_argument("--slow-log", help="as --log, for the NEST_SLOW_TESTS=1 run (with --slow)")
    sub.add_parser("units")
    sub.add_parser("merge", help="rebuild the units' results from the shard records and parts")
    for name in ("run", "all"):
        r = sub.add_parser(name)
        r.add_argument("-j", "--jobs", type=int, default=4, help="units run concurrently")
        r.add_argument("--cores", type=int, default=1, help="+RTS -N per unit process")
        r.add_argument("--timeout", type=int, default=300,
                       help="seconds per unit process, then SIGINT (its ticks so far are kept)")
        r.add_argument("--shards", type=int, default=None,
                       help="main-binary shard processes (default: jobs - 1, at least 1)")
        r.add_argument("--shard-timeout", type=int, default=4 * 3600, help="seconds per shard")
        r.add_argument("--only", help="regex on unit names")
        r.add_argument("--force", action="store_true", help="rerun units that have a result")
        r.add_argument("--top", type=int, default=60, help="candidates listed in report.md")
        if name == "all":
            r.add_argument("--log", help="as for timings")
            r.add_argument("--slow-log", help="as for timings")
    e = sub.add_parser("estimate", help="time the main binary with and without the candidates")
    e.add_argument("--top-cost", type=int, default=0, help="only the N most expensive candidates")
    e.add_argument("--repeat", type=int, default=1)
    an = sub.add_parser("analyze")
    an.add_argument("--top", type=int, default=60, help="candidates listed in report.md")
    p.add_argument("--slow", action="store_true",
                   help="also measure the Slow tier (timings, units): promotion candidates")
    a = p.parse_args()
    a.repo = os.path.abspath(a.repo)
    if getattr(a, "jobs", None) and not getattr(a, "shards", None):
        a.shards = max(1, a.jobs - 1)
    a.out = os.path.abspath(a.out or os.path.join(a.repo, WORK_DIR, "tiering"))
    os.makedirs(a.out, exist_ok=True)
    if a.cmd == "all":
        cmd_build(a)
        cmd_timings(a)
        cmd_units(a)
        cmd_run(a)
        cmd_analyze(a)
    else:
        {"build": cmd_build, "timings": cmd_timings, "units": cmd_units,
         "run": cmd_run, "merge": cmd_merge, "analyze": cmd_analyze, "estimate": cmd_estimate}[a.cmd](a)


if __name__ == "__main__":
    main()
