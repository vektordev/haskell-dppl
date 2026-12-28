#!/usr/bin/env python3
"""Per-group and per-test memory of the test suite: who drives the peak.

Offline tool, not part of ``stack test`` (docs-repo investigation
``slow-tier-run-killed-for-low-memory``; docs/testing.md, "Test suite
memory"). It answers two questions about a test binary that grows too large:

  groups  Which test group drives the peak? Runs every unit (a test group at
          ``--depth``) in its own process, each in a cgroup of its own under a
          hard memory cap (``--cap``, no swap), so a runaway unit is OOM-killed
          alone instead of taking the machine down. Records the
          cgroup's memory peak (the test binary *and* its python/julia/nest
          children), the sampled anonymous peak and how it splits over the
          Haskell, Python and Julia processes, GHC's own figures from ``+RTS -t`` (maximum residency,
          heap in use, bytes allocated), wall time and the outcome (ok,
          failed, oom-kill). Writes ``groups.csv`` and each unit's output under
          ``logs/``, and prints the units by peak.
  trace   Which test inside a group? Runs one selection at ``-j1`` in one
          process (the tree is built once), samples the cgroup's anonymous
          memory every ``--interval`` seconds, and attributes it to the test
          tasty was running at that moment (tasty prints a test's name when
          it starts and its result when it ends). Prints the tests by the rise
          they caused (memory at their peak minus memory when they started)
          and writes ``trace.csv``. GHC rarely hands heap back to the OS, so
          a test that runs after a big one is not charged for it: a rise is
          new memory, and the last test before an OOM kill is named.

The cgroup is a transient ``systemd-run --user`` unit where the systemd user
manager answers. Otherwise, where ``/sys/fs/cgroup/memory`` (cgroup v1) is
writable (the claude.ai cloud VMs: root, no session bus), the tool makes the
cgroup there itself and removes it at the end, also when interrupted. Modes and
output are the same in both. The peak is the kernel's and includes page cache;
the anonymous peak beside it is sampled, so it can miss a short spike.

All modes run the binary already built in ``.stack-work`` (``stack build --test
--no-run-tests`` first), from the package root, and pass the environment
through: set ``NEST_SLOW_TESTS=1`` (and ``NEST_FULL_TESTS=1``, or impact
analysis skips most of the work being measured) yourself.

Usage (from anywhere; paths default to this checkout):

  NEST_SLOW_TESTS=1 NEST_FULL_TESTS=1 scripts/test-memory/test_memory.py groups --cap 6G
  NEST_SLOW_TESTS=1 NEST_FULL_TESTS=1 scripts/test-memory/test_memory.py groups --only Slow --depth 3
  NEST_SLOW_TESTS=1 NEST_FULL_TESTS=1 scripts/test-memory/test_memory.py trace -p '/RewriteInvarianceCorpus/'

``--suite haskell-dppl-test-corpus`` measures the corpus binary instead.
Outputs land in ``.stack-work/test-memory/`` (``--out`` to change). Units run
one at a time by default: the point is a clean figure per unit, and parallel
units would share the machine's memory with each other. ``-j`` runs several
anyway, each under its own cap.
"""

import argparse
import csv
import os
import re
import select
import shutil
import signal
import subprocess
import sys
import threading
import time
import uuid

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
MAIN_SUITE = "haskell-dppl-test"


def log(msg):
    print(msg, file=sys.stderr, flush=True)


def stack_path(repo, what):
    return subprocess.run(["stack", "path", what], cwd=repo, capture_output=True,
                          text=True, check=True).stdout.strip()


def binary(repo, suite):
    p = os.path.join(repo, stack_path(repo, "--dist-dir"), "build", suite, suite)
    if not os.path.exists(p):
        sys.exit("missing %s (stack build --test --no-run-tests)" % p)
    return p


def awk_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def prefix_pattern(prefix):
    """A tasty pattern selecting exactly the tests under group path ``prefix``."""
    p = prefix + "."
    return "substr($0, 1, %d) == %s" % (len(p), awk_str(p))


def parse_size(s):
    """systemd's human sizes ("8G", "512.3M", "3.1K", "100B") in bytes."""
    m = re.match(r"^([\d.]+)([BKMGT]?)$", s.strip())
    if not m:
        return None
    mult = {"": 1, "B": 1, "K": 1 << 10, "M": 1 << 20, "G": 1 << 30, "T": 1 << 40}[m.group(2)]
    return int(float(m.group(1)) * mult)


def mb(b):
    return "" if b is None else "%.0f" % (b / (1 << 20))


# --------------------------------------------------------------------------
# Running one selection in a capped cgroup

CGROUP_V1 = "/sys/fs/cgroup/memory"
KINDS = ("haskell", "python", "julia", "other")
# Every run that may still own a cgroup, for the clean-up on the way out.
LIVE = []


def choose_backend():
    """``SystemdRun`` where the systemd user manager answers, else
    ``CgroupV1Run`` where the v1 memory hierarchy can be written."""
    if shutil.which("systemd-run"):
        try:
            if subprocess.run(["systemctl", "--user", "show-environment"],
                              capture_output=True, timeout=10).returncode == 0:
                return SystemdRun
        except (OSError, subprocess.TimeoutExpired):
            pass
    if os.path.exists(os.path.join(CGROUP_V1, "memory.limit_in_bytes")) and os.access(CGROUP_V1, os.W_OK):
        return CgroupV1Run
    sys.exit("no way to cap memory here: `systemctl --user` does not answer (no systemd user session) "
             "and %s is not a writable cgroup v1 memory hierarchy" % CGROUP_V1)


def stat_field(path, key):
    """The number after ``key`` in a ``name value`` file, or None."""
    try:
        with open(path) as f:
            for line in f:
                if line.startswith(key + " "):
                    return int(line.split()[1])
    except OSError:
        return None
    return None


def cgroup_pids(cg):
    try:
        with open(os.path.join(cg, "cgroup.procs")) as f:
            return [int(p) for p in f.read().split()]
    except OSError:
        return []


def split_by_process(cg, binary):
    """Private resident memory of the cgroup's processes, by kind. ``binary``
    is the test binary run, which ``--binary`` may have renamed."""
    own = os.path.basename(binary)[:15]     # the kernel's comm is cut there
    split = dict.fromkeys(KINDS, 0)
    for pid in cgroup_pids(cg):
        try:
            with open("/proc/%d/comm" % pid) as f:
                comm = f.read().strip()
            with open("/proc/%d/statm" % pid) as f:
                fields = f.read().split()
        except OSError:
            continue        # gone since the listing
        kind = ("haskell" if comm == own or comm.startswith(("haskell-dppl", "nest-ir")) else
                "python" if comm.startswith("python") else
                "julia" if comm.startswith("julia") else "other")
        split[kind] += (int(fields[1]) - int(fields[2])) * os.sysconf("SC_PAGE_SIZE")
    return split


def split_text(split):
    return ", ".join("%s %s" % (k, mb(split[k])) for k in KINDS) if split else "?"


class Run:
    """The test binary in its own cgroup under a hard cap. The subclasses say
    how the cgroup comes to be: ``start_process`` launches the binary in it,
    ``cgroup`` names its directory, ``result_and_peak`` reads how it ended."""

    current_file = None     # memory in use, page cache included
    anon_key = None         # anonymous memory's line in memory.stat

    def __init__(self, a, args, tag, env=None, drain_stdout=True):
        self.unit = "nest-test-memory-%s-%s" % (tag, uuid.uuid4().hex[:8])
        self.rts = os.path.join(a.out, "%s.rts" % self.unit)
        self.binary = a.binary
        self.anon_peak = None
        self.split_at_peak = None
        cmd = [a.binary] + args + ["+RTS", "-t" + self.rts, "--machine-readable"] + a.rts.split() + ["-RTS"]
        # `stack test` puts the build-tools (haskell-dppl-exe, for TestCLI)
        # on PATH; so does this.
        path = a.exe_dir + os.pathsep + os.environ.get("PATH", "")
        self.start = time.monotonic()
        LIVE.append(self)
        self.proc = self.start_process(a, cmd, path, env or {})
        self.stderr = []
        self.stdout = []
        # Drain both pipes as the run goes: a full pipe would block the
        # binary. The trace reads stdout itself, as it arrives.
        self._ts = [threading.Thread(target=self._drain, args=(self.proc.stderr, self.stderr), daemon=True)]
        if drain_stdout:
            self._ts.append(threading.Thread(target=self._drain, args=(self.proc.stdout, self.stdout), daemon=True))
        for t in self._ts:
            t.start()

    @staticmethod
    def _drain(pipe, into):
        for line in pipe:
            into.append(line.decode("utf-8", "replace"))

    def sample(self):
        """(in use, anonymous, split by process) now; None once the cgroup is
        gone. Also keeps the run's anonymous peak."""
        cg = self.cgroup()
        if not cg:
            return None
        try:
            with open(os.path.join(cg, self.current_file)) as f:
                current = int(f.read())
        except (OSError, ValueError):
            return None
        anon = stat_field(os.path.join(cg, "memory.stat"), self.anon_key)
        split = split_by_process(cg, self.binary)
        if anon is not None and (self.anon_peak is None or anon > self.anon_peak):
            self.anon_peak, self.split_at_peak = anon, split
        return current, anon, split

    def join(self):
        self.proc.wait()
        self.collect()
        for t in self._ts:
            t.join()

    def collect(self):
        """What must happen between the binary's exit and the pipes' end."""

    def close(self):
        """Remove what an interrupted or finished run would leave behind."""

    def finish(self, stdout_tail):
        self.join()
        wall = time.monotonic() - self.start
        res = {"wall_s": "%.1f" % wall, "exit": self.proc.returncode,
               "anon_peak": self.anon_peak, "split": self.split_at_peak}
        res["result"], res["peak"] = self.result_and_peak()
        rts = {}
        if os.path.exists(self.rts):
            body = open(self.rts).read()
            rts = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', body))
            os.remove(self.rts)
        for k in ("max_bytes_used", "max_mem_in_use_bytes", "bytes allocated"):
            res[k] = int(rts[k]) if k in rts else None
        if res["result"] == "oom-kill":
            res["outcome"] = "oom-kill"
        elif res["result"] == "success":
            res["outcome"] = "ok"
        else:
            res["outcome"] = "failed"
        m = re.search(r"(\d+) out of (\d+) tests failed|All (\d+) tests passed", stdout_tail)
        res["summary"] = m.group(0) if m else ""
        return res


class SystemdRun(Run):
    """The test binary under ``systemd-run --user --wait``, its own cgroup.

    ``systemd-run`` reports the unit's memory peak when it exits, which
    covers every child process, and kills the whole unit at ``MemoryMax``."""

    current_file = "memory.current"
    anon_key = "anon"
    _cgroup = None

    def start_process(self, a, cmd, path, env):
        # Not --quiet: the resource summary systemd-run prints to stderr on
        # exit is where the unit's memory peak and result come from.
        run = ["systemd-run", "--user", "--wait", "--pipe", "--unit", self.unit,
               "--working-directory", a.repo, "-p", "MemoryMax=" + a.cap, "-p", "MemorySwapMax=0"]
        passed = {k: v for k, v in os.environ.items()
                  if k.startswith(("NEST_", "TASTY_")) or k in ("PATH", "HOME", "LANG", "LC_ALL")}
        passed["PATH"] = path
        passed.update(env)
        for k, v in passed.items():
            run += ["-E", "%s=%s" % (k, v)]
        # systemd expands $VAR in a unit's command line; tasty patterns use $0.
        run += cmd[:1] + [x.replace("$", "$$") for x in cmd[1:]]
        return subprocess.Popen(run, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def cgroup(self, timeout=10):
        """The unit's cgroup directory, once systemd has created it. Looked
        for once: None stays None."""
        if self._cgroup is None:
            self._cgroup = self._find_cgroup(timeout)
        return self._cgroup or None

    def _find_cgroup(self, timeout):
        end = time.monotonic() + timeout
        while time.monotonic() < end:
            r = subprocess.run(["systemctl", "--user", "show", "-P", "ControlGroup",
                                self.unit + ".service"], capture_output=True, text=True)
            cg = r.stdout.strip()
            if cg and os.path.isdir("/sys/fs/cgroup" + cg):
                return "/sys/fs/cgroup" + cg
            if self.proc.poll() is not None:
                break
            time.sleep(0.05)
        return ""

    def result_and_peak(self):
        err = "".join(self.stderr)
        result = re.search(r"Finished with result: (\S+)", err)
        peak = re.search(r"Memory peak: (\S+)", err)
        return (result.group(1) if result else "?"), (parse_size(peak.group(1)) if peak else None)


class CgroupV1Run(Run):
    """The test binary in a cgroup v1 the tool makes and removes itself. As
    under systemd, an OOM kill of any process ends the whole run."""

    current_file = "memory.usage_in_bytes"
    anon_key = "total_rss"
    proc = None
    dir = ""                # until made: an interrupt may come first
    ended = None            # (result, peak), read before the cgroup goes

    def start_process(self, a, cmd, path, env):
        cap = parse_size(a.cap)
        if cap is None:
            sys.exit("--cap %s: a cgroup v1 run takes a size such as 6G or 512M" % a.cap)
        self.dir = os.path.join(CGROUP_V1, self.unit)
        os.mkdir(self.dir)
        self._write("memory.limit_in_bytes", cap)
        # No swap beside the cap: memory plus swap limited to the same figure.
        if os.path.exists(os.path.join(self.dir, "memory.memsw.limit_in_bytes")):
            self._write("memory.memsw.limit_in_bytes", cap)
        else:
            self._write("memory.swappiness", 0)
        # The shell enters the cgroup and then becomes the binary, so all it
        # allocates, and every child, is charged there from the first byte.
        enter = ["/bin/sh", "-c", 'echo $$ > "$0" && exec "$@"', os.path.join(self.dir, "cgroup.procs")]
        return subprocess.Popen(enter + cmd, cwd=a.repo, env=dict(os.environ, PATH=path, **env),
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def _write(self, name, value):
        with open(os.path.join(self.dir, name), "w") as f:
            f.write(str(value))

    def cgroup(self):
        return self.dir if os.path.isdir(self.dir) else None

    def _oom_kills(self):
        return stat_field(os.path.join(self.dir, "memory.oom_control"), "oom_kill") or 0

    def _kill_all(self):
        for pid in cgroup_pids(self.dir):
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

    def sample(self):
        s = super().sample()
        if s and self._oom_kills():
            self._kill_all()
        return s

    def collect(self):
        if self.ended:
            return          # joined already, the cgroup is gone
        with open(os.path.join(self.dir, "memory.max_usage_in_bytes")) as f:
            peak = int(f.read())
        result = "oom-kill" if self._oom_kills() else "success" if self.proc.returncode == 0 else "exit-code"
        self.ended = (result, peak)
        self.close()        # leftover children hold the pipes open

    def result_and_peak(self):
        return self.ended

    def close(self):
        if self.proc and self.proc.poll() is None:
            self.proc.kill()
            self.proc.wait()
        end = time.monotonic() + 10
        while self.cgroup():
            self._kill_all()
            try:
                os.rmdir(self.dir)
            except OSError as e:
                # Busy until the killed processes have left.
                if time.monotonic() > end:
                    log("could not remove %s: %s" % (self.dir, e))
                    return
                time.sleep(0.05)


def on_signal(signum, _frame):
    # A second signal must not cut the clean-up short.
    for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(s, signal.SIG_IGN)
    sys.exit(128 + signum)


# --------------------------------------------------------------------------
# groups


def list_tests(a):
    r = subprocess.run([a.binary, "-l"] + (["-p", a.pattern] if a.pattern else []),
                       cwd=a.repo, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit("listing failed:\n" + r.stderr)
    lines = [l for l in r.stdout.splitlines() if l.strip()]
    # A test name may span lines (a program's source as its name); a
    # continuation line does not start with the root group's name.
    root = lines[0].split(".", 1)[0] + "." if lines else ""
    return [l for l in lines if l.startswith(root)]


def units_of(tests, depth, only, split):
    """Group paths ``depth`` components deep (2 is ``Tests.<group>``), one
    level deeper inside a group named in ``split``. A test directly in a
    group is its own unit's member, never a unit of its own."""
    units = {}
    for t in tests:
        parts = t.split(".")
        d = depth
        while d < len(parts) - 1 and parts[d - 1] in split:
            d += 1
        if only and only not in parts[:d]:
            continue
        key = ".".join(parts[:min(d, len(parts) - 1)])
        units.setdefault(key, []).append(t)
    return units


def unit_pattern(unit, members, tests):
    """The group prefix, unless it would also select tests of other units
    (the direct leaves of a split group): then the members by name."""
    if sum(1 for t in tests if t.startswith(unit + ".")) == len(members):
        return prefix_pattern(unit)
    return " || ".join("$0 == " + awk_str(t) for t in members)


def cmd_groups(a):
    tests = list_tests(a)
    units = units_of(tests, a.depth, a.only, set(a.split))
    log("%d tests, %d units at depth %d" % (len(tests), len(units), a.depth))
    os.makedirs(os.path.join(a.out, "logs"), exist_ok=True)
    path = os.path.join(a.out, "groups.csv")
    fields = ["unit", "tests", "outcome", "summary", "peak_mb", "anon_peak_mb"] + [
        k + "_mb" for k in KINDS] + ["max_residency_mb", "heap_in_use_mb", "allocated_mb", "wall_s"]
    rows = []
    pending = sorted(units)
    running = []
    while pending or running:
        while pending and len(running) < a.jobs:
            u = pending.pop(0)
            log("run  %s (%d tests)" % (u, len(units[u])))
            pat = unit_pattern(u, units[u], tests)
            if a.pattern:
                pat = "(%s) && (%s)" % (a.pattern, pat)
            running.append((u, a.backend(a, ["-p", pat] + a.tasty, "g")))
        for item in list(running):
            u, run = item
            if run.proc.poll() is None:
                run.sample()
                continue
            run.join()
            res = run.finish("".join(run.stdout[-200:]))
            out = "".join(run.stdout)
            with open(os.path.join(a.out, "logs", re.sub(r"[^\w.-]+", "_", u) + ".log"), "w") as f:
                f.write(out + "".join(run.stderr))
            running.remove(item)
            row = {"unit": u, "tests": len(units[u]), "outcome": res["outcome"], "summary": res["summary"],
                   "peak_mb": mb(res["peak"]), "anon_peak_mb": mb(res["anon_peak"]),
                   **{k + "_mb": mb(res["split"][k]) if res["split"] else "" for k in KINDS},
                   "max_residency_mb": mb(res["max_bytes_used"]),
                   "heap_in_use_mb": mb(res["max_mem_in_use_bytes"]),
                   "allocated_mb": mb(res["bytes allocated"]), "wall_s": res["wall_s"]}
            rows.append(row)
            log("done %s: %s, peak %s MB, anon %s MB (%s), residency %s MB, %s s" % (
                u, row["outcome"], row["peak_mb"], row["anon_peak_mb"], split_text(res["split"]),
                row["max_residency_mb"], row["wall_s"]))
            with open(path, "w", newline="") as f:
                w = csv.DictWriter(f, fieldnames=fields)
                w.writeheader()
                w.writerows(sorted(rows, key=lambda r: r["unit"]))
        time.sleep(0.2)
    rows.sort(key=lambda r: -float(r["peak_mb"] or 0))
    line = "%-70s %6s %-9s %8s %8s %8s %8s %8s %9s %8s"
    print(line % ("unit", "tests", "outcome", "peak MB", "anon MB", "haskell", "python", "julia",
                  "resid MB", "wall s"))
    for r in rows:
        print(line % (r["unit"][:70], r["tests"], r["outcome"], r["peak_mb"], r["anon_peak_mb"],
                      r["haskell_mb"], r["python_mb"], r["julia_mb"], r["max_residency_mb"], r["wall_s"]))
    log("wrote " + path)


# --------------------------------------------------------------------------
# trace

# A leaf as tasty prints it: indentation, the name, a colon, padding. The
# name and padding are printed when the test starts; OK/FAIL when it ends.
LEAF_START = re.compile(r"^( *)(\S.*?):\s+$")
LEAF_END = re.compile(r"^( *)(\S.*?):\s+(OK|FAIL)\b")


def cmd_trace(a):
    if not a.pattern:
        sys.exit("trace needs -p PATTERN (one group; the whole suite at -j1 takes hours)")
    # Every test's line is the clock, so successes must be shown.
    run = a.backend(a, ["-j1", "-p", a.pattern] + a.tasty, "t", {"TASTY_HIDE_SUCCESSES": "false"},
                    drain_stdout=False)
    fd = run.proc.stdout.fileno()
    os.set_blocking(fd, False)
    buf = b""
    stack = []          # enclosing group names, by depth (indentation / 2)
    leaf_indent = -1    # indentation of the last leaf; deeper lines are its info
    current = None      # the running test
    tests = []
    log_lines = []
    before_first = 0    # peak while the tree is built, before any test runs
    while True:
        now = time.monotonic()
        s = run.sample()
        m, split = (s[1], s[2]) if s else (None, None)
        if m is not None and current is not None:
            if m >= current["peak"]:
                current["peak"], current["split"] = m, split
        elif m is not None and not tests:
            before_first = max(before_first, m)
        r, _, _ = select.select([fd], [], [], a.interval)
        chunk = b""
        if r:
            try:
                chunk = os.read(fd, 65536)
            except BlockingIOError:
                pass
            if not chunk and run.proc.poll() is not None:
                break
        elif run.proc.poll() is not None:
            break
        buf += chunk
        lines = buf.split(b"\n")
        buf = lines.pop()
        complete = [(l.decode("utf-8", "replace"), True) for l in lines]
        if buf:
            complete.append((buf.decode("utf-8", "replace"), False))
        for line, whole in complete:
            if whole:
                log_lines.append(line)
            end = LEAF_END.match(line)
            start = None if end else LEAF_START.match(line)
            leaf = end or start
            if leaf and current is None:
                ind = len(leaf.group(1))
                name = ".".join(stack[:ind // 2] + [leaf.group(2)])
                mem0 = m if m is not None else 0
                current = {"name": name, "start": now, "mem0": mem0, "peak": mem0, "split": split}
                leaf_indent = ind
            if end and current is not None:
                current["end"] = now
                current["result"] = end.group(3)
                tests.append(current)
                current = None
            elif whole and not leaf and line.strip():
                ind = len(line) - len(line.lstrip(" "))
                if 0 <= leaf_indent < ind:
                    continue        # a finished leaf's info lines
                stack = stack[:ind // 2] + [line.strip()]
                leaf_indent = -1
    res = run.finish("\n".join(log_lines[-50:]))
    if current is not None:
        current["end"] = time.monotonic()
        current["result"] = "KILLED" if res["outcome"] == "oom-kill" else "unfinished"
        tests.append(current)
    path = os.path.join(a.out, "trace.csv")
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["test", "result", "seconds", "anon_at_start_mb", "anon_peak_mb", "rise_mb"]
                   + [k + "_at_peak_mb" for k in KINDS])
        for t in tests:
            w.writerow([t["name"], t["result"], "%.2f" % (t["end"] - t["start"]), mb(t["mem0"]),
                        mb(t["peak"]), mb(t["peak"] - t["mem0"])]
                       + [mb(t["split"][k]) if t["split"] else "" for k in KINDS])
    with open(os.path.join(a.out, "trace.log"), "w") as f:
        f.write("\n".join(log_lines) + "\n")
    print("run: %s, cgroup peak %s MB, GHC max residency %s MB, %s MB before the first test" % (
        res["outcome"], mb(res["peak"]), mb(res["max_bytes_used"]), mb(before_first)))
    print("sampled anon peak %s MB (%s)" % (mb(res["anon_peak"]), split_text(res["split"])))
    print("%-80s %-10s %8s %8s %8s" % ("test (by rise)", "result", "seconds", "peak MB", "rise MB"))
    for t in sorted(tests, key=lambda t: -(t["peak"] - t["mem0"]))[:a.top]:
        print("%-80s %-10s %8.1f %8s %8s" % (t["name"][-80:], t["result"], t["end"] - t["start"],
                                           mb(t["peak"]), mb(t["peak"] - t["mem0"])))
    log("wrote %s and trace.log (%d tests)" % (path, len(tests)))


# --------------------------------------------------------------------------
# timeline


def cmd_timeline(a):
    """The selection at its normal parallelism, one capped process, with the
    binary's per-test start/end log (NEST_TEST_TIMELINE) joined to memory
    samples: what was running when memory peaked. ``--from DIR`` re-renders
    the report from an earlier run's files."""
    if a.source:
        src = os.path.abspath(a.source)
        samples = []
        with open(os.path.join(src, "timeline-samples.csv")) as f:
            for row in csv.DictReader(f):
                an = row["anon_mb"]
                split = ({k: float(row[k + "_mb"]) * (1 << 20) for k in KINDS}
                         if row.get("haskell_mb") else None)     # absent in older runs
                samples.append((float(row["t"]), float(row["current_mb"]) * (1 << 20),
                                float(an) * (1 << 20) if an else None, split))
        head = open(os.path.join(src, "timeline-head.txt")).read() if os.path.exists(
            os.path.join(src, "timeline-head.txt")) else ""
        return timeline_report(a, os.path.join(src, "timeline.log"), samples, head)
    tl = os.path.join(a.out, "timeline.log")
    if os.path.exists(tl):
        os.remove(tl)
    args = (["-p", a.pattern] if a.pattern else []) + a.tasty
    run = a.backend(a, args, "tl", {"NEST_TEST_TIMELINE": tl})
    samples = []        # (wall time, cgroup memory in use, anon, split by process)
    while run.proc.poll() is None:
        s = run.sample()
        if s:
            samples.append((time.time(),) + s)
        time.sleep(a.interval)
    res = run.finish("".join(run.stdout[-200:]))
    with open(os.path.join(a.out, "timeline-run.log"), "w") as f:
        f.write("".join(run.stdout) + "".join(run.stderr))
    with open(os.path.join(a.out, "timeline-samples.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["t", "current_mb", "anon_mb"] + [k + "_mb" for k in KINDS])
        for t, cur, an, split in samples:
            w.writerow(["%.2f" % t, mb(cur), mb(an)] + [mb(split[k]) for k in KINDS])
    head = "run: %s %s, cgroup peak %s MB, GHC max residency %s MB, heap %s MB, wall %s s\n" % (
        res["outcome"], res["summary"], mb(res["peak"]), mb(res["max_bytes_used"]),
        mb(res["max_mem_in_use_bytes"]), res["wall_s"])
    head += "sampled anon peak %s MB (%s)\n" % (mb(res["anon_peak"]), split_text(res["split"]))
    with open(os.path.join(a.out, "timeline-head.txt"), "w") as f:
        f.write(head)
    timeline_report(a, tl, samples, head)
    log("wrote timeline.log, timeline-samples.csv, timeline-run.log in " + a.out)


def timeline_report(a, tl, samples, head):
    events = []
    built = None
    if os.path.exists(tl):
        for line in open(tl, encoding="utf-8", errors="replace"):
            parts = line.rstrip("\n").split(" ", 2)
            if len(parts) == 3:
                if parts[0] == "T":
                    built = float(parts[1])
                else:
                    events.append((float(parts[1]), 0 if parts[0] == "S" else 1, parts[2]))
    # A start sorts before an end at the same (millisecond) time.
    events.sort()
    starts = [e for e in events if e[1] == 0]

    def running_at(t):
        live = {}
        for et, kind, name in events:
            if et > t:
                break
            if kind == 0:
                live[name] = et
            else:
                live.pop(name, None)
        return live

    def short(g):
        return g.split(".", 1)[-1]

    t0 = samples[0][0] if samples else (events[0][0] if events else 0)
    print(head, end="")
    if built is not None and samples:
        pre = [an for t, _, an, _ in samples if t <= built and an is not None]
        print("tree built at +%.0f s, anon %s MB" % (built - t0, mb(max(pre)) if pre else "?"))
    # The curve, one row per window: the groups (depth --depth) with a test
    # live at the window's end, then those that only started tests in it.
    win = a.window
    print("\n%8s %8s  %s" % ("+s", "anon MB", "groups live at window end [tests] ; + groups that ran tests in the window"))
    if samples:
        end = samples[-1][0]
        w0 = t0
        while w0 < end:
            ws = [an for t, _, an, _ in samples if w0 <= t < w0 + win and an is not None]
            live = running_at(w0 + win)
            lg = {}
            for n in live:
                g = ".".join(n.split(".")[:a.depth])
                lg[g] = lg.get(g, 0) + 1
            ran = sorted({".".join(n.split(".")[:a.depth]) for t, _, n in starts if w0 <= t < w0 + win} - set(lg))
            text = ", ".join("%s[%d]" % (short(g), c) for g, c in sorted(lg.items(), key=lambda x: -x[1]))
            if ran:
                text += " ; + " + ", ".join(short(g) for g in ran)
            print("%8.0f %8s  %s" % (w0 - t0, mb(max(ws)) if ws else "", text[:300]))
            w0 += win
    seen = []
    print()
    for t, cur, an, split in sorted(samples, key=lambda s: -(s[2] or 0)):
        if any(abs(t - u) < 60 for u in seen):
            continue
        seen.append(t)
        live = running_at(t)
        print("peak +%.0f s: anon %s MB, current %s MB, %d tests running:" % (t - t0, mb(an), mb(cur), len(live)))
        if split:
            print("    by process, MB: " + split_text(split))
        for n, st in sorted(live.items(), key=lambda x: x[1]):
            print("    %6.0f s  %s" % (t - st, n[:150]))
        if len(seen) >= a.top:
            break


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default=REPO)
    ap.add_argument("--suite", default=MAIN_SUITE, help="test binary (default %(default)s)")
    ap.add_argument("--out", default=None, help="output dir (default .stack-work/test-memory)")
    ap.add_argument("--cap", default="6G", help="memory cap per run, no swap (default %(default)s)")
    ap.add_argument("--rts", default="", help="further RTS flags for the binary, e.g. '-F1.5 -A16m'")
    ap.add_argument("--binary", default=None,
                    help="a copy of the test binary to run instead of the one in .stack-work "
                         "(so a rebuild during a long measurement does not change it)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("groups", help="one capped process per test group")
    g.add_argument("--depth", type=int, default=2,
                   help="group depth of a unit: 2 is Tests.<group> (default %(default)s)")
    g.add_argument("--split", action="append", default=None,
                   help="a group to split one level deeper (repeatable; default: Slow)")
    g.add_argument("--only", default=None, help="only units with this path component (e.g. Slow)")
    g.add_argument("-p", dest="pattern", default=None, help="tasty pattern restricting the listing")
    g.add_argument("-j", dest="jobs", type=int, default=1, help="units run at once (default 1)")
    t = sub.add_parser("trace", help="per-test memory within one selection, at -j1")
    t.add_argument("-p", dest="pattern", required=True, help="tasty pattern selecting the tests")
    t.add_argument("--interval", type=float, default=0.2, help="sampling period in seconds")
    t.add_argument("--top", type=int, default=25, help="tests printed (default %(default)s)")
    tl = sub.add_parser("timeline", help="one capped run at normal -j: what ran when memory peaked")
    tl.add_argument("-p", dest="pattern", default=None, help="tasty pattern selecting the tests")
    tl.add_argument("--interval", type=float, default=0.5, help="sampling period in seconds")
    tl.add_argument("--window", type=float, default=30, help="curve window in seconds")
    tl.add_argument("--depth", type=int, default=3, help="group depth named in the curve (default 3)")
    tl.add_argument("--top", type=int, default=5, help="separate peaks printed (default %(default)s)")
    tl.add_argument("--from", dest="source", default=None,
                    help="re-render the report from an earlier run's output dir (nothing is run)")
    for sp in (g, t, tl):
        sp.add_argument("tasty", nargs="*", help="further tasty arguments, after --")
    a = ap.parse_args()
    if a.cmd == "groups" and a.split is None:
        a.split = ["Slow"]
    a.repo = os.path.abspath(a.repo)
    a.binary = os.path.abspath(a.binary) if a.binary else binary(a.repo, a.suite)
    a.exe_dir = os.path.join(stack_path(a.repo, "--local-install-root"), "bin")
    a.out = os.path.abspath(a.out or os.path.join(a.repo, ".stack-work", "test-memory"))
    os.makedirs(a.out, exist_ok=True)
    if not (a.cmd == "timeline" and a.source):
        a.backend = choose_backend()
        if a.backend is CgroupV1Run:
            log("no systemd user session: capping with a cgroup v1 under " + CGROUP_V1)
            for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
                signal.signal(sig, on_signal)
    try:
        {"groups": cmd_groups, "trace": cmd_trace, "timeline": cmd_timeline}[a.cmd](a)
    finally:
        for run in LIVE:
            run.close()


if __name__ == "__main__":
    main()
