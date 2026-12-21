"""Line coverage of the NeST Python runtimes, for coverage_tiering.py.

The test suite runs emitted Python as ``python3 <script>``, ``python3 -c
<code>``, with interpreter flags (``-u``, ``-W ...``) in front, and keeps a
torch worker process alive across many queries. coverage_tiering.py puts a
``python3`` shim on PATH (and points NEST_TORCH_PYTHON at a second one) that
runs the real interpreter, unchanged arguments and all, with a directory on
PYTHONPATH whose ``sitecustomize.py`` calls ``install()`` below. At exit, the
process appends the lines it executed in ``pythonLib.py`` /
``pythonLibBatched.py`` to ``$NEST_COV_DIR/py-<pid>.txt`` as
``<file>:<line>`` rows.

It uses ``sys.monitoring`` (Python >= 3.12): LINE events are disabled for every
code object outside the two runtime files, so the overhead elsewhere is one
event per code object. coverage.py is not installed on the analysis machine;
this needs only the standard library.
"""
import atexit
import os
import sys

TARGETS = {"pythonLib.py", "pythonLibBatched.py"}
hits = set()


def _line(code, line):
    name = os.path.basename(code.co_filename)
    if name in TARGETS:
        hits.add((name, line))
        return None
    return sys.monitoring.DISABLE


def _dump():
    out = os.environ.get("NEST_COV_DIR")
    if not out or not hits or not os.path.isdir(out):
        return
    path = os.path.join(out, "py-%d.txt" % os.getpid())
    with open(path, "a") as f:
        for name, line in sorted(hits):
            f.write("%s:%d\n" % (name, line))


def install():
    mon = getattr(sys, "monitoring", None)
    if mon is None:
        return
    tool = mon.COVERAGE_ID
    try:
        mon.use_tool_id(tool, "nest-pytrace")
    except ValueError:
        return  # another tool (coverage.py, a debugger) holds the id
    mon.register_callback(tool, mon.events.LINE, _line)
    mon.set_events(tool, mon.events.LINE)
    atexit.register(_dump)


def write_sitecustomize(directory):
    """The PYTHONPATH directory the shims use (coverage_tiering.py)."""
    os.makedirs(directory, exist_ok=True)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(directory, "sitecustomize.py"), "w") as f:
        f.write("import sys\nsys.path.insert(0, %r)\nimport pytrace\nsys.path.remove(%r)\n"
                "pytrace.install()\n" % (here, here))
