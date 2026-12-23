"""One emitted module, loaded once and asked many queries over a pipe.

The Python side of nest-ir's SPLL.TestKit.PythonSession, which starts it as

    python3 python_session.py scalar|batched MODULE MEMORY_BYTES SECONDS SEED

with the runtime libraries beside it. It answers requests until its input ends:

    runtime           import the runtime library            -> ok | err MESSAGE
    networks LIST     the networks' names and input shapes  -> ok | err MESSAGE
    load              run the module                        -> ok | err MESSAGE
    args QUERY EXPR   the arguments after the value, as a
                      function of the batch size            -> ok | err MESSAGE
    ask FUNC QUERY N  followed by N lines, one value each   -> one line per value,
                      ok VALUE | err MESSAGE, or for a whole batch: all MESSAGE
    draw FUNC N       N values of its generate              -> the same

A QUERY is a method, or 'unpruned': forward with other arguments.

While it works on a request it may ask back, for a network's output:

    net NAME VALUE                                          <- ok NUMBER... | err MESSAGE

Values are prefix tokens ('_ser', '_parse'). Nothing is kept from one request to the
next but the arguments and a bounded table of network outputs.

It limits itself: MEMORY_BYTES of private memory, and SECONDS until it is killed, in case
its caller died and left it computing.
"""
import os
import sys

_MODE, _MODULE, _MEMORY, _SECONDS, _SEED = sys.argv[1], sys.argv[2], *map(int, sys.argv[3:6])

# The protocol has a descriptor of its own: whatever else prints goes to stderr.
_out = os.fdopen(os.dup(1), "w", encoding="utf-8", newline="\n")
os.dup2(2, 1)
_in = os.fdopen(os.dup(0), "r", encoding="utf-8", newline="\n")

try:
    import resource
    resource.setrlimit(resource.RLIMIT_DATA, (_MEMORY, _MEMORY))
except Exception:
    pass  # not on this system
try:
    import signal
    signal.alarm(_SECONDS)
except Exception:
    pass

# One query at a time, so threads only cost memory.
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
# As every harness of the suite does: a recursive program recurses in the emitted code.
sys.setrecursionlimit(20000)

_BATCHED = _MODE == "batched"
_ns = {}
_args = {}
_symbols = []
_networks = []
_answers = {}


def _say(line):
    _out.write(line + "\n")
    _out.flush()


def _msg(e):
    return (type(e).__name__ + ": " + str(e)).replace("\n", " ").replace("\r", " ")[:400]


# --- values -------------------------------------------------------------------

def _parse(line):
    # Right to left, so that no nesting recurses: a node finds its children on the stack.
    stack = []
    for tok in reversed(line.split(" ")):
        kind, rest = tok[0], tok[1:]
        if kind == "f":
            stack.append(float(rest))
        elif kind == "i":
            stack.append(int(rest))
        elif kind == "b":
            stack.append(rest == "1")
        elif kind == "u":
            stack.append(None)
        elif kind == "y":
            stack.append("ANY")
        elif kind == "t":
            a, b = stack.pop(), stack.pop()
            stack.append(_ns["T"](a, b))
        elif kind == "l":
            stack.append(_ns["Left"](stack.pop()))
        elif kind == "r":
            stack.append(_ns["Right"](stack.pop()))
        elif kind == "q":
            stack.append(_ns["toList"]([stack.pop() for _ in range(int(rest))]))
        elif kind == "v":
            stack.append([stack.pop() for _ in range(int(rest))])
        elif kind == "a":
            k, name = rest.split(":", 1)
            stack.append(_ns[name](*[stack.pop() for _ in range(int(k))]))
        else:
            raise ValueError("unknown token " + tok)
    (v,) = stack
    return v


def _ser(v, k):
    """A value as tokens; k is the row of a batched one, None for a scalar module."""
    out = []

    def go(v):
        if isinstance(v, bool):
            out.append("b1" if v else "b0")
        elif isinstance(v, int):
            out.append("i" + repr(v))
        elif isinstance(v, float):
            out.append("f" + repr(v))
        elif v is None:
            out.append("u")
        elif isinstance(v, _ns["T"]):
            out.append("t")
            go(v.t1)
            go(v.t2)
        elif isinstance(v, (list, tuple)):
            out.append("v" + str(len(v)))
            for x in v:
                go(x)
        elif isinstance(v, _ns["InferenceList"]):
            xs = list(v)
            out.append("q" + str(len(xs)))
            for x in xs:
                go(x)
        elif isinstance(v, (_ns["Left"], _ns["Right"])):
            out.append("l" if isinstance(v, _ns["Left"]) else "r")
            go(v.val)
        elif hasattr(v, "tags"):  # an EnumBatch: constructors without fields
            tag = int(v.tags[k] if v.tags.dim() else v.tags)
            out.append("a0:" + next(n for n, c in _ns.items() if isinstance(c, type) and vars(c).get("_enum") == v._enum
                                    and c._enum_tag == tag))
        elif _ns.get(type(v).__name__) is type(v):
            # A scalar module's constructor without fields has no '_fields' either.
            fields = getattr(v, "_fields", [])
            out.append("a" + str(len(fields)) + ":" + type(v).__name__)
            for x in fields:
                go(x)
        elif k is not None and _torch.is_tensor(v):
            go((v[k] if v.dim() > 0 else v).tolist())
        else:
            out.append("?" + type(v).__name__)

    go(v)
    return " ".join(out)


# --- networks -----------------------------------------------------------------

def _network(name, inp):
    """The output for one input, given as tokens, from the caller."""
    key = (name, inp)
    if key not in _answers:
        if len(_answers) >= 1000:
            _answers.clear()
        _say("net " + name + " " + inp)
        reply = _in.readline().rstrip("\n").split(" ")
        if reply[0] != "ok":
            raise Exception("the network " + name + " raised: " + " ".join(reply[1:]))
        _answers[key] = [float(x) for x in reply[1:]]
    return _answers[key]


def _scalar_net(name, shape):
    return lambda x: list(_network(name, _ser(x, None)))


def _rows(shape, v):
    """A batched input, read by its type: how many rows it has (None: the same value for
    all of them), and the tokens of row k."""
    kind = shape[0]
    if kind == "pair":
        na, a = _rows(shape[1], v.t1)
        nb, b = _rows(shape[2], v.t2)
        return _most([na, nb]), lambda k: "t " + a(k) + " " + b(k)
    if kind == "sym":
        ids = v.reshape(-1).tolist()
        return len(ids), lambda k: _symbols[ids[k if len(ids) > 1 else 0]]
    if kind == "tensor":
        size, elem = shape[1], shape[2]
        if isinstance(v, (list, tuple)):  # of columns
            cols = [_rows(elem, x) for x in v]
        else:                             # [size] or [B, ...]
            flat = v.reshape(-1, size)
            shared = v.numel() == size and v.dim() < 2
            cols = [_rows(elem, flat[0, i] if shared else flat[:, i]) for i in range(size)]
        return _most([n for n, _ in cols]), lambda k: " ".join(["v" + str(len(cols))] + [c(k) for _, c in cols])
    tag = {"float": lambda x: "f" + repr(float(x)), "int": lambda x: "i" + str(int(x)),
           "bool": lambda x: "b1" if x else "b0"}[kind]
    if _torch.is_tensor(v) and v.dim() > 0:
        xs = v.reshape(-1).tolist()
        return len(xs), lambda k: tag(xs[k if len(xs) > 1 else 0])
    x = v.item() if _torch.is_tensor(v) else v
    return None, lambda k: tag(x)


def _most(ns):
    return max((n for n in ns if n is not None), default=None)


def _batched_net(name, shape):
    def net(x):
        n, row = _rows(shape, x)
        return _torch.tensor([_network(name, row(k)) for k in range(n or 1)], dtype=_torch.float64)
    return net


def _sym(tokens, n):
    """A Symbol argument of a batched module: a column of handles, one per row, which
    only the networks read."""
    if tokens not in _symbols:
        _symbols.append(tokens)
    return _torch.full((n, 1), _symbols.index(tokens))


# --- requests -----------------------------------------------------------------

def _runtime():
    global _torch
    if _BATCHED:
        import torch as _torch
        _torch.set_num_threads(1)
        _torch.manual_seed(_SEED)
        import pythonLibBatched as lib
    else:
        import pythonLib as lib
    import random
    random.seed(_SEED)
    # The runtime's names, for '_parse', whatever the module imports.
    for name in ("T", "Left", "Right", "toList", "InferenceList"):
        _ns[name] = getattr(lib, name)


def _load():
    with open(_MODULE, encoding="utf-8") as f:
        exec(compile(f.read(), "the module", "exec"), _ns)
    for name, shape in _networks:
        _ns[name] = (_batched_net if _BATCHED else _scalar_net)(name, shape)


def _ask(func, query, lines):
    fn = getattr(_ns[func], "forward" if query == "unpruned" else query)
    args = _args[query]
    if not _BATCHED:
        _each([lambda line=line: fn(_parse(line), *args(1)) for line in lines])
        return
    import pythonLibBatched
    # A bucket gets arguments of its own size. The runtime would slice the columns in a
    # tuple or a list to it, but not those in a record.
    _whole(len(lines), lambda n: pythonLibBatched.bucketed(
        lambda values, rows: fn(values, *args(len(rows))), [_parse(line) for line in lines], _torch.arange(n)))


def _draw(func, n):
    fn = getattr(_ns[func], "generate")
    args = _args["generate"]
    if _BATCHED:
        _whole(n, lambda n: fn(*args(n), n))
    else:
        _each([lambda: fn(*args(1))] * n)


def _each(calls):
    for call in calls:
        try:
            reply = "ok " + _ser(call(), None)
        except Exception as e:
            reply = "err " + _msg(e)
        _say(reply)


def _whole(n, call):
    try:
        r = call(n)
        replies = ["ok " + _ser(r, k) for k in range(n)]
    except Exception as e:
        _say("all " + _msg(e))
        return
    for reply in replies:
        _say(reply)


def main():
    while True:
        line = _in.readline()
        if not line:
            return
        cmd, _, rest = line.rstrip("\n").partition(" ")
        if cmd == "ask":
            func, query, n = rest.split(" ")
            _ask(func, query, [_in.readline().rstrip("\n") for _ in range(int(n))])
            continue
        if cmd == "draw":
            func, n = rest.split(" ")
            _draw(func, int(n))
            continue
        try:
            if cmd == "networks":
                _networks.extend(eval(rest))
            elif cmd == "runtime":
                _runtime()
            elif cmd == "load":
                _load()
            elif cmd == "args":
                query, _, expr = rest.partition(" ")
                _args[query] = eval(expr, dict(_ns, _sym=_sym))
            else:
                raise ValueError("unknown request " + cmd)
            _say("ok")
        except BaseException as e:
            _say("err " + _msg(e))


main()
