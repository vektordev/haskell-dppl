"""Measure emitted Python modules against CPython's static limits.

Run by SPLL.TestKit.PythonLimits, for test/TestPythonLimits.hs (task
python-nesting-limits-stress-test) and the sanity-check command. The optional argument
is the most private memory it may hold, in bytes. Reads "key<TAB>path" lines on stdin and prints, per module,

    key  status  bracket  indent  blocks  elif  astdepth  error

status is "ok" when compile() accepts the module, else "error" with the
exception in the last column. The measures:

  bracket   deepest bracket nesting of one logical line (CPython: 200,
            "too many nested parentheses")
  indent    deepest indentation level (CPython: 99, "too many levels of
            indentation")
  blocks    deepest nesting of loop blocks in one code object: for, while,
            with, try, and every generator of an inlined list/set/dict
            comprehension (CPython 3.12+: 20 documented, 21 accepted,
            "too many statically nested blocks")
  elif      longest if/elif chain, which the parser nests (CPython 3.14: about
            5950, "Parser stack overflowed")
  astdepth  deepest AST node, the recursion compile() needs (CPython 3.14 on
            an 8 MB stack: about 27000, "Stack overflow during compilation")

Nothing is imported or run: compile() only.
"""
import ast
import sys

sys.setrecursionlimit(1000000)
if len(sys.argv) > 1:
    try:
        import resource
        resource.setrlimit(resource.RLIMIT_DATA, (int(sys.argv[1]), int(sys.argv[1])))
    except Exception:
        pass  # not on this system

LOOPS = (ast.For, ast.AsyncFor, ast.While, ast.With, ast.AsyncWith, ast.Try,
         getattr(ast, "TryStar", ast.Try))
COMPS = (ast.ListComp, ast.SetComp, ast.DictComp)
CODE = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef, ast.GeneratorExp)


def text_measures(src):
    depth = deepest = indent = 0
    for line in src.split("\n"):
        stripped = line.lstrip(" ")
        if stripped and not stripped.startswith("#") and depth == 0:
            indent = max(indent, (len(line) - len(stripped)) // 4)
        i, n = 0, len(line)
        while i < n:
            c = line[i]
            if c == "#":
                break
            if c in "\"'":
                q = c
                i += 1
                while i < n and line[i] != q:
                    if line[i] == "\\":
                        i += 1
                    i += 1
            elif c in "([{":
                depth += 1
                deepest = max(deepest, depth)
            elif c in ")]}":
                depth -= 1
            i += 1
    return deepest, indent


def tree_measures(tree):
    blocks = elif_ = astdepth = 0
    stack = [(tree, 0, 0)]
    while stack:
        node, b, d = stack.pop()
        if isinstance(node, CODE):
            b = 0
        if isinstance(node, LOOPS):
            b += 1
        if isinstance(node, COMPS):
            b += len(node.generators)
        if isinstance(node, ast.If):
            k, cur = 1, node
            while len(cur.orelse) == 1 and isinstance(cur.orelse[0], ast.If):
                k += 1
                cur = cur.orelse[0]
            elif_ = max(elif_, k)
        blocks = max(blocks, b)
        astdepth = max(astdepth, d)
        for child in ast.iter_child_nodes(node):
            stack.append((child, b, d + 1))
    return blocks, elif_, astdepth


def main():
    for raw in sys.stdin:
        raw = raw.rstrip("\n")
        if not raw:
            continue
        key, path = raw.split("\t", 1)
        src = open(path, encoding="utf-8").read()
        bracket, indent = text_measures(src)
        status, err = "ok", ""
        try:
            compile(src, path, "exec")
        except BaseException as e:  # SyntaxError, MemoryError, RecursionError
            status = "error"
            err = ("%s: %s" % (type(e).__name__, e)).replace("\t", " ").replace("\n", " ")[:300]
        try:
            blocks, elif_, astdepth = tree_measures(ast.parse(src))
        except BaseException:
            blocks = elif_ = astdepth = -1
        print("\t".join(map(str, [key, status, bracket, indent, blocks, elif_, astdepth, err])), flush=True)


main()
