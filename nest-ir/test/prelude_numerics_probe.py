# Numerical/autograd probe for the two Python runtime libraries, driven by
# test/TestPythonPrelude.hs (task python-codegen-silent-precision-traps).
#
# The preludes are hand-written Python the emitted code calls into, so nothing
# in the Haskell suite otherwise constrains how they behave under torch. Three
# defects of one class were each found by an experiment noticing a wrong
# number, never by this repository:
#
#   * pythonLib functions calling math.erf/exp/log convert a tensor through
#     __float__ and return a plain float: the value is right, the autograd
#     graph is silently severed;
#   * pythonLibBatched materialised python floats in torch's default dtype
#     (float32), so a folded constant carrying the whole answer lost half its
#     digits while the emitted source showed all of them.
#
# Usage: python prelude_numerics_probe.py <mode> <project root>
#   scalar-coverage  every public pythonLib function is classified below
#                    (needs no torch -- runs everywhere)
#   scalar-autograd  every float-path pythonLib function keeps the graph, and
#                    agrees with its float arm in value and gradient
#   batched-dtype    every pythonLibBatched helper answers python floats in
#                    float64, and agrees with the scalar library in value
# Exit status 0 on success; otherwise every violation is printed.

import inspect
import math
import sys
import warnings

mode, root = sys.argv[1], sys.argv[2]
sys.path.insert(0, root)

failures = []

def fail(msg):
  failures.append(msg)

# --- classification of pythonLib's public functions -------------------------
#
# FLOAT_PATH: functions the scalar codegen can apply to a probability or a
# query value, which is where a tensor arrives when a model is trained through
# the scalar backend. Each maps to the probe points and its gradient class:
#   "real" -- a genuinely non-zero derivative somewhere, which must survive
#             (investigation scalar-pythonlib-autograd-severing-inventory's
#             Class A, plus the already-safe Class C);
#   "zero" -- piecewise constant (Class B): may return a python number, since
#             the derivative it drops is zero.
FLOAT_PATH = {
  "safe_exp":               ("real", [-3.0, -0.2, 0.0, 0.37, 2.5]),
  "safe_log":               ("real", [1e-8, 0.37, 1.0, 7.5]),
  "cumulative_normal":      ("real", [-3.0, -1.3, 0.0, 0.37, 2.2]),
  "log_cumulative_normal":  ("real", [-800.0, -40.0, -30.5, -29.5, -3.0, -1.3, 0.0, 0.37, 2.2]),
  "cumulative_uniform":     ("real", [0.01, 0.37, 0.99]),
  "log_cumulative_uniform": ("real", [0.01, 0.37, 0.99]),
  "density_normal":         ("real", [-2.0, 0.0, 0.37, 1.5]),
  "log_density_normal":     ("real", [-2.0, 0.0, 0.37, 1.5]),
  "density_uniform":        ("zero", [-0.5, 0.37, 1.5]),
  "log_density_uniform":    ("zero", [0.37]),
  "sign":                   ("zero", [-0.5, 0.37]),
}

# logsumexp takes a list; probed separately below.
LIST_FLOAT_PATH = {"logsumexp"}

# Two-argument float-path functions (safe_div, the scalar OpDiv); probed
# separately below.
BINARY_FLOAT_PATH = {"safe_div"}

# The rank-1 tensor builtins (task scalar-backend-tensor-ops-lower-to-torch):
# a list or a torch tensor in, the same values out, and a tensor argument's
# graph kept. Probed separately below.
VECTOR_PATH = {"vec_sum", "vec_max", "vec_logsumexp", "vec_zip_add", "vec_zip_sub",
               "vec_zip_mul", "vec_zip_div", "vec_slice"}

# Everything else: structure, control flow and sampling, not on the float
# path -- a tensor never flows through these as a differentiable quantity
# (listProd multiplies whatever its elements are, and is tensor-transparent).
# The sampling primitives' distributions are checked by the SamplingPrimitives
# group (test/TestSamplingPrimitives.hs).
NOT_FLOAT_PATH = {
  "rand", "randn", "categorical_index", "isAny", "isFloat", "eq", "isclose", "throw",
  "fromLeft", "fromRight", "toList", "mapList", "indexOf", "listProd",
  "listConcat",
  "isPossible", "nest_memo", "nest_memo_scope", "vec_is_torch", "conforms_spec", "nest_build",
}

def public_functions(mod):
  return {n for n, v in vars(mod).items()
          if inspect.isfunction(v) and v.__module__ == mod.__name__
          and not n.startswith("_")}

def as_float(v):
  return float(v.detach()) if hasattr(v, "detach") else float(v)

def same_value(a, b, rel=1e-12):
  a, b = as_float(a), as_float(b)
  if math.isnan(a) or math.isnan(b):
    return math.isnan(a) and math.isnan(b)
  if math.isinf(a) or math.isinf(b):
    return a == b
  return abs(a - b) <= rel * max(1.0, abs(a), abs(b))

def scalar_coverage():
  import pythonLib
  have = public_functions(pythonLib)
  known = set(FLOAT_PATH) | LIST_FLOAT_PATH | BINARY_FLOAT_PATH | VECTOR_PATH | NOT_FLOAT_PATH
  for n in sorted(have - known):
    fail("pythonLib." + n + " is not classified in prelude_numerics_probe.py: "
         "decide whether a tensor can reach it on the float path, and if so "
         "add it to FLOAT_PATH so its autograd behaviour is checked")
  for n in sorted(known - have):
    fail("prelude_numerics_probe.py classifies pythonLib." + n + ", which no longer exists")

def central_difference(f, x, h=1e-6):
  return (f(x + h) - f(x - h)) / (2 * h)

def scalar_autograd():
  import torch
  import pythonLib
  for name, (kind, points) in FLOAT_PATH.items():
    f = getattr(pythonLib, name)
    for x in points:
      ref = f(x)
      xt = torch.tensor(x, dtype=torch.float64, requires_grad=True)
      with warnings.catch_warnings():
        # math.* on a tensor warns rather than raising; a severing function is
        # caught below by its result type, not by this warning.
        warnings.simplefilter("ignore")
        r = f(xt)
      where = "pythonLib." + name + "(" + repr(x) + ")"
      if not same_value(r, ref):
        fail(where + ": tensor arm " + repr(as_float(r)) + " != float arm " + repr(ref))
      if kind == "zero":
        if torch.is_tensor(r) and r.requires_grad:
          (g,) = torch.autograd.grad(r, xt, allow_unused=True)
          if g is not None and float(g) != 0.0:
            fail(where + ": piecewise-constant function has gradient " + repr(as_float(g)))
        continue
      if not torch.is_tensor(r):
        fail(where + ": returned " + type(r).__name__ + " for a tensor argument -- the autograd graph is severed")
        continue
      if not r.requires_grad:
        fail(where + ": result is detached from its argument -- the autograd graph is severed")
        continue
      if r.dtype != torch.float64:
        fail(where + ": demoted a float64 argument to " + str(r.dtype))
      (g,) = torch.autograd.grad(r, xt)
      want = central_difference(f, x)
      if math.isfinite(want) and not same_value(g, want, rel=1e-5):
        fail(where + ": gradient " + repr(as_float(g)) + " != finite difference " + repr(want))

  # The vector helpers: the tensor arm answers the list arm's values (within
  # the reordering of a pairwise sum), and the gradient reaches the input.
  a, b = [0.5, 0.3, 0.2, 0.0], [0.1, 0.6, 0.3, 0.25]
  cases = {
    "vec_sum": (lambda x, y: pythonLib.vec_sum(x), lambda x, y: [sum(x)]),
    "vec_max": (lambda x, y: pythonLib.vec_max(x), lambda x, y: [max(x)]),
    "vec_logsumexp": (lambda x, y: pythonLib.vec_logsumexp(x),
                      lambda x, y: [math.log(sum(math.exp(e) for e in x))]),
    "vec_zip_add": (pythonLib.vec_zip_add, lambda x, y: [p + q for p, q in zip(x, y)]),
    "vec_zip_sub": (pythonLib.vec_zip_sub, lambda x, y: [p - q for p, q in zip(x, y)]),
    "vec_zip_mul": (pythonLib.vec_zip_mul, lambda x, y: [p * q for p, q in zip(x, y)]),
    "vec_zip_div": (pythonLib.vec_zip_div, lambda x, y: [p / q for p, q in zip(x, y)]),
    "vec_slice": (lambda x, y: pythonLib.vec_slice(x, 1, 3), lambda x, y: x[1:3]),
  }
  for name, (f, want) in cases.items():
    w = want(a, b)
    lst = f(a, b)
    lst = lst if isinstance(lst, list) else [lst]
    if len(lst) != len(w) or not all(same_value(p, q) for p, q in zip(lst, w)):
      fail("pythonLib." + name + " on lists = " + repr(lst) + ", want " + repr(w))
    at = torch.tensor(a, dtype=torch.float64, requires_grad=True)
    for second in (torch.tensor(b, dtype=torch.float64), b):  # tensor/tensor, tensor/list
      r = f(at, second)
      if not torch.is_tensor(r):
        fail("pythonLib." + name + " returned " + type(r).__name__ + " for a tensor argument")
        continue
      got = r.reshape(-1).tolist()
      if len(got) != len(w) or not all(same_value(p, q) for p, q in zip(got, w)):
        fail("pythonLib." + name + " on tensors = " + repr(got) + ", want " + repr(w))
      if not r.requires_grad:
        fail("pythonLib." + name + ": autograd graph severed")
  for empty, want in ((pythonLib.vec_sum, 0.0), (pythonLib.vec_max, -math.inf),
                      (pythonLib.vec_logsumexp, -math.inf)):
    for e in ([], torch.zeros(0, dtype=torch.float64)):
      if not same_value(empty(e), want):
        fail("pythonLib." + empty.__name__ + "(empty) = " + repr(empty(e)))
  try:
    pythonLib.vec_slice([1.0, 2.0], 0, 3)
    fail("pythonLib.vec_slice read past the end without raising")
  except IndexError:
    pass

  # logsumexp: the log-space enumerated sum. The gradient w.r.t. each element
  # is its softmax weight; a severed inner log/exp leaves only the max
  # element's constant 1.
  xs = [-1.0, -2.5, 0.3]
  ref = pythonLib.logsumexp(xs)
  ts = [torch.tensor(v, dtype=torch.float64, requires_grad=True) for v in xs]
  r = pythonLib.logsumexp(ts)
  if not torch.is_tensor(r) or not r.requires_grad:
    fail("pythonLib.logsumexp: autograd graph severed")
  else:
    if not same_value(r, ref):
      fail("pythonLib.logsumexp: tensor arm " + repr(as_float(r)) + " != float arm " + repr(ref))
    gs = torch.autograd.grad(r, ts, allow_unused=True)
    for v, g in zip(xs, gs):
      g = 0.0 if g is None else g
      want = math.exp(v - ref)
      if not same_value(g, want, rel=1e-9):
        fail("pythonLib.logsumexp: d/dx(" + repr(v) + ") = " + repr(as_float(g)) + ", softmax weight is " + repr(want))
  # Mixed python floats and tensors (a folded constant among live terms), and
  # an all-impossible (-inf) axis, must both still answer.
  r = pythonLib.logsumexp([-math.inf, torch.tensor(-1.0, dtype=torch.float64)])
  if not same_value(r, -1.0):
    fail("pythonLib.logsumexp([-inf, t(-1)]) = " + repr(as_float(r)))
  r = pythonLib.logsumexp([torch.tensor(-math.inf, dtype=torch.float64)] * 2)
  if float(r) != -math.inf:
    fail("pythonLib.logsumexp([t(-inf)] * 2) = " + repr(as_float(r)))

  # safe_div: the gradient flows through both operands, and the tensor arm
  # agrees with the float arm, a zero divisor included (IEEE, not a raise).
  for a, b in [(0.37, 2.5), (-1.5, 0.25), (1.0, 0.0), (-1.0, -0.0), (0.0, 0.0)]:
    ref = pythonLib.safe_div(a, b)
    at = torch.tensor(a, dtype=torch.float64, requires_grad=True)
    bt = torch.tensor(b, dtype=torch.float64, requires_grad=True)
    r = pythonLib.safe_div(at, bt)
    where = "pythonLib.safe_div(" + repr(a) + ", " + repr(b) + ")"
    if not same_value(r, ref):
      fail(where + ": tensor arm " + repr(as_float(r)) + " != float arm " + repr(ref))
    if not torch.is_tensor(r) or not r.requires_grad:
      fail(where + ": autograd graph severed")
    elif b != 0:
      ga, gb = torch.autograd.grad(r, (at, bt))
      if not same_value(ga, 1 / b, rel=1e-9) or not same_value(gb, -a / b ** 2, rel=1e-9):
        fail(where + ": gradient " + repr((as_float(ga), as_float(gb))) + " != " + repr((1 / b, -a / b ** 2)))

def batched_dtype():
  import torch
  import pythonLib
  import pythonLibBatched as B
  if torch.get_default_dtype() != torch.float32:
    fail("probe precondition: torch's global default dtype is already " + str(torch.get_default_dtype()))
  # Materialising a python float anywhere must not truncate it.
  x = 0.1 + 1e-12   # distinguishable from 0.1 in float64, not in float32
  checks = {
    "astensor(x)": lambda: B.astensor(x),
    "_pack([x, x])": lambda: B._pack([x, x]),
    "where_anchored(True, x, 0.0)": lambda: B.where_anchored(True, x, 0.0),
    "where_anchored(False, 0.0, x)": lambda: B.where_anchored(False, 0.0, x),
    "tensor_sum([x, t(x)])": lambda: B.tensor_sum([x, torch.tensor(x, dtype=torch.float64)]),
    "tensor_sum([])": lambda: B.tensor_sum([]),
    "tensor_logsumexp([])": lambda: B.tensor_logsumexp([]),
    "poison()": lambda: B.poison(),
    "rand(3)": lambda: B.rand(3),
    "randn(3)": lambda: B.randn(3),
    "log_density_uniform(x)": lambda: B.log_density_uniform(x),
    "log_cumulative_uniform(x)": lambda: B.log_cumulative_uniform(x),
    "log_density_normal(x)": lambda: B.log_density_normal(x),
    "log_cumulative_normal(x)": lambda: B.log_cumulative_normal(x),
  }
  for what, mk in checks.items():
    try:
      t = mk()
    except Exception as ex:
      fail("pythonLibBatched." + what + " raised " + repr(ex))
      continue
    if not torch.is_tensor(t):
      fail("pythonLibBatched." + what + " returned " + type(t).__name__)
    elif t.dtype != torch.float64:
      fail("pythonLibBatched." + what + " is " + str(t.dtype) + ", not float64")
  if hasattr(B, "where_anchored"):
    # A boolean or integer select stays boolean/integer ...
    if B.where_anchored(True, True, False).dtype != torch.bool:
      fail("pythonLibBatched.where_anchored on bool arms is not bool")
    if B.where_anchored(True, 3, 4).dtype != torch.int64:
      fail("pythonLibBatched.where_anchored on int arms is not int64")
    # ... and a live tensor arm is never promoted: the net's dtype is its own.
    if B.where_anchored(True, torch.tensor([1.0], dtype=torch.float32), 0.5).dtype != torch.float32:
      fail("pythonLibBatched.where_anchored promoted a float32 tensor arm")
  # A select between function values answers by selecting the applied results
  # (task batched-select-between-functions-raises); unit leaves select to unit.
  g = B.where_anchored(torch.tensor([True, False]), (lambda v: v + 1.0), (lambda v: v * 2.0))
  if not callable(g) or g(3.0).tolist() != [4.0, 6.0]:
    fail("pythonLibBatched.where_anchored over two closures did not select the applied results")
  u = B.where_anchored(torch.tensor([True, False]), B.T(None, 1.0), B.T(None, 2.0))
  if u.t1 is not None or u.t2.tolist() != [1.0, 2.0]:
    fail("pythonLibBatched.where_anchored over tuples holding unit did not select leafwise")
  # A reduction whose elements mix a 0-d constant and a [B] batch broadcasts
  # the constant (task batched-reduction-over-constant-and-batched-elements-fails).
  t = B.tensor_sum([torch.tensor(0.25, dtype=torch.float64), torch.tensor([1.0, 2.0], dtype=torch.float64)])
  if t.tolist() != [1.25, 2.25]:
    fail("pythonLibBatched.tensor_sum([t(0.25), t([1, 2])]) = " + repr(t))
  if hasattr(B, "split_retry"):
    # The per-structure split (task batched-value-dependent-structure-select):
    # a mixed condition re-runs the kernel per half, every leaf of every
    # argument sliced, and scatters the halves back into input order, keeping
    # the autograd graph.
    calls = []
    def kernel(s, w):
      calls.append(len(s.t1))
      if B.split_uniform(s.t1):
        return B.T(s.t2 * w, 1)
      return B.T(s.t2 * 0.0 - w, 0)
    w = torch.tensor(2.0, dtype=torch.float64, requires_grad=True)
    s = B.T(torch.tensor([True, False, True]), torch.tensor([1.0, 2.0, 3.0], dtype=torch.float64))
    r = B.split_retry(kernel, s, w)
    if r.t1.tolist() != [2.0, -2.0, 6.0] or r.t2.tolist() != [1, 0, 1] or sorted(calls) != [1, 2, 3]:
      fail("pythonLibBatched.split_retry gave " + repr((r.t1, r.t2, calls)))
    r.t1.sum().backward()
    if w.grad is None or float(w.grad) != 3.0:
      fail("pythonLibBatched.split_retry lost the gradient: " + repr(w.grad))
  if hasattr(B, "gen_branch"):
    # The generate split (task batched-value-dependent-recursion): each arm
    # runs once, on its half, with its free values sliced and its batch size
    # the half's; a shared value passes through; an empty half never runs.
    seen = []
    def then_arm(n, v, w):
      seen.append(("t", n))
      return v * w
    def else_arm(n, v, w):
      seen.append(("f", n))
      return torch.zeros(n, dtype=torch.float64) - w
    w = torch.tensor(2.0, dtype=torch.float64, requires_grad=True)
    v = torch.tensor([1.0, 2.0, 3.0], dtype=torch.float64)
    r = B.gen_branch(torch.tensor([True, False, True]), 3, then_arm, else_arm, v, w)
    if r.tolist() != [2.0, -2.0, 6.0] or sorted(seen) != [("f", 1), ("t", 2)]:
      fail("pythonLibBatched.gen_branch gave " + repr((r, seen)))
    r.sum().backward()
    if w.grad is None or float(w.grad) != 3.0:
      fail("pythonLibBatched.gen_branch lost the gradient: " + repr(w.grad))
    seen.clear()
    B.gen_branch(torch.tensor([False, False]), 2, then_arm, else_arm, v[:2], 1.0)
    B.gen_branch(True, 2, then_arm, else_arm, v[:2], 1.0)
    if sorted(seen) != [("f", 2), ("t", 2)]:
      fail("pythonLibBatched.gen_branch ran an empty half: " + repr(seen))
  if hasattr(B, "split_branch"):
    # The forward/integrate split at a partial arm (task
    # batched-conditional-evaluates-a-partial-arm): gen_branch without a batch
    # size; an arm never sees an element that does not take it.
    seen = []
    def then_arm(_, v, w):
      seen.append(("t", v.tolist()))
      return v * w
    def else_arm(_, v, w):
      seen.append(("f", v.tolist()))
      return -w
    w = torch.tensor(2.0, dtype=torch.float64, requires_grad=True)
    v = torch.tensor([1.0, 2.0, 3.0], dtype=torch.float64)
    r = B.split_branch(torch.tensor([True, False, True]), then_arm, else_arm, v, w)
    if r.tolist() != [2.0, -2.0, 6.0] or sorted(seen) != [("f", [2.0]), ("t", [1.0, 3.0])]:
      fail("pythonLibBatched.split_branch gave " + repr((r, seen)))
    r.sum().backward()
    if w.grad is None or float(w.grad) != 3.0:
      fail("pythonLibBatched.split_branch lost the gradient: " + repr(w.grad))
    seen.clear()
    B.split_branch(torch.tensor([False, False]), then_arm, else_arm, v[:2], 1.0)
    B.split_branch(True, then_arm, else_arm, v[:2], 1.0)
    if sorted(seen) != [("f", [1.0, 2.0]), ("t", [1.0, 2.0])]:
      fail("pythonLibBatched.split_branch ran an empty half: " + repr(seen))
  if hasattr(B, "table_select"):
    # The flat form of a constant select chain answers in the kind of its
    # values exactly as the chain's where_anchored would.
    if B.table_select(torch.tensor([2, 5]), [0, 2], [0, 1], 2).dtype != torch.int64:
      fail("pythonLibBatched.table_select on int values is not int64")
    t = B.table_select(torch.tensor([2, 5]), [0, 2], [0.5, x], 0.25)
    if t.dtype != torch.float64 or t.tolist() != [x, 0.25]:
      fail("pythonLibBatched.table_select on float values gave " + repr(t))

  # The tensor twins of the scalar library's float-path functions agree with
  # it in value, not merely to float32 precision.
  for name, (_, points) in FLOAT_PATH.items():
    fb = getattr(B, name, None)
    if fb is None:
      continue
    for x in points:
      r = fb(B.astensor(x))
      where = "pythonLibBatched." + name + "(" + repr(x) + ")"
      if torch.is_tensor(r) and r.is_floating_point() and r.dtype != torch.float64:
        fail(where + " is " + str(r.dtype) + ", not float64")
      if not same_value(r, getattr(pythonLib, name)(x)):
        fail(where + " = " + repr(as_float(r)) + ", pythonLib says " + repr(getattr(pythonLib, name)(x)))

  # Generic sweep: whatever a helper is, fed python floats it must not answer
  # a float tensor in anything but float64. A new helper is covered without
  # being listed.
  for name in sorted(public_functions(B)):
    f = getattr(B, name)
    try:
      params = inspect.signature(f).parameters.values()
    except (TypeError, ValueError):
      continue
    required = [p for p in params if p.default is p.empty
                and p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD)]
    if not 1 <= len(required) <= 2:
      continue
    try:
      with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        r = f(*([0.37] * len(required)))
    except Exception:
      continue   # not a float-valued helper
    if torch.is_tensor(r) and r.is_floating_point() and r.dtype != torch.float64:
      fail("pythonLibBatched." + name + " answers python floats in " + str(r.dtype))

{"scalar-coverage": scalar_coverage,
 "scalar-autograd": scalar_autograd,
 "batched-dtype": batched_dtype}[mode]()

if failures:
  print("\n".join(failures))
  sys.exit(1)
