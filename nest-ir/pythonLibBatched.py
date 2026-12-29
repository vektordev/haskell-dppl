# Batched (tensor) runtime library for the PyTorch tensorizer backend
# (design pytorch-tensorizer, milestone M2).
#
# The scalar backend (pythonLib.py) works on Python floats: math.exp, random,
# linked lists, `if`. The batched backend feeds a whole batch of query points
# through branch-free, elementwise code (torch.where instead of `if`), so every
# helper here is the tensor twin of its pythonLib counterpart: the same formula,
# vectorised, taking and returning `[B]`-shaped tensors (scalars broadcast).
#
# Batch layout is structure-of-arrays: fixed tuple structure stays a Python `T`
# object whose leaves are `[B]` tensors, so the tuple helper is shared verbatim
# with the scalar lib.

import math
import struct
import functools
import torch

# --- the runtime's float dtype (task python-codegen-silent-precision-traps) ---
# Every python number this runtime turns into a tensor -- a folded constant arm
# of a select, a packed query sample, an empty reduction's identity, a poison,
# a generate draw -- is made in DTYPE, never in torch's global default dtype.
# That default is float32, and before this every such site silently used it: a
# program whose whole answer the compiler had folded into one constant (an
# exact tail probability, say) came back truncated to ~7 digits while the
# emitted source showed all 16, with no warning anywhere.
#
# float64 is the safe choice (the scalar backends and the interpreter compute
# in double); the price is speed, which a caller who wants float32 can buy back
# by editing this one line. It is deliberately a runtime-local anchor rather
# than torch.set_default_dtype: importing a compiled module must not change the
# dtype of the caller's own networks, and a tensor the caller passes in keeps
# its dtype -- a 0-d constant never promotes a [B] tensor, so a float32
# network's outputs stay float32 wherever they flow. Pinned by
# test/TestPythonPrelude.hs (test/prelude_numerics_probe.py, batched-dtype).
DTYPE = torch.float64

# --- distribution densities / cumulatives (tensor formulas) -----------------
# These are the exact vectorisations of pythonLib's hand-rolled scalar formulas.

def density_uniform(x):
  # 1 on [0,1], 0 elsewhere.
  x = astensor(x)
  return ((x >= 0.0) & (x <= 1.0)).to(_dtype(x))

def cumulative_uniform(x):
  return torch.clamp(astensor(x), 0.0, 1.0)

def density_normal(x):
  x = astensor(x)
  return torch.exp(-(x * x) / 2.0) / math.sqrt(2.0 * math.pi)

# erfc rather than 1 + erf: pythonLib.cumulative_normal says why.
def cumulative_normal(x):
  return torch.special.erfc(-astensor(x) / math.sqrt(2.0)) / 2.0

# Log-space twins (task batched-log-space-density-and-cdf-leaves), computed
# from the formula, never as log(density_...(x)): that underflows to log(0) in
# a deep tail. The normal CDF uses torch's log_ndtr, which is stable in the
# lower tail where every small normal probability lands (pythonLib.
# cumulative_normal says why); below about -38 it stays finite where the
# scalar runtime's log(erfc(..)/2) has already reached -inf.
def log_density_uniform(x):
  x = astensor(x)
  inside = (x >= 0.0) & (x <= 1.0)
  return torch.where(inside, torch.zeros_like(x, dtype=_dtype(x)),
                     torch.full_like(x, -math.inf, dtype=_dtype(x)))

def log_cumulative_uniform(x):
  # + 0.0: log of 1.0 is +0.0 as in the IR; never a negative zero.
  return torch.log(cumulative_uniform(x)) + 0.0

def log_density_normal(x):
  x = astensor(x)
  return -(x * x) / 2.0 - 0.5 * math.log(2.0 * math.pi)

def log_cumulative_normal(x):
  # log_ndtr is -0.0 far in the upper tail; the IR's log of 1.0 is +0.0.
  return torch.special.log_ndtr(astensor(x)) + 0.0

def sign(x):
  return torch.sign(astensor(x))

# --- sampling (batched generate, milestone M4) -------------------------------
# The scalar twins (pythonLib's rand()/randn()) draw one Python float each; here
# every call draws a whole batch at once, shape [n]. A random `if` in generate
# mode becomes the same select machinery as prob/integ (torch.where): both arms
# draw independently for the whole batch, so an element gets one arm's fresh
# draw exactly as the scalar generate's taken branch would -- the untaken arm's
# draw is simply discarded, not reused, so this is a correct (if slightly
# wasteful) elementwise mixture.

def rand(n):
  return torch.rand(n, dtype=DTYPE)

def randn(n):
  return torch.randn(n, dtype=DTYPE)

# --- gradient-safe unsafe ops (double-where masking) -------------------------
# In batched mode both arms of a torch.where run over the whole batch, so an
# unsafe op (log of a non-positive value, division by zero) in an *untaken* arm
# produces a correct-but-discarded value yet a NaN *gradient*: autograd flows
# through the untaken branch, and 0 (the where mask) * inf (the op's derivative
# at the singularity) = NaN, which poisons the whole backward pass. The standard
# fix is the "double where": mask the op's input to a harmless dummy inside its
# safe domain, so its local derivative stays finite; the enclosing where then
# discards the harmless value. The compiler emits these for every OpLog/OpDiv
# (design pytorch-tensorizer, M3). On the taken (in-domain) elements the result
# is identical to the plain op, so forward values are unchanged.

def safe_log(x):
  xt = astensor(x)
  safe = xt > 0
  return torch.where(safe, torch.log(torch.where(safe, xt, torch.ones_like(xt))),
                     torch.full_like(xt, float('-inf')))

def safe_div(a, b):
  bt = astensor(b)
  safe = bt != 0
  return torch.where(safe, astensor(a) / torch.where(safe, bt, torch.ones_like(bt)),
                     torch.full_like(bt, float('nan')))

# --- integer division, remainder and max (task batched-int-mult-inverse-no-intdiv)
# The scalar backends spell OpIntDiv / OpMod as Python's floor `//` and `%`, and
# OpMax as `max`; these are the elementwise forms. multI's inverse divides only
# under its applicability guard (the remainder is zero), and a torch.where
# evaluates every arm, so a zero divisor reaches here on elements that guard
# selects away. It is replaced by 1 there, and that value never survives.

def _nonzero(b):
  return torch.where(b != 0, b, torch.ones_like(b))

def safe_intdiv(a, b):
  if not torch.is_tensor(a) and not torch.is_tensor(b):
    return a // b if b != 0 else a
  return torch.div(torch.as_tensor(a), _nonzero(torch.as_tensor(b)), rounding_mode='floor')

def safe_mod(a, b):
  if not torch.is_tensor(a) and not torch.is_tensor(b):
    return a % b if b != 0 else 0
  return torch.remainder(torch.as_tensor(a), _nonzero(torch.as_tensor(b)))

def elem_max(a, b):
  if not torch.is_tensor(a) and not torch.is_tensor(b):
    return max(a, b)
  at, bt = torch.as_tensor(a), torch.as_tensor(b)
  dt = torch.promote_types(at.dtype, bt.dtype)
  return torch.maximum(at.to(dt), bt.to(dt))

# --- poison: an IRError arm as a selected-away sentinel ----------------------
# A refusal/error arm (IRError) has no batched value; it is emitted as a NaN
# poison constant that the enclosing torch.where selects away on every element
# that does not hit the error. NaN is a constant (no grad), so it never causes a
# NaN gradient the way an unsafe op does; and a poison that *does* survive
# selection into the output shows up as NaN there, caught by the value
# differential (design pytorch-tensorizer, M3).

#
# The poison NaN carries a payload of its own (_POISON_BITS), so the runtime
# NaN guard below can tell an unmasked refusal from a genuine NaN. A genuine
# NaN is an IEEE value the interpreter answers with (a NaN argument, a NaN
# literal, 0/0; principle interpreter-is-the-total-reference-semantics), and
# the batched backend must answer with it too rather than raise (task
# batched-normal-params-nan-guard-raises-where-interpreter-answers). The
# payload sits in the high mantissa bits, so it survives torch.where, a cast
# to float32 and back, negation, and the arithmetic that propagates a NaN
# operand (+, *, /, exp, log, sqrt, pow, sum). Ops that produce a fresh NaN
# instead (torch.maximum, torch.logsumexp) drop it, and a poison through one
# of them comes out as a plain NaN: returned, not raised.
_POISON_BITS = 0x7FFCA00000000000
_POISON_MASK = 0x7FFFF00000000000  # sign ignored, low mantissa bits ignored
_POISON = struct.unpack('<d', struct.pack('<Q', _POISON_BITS))[0]

def poison():
  return torch.tensor(_POISON, dtype=DTYPE)

def _poison_mask(t):
  # Elementwise: which entries of a floating tensor carry the poison payload.
  bits = t.to(torch.float64).view(torch.int64)
  return torch.bitwise_and(bits, _POISON_MASK) == _POISON_BITS

def _is_poison_float(x):
  return math.isnan(x) and (struct.unpack('<Q', struct.pack('<d', x))[0] & _POISON_MASK) == _POISON_BITS

# --- throw (task batched-adt-accessor-unguarded) ----------------------------
# The scalar pythonLib.py's `throw`, defined here for the same reason and with
# the same shape: a field accessor applied to a value built by a sibling
# constructor is a programmer error, and every other runtime says so in the
# compiler's own words (AlgebraicDataTypes.accessorMismatchMessage).
#
# Raising is safe here even though a torch.where evaluates both arms. The
# emitted guard is `if not isinstance(x, Ctor): throw(...)`, which fires only
# where the bare `return x.field` it fronts would already have raised
# AttributeError -- a sibling constructor has no such attribute. So this
# converts an existing crash into a legible one; it never turns a working
# program into a crash.
#
# It is deliberately NOT a poison(). A NaN would make a programmer error
# silent, which is what the shared diagnostic exists to prevent, and an
# unmasked poison is itself the failure mode the runtime NaN guard below was
# added for.

def throw(e):
  raise Exception(e)

# --- runtime poison guard (task batched-adt-cdf-refusal-becomes-nan) --------
# A poison is meant to be selected away by an enclosing torch.where before it
# reaches a caller. That invariant does not always hold: an ADT-valued
# program's cdf() body (SPLL.IRCompiler.compareValueExpr's TADT case -- an ADT
# has no order to integrate along) is an IRError with nothing above it to
# select from, so the poison reaches the top-level return unmasked. Without
# this guard that surfaces as a plain NaN, indistinguishable from a genuine
# floating-point result.
#
# The compiler routes every emitted forward/integrate/generate return through
# this function (SPLL.CodeGenPyTorchBatched.batchedBlock's 'ctx' parameter),
# so a poison reaching any of them raises here instead. Only the poison
# payload raises: a genuine NaN is a value the interpreter answers with, so it
# is returned (task
# batched-normal-params-nan-guard-raises-where-interpreter-answers).
def _has_poison(x):
  if torch.is_tensor(x):
    return x.is_floating_point() and bool(_poison_mask(x).any())
  if isinstance(x, T):
    return _has_poison(x.t1) or _has_poison(x.t2)
  if isinstance(x, float):
    return _is_poison_float(x)
  # int/bool/ADT instances/etc. carry no float to be a poison.
  return False

def _nan_message(ctx):
  return (ctx + ": result is an unmasked poison() -- a refused computation "
    "(most commonly cdf() on an ADT-valued program, which has no order to "
    "integrate along; use p() instead) reaching the output because nothing "
    "selected it away.")

# Under torch.export / torch.compile the eager test above is a data-dependent
# branch (`bool(tensor)`), which export refuses outright
# (GuardOnDataDependentSymNode; task emitted-runtime-differentiability-gaps).
# While tracing, the same check is therefore recorded as a graph assertion
# instead: torch._assert_async(no poison, message) traces to aten._assert_async,
# and the exported or compiled module raises a RuntimeError carrying the same
# message when a poison reaches the return. Eagerly the ValueError path stays:
# on an accelerator _assert_async is a device-side assert, which would take
# down the context rather than raise a catchable error.
def _tracing():
  is_compiling = getattr(getattr(torch, "compiler", None), "is_compiling", None)
  return is_compiling is not None and bool(is_compiling())

def _assert_no_poison_traced(x, msg):
  if torch.is_tensor(x):
    if x.is_floating_point():
      torch._assert_async(torch.logical_not(_poison_mask(x).any()), msg)
  elif isinstance(x, T):
    _assert_no_poison_traced(x.t1, msg)
    _assert_no_poison_traced(x.t2, msg)
  elif isinstance(x, float) and _is_poison_float(x):
    # A python float is a trace-time constant, so this is no data-dependent guard.
    raise ValueError(msg)

def check_result(x, ctx):
  if _tracing():
    _assert_no_poison_traced(x, _nan_message(ctx))
  elif _has_poison(x):
    raise ValueError(_nan_message(ctx))
  return x

# --- elementwise predicates --------------------------------------------------

# Safety margin for isclose's tolerance, in ULPs of the looser operand dtype.
# A witness value is commonly reconstructed by one or more chained
# subtractions (x = observed - y), each losing on the order of one ULP of
# precision relative to the dtype actually in play -- so this has to absorb a
# short chain of those, not just one, while staying far below the magnitude
# of a genuine mismatch (a different branch/constructor, not roundoff).
#
# Calibrated against two corpus pairs that bound it from opposite sides, at
# float32 (eps ~1.19e-7): 'floatEquality' needs a *rejection* at a ~1e-6
# absolute difference around magnitude 0.3 (0.1+0.2 vs 0.299999/0.300001), and
# 'letWitnessedTupleFpUlp'/'letWitnessedEitherFpUlp' need an *acceptance* of a
# ~1.5e-8 subtraction residual around magnitude 0.2-0.9. 8 ULPs sits in that
# window with margin on both sides (~2.9e-7 at magnitude 0.3, comfortably
# under the 1e-6 rejection and comfortably over the 1.5e-8 residual) -- do not
# raise this without rechecking 'floatEquality' can still tell 0.299999/
# 0.300001 apart from 0.3.
_ISCLOSE_ULPS = 8

def isclose(a, b):
  # Elementwise |a - b| <= tol, returning a bool tensor. The tolerance used
  # to be a flat constant copied from pythonLib's scalar float64 tolerance
  # (1e-9), which sits *below one float32 ULP*: the batched runtime packs
  # query samples as float32 by default (see astensor/_pack), so a
  # subtraction-based witness check could never pass there -- task
  # batched-isclose-tolerance-below-float32-ulp. The tolerance here instead
  # tracks the dtype and magnitude actually being compared: a few ULPs of the
  # looser input dtype, scaled by the operands' own magnitude and floored at
  # that dtype's own eps -- not at 1.0, which would hand every sub-unit
  # comparison the same oversized tolerance and blind 'floatEquality' to a
  # genuine ~1e-6 mismatch -- so a near-zero comparison still gets a tolerance
  # rather than one that collapses to exactly zero.
  at = astensor(a)
  bt = astensor(b)
  eps = max(torch.finfo(at.dtype).eps, torch.finfo(bt.dtype).eps)
  scale = torch.maximum(torch.abs(at), torch.abs(bt)).clamp(min=eps)
  tol = _ISCLOSE_ULPS * eps * scale
  # An infinite operand makes the scaled tolerance infinite, which would hold
  # isclose(-inf, 1.0). The scalar runtimes answer False at any infinity
  # (inf - inf is NaN, inf - 1 exceeds a finite tolerance), so an infinite
  # operand is never close (task batched-isclose-holds-at-an-infinity).
  inf = torch.isinf(at) | torch.isinf(bt)
  return (torch.abs(at - bt) <= tol) & ~inf

# --- helpers -----------------------------------------------------------------
# astensor has no leading underscore so `from pythonLibBatched import *` exports
# it: generated code calls it to coerce a Python-bool mask into a broadcastable
# tensor before torch.where.

def astensor(x):
  return x if torch.is_tensor(x) else torch.tensor(float(x), dtype=DTYPE)

def asmask(x):
  # Coerce a torch.where condition to a bool tensor. Tensor comparison results
  # are already bool; a batch-independent Python-bool mask (e.g. a folded
  # constant) becomes a 0-d bool tensor that broadcasts against the arms.
  return x if torch.is_tensor(x) else torch.tensor(bool(x))

def logical_not(x):
  # The emitted form of a boolean `not` (CodeGenPyTorchBatched's OpNot). A
  # batch-independent Python bool (a test of an enumeration loop variable)
  # stays one, so the connectives and selects above it stay Python-level too;
  # torch.logical_not(asmask(x)) would make a 0-d tensor of it, and that op
  # and its allocation run once per enumerated world (task
  # batched-enumeration-rereads-neural-leaf-per-world).
  if isinstance(x, bool):
    return not x
  return torch.logical_not(asmask(x))

def _dtype(x):
  return x.dtype if torch.is_tensor(x) else DTYPE

def _anchor(x):
  # A select arm as a tensor of its own kind: a python float in DTYPE, a bool
  # as bool and an int as int64 (so a boolean or integer select stays one), a
  # tensor untouched.
  if torch.is_tensor(x) or x is None:
    return x
  if isinstance(x, bool):
    return torch.tensor(x)
  if isinstance(x, int):
    return torch.tensor(x, dtype=torch.int64)
  if isinstance(x, float):
    return torch.tensor(x, dtype=DTYPE)
  return x

def _apply_spine(g, a):
  # Apply g to the argument tuple a, whatever g's own arity: a function of k
  # positional parameters takes the first k and the closure it returns takes
  # the rest; given fewer than k, the result waits for the remainder. A
  # function with *args (a select's own closure), or one without __code__,
  # takes them all.
  while True:
    code = getattr(g, '__code__', None)
    if code is None or code.co_flags & 0x04:
      return g(*a)
    k = code.co_argcount
    if k == len(a):
      return g(*a)
    if k > len(a):
      return lambda *b, g=g, a=a: _apply_spine(g, a + b)
    g, a = g(*a[:k]), a[k:]

def where_anchored(c, t, f):
  # The emitted form of every value-dependent select (CodeGenPyTorchBatched's
  # torchWhere). torch.where on two python-float arms has no dtype anchor and
  # builds its result in torch's global default dtype -- float32 -- which is
  # how a folded tail constant lost half its digits.
  #
  # Two tuple arms select per leaf (task batched-guarded-select-over-tuple-
  # result). distributeSelects splits a select whose arm is syntactically a
  # tuple at compile time; an arm that only evaluates to one -- a variable
  # (CSE, a hoisted structural block `_hsN`), a call, a tuple constant -- is
  # invisible to it and reaches here as a whole T. Both arms are evaluated
  # already, so selecting leaf by leaf is the same value.
  if callable(t) and callable(f):
    # A select between two function values: select the applied results.
    # Both arms run, as for every select here (task
    # batched-select-between-functions-raises).
    # The call site may pass a whole curried spine at once (the backend
    # uncurries a literal `\x -> \y -> ..` into `lambda x, y:`), while the
    # other arm takes fewer arguments and returns a closure for the rest
    # (task arrow-lifted-mixture-for-function-values), so each arm is applied
    # through _apply_spine rather than given every argument in one call.
    return lambda *a: where_anchored(c, _apply_spine(t, a), _apply_spine(f, a))
  if t is None and f is None:
    return None  # unit (VUnit) in a tuple leaf: nothing to select
  if isinstance(t, T) and isinstance(f, T):
    m = asmask(c)
    return T(where_anchored(m, t.t1, f.t1), where_anchored(m, t.t2, f.t2))
  if isinstance(t, list) and isinstance(f, list) and len(t) == len(f):
    # A list-valued (Tensor[n]) arm: select element by element.
    return [where_anchored(c, a, b) for a, b in zip(t, f)]
  if isinstance(c, bool):
    picked = _pick_static(c, t, f)
    if picked is not None:
      return picked
  return torch.where(asmask(c), _anchor(t), _anchor(f))

_KIND = {bool: 0, int: 1, float: 2}

def _kind(x):
  # bool < int < float, the order torch's type promotion widens along.
  if torch.is_tensor(x):
    if x.dtype == torch.bool:
      return 0
    return 2 if x.is_floating_point() else 1
  return _KIND.get(type(x))

def _pick_static(c, t, f):
  # A Python-bool condition selects one arm for the whole batch, so the
  # torch.where is only needed for the shape and dtype it would give the
  # result. Return the picked arm itself where that is provably the same
  # value torch.where(c, _anchor(t), _anchor(f)) gives, else None (and the
  # caller falls back to the torch.where). Two cases are exact:
  #   - both arms Python scalars of one kind: the result is _anchor(picked);
  #   - the picked arm a tensor of rank >= 1 and the other arm a Python
  #     scalar of no wider kind, or a tensor of the same shape and dtype:
  #     a dimensioned tensor's dtype wins over a same-or-narrower-kind
  #     0-d operand, and the result shape is the picked arm's.
  a, o = (t, f) if c else (f, t)
  ka, ko = _kind(a), _kind(o)
  if ka is None or ko is None:
    return None
  if not torch.is_tensor(a):
    if not torch.is_tensor(o):
      return _anchor(a) if ka == ko else None
    # A Python scalar against a dimensioned tensor of no narrower kind: the
    # select is that scalar broadcast to the tensor's shape and dtype.
    if o.dim() >= 1 and ka <= ko:
      return torch.full_like(o, a)
    return None
  if a.dim() == 0:
    return None
  if torch.is_tensor(o):
    return a if (o.shape == a.shape and o.dtype == a.dtype) else None
  return a if ko <= ka else None

def table_select(x, keys, vals, default):
  # A constant lookup table, the emitted form of a select chain
  # `x == keys[0] ? vals[0] : x == keys[1] ? vals[1] : .. : default`
  # (CodeGenPyTorchBatched's tableSelect; task
  # batched-table-domain-lookup-nests-v-deep). The first matching key wins, as
  # in the chain, and no match gives the default. One broadcast comparison
  # against a [n] key tensor instead of n nested torch.wheres, which put one
  # bracket per key on the line and failed import past ~200 keys. The result
  # has the kind of `default`, as where_anchored's _anchor would give it.
  xt = torch.as_tensor(x)
  kt = torch.tensor(keys, device=xt.device)
  if isinstance(default, bool):
    dt = torch.bool
  elif isinstance(default, int):
    dt = torch.int64
  else:
    dt = DTYPE
  vt = torch.tensor(list(vals) + [default], dtype=dt, device=xt.device)
  hit = xt.unsqueeze(-1) == kt
  idx = torch.where(hit.any(-1), hit.long().argmax(-1), len(keys))
  return vt[idx]

# --- neural: gather a per-element logit slot ---------------------------------
# A neural read-logits network reads `logits[sample]`: for each batch element, the logit
# slot selected by that element's (integer) sample. `out` is the [B, n] logit
# tensor, `idx` a [B] integer tensor; the result is the [B] tensor of selected
# logits. (A constant slot is emitted inline as out[..., i]; this handles the
# data-dependent index.)
#
# The index is clamped into range, for the same reason `safe_log`/`safe_div`
# mask their inputs: under select semantics both arms of a `torch.where` are
# evaluated, so an element whose index is out of range (the residual `c - a` in
# MNIST addition, for digit pairs that do not sum to `c`) still reaches this
# gather even though `is_member` will mask its value away. Without the clamp,
# such an element either indexes out of bounds and raises -- taking down a whole
# batch because of a value nothing reads -- or, for a negative index, silently
# wraps around and reads the wrong logit. The clamped read is discarded by the
# enclosing `where`, exactly like a masked `safe_log`.

def nn_gather(out, idx):
  # A Python-int index (an enumeration loop variable, or a literal) reads one
  # column by basic indexing: a view, one op, where the tensor path below
  # builds an index tensor, clamps it and gathers (task
  # batched-enumeration-rereads-neural-leaf-per-world -- a leaf decode inside
  # an enumeration loop runs once per world, so its constant cost multiplies).
  if isinstance(idx, int):
    return out[..., min(max(int(idx), 0), out.shape[-1] - 1)]
  idx_t = idx.long() if torch.is_tensor(idx) else torch.tensor(int(idx))
  idx_t = idx_t.clamp(0, out.shape[-1] - 1)
  if idx_t.dim() == 0:
    return out[..., idx_t]
  # A batch-shared output (one [V] vector, the network applied to a batch-
  # uniform input) read at a per-element index.
  if out.dim() == 1:
    return out[idx_t]
  return out[torch.arange(out.shape[0]), idx_t]

def categorical_index(u, out, start, n):
  # Inverse-CDF categorical draw backing IR's BCategoricalIndex (task
  # neural-categorical-sampler-nests-v-deep), one per batch position: u is a
  # [B] uniform draw, out the [B, N] logit tensor, and the result the [B]
  # integer index k of the smallest cumulative weight of out[..., start:start+n]
  # exceeding u times the row's total, clamped to n - 1. One cumsum over the
  # slice, instead of the n-arm torch.where cascade the if-chain lowered to.
  if isinstance(out, (list, tuple, InferenceList)):
    # Weights given as a list (a BTensor's list of [B] tensors and floats, or
    # a cons list) stack into the [B, N] tensor (task
    # batched-categorical-index-over-batched-weights-fails).
    out = torch.stack(torch.broadcast_tensors(*[astensor(w) for w in out]), -1)
  seg = out[..., start:start + n]
  c = seg.cumsum(-1)
  target = astensor(u) * c[..., -1]
  below = (c <= target.unsqueeze(-1)).sum(-1)
  return below.clamp(max=n - 1)

# --- enumeration membership -------------------------------------------------
# `x in {vals}` as an elementwise [B] bool mask (e.g. "is the residual c - a a
# valid digit?" in MNIST addition). x is evaluated once by the caller and passed
# in; vals is the compile-time-unrolled enumeration.

def is_member(x, vals):
  # A batch-independent x (a Python number: an enumeration loop variable or a
  # literal) is a plain membership test, and its Python-bool answer lets
  # where_anchored pick its arm without a torch.where (see nn_gather).
  if isinstance(x, (bool, int, float)):
    return x in vals
  xt = astensor(x)
  mask = torch.zeros_like(xt, dtype=torch.bool)
  for v in vals:
    mask = mask | (xt == v)
  return mask

# --- tensors (design ir-tensor-values) --------------------------------------
# A rank-1 tensor reaches emitted batched code as a Python list of [B] tensors
# -- one entry per element of a statically-known extent E. The list is what a
# BMap produces, because a map's body is arbitrary IR that has to be evaluated
# once per element; the vectorization opportunity is in the *consumers* below,
# which stack the list into one [E, B] tensor and run a single kernel over it
# instead of E-1 sequential ones.
#
# That stack is the "tensor of primitive lowers to a real tensor"
# specialization: here an element is a [B] tensor, so it always applies. A
# zero-extent axis reduces to the operator identity, and a lone element needs
# no stack at all.

def _tensor_stack(xs):
  # [E, B] from a list of [B] tensors. Elements that are Python scalars (a
  # folded constant arm) are broadcast up against the tensor elements, so a
  # partially-folded axis still stacks. So are 0-d tensors: an element that is
  # batch-independent (a map over an enumeration domain whose body reads only
  # the domain constant) is a 0-d tensor next to its siblings' [B] ones.
  if _uniform(xs):
    return torch.stack(xs)
  ts = [x for x in xs if torch.is_tensor(x)]
  if not ts:
    if all(isinstance(x, bool) for x in xs):
      return torch.tensor(xs)
    return torch.stack([astensor(x) for x in xs])
  ref = ts[0]
  dt = ref.dtype
  for t in ts[1:]:
    dt = torch.promote_types(dt, t.dtype)
  shape = torch.broadcast_shapes(*[t.shape for t in ts])
  return torch.stack([x.to(dt).expand(shape) if torch.is_tensor(x)
                      else torch.full(shape, float(x), dtype=dt, device=ref.device)
                      for x in xs])

def _uniform(xs):
  # Every element a tensor of one shape and dtype: the common case (an axis of
  # [B] masses), which stacks as it stands, without the per-element promote,
  # broadcast and expand of the general path.
  # A plain loop over isinstance: this runs once per enumerated world in
  # tensor_index, so the per-element cost matters.
  x0 = xs[0]
  if not isinstance(x0, torch.Tensor):
    return False
  shape, dt = x0.shape, x0.dtype
  for x in xs:
    if not isinstance(x, torch.Tensor) or x.dtype != dt or x.shape != shape:
      return False
  return True

def _uniform_tensors(xs):
  # Every tensor element of one shape and dtype, Python values aside.
  shape = dt = None
  for x in xs:
    if isinstance(x, torch.Tensor):
      if dt is None:
        shape, dt = x.shape, x.dtype
      elif x.dtype != dt or x.shape != shape:
        return False
  return True

def tensor_sum(xs):
  if not xs:
    return torch.tensor(0.0, dtype=DTYPE)
  if len(xs) == 1:
    # 0.0 + x, as the IR's sum is: a negative zero becomes 0.0.
    return xs[0] + 0.0
  # Python values in the axis (a term a constant guard zeroed, task
  # grid-constraint-network-enumerated-jointly) are added as one Python sum
  # rather than each broadcast to a [B] row and stacked; an axis of Python
  # values alone sums to a Python value, the same for the whole batch.
  ts = [x for x in xs if isinstance(x, torch.Tensor)]
  if len(ts) < len(xs) and _uniform_tensors(ts) and all(isinstance(x, (int, float)) for x in xs if not isinstance(x, torch.Tensor)):
    c = float(sum(x for x in xs if not isinstance(x, torch.Tensor)))
    if not ts:
      return c
    t = ts[0] if len(ts) == 1 else torch.stack(ts).sum(0)
    return t if c == 0.0 else t + c
  return _tensor_stack(xs).sum(0)

def tensor_logsumexp(xs):
  if not xs:
    return torch.tensor(-math.inf, dtype=DTYPE)
  if len(xs) == 1:
    return xs[0]
  return torch.logsumexp(_tensor_stack(xs), 0)

def tensor_index(xs, idx):
  # Read one element per batch position: xs is the axis (length E, each [B]),
  # idx a [B] integer tensor choosing which element each position reads. One
  # gather over the [E, B] stack, rather than an E-arm torch.where cascade that
  # evaluates every arm.
  #
  # The index is clamped for the same reason nn_gather's is: under select
  # semantics an out-of-range position still reaches this read even though the
  # enclosing mask discards its value.
  if not xs:
    raise Exception("tensor_index on a zero-extent axis")
  # A Python-int index (a batch-independent position, e.g. computed from an
  # enumeration loop variable) over a uniform axis reads that element itself:
  # the stack-and-gather below would give the same values, at the cost of a
  # stack of the whole axis per read (task
  # batched-enumeration-rereads-neural-leaf-per-world).
  #
  # It reads the element itself on more axes than uniform ones (task
  # grid-constraint-network-enumerated-jointly): a nested axis, a table over
  # several enumerated variables, whose elements are the inner lists; and an
  # element that is a Python value (an enumeration domain's constant, a zero
  # entry of a table next to [B] tensors), which the stack would only have
  # broadcast to a [B] row of that same value. A tensor element is read as it
  # stands when its tensor siblings share its shape and dtype, which is all
  # the stack would change.
  if isinstance(idx, int):
    x = xs[min(max(int(idx), 0), len(xs) - 1)]
    if not isinstance(x, torch.Tensor) or _uniform_tensors(xs):
      return x
  if isinstance(xs[0], T):
    # An axis of tuples is read leaf by leaf (structure of arrays): each
    # component axis is an axis of its own, and the read tuple is rebuilt.
    return T(tensor_index([x.t1 for x in xs], idx),
             tensor_index([x.t2 for x in xs], idx))
  stacked = _tensor_stack(xs)
  idx_t = idx.long() if torch.is_tensor(idx) else torch.tensor(int(idx))
  idx_t = idx_t.clamp(0, stacked.shape[0] - 1)
  # A 1-D stack is an axis of batch-independent constants (every element was a
  # Python scalar, e.g. the value table a categorical draw's slot is mapped
  # through, task neural-categorical-sampler-nests-v-deep): there is no batch
  # axis to gather along, and a [B] index is a plain lookup into it.
  if idx_t.dim() == 0 or stacked.dim() == 1:
    return stacked[idx_t]
  return stacked.gather(0, idx_t.unsqueeze(0).expand(1, stacked.shape[1])).squeeze(0)

# --- tuple (structure-of-arrays leaf carrier) --------------------------------
# Identical to pythonLib.T; a fixed tuple whose leaves are [B] tensors.

# --- ANY (design heterogeneous-batch-inference, Component 3/M4) -------------
# ANY-ness is a structural marker, exactly like a list length or a constructor
# tag (M1/M2): whether a given slot of the sample is a wildcard is part of its
# bucket *signature*, so within one bucket a slot is either always-ANY or
# always-concrete, never a per-element mix. That is what lets `isAny` answer a
# plain Python bool (no per-element mask tensor needed) and what lets `signature`
# below key on it the same way it already keys on length/tag. Mirrors
# pythonLib.py's two ANY spellings exactly, so a sample built by the scalar
# value renderer ('SPLL.CodeGenPyTorch.pyVal') is valid batched-sample syntax
# unchanged: a bare wildcard is the string "ANY" (`pyVal VAny`), a wildcard
# list is 'AnyInferenceList()' (`pyVal (VList AnyList)`).
#
# The one exception is a *mixed* scalar leaf (task batched-compiles-compound-
# guesswho-posterior): `bucketed` merges samples whose signatures differ only
# in which scalar leaves are ANY, and packs such a leaf as a [B] tensor whose
# ANY rows hold another row's value, with the per-element mask attached as
# `any_mask`. `isAny` answers that mask, and the compiler emits every ANY test
# so that a mask runs both arms and merges them (`any_merge`).

def isAny(x):
  if torch.is_tensor(x):
    m = getattr(x, 'any_mask', None)
    return False if m is None else m
  if x == "ANY":
    return True
  if isinstance(x, AnyInferenceList):
    return True
  return False

def any_merge(m, a, b):
  # The two arms of an ANY test that answered the mask `m`, per element:
  # the ANY arm `a` where m holds, the value arm `b` elsewhere. Both arms are
  # the same structure (the IR's two arms have one type); a leaf of rank > 1
  # (a [B, ...] value) broadcasts the mask over its trailing axes.
  if isinstance(a, T) and isinstance(b, T):
    return T(any_merge(m, a.t1, b.t1), any_merge(m, a.t2, b.t2))
  if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
    return [any_merge(m, x, y) for x, y in zip(a, b)]
  if a is None and b is None:
    return None
  ta, tb = _anchor(a), _anchor(b)
  if not (torch.is_tensor(ta) and torch.is_tensor(tb)):
    raise MixedAnyUnsupported("any_merge: arms of kind " + type(a).__name__ + ", " + type(b).__name__)
  mm = m
  rank = max(ta.dim(), tb.dim())
  if rank > 1:
    mm = m.reshape(m.shape + (1,) * (rank - 1))
  return torch.where(mm, ta, tb)

def any_cond(c, t, f):
  # An ANY test in expression position, its arms as thunks: a Python bool
  # runs the arm it takes, a mask runs both and merges them.
  if c is True:
    return t()
  if c is False:
    return f()
  return any_merge(c, t(), f())

def eq(o1, o2):
  # A nested ANY is a wildcard (matches anything at that position) -- the
  # bucket-uniform counterpart of pythonLib.py's eq(). A *bare* top-level ANY
  # is never compared this way: it is intercepted by a structural isAny check
  # upstream (mirrors 'SPLL.IRCompiler.mkDeepAnyCheck'/'tolerateAny'), the same
  # invariant the scalar/interpreter backends already rely on.
  a1, a2 = isAny(o1), isAny(o2)
  if a1 is True or a2 is True:
    return True
  if a1 is False and a2 is False:
    return o1 == o2
  # A mixed leaf: the wildcard rows match, the others compare.
  r = asmask(o1 == o2)
  for a in (a1, a2):
    if a is not False:
      r = r | a
  return r

class T:
  def __init__(self, t1, t2):
    self.t1 = t1
    self.t2 = t2

  def __eq__(self, other):
    # Structure-of-arrays tuple equality is elementwise: two batches of tuples
    # are equal per element iff every leaf is. Returns a [B] bool tensor (the
    # leaves recurse through this method for nested tuples). A leaf that is a
    # bucket-uniform ANY wildcard (M4) compares equal via 'eq' rather than
    # torch's own (possibly erroring) comparison against a non-tensor.
    if not isinstance(other, T):
      return NotImplemented
    return eq(self.t1, other.t1) & eq(self.t2, other.t2)

  # Componentwise (dominance) order, as the scalar runtimes' tuples and the IR's
  # OpLessThan/OpGreaterThan define it: elementwise over the batch, nested
  # tuples recurse through these.
  def __lt__(self, other):
    if not isinstance(other, T):
      return NotImplemented
    return (self.t1 < other.t1) & (self.t2 < other.t2)

  def __gt__(self, other):
    if not isinstance(other, T):
      return NotImplemented
    return (self.t1 > other.t1) & (self.t2 > other.t2)

  def __getitem__(self, index):
    if index == 0:
      return self.t1
    if index == 1:
      return self.t2
    raise ValueError("Tuple only has index 0 and 1")

# --- structure-of-arrays lists (heterogeneous batching, M1) ------------------
# Design heterogeneous-batch-inference, Component 1. A batched list sample is a
# fixed-length linked list -- the same shape as pythonLib's InferenceList --
# whose *leaves* are [B] tensors. That representation is only well-defined when
# every sample in the batch has the same structure, which is exactly what the
# bucketing wrapper below guarantees: the batch is partitioned by structural
# signature first, so within one kernel call the list length (and any nested
# tuple/list shape) is a compile-time-uniform Python fact, and the emitted
# structural `if`s stay ordinary Python control flow over SoA data.

class InferenceList:
  def __init__(self, value=None):
    return NotImplemented

  def __len__(self):
    cnt = 0
    curr = self
    while curr is not None and isinstance(curr, ConsInferenceList):
      cnt += 1
      curr = curr.next
    return cnt

  def __iter__(self):
    curr = self
    while curr is not None and isinstance(curr, ConsInferenceList):
      yield curr.value
      curr = curr.next

  def __getitem__(self, index):
    # The emitted constant-slot read is `xs[..., k]` (a logit tensor's last
    # axis); on a cons list the leading Ellipsis is a no-op and k is the
    # list index (task batched-blistindex-reads-a-cons-list-as-a-tensor).
    if isinstance(index, tuple) and len(index) == 2 and index[0] is Ellipsis:
      index = index[1]
    if isinstance(index, slice):
      # Tail lists only, as in pythonLib: sample[1:] is the tail.
      if index.start > 0 and (index.stop == -1 or index.stop is None) and (index.step == 1 or index.step is None):
        # Walking past the end raises, as the interpreter's "tail of an
        # empty list" does (task python-empty-list-head-and-tail-answer-none).
        current = self
        for _ in range(index.start):
          if isinstance(current, EmptyInferenceList) or current is None:
            raise IndexError("tail of an empty list")
          current = current.next
        return current
      raise IndexError("Slices may only be used for tail lists")
    if index < 0:
      # Only a negative index needs the length; a non-negative one walks
      # (O(index), not O(n)) and fails when the Cons chain ends first.
      index += len(self)
      if index < 0:
        raise IndexError("InferenceList index out of range")
    current = self
    for _ in range(index):
      if not isinstance(current, ConsInferenceList):
        raise IndexError("InferenceList index out of range")
      current = current.next
    if not isinstance(current, ConsInferenceList):
      raise IndexError("InferenceList index out of range")
    return current.value

  def __eq__(self, other):
    # Length disagreement is a *structural* fact, uniform across the bucket, so
    # it answers with a plain Python bool (which `asmask` broadcasts). Equal
    # lengths compare elementwise through the leaves via 'eq' (M4: a leaf may be
    # a bucket-uniform ANY wildcard), giving a [B] bool tensor. `sample ==
    # EmptyInferenceList()` -- the emptiness probe the compiler emits --
    # therefore always lands in the Python-bool case.
    #
    # An ANY tail matches the rest of the other list, whatever its length, as in
    # pythonLib.py and the interpreter: head's inverse queries
    # Cons(x, AnyInferenceList()) against a constant list (task
    # batched-refuses-list-constants-with-data; the scalar twin was task
    # python-list-eq-any-tail-not-wildcard). Where the tail sits is structure
    # too, so this stays a Python-bool decision until the leaves are compared.
    if not isinstance(other, InferenceList):
      return NotImplemented
    acc = True
    a, b = self, other
    while True:
      if isinstance(a, AnyInferenceList) or isinstance(b, AnyInferenceList):
        return acc
      a_cons, b_cons = isinstance(a, ConsInferenceList), isinstance(b, ConsInferenceList)
      if not (a_cons and b_cons):
        return acc if a_cons == b_cons else False
      acc = eq(a.value, b.value) if acc is True else (acc & eq(a.value, b.value))
      a, b = a.next, b.next

  def prepend(self, value):
    return ConsInferenceList(value, self)

class EmptyInferenceList(InferenceList):
  def __init__(self):
    self.next = None
    self.value = None

# A whole list that is a wildcard (design heterogeneous-batch-inference, M4):
# the batched twin of pythonLib.py's AnyInferenceList, matching its shape (no
# `.next`/`.value`) so 'pyVal (VList AnyList)' -- "AnyInferenceList()" -- is
# valid syntax against this library unchanged. Bucketed like any other shape
# ('signature' below); never iterated (nothing this length-0-looking, so a
# stray '==' against a concrete list falls through 'InferenceList.__eq__''s
# length check rather than an 'isAny' short-circuit -- reachable only if a
# comparison skips the compiler's own isAny guard, the same backstop
# 'pythonLib.py' documents for its own AnyInferenceList).
class AnyInferenceList(InferenceList):
  def __init__(self):
    self.next = None
    self.value = None

class ConsInferenceList(InferenceList):
  def __init__(self, value, tail):
    self.value = value
    self.next = tail

# A constant value too deeply nested to spell inline (a wide right-nested
# tuple, a deep recursive ADT value): the emitter writes it in postfix, a flat
# list of leaves and nest_ctor(cls, k) markers, and this rebuilds it, so the
# emitted line nests no deeper than the list (SPLL.PythonNesting.valueNesting,
# task python-nesting-limits-stress-test).
class nest_ctor:
  def __init__(self, cls, k):
    self.cls = cls
    self.k = k

def nest_build(ops):
  stack = []
  for op in ops:
    if isinstance(op, nest_ctor):
      args = stack[len(stack) - op.k:] if op.k else []
      del stack[len(stack) - op.k:]
      stack.append(op.cls(*args))
    else:
      stack.append(op)
  return stack[0]

def toList(xs):
  back = EmptyInferenceList()
  for x in reversed(list(xs)):
    back = ConsInferenceList(x, back)
  return back

def mapList(f, lst):
  # List map over a bucket-uniform spine: the length is structure (the same for
  # every row of the bucket), so this is a plain Python walk applying f to each
  # [B]-leaf element. Iterative, like toList, so a long spine cannot hit the
  # recursion limit. An ANY list has no elements to map over.
  if isinstance(lst, AnyInferenceList):
    raise Exception("Cannot map AnyLists")
  vals = [f(x) for x in lst]
  return toList(vals)

def listProd(lst):
  # Product of a bucket-uniform list's [B] leaves (the probability variant of a
  # list map multiplies the per-element Jacobians). The empty product is 1.0,
  # and the factors multiply right to left, as in the standard library's
  # stdListProd and the scalar runtimes.
  if isinstance(lst, AnyInferenceList):
    raise ValueError("Element not found in list")
  acc = 1.0
  for x in reversed(list(lst)):
    acc = x * acc
  return acc

def listConcat(lst1, lst2):
  # Iterative like pythonLib's twin. The first list's length is structure, so
  # prepending its [B] leaves onto lst2 is plain Python over the bucket.
  if isinstance(lst1, AnyInferenceList):
    raise ValueError("Cannot concatenate an AnyList")
  back = lst2
  for x in reversed(list(lst1)):
    back = ConsInferenceList(x, back)
  return back

def indexOf(sample, lst):
  # The enumeration-index lookup SPLL.AutoNeural.indexOf builds over a constant
  # list (task batched-refuses-list-constants-with-data). The optimizer folds
  # it into a select chain (IROptimizer.indexOfChain), so this runs only on an
  # unoptimised (-O0) compile. The list is a compile-time constant; the sample
  # is a [B] batch, so the answer is a [B] int64 index. Same contract as the
  # chain: the sample is in the list, so the last element needs no comparison.
  vals = list(lst)
  if not vals:
    raise ValueError("Element not found in list")
  idx = len(vals) - 1
  for i in range(len(vals) - 2, -1, -1):
    idx = where_anchored(eq(sample, vals[i]), i, idx)
  return idx

# --- Either arms (heterogeneous batching, M2) --------------------------------
# The constructor tag is *structure*, so it is part of the bucket signature and
# uniform within a kernel call: `isinstance(x, Left)` is a plain Python bool
# there, and the arm accessor the emitted code takes is always the legal one.
# The payload is whatever the leaves are -- [B] tensors.

class Left:
  def __init__(self, val):
    self.val = val

  def __eq__(self, other):
    # Tag mismatch is structural (Python bool); matching tags compare payloads
    # elementwise via 'eq' (M4: the payload may be a bucket-uniform ANY
    # wildcard), like T.__eq__ and InferenceList.__eq__.
    if not isinstance(other, Left):
      return False
    return eq(self.val, other.val)

class Right:
  def __init__(self, val):
    self.val = val

  def __eq__(self, other):
    if not isinstance(other, Right):
      return False
    return eq(self.val, other.val)

def fromLeft(l):
  if not isinstance(l, Left):
    raise Exception("Item is not a Left: " + str(l))
  return l.val

def fromRight(r):
  if not isinstance(r, Right):
    raise Exception("Item is not a Right: " + str(r))
  return r.val

# --- enumerations: all-nullary ADTs (task batched-bucketing-splits-on-nullary-
# constructors) ----------------------------------------------------------------
# A constructor tag is structure only when the constructors differ in shape. For
# an ADT whose constructors are *all* nullary (`data Color = Red | Green | Blue`)
# they do not: no fields, nothing a shape-directed `if` could branch on
# differently. Such an ADT is a value, like an int, so the compiler emits its
# constructor classes with `_enum` (the ADT's name) and `_enum_tag` (the
# constructor's index), `signature` gives every constructor of it the one key
# ('E', adt), and `_pack` stacks a bucket's worth into an 'EnumBatch' -- a [B]
# tag tensor. Constructor tests and equality against it are then [B] masks, which
# the compiler routes through torch.where like any other value-dependent test.
#
# The compiler only does this when the program's constructor tests never need to
# be bucket-uniform (it falls back to the per-tag classes otherwise, which carry
# no `_enum`), so an 'EnumBatch' never reaches a Python `if`.

class EnumBatch:
  def __init__(self, enum, tags):
    self._enum = enum
    self.tags = tags

  def __eq__(self, other):
    # A tag mismatch in *kind* (another ADT, a non-enum value, the "ANY"
    # sentinel isAny probes with) is a Python False; within one enumeration the
    # comparison is elementwise.
    if isinstance(other, EnumBatch):
      if other._enum != self._enum:
        return False
      return self.tags == other.tags
    if getattr(other, '_enum', None) != self._enum:
      return False
    return self.tags == other._enum_tag

  __hash__ = None

def is_ctor(x, cls):
  # The emitted is<Ctor> of an enumeration constructor: a [B] mask against a
  # packed batch, the plain isinstance test against a single instance (a domain
  # constant, a compile-time value).
  if isinstance(x, EnumBatch):
    return x.tags == cls._enum_tag
  return isinstance(x, cls)

def _is_enum_value(v):
  return (not isinstance(v, EnumBatch)) and getattr(type(v), '_enum', None) is not None

# --- shape-signature bucketing (Component 1) ---------------------------------
# `bucketed(fn, samples, *args)` is the host wrapper the design calls for:
#
#   group batch by signature -> per bucket: SoA-pack leaves, run batched kernel
#   -> scatter results back to input order
#
# It costs O(#distinct shapes) kernel invocations instead of O(B), degrades
# gracefully (a fully heterogeneous batch is today's per-sample behaviour, a
# homogeneous one is a single call), and needs no cooperation from the emitted
# code: inside a bucket, structure is uniform, so the kernel's structural `if`s
# and structure-directed recursion run unchanged over [B_bucket] leaves.

def signature(v):
  # The full structural skeleton (the design's approved granularity): list
  # lengths and nested tuple shape, with every scalar leaf erased to 'x'.
  # ANY-ness (M4) is itself a structural marker, checked before every other
  # case: an 'AnyInferenceList' is also an 'InferenceList' (len 0, same as
  # Empty) and would otherwise silently collide with the empty-list bucket.
  if isAny(v):
    return 'ANY'
  if v is None:
    return 'U'
  if isinstance(v, InferenceList):
    return ('L',) + tuple(signature(x) for x in v)
  if isinstance(v, T):
    return ('T', signature(v.t1), signature(v.t2))
  # A rank-1 tensor value (a plain list, as the IR's BTensor renders one; task
  # tensor-gaussian-heads-rd-diffusion): its extent is structure.
  if isinstance(v, list):
    return ('V',) + tuple(signature(x) for x in v)
  if isinstance(v, Left):
    return ('L?', signature(v.val))
  if isinstance(v, Right):
    return ('R?', signature(v.val))
  # An ADT value (every emitted constructor class sets _fields, empty for a
  # nullary one): the constructor tag *and* the field shapes. The tag must be
  # part of the key -- two constructors of the same arity are different
  # structures, and merging them into one bucket would run the wrong arm.
  # The corpus differential (End2EndTesting) routes ADT-valued samples here
  # ('containsStructureV'); 'batched enum bucketing' there exercises it directly.
  # An enumeration constructor (all-nullary ADT, see 'EnumBatch'): its tag is a
  # value, not structure, so the whole ADT is one key.
  if _is_enum_value(v):
    return ('E', type(v)._enum)
  if hasattr(v, '_fields'):
    return ('A', type(v).__name__) + tuple(signature(f) for f in v._fields)
  return 'x'

def bucket_count(samples):
  return len(set(signature(s) for s in samples))

def mix_signature(v):
  # 'signature' with ANY-ness erased where it can be data: an ANY scalar leaf
  # keys like a value ('x'), so samples that differ only in which scalar leaves
  # are ANY share a bucket. A wildcard in place of a structure (a whole tuple,
  # list or record) still keys apart from that structure, which is not 'x'.
  if isAny(v):
    return 'x'
  if isinstance(v, InferenceList):
    return ('L',) + tuple(mix_signature(x) for x in v)
  if isinstance(v, T):
    return ('T', mix_signature(v.t1), mix_signature(v.t2))
  if isinstance(v, list):
    return ('V',) + tuple(mix_signature(x) for x in v)
  if isinstance(v, Left):
    return ('L?', mix_signature(v.val))
  if isinstance(v, Right):
    return ('R?', mix_signature(v.val))
  if _is_enum_value(v):
    return ('E', type(v)._enum)
  if hasattr(v, '_fields'):
    return ('A', type(v).__name__) + tuple(mix_signature(f) for f in v._fields)
  return signature(v)

class MixedAnyUnsupported(Exception):
  pass

def _pack_mixed(vs):
  # '_pack' over a bucket keyed by 'mix_signature': a position ANY in every
  # row stays the wildcard, one ANY in none recurses as '_pack' does, and a
  # mixed position (a scalar leaf, by the key) packs as a tensor with its
  # ANY rows filled from the first concrete row, the mask attached.
  anys = [isAny(v) for v in vs]
  if all(anys):
    return vs[0]
  if any(anys):
    fill = vs[anys.index(False)]
    packed = _pack([fill if a else v for a, v in zip(anys, vs)])
    if not torch.is_tensor(packed) or packed.dim() == 0:
      raise MixedAnyUnsupported("a mixed ANY position is not a scalar leaf")
    packed.any_mask = torch.tensor(anys)
    return packed
  head = vs[0]
  if isinstance(head, InferenceList):
    return toList([_pack_mixed([s[i] for s in vs]) for i in range(len(head))])
  if isinstance(head, T):
    return T(_pack_mixed([s.t1 for s in vs]), _pack_mixed([s.t2 for s in vs]))
  if isinstance(head, list):
    return [_pack_mixed([s[i] for s in vs]) for i in range(len(head))]
  if _is_enum_value(head):
    return _pack(vs)
  if hasattr(head, '_fields'):
    return type(head)(*[_pack_mixed([s._fields[i] for s in vs])
                        for i in range(len(head._fields))])
  if isinstance(head, Left):
    return Left(_pack_mixed([s.val for s in vs]))
  if isinstance(head, Right):
    return Right(_pack_mixed([s.val for s in vs]))
  return _pack(vs)

def _pack(vs):
  # Structure-of-arrays pack: a homogeneous list of samples becomes one sample
  # whose leaves are stacked [B] tensors. An ANY-marked slot (M4) is bucket-
  # uniform by construction -- every sample in this call shares 'signature',
  # so every element of 'vs' here is the *same* wildcard object -- and is
  # passed through unchanged rather than stacked, exactly like a structural
  # tag. Checked first for the same reason 'signature' checks it first.
  head = vs[0]
  if isAny(head):
    return head
  if isinstance(head, InferenceList):
    return toList([_pack([s[i] for s in vs]) for i in range(len(head))])
  if isinstance(head, T):
    return T(_pack([s.t1 for s in vs]), _pack([s.t2 for s in vs]))
  # A tensor packs element-wise into the batched tensor representation: a
  # Python list of [B] columns.
  if isinstance(head, list):
    return [_pack([s[i] for s in vs]) for i in range(len(head))]
  if _is_enum_value(head):
    return EnumBatch(type(head)._enum, torch.tensor([s._enum_tag for s in vs]))
  if hasattr(head, '_fields'):
    return type(head)(*[_pack([s._fields[i] for s in vs])
                        for i in range(len(head._fields))])
  if isinstance(head, Left):
    return Left(_pack([s.val for s in vs]))
  if isinstance(head, Right):
    return Right(_pack([s.val for s in vs]))
  if head is None:
    # Unit payload (e.g. Left ()'s val, from `Nothing = left ()`): no
    # per-element data to stack, so the packed leaf stays a single None
    # rather than a [B] tensor. A kernel that reaches this arm at all
    # branches on the tag alone (isinstance(sample, Left/Right)) and never
    # indexes into a unit payload, so nothing downstream needs it shaped.
    return None
  if torch.is_tensor(head) and head.dim() > 0:
    return torch.stack([astensor(v) for v in vs])
  if isinstance(head, bool):
    return torch.tensor([bool(v) for v in vs])
  if isinstance(head, int):
    return torch.tensor([int(v) for v in vs])
  return torch.tensor([float(v) for v in vs], dtype=DTYPE)

def _slice_arg(a, idx, total):
  # A per-point extra argument (e.g. a [B, n] neural symbol batch) is sliced to
  # the bucket; a shared/broadcast argument is passed through untouched. A
  # tuple or list argument is sliced through its fields and elements (a list
  # of per-point symbol columns, task batched-harness-list-of-symbol-parameters).
  if isinstance(a, T):
    return T(_slice_arg(a.t1, idx, total), _slice_arg(a.t2, idx, total))
  if isinstance(a, ConsInferenceList):
    return toList([_slice_arg(x, idx, total) for x in a])
  if torch.is_tensor(a) and a.dim() > 0 and a.shape[0] == total:
    return a[torch.tensor(idx)]
  return a

def _scatter(parts, idxs, total):
  # Reassemble per-bucket results into one [B] result in input order.
  head = parts[0]
  if isinstance(head, T):
    return T(_scatter([p.t1 for p in parts], idxs, total),
             _scatter([p.t2 for p in parts], idxs, total))
  if isinstance(head, InferenceList):
    return toList([_scatter([p[i] for p in parts], idxs, total) for i in range(len(head))])
  # A tensor value (a per-value query's vectors): a list of [B] columns.
  if isinstance(head, list):
    return [_scatter([p[i] for p in parts], idxs, total) for i in range(len(head))]
  if isinstance(head, (Left, Right)):
    return type(head)(_scatter([p.val for p in parts], idxs, total))
  if hasattr(head, '_fields'):
    return type(head)(*[_scatter([p._fields[i] for p in parts], idxs, total)
                        for i in range(len(head._fields))])
  # A leaf keeps its kind: a folded python int (the result's dim) becomes an
  # int64 tensor and a python bool (the impossibility flag) a bool one, not a
  # float via astensor -- the dim is an integer on every backend (task
  # presult-dim-as-int). Buckets of different dtypes promote to a common one.
  ts = [_anchor(p) for p in parts]
  dt = ts[0].dtype
  for t in ts[1:]:
    dt = torch.promote_types(dt, t.dtype)
  out = torch.empty(total, dtype=dt)
  for t, idx in zip(ts, idxs):
    if t.dim() == 0:
      t = t.expand(len(idx))
    out[torch.tensor(idx)] = t.to(dt)
  return out

def _group(samples, key):
  order = []
  for i, s in enumerate(samples):
    sig = key(s)
    for grp in order:
      if grp[0] == sig:
        grp[1].append(i)
        break
    else:
      order.append((sig, [i]))
  return [idx for _sig, idx in order]

def _run_buckets(fn, samples, groups, pack, args):
  total = len(samples)
  parts = []
  for idx in groups:
    packed = pack([samples[i] for i in idx])
    parts.append(fn(packed, *[_slice_arg(a, idx, total) for a in args]))
  return _scatter(parts, groups, total)

def bucketed(fn, samples, *args, mix_any=True):
  # With mix_any, samples whose signatures differ only in which scalar leaves
  # are ANY share one call ('mix_signature', '_pack_mixed'). That relies on the
  # kernel treating an ANY test's mask per element ('any_merge'); a kernel that
  # cannot (an ANY test inside a compound shape condition, which Python's
  # bool() then refuses as ambiguous) raises, and the batch re-runs bucketed
  # by full signature. Kernels are pure, so the re-run is exact.
  samples = list(samples)
  groups = _group(samples, signature)
  if mix_any:
    mixed = _group(samples, mix_signature)
    if len(mixed) < len(groups):
      try:
        return _run_buckets(fn, samples, mixed, _pack_mixed, args)
      except Exception:
        pass
  return _run_buckets(fn, samples, groups, _pack, args)

# --- per-structure split at a select (task batched-value-dependent-structure-
# select) --------------------------------------------------------------------
# The second bucketing strategy, next to shape signatures. A value-dependent
# select between two *structures* (isLeft's inverse: `Left ANY` if the queried
# bool is True, else `Right ANY`) picks a shape per element, which no input
# signature fixes. The compiler binds such a select's condition through
# `split_uniform` and runs the method body as a kernel under `split_retry`:
# a condition that agrees across the call is a plain Python bool, so the select
# is an ordinary `if`; a mixed one raises, and the wrapper re-runs the kernel on
# the two halves of the batch it splits into, scattering the results back.
# Re-running is exact because a forward/integrate kernel is a pure function of
# its arguments (generate bodies are never split). Every split leaves two
# non-empty, strictly smaller halves, so the retry terminates.

class MixedSplit(Exception):
  def __init__(self, mask):
    Exception.__init__(self, "mixed split condition")
    self.mask = mask

def split_uniform(c):
  if not torch.is_tensor(c) or c.dim() == 0:
    return bool(c)
  m = c.to(torch.bool)
  if bool(m.all()):
    return True
  if not bool(m.any()):
    return False
  raise MixedSplit(m)

def _slice_batch(v, idx, total):
  # One half of a packed (structure-of-arrays) argument: every [B] leaf indexed
  # by `idx`; structure, wildcards and shared values (a 0-d tensor, a python
  # number, a tensor not of the batch's length) pass through, as in _slice_arg.
  if v is None or (not torch.is_tensor(v) and isAny(v)):
    return v
  if torch.is_tensor(v):
    m = getattr(v, 'any_mask', None)
    if m is not None:
      # A mixed leaf: a half that is all ANY is the wildcard again, one
      # with none a plain column, and a still-mixed half keeps its mask.
      mh = m[idx]
      if bool(mh.all()):
        return "ANY"
      out = v[idx]
      if bool(mh.any()):
        out.any_mask = mh
      return out
    return v[idx] if v.dim() > 0 and v.shape[0] == total else v
  if isinstance(v, T):
    return T(_slice_batch(v.t1, idx, total), _slice_batch(v.t2, idx, total))
  if isinstance(v, InferenceList):
    if isinstance(v, (EmptyInferenceList, AnyInferenceList)):
      return v
    return toList([_slice_batch(x, idx, total) for x in v])
  if isinstance(v, (Left, Right)):
    return type(v)(_slice_batch(v.val, idx, total))
  if isinstance(v, EnumBatch):
    return EnumBatch(v._enum, _slice_batch(v.tags, idx, total))
  if hasattr(v, '_fields') and not _is_enum_value(v):
    return type(v)(*[_slice_batch(f, idx, total) for f in v._fields])
  if isinstance(v, list):
    return [_slice_batch(x, idx, total) for x in v]
  return v

def split_retry(kernel, *args):
  try:
    return kernel(*args)
  except MixedSplit as split:
    mask = split.mask
    total = mask.shape[0]
    halves = [torch.nonzero(mask).flatten(), torch.nonzero(~mask).flatten()]
    parts = [split_retry(kernel, *[_slice_batch(a, idx, total) for a in args])
             for idx in halves]
    return _scatter(parts, [idx.tolist() for idx in halves], total)

# --- per-element recursion in generate (task batched-value-dependent-recursion)
# A recursive generator whose recursion is guarded by a per-element value
# (`if Uniform < 1/x then x else dice (x - 1)`) cannot run as an eager
# torch.where: the recursive arm would run for every element, forever. The
# compiler emits the guard's two arms as closures `arm(n, *free)` instead, and
# this runs each on the half of the batch that takes it: the condition is
# drawn once (a generate body is never re-run, unlike split_retry's kernel),
# every per-element free value is sliced to the half, and `n` is the half's
# size so the arm's own draws are drawn for that half. An empty half is never
# run, which is what stops the recursion. A condition that agrees across the
# batch runs one arm on the whole of it.

def gen_branch(c, n, then_arm, else_arm, *free):
  if not torch.is_tensor(c) or c.dim() == 0:
    return then_arm(n, *free) if bool(c) else else_arm(n, *free)
  m = c.to(torch.bool)
  if bool(m.all()):
    return then_arm(n, *free)
  if not bool(m.any()):
    return else_arm(n, *free)
  total = m.shape[0]
  halves = [torch.nonzero(m).flatten(), torch.nonzero(~m).flatten()]
  parts = [arm(len(idx), *[_slice_batch(v, idx, total) for v in free])
           for arm, idx in zip((then_arm, else_arm), halves)]
  # The compiler stubs a recursion that builds a structure; this backstops it,
  # since _scatter would silently keep the first half's shape.
  structured = [p for p in parts if not (torch.is_tensor(p) or isinstance(p, (bool, int, float, T)))]
  if structured and type(parts[0]) is not type(parts[1]):
    raise NotImplementedError("batched generate: the two halves of a split drew different structures ("
                              + type(parts[0]).__name__ + ", " + type(parts[1]).__name__ + ")")
  return _scatter(parts, [idx.tolist() for idx in halves], total)

# --- per-element branch at a partial arm (task batched-conditional-evaluates-
# a-partial-arm) --------------------------------------------------------------
# A value-dependent branch whose arm can raise outside its domain (`head xs`,
# `fromLeft e`, a sibling constructor's field, a recursion past the end of a
# list) cannot be an eager torch.where: the arm would run on the elements that
# do not take it. The compiler emits the arms as closures `arm(None, *free)`
# and this runs each on the half of the batch that takes it, scattering the
# results back -- gen_branch for a forward/integrate body, which has no batch
# size to thread (the placeholder first parameter is unused). A condition
# that agrees across the call runs one arm on everything and slices nothing.

def split_branch(c, then_arm, else_arm, *free):
  if not torch.is_tensor(c) or c.dim() == 0:
    return then_arm(None, *free) if bool(c) else else_arm(None, *free)
  m = c.to(torch.bool)
  if bool(m.all()):
    return then_arm(None, *free)
  if not bool(m.any()):
    return else_arm(None, *free)
  total = m.shape[0]
  halves = [torch.nonzero(m).flatten(), torch.nonzero(~m).flatten()]
  # An arm's own mixed select ('split_uniform') splits the arm's half here: its
  # mask has the half's length, which the enclosing split_retry can't slice by.
  parts = [split_retry(functools.partial(arm, None), *[_slice_batch(v, idx, total) for v in free])
           for arm, idx in zip((then_arm, else_arm), halves)]
  return _scatter(parts, [idx.tolist() for idx in halves], total)

# --- dense enumeration mode (Component 2, M3) --------------------------------
# When the *query* domain is finite -- the program returns one of V statically
# known values -- batching query points is the wrong axis: evaluate the kernel
# once with the whole domain as the batch, giving the [V] probability vector,
# and answer any query by gathering into it. The [V] axis here is the ordinary
# *batch* axis, so nothing inside the kernel changes and enumeration the program
# does internally (IREnumSum) is untouched: dense mode sits above it, not
# instead of it.
#
# Cost: O(V) kernel work independent of B, so it wins when B > V (or when the
# caller reuses the vector across batches) and loses otherwise, structurally the
# same crossover batching itself has. That is why the emitted `forward` is
# unchanged and `forward_at` dispatches on the two sizes rather than the
# compiler committing to one path.
#
# Deliberately *not* cached: the vector depends on thetas and network weights,
# and nothing in the emitted class observes those changing, so an implicit cache
# would silently serve stale values -- and a stale autograd graph -- after every
# parameter update, which is precisely the training loop this exists for. A
# caller that wants amortisation holds the tensor itself.

def denskey(v):
  # A hashable structural rendering of a sample value, used to look a query up
  # in the domain. Mirrors `signature` but keeps the leaves, since here it is
  # the value and not just the shape that selects the slot. An ANY wildcard
  # (M4) has no single domain slot -- it is a marginal over (potentially) the
  # whole domain, not a point in it -- so it gets a key no real domain value
  # can ever produce (every domain entry is a finite concrete value), which
  # makes it a guaranteed miss and routes it through the existing off-domain
  # fallback below rather than crashing on 'float(\"ANY\")'.
  if isAny(v):
    return ('ANY',)
  if isinstance(v, InferenceList):
    return ('L',) + tuple(denskey(x) for x in v)
  if isinstance(v, T):
    return ('T', denskey(v.t1), denskey(v.t2))
  if isinstance(v, Left):
    return ('L?', denskey(v.val))
  if isinstance(v, Right):
    return ('R?', denskey(v.val))
  if hasattr(v, '_fields'):
    return ('A', type(v).__name__) + tuple(denskey(f) for f in v._fields)
  if torch.is_tensor(v):
    return denskey(v.item())
  if isinstance(v, bool):
    return ('b', v)
  return ('n', float(v))

def dense_positions(domain):
  return {denskey(v): i for i, v in enumerate(domain)}

def gather_dense(dense, idx):
  # Index every leaf of a nested result structure -- (prob, (dim, imposs)) and
  # friends -- with the same [B] index tensor, turning the [V] vector into the
  # [B] answer. A 0-d leaf (a folded constant dim/flag) broadcasts instead.
  if isinstance(dense, T):
    return T(gather_dense(dense.t1, idx), gather_dense(dense.t2, idx))
  if isinstance(dense, InferenceList):
    return toList([gather_dense(x, idx) for x in dense])
  if isinstance(dense, (Left, Right)):
    return type(dense)(gather_dense(dense.val, idx))
  if hasattr(dense, '_fields'):
    return type(dense)(*[gather_dense(f, idx) for f in dense._fields])
  # _anchor, not astensor: a folded int dim or bool flag keeps its kind (task
  # presult-dim-as-int).
  t = _anchor(dense)
  if t.dim() == 0:
    return t.expand(len(idx))
  return t[idx]

# The measured crossover, on a scalar domain with an already-packed [B] sample
# tensor (so index lookup is pure torch): dense+gather is 0.9x the direct kernel
# at B=16, 1.0x at B=256, 1.4x at B=4096 and 4.8x at B=65536 on `coin`. It is
# kernel-dependent -- a more expensive body moves it down -- so this is a
# conservative default, not a claim about every program.
#
# Note the marshalled path (a Python *list* of sample values) never reaches the
# crossover on small kernels: `denskey` per sample is O(B) Python and outweighs
# the O(V) torch saving. That path therefore stays direct unless forced, and the
# real amortisation idiom is a caller who holds the vector:
#
#     vec = main.forward_dense()          # once per parameter update
#     p1  = gather_dense(vec, idx1)       # 23-62x the direct kernel
#
DENSE_MIN_BATCH = 1024

def _scalar_domain_index(domain, samp):
  # Index lookup for a scalar domain against an already-packed [B] tensor: one
  # O(B*V) torch comparison, no per-sample Python. Returns (idx, all_present);
  # a sample matching no domain slot must not be answered from the vector.
  # Compared in the samples' own float dtype, so a caller's float32 query
  # still matches its domain slot exactly.
  dom = torch.tensor([float(v) for v in domain],
                     dtype=samp.dtype if samp.is_floating_point() else DTYPE)
  eq = (samp.to(dom.dtype).unsqueeze(-1) == dom.unsqueeze(0))
  return eq.to(torch.int64).argmax(-1), bool(eq.any(-1).all())

def dense_query(dense_fn, kernel, domain, samples, args=(), dense=None):
  # The body of the emitted `<method>_at`. `dense=None` picks the cheaper axis
  # from the measured rule above; True/False force it, which is what a benchmark
  # or a differential test wants.
  #
  # Fast path first: an already-packed [B] tensor over a scalar domain needs no
  # Python per sample at all, which is the only shape where the automatic choice
  # can currently come out dense.
  if torch.is_tensor(samples) and samples.dim() > 0 and all(
       not isinstance(v, (T, InferenceList, Left, Right)) and not hasattr(v, '_fields')
       for v in domain):
    per_point = [a for a in args if torch.is_tensor(a) and a.dim() > 0 and a.shape[0] == samples.shape[0]]
    idx, all_present = _scalar_domain_index(domain, samples)
    use = ((not per_point) and all_present and samples.shape[0] >= DENSE_MIN_BATCH) \
          if dense is None else dense
    if not use:
      return kernel(samples, *args)
    if per_point:
      raise ValueError("dense_query(dense=True): a per-point argument cannot be evaluated over the domain")
    if not all_present:
      # Off-domain elements have no slot to gather; fall back wholesale rather
      # than silently answering them with slot 0.
      return kernel(samples, *args)
    return gather_dense(dense_fn(*args), idx)
  samples = list(samples)
  args = list(args)
  # An argument that varies per query point (a [B, n] neural symbol batch) has no
  # meaning over a domain of a different length, so it rules the dense axis out.
  # A shared one (a scalar topK accProb, a ThetaTree) broadcasts and is fine.
  per_point = [a for a in args if torch.is_tensor(a) and a.dim() > 0 and a.shape[0] == len(samples)]
  # A marshalled list of sample values: measured never to reach the crossover on
  # the corpus's kernels (see DENSE_MIN_BATCH), so the automatic choice is the
  # direct path. dense=True still forces it, which is what the differential does.
  use = False if dense is None else dense
  if use and per_point:
    raise ValueError("dense_query(dense=True): a per-point argument cannot be evaluated over the domain")
  if not use:
    return bucketed(kernel, samples, *args)
  pos = dense_positions(domain)
  keys = [denskey(s) for s in samples]
  hit = [i for i, k in enumerate(keys) if k in pos]
  miss = [i for i, k in enumerate(keys) if k not in pos]
  parts, idxs = [], []
  if hit:
    parts.append(gather_dense(dense_fn(*args), torch.tensor([pos[keys[i]] for i in hit])))
    idxs.append(hit)
  if miss:
    # A query *outside* the declared domain is still a legal query with a
    # well-defined answer (0 off the support -- e.g. discreteFloats' p(5.0)).
    # The dense vector cannot supply it, so those points fall back to the
    # ordinary kernel: a domain miss degrades to correctness, never to a wrong
    # value, which is also what makes the float-equality keying above safe.
    parts.append(bucketed(kernel, [samples[i] for i in miss], *args))
    idxs.append(miss)
  return _scatter(parts, idxs, len(samples))

# --- the recursion memo (CLI --memoRecursion) --------------------------------
# Task recursive-prob-calls-not-shared-across-branches. A recursive probability
# function called with equal arguments from several branches recomputes the
# whole subtree each time (an HMM's likelihood calls gen.forward(sample[1:], s)
# for both states from both state arms: 2^n calls where the forward algorithm
# needs 2n). Under --memoRecursion the compiler wraps every probability and
# integrate method on a recursive call cycle in `nest_memo`, and every other
# one that reaches such a cycle in `nest_memo_scope`.
#
# Scope: one table per top-level query. The first wrapped call opens it and
# drops it when that call returns (or raises), so a table never outlives the
# weights and autograd graph its entries were computed under. Nested calls
# share it, including several entries into one cycle from one query.
#
# Key: the method (function and instance) and a key per argument.
#   * None, bool, int, float, str: by type and value (a float's sign too, so
#     -0.0 and 0.0 key apart; NaN never matches itself, which only costs a
#     miss). The "ANY" sentinel is a str, so it keys apart from every concrete
#     value; an ANY list keys as its own constant.
#   * Tuples, Left/Right, constructor values: by their parts' keys.
#   * Linked lists: by value, with O(1) work per call. A cons cell's key is
#     computed once per table (`_memo_list_key`) from its head's key and its
#     tail cell's key, and holds a precomputed hash, so `sample[1:]` -- the
#     very tail cell -- is keyed by one dictionary lookup.
#   * Anything else (a tensor, a closure, a network's output) by identity.
#     Identity is only sound while the object is alive, since Python reuses
#     the id of a freed object (a temporary batch slice would otherwise give
#     a silent wrong hit), so the table holds a reference to every object it
#     keys by identity until it is dropped. A varying tensor argument then
#     simply never hits; a pass-through one (a learned rate handed down the
#     recursion unchanged) is the same object at every level and shares.
# A hit returns the very object the first call returned -- for a torch result,
# the same autograd node, so gradients are unchanged.
#
# Not used under topK (the compiler drops the flag there): a pruned
# probability depends on the path to a call, not only on its arguments.

_memo_scope = None

class _MemoScope:
  __slots__ = ("table", "pins", "lists")
  def __init__(self):
    self.table = {}
    self.pins = {}   # id -> object, for every object keyed by identity
    self.lists = {}  # id(cons cell) -> its key (the cell is pinned too)

class _MemoListKey:
  __slots__ = ("head", "tail", "h")
  def __init__(self, head, tail):
    self.head = head
    self.tail = tail
    self.h = hash((head, tail))  # the tail's hash is its stored one: O(1)
  def __hash__(self):
    return self.h
  def __eq__(self, other):
    a, b = self, other
    while isinstance(a, _MemoListKey) and isinstance(b, _MemoListKey):
      if a is b:
        return True
      if a.h != b.h or a.head != b.head:
        return False
      a, b = a.tail, b.tail
    return (not isinstance(a, _MemoListKey)) and (not isinstance(b, _MemoListKey)) and a == b

def _memo_pin(x, scope):
  scope.pins[id(x)] = x
  return ("id", id(x))

def _memo_list_key(x, scope):
  lists = scope.lists
  path = []
  node = x
  while True:
    if isinstance(node, ConsInferenceList):
      k = lists.get(id(node))
      if k is not None:
        break
      path.append(node)
      node = node.next
    elif isinstance(node, AnyInferenceList):
      k = ("any-list",)
      break
    elif isinstance(node, EmptyInferenceList):
      k = ("empty-list",)
      break
    else:
      return _memo_pin(x, scope)
  for n in reversed(path):
    k = _MemoListKey(_memo_key(n.value, scope), k)
    lists[id(n)] = k
    scope.pins[id(n)] = n
  return k

def _memo_key(x, scope):
  t = type(x)
  if x is None:
    return ("none",)
  if t is bool or t is int or t is str:
    return (t, x)
  if t is float:
    return (t, x, math.copysign(1.0, x))
  if isinstance(x, InferenceList):
    return _memo_list_key(x, scope)
  if t is T:
    return ("T", _memo_key(x.t1, scope), _memo_key(x.t2, scope))
  if t is Left or t is Right:
    return (t, _memo_key(x.val, scope))
  if t is tuple or t is list:
    return (t, tuple(_memo_key(v, scope) for v in x))
  fields = getattr(x, "_fields", None)
  if type(fields) is list and t.__bases__ == (object,):
    return ("ctor", t, tuple(_memo_key(v, scope) for v in fields))
  if t.__bases__ == (object,) and "__eq__" in t.__dict__ and not getattr(x, "__dict__", True):
    return ("ctor", t)  # a nullary constructor value
  return _memo_pin(x, scope)

def nest_memo_scope(fn):
  @functools.wraps(fn)
  def scoped(*args, **kwargs):
    global _memo_scope
    if _memo_scope is not None:
      return fn(*args, **kwargs)
    _memo_scope = _MemoScope()
    try:
      return fn(*args, **kwargs)
    finally:
      _memo_scope = None
  return scoped

def nest_memo(fn):
  missing = object()
  @functools.wraps(fn)
  def memoised(self, *args, **kwargs):
    global _memo_scope
    scope = _memo_scope
    if kwargs:
      return fn(self, *args, **kwargs)
    if scope is None:
      _memo_scope = scope = _MemoScope()
      try:
        return memoised(self, *args)
      finally:
        _memo_scope = None
    key = (fn, self, tuple(_memo_key(a, scope) for a in args))
    hit = scope.table.get(key, missing)
    if hit is not missing:
      return hit
    result = fn(self, *args)
    scope.table[key] = result
    return result
  return memoised
