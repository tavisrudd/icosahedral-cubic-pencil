#!/usr/bin/env python3
"""Generate the certificate modules for the location of Klein's cubic in the pencil.

Construction (the manuscript's proof of the Klein theorem): the Weil
representation of PSL_2(F_11) on the odd functions on F_11 (basis
e_x = delta_x - delta_{-x}, x = 1..5) is given by T_u = diag(zeta^{5x^2}),
T_w = (zeta^{xy} - zeta^{-xy})_{y,x} and T_l = T_w T_u T_w^{-1}, zeta a primitive
eleventh root of unity; g = u l u and g' = u^2 l^6 generate an A_5.  The script

* checks g^2 = g'^3 = (g g')^5 = 1 and the traces 1, -1 (the character of H);
* finds the PSL_2(F_11)-invariant cubic (one-dimensional), which a signed relabelling
  turns into Klein's cubic;
* chooses an involution s and an element t of order three in PSL_2(F_5), acting on
  the coordinates y of H, with s t of order five, and solves for the intertwiner P
  with P s = g P and P t = g' P (one-dimensional), scaled to be integral;
* pulls the invariant cubic back by P and writes 27 times it as
  kappa (9 s + (4 - g) c), g the quadratic Gauss sum.

All arithmetic is exact in Q(zeta_11).  Outputs, under
`TavisRuddFiniteGeom/Papers/IcosahedralCubicPencil/`:

* `CyclotomicElevenInt.lean`: a computable model of Z[zeta_11] (power basis
  1, zeta, ..., zeta^9) with addition, multiplication and the evaluation `lift`
  at a root of the eleventh cyclotomic polynomial, which respects both operations.
* `KleinMemberData.lean`: the intertwiner, its integral inverse up to 1518, the
  scale kappa, the Gauss sum, the integer coefficient tensors of s and c on H, and
  the coefficient tensors A (of 27 times the pulled-back cubic) and B (of
  kappa (9 s + (4 - g) c)), with the polynomial identities for s and c.
* `KleinMemberCertificate.lean`: kernel checks that A and B are the stated
  products, that their symmetrizations agree, that the inverse is an inverse up to
  1518 and that g^2 = -11.

Lean re-checks every identity; nothing generated here is trusted.

Usage (from the package root):

    uv run --no-project --with sympy==1.14.0 python -I \\
        verification/generate_klein_certificate.py --write | --check
"""

from __future__ import annotations

import functools
import itertools
import sys
from fractions import Fraction as Fr
from math import lcm
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "TavisRuddFiniteGeom" / "Papers" / "IcosahedralCubicPencil"
NAMESPACE = "TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil"

# ------------------------------------------------------------------ Q(zeta_11)
DEG = 10


def Zc(*c):
    c = list(c) + [0] * (DEG - len(c))
    return tuple(Fr(x) for x in c)


ZERO, ONE = Zc(0), Zc(1)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scal(k, a):
    return tuple(Fr(k) * x for x in a)


def mul(a, b):
    d = [Fr(0)] * 11
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    d[(i + j) % 11] += x * y
    return tuple(d[i] - d[10] for i in range(10))


def zp(k):
    d = [Fr(0)] * 11
    d[k % 11] = Fr(1)
    return tuple(d[i] - d[10] for i in range(10))


def iszero(a):
    return all(x == 0 for x in a)


def conj(a, k):
    r = ZERO
    for i, x in enumerate(a):
        if x:
            r = add(r, scal(x, zp(i * k)))
    return r


def inv(a):
    r = ONE
    for k in range(2, 11):
        r = mul(r, conj(a, k))
    n = mul(a, r)
    assert all(x == 0 for x in n[1:])
    return scal(Fr(1) / n[0], r)


def mm(A, B):
    return [[functools.reduce(add, [mul(A[i][k], B[k][j]) for k in range(len(B))], ZERO)
             for j in range(len(B[0]))] for i in range(len(A))]


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def minv(A):
    n = len(A)
    M = [A[i][:] + eye(n)[i] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if not iszero(M[r][c]))
        M[c], M[p] = M[p], M[c]
        iv = inv(M[c][c])
        M[c] = [mul(iv, x) for x in M[c]]
        for r in range(n):
            if r != c and not iszero(M[r][c]):
                f = M[r][c]
                M[r] = [sub(x, mul(f, y)) for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def pw(A, k):
    R = eye(len(A))
    for _ in range(k):
        R = mm(R, A)
    return R


def is_identity(A):
    return all((iszero(sub(A[i][j], ONE)) if i == j else iszero(A[i][j]))
               for i in range(len(A)) for j in range(len(A)))


def trace(A):
    return functools.reduce(add, [A[i][i] for i in range(len(A))], ZERO)


def nullspace(R, n):
    R = [r[:] for r in R]
    piv, r0 = [], 0
    for c in range(n):
        p = next((r for r in range(r0, len(R)) if not iszero(R[r][c])), None)
        if p is None:
            continue
        R[r0], R[p] = R[p], R[r0]
        iv = inv(R[r0][c])
        R[r0] = [mul(iv, x) for x in R[r0]]
        for r in range(len(R)):
            if r != r0 and not iszero(R[r][c]):
                f = R[r][c]
                R[r] = [sub(x, mul(f, y)) for x, y in zip(R[r], R[r0])]
        piv.append(c)
        r0 += 1
    basis = []
    for fc in [c for c in range(n) if c not in piv]:
        v = [ZERO] * n
        v[fc] = ONE
        for i, pc in enumerate(piv):
            v[pc] = scal(-1, R[i][fc])
        basis.append(v)
    return basis


# ------------------------------------------------------------------ Weil representation
XS = range(1, 6)
TU = [[zp(5 * x * x) if x == y else ZERO for x in XS] for y in XS]
TW = [[sub(zp(x * y), zp(-x * y)) for x in XS] for y in XS]
TL = mm(mm(TW, TU), minv(TW))
GG = mm(mm(TU, TL), TU)
GP = mm(pw(TU, 2), pw(TL, 6))
assert is_identity(pw(GG, 2)) and is_identity(pw(GP, 3)) and is_identity(pw(mm(GG, GP), 5))
assert trace(GG) == Zc(1) and trace(GP) == Zc(-1)

MONS = list(itertools.combinations_with_replacement(range(5), 3))


def lin_mul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(sorted(k1 + k2))
            r[k] = add(r.get(k, ZERO), mul(v1, v2))
    return r


def subst_mon(m, A):
    p = {(): ONE}
    for i in m:
        p = lin_mul(p, {(j,): A[i][j] for j in range(5) if not iszero(A[i][j])})
    return p


def action_matrix(A):
    M = [[ZERO] * len(MONS) for _ in MONS]
    for c, m in enumerate(MONS):
        for k, v in subst_mon(m, A).items():
            M[MONS.index(k)][c] = v
    return M


def invariants(mats):
    rows = []
    for A in mats:
        M = action_matrix(A)
        rows += [[sub(M[i][j], ONE if i == j else ZERO) for j in range(35)] for i in range(35)]
    return nullspace(rows, 35)


KLEIN = invariants([TU, TL])
assert len(KLEIN) == 1
KLEIN = KLEIN[0]
assert len(invariants([GG, GP])) == 2
# the invariant cubic is w0^2 w2 + w0 w3^2 + w1^2 w4 - w1 w2^2 + w3 w4^2
WEIL = {(0, 0, 2): 1, (0, 3, 3): 1, (1, 1, 4): 1, (1, 2, 2): -1, (3, 4, 4): 1}
assert all((KLEIN[i] == Zc(WEIL.get(m, 0))) for i, m in enumerate(MONS))

# ------------------------------------------------------------------ the pencil side


def mobius_point(a, b, c, d, w):
    if w is None:
        return None if c == 0 else (a * pow(c, 3, 5)) % 5
    den = (c * w + d) % 5
    if den == 0:
        return None
    return ((a * w + b) * pow(den, 3, 5)) % 5


def _label(w):
    return 0 if w is None else w + 1


_REPS, _SEEN = [], set()
for _a, _b, _c, _d in itertools.product(range(5), repeat=4):
    if (_a * _d - _b * _c) % 5 != 1:
        continue
    _key = frozenset([(_a, _b, _c, _d), ((-_a) % 5, (-_b) % 5, (-_c) % 5, (-_d) % 5)])
    if _key in _SEEN:
        continue
    _SEEN.add(_key)
    _REPS.append((_a, _b, _c, _d))
PERMS = [tuple(_label(mobius_point(*r, None if i == 0 else i - 1)) for i in range(6))
         for r in _REPS]
assert len(PERMS) == 60


def coordinate_matrix(p):
    """(R y)_i = x(p(i + 1)) for x = (-(y_0 + ... + y_4), y_0, ..., y_4)."""
    M = [[ZERO] * 5 for _ in range(5)]
    for i in range(5):
        if p[i + 1] == 0:
            M[i] = [scal(-1, ONE)] * 5
        else:
            M[i][p[i + 1] - 1] = ONE
    return M


def choose_generators():
    for s_ in PERMS:
        S = coordinate_matrix(s_)
        if is_identity(S) or not is_identity(mm(S, S)):
            continue
        for t_ in PERMS:
            T = coordinate_matrix(t_)
            if is_identity(T) or not is_identity(pw(T, 3)):
                continue
            if is_identity(pw(mm(S, T), 5)):
                return S, T
    raise AssertionError


S, T = choose_generators()


def intertwiner_equations(A, B):
    rows = []
    for i in range(5):
        for j in range(5):
            row = [ZERO] * 25
            for k in range(5):
                row[i * 5 + k] = add(row[i * 5 + k], A[k][j])
                row[k * 5 + j] = sub(row[k * 5 + j], B[i][k])
            rows.append(row)
    return rows


NS = nullspace(intertwiner_equations(S, GG) + intertwiner_equations(T, GP), 25)
assert len(NS) == 1
PM = [[NS[0][i * 5 + j] for j in range(5)] for i in range(5)]
SCALE = 1
for r in PM:
    for e in r:
        for x in e:
            SCALE = lcm(SCALE, x.denominator)
PM = [[scal(SCALE, e) for e in r] for r in PM]
PINV = minv(PM)
MINV = 1
for r in PINV:
    for e in r:
        for x in e:
            MINV = lcm(MINV, x.denominator)
assert MINV == 1518

# ------------------------------------------------------------------ symbolic identities
Z = sp.Symbol("z")
PHI = sum(Z ** i for i in range(11))
Y = sp.symbols("y0:5")


def tosym(e):
    return sum(sp.Rational(e[i].numerator, e[i].denominator) * Z ** i for i in range(10))


def red(e):
    return sp.expand(sp.rem(sp.expand(e), PHI, Z))


def cof(e):
    q, r = sp.div(sp.Poly(sp.expand(e), Z), sp.Poly(PHI, Z))
    assert r.is_zero
    return sp.expand(q.as_expr())


P_SYM = sp.Matrix(5, 5, lambda i, j: tosym(PM[i][j]))
N_SYM = sp.Matrix(5, 5, lambda i, j: sp.expand(MINV * tosym(PINV[i][j])))
W = P_SYM * sp.Matrix(Y)
TERMS = [W[0] ** 2 * W[2], W[0] * W[3] ** 2, W[1] ** 2 * W[4], W[1] * W[2] ** 2, W[3] * W[4] ** 2]
TERM_RED = [red(e) for e in TERMS]
X6 = [-sum(Y)] + list(Y)


def chi5(n):
    n %= 5
    return 0 if n == 0 else (1 if n in (1, 4) else -1)


LAB = ["inf", 0, 1, 2, 3, 4]
SG = [[0 if p == q else (1 if "inf" in (p, q) else chi5(p - q)) for q in LAB] for p in LAB]
S_H = sum(v ** 3 for v in X6)
C_H = sum(SG[i][j] * SG[j][k] * SG[k][i] * X6[i] * X6[j] * X6[k]
          for i, j, k in itertools.combinations(range(6), 3))
GAUSS = sum((1 if pow(x, 5, 11) == 1 else -1) * Z ** x for x in range(1, 11))
KW_RED = TERM_RED[0] + TERM_RED[1] + TERM_RED[2] - TERM_RED[3] + TERM_RED[4]
# kappa: compare coefficients of the reduced pull-back with s and c
SP, CP, KP = (sp.Poly(sp.expand(e), *Y) for e in (S_H, C_H, 27 * KW_RED))


def _coeff(poly, m):
    return poly.coeff_monomial(m)


_MONOS = [sp.Mul(*[Y[i] for i in m]) for m in MONS]
for _m1, _m2 in itertools.combinations(_MONOS, 2):
    _det = 9 * _coeff(SP, _m1) * _coeff(CP, _m2) - 9 * _coeff(SP, _m2) * _coeff(CP, _m1)
    if _det != 0:
        break
# 27 KW = kappa * 9 s + beta * c : solve at two monomials (integer determinant)
KAPPA = red((_coeff(KP, _m1) * _coeff(CP, _m2) - _coeff(KP, _m2) * _coeff(CP, _m1)) / _det)
BETA = red((9 * _coeff(SP, _m1) * _coeff(KP, _m2) - 9 * _coeff(SP, _m2) * _coeff(KP, _m1)) / _det)
assert red(BETA - KAPPA * (4 - GAUSS)) == 0
assert all(c.is_integer for c in sp.Poly(KAPPA, Z).coeffs())

# ------------------------------------------------------------------ model data


def totuple(e):
    p = sp.Poly(red(e), Z)
    out = tuple(Fr(int(p.coeff_monomial(Z ** i))) for i in range(10))
    assert all(x.denominator == 1 for x in out)
    return out


assert all(x.denominator == 1 for r in PM for e in r for x in e)
NMOD = [[totuple(N_SYM[i, j]) for j in range(5)] for i in range(5)]
KAPPA_T = totuple(KAPPA)
GAUSS_T = totuple(GAUSS)
assert mul(GAUSS_T, GAUSS_T) == Zc(-11)
assert mm(NMOD, PM) == [[Zc(1518) if i == j else ZERO for j in range(5)] for i in range(5)]
assert mm(PM, NMOD) == [[Zc(1518) if i == j else ZERO for j in range(5)] for i in range(5)]
FOUR_MINUS_G = sub(Zc(4), GAUSS_T)


def int_tensor(expr):
    poly = sp.Poly(sp.expand(expr), *Y)
    T = [[[0] * 5 for _ in range(5)] for _ in range(5)]
    for m in MONS:
        T[m[0]][m[1]][m[2]] = int(poly.coeff_monomial(sp.Mul(*[Y[i] for i in m])))
    return T


ST = int_tensor(S_H)
CT = int_tensor(C_H)
WEIL_TERMS = [(0, 0, 2, 1), (0, 3, 3, 1), (1, 1, 4, 1), (1, 2, 2, -1), (3, 4, 4, 1)]
IDX = range(5)
A = [[[scal(27, functools.reduce(add, [scal(e, mul(mul(PM[a][j], PM[b][k]), PM[c][l]))
                                      for a, b, c, e in WEIL_TERMS], ZERO))
       for l in IDX] for k in IDX] for j in IDX]
B = [[[mul(KAPPA_T, add(Zc(9 * ST[j][k][l]), scal(CT[j][k][l], FOUR_MINUS_G)))
       for l in IDX] for k in IDX] for j in IDX]


def sym(T, j, k, l):
    return functools.reduce(add, [T[j][k][l], T[j][l][k], T[k][j][l], T[k][l][j], T[l][j][k],
                                  T[l][k][j]], ZERO)


assert all(sym(A, j, k, l) == sym(B, j, k, l) for j in IDX for k in IDX for l in IDX)

# ------------------------------------------------------------------ Lean text
PHI_LEAN = "ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0"


def elt(a):
    return "⟨" + ", ".join(str(int(x)) for x in a) + "⟩"


def mat5(M):
    return "![" + ",\n    ".join("![" + ", ".join(elt(M[i][j]) for j in range(5)) + "]"
                                for i in range(5)) + "]"


def tens(T, f):
    return "![" + ",\n    ".join(
        "![" + ", ".join("![" + ", ".join(f(T[j][k][l]) for l in IDX) + "]" for k in IDX) + "]"
        for j in IDX) + "]"


def model_module():
    names = [f"c{i}" for i in range(10)]
    fields = "\n".join(f"  /-- The coefficient of `ζ^{i}`. -/\n  c{i} : ℤ" for i in range(10))

    def dprime(k, a, b):
        return " + ".join(f"{a}.c{i} * {b}.c{j}" for i in range(10) for j in range(10)
                          if (i + j) % 11 == k)
    comps = ",\n      ".join(f"({dprime(k, 'a', 'b')}) - ({dprime(10, 'a', 'b')})" for k in range(10))
    lift_terms = " + ".join(["(a.c0 : R)"] + [f"a.c{i} * ζ ^ {i}" for i in range(1, 10)])
    cof_terms = ["(" + dprime(10, "a", "b") + " : R)"]
    for i in range(10):
        for j in range(10):
            if i + j >= 11:
                cof_terms.append(f"(a.c{i} * b.c{j} : R) * ζ ^ {i + j - 11} * (ζ - 1)")
    cof = " +\n        ".join(cof_terms)
    add_comps = ", ".join(f"a.c{i} + b.c{i}" for i in range(10))
    sub_comps = ", ".join(f"a.c{i} - b.c{i}" for i in range(10))
    zeros = ", ".join(["0"] * 9)
    return f'''import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A computable model of `ℤ[ζ₁₁]`

This module is generated by `verification/generate_klein_certificate.py`.

`CyclotomicElevenInt` stores `c₀ + c₁ ζ + ⋯ + c₉ ζ⁹`, an element of
`ℤ[ζ] / (ζ¹⁰ + ζ⁹ + ⋯ + ζ + 1)` in the power basis.  `add`, `sub` and `mul` are the
ring operations (the product is reduced by `ζ¹¹ = 1` and
`ζ¹⁰ = -1 - ζ - ⋯ - ζ⁹`), computed componentwise so that equalities of explicit
elements are decided by kernel reduction.  `lift ζ a` evaluates `a` at a root `ζ`
of the eleventh cyclotomic polynomial in any commutative ring; it respects the
operations (`lift_add`, `lift_sub`, `lift_mul`, `lift_ofInt`), which transports
kernel-checked identities in the model to that ring.  No ring structure on the
model is needed.
-/

namespace {NAMESPACE}

/-- An element `c₀ + c₁ ζ + ⋯ + c₉ ζ⁹` of `ℤ[ζ₁₁]`, in the power basis. -/
structure CyclotomicElevenInt where
{fields}
  deriving DecidableEq

namespace CyclotomicElevenInt

/-- The integer `n`. -/
def ofInt (n : ℤ) : CyclotomicElevenInt := ⟨n, {zeros}⟩

/-- Sum. -/
def add (a b : CyclotomicElevenInt) : CyclotomicElevenInt := ⟨{add_comps}⟩

/-- Difference. -/
def sub (a b : CyclotomicElevenInt) : CyclotomicElevenInt := ⟨{sub_comps}⟩

/-- Product, reduced by `ζ¹¹ = 1` and `ζ¹⁰ = -1 - ζ - ⋯ - ζ⁹`. -/
def mul (a b : CyclotomicElevenInt) : CyclotomicElevenInt :=
  ⟨{comps}⟩

variable {{R : Type*}} [CommRing R]

/-- Evaluation at `ζ`. -/
def lift (ζ : R) (a : CyclotomicElevenInt) : R :=
  {lift_terms}

/-- Evaluation respects integers. -/
theorem lift_ofInt (ζ : R) (n : ℤ) : lift ζ (ofInt n) = n := by
  simp [lift, ofInt]

/-- Evaluation respects sums. -/
theorem lift_add (ζ : R) (a b : CyclotomicElevenInt) :
    lift ζ (add a b) = lift ζ a + lift ζ b := by
  simp only [lift, add]
  push_cast
  ring

/-- Evaluation respects differences. -/
theorem lift_sub (ζ : R) (a b : CyclotomicElevenInt) :
    lift ζ (sub a b) = lift ζ a - lift ζ b := by
  simp only [lift, sub]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
/-- Evaluation at a root of the eleventh cyclotomic polynomial respects products. -/
theorem lift_mul (ζ : R) (hζ : {PHI_LEAN}) (a b : CyclotomicElevenInt) :
    lift ζ (mul a b) = lift ζ a * lift ζ b := by
  simp only [lift, mul]
  push_cast
  linear_combination -({cof}) * hζ

end CyclotomicElevenInt

end {NAMESPACE}
'''


def data_module():
    terms = []
    for a, b, c, e in WEIL_TERMS:
        t = f"mul (mul (kleinIntertwinerModel {a} j) (kleinIntertwinerModel {b} k)) (kleinIntertwinerModel {c} l)"
        terms.append((e, t))
    expr = terms[0][1]
    for e, t in terms[1:]:
        expr = f"({'add' if e > 0 else 'sub'} ({expr}) ({t}))"
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.CyclotomicElevenInt
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.CubicTensor
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.InvariantCubicCertificate

/-!
# Klein's members: data

This module is generated by `verification/generate_klein_certificate.py`.

The Weil representation of `PSL₂(F₁₁)` on the odd functions on `F₁₁` (basis
`e_x = δ_x - δ_{{-x}}`, `x = 1, …, 5`) preserves the cubic `kleinWeilCubic`, which the
signed relabelling `kleinRelabel` turns into Klein's cubic `∑_{{i ∈ ℤ/5}} w_i² w_{{i+1}}`.
`kleinIntertwinerModel` (entries in `ℤ[ζ₁₁]`) carries the coordinates `y` of `H` to
the Weil coordinates; it is computed by the generator as an intertwiner of the
permutation action of `A₅ ≅ PSL₂(F₅)` on `H` with the subgroup `⟨ulu, u²l⁶⟩` of the
Weil representation, and only the identities stated in Lean are used.

* `kleinScaleModel` is `κ`, `gaussSumModel` the Gauss sum `g = ∑_x (x/11) ζ^x`.
* `powerSumTensor`, `paleyTensor` are integer tensors whose cubic forms are `s` and
  `c` on `H` (`cubicOfTensor_powerSumTensor`, `cubicOfTensor_paleyTensor`).
* `kleinPullbackTensor` is the coefficient tensor of `27 · kleinWeilCubic(P y)`
  (`kleinPullbackTensor_spec`); `kleinMemberTensor` that of `κ (9 s + (4 - g) c)`.
  `kleinPullbackTable`, `kleinMemberTable` are the same tensors as tables.
-/

namespace {NAMESPACE}

open CyclotomicElevenInt

/-- The intertwiner, with entries in `ℤ[ζ₁₁]`. -/
def kleinIntertwinerModel : Fin 5 → Fin 5 → CyclotomicElevenInt :=
  {mat5(PM)}

/-- `1518` times an inverse of the intertwiner. -/
def kleinIntertwinerInverseModel : Fin 5 → Fin 5 → CyclotomicElevenInt :=
  {mat5(NMOD)}

/-- The scale `κ`. -/
def kleinScaleModel : CyclotomicElevenInt := {elt(KAPPA_T)}

/-- The quadratic Gauss sum `∑_{{x ∈ F₁₁^×}} (x/11) ζ^x`. -/
def gaussSumModel : CyclotomicElevenInt := {elt(GAUSS_T)}

/-- An integer tensor whose cubic form is `s` on `H`. -/
def powerSumTensor : Fin 5 → Fin 5 → Fin 5 → ℤ :=
  {tens(ST, str)}

/-- An integer tensor whose cubic form is `c` on `H`. -/
def paleyTensor : Fin 5 → Fin 5 → Fin 5 → ℤ :=
  {tens(CT, str)}

/-- The coefficient tensor of `27 · kleinWeilCubic(P y)`. -/
def kleinPullbackTensor (j k l : Fin 5) : CyclotomicElevenInt :=
  mul (ofInt 27) {expr}

/-- The coefficient tensor of `κ (9 s + (4 - g) c)`. -/
def kleinMemberTensor (j k l : Fin 5) : CyclotomicElevenInt :=
  mul kleinScaleModel (add (ofInt (9 * powerSumTensor j k l))
    (mul (ofInt (paleyTensor j k l)) (sub (ofInt 4) gaussSumModel)))

/-- `kleinPullbackTensor` as a table. -/
def kleinPullbackTable : Fin 5 → Fin 5 → Fin 5 → CyclotomicElevenInt :=
  {tens(A, elt)}

/-- `kleinMemberTensor` as a table. -/
def kleinMemberTable : Fin 5 → Fin 5 → Fin 5 → CyclotomicElevenInt :=
  {tens(B, elt)}

variable {{R : Type*}} [CommRing R]

/-- The `PSL₂(F₁₁)`-invariant cubic in the Weil coordinates. -/
def kleinWeilCubic (w : Fin 5 → R) : R :=
  w 0 ^ 2 * w 2 + w 0 * w 3 ^ 2 + w 1 ^ 2 * w 4 - w 1 * w 2 ^ 2 + w 3 * w 4 ^ 2

/-- Klein's cubic `∑_{{i ∈ ℤ/5}} w_i² w_{{i+1}}`. -/
def kleinCubicForm (w : Fin 5 → R) : R :=
  ∑ i : Fin 5, w i ^ 2 * w (i + 1)

/-- The signed relabelling from Weil coordinates to Klein's coordinates. -/
def kleinRelabel (w : Fin 5 → R) : Fin 5 → R :=
  ![w 0, w 2, -w 1, w 4, w 3]

/-- The relabelling carries the Weil cubic to Klein's cubic. -/
theorem kleinCubicForm_kleinRelabel (w : Fin 5 → R) :
    kleinCubicForm (kleinRelabel w) = kleinWeilCubic w := by
  simp [kleinCubicForm, kleinRelabel, kleinWeilCubic, Fin.sum_univ_five]
  ring

set_option maxHeartbeats 4000000 in
/-- The cubic form of `powerSumTensor` is `s` on `H`. -/
theorem cubicOfTensor_powerSumTensor (y : Fin 5 → R) :
    cubicOfTensor (fun j k l => (powerSumTensor j k l : R)) y = powerSumCubic (sumZeroLift y) := by
  simp [cubicOfTensor, powerSumTensor, powerSumCubic, sumZeroLift, Fin.sum_univ_five,
    Fin.sum_univ_six]
  ring

set_option maxHeartbeats 4000000 in
/-- The cubic form of `paleyTensor` is `c` on `H`. -/
theorem cubicOfTensor_paleyTensor (y : Fin 5 → R) :
    cubicOfTensor (fun j k l => (paleyTensor j k l : R)) y =
      paleyTriangleCubic (sumZeroLift y) := by
  simp [cubicOfTensor, paleyTensor, paleyTriangleCubic, sumZeroLift, Fin.sum_univ_five,
    Fin.sum_univ_six, triangleSign, paleyMatrix]
  ring

end {NAMESPACE}
'''


def cert_module():
    def mprod(X, Y):
        return ("fun i j => " + "add (" * 4 +
                f"mul ({X} i 0) ({Y} 0 j)" +
                "".join(f") (mul ({X} i {k}) ({Y} {k} j))" for k in range(1, 5)))
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinMemberData

/-!
# Klein's members: kernel checks in `ℤ[ζ₁₁]`

This module is generated by `verification/generate_klein_certificate.py`.  Every
statement is an equality of explicit elements of the model `CyclotomicElevenInt`,
checked by kernel reduction (`decide +kernel`).
-/

namespace {NAMESPACE}

open CyclotomicElevenInt

/-- The pull-back tensor is the stated table. -/
theorem kleinPullbackTensor_eq_table : kleinPullbackTensor = kleinPullbackTable := by
  decide +kernel

/-- The member tensor is the stated table. -/
theorem kleinMemberTensor_eq_table : kleinMemberTensor = kleinMemberTable := by
  decide +kernel

/-- The two tables have the same symmetrization (sums in the model). -/
theorem kleinTables_symmetrization :
    (fun j k l => add (add (add (add (add (kleinPullbackTable j k l) (kleinPullbackTable j l k))
      (kleinPullbackTable k j l)) (kleinPullbackTable k l j)) (kleinPullbackTable l j k))
      (kleinPullbackTable l k j)) =
    (fun j k l => add (add (add (add (add (kleinMemberTable j k l) (kleinMemberTable j l k))
      (kleinMemberTable k j l)) (kleinMemberTable k l j)) (kleinMemberTable l j k))
      (kleinMemberTable l k j)) := by
  decide +kernel

/-- `N P = 1518` in the model. -/
theorem kleinIntertwinerModel_left_inverse :
    ({mprod("kleinIntertwinerInverseModel", "kleinIntertwinerModel")}) =
      fun i j => if i = j then ofInt 1518 else ofInt 0 := by
  decide +kernel

/-- `P N = 1518` in the model. -/
theorem kleinIntertwinerModel_right_inverse :
    ({mprod("kleinIntertwinerModel", "kleinIntertwinerInverseModel")}) =
      fun i j => if i = j then ofInt 1518 else ofInt 0 := by
  decide +kernel

/-- `g² = -11` in the model. -/
theorem gaussSumModel_sq : mul gaussSumModel gaussSumModel = ofInt (-11) := by
  decide +kernel

end {NAMESPACE}
'''


MODULES = {"CyclotomicElevenInt.lean": model_module, "KleinMemberData.lean": data_module,
           "KleinMemberCertificate.lean": cert_module}


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("--write", "--check"):
        sys.exit("usage: generate_klein_certificate.py --write | --check")
    bad = []
    for name, make in MODULES.items():
        text = make()
        path = OUT / name
        if sys.argv[1] == "--write":
            path.write_text(text, encoding="utf-8")
        elif not path.is_file() or path.read_text(encoding="utf-8") != text:
            bad.append(name)
    if bad:
        sys.exit("MISMATCH: " + ", ".join(bad))
    print("OK")


if __name__ == "__main__":
    main()
