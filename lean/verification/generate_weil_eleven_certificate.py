#!/usr/bin/env python3
"""Generate the certificate modules for the Weil representation of PSL_2(F_11).

Construction.  On the odd functions on F_11 (basis e_x = delta_x - delta_{-x},
x = 1..5) let T_u = diag(zeta^{5x^2}) and T~_w = (zeta^{xy} - zeta^{-xy})_{y,x},
zeta a root of the eleventh cyclotomic polynomial and g = sum_x zeta^{x^2} the
quadratic Gauss sum (g^2 = -11).  With T_w = T~_w / g, u = [[1, 1], [0, 1]] and
w = [[0, -1], [1, 0]], the assignment u -> T_u, w -> T_w extends to a
representation T of PSL_2(F_11) (the odd part of the Weil representation).  The
script lists the 660 elements of PSL_2(F_11), one matrix A_i of SL_2(F_11) from each
class {A, -A}, in increasing order of the key 1331 a + 121 b + 11 c + d, and the
integral matrices X_i = g T(A_i) over Z[zeta_11].  Lean checks, by kernel
reduction in the model `CyclotomicElevenInt`:

* the generator steps: A_{next(u, i)} = +-A_i u, A_{next(w, i)} = +-A_i w,
  X_i T_u = X_{next(u, i)} and X_i T~_w = g X_{next(w, i)};
* a breadth-first tree (parent, generator, depth) reaching every index from the
  identity, and that the keys increase strictly, so the A_i are pairwise distinct
  modulo sign;
* for every index other than the identity, an entry of X_i off the diagonal, or a
  difference of two diagonal entries, whose norm is a non-zero power of 11
  (witnessed by an explicit cofactor), so X_i is not a scalar matrix;
* the Weil cubic is invariant under T_u and multiplied by -11 g under T~_w
  (symmetrized coefficient tensors);
* the four reference pairs (A_r, B_r) of the classification below and the
  intertwining identities X_{A_r} Q = g Q R_s and X_{B_r} Q = g Q R_t for
  Q = P and Q = P R_tau, where P is the intertwiner of the location certificate
  and R_s, R_t, R_tau are the coordinate matrices on H of the elements s, t of
  PSL_2(F_5) used there and of tau = [[2, 0], [0, 1]] (non-square determinant);
* the Galois conjugation zeta -> zeta^10 sends g to -g and X_i to -X_j with
  A_j = +-delta A_i delta^{-1}, delta = diag(1, -1), on the reference indices;
* the classification of generating pairs: every involution of PSL_2(F_11) is
  conjugate to A_{x0} by a listed element; for every y with y^3 = 1, y != 1 and
  (A_{x0} y)^5 = 1 in PSL_2(F_11), a listed element conjugates (A_{x0}, y) to one
  of the four reference pairs;
* the commutant of R_s and R_t: explicit linear combinations expressing each
  b_ij - delta_ij b_00 through the entries of B R_s - R_s B and B R_t - R_t B.

Nothing generated here is trusted.

Usage (from the package root):

    The regenerate app writes all modules. The verify app compares their bytes.
"""

from __future__ import annotations

import functools
import sys
from fractions import Fraction as Fr
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_klein_certificate as KC  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "TavisRuddFiniteGeom" / "Papers" / "IcosahedralCubicPencil"
NAMESPACE = "TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil"
BLOCKS = 4
BLOCK = 165

Zc, ZERO, ONE = KC.Zc, KC.ZERO, KC.ONE
add, sub, mul, scal, zp, mm, iszero = KC.add, KC.sub, KC.mul, KC.scal, KC.zp, KC.mm, KC.iszero


def neg(a):
    return scal(-1, a)


def smat(c, A):
    return [[mul(c, x) for x in r] for r in A]


def intmat(M):
    return [[Zc(x) for x in r] for r in M]


GAUSS = KC.GAUSS_T
TU = [[zp(5 * x * x) if x == y else ZERO for x in range(1, 6)] for y in range(1, 6)]
TW = [[sub(zp(x * y), zp(-x * y)) for x in range(1, 6)] for y in range(1, 6)]
assert TU == KC.TU and TW == KC.TW

# ------------------------------------------------------------------ PSL_2(F_11)
P11 = 11


def m2(A, B):
    a, b, c, d = A
    e, f, g_, h = B
    return ((a * e + b * g_) % P11, (a * f + b * h) % P11, (c * e + d * g_) % P11,
            (c * f + d * h) % P11)


def key(A):
    return A[0] * 1331 + A[1] * 121 + A[2] * 11 + A[3]


def negm(A):
    return tuple((-x) % P11 for x in A)


def canon(A):
    return A if key(A) < key(negm(A)) else negm(A)


def inv2(A):
    a, b, c, d = A
    return (d, (-b) % P11, (-c) % P11, a)


I2 = (1, 0, 0, 1)
GEN2 = [(1, 1, 0, 1), (0, P11 - 1, 1, 0)]
SL = [(a, b, c, d) for a in range(P11) for b in range(P11) for c in range(P11)
      for d in range(P11) if (a * d - b * c) % P11 == 1]
REPS = sorted({canon(A) for A in SL}, key=key)
assert len(REPS) == 660
INDEX = {A: i for i, A in enumerate(REPS)}
ID = INDEX[canon(I2)]


def idx(A):
    return INDEX[canon(A)]


NEXT = [[idx(m2(REPS[i], GEN2[h])) for i in range(660)] for h in range(2)]

# breadth-first tree from the identity, and the matrices X_i = g T(A_i)
X = [None] * 660
X[ID] = [[GAUSS if i == j else ZERO for j in range(5)] for i in range(5)]
PARENT, PGEN, DEPTH = [ID] * 660, [0] * 660, [0] * 660
frontier = [ID]
while frontier:
    nxt = []
    for i in frontier:
        for h in range(2):
            j = NEXT[h][i]
            if X[j] is not None:
                continue
            if h == 0:
                X[j] = mm(X[i], TU)
            else:
                Y = mm(X[i], TW)  # = g X_j
                X[j] = smat(scal(Fr(-1, 11), GAUSS), Y)  # g^{-1} = -g / 11
            PARENT[j], PGEN[j], DEPTH[j] = i, h, DEPTH[i] + 1
            nxt.append(j)
    frontier = nxt
assert all(x is not None for x in X)
for i in range(660):
    for r in X[i]:
        for e in r:
            assert all(c.denominator == 1 for c in e)
    assert mm(X[i], TU) == X[NEXT[0][i]]
    assert mm(X[i], TW) == smat(GAUSS, X[NEXT[1][i]])


def mul_zeta(a):
    """Mirror of the Lean `mulZeta`."""
    return (-a[9],) + tuple(a[j - 1] - a[9] for j in range(1, 10))


def mul_zeta_pow(n, a):
    for _ in range(n):
        a = mul_zeta(a)
    return a


def mul_gauss(a):
    """Mirror of the Lean `mulGauss`."""
    s = functools.reduce(add, [mul_zeta_pow(r, a) for r in (1, 3, 4, 5, 9)])
    return add(a, add(s, s))


U_EXP = [5, 9, 1, 3, 4]


def step_u(M):
    return [[mul_zeta_pow(U_EXP[b], M[a][b]) for b in range(5)] for a in range(5)]


def step_w(M):
    def term(a, k, b):
        e = ((k + 1) * (b + 1)) % 11
        return sub(mul_zeta_pow(e, M[a][k]), mul_zeta_pow((11 - e) % 11, M[a][k]))
    return [[functools.reduce(add, [term(a, k, b) for k in range(5)]) for b in range(5)]
            for a in range(5)]


assert all(mul_gauss(x) == mul(GAUSS, x) for x in (ONE, zp(3), Zc(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)))
for i in range(660):
    assert step_u(X[i]) == X[NEXT[0][i]]
    assert step_w(X[i]) == [[mul_gauss(e) for e in r] for r in X[NEXT[1][i]]]


def norm_cofactor(d):
    c = ONE
    for k in range(2, 11):
        c = mul(c, KC.conj(d, k))
    n = mul(d, c)
    assert all(x == 0 for x in n[1:]) and n[0] != 0
    return c, int(n[0])


def eleven_power(n):
    n = abs(n)
    while n % 11 == 0:
        n //= 11
    return n == 1


WIT_POS, WIT_COF = [(0, 1)] * 660, [ONE] * 660
for i in range(660):
    if i == ID:
        continue
    found = None
    for a in range(5):
        for b in range(5):
            if a == b and a == 0:
                continue
            d = sub(X[i][a][a], X[i][0][0]) if a == b else X[i][a][b]
            if iszero(d):
                continue
            c, n = norm_cofactor(d)
            if eleven_power(n):
                found = (a, b, c)
                break
        if found:
            break
    assert found, i
    WIT_POS[i], WIT_COF[i] = (found[0], found[1]), found[2]

# ------------------------------------------------------------------ the Weil cubic
WEIL_TERMS = KC.WEIL_TERMS
IDX = range(5)


def weil_tensor_int():
    T = [[[0] * 5 for _ in IDX] for _ in IDX]
    for a, b, c, e in WEIL_TERMS:
        T[a][b][c] += e
    return T


WT = weil_tensor_int()


def pullback(A):
    return [[[functools.reduce(add, [scal(e, mul(mul(A[a][j], A[b][k]), A[c][l]))
                                     for a, b, c, e in WEIL_TERMS], ZERO)
              for l in IDX] for k in IDX] for j in IDX]


def sym(T, j, k, l):
    return functools.reduce(add, [T[j][k][l], T[j][l][k], T[k][j][l], T[k][l][j], T[l][j][k],
                                  T[l][k][j]], ZERO)


WT_Z = [[[Zc(WT[j][k][l]) for l in IDX] for k in IDX] for j in IDX]
LAM_W = mul(Zc(-11), GAUSS)
assert all(sym(pullback(TU), j, k, l) == sym(WT_Z, j, k, l) for j in IDX for k in IDX for l in IDX)
assert all(sym(pullback(TW), j, k, l) == mul(LAM_W, sym(WT_Z, j, k, l))
           for j in IDX for k in IDX for l in IDX)

# ------------------------------------------------------------------ the pencil side


def perm_rep(M):
    for p, r in zip(KC.PERMS, KC._REPS):
        if KC.coordinate_matrix(p) == M:
            return r
    raise AssertionError


RS = [[int(e[0]) for e in r] for r in KC.S]
RT = [[int(e[0]) for e in r] for r in KC.T]
for M in (KC.S, KC.T):
    for r in M:
        for e in r:
            assert all(x == 0 for x in e[1:])
S_ABCD, T_ABCD = perm_rep(KC.S), perm_rep(KC.T)
TAU_ABCD = (2, 0, 0, 1)
TAU_PERM = tuple(KC._label(KC.mobius_point(*TAU_ABCD, None if i == 0 else i - 1))
                 for i in range(6))
RTAU_Z = KC.coordinate_matrix(TAU_PERM)
RTAU = [[int(e[0]) for e in r] for r in RTAU_Z]


def ipow(M, k):
    R = [[int(i == j) for j in IDX] for i in IDX]
    for _ in range(k):
        R = [[sum(R[i][m] * M[m][j] for m in IDX) for j in IDX] for i in IDX]
    return R


def imul(A, B):
    return [[sum(A[i][m] * B[m][j] for m in IDX) for j in IDX] for i in IDX]


EYE = [[int(i == j) for j in IDX] for i in IDX]
assert ipow(RS, 2) == EYE and ipow(RT, 3) == EYE and ipow(imul(RS, RT), 5) == EYE
assert ipow(RTAU, 4) == EYE
RTAU_INV = ipow(RTAU, 3)

PM = KC.PM
Q1 = mm(PM, intmat(RTAU))


def find_weil(Q, R):
    """The index i with X_i Q = g Q R."""
    target = smat(GAUSS, mm(Q, intmat(R)))
    hits = [i for i in range(660) if mm(X[i], Q) == target]
    assert len(hits) == 1
    return hits[0]


GG, GP = find_weil(PM, RS), find_weil(PM, RT)
A1, B1 = find_weil(Q1, RS), find_weil(Q1, RT)


def delta(i):
    a, b, c, d = REPS[i]
    return idx((a, (-b) % P11, (-c) % P11, d))


GAL = [delta(i) for i in range(660)]
for i in range(660):
    assert [[KC.conj(e, 10) for e in r] for r in X[i]] == [[neg(e) for e in r] for r in X[GAL[i]]]
assert KC.conj(GAUSS, 10) == neg(GAUSS)
REF_A = [GG, A1, GAL[GG], GAL[A1]]
REF_B = [GP, B1, GAL[GP], GAL[B1]]

# ------------------------------------------------------------------ classification


def is_one(A):
    return canon(A) == canon(I2)


def pw2(A, k):
    R = I2
    for _ in range(k):
        R = m2(R, A)
    return R


def conj2(k, A):
    return m2(m2(k, A), inv2(k))


X0 = GG
KX = [ID] * 660
for i in range(660):
    A = REPS[i]
    if is_one(A) or not is_one(pw2(A, 2)):
        continue
    KX[i] = next(k for k in range(660) if canon(conj2(REPS[k], A)) == REPS[X0])
KY, RY = [ID] * 660, [0] * 660
count = 0
for j in range(660):
    B = REPS[j]
    if is_one(B) or not is_one(pw2(B, 3)) or not is_one(pw2(m2(REPS[X0], B), 5)):
        continue
    count += 1
    sol = None
    for k in range(660):
        cx = canon(conj2(REPS[k], REPS[X0]))
        cy = canon(conj2(REPS[k], B))
        for r in range(4):
            if cx == REPS[REF_A[r]] and cy == REPS[REF_B[r]]:
                sol = (k, r)
                break
        if sol:
            break
    assert sol, j
    KY[j], RY[j] = sol
assert count == 48, count

# ------------------------------------------------------------------ commutant of R_s, R_t


def commutant_certificate():
    """For each (i, j) a combination of the entries of B R - R B (R = R_s, R_t)
    equal to b_ij - [i = j] b_00, over Q."""
    rows = []  # equation (m, a, b): entry (a, b) of B R_m - R_m B, as a vector in b_pq
    for m, R in enumerate((RS, RT)):
        for a in IDX:
            for b in IDX:
                v = [Fr(0)] * 25
                for k in IDX:
                    v[a * 5 + k] += R[k][b]
                    v[k * 5 + b] -= R[a][k]
                rows.append(((m, a, b), v))
    certs = {}
    for i in IDX:
        for j in IDX:
            target = [Fr(0)] * 25
            target[i * 5 + j] += 1
            if i == j:
                target[0] -= 1
            # solve sum_e c_e row_e = target by least-norm-free elimination (exact)
            n = len(rows)
            M = [[rows[e][1][p] for e in range(n)] + [target[p]] for p in range(25)]
            piv, r0 = [], 0
            for c in range(n):
                p = next((r for r in range(r0, 25) if M[r][c] != 0), None)
                if p is None:
                    continue
                M[r0], M[p] = M[p], M[r0]
                iv = 1 / M[r0][c]
                M[r0] = [x * iv for x in M[r0]]
                for r in range(25):
                    if r != r0 and M[r][c] != 0:
                        f = M[r][c]
                        M[r] = [x - f * y for x, y in zip(M[r], M[r0])]
                piv.append(c)
                r0 += 1
            assert all(M[r][n] == 0 for r in range(r0, 25)), (i, j)
            coef = [Fr(0)] * n
            for r, c in enumerate(piv):
                coef[c] = M[r][n]
            certs[(i, j)] = [(rows[e][0], coef[e]) for e in range(n) if coef[e] != 0]
    return certs


COMMUTANT = commutant_certificate()
DENOMS = {c.denominator for v in COMMUTANT.values() for _, c in v}
assert DENOMS <= {1, 2, 3, 5, 6, 10, 15, 30}, DENOMS

# ------------------------------------------------------------------ Lean text


def elt(a):
    return "⟨" + ", ".join(str(int(x)) for x in a) + "⟩"


def mat5(M):
    return "![" + ", ".join("![" + ", ".join(elt(M[i][j]) for j in IDX) + "]" for i in IDX) + "]"


def imat5(M):
    return "!![" + "; ".join(", ".join(str(x) for x in r) for r in M) + "]"


def zmat2(A):
    a, b, c, d = A
    return f"!![{a}, {b}; {c}, {d}]"


def lst(items, per_line=20):
    items = list(items)
    lines = [", ".join(items[k:k + per_line]) for k in range(0, len(items), per_line)]
    return "[" + ",\n    ".join(lines) + "]"


def vec(items, per_line=20):
    items = list(items)
    lines = [", ".join(items[k:k + per_line]) for k in range(0, len(items), per_line)]
    return "![" + ",\n    ".join(lines) + "]"


HEADER = "This module is generated by `verification/generate_weil_eleven_certificate.py`."


def data_module():
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinMemberData
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Weil representation of `PSL₂(F₁₁)`: index data

{HEADER}

The 660 elements of `PSL₂(F₁₁)` are listed by representatives `A_i ∈ SL₂(F₁₁)`, one
from each class `{{A, -A}}`, in increasing order of the key
`1331 a + 121 b + 11 c + d` of `A = [[a, b], [c, d]]` (entries in `0, …, 10`); the
representative of a class is the one of smaller key.  The generators are
`u = [[1, 1], [0, 1]]` (index `0` of `pslElevenGenerator`) and `w = [[0, -1], [1, 0]]`
(index `1`).  `weilNext h i` is the index of `A_i h`, and `weilParent`,
`weilParentGenerator`, `weilDepth` form a breadth-first tree from the identity
`A_{{{ID}}}`.

`weilGeneratorModel 0 = T_u = diag(ζ^{{5x²}})` and
`weilGeneratorModel 1 = T̃_w = (ζ^{{xy}} - ζ^{{-xy}})_{{y,x}}` (`x, y = 1, …, 5`) are the
matrices of the Weil representation on the odd functions on `F₁₁`, in the basis
`e_x = δ_x - δ_{{-x}}`, with `T̃_w = g T_w` for the Gauss sum `g`.
-/

namespace {NAMESPACE}

open CyclotomicElevenInt

set_option maxRecDepth 100000

/-- The product of `5 × 5` matrices in the model. -/
def modelMul5 (X Y : Fin 5 → Fin 5 → CyclotomicElevenInt) : Fin 5 → Fin 5 → CyclotomicElevenInt :=
  fun i j => add (add (add (add (mul (X i 0) (Y 0 j)) (mul (X i 1) (Y 1 j))) (mul (X i 2) (Y 2 j)))
    (mul (X i 3) (Y 3 j))) (mul (X i 4) (Y 4 j))

/-- A scalar multiple of a `5 × 5` matrix in the model. -/
def modelSmul5 (c : CyclotomicElevenInt) (X : Fin 5 → Fin 5 → CyclotomicElevenInt) :
    Fin 5 → Fin 5 → CyclotomicElevenInt :=
  fun i j => mul c (X i j)

/-- An integer `5 × 5` matrix in the model. -/
def modelOfInt5 (M : Matrix (Fin 5) (Fin 5) ℤ) : Fin 5 → Fin 5 → CyclotomicElevenInt :=
  fun i j => ofInt (M i j)

/-- The Galois conjugate `ζ ↦ ζ¹⁰ = ζ⁻¹` in the model. -/
def modelGaloisInverse (a : CyclotomicElevenInt) : CyclotomicElevenInt :=
  ⟨a.c0 - a.c1, -a.c1, a.c9 - a.c1, a.c8 - a.c1, a.c7 - a.c1, a.c6 - a.c1, a.c5 - a.c1,
    a.c4 - a.c1, a.c3 - a.c1, a.c2 - a.c1⟩

/-- Multiplication by `ζ` in the model: `ζ · ∑ aᵢ ζⁱ`, reduced by `ζ¹⁰ = -1 - ζ - ⋯ - ζ⁹`. -/
def mulZeta (a : CyclotomicElevenInt) : CyclotomicElevenInt :=
  ⟨-a.c9, a.c0 - a.c9, a.c1 - a.c9, a.c2 - a.c9, a.c3 - a.c9, a.c4 - a.c9, a.c5 - a.c9,
    a.c6 - a.c9, a.c7 - a.c9, a.c8 - a.c9⟩

/-- Multiplication by `ζⁿ` in the model. -/
def mulZetaPow : ℕ → CyclotomicElevenInt → CyclotomicElevenInt
  | 0, a => a
  | n + 1, a => mulZeta (mulZetaPow n a)

/-- Multiplication by the Gauss sum `g = 1 + 2 (ζ + ζ³ + ζ⁴ + ζ⁵ + ζ⁹)` in the model. -/
def mulGauss (a : CyclotomicElevenInt) : CyclotomicElevenInt :=
  let s := add (add (add (add (mulZetaPow 1 a) (mulZetaPow 3 a)) (mulZetaPow 4 a))
    (mulZetaPow 5 a)) (mulZetaPow 9 a)
  add a (add s s)

/-- The exponents `5x² mod 11`, `x = 1, …, 5`, of the diagonal of `T_u`. -/
def weilUExponent : Fin 5 → ℕ := ![5, 9, 1, 3, 4]

/-- The exponent `xy mod 11` for `x = k + 1`, `y = b + 1`. -/
def weilWExponent (k b : Fin 5) : ℕ := ((k.val + 1) * (b.val + 1)) % 11

/-- The exponent `-xy mod 11` for `x = k + 1`, `y = b + 1`. -/
def weilWExponentNeg (k b : Fin 5) : ℕ := (11 - ((k.val + 1) * (b.val + 1)) % 11) % 11

/-- `X T_u` in the model, `T_u = diag(ζ^{{5x²}})`. -/
def weilStepU (X : Fin 5 → Fin 5 → CyclotomicElevenInt) : Fin 5 → Fin 5 → CyclotomicElevenInt :=
  fun a b => mulZetaPow (weilUExponent b) (X a b)

/-- One term `X(a, k) (ζ^{{xy}} - ζ^{{-xy}})` of `X T̃_w`. -/
def weilStepWTerm (X : Fin 5 → Fin 5 → CyclotomicElevenInt) (a k b : Fin 5) :
    CyclotomicElevenInt :=
  sub (mulZetaPow (weilWExponent k b) (X a k)) (mulZetaPow (weilWExponentNeg k b) (X a k))

/-- `X T̃_w` in the model, `T̃_w = (ζ^{{xy}} - ζ^{{-xy}})_{{y,x}}`. -/
def weilStepW (X : Fin 5 → Fin 5 → CyclotomicElevenInt) : Fin 5 → Fin 5 → CyclotomicElevenInt :=
  fun a b => add (add (add (add (weilStepWTerm X a 0 b) (weilStepWTerm X a 1 b))
    (weilStepWTerm X a 2 b)) (weilStepWTerm X a 3 b)) (weilStepWTerm X a 4 b)

/-- `T_u` and `T̃_w = g T_w` in the model. -/
def weilGeneratorModel : Fin 2 → Fin 5 → Fin 5 → CyclotomicElevenInt :=
  ![{mat5(TU)},
    {mat5(TW)}]

/-- A `2 × 2` matrix over `F₁₁` stored as the natural numbers `(a, b, c, d)`, `0 ≤ · ≤ 10`,
of `[[a, b], [c, d]]`; arithmetic on stored matrices is by `natMatrixMul` and friends,
which reduce modulo `11`. -/
abbrev NatMatrix := ℕ × ℕ × ℕ × ℕ

/-- The matrix over `F₁₁` of a stored matrix. -/
def NatMatrix.toMatrix (x : NatMatrix) : Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  !![(x.1 : ZMod 11), (x.2.1 : ZMod 11); (x.2.2.1 : ZMod 11), (x.2.2.2 : ZMod 11)]

/-- The product of stored matrices, reduced modulo `11`. -/
def NatMatrix.mul (x y : NatMatrix) : NatMatrix :=
  ((x.1 * y.1 + x.2.1 * y.2.2.1) % 11, (x.1 * y.2.1 + x.2.1 * y.2.2.2) % 11,
    (x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1) % 11, (x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2) % 11)

/-- The negative of a stored matrix, reduced modulo `11`. -/
def NatMatrix.neg (x : NatMatrix) : NatMatrix :=
  ((11 - x.1 % 11) % 11, (11 - x.2.1 % 11) % 11, (11 - x.2.2.1 % 11) % 11,
    (11 - x.2.2.2 % 11) % 11)

/-- The adjugate `[[d, -b], [-c, a]]` of a stored matrix, reduced modulo `11`. -/
def NatMatrix.adj (x : NatMatrix) : NatMatrix :=
  (x.2.2.2 % 11, (11 - x.2.1 % 11) % 11, (11 - x.2.2.1 % 11) % 11, x.1 % 11)

/-- Powers of a stored matrix. -/
def NatMatrix.pow (x : NatMatrix) : ℕ → NatMatrix
  | 0 => (1, 0, 0, 1)
  | n + 1 => NatMatrix.mul (NatMatrix.pow x n) x

/-- Equality up to sign of stored matrices. -/
def NatMatrix.EqUpToSign (x y : NatMatrix) : Prop :=
  x = y ∨ x = NatMatrix.neg y

instance (x y : NatMatrix) : Decidable (NatMatrix.EqUpToSign x y) := by
  unfold NatMatrix.EqUpToSign
  infer_instance

/-- The key `1331 a + 121 b + 11 c + d`. -/
def NatMatrix.key (x : NatMatrix) : ℕ :=
  x.1 * 1331 + x.2.1 * 121 + x.2.2.1 * 11 + x.2.2.2

/-- The stored generators `u = [[1, 1], [0, 1]]` and `w = [[0, -1], [1, 0]]`. -/
def pslElevenGeneratorNat : Fin 2 → NatMatrix :=
  ![(1, 1, 0, 1), (0, 10, 1, 0)]

/-- The generators `u` and `w` of `SL₂(F₁₁)`. -/
def pslElevenGenerator (h : Fin 2) : Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  (pslElevenGeneratorNat h).toMatrix

/-- The stored representatives `A_i`, in increasing order of their keys, as a list. -/
def pslElevenRepList : List NatMatrix :=
  {lst((f"({a}, {b}, {c}, {d})" for (a, b, c, d) in REPS), 10)}

/-- The stored representative `A_i`. -/
def pslElevenRepNat (i : Fin 660) : NatMatrix :=
  pslElevenRepList.getD i.val (1, 0, 0, 1)

/-- The representatives `A_i ∈ SL₂(F₁₁)`. -/
def pslElevenRep (i : Fin 660) : Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  (pslElevenRepNat i).toMatrix

/-- The first elements `A_r` of the four reference pairs. -/
def weilReferenceFirst : Fin 4 → Fin 660 := ![{", ".join(map(str, REF_A))}]

/-- The second elements `B_r` of the four reference pairs. -/
def weilReferenceSecond : Fin 4 → Fin 660 := ![{", ".join(map(str, REF_B))}]

/-- The fixed involution `x₀ = A_{{weilReferenceFirst 0}}`. -/
def pslElevenFixedInvolution : Fin 660 := {X0}

/-- The index of the identity. -/
def pslElevenIdentity : Fin 660 := {ID}

/-- The table of `weilNext`, as lists of indices. -/
def weilNextList : Fin 2 → List ℕ :=
  ![{lst(map(str, NEXT[0]), 30)},
    {lst(map(str, NEXT[1]), 30)}]

/-- Right multiplication by the generators: `A_{{weilNext h i}} = ± A_i h`. -/
def weilNext (h : Fin 2) (i : Fin 660) : Fin 660 :=
  ⟨(weilNextList h).getD i.val 0 % 660, Nat.mod_lt _ (by norm_num)⟩

/-- The table of `weilParent`. -/
def weilParentList : List ℕ :=
  {lst(map(str, PARENT), 30)}

/-- The parent of an index in the breadth-first tree. -/
def weilParent (i : Fin 660) : Fin 660 :=
  ⟨weilParentList.getD i.val 0 % 660, Nat.mod_lt _ (by norm_num)⟩

/-- The table of `weilParentGenerator`. -/
def weilParentGeneratorList : List ℕ :=
  {lst(map(str, PGEN), 40)}

/-- The generator leading from the parent. -/
def weilParentGenerator (i : Fin 660) : Fin 2 :=
  ⟨weilParentGeneratorList.getD i.val 0 % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The table of `weilDepth`. -/
def weilDepthList : List ℕ :=
  {lst(map(str, DEPTH), 40)}

/-- The depth in the breadth-first tree. -/
def weilDepth (i : Fin 660) : ℕ :=
  weilDepthList.getD i.val 0

end {NAMESPACE}
'''


def block_module(k):
    lo, hi = k * BLOCK, (k + 1) * BLOCK
    body = ",\n    ".join(mat5(X[i]) for i in range(lo, hi))
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenData

/-!
# The Weil representation of `PSL₂(F₁₁)`: matrices `{lo}` to `{hi - 1}`

{HEADER}

The integral matrices `X_i = g T(A_i)` over `ℤ[ζ₁₁]` for the indices `i` from
`{lo}` to `{hi - 1}` of `pslElevenRep`, where `T` is the Weil representation and `g`
the quadratic Gauss sum.  The statements that these are the matrices of a
representation are checked in the edge certificates.
-/

namespace {NAMESPACE}

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000 in
/-- The matrices `X_i`, `{lo} ≤ i < {hi}`, as a list. -/
def weilModelBlockList{k} : List (Fin 5 → Fin 5 → CyclotomicElevenInt) :=
  [{body}]

/-- The matrices `X_i`, `{lo} ≤ i < {hi}`, indexed from `0`. -/
def weilModelBlock{k} (i : Fin {BLOCK}) : Fin 5 → Fin 5 → CyclotomicElevenInt :=
  weilModelBlockList{k}.getD i.val fun _ _ => CyclotomicElevenInt.ofInt 0

end {NAMESPACE}
'''


def model_module():
    imports = "\n".join(f"import {NAMESPACE}.WeilElevenModelBlock{k}" for k in range(BLOCKS))
    cases = ""
    for k in range(BLOCKS - 1):
        cases += (f"  if h{k} : i.val < {(k + 1) * BLOCK} then weilModelBlock{k} "
                  f"⟨i.val - {k * BLOCK}, by omega⟩ else\n")
    cases += f"  weilModelBlock{BLOCKS - 1} ⟨i.val - {(BLOCKS - 1) * BLOCK}, by omega⟩"
    return f'''{imports}

/-!
# The Weil representation of `PSL₂(F₁₁)`: the matrices `X_i`

{HEADER}

`weilModel i = X_i = g T(A_i)` for the 660 indices of `pslElevenRep`, assembled from
the four blocks.
-/

namespace {NAMESPACE}

/-- The integral matrix `X_i = g T(A_i)` over `ℤ[ζ₁₁]`. -/
def weilModel (i : Fin 660) : Fin 5 → Fin 5 → CyclotomicElevenInt :=
{cases}

/-- The generator-step identities for the index `i`: `X_i T_u = X_{{weilNext 0 i}}` and
`X_i T̃_w = g X_{{weilNext 1 i}}`. -/
def WeilStepIdentities (i : Fin 660) : Prop :=
  weilStepU (weilModel i) = weilModel (weilNext 0 i) ∧
    weilStepW (weilModel i) = fun a b => mulGauss (weilModel (weilNext 1 i) a b)

instance (i : Fin 660) : Decidable (WeilStepIdentities i) := by
  unfold WeilStepIdentities
  infer_instance

end {NAMESPACE}
'''


def edge_module(k):
    lo = k * BLOCK
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenModel

/-!
# The Weil representation of `PSL₂(F₁₁)`: generator steps, indices `{lo}` to `{lo + BLOCK - 1}`

{HEADER}

For the indices `i` from `{lo}` to `{lo + BLOCK - 1}`: `X_i T_u = X_{{weilNext 0 i}}` and
`X_i T̃_w = g X_{{weilNext 1 i}}`, equalities of explicit matrices over the model
`CyclotomicElevenInt`, checked by kernel reduction (`decide +kernel`).  The products
are computed by `weilStepU`, `weilStepW` and `mulGauss`, which multiply by powers of
`ζ` (coefficient rotations) instead of general model products.
-/

namespace {NAMESPACE}

open CyclotomicElevenInt

{parts_text(lo)}
/-- The generator steps for the indices from `{lo}` to `{lo + BLOCK - 1}`. -/
theorem weilModel_next_block{k} : ∀ i : Fin 660, {lo} ≤ i.val → i.val < {lo + BLOCK} →
    WeilStepIdentities i := by
  intro i _ _
{parts_dispatch(lo)}

end {NAMESPACE}
'''


PART = 15


def parts_text(lo):
    out = []
    for p in range(BLOCK // PART):
        a, b = lo + p * PART, lo + (p + 1) * PART
        out.append(f'''set_option maxRecDepth 100000 in
/-- The generator steps for the indices from `{a}` to `{b - 1}`. -/
private theorem weilModel_next_part{a} : ∀ i : Fin 660, {a} ≤ i.val → i.val < {b} →
    WeilStepIdentities i := by
  decide +kernel
''')
    return "\n".join(out)


def parts_dispatch(lo):
    out = []
    n = BLOCK // PART
    for p in range(n):
        a, b = lo + p * PART, lo + (p + 1) * PART
        if p < n - 1:
            out.append(f"  by_cases h{p} : i.val < {b}\n"
                       f"  · exact weilModel_next_part{a} i (by omega) h{p}")
        else:
            out.append(f"  exact weilModel_next_part{a} i (by omega) (by omega)")
    return "\n".join(out)


def comb_term(eq, c):
    m, a, b = eq
    name = "hs" if m == 0 else "ht"
    return f"({c.numerator} / {c.denominator} : K) * {name}{a}{b}" if c.denominator != 1 \
        else f"({c.numerator} : K) * {name}{a}{b}"


def witness_data():
    wit_pos = lst((f"({a}, {b})" for a, b in WIT_POS), 20)
    wit_cof = ",\n    ".join(elt(c) for c in WIT_COF)
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenModel

/-!
# Data for scalar witnesses and the cubic of the Weil representation

{HEADER}

The consuming modules give kernel checks (`decide +kernel`) about the index data of `WeilElevenData` and the
matrices `X_i = weilModel i`:

* `weilModel_identity` and `weilModel_not_scalar`: `X` of the identity is `g · 1`;
  every other `X_i` has an entry off the diagonal, or a difference of two diagonal
  entries, `d` with `d · c = n` for the listed cofactor `c` and a non-zero integer
  `n` dividing `11³⁰`.
* `weilCubic_generator_tensors`: the symmetrized coefficient tensors of the Weil
  cubic pulled back by `T_u` and by `T̃_w` are those of the Weil cubic and of `-11 g`
  times it.
* `weilReference_*`: the intertwining identities `X_A Q = g Q R` for pairs zero
  and one, and the Galois conjugation `ζ ↦ ζ⁻¹` on the reference matrices.
-/

namespace {NAMESPACE}

open CyclotomicElevenInt

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Positions of the non-scalar witnesses, as a list of pairs of naturals. -/
def weilWitnessPositionList : List (ℕ × ℕ) :=
  {wit_pos}

/-- Positions of the non-scalar witnesses. -/
def weilWitnessPosition (i : Fin 660) : Fin 5 × Fin 5 :=
  let p := weilWitnessPositionList.getD i.val (0, 0)
  (⟨p.1 % 5, Nat.mod_lt _ (by norm_num)⟩, ⟨p.2 % 5, Nat.mod_lt _ (by norm_num)⟩)

/-- Cofactors of the non-scalar witnesses (products of the other Galois conjugates). -/
def weilWitnessCofactorList : List CyclotomicElevenInt :=
  [{wit_cof}]

/-- The cofactor of the non-scalar witness of `X_i`. -/
def weilWitnessCofactor (i : Fin 660) : CyclotomicElevenInt :=
  weilWitnessCofactorList.getD i.val (ofInt 0)

/-- The witness entry of `X_i`: an off-diagonal entry, or `X_i(a, a) - X_i(0, 0)`. -/
def weilWitnessEntry (i : Fin 660) : CyclotomicElevenInt :=
  let p := weilWitnessPosition i
  if p.1 = p.2 then sub (weilModel i p.1 p.1) (weilModel i 0 0) else weilModel i p.1 p.2

/-- The coordinate matrix `R_s` on `H` of the involution `s` of the location certificate. -/
def pencilInvolutionMatrix : Matrix (Fin 5) (Fin 5) ℤ := {imat5(RS)}

/-- The coordinate matrix `R_t` on `H` of the element `t` of order three. -/
def pencilOrderThreeMatrix : Matrix (Fin 5) (Fin 5) ℤ := {imat5(RT)}

/-- The coordinate matrix `R_τ` on `H` of `τ = [[2, 0], [0, 1]]`. -/
def pencilOddMatrix : Matrix (Fin 5) (Fin 5) ℤ := {imat5(RTAU)}

/-- `R_τ³`, the inverse of `R_τ`. -/
def pencilOddMatrixInverse : Matrix (Fin 5) (Fin 5) ℤ := {imat5(RTAU_INV)}

/-- The integer coefficient tensor of the Weil cubic. -/
def weilCubicTensor : Fin 5 → Fin 5 → Fin 5 → ℤ :=
  {KC.tens(WT, str)}

/-- The coefficient tensor of the Weil cubic pulled back by a model matrix `A`. -/
def weilCubicPullbackModel (A : Fin 5 → Fin 5 → CyclotomicElevenInt) (j k l : Fin 5) :
    CyclotomicElevenInt :=
  add (sub (add (add (mul (mul (A 0 j) (A 0 k)) (A 2 l)) (mul (mul (A 0 j) (A 3 k)) (A 3 l)))
    (mul (mul (A 1 j) (A 1 k)) (A 4 l))) (mul (mul (A 1 j) (A 2 k)) (A 2 l)))
    (mul (mul (A 3 j) (A 4 k)) (A 4 l))

/-- The symmetrization of a model tensor. -/
def modelSymTensor (T : Fin 5 → Fin 5 → Fin 5 → CyclotomicElevenInt) (j k l : Fin 5) :
    CyclotomicElevenInt :=
  add (add (add (add (add (T j k l) (T j l k)) (T k j l)) (T k l j)) (T l j k)) (T l k j)

/-- `X` of the identity is `g · 1`. -/
theorem weilModel_identity :
    weilModel pslElevenIdentity = fun a b => if a = b then gaussSumModel else ofInt 0 := by
  decide +kernel

end {NAMESPACE}
'''


def group_data():
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenData

/-!
# Conjugators for involutions and generating pairs in `PSL₂(F₁₁)`

{HEADER}

The consuming modules give kernel checks (`decide +kernel`) on the stored matrices `NatMatrix` of
`WeilElevenData` (entries `0, …, 10`, arithmetic reduced modulo `11`); the module
`PslElevenGroup` transports them to `SL₂(F₁₁)`.

* `pslElevenRepNat_spec`: every `A_i` is reduced and has determinant `1`;
  `A_{{weilNext h i}} = ± A_i h`; the identity index; the representative of a class has
  the smaller key and the keys increase strictly; the breadth-first tree.
* `pslElevenNat_involution_conjugate`: every involution of `PSL₂(F₁₁)` is conjugate to
  `x₀` by the listed element.
* `pslElevenNat_pair_conjugate`: for every `y` of order three with `x₀ y` of order five,
  the listed element conjugates `(x₀, y)` to the listed one of the four reference pairs.
-/

namespace {NAMESPACE}

set_option maxRecDepth 100000

/-- The table of `pslElevenInvolutionConjugator`. -/
def pslElevenInvolutionConjugatorList : List ℕ :=
  {lst(map(str, KX), 30)}

/-- The conjugator for the involutions. -/
def pslElevenInvolutionConjugator (i : Fin 660) : Fin 660 :=
  ⟨pslElevenInvolutionConjugatorList.getD i.val 0 % 660, Nat.mod_lt _ (by norm_num)⟩

/-- The table of `pslElevenPairConjugator`. -/
def pslElevenPairConjugatorList : List ℕ :=
  {lst(map(str, KY), 30)}

/-- The conjugator for the second element of a pair. -/
def pslElevenPairConjugator (i : Fin 660) : Fin 660 :=
  ⟨pslElevenPairConjugatorList.getD i.val 0 % 660, Nat.mod_lt _ (by norm_num)⟩

/-- The table of `pslElevenPairReference`. -/
def pslElevenPairReferenceList : List ℕ :=
  {lst(map(str, RY), 40)}

/-- The reference pair reached by the conjugator. -/
def pslElevenPairReference (i : Fin 660) : Fin 4 :=
  ⟨pslElevenPairReferenceList.getD i.val 0 % 4, Nat.mod_lt _ (by norm_num)⟩

end {NAMESPACE}
'''


def commutant_module():
    haves = []
    for i in IDX:
        for j in IDX:
            if i == 0 and j == 0:
                continue
            terms = []
            for (m, a, b), c in COMMUTANT[(i, j)]:
                h = "hs" if m == 0 else "ht"
                c2 = c * 2
                assert c2.denominator == 1
                terms.append(f"({c2.numerator} : K) * congrFun (congrFun {h} {a}) {b}")
            rhs = "B 0 0" if i == j else "0"
            haves.append(f"""  have e{i}{j} : B {i} {j} = {rhs} := by
    refine mul_left_cancel₀ h2 ?_
    linear_combination (norm := (simp [Matrix.mul_apply, Fin.sum_univ_five, Rs, Rt,
      pencilInvolutionMatrix, pencilOrderThreeMatrix] <;> ring_nf))
      {" + ".join(terms) if terms else "0"}""")
    names = ", ".join(f"e{i}{j}" for i in IDX for j in IDX if (i, j) != (0, 0))
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenCertificate

/-!
# The commutant of the pencil's generators on `H`

{HEADER}

`R_s = pencilInvolutionMatrix` and `R_t = pencilOrderThreeMatrix` are the coordinate
matrices on `H` (coordinates `y₁, …, y₅` of the sum-zero hyperplane) of the elements
`s` and `t` of `PSL₂(F₅)` that generate the icosahedral group of the pencil.  Over a
field with `2 ≠ 0`, a matrix commuting with both is scalar (Schur's lemma for the
irreducible representation `H`).  Each entry identity is an explicit linear
combination of the entries of `B R_s - R_s B` and `B R_t - R_t B`, with coefficients
computed by the generator and checked by `linear_combination`.
-/

namespace {NAMESPACE}

set_option maxHeartbeats 4000000 in
/-- A matrix commuting with `R_s` and `R_t` is a scalar matrix. -/
theorem pencilGenerators_commutant {{K : Type*}} [Field K] (h2 : (2 : K) ≠ 0)
    (B : Matrix (Fin 5) (Fin 5) K)
    (hs : B * (pencilInvolutionMatrix.map (Int.cast : ℤ → K)) =
      (pencilInvolutionMatrix.map (Int.cast : ℤ → K)) * B)
    (ht : B * (pencilOrderThreeMatrix.map (Int.cast : ℤ → K)) =
      (pencilOrderThreeMatrix.map (Int.cast : ℤ → K)) * B) :
    B = B 0 0 • (1 : Matrix (Fin 5) (Fin 5) K) := by
  set Rs := pencilInvolutionMatrix.map (Int.cast : ℤ → K)
  set Rt := pencilOrderThreeMatrix.map (Int.cast : ℤ → K)
{chr(10).join(haves)}
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, {names}]
'''


def checks(imports, title, body):
    deps = "\n".join(f"import {NAMESPACE}.{name}" for name in imports)
    return f'''{deps}

/-!
# {title}

{HEADER}

The finite identities below follow by kernel reduction or by joining
the indicated ranges of kernel-checked identities.
-/

namespace {NAMESPACE}

open CyclotomicElevenInt

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

{body.strip()}

end {NAMESPACE}
'''


def ranged_checks(base, module, name, title, var, statement):
    """Each leaf checks one quarter of the indices in batches of 15."""
    prefix, goal = statement.split("theorem " + name + " : ")
    goal, proof = goal.split(" := by")
    assert proof.strip() == "decide +kernel"
    binder = f"∀ {var} : Fin 660,"
    assert goal.startswith(binder)
    body = goal[len(binder):].strip()

    def dispatch(parts):
        lines = [f"  intro {var}"]
        for lo, hi, lemma in parts[:-1]:
            lines += [f"  by_cases h{hi} : {var}.val < {hi}",
                      f"  · exact {lemma} {var} (by omega) h{hi}"]
        lines.append(f"  exact {parts[-1][2]} {var} (by omega) (by omega)")
        return "\n".join(lines)

    def restricted(lo, hi, lemma):
        return (f"theorem {lemma} : {binder} {lo} ≤ {var}.val → {var}.val < {hi} →\n"
                f"    {body} := by\n")

    blocks, imports = [], []
    assert BLOCK % PART == 0 and BLOCKS * BLOCK == 660
    for k in range(BLOCKS):
        lo, hi = k * BLOCK, (k + 1) * BLOCK
        parts = [(a, a + PART, f"{name}_from{a}") for a in range(lo, hi, PART)]
        leaf = "".join("private " + restricted(*part) + "  decide +kernel\n\n" for part in parts)
        blocks.append((lo, hi, f"{name}_block{k}"))
        leaf += f"/-- {title} for indices {lo} through {hi-1}. -/\n"
        leaf += restricted(*blocks[-1]) + dispatch(parts).replace(f"intro {var}", f"intro {var} _ _")
        imports.append(f"{module}{k}")
        MODULES[imports[-1] + ".lean"] = functools.partial(
            checks, [base], f"{title}, indices {lo} through {hi-1}", leaf)
    return imports, prefix + "theorem " + name + " : " + goal + " := by\n" + dispatch(blocks)


MODULES = {
    "WeilElevenData.lean": data_module,
    "WeilElevenConjugators.lean": group_data,
    "WeilElevenWitnessData.lean": witness_data,
    "WeilElevenModel.lean": model_module,
    "PencilCommutant.lean": commutant_module,
}
MODULES["WeilElevenRepresentatives.lean"] = functools.partial(
    checks, ["WeilElevenData"],
    "Reduction, determinant, generator steps, sorted keys and tree for all 660 indices",
    '''/-- The stored data: reduced entries, determinant one, generator steps, identity,
keys and the breadth-first tree. -/
theorem pslElevenRepNat_spec :
    (∀ i, (pslElevenRepNat i).1 < 11 ∧ (pslElevenRepNat i).2.1 < 11 ∧
      (pslElevenRepNat i).2.2.1 < 11 ∧ (pslElevenRepNat i).2.2.2 < 11) ∧
    (∀ i, ((pslElevenRepNat i).1 * (pslElevenRepNat i).2.2.2) % 11 =
      ((pslElevenRepNat i).2.1 * (pslElevenRepNat i).2.2.1 + 1) % 11) ∧
    (∀ h i, NatMatrix.EqUpToSign (pslElevenRepNat (weilNext h i))
      ((pslElevenRepNat i).mul (pslElevenGeneratorNat h))) ∧
    pslElevenRepNat pslElevenIdentity = (1, 0, 0, 1) ∧
    (∀ i, (pslElevenRepNat i).key < (pslElevenRepNat i).neg.key) ∧
    (∀ i : Fin 659, (pslElevenRepNat i.castSucc).key < (pslElevenRepNat i.succ).key) ∧
    (∀ i, i ≠ pslElevenIdentity → weilDepth (weilParent i) < weilDepth i ∧
      weilNext (weilParentGenerator i) (weilParent i) = i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel''')
MODULES["WeilElevenInvolutions.lean"] = functools.partial(
    checks, ["WeilElevenConjugators"],
    "Conjugacy to the fixed involution in the list of 660 representatives",
    '''/-- Every involution of `PSL₂(F₁₁)` is conjugate to `x₀` by the listed element. -/
theorem pslElevenNat_involution_conjugate : ∀ i : Fin 660,
    NatMatrix.EqUpToSign ((pslElevenRepNat i).mul (pslElevenRepNat i)) (1, 0, 0, 1) →
    ¬ NatMatrix.EqUpToSign (pslElevenRepNat i) (1, 0, 0, 1) →
      NatMatrix.EqUpToSign (((pslElevenRepNat (pslElevenInvolutionConjugator i)).mul
        (pslElevenRepNat i)).mul (pslElevenRepNat (pslElevenInvolutionConjugator i)).adj)
        (pslElevenRepNat pslElevenFixedInvolution) := by
  decide +kernel''')
MODULES["WeilElevenCubic.lean"] = functools.partial(
    checks, ["WeilElevenWitnessData"],
    "Symmetrized cubic tensors for the two Weil generators",
    '''/-- The Weil cubic pulled back by `T_u` has the symmetrized tensor of the Weil cubic,
and pulled back by `T̃_w` that of `-11 g` times the Weil cubic. -/
theorem weilCubic_generator_tensors :
    (modelSymTensor (weilCubicPullbackModel (weilGeneratorModel 0)) =
      modelSymTensor (fun a b c => ofInt (weilCubicTensor a b c))) ∧
    (modelSymTensor (weilCubicPullbackModel (weilGeneratorModel 1)) =
      fun j k l => mul (mul (ofInt (-11)) gaussSumModel)
        (modelSymTensor (fun a b c => ofInt (weilCubicTensor a b c)) j k l)) := by
  decide +kernel''')
imports, proof = ranged_checks(
    "WeilElevenConjugators", "WeilElevenPairs", "pslElevenNat_pair_conjugate",
    "Conjugacy of admissible pairs to the four reference pairs", "j",
    '''/-- For every `y` of order three with `x₀ y` of order five in `PSL₂(F₁₁)`, the listed
element conjugates `(x₀, y)` to the listed reference pair. -/
theorem pslElevenNat_pair_conjugate : ∀ j : Fin 660,
    NatMatrix.EqUpToSign ((pslElevenRepNat j).pow 3) (1, 0, 0, 1) →
    ¬ NatMatrix.EqUpToSign (pslElevenRepNat j) (1, 0, 0, 1) →
    NatMatrix.EqUpToSign (((pslElevenRepNat pslElevenFixedInvolution).mul
      (pslElevenRepNat j)).pow 5) (1, 0, 0, 1) →
      NatMatrix.EqUpToSign (((pslElevenRepNat (pslElevenPairConjugator j)).mul
          (pslElevenRepNat pslElevenFixedInvolution)).mul
          (pslElevenRepNat (pslElevenPairConjugator j)).adj)
        (pslElevenRepNat (weilReferenceFirst (pslElevenPairReference j))) ∧
      NatMatrix.EqUpToSign (((pslElevenRepNat (pslElevenPairConjugator j)).mul
          (pslElevenRepNat j)).mul (pslElevenRepNat (pslElevenPairConjugator j)).adj)
        (pslElevenRepNat (weilReferenceSecond (pslElevenPairReference j))) := by
  decide +kernel''')
MODULES["WeilElevenGroupCertificate.lean"] = functools.partial(
    checks, imports + ["WeilElevenRepresentatives", "WeilElevenInvolutions"],
    "Conjugacy of admissible pairs to the four reference pairs", proof)
imports, proof = ranged_checks(
    "WeilElevenWitnessData", "WeilElevenWitnesses", "weilModel_not_scalar",
    "Non-scalar witnesses for every index except the identity", "i",
    '''/-- Every `X_i` other than the identity has a witness entry whose product with its
cofactor is a nonzero integer dividing `11³⁰`. -/
theorem weilModel_not_scalar : ∀ i : Fin 660, i ≠ pslElevenIdentity →
    weilWitnessPosition i ≠ (0, 0) ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c1 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c2 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c3 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c4 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c5 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c6 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c7 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c8 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c9 = 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c0 ≠ 0 ∧
    (mul (weilWitnessEntry i) (weilWitnessCofactor i)).c0 ∣ 11 ^ 30 := by
  decide +kernel''')
MODULES["WeilElevenCertificate.lean"] = functools.partial(
    checks, imports + ["WeilElevenCubic"],
    "Non-scalar witnesses for every index except the identity", proof + '''

/-- The intertwining identities for the reference pairs `0` (with `Q = P`) and `1`
(with `Q = P R_τ`): `X_A Q = g Q R_s` and `X_B Q = g Q R_t`. -/
theorem weilReference_intertwining :
    modelMul5 (weilModel (weilReferenceFirst 0)) kleinIntertwinerModel =
      modelSmul5 gaussSumModel
        (modelMul5 kleinIntertwinerModel (modelOfInt5 pencilInvolutionMatrix)) ∧
    modelMul5 (weilModel (weilReferenceSecond 0)) kleinIntertwinerModel =
      modelSmul5 gaussSumModel
        (modelMul5 kleinIntertwinerModel (modelOfInt5 pencilOrderThreeMatrix)) ∧
    modelMul5 (weilModel (weilReferenceFirst 1))
        (modelMul5 kleinIntertwinerModel (modelOfInt5 pencilOddMatrix)) =
      modelSmul5 gaussSumModel (modelMul5
        (modelMul5 kleinIntertwinerModel (modelOfInt5 pencilOddMatrix))
        (modelOfInt5 pencilInvolutionMatrix)) ∧
    modelMul5 (weilModel (weilReferenceSecond 1))
        (modelMul5 kleinIntertwinerModel (modelOfInt5 pencilOddMatrix)) =
      modelSmul5 gaussSumModel (modelMul5
        (modelMul5 kleinIntertwinerModel (modelOfInt5 pencilOddMatrix))
        (modelOfInt5 pencilOrderThreeMatrix)) := by
  decide +kernel

/-- The Galois conjugation `ζ ↦ ζ⁻¹` sends `g` to `-g` and the matrices of the
reference pairs `0`, `1` to minus those of the pairs `2`, `3`. -/
theorem weilReference_galois :
    modelGaloisInverse gaussSumModel = sub (ofInt 0) gaussSumModel ∧
    (fun a b => modelGaloisInverse (weilModel (weilReferenceFirst 0) a b)) =
      (fun a b => sub (ofInt 0) (weilModel (weilReferenceFirst 2) a b)) ∧
    (fun a b => modelGaloisInverse (weilModel (weilReferenceSecond 0) a b)) =
      (fun a b => sub (ofInt 0) (weilModel (weilReferenceSecond 2) a b)) ∧
    (fun a b => modelGaloisInverse (weilModel (weilReferenceFirst 1) a b)) =
      (fun a b => sub (ofInt 0) (weilModel (weilReferenceFirst 3) a b)) ∧
    (fun a b => modelGaloisInverse (weilModel (weilReferenceSecond 1) a b)) =
      (fun a b => sub (ofInt 0) (weilModel (weilReferenceSecond 3) a b)) := by
  decide +kernel''')
for _k in range(BLOCKS):
    MODULES[f"WeilElevenModelBlock{_k}.lean"] = functools.partial(block_module, _k)
    MODULES[f"WeilElevenEdges{_k}.lean"] = functools.partial(edge_module, _k)


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("--write", "--check", "--report"):
        sys.exit("usage: generate_weil_eleven_certificate.py --write | --check | --report")
    if sys.argv[1] == "--report":
        print(f"identity {ID}; references A {REF_A} B {REF_B}; x0 {X0}; "
              f"max depth {max(DEPTH)}; commutant denominators {sorted(DENOMS)}; "
              f"s {S_ABCD} t {T_ABCD} tau {TAU_ABCD}")
        return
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
