#!/usr/bin/env python3
"""Generate the certificate modules for the equivariant Pfaffian presentations.

The input is the exact certificate `../../verification/theorem-a/theorem_a.json`
of the manuscript (the integral matrices M1, M2, N0, Ninf of the binary model and
the six-point linear forms).  The output is three Lean modules under
`TavisRuddFiniteGeom/Papers/IcosahedralCubicPencil/`:

* `PresentationTensors.lean`: the integral tensors and the six-point linear
  forms as Lean definitions.
* `EquivariantPresentationCertificate.lean`: the binary icosahedral
  generators in the model of Z[zeta_5], their substitution matrices, and a
  linear certificate `Y * E = D * 1 - n * l` for the equations that
  equivariance under the generator of order ten imposes on the fifteen weight
  coordinates left by the diagonal generator.  Lean re-checks every identity by
  kernel reduction; nothing generated here is trusted.
* `PfaffianIdentityCertificate.lean`: polynomial identities between the
  Pfaffians of N0, Ninf and the forms s, c in the six-point coordinates, each
  proved by `linear_combination` with a cofactor of the cyclotomic relation
  computed here.

Usage (from the package root `lean`):

    uv run --no-project --with sympy==1.14.0 python -I \
        verification/generate_presentation_certificates.py --write
    uv run --no-project --with sympy==1.14.0 python -I \
        verification/generate_presentation_certificates.py --check

`--check` regenerates the three modules in memory and compares them with the
tracked files.
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from math import comb, gcd
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT.parent / "verification" / "theorem-a" / "theorem_a.json"
OUT = ROOT / "TavisRuddFiniteGeom" / "Papers" / "IcosahedralCubicPencil"
NAMESPACE = "TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil"

# ---------------------------------------------------------------- Z[zeta_5]


def Z(*c):
    c = list(c) + [0] * (4 - len(c))
    return tuple(Fraction(x) for x in c)


ZERO, ONE, ZETA = Z(0), Z(1), Z(0, 1)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def scal(k, a):
    return tuple(Fraction(k) * x for x in a)


def mul(a, b):
    d = [Fraction(0)] * 7
    for i in range(4):
        for j in range(4):
            d[i + j] += a[i] * b[j]
    return (d[0] - d[4] + d[5], d[1] - d[4] + d[6], d[2] - d[4], d[3] - d[4])


def pw(a, n):
    r = ONE
    for _ in range(n):
        r = mul(r, a)
    return r


def is_zero(a):
    return all(x == 0 for x in a)


def conj(a, k):
    r = ZERO
    for i in range(4):
        r = add(r, scal(a[i], pw(ZETA, (i * k) % 5)))
    return r


def norm(a):
    r = ONE
    for k in (1, 2, 3, 4):
        r = mul(r, conj(a, k))
    assert all(x == 0 for x in r[1:])
    return r[0]


def inv(a):
    n = norm(a)
    r = ONE
    for k in (2, 3, 4):
        r = mul(r, conj(a, k))
    return scal(Fraction(1) / n, r)


def matmul(A, B):
    return [[sum_z(mul(A[i][k], B[k][j]) for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def sum_z(it):
    r = ZERO
    for x in it:
        r = add(r, x)
    return r


def transpose(A):
    return [list(r) for r in zip(*A)]


def symmat(n, g):
    (a, b), (c, d) = g
    S = [[ZERO] * (n + 1) for _ in range(n + 1)]
    for j in range(n + 1):
        for k in range(n - j + 1):
            for l in range(j + 1):
                term = scal(comb(n - j, k) * comb(j, l),
                            mul(mul(pw(a, n - j - k), pw(b, k)), mul(pw(c, j - l), pw(d, l))))
                S[k + l][j] = add(S[k + l][j], term)
    return S


def quartic_action(g):
    return transpose(symmat(4, [[g[0][0], g[1][0]], [g[0][1], g[1][1]]]))


def act(g, N):
    S, T = symmat(5, g), quartic_action(g)
    St = transpose(S)
    conj_ = [matmul(matmul(St, N[j]), S) for j in range(5)]
    return [[[sum_z(mul(T[j][k], conj_[j][a][b]) for j in range(5)) for b in range(6)]
             for a in range(6)] for k in range(5)]


def zlit(a):
    assert all(x.denominator == 1 for x in a)
    return "⟨" + ", ".join(str(int(x)) for x in a) + "⟩"


def matrix_lit(M, entry, indent):
    rows = []
    for row in M:
        rows.append(", ".join(entry(x) for x in row))
    sep = ";\n" + " " * indent
    return "!![" + sep.join(rows) + "]"


def tensor_lit(T, indent=4):
    parts = [matrix_lit(T[k], lambda x: str(x), indent + 5) for k in range(5)]
    return "![ " + (",\n" + " " * (indent + 3)).join(parts) + "]"


def lean_expr(e):
    s = sp.sstr(e)
    return s.replace("**", " ^ ")


# ---------------------------------------------------------------- data

cert = json.loads(DATA.read_text(encoding="utf-8"))
M1, M2 = cert["M1"], cert["M2"]
N0, NI = cert["N0 = (5 M1 + M2)/7"], cert["Ninf = (3 M1 - 5 M2)/7"]
XS = sp.symbols("x0:5")
ZS = sp.Symbol("z")
LOCALS = {f"x{i}": XS[i] for i in range(5)} | {"z": ZS}
ELL = [sp.expand(sp.sympify(l, locals=LOCALS)) for l in cert["linear_forms_l_i"]]
J = sp.sympify(cert["J"], locals=LOCALS)
K = sp.sympify(cert["K"], locals=LOCALS)

GS = [[pw(ZETA, 3), ZERO], [ZERO, pw(ZETA, 2)]]
GT = [[sub(pw(ZETA, 4), ZETA), sub(pw(ZETA, 2), pw(ZETA, 3))],
      [sub(pw(ZETA, 2), pw(ZETA, 3)), sub(ZETA, pw(ZETA, 4))]]
FIVE7 = Z(5 ** 7)


def ztensor(T):
    return [[[Z(T[k][i][j]) for j in range(6)] for i in range(6)] for k in range(5)]


for T in (M1, M2, N0, NI):
    assert act(GS, ztensor(T)) == ztensor(T)
    assert act(GT, ztensor(T)) == [[[mul(FIVE7, x) for x in r] for r in m] for m in ztensor(T)]

# Weight coordinates: the diagonal generator fixes exactly the entries (k, a, b)
# with k + a + b = 2 mod 5.
UNKNOWNS = [(k, a, b) for a in range(6) for b in range(a + 1, 6) for k in range(5)
            if (a + b + k - 2) % 5 == 0]
assert len(UNKNOWNS) == 15
FREE = (6, 12)
EQUATIONS = [(4, 2, 5), (4, 1, 3), (0, 1, 4), (0, 1, 3), (2, 1, 3), (4, 0, 2), (4, 2, 3),
             (0, 1, 2), (3, 2, 4), (3, 1, 2), (0, 0, 1), (3, 3, 5), (4, 1, 5)]

S5T = symmat(5, GT)
T4T = quartic_action(GT)


def coefficient(e, m):
    """Coefficient of the weight coordinate m in entry e of (gT . N) - 5^7 N."""
    k, a, b = e
    kk, c, d = UNKNOWNS[m]
    c1 = mul(T4T[kk][k], sub(mul(S5T[c][a], S5T[d][b]), mul(S5T[d][a], S5T[c][b])))
    if UNKNOWNS[m] == e:
        c1 = sub(c1, FIVE7)
    return c1


E = [[coefficient(e, m) for m in range(15)] for e in EQUATIONS]
n0 = [N0[k][a][b] for (k, a, b) in UNKNOWNS]
ni = [NI[k][a][b] for (k, a, b) in UNKNOWNS]
# both tensors solve the equations
for vec in (n0, ni):
    for row in E:
        assert is_zero(sum_z(mul(row[m], Z(vec[m])) for m in range(15)))


def inverse(M):
    n = len(M)
    A = [M[i][:] + [ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if not is_zero(A[r][c]))
        A[c], A[p] = A[p], A[c]
        iv = inv(A[c][c])
        A[c] = [mul(iv, x) for x in A[c]]
        for r in range(n):
            if r != c and not is_zero(A[r][c]):
                f = A[r][c]
                A[r] = [sub(A[r][j], mul(f, A[c][j])) for j in range(2 * n)]
    return [row[n:] for row in A]


def lcm(a, b):
    return a * b // gcd(a, b)


PIVOTS = [m for m in range(15) if m not in FREE]
Minv = inverse([[E[i][m] for m in PIVOTS] for i in range(len(EQUATIONS))])
p, q = FREE
DF = n0[p] * ni[q] - n0[q] * ni[p]
DEN = 1
for row in Minv:
    for x in row:
        for c in x:
            DEN = lcm(DEN, c.denominator)
DEN = lcm(DEN, abs(DF))
smooth = DEN
for prime in (2, 3, 5):
    while smooth % prime == 0:
        smooth //= prime
assert smooth == 1
Y = [[ZERO] * len(EQUATIONS) for _ in range(15)]
for r, m in enumerate(PIVOTS):
    Y[m] = [scal(DEN, x) for x in Minv[r]]
ADJ = [[ni[q], -ni[p]], [-n0[q], n0[p]]]
ELLP = [[0] * 15 for _ in range(2)]
for i in range(2):
    ELLP[i][p] = DEN // DF * ADJ[i][0]
    ELLP[i][q] = DEN // DF * ADJ[i][1]
NMAT = [[n0[m], ni[m]] for m in range(15)]
YE = matmul(Y, E)
for i in range(15):
    for j in range(15):
        target = (DEN if i == j else 0) - sum(NMAT[i][t] * ELLP[t][j] for t in range(2))
        assert YE[i][j] == Z(target)

# ---------------------------------------------------------------- module texts

HEADER_TENSORS = f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.CyclotomicFiveInt
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The integral presentation tensors and the six-point coordinates

This module is generated by `verification/generate_presentation_certificates.py`
from the exact certificate `verification/theorem-a/theorem_a.json` of the
manuscript; it contains definitions only.

A linear map `N` from binary quartics `ξ = ∑_k x_k (4 choose k) u^{{4-k}} v^k`
to skew forms on binary quintics (basis `e_i = u^{{5-i}} v^i`) is recorded as five
integer `6 × 6` matrices, its Gram matrices at the coordinate vectors.

* `transvectantTensorOne` and `transvectantTensorTwo` are the primitive integral
  forms of the two transvectant maps `Q₁(x)_ij = ((e_i, e_j)_3, ξ)_4` and
  `Q₂(x)_ij = ((e_i, e_j)_1 ξ, F₁₂)_12`, with Klein's form
  `F₁₂ = uv(u¹⁰ + 11u⁵v⁵ - v¹⁰)`.  The transvectant formulas are their origin
  only: every property used is re-proved from the tables.
* `presentationTensorZero = (5 Q₁ + Q₂)/7` and
  `presentationTensorInfinity = (3 Q₁ - 5 Q₂)/7` are the basis `N₀, N_∞`.
* `catalecticant` is the catalecticant `x₀x₂x₄ - x₀x₃² - x₁²x₄ + 2x₁x₂x₃ - x₂³`
  and `kleinCubic` the primitive integral cubic `K` of the binary model.
* `sixPointCoordinates ζ x` are the six linear forms `λ_ω(ξ)`, `ω ∈ P¹(F₅)` in
  the label order `∞, 0, 1, 2, 3, 4`, with coefficients in `ℤ[ζ]` for a root `ζ`
  of `ζ⁴ + ζ³ + ζ² + ζ + 1`.
-/

namespace {NAMESPACE}

'''


def tensor_def(name, doc, T):
    return (f"/-- {doc} -/\n"
            f"def {name} : Fin 5 → Matrix (Fin 6) (Fin 6) ℤ :=\n"
            f"  {tensor_lit(T, 2)}\n\n")


def ell_lean(e):
    s = lean_expr(e)
    for i in range(5):
        s = s.replace(f"x{i}", f"x {i}")
    return s.replace("z", "ζ")


def tensors_module():
    out = HEADER_TENSORS
    out += tensor_def("transvectantTensorOne",
                      "The primitive integral tensor of the transvectant map `Q₁`.", M1)
    out += tensor_def("transvectantTensorTwo",
                      "The primitive integral tensor of the transvectant map `Q₂`.", M2)
    out += tensor_def("presentationTensorZero",
                      "The integral tensor `N₀ = (5 Q₁ + Q₂)/7`.", N0)
    out += tensor_def("presentationTensorInfinity",
                      "The integral tensor `N_∞ = (3 Q₁ - 5 Q₂)/7`.", NI)
    out += ("/-- The catalecticant `x₀x₂x₄ - x₀x₃² - x₁²x₄ + 2x₁x₂x₃ - x₂³` of the binary\n"
            "quartic with coordinates `x`. -/\n"
            "def catalecticant {R : Type*} [CommRing R] (x : Fin 5 → R) : R :=\n"
            f"  {ell_lean(J)}\n\n")
    out += ("/-- The primitive integral cubic `K` of the binary model, the primitive\n"
            "multiple of the transvectant `(ξ³, F₁₂)₁₂`. -/\n"
            "def kleinCubic {R : Type*} [CommRing R] (x : Fin 5 → R) : R :=\n"
            f"  {ell_lean(K)}\n\n")
    forms = ",\n    ".join(ell_lean(e) for e in ELL)
    out += ("/-- The six-point linear forms `λ_ω(ξ)` on binary quartics, in the label order\n"
            "`∞, 0, 1, 2, 3, 4`, for a root `ζ` of the fifth cyclotomic polynomial. -/\n"
            "def sixPointCoordinates {R : Type*} [CommRing R] (ζ : R) (x : Fin 5 → R) :\n"
            "    Fin 6 → R :=\n"
            f"  ![{forms}]\n\n")
    out += f"end {NAMESPACE}\n"
    return out


HEADER_CERT = f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PresentationTensors
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryFormActions

/-!
# Kernel certificates for the equivariant presentations in `ℤ[ζ₅]`

This module is generated by `verification/generate_presentation_certificates.py`.
All statements are checked by kernel reduction (`decide +kernel`) in the
computable model `CyclotomicFiveInt` of `ℤ[ζ₅]`; the generator only supplies the
data.

The binary icosahedral group is generated by `g_S = diag(ζ³, ζ²)` and
`g_T = g̃_T / √5`, with `g̃_T = [[ζ⁴ - ζ, ζ² - ζ³], [ζ² - ζ³, ζ - ζ⁴]]` and
`√5 = 1 + 2(ζ + ζ⁴)`.  The model contains `g_S` (`modelGeneratorS`) and `g̃_T`
(`modelScaledGeneratorT`), of determinant `1` and `5`.

* `modelScaledGeneratorT_quintic` and `modelScaledGeneratorT_quartic` are the
  matrices of `g̃_T` on binary quintics and on quartic coordinates
  (`binarySubstitution_five_modelScaledGeneratorT`,
  `quarticCoordinateAction_modelScaledGeneratorT`).
* `presentationAction_modelGeneratorS_tensorZero`, … : the tensors `N₀`, `N_∞`
  and `Q₁` are fixed by `g_S` and multiplied by `5⁷ = √5¹⁴` by `g̃_T`, that is,
  fixed by `g_T`.
* `weightPosition m` (`m : Fin 15`) lists the entries `(k, a, b)`, `a < b`, with
  `k + a + b ≡ 2 (mod 5)`: the entries of a skew tensor that `g_S` can leave
  non-zero.  `equationPosition e` (`e : Fin 13`) lists thirteen entries at which
  equivariance under `g̃_T` is imposed, and `weightEquationMatrix S T e m` is the
  coefficient of the weight coordinate `m` in entry `e` of
  `S ᵀ N(T x) S - 5⁷ N(x)` for a skew `N` supported on the weight positions.
* `weightEquation_certificate`: `Y · E = D · 1 - n · ℓ` with `E` that matrix for
  `g̃_T`, `D = {DEN}`, `n` the weight coordinates of `N₀` and `N_∞` and `ℓ` a
  `2 × 15` integer matrix.  Hence every solution `v` of `E v = 0` satisfies
  `D v = n (ℓ v)`: the solutions are spanned by `N₀` and `N_∞` over any field in
  which `D = 2⁴ · 3 · 5⁷` is invertible.
-/

namespace {NAMESPACE}

open CyclotomicFiveInt

'''


def cert_module():
    out = HEADER_CERT
    out += ("/-- The generator `g_S = diag(ζ³, ζ²)` in the model of `ℤ[ζ₅]`. -/\n"
            "def modelGeneratorS : Matrix (Fin 2) (Fin 2) CyclotomicFiveInt :=\n"
            f"  {matrix_lit(GS, zlit, 4)}\n\n")
    out += ("/-- The scaled generator `g̃_T = [[ζ⁴ - ζ, ζ² - ζ³], [ζ² - ζ³, ζ - ζ⁴]]` in the\n"
            "model of `ℤ[ζ₅]`. -/\n"
            "def modelScaledGeneratorT : Matrix (Fin 2) (Fin 2) CyclotomicFiveInt :=\n"
            f"  {matrix_lit(GT, zlit, 4)}\n\n")
    out += ("/-- `g̃_T` has determinant `5`. -/\n"
            "theorem modelScaledGeneratorT_det :\n"
            "    modelScaledGeneratorT 0 0 * modelScaledGeneratorT 1 1 -\n"
            "      modelScaledGeneratorT 0 1 * modelScaledGeneratorT 1 0 = 5 := by\n"
            "  decide +kernel\n\n")
    out += ("/-- The matrix of `g̃_T` on binary quintics. -/\n"
            "def modelScaledGeneratorT_quintic : Matrix (Fin 6) (Fin 6) CyclotomicFiveInt :=\n"
            f"  {matrix_lit(S5T, zlit, 4)}\n\n")
    out += ("/-- The matrix of `g̃_T` on the coordinates of binary quartics. -/\n"
            "def modelScaledGeneratorT_quartic : Matrix (Fin 5) (Fin 5) CyclotomicFiveInt :=\n"
            f"  {matrix_lit(T4T, zlit, 4)}\n\n")
    out += ("/-- Kernel check of the quintic substitution matrix of `g̃_T`. -/\n"
            "theorem binarySubstitution_five_modelScaledGeneratorT :\n"
            "    binarySubstitution 5 modelScaledGeneratorT = modelScaledGeneratorT_quintic := by\n"
            "  decide +kernel\n\n")
    out += ("/-- Kernel check of the quartic coordinate matrix of `g̃_T`. -/\n"
            "theorem quarticCoordinateAction_modelScaledGeneratorT :\n"
            "    quarticCoordinateAction modelScaledGeneratorT = modelScaledGeneratorT_quartic := by\n"
            "  decide +kernel\n\n")
    for name, tname, doc in (("tensorZero", "presentationTensorZero", "N₀"),
                             ("tensorInfinity", "presentationTensorInfinity", "N_∞"),
                             ("transvectantOne", "transvectantTensorOne", "Q₁")):
        out += (f"/-- `g_S` fixes `{doc}`, by kernel computation. -/\n"
                f"theorem presentationAction_modelGeneratorS_{name} :\n"
                f"    presentationAction modelGeneratorS (fun k => ({tname} k).map (Int.cast)) =\n"
                f"      fun k => ({tname} k).map (Int.cast) := by\n"
                "  decide +kernel\n\n")
        out += (f"/-- `g̃_T` multiplies `{doc}` by `5⁷`, by kernel computation. -/\n"
                f"theorem presentationAction_modelScaledGeneratorT_{name} :\n"
                f"    presentationAction modelScaledGeneratorT (fun k => ({tname} k).map (Int.cast)) =\n"
                f"      fun k => (5 ^ 7 : CyclotomicFiveInt) • ({tname} k).map (Int.cast) := by\n"
                "  unfold presentationAction\n"
                "  rw [binarySubstitution_five_modelScaledGeneratorT,\n"
                "    quarticCoordinateAction_modelScaledGeneratorT]\n"
                "  decide +kernel\n\n")
    pos = lambda t: f"({t[0]}, {t[1]}, {t[2]})"
    out += ("/-- The fifteen weight positions `(k, a, b)`, `a < b`, `k + a + b ≡ 2 (mod 5)`. -/\n"
            "def weightPosition : Fin 15 → Fin 5 × Fin 6 × Fin 6 :=\n"
            f"  ![{', '.join(pos(t) for t in UNKNOWNS)}]\n\n")
    arms = "".join(f"  | {i} => {pos(t)}\n" for i, t in enumerate(EQUATIONS[:-1]))
    arms += f"  | _ => {pos(EQUATIONS[-1])}\n"
    out += ("/-- The thirteen entries at which equivariance under `g̃_T` is imposed, listed\n"
            "by the value of the index. -/\n"
            "def equationPosition (e : Fin 13) : Fin 5 × Fin 6 × Fin 6 :=\n"
            "  match e.val with\n" + arms + "\n")
    out += ('''/-- The coefficient of the weight coordinate `m` in entry `e` of
`Sᵀ N(T x) S - 5⁷ N(x)`, for a skew tensor `N` supported on the weight positions:
the weight coordinate at `(k', c, d)` contributes
`T_{k' k} (S_{c a} S_{d b} - S_{d a} S_{c b})` to the entry `(k, a, b)`. -/
def weightEquationMatrix {R : Type*} [CommRing R] (S : Matrix (Fin 6) (Fin 6) R)
    (T : Matrix (Fin 5) (Fin 5) R) : Matrix (Fin 13) (Fin 15) R :=
  Matrix.of fun e m =>
    T (weightPosition m).1 (equationPosition e).1 *
        (S (weightPosition m).2.1 (equationPosition e).2.1 *
            S (weightPosition m).2.2 (equationPosition e).2.2 -
          S (weightPosition m).2.2 (equationPosition e).2.1 *
            S (weightPosition m).2.1 (equationPosition e).2.2) -
      if weightPosition m = equationPosition e then 5 ^ 7 else 0

''')
    out += ("/-- The left factor `Y` of the certificate. -/\n"
            "def weightEquationCofactor : Matrix (Fin 15) (Fin 13) CyclotomicFiveInt :=\n"
            f"  {matrix_lit(Y, zlit, 4)}\n\n")
    out += ("/-- The weight coordinates of `N₀` (column `0`) and `N_∞` (column `1`). -/\n"
            "def weightBasis : Matrix (Fin 15) (Fin 2) ℤ :=\n"
            f"  {matrix_lit(NMAT, str, 4)}\n\n")
    out += ("/-- The coordinate functionals `ℓ` of the certificate: `D` times the\n"
            f"coordinates of a solution in the basis `N₀, N_∞`, read off the weight\n"
            f"coordinates {p} and {q}. -/\n"
            "def weightCoordinateFunctional : Matrix (Fin 2) (Fin 15) ℤ :=\n"
            f"  {matrix_lit(ELLP, str, 4)}\n\n")
    out += (f"/-- The denominator `D = {DEN} = 2⁴ · 3 · 5⁷` of the certificate. -/\n"
            f"def weightCertificateDenominator : ℤ := {DEN}\n\n")
    out += ('''/-- Kernel check of the certificate `Y · E = D · 1 - n · ℓ` for the equations of
`g̃_T`. -/
theorem weightEquation_certificate :
    weightEquationCofactor *
        weightEquationMatrix modelScaledGeneratorT_quintic modelScaledGeneratorT_quartic =
      (weightCertificateDenominator : CyclotomicFiveInt) • (1 : Matrix (Fin 15) (Fin 15) _) -
        (weightBasis.map (Int.cast) * weightCoordinateFunctional.map (Int.cast)) := by
  decide +kernel

''')
    out += f"end {NAMESPACE}\n"
    return out


# ---------------------------------------------------------------- Pfaffian identities

PHI = ZS ** 4 + ZS ** 3 + ZS ** 2 + ZS + 1
R5 = 1 + 2 * (ZS + ZS ** 4)


def sym_matrix(T):
    return sp.Matrix(6, 6, lambda i, j: sum(XS[k] * T[k][i][j] for k in range(5)))


def pf6(A):
    return sp.expand(
        A[0, 1] * (A[2, 3] * A[4, 5] - A[2, 4] * A[3, 5] + A[2, 5] * A[3, 4])
        - A[0, 2] * (A[1, 3] * A[4, 5] - A[1, 4] * A[3, 5] + A[1, 5] * A[3, 4])
        + A[0, 3] * (A[1, 2] * A[4, 5] - A[1, 4] * A[2, 5] + A[1, 5] * A[2, 4])
        - A[0, 4] * (A[1, 2] * A[3, 5] - A[1, 3] * A[2, 5] + A[1, 5] * A[2, 3])
        + A[0, 5] * (A[1, 2] * A[3, 4] - A[1, 3] * A[2, 4] + A[1, 4] * A[2, 3]))


def chi5(n):
    n %= 5
    return 0 if n == 0 else (1 if n in (1, 4) else -1)


LAB = ["inf", 0, 1, 2, 3, 4]
PALEY = [[0 if a == b else (1 if "inf" in (a, b) else chi5(a - b)) for b in LAB] for a in LAB]
S_FORM = sum(l ** 3 for l in ELL)
C_FORM = sum(PALEY[i][j] * PALEY[j][k] * PALEY[k][i] * ELL[i] * ELL[j] * ELL[k]
             for i, j, k in itertools.combinations(range(6), 3))
PF0 = pf6(sym_matrix(N0))
PFI = pf6(sym_matrix(NI))


def cofactor(expr):
    q, r = sp.div(sp.Poly(sp.expand(expr), ZS), sp.Poly(PHI, ZS))
    assert r.is_zero
    return lean_expr_x(sp.expand(q.as_expr()))


def lean_expr_x(e):
    s = lean_expr(e)
    for i in range(5):
        s = s.replace(f"x{i}", f"x {i}")
    return s.replace("z", "ζ")


HEADER_PF = f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PresentationTensors
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PencilForms
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.CentralCharacterPfaffian

/-!
# Pfaffians of `N₀`, `N_∞` in the six-point coordinates

This module is generated by `verification/generate_presentation_certificates.py`.
Over a commutative ring `R` with a root `ζ` of `ζ⁴ + ζ³ + ζ² + ζ + 1`, write
`√5 = 1 + 2(ζ + ζ⁴)` and `λ = sixPointCoordinates ζ` for the six-point linear
forms on binary quartics.  Each identity below is a polynomial identity in `ζ`
and the quartic coordinates `x` that holds modulo the cyclotomic relation; it is
proved by `linear_combination` with an explicit multiple of that relation,
computed by the generator and checked by `ring`.

* `pfaffianSix_tensorZero`: `3 Pf(N₀(x)) = -8 s(λ(x))`.
* `pfaffianSix_tensorInfinity`: `Pf(N_∞(x)) = -8 √5 c(λ(x))`.
* `powerSumCubic_sixPoint` and `paleyTriangleCubic_sixPoint`:
  `7 s(λ(x)) = 30 (K - 10 Cat)` and `7 c(λ(x)) = -10 √5 (K + 18 Cat)`.
* `pfaffianSix_transvectantOne`: `3 Pf(Q₁(x)) = -2 (5 s + 3√5 c)(λ(x))`.
* `sixPointCoordinates_sum`: the six forms sum to zero.
-/

namespace {NAMESPACE}

variable {{R : Type*}} [CommRing R]

'''


def tensor_matrix_lean(name):
    return f"(∑ k, x k • ({name} k).map (Int.cast : ℤ → R))"


def pf_module():
    out = HEADER_PF
    simp_line = ("  simp only [pfaffianSix, powerSumCubic, paleyTriangleCubic, sixPointCoordinates,\n"
                 "    presentationTensorZero, presentationTensorInfinity, catalecticant, kleinCubic,\n"
                 "    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.add_apply, Matrix.smul_apply,\n"
                 "    Matrix.map_apply, Matrix.zero_apply, smul_eq_mul]\n"
                 "  norm_num [triangleSign, paleyMatrix]\n")
    q = cofactor(3 * PF0 + 8 * S_FORM)
    out += ("/-- `3 Pf(N₀(x)) = -8 s(λ(x))`. -/\n"
            "theorem pfaffianSix_tensorZero (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)\n"
            "    (x : Fin 5 → R) :\n"
            f"    3 * pfaffianSix {tensor_matrix_lean('presentationTensorZero')} =\n"
            "      -8 * powerSumCubic (sixPointCoordinates ζ x) := by\n"
            + simp_line +
            f"  linear_combination ({q}) * hζ\n\n")
    q = cofactor(PFI + 8 * R5 * C_FORM)
    out += ("/-- `Pf(N_∞(x)) = -8 √5 c(λ(x))` with `√5 = 1 + 2(ζ + ζ⁴)`. -/\n"
            "theorem pfaffianSix_tensorInfinity (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)\n"
            "    (x : Fin 5 → R) :\n"
            f"    pfaffianSix {tensor_matrix_lean('presentationTensorInfinity')} =\n"
            "      -8 * (1 + 2 * (ζ + ζ ^ 4)) * paleyTriangleCubic (sixPointCoordinates ζ x) := by\n"
            + simp_line +
            f"  linear_combination ({q}) * hζ\n\n")
    q = cofactor(7 * S_FORM - 30 * (K - 10 * J))
    out += ("/-- `7 s(λ(x)) = 30 (K - 10 Cat)`. -/\n"
            "theorem powerSumCubic_sixPoint (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)\n"
            "    (x : Fin 5 → R) :\n"
            "    7 * powerSumCubic (sixPointCoordinates ζ x) =\n"
            "      30 * (kleinCubic x - 10 * catalecticant x) := by\n"
            + simp_line +
            f"  linear_combination ({q}) * hζ\n\n")
    q = cofactor(7 * C_FORM + 10 * R5 * (K + 18 * J))
    out += ("/-- `7 c(λ(x)) = -10 √5 (K + 18 Cat)` with `√5 = 1 + 2(ζ + ζ⁴)`. -/\n"
            "theorem paleyTriangleCubic_sixPoint (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)\n"
            "    (x : Fin 5 → R) :\n"
            "    7 * paleyTriangleCubic (sixPointCoordinates ζ x) =\n"
            "      -10 * (1 + 2 * (ζ + ζ ^ 4)) * (kleinCubic x + 18 * catalecticant x) := by\n"
            + simp_line +
            f"  linear_combination ({q}) * hζ\n\n")
    q = cofactor(3 * pf6(sym_matrix(M1)) + 2 * (5 * S_FORM + 3 * R5 * C_FORM))
    out += ("/-- `3 Pf(Q₁(x)) = -2 (5 s(λ(x)) + 3√5 c(λ(x)))`: the Pfaffian of the\n"
            "`SL₂`-equivariant presentation `Q₁` is a multiple of the chordal member\n"
            "`s + (3/√5) c`. -/\n"
            "theorem pfaffianSix_transvectantOne (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)\n"
            "    (x : Fin 5 → R) :\n"
            f"    3 * pfaffianSix {tensor_matrix_lean('transvectantTensorOne')} =\n"
            "      -2 * (5 * powerSumCubic (sixPointCoordinates ζ x) +\n"
            "        3 * (1 + 2 * (ζ + ζ ^ 4)) * paleyTriangleCubic (sixPointCoordinates ζ x)) := by\n"
            + simp_line.replace("presentationTensorZero, presentationTensorInfinity,", "transvectantTensorOne,") +
            f"  linear_combination ({q}) * hζ\n\n")
    q = cofactor(sum(ELL))
    out += ("/-- The six-point forms sum to zero, so `λ` takes values in the hyperplane `H`. -/\n"
            "theorem sixPointCoordinates_sum (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)\n"
            "    (x : Fin 5 → R) :\n"
            "    ∑ ω, sixPointCoordinates ζ x ω = 0 := by\n"
            "  simp only [sixPointCoordinates, Fin.sum_univ_succ, Fin.sum_univ_zero]\n"
            "  norm_num\n"
            f"  linear_combination ({q}) * hζ\n\n")
    out += f"end {NAMESPACE}\n"
    return out


MODULES = {
    "PresentationTensors.lean": tensors_module,
    "EquivariantPresentationCertificate.lean": cert_module,
    "PfaffianIdentityCertificate.lean": pf_module,
}


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("--write", "--check"):
        sys.exit("usage: generate_presentation_certificates.py --write | --check")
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
