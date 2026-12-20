#!/usr/bin/env python3
"""Generate the kernel certificate for the six-point model of `H = Sym^4 U`.

Output: `TavisRuddFiniteGeom/Papers/IcosahedralCubicPencil/SixPointCertificate.lean`.

The six-point linear forms `lambda_w` on binary quartics (`sixPointCoordinates`
in `PresentationTensors.lean`, label order `inf, 0, 1, 2, 3, 4`) are the rows of
a `6 x 5` matrix `L` over `Z[zeta_5]`.  The generator writes:

* `L` in the computable model `CyclotomicFiveInt` (coefficients of
  `1, zeta, zeta^2, zeta^3`); Lean proves that it is the matrix of
  `sixPointCoordinates`;
* the adjugate `R` of the first five rows `L_5` and `d = det L_5 = 100 sqrt5`;
  Lean checks `R L_5 = L_5 R = d * 1` and that the norm of `d` divides
  `30^200`, so `L` is injective and its image is the sum-zero hyperplane;
* the relabelling matrix `M = [[1, 3], [1, 4]]` of `SL_2(F_5)` and, for each of
  the 120 indices `i` of `BinaryIcosahedralCertificate`, the labels of the
  fractional linear map of `M A_i M^{-1}` (`A_i = icoSL i`).

Lean checks by kernel reduction that `L T(g_S) = P_S L` and
`L T(g~_T) = 25 P_T L` (row permutations `P_S`, `P_T`), that the label table is
multiplicative along the generator steps `icoNext`, and that it sends the two
generators to `P_S` and `P_T`.  Nothing generated here is trusted.

Usage (from the package root):

    uv run --no-project --with sympy==1.14.0 python -I \\
        verification/generate_six_point_certificate.py --write | --check
"""

from __future__ import annotations

import sys
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
OUT = (ROOT / "TavisRuddFiniteGeom" / "Papers" / "IcosahedralCubicPencil" /
       "SixPointCertificate.lean")
NAMESPACE = "TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil"

Z = sp.Symbol("z")
PHI = Z ** 4 + Z ** 3 + Z ** 2 + Z + 1
X = sp.symbols("x0:5")


def red(e):
    return sp.rem(sp.expand(e), PHI, Z)


def coeffs(e):
    """Coefficients of `1, z, z^2, z^3` of a reduced element."""
    p = sp.Poly(red(e), Z)
    c = [0, 0, 0, 0]
    for (k,), v in p.terms():
        c[k] = int(v)
    return c


def model(e):
    c = coeffs(e)
    return f"⟨{c[0]}, {c[1]}, {c[2]}, {c[3]}⟩"


# The six-point forms, transcribed from `sixPointCoordinates`.
def six_point(x):
    x0, x1, x2, x3, x4 = x
    z = Z
    return [5 * x2,
            x0 + 2 * x1 - x2 - 2 * x3 + x4,
            x0 * z ** 2 + 2 * x1 * z - x2 + 2 * x3 * z ** 3 + 2 * x3 * z ** 2 + 2 * x3 * z
            + 2 * x3 + x4 * z ** 3,
            -x0 * z ** 3 - x0 * z ** 2 - x0 * z - x0 + 2 * x1 * z ** 2 - x2 - 2 * x3 * z ** 3
            + x4 * z,
            x0 * z + 2 * x1 * z ** 3 - x2 - 2 * x3 * z ** 2 - x4 * z ** 3 - x4 * z ** 2 - x4 * z
            - x4,
            x0 * z ** 3 - 2 * x1 * z ** 3 - 2 * x1 * z ** 2 - 2 * x1 * z - 2 * x1 - x2
            - 2 * x3 * z + x4 * z ** 2]


L = sp.Matrix([[sp.expand(f).coeff(xk) for xk in X] for f in six_point(X)])
L5 = L[:5, :]
D = red(L5.det())
R = L5.adjugate().applyfunc(red)
assert red(D - 100 * (1 + 2 * (Z + Z ** 4))) == 0, "det L_5 should be 100 sqrt5"
assert all(red(v) == 0 for v in (R * L5 - D * sp.eye(5))), "adjugate identity"


# --- the substitution action on quartic coordinates --------------------------

def binsub(n, g):
    from math import comb
    M = sp.zeros(n + 1, n + 1)
    for i in range(n + 1):
        for j in range(n + 1):
            tot = 0
            for k in range(n - j + 1):
                for m in range(j + 1):
                    if k + m == i:
                        tot += (comb(n - j, k) * comb(j, m) * g[0, 0] ** (n - j - k)
                                * g[0, 1] ** k * g[1, 0] ** (j - m) * g[1, 1] ** m)
            M[i, j] = tot
    return M


def quartic_action(g):
    return binsub(4, g.T).T


GS = sp.Matrix([[Z ** 3, 0], [0, Z ** 2]])
GT = sp.Matrix([[Z ** 4 - Z, Z ** 2 - Z ** 3], [Z ** 2 - Z ** 3, Z - Z ** 4]])

# --- labels of P^1(F_5) and the relabelled fractional linear maps ------------


def point(i):
    return None if i == 0 else i - 1


def label(w):
    return 0 if w is None else w + 1


def mobius_label(a, b, c, d, i):
    w = point(i)
    if w is None:
        return label(None if c % 5 == 0 else (a * pow(c, 3, 5)) % 5)
    den = (c * w + d) % 5
    return label(None if den == 0 else ((a * w + b) * pow(den, 3, 5)) % 5)


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) % 5 for j in range(2)]
            for i in range(2)]


RELABEL = [[1, 3], [1, 4]]
RELABEL_INV = [[4, 2], [4, 1]]
assert mat_mul(RELABEL, RELABEL_INV) == [[1, 0], [0, 1]]

PERM_S = [0, 2, 3, 4, 5, 1]   # w -> w + 1
PERM_T = [1, 0, 5, 3, 4, 2]   # w -> -1/w


def row_perm(perm):
    return sp.Matrix([list(L.row(perm[w])) for w in range(6)])


assert all(red(v) == 0 for v in (L * quartic_action(GS) - row_perm(PERM_S)))
assert all(red(v) == 0 for v in (L * quartic_action(GT) - 25 * row_perm(PERM_T)))


def ico_sl_table():
    """The table `icoSL` and the generator steps `icoNext`, read from the Lean source."""
    import re
    src = (OUT.parent / "BinaryIcosahedralCertificate.lean").read_text(encoding="utf-8")
    body = src.split("def icoSL : Fin 120 → Matrix (Fin 2) (Fin 2) (ZMod 5) :=", 1)[1]
    body = body.split("/--", 1)[0]
    mats = re.findall(r"!!\[(-?\d+), (-?\d+); (-?\d+), (-?\d+)\]", body)
    assert len(mats) == 120
    return [[[int(a) % 5, int(b) % 5], [int(c) % 5, int(d) % 5]] for a, b, c, d in mats]


def label_table():
    rows = []
    for A in ico_sl_table():
        B = mat_mul(mat_mul(RELABEL, A), RELABEL_INV)
        rows.append([mobius_label(B[0][0], B[0][1], B[1][0], B[1][1], w) for w in range(6)])
    return rows


def lean_matrix(Mx, n_rows, n_cols):
    rows = []
    for i in range(n_rows):
        rows.append(", ".join(model(Mx[i, j]) for j in range(n_cols)))
    return "!![" + ";\n    ".join(rows) + "]"


def module() -> str:
    labels = label_table()
    assert labels[0] == list(range(6))
    table = ",\n    ".join("![" + ", ".join(str(v) for v in row) + "]" for row in labels)
    return f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.EquivariantPresentationCertificate
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralCertificate
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralCharacterData
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.ProjectiveLineFive

/-!
# Kernel certificate for the six-point model of `H = Sym⁴ U`

This module is generated by `verification/generate_six_point_certificate.py`.
All statements are checked by kernel reduction (`decide +kernel`) in the
computable model `CyclotomicFiveInt` of `ℤ[ζ₅]`, in `ZMod 5` and on `Fin 6`; the
generator only supplies the data.

* `sixPointMatrix`: the `6 × 5` matrix `L` of the six-point linear forms `λ_ω` on the
  coordinates of binary quartics (rows in the label order `∞, 0, 1, 2, 3, 4`).
* `sixPointAdjugate`, `sixPointDeterminant`: the adjugate `R` of the first five rows
  `L₅` of `L` and `d = det L₅ = 100 √5`, with `R L₅ = L₅ R = d · 1`
  (`sixPointAdjugate_mul`, `mul_sixPointAdjugate`); the norm of `d` divides `30²⁰⁰`.
* `sixPointMatrix_column_sum`: every column of `L` sums to zero.
* `sixPointMatrix_mul_quarticS`, `sixPointMatrix_mul_quarticT`: `L T(g_S) = P_S L`
  and `L T(g̃_T) = 25 P_T L`, where `T(g)` is the quartic coordinate action and
  `P_S`, `P_T` permute the rows by the label maps `w ↦ w + 1` and `w ↦ -1/w`
  (`sixPointPermS`, `sixPointPermT`).
* `sixPointLabel i`: the labels of the fractional linear map of `M A_i M⁻¹` on
  `P¹(F₅)`, where `A_i = icoSL i` and `M = [[1, 3], [1, 4]]`.  The table equals the
  `mobiusLabel` evaluation (`sixPointLabel_eq_mobiusLabel`), is the identity at
  index `0`, follows the generator steps `icoNext 0`, `icoNext 1` by composition
  (`sixPointLabel_next_S`, `sixPointLabel_next_T`), and gives `P_S`, `P_T` on the
  two generators.
-/

namespace {NAMESPACE}

open CyclotomicFiveInt Matrix

/-- The six-point linear forms on quartic coordinates, in the model of `ℤ[ζ₅]`. -/
def sixPointMatrix : Matrix (Fin 6) (Fin 5) CyclotomicFiveInt :=
  {lean_matrix(L, 6, 5)}

/-- The adjugate of the first five rows of `sixPointMatrix`. -/
def sixPointAdjugate : Matrix (Fin 5) (Fin 5) CyclotomicFiveInt :=
  {lean_matrix(R, 5, 5)}

/-- The determinant `100 √5` of the first five rows of `sixPointMatrix`. -/
def sixPointDeterminant : CyclotomicFiveInt := {model(D)}

/-- The label map `w ↦ w + 1` of `P¹(F₅)` (labels `∞, 0, …, 4` as `0, …, 5`). -/
def sixPointPermS : Fin 6 → Fin 6 := ![{", ".join(map(str, PERM_S))}]

/-- The label map `w ↦ -1/w` of `P¹(F₅)`. -/
def sixPointPermT : Fin 6 → Fin 6 := ![{", ".join(map(str, PERM_T))}]

/-- The relabelling matrix `M = [[1, 3], [1, 4]]` of `SL₂(F₅)`. -/
def sixPointRelabel : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 3; 1, 4]

/-- The inverse `[[4, 2], [4, 1]]` of `sixPointRelabel`. -/
def sixPointRelabelInv : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![4, 2; 4, 1]

/-- The labels of the fractional linear map of `M A_i M⁻¹`, `A_i = icoSL i`. -/
def sixPointLabel : Fin 120 → Fin 6 → Fin 6 :=
  ![{table}]

/-- `R L₅ = d · 1`. -/
theorem sixPointAdjugate_mul :
    sixPointAdjugate * sixPointMatrix.submatrix Fin.castSucc id =
      sixPointDeterminant • (1 : Matrix (Fin 5) (Fin 5) CyclotomicFiveInt) := by
  decide +kernel

/-- `L₅ R = d · 1`. -/
theorem mul_sixPointAdjugate :
    sixPointMatrix.submatrix Fin.castSucc id * sixPointAdjugate =
      sixPointDeterminant • (1 : Matrix (Fin 5) (Fin 5) CyclotomicFiveInt) := by
  decide +kernel

/-- The norm of `d` divides `30²⁰⁰`. -/
theorem sixPointDeterminant_norm : HasNormDividingThirtyPower sixPointDeterminant := by
  decide +kernel

/-- The six forms sum to zero. -/
theorem sixPointMatrix_column_sum : ∀ k, ∑ w, sixPointMatrix w k = 0 := by
  decide +kernel

/-- `L T(g_S) = P_S L`. -/
theorem sixPointMatrix_mul_quarticS :
    sixPointMatrix * quarticCoordinateAction modelGeneratorS =
      sixPointMatrix.submatrix sixPointPermS id := by
  decide +kernel

/-- `L T(g̃_T) = 25 P_T L`. -/
theorem sixPointMatrix_mul_quarticT :
    sixPointMatrix * modelScaledGeneratorT_quartic =
      (25 : CyclotomicFiveInt) • sixPointMatrix.submatrix sixPointPermT id := by
  decide +kernel

/-- The label table is the fractional linear map of `M A_i M⁻¹`. -/
theorem sixPointLabel_eq_mobiusLabel : ∀ i w,
    sixPointLabel i w =
      mobiusLabel ((sixPointRelabel * icoSL i * sixPointRelabelInv) 0 0)
        ((sixPointRelabel * icoSL i * sixPointRelabelInv) 0 1)
        ((sixPointRelabel * icoSL i * sixPointRelabelInv) 1 0)
        ((sixPointRelabel * icoSL i * sixPointRelabelInv) 1 1) w := by
  decide +kernel

/-- `M M⁻¹ = 1`. -/
theorem sixPointRelabel_mul_inv : sixPointRelabel * sixPointRelabelInv = 1 := by
  decide +kernel

/-- The table at the identity index. -/
theorem sixPointLabel_zero : sixPointLabel 0 = id := by
  decide +kernel

/-- The table follows right multiplication by `g_S`. -/
theorem sixPointLabel_next_S : ∀ i,
    sixPointLabel i ∘ sixPointLabel (icoNext 0 0) = sixPointLabel (icoNext 0 i) := by
  decide +kernel

/-- The table follows right multiplication by `g_T`. -/
theorem sixPointLabel_next_T : ∀ i,
    sixPointLabel i ∘ sixPointLabel (icoNext 1 0) = sixPointLabel (icoNext 1 i) := by
  decide +kernel

/-- The generators act by `P_S` and `P_T`. -/
theorem sixPointLabel_generators :
    sixPointLabel (icoNext 0 0) = sixPointPermS ∧ sixPointLabel (icoNext 1 0) = sixPointPermT := by
  decide +kernel

end {NAMESPACE}
'''


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("--write", "--check"):
        sys.exit("usage: generate_six_point_certificate.py --write | --check")
    text = module()
    if sys.argv[1] == "--write":
        OUT.write_text(text, encoding="utf-8")
    elif not OUT.is_file() or OUT.read_text(encoding="utf-8") != text:
        sys.exit("MISMATCH: SixPointCertificate.lean")
    print("OK")


if __name__ == "__main__":
    main()
