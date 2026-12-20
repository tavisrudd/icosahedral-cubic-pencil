#!/usr/bin/env python3
"""Generate the character and irreducibility certificates of the binary icosahedral group.

The 120 scaled matrices X~_i = sqrt5 X_i of the binary model, their right-multiplication
tables and their matching with SL_2(F_5) come from
`generate_binary_icosahedral_certificate.py` (module `BinaryIcosahedralCertificate`).
This generator adds, for the nine representations

    Sym^n U (n = 0, ..., 5),  U',  Sym^2 U',  U (x) U',

where U is the defining representation, U' its Galois twist zeta -> zeta^2 and
U (x) U' their Kronecker product, the following data:

* the index of the inverse of every element, read off SL_2(F_5);
* a class map to nine classes, a representative of every class and, for every
  element, a conjugator onto the representative of its class (all in SL_2(F_5));
* the value of every character on every class, as an element of Z[zeta_5];
* irreducibility witnesses for every representation (see below).

Lean recomputes the scaled representation matrices from X~_i (the substitution
matrices `binarySubstitution n` of `BinaryFormActions`, the Galois conjugate
`modelConj 2` and the Kronecker product), so no representation matrix is tabulated
here; it checks every table and every identity by kernel reduction:

* the inverse, class and conjugator tables against `icoSL`, and the class sizes;
* trace(M_r(X~_i)) = s_r * chi_r(class i), s_r the scale of representation r;
* the orthonormality sums  sum_c |c| chi_a(c) chi_b(c) = 120 delta_ab;
* for every representation, with a base index o whose weight for g_S is simple:
  the weight projector  sum_j lambda_o^{-j} M(g_S^j) = 5 s E_oo, and elements whose
  base columns M(x) e_o, respectively base rows e_o^T M(y), form a matrix with the
  listed adjugate and a determinant whose norm divides 30^200.

Outputs (package-relative):
`BinaryIcosahedralCharacterData.lean`, `BinaryIcosahedralClassCertificate.lean` and
`BinaryIcosahedralRepresentationCertificate.lean` under
`TavisRuddFiniteGeom/Papers/IcosahedralCubicPencil/`.  Nothing generated here is trusted.

Usage (from the package root):

    uv run --no-project python -I verification/generate_binary_icosahedral_characters.py \\
        --write | --check
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_binary_icosahedral_certificate as bic  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
PKG = ROOT / "TavisRuddFiniteGeom" / "Papers" / "IcosahedralCubicPencil"
OUT_DATA = PKG / "BinaryIcosahedralCharacterData.lean"
OUT_CLASS = PKG / "BinaryIcosahedralClassCertificate.lean"
OUT_REP = PKG / "BinaryIcosahedralRepresentationCertificate.lean"
NAMESPACE = bic.NAMESPACE

ZERO, ONE = bic.ZERO, bic.ONE
add, mul, neg, scal, conj = bic.add, bic.mul, bic.neg, bic.scal, bic.conj
R5 = bic.R5
X = bic.ELEMS
PSI = bic.PSI
N = 120


def subst(n, g):
    """binarySubstitution n g: entry (i, j) is the coefficient of u^{n-i} v^i in
    (g00 u + g01 v)^{n-j} (g10 u + g11 v)^j."""
    M = [[ZERO] * (n + 1) for _ in range(n + 1)]
    for j in range(n + 1):
        for k in range(n - j + 1):
            for l in range(j + 1):
                c = comb(n - j, k) * comb(j, l)
                t = scal(c, ONE)
                for _ in range(n - j - k):
                    t = mul(t, g[0][0])
                for _ in range(k):
                    t = mul(t, g[0][1])
                for _ in range(j - l):
                    t = mul(t, g[1][0])
                for _ in range(l):
                    t = mul(t, g[1][1])
                M[k + l][j] = add(M[k + l][j], t)
    return M


def transpose(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def conj2(A):
    return [[conj(e, 2) for e in r] for r in A]


def kron(A, B):
    # index (a, b) -> 2 a + b, matching the lexicographic order of Fin 2 × Fin 2
    return [[mul(A[a][c], B[b][d]) for c in range(2) for d in range(2)]
            for a in range(2) for b in range(2)]


def mpow(a, n):
    r = ONE
    for _ in range(n):
        r = mul(r, a)
    return r


# The nine representations: (name, dimension, scale, model matrix of element i).
REPS = []
for n in range(6):
    REPS.append((f"Sym{n}", n + 1, mpow(R5, n), lambda i, n=n: subst(n, transpose(X[i]))))
REPS.append(("Twist1", 2, neg(R5), lambda i: subst(1, transpose(conj2(X[i])))))
REPS.append(("Twist2", 3, bic.Z(5), lambda i: subst(2, transpose(conj2(X[i])))))
REPS.append(("Kron", 4, bic.Z(-5), lambda i: kron(X[i], conj2(X[i]))))
assert conj(R5, 2) == neg(R5)

MATS = [[rep[3](i) for i in range(N)] for rep in REPS]


def trace(A):
    r = ZERO
    for k in range(len(A)):
        r = add(r, A[k][k])
    return r


def divide(a, s):
    q = mul(a, bic.inv(s))
    assert all(x.denominator == 1 for x in q)
    return q


CHAR = [[divide(trace(MATS[r][i]), REPS[r][2]) for i in range(N)] for r in range(9)]

# inverses from SL_2(F_5)
SLI = {A: i for i, A in enumerate(PSI)}
INV = [SLI[((A[1][1], (-A[0][1]) % 5), ((-A[1][0]) % 5, A[0][0]))] for A in PSI]
assert all(bic.m5(PSI[i], PSI[INV[i]]) == ((1, 0), (0, 1)) for i in range(N))

# conjugacy classes in SL_2(F_5), ordered by first occurrence
CLASS = [None] * N
REPR = []
CONJ = [None] * N
for i in range(N):
    if CLASS[i] is not None:
        continue
    c = len(REPR)
    REPR.append(i)
    for h in range(N):
        # PSI[h] * PSI[j] = PSI[i] * PSI[h], i.e. j = h^{-1} i h
        j = SLI[bic.m5(bic.m5(PSI[INV[h]], PSI[i]), PSI[h])]
        if CLASS[j] is None:
            CLASS[j] = c
            CONJ[j] = h
assert len(REPR) == 9
for j in range(N):
    assert bic.m5(PSI[CONJ[j]], PSI[j]) == bic.m5(PSI[REPR[CLASS[j]]], PSI[CONJ[j]])
    assert CLASS[INV[j]] == CLASS[j]

VALUE = [[CHAR[r][REPR[c]] for c in range(9)] for r in range(9)]
assert all(CHAR[r][i] == VALUE[r][CLASS[i]] for r in range(9) for i in range(N))
for a in range(9):
    for b in range(9):
        s = ZERO
        for i in range(N):
            s = add(s, mul(CHAR[a][i], CHAR[b][INV[i]]))
        assert s == bic.Z(120 if a == b else 0), (a, b, s)


def is_zero(a):
    return all(x == 0 for x in a)


def det(A):
    n = len(A)
    if n == 0:
        return ONE
    r = ZERO
    for j in range(n):
        if is_zero(A[0][j]):
            continue
        minor = [row[:j] + row[j + 1:] for row in A[1:]]
        t = mul(A[0][j], det(minor))
        r = add(r, t if j % 2 == 0 else neg(t))
    return r


def adjugate(A):
    n = len(A)
    adj = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [row[:j] + row[j + 1:] for k, row in enumerate(A) if k != i]
            c = det(minor)
            adj[j][i] = c if (i + j) % 2 == 0 else neg(c)
    return adj


SMOOTH = 30 ** 200


def smooth(a):
    if is_zero(a):
        return False
    n = abs(bic.norm(a))
    return SMOOTH % n == 0


GS = bic.NEXT[0][0]                       # index of g_S
POW_S = [0]
for _ in range(4):
    POW_S.append(bic.NEXT[0][POW_S[-1]])  # indices of g_S^j, j = 0..4


def projector(r):
    """A simple weight o of g_S and coefficients c_j = lambda_o^{-j} with
    sum_j c_j M(g_S^j) = 5 s E_oo."""
    d, sc = REPS[r][1], REPS[r][2]
    D = MATS[r][GS]
    for o in range(d):
        lam = divide(D[o][o], sc)
        lam_inv = bic.inv(lam)
        coef = [mpow(lam_inv, j) for j in range(5)]
        ok = True
        for a in range(d):
            for b in range(d):
                t = ZERO
                for j in range(5):
                    t = add(t, mul(coef[j], MATS[r][POW_S[j]][a][b]))
                want = scal(5, sc) if (a, b) == (o, o) else ZERO
                ok = ok and t == want
        if ok:
            return o, coef, scal(5, sc)
    raise AssertionError(r)


def spanning(r, o, column):
    """d element indices whose column (resp. row) o has a smooth determinant."""
    d = REPS[r][1]
    M = MATS[r]
    vec = (lambda i: [M[i][a][o] for a in range(d)]) if column else (lambda i: [M[i][o][b] for b in range(d)])
    rng = random.Random(1000 * r + int(column))
    for _ in range(100000):
        combo = sorted(rng.sample(range(N), d))
        A = [vec(i) for i in combo]          # rows: the vectors
        D = det(A)
        if smooth(D):
            return list(combo), A, adjugate(A), D
    raise AssertionError((r, column))


WIT = []
for r in range(9):
    o, coef, sE = projector(r)
    ccols, Acol, adjcol, dcol = spanning(r, o, True)
    rrows, Arow, adjrow, drow = spanning(r, o, False)
    WIT.append((o, coef, sE, ccols, adjcol, dcol, rrows, adjrow, drow))


def elt(a):
    return "⟨" + ", ".join(str(int(x)) for x in a) + "⟩"



# ---------------------------------------------------------------------------
# Lean output

LEAN_NAME = ["symmetricPower0", "symmetricPower1", "symmetricPower2", "symmetricPower3",
             "symmetricPower4", "symmetricPower5", "twistedSymmetricPower1",
             "twistedSymmetricPower2", "kroneckerTwist"]
MODEL = ["symmetricPowerModel 0", "symmetricPowerModel 1", "symmetricPowerModel 2",
         "symmetricPowerModel 3", "symmetricPowerModel 4", "symmetricPowerModel 5",
         "twistedSymmetricPowerModel 1", "twistedSymmetricPowerModel 2", "kroneckerModel"]
SCALE = ["sqrtFiveModel ^ 0", "sqrtFiveModel ^ 1", "sqrtFiveModel ^ 2", "sqrtFiveModel ^ 3",
         "sqrtFiveModel ^ 4", "sqrtFiveModel ^ 5", "(-sqrtFiveModel) ^ 1", "(-sqrtFiveModel) ^ 2",
         "sqrtFiveModel * -sqrtFiveModel"]
DESC = ["Sym⁰ U", "U = Sym¹ U", "Sym² U", "Sym³ U", "Sym⁴ U", "Sym⁵ U", "U'", "Sym² U'",
        "U ⊗ U'"]
assert [mpow(R5, n) for n in range(6)] == [REPS[r][2] for r in range(6)]
assert REPS[6][2] == neg(R5) and REPS[7][2] == mul(neg(R5), neg(R5))
assert REPS[8][2] == mul(R5, neg(R5))


def index_type(r):
    return "Fin 2 × Fin 2" if r == 8 else f"Fin {REPS[r][1]}"


def index_lit(r, k):
    return f"(({k // 2}, {k % 2}) : Fin 2 × Fin 2)" if r == 8 else f"({k} : Fin {REPS[r][1]})"


def fin_list(xs):
    return "![" + ", ".join(str(x) for x in xs) + "]"


def elt_list(xs):
    return "![" + ", ".join(elt(x) for x in xs) + "]"


def table(rows):
    return "![" + ",\n    ".join(elt_list(r) for r in rows) + "]"


def indexed_table(r, rows, outer_iota):
    """A table with rows `rows`; for the Kronecker representation the index type
    `Fin 2 × Fin 2` is read through `finProdFinEquiv`."""
    body = "![" + ", ".join(elt_list(row) for row in rows) + "]"
    if r != 8:
        return body
    if outer_iota:
        return f"fun p m => ({body} : Fin 4 → Fin 4 → CyclotomicFiveInt) (finProdFinEquiv p) m"
    return f"fun m p => ({body} : Fin 4 → Fin 4 → CyclotomicFiveInt) m (finProdFinEquiv p)"


def witness_check(r):
    """Re-check the witnesses in Python in the form Lean states them."""
    o, coef, sE, cols, adjc, dc, rows, adjr, dr = WIT[r]
    d = REPS[r][1]
    M = MATS[r]
    Cp = [[adjc[b][m] for b in range(d)] for m in range(d)]     # C'[m][b]
    Rp = [[adjr[a][m] for m in range(d)] for a in range(d)]     # R'[a][m]
    for a in range(d):
        for b in range(d):
            t = ZERO
            for m in range(d):
                t = add(t, mul(M[cols[m]][a][o], Cp[m][b]))
            assert t == (dc if a == b else ZERO)
            t = ZERO
            for m in range(d):
                t = add(t, mul(Rp[a][m], M[rows[m]][o][b]))
            assert t == (dr if a == b else ZERO)
    assert smooth(sE) and smooth(dc) and smooth(dr)
    return Cp, Rp


def data_module():
    out = []
    for r in range(9):
        o, coef, sE, cols, adjc, dc, rows, adjr, dr = WIT[r]
        Cp, Rp = witness_check(r)
        n, T, it = LEAN_NAME[r], MODEL[r], index_type(r)
        out.append(f"""/-- Irreducibility witnesses for `{DESC[r]}`: the base index, the coefficients of the
weight projector onto it over the powers of `g_S`, and the elements whose base columns and
base rows form invertible matrices, with the adjugates and determinants. -/
def {n}Base : {it} := {index_lit(r, o)}

/-- Weight projector coefficients `λ⁻ʲ` for `{DESC[r]}`. -/
def {n}ProjectorCoeff : Fin 5 → CyclotomicFiveInt := {elt_list(coef)}

/-- The scalar `5 s` of the weight projector for `{DESC[r]}`. -/
def {n}ProjectorScalar : CyclotomicFiveInt := {elt(sE)}

/-- Elements whose base columns span, for `{DESC[r]}`. -/
def {n}ColumnIndex : Fin {len(cols)} → Fin 120 := {fin_list(cols)}

/-- Adjugate of the matrix of base columns, for `{DESC[r]}`. -/
def {n}ColumnAdjugate : Fin {len(cols)} → {it} → CyclotomicFiveInt :=
  {indexed_table(r, Cp, False)}

/-- Determinant of the matrix of base columns, for `{DESC[r]}`. -/
def {n}ColumnDeterminant : CyclotomicFiveInt := {elt(dc)}

/-- Elements whose base rows span the dual, for `{DESC[r]}`. -/
def {n}RowIndex : Fin {len(rows)} → Fin 120 := {fin_list(rows)}

/-- Adjugate of the matrix of base rows, for `{DESC[r]}`. -/
def {n}RowAdjugate : {it} → Fin {len(rows)} → CyclotomicFiveInt :=
  {indexed_table(r, Rp, True)}

/-- Determinant of the matrix of base rows, for `{DESC[r]}`. -/
def {n}RowDeterminant : CyclotomicFiveInt := {elt(dr)}
""")
    witnesses = "\n".join(out)
    values = table(VALUE)
    return f"""import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralCertificate
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryFormActions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Characters of the binary icosahedral group: model matrices and tables

This module is generated by `verification/generate_binary_icosahedral_characters.py`.

The elements of the binary icosahedral group are the matrices `X_i = X̃_i / √5`,
`i : Fin 120`, of `BinaryIcosahedralCertificate`, with `X̃_i = icoElement i` over the
model `CyclotomicFiveInt` of `ℤ[ζ₅]`.  This module defines the scaled matrices of nine
representations on these elements and tabulates the data that the kernel checks in
`BinaryIcosahedralClassCertificate` and `BinaryIcosahedralRepresentationCertificate`:

* `symmetricPowerModel n i = binarySubstitution n X̃_iᵀ`, the matrix of `Sym^n U` at
  `X_i` multiplied by `√5ⁿ` (`n ≤ 5`, `U` the defining representation);
* `twistedSymmetricPowerModel n i`, the same for the Galois conjugate `ζ ↦ ζ²` of `X̃_i`
  (`icoTwistedElement i`), the matrix of `Sym^n U'` multiplied by `(-√5)ⁿ`;
* `kroneckerModel i = X̃_i ⊗ icoTwistedElement i`, the matrix of `U ⊗ U'` multiplied by
  `-5`;
* `icoInverse`, `icoClass`, `icoClassRepresentative`, `icoConjugator`, `icoClassSize`: the
  index of the inverse, a class map onto nine classes with representatives and conjugators,
  and the class sizes, all read off the matching `icoSL` with `SL₂(F₅)`;
* `characterValue r c`: the value on class `c` of the character of representation `r`, in
  the order `Sym⁰ U, …, Sym⁵ U, U', Sym² U', U ⊗ U'`;
* for every representation, irreducibility witnesses: a base index whose weight for
  `g_S = diag(ζ³, ζ²)` is simple, with the coefficients `λ⁻ʲ` of the projector
  `∑ⱼ λ⁻ʲ g_Sʲ` onto it, and elements whose base columns, respectively base rows, form a
  matrix with an explicit adjugate and a determinant whose norm divides `30²⁰⁰`.

No table is trusted: every identity relating them is checked by kernel reduction in the two
certificate modules.
-/

namespace {NAMESPACE}

open CyclotomicFiveInt Matrix

/-- The Galois conjugate `ζ ↦ ζ²` of the scaled matrix `X̃_i`. -/
def icoTwistedElement (i : Fin 120) : Matrix (Fin 2) (Fin 2) CyclotomicFiveInt :=
  Matrix.of fun a b => modelConj 2 (icoElement i a b)

/-- `√5ⁿ` times the matrix of `Sym^n U` at `X_i`: `binarySubstitution n X̃_iᵀ`. -/
def symmetricPowerModel (n : ℕ) (i : Fin 120) : Matrix (Fin (n + 1)) (Fin (n + 1)) CyclotomicFiveInt :=
  binarySubstitution n (Matrix.of (icoElement i))ᵀ

/-- `(-√5)ⁿ` times the matrix of `Sym^n U'` at `X_i`. -/
def twistedSymmetricPowerModel (n : ℕ) (i : Fin 120) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) CyclotomicFiveInt :=
  binarySubstitution n (icoTwistedElement i)ᵀ

/-- `-5` times the matrix of `U ⊗ U'` at `X_i`. -/
def kroneckerModel (i : Fin 120) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) CyclotomicFiveInt :=
  Matrix.kroneckerMap (· * ·) (Matrix.of (icoElement i)) (icoTwistedElement i)

/-- The index of the inverse element. -/
def icoInverse : Fin 120 → Fin 120 := {fin_list(INV)}

/-- The class of an element, one of nine. -/
def icoClass : Fin 120 → Fin 9 := {fin_list(CLASS)}

/-- A representative of each class. -/
def icoClassRepresentative : Fin 9 → Fin 120 := {fin_list(REPR)}

/-- An element conjugating each element onto the representative of its class. -/
def icoConjugator : Fin 120 → Fin 120 := {fin_list(CONJ)}

/-- The number of elements in each class. -/
def icoClassSize : Fin 9 → ℕ := {fin_list([CLASS.count(c) for c in range(9)])}

/-- `characterValue r c`: the character of representation `r` on class `c`. -/
def characterValue : Fin 9 → Fin 9 → CyclotomicFiveInt :=
  {values}

/-- The indices of `g_Sʲ`, `j = 0, …, 4`. -/
def icoTorusIndex : Fin 5 → Fin 120 := {fin_list(POW_S)}

/-- `d` is non-zero with a norm dividing `30²⁰⁰`, witnessed by the product of its conjugates. -/
def HasNormDividingThirtyPower (d : CyclotomicFiveInt) : Prop :=
  let n := d * (modelConj 2 d * modelConj 3 d * modelConj 4 d)
  n.c1 = 0 ∧ n.c2 = 0 ∧ n.c3 = 0 ∧ n.c0 ≠ 0 ∧ n.c0 ∣ 30 ^ 200

instance (d : CyclotomicFiveInt) : Decidable (HasNormDividingThirtyPower d) := by
  unfold HasNormDividingThirtyPower
  infer_instance

{witnesses}
end {NAMESPACE}
"""


def class_module():
    return f"""import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralCharacterData

/-!
# Characters of the binary icosahedral group: class tables

This module is generated by `verification/generate_binary_icosahedral_characters.py`.
Kernel checks (`decide +kernel`) of the tables of `BinaryIcosahedralCharacterData` against
the matching `icoSL` of the 120 elements with `SL₂(F₅)`:

* `icoInverse_spec`: `icoSL i · icoSL (icoInverse i) = 1`;
* `icoConjugator_spec`: `icoSL (icoConjugator i) · icoSL i =
  icoSL (icoClassRepresentative (icoClass i)) · icoSL (icoConjugator i)`, so every element
  is conjugate to the representative of its class;
* `icoClass_inverse`: an element and its inverse lie in the same class;
* `icoClassSize_spec`: the class sizes;
* `characterValue_orthonormal`: `∑_c |c| χ_a(c) χ_b(c) = 120 δ_ab` in `ℤ[ζ₅]`.
-/

namespace {NAMESPACE}

/-- `icoInverse i` is the index of the inverse. -/
theorem icoInverse_spec : ∀ i, icoSL i * icoSL (icoInverse i) = 1 := by
  decide +kernel

/-- Every element is conjugate to the representative of its class. -/
theorem icoConjugator_spec : ∀ i, icoSL (icoConjugator i) * icoSL i =
    icoSL (icoClassRepresentative (icoClass i)) * icoSL (icoConjugator i) := by
  decide +kernel

/-- An element and its inverse lie in the same class. -/
theorem icoClass_inverse : ∀ i, icoClass (icoInverse i) = icoClass i := by
  decide +kernel

/-- The class sizes. -/
theorem icoClassSize_spec :
    ∀ c, (Finset.univ.filter fun i => icoClass i = c).card = icoClassSize c := by
  decide +kernel

/-- Orthonormality of the tabulated characters, weighted by class sizes. -/
theorem characterValue_orthonormal : ∀ a b, ∑ c, (icoClassSize c : CyclotomicFiveInt) *
    characterValue a c * characterValue b c = if a = b then 120 else 0 := by
  decide +kernel

end {NAMESPACE}
"""


def rep_module():
    out = []
    for r in range(9):
        n, T, S = LEAN_NAME[r], MODEL[r], SCALE[r]
        out.append(f"""/-- `{DESC[r]}`: its traces are `s` times the tabulated character values. -/
theorem {n}_trace : ∀ i, Matrix.trace ({T} i) = ({S}) * characterValue {r} (icoClass i) := by
  decide +kernel

/-- `{DESC[r]}`: the weight projector onto the base index. -/
theorem {n}_projector : ∀ a b, ∑ j, {n}ProjectorCoeff j * {T} (icoTorusIndex j) a b =
    if a = {n}Base ∧ b = {n}Base then {n}ProjectorScalar else 0 := by
  decide +kernel

/-- `{DESC[r]}`: the base columns span. -/
theorem {n}_columns : ∀ a b, ∑ m, {T} ({n}ColumnIndex m) a {n}Base * {n}ColumnAdjugate m b =
    if a = b then {n}ColumnDeterminant else 0 := by
  decide +kernel

/-- `{DESC[r]}`: the base rows span the dual. -/
theorem {n}_rows : ∀ a b, ∑ m, {n}RowAdjugate a m * {T} ({n}RowIndex m) {n}Base b =
    if a = b then {n}RowDeterminant else 0 := by
  decide +kernel

/-- `{DESC[r]}`: the scalars have norms dividing `30²⁰⁰`. -/
theorem {n}_scalars : HasNormDividingThirtyPower {n}ProjectorScalar ∧
    HasNormDividingThirtyPower {n}ColumnDeterminant ∧
    HasNormDividingThirtyPower {n}RowDeterminant := by
  decide +kernel
""")
    body = "\n".join(out)
    return f"""import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralCharacterData

/-!
# Characters of the binary icosahedral group: representation checks

This module is generated by `verification/generate_binary_icosahedral_characters.py`.
For each of the nine model representations `T` of `BinaryIcosahedralCharacterData` with
scale `s` (`√5ⁿ` for `Sym^n U`, `(-√5)ⁿ` for `Sym^n U'`, `-5` for `U ⊗ U'`), kernel
checks (`decide +kernel`) in `ℤ[ζ₅]`:

* `_trace`: `trace (T i) = s · characterValue r (icoClass i)` for all 120 elements;
* `_projector`: `∑ⱼ λ⁻ʲ T(g_Sʲ) = 5 s E_oo` for the base index `o`;
* `_columns`, `_rows`: the base columns `T(x_m) e_o`, respectively the base rows
  `e_oᵀ T(y_m)`, of the listed elements form a matrix whose product with the listed
  adjugate is the listed determinant times the identity;
* `_scalars`: `5 s` and both determinants have norms dividing `30²⁰⁰`.
-/

namespace {NAMESPACE}

open CyclotomicFiveInt

{body}
end {NAMESPACE}
"""


OUTPUTS = [(OUT_DATA, data_module), (OUT_CLASS, class_module), (OUT_REP, rep_module)]


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("--write", "--check"):
        sys.exit("usage: generate_binary_icosahedral_characters.py --write | --check")
    for path, make in OUTPUTS:
        text = make()
        if sys.argv[1] == "--write":
            path.write_text(text, encoding="utf-8")
        elif not path.is_file() or path.read_text(encoding="utf-8") != text:
            sys.exit(f"MISMATCH: {path.name}")
    print("OK")


if __name__ == "__main__":
    main()
