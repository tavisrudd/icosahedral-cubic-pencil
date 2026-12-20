import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Pfaffians of presentations whose centre does not act by a scalar

Let `V'` be a six-dimensional representation of the binary icosahedral group
on which the central element `-1` acts with eigenvalues `+1` on a subspace
`V'_+` of dimension `m` and `-1` on its complement `V'_-`.  In a basis adapted
to `V' = V'_+ ⊕ V'_-` (the first `m` vectors span `V'_+`) the central element is
the diagonal matrix `ε_m = diag(1, …, 1, -1, …, -1)` (`centralSign`).  The
central element acts trivially on the representation `H`, so an equivariant
`N : H → ∧²V'^∨` takes values in skew forms `B` fixed by it:
`ε_i ε_j B_ij = B_ij` for all `i, j`.

`pfaffianSix_of_centralSign_fixed` shows, over a field with `2 ≠ 0`:

* the off-diagonal blocks of `B` vanish (`entry_eq_zero_of_centralSign`), so `B`
  is block diagonal for `V'_+ ⊕ V'_-`;
* if `m` is odd, `Pf B = 0`;
* if `m = 2`, `Pf B = B₀₁ · Pf(B restricted to V'_-)`, and if `m = 4`,
  `Pf B = Pf(B restricted to V'_+) · B₄₅`.

Applied to `B = N(x)`, whose entries are linear forms in `x`, the Pfaffian of
`N` is therefore zero or the product of a linear and a quadratic form, so it is
not the equation of an irreducible cubic unless `m ∈ {0, 6}`, that is, unless
the centre acts on `V'` by a scalar.  The Pfaffian `pfaffianSix` is the
expansion along the first row over the fifteen perfect matchings of six
indices; on skew-symmetric matrices it is the standard Pfaffian.  The step from
an arbitrary basis to an adapted one, which multiplies the Pfaffian by the
determinant of the change of basis, is not formalized here.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

section CommRing

variable {R : Type*} [CommRing R]

/-- The Pfaffian of a six-by-six matrix, expanded along the first row over the
fifteen perfect matchings of `{0, …, 5}`.  On skew-symmetric matrices this is
the standard Pfaffian. -/
def pfaffianSix (A : Matrix (Fin 6) (Fin 6) R) : R :=
  A 0 1 * (A 2 3 * A 4 5 - A 2 4 * A 3 5 + A 2 5 * A 3 4) -
  A 0 2 * (A 1 3 * A 4 5 - A 1 4 * A 3 5 + A 1 5 * A 3 4) +
  A 0 3 * (A 1 2 * A 4 5 - A 1 4 * A 2 5 + A 1 5 * A 2 4) -
  A 0 4 * (A 1 2 * A 3 5 - A 1 3 * A 2 5 + A 1 5 * A 2 3) +
  A 0 5 * (A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3)

/-- The central sign in a basis adapted to `V'_+ ⊕ V'_-` with `dim V'_+ = m`:
`+1` on the first `m` basis vectors and `-1` on the others. -/
def centralSign (m : ℕ) (i : Fin 6) : R :=
  if i.val < m then 1 else -1

end CommRing

section Field

variable {K : Type*} [Field K]

/-- If a matrix is fixed by the central sign, `ε_i ε_j B_ij = B_ij`, and
`2 ≠ 0`, then every entry joining `V'_+` to `V'_-` vanishes. -/
theorem entry_eq_zero_of_centralSign (h2 : (2 : K) ≠ 0) (m : ℕ)
    (B : Matrix (Fin 6) (Fin 6) K)
    (hB : ∀ i j, centralSign m i * centralSign m j * B i j = B i j)
    (i j : Fin 6) (hij : ¬ (i.val < m ↔ j.val < m)) : B i j = 0 := by
  have h := hB i j
  have hprod : centralSign (R := K) m i * centralSign m j = -1 := by
    unfold centralSign
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp_all
  rw [hprod] at h
  have : (2 : K) * B i j = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left h2

/-- Pfaffian of a skew form fixed by the central sign `ε_m`: it vanishes for odd
`m`, and for `m = 2` and `m = 4` it is the product of the Pfaffians of the two
diagonal blocks. -/
theorem pfaffianSix_of_centralSign_fixed (h2 : (2 : K) ≠ 0) (m : ℕ)
    (B : Matrix (Fin 6) (Fin 6) K)
    (hB : ∀ i j, centralSign m i * centralSign m j * B i j = B i j) :
    ((m = 1 ∨ m = 3 ∨ m = 5) → pfaffianSix B = 0) ∧
      (m = 2 → pfaffianSix B = B 0 1 * (B 2 3 * B 4 5 - B 2 4 * B 3 5 + B 2 5 * B 3 4)) ∧
      (m = 4 → pfaffianSix B = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * B 4 5) := by
  have z := entry_eq_zero_of_centralSign h2 m B hB
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    · simp [pfaffianSix, z 0 1 (by decide), z 0 2 (by decide), z 0 3 (by decide),
        z 0 4 (by decide), z 0 5 (by decide)]
    · simp [pfaffianSix, z 0 3 (by decide), z 0 4 (by decide), z 0 5 (by decide),
        z 1 3 (by decide), z 1 4 (by decide), z 1 5 (by decide), z 2 3 (by decide),
        z 2 4 (by decide), z 2 5 (by decide)]
    · simp [pfaffianSix, z 0 5 (by decide), z 1 5 (by decide), z 2 5 (by decide),
        z 3 5 (by decide), z 4 5 (by decide)]
  · rintro rfl
    simp only [pfaffianSix, z 0 2 (by decide), z 0 3 (by decide), z 0 4 (by decide),
      z 0 5 (by decide), z 1 2 (by decide), z 1 3 (by decide), z 1 4 (by decide),
      z 1 5 (by decide)]
    ring
  · rintro rfl
    simp only [pfaffianSix, z 0 4 (by decide), z 0 5 (by decide), z 1 4 (by decide),
      z 1 5 (by decide), z 2 4 (by decide), z 2 5 (by decide), z 3 4 (by decide),
      z 3 5 (by decide)]
    ring

end Field

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
