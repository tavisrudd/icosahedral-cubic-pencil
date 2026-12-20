import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryFormActions
import Mathlib.Tactic.IntervalCases

/-!
# The symmetric powers `Sym^n` of `2 × 2` matrices for `n ≤ 5`

Let `R` be a commutative ring.  `binarySubstitution n g` (module `BinaryFormActions`) is
the matrix of `f ↦ f ∘ g` on binary forms of degree `n` in the monomial basis
`u^{n-i} v^i`; it is a right action.  For `n ≤ 5`:

* `binarySubstitution_mul_of_le_five`: `binarySubstitution n (g h) =
  binarySubstitution n h · binarySubstitution n g`;
* `binarySubstitution_one_of_le_five`, `binarySubstitution_smul_of_le_five`: the identity
  acts trivially and `c g` acts by `cⁿ` times the action of `g`;
* `symmetricPowerHom n`: the monoid homomorphism `A ↦ binarySubstitution n Aᵀ` from
  `2 × 2` matrices to `(n + 1) × (n + 1)` matrices, the matrix form of `Sym^n` of the
  standard representation on column vectors.

Every identity is a polynomial identity in the four entries, checked by `ring` for each
`n` separately; the cases `n = 4, 5` are those of `BinaryFormActions`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Finset Matrix

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 4000000 in
/-- For `n ≤ 3` the substitution action is a right action. -/
private theorem binarySubstitution_mul_of_le_three (n : ℕ) (hn : n ≤ 3)
    (g h : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution n (g * h) = binarySubstitution n h * binarySubstitution n g := by
  interval_cases n <;>
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply,
        Matrix.mul_apply] <;>
      norm_num [sum_range_succ, Nat.choose, Fin.val_succ] <;> ring

/-- For `n ≤ 5` the substitution action on binary forms of degree `n` is a right
action: `binarySubstitution n (g h) = binarySubstitution n h · binarySubstitution n g`. -/
theorem binarySubstitution_mul_of_le_five (n : ℕ) (hn : n ≤ 5) (g h : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution n (g * h) = binarySubstitution n h * binarySubstitution n g := by
  rcases Nat.lt_or_ge n 4 with h3 | h4
  · exact binarySubstitution_mul_of_le_three n (by omega) g h
  · interval_cases n
    · exact binarySubstitution_four_mul g h
    · exact binarySubstitution_five_mul g h

/-- For `n ≤ 5` the identity substitution acts trivially. -/
theorem binarySubstitution_one_of_le_five (n : ℕ) (hn : n ≤ 5) :
    binarySubstitution n (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  interval_cases n <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [binarySubstitution, of_apply] <;>
      norm_num [sum_range_succ, Nat.choose, Fin.val_succ, Matrix.one_apply]

set_option maxHeartbeats 4000000 in
/-- For `n ≤ 5`, scaling the substitution by `c` scales its action by `cⁿ`. -/
theorem binarySubstitution_smul_of_le_five (n : ℕ) (hn : n ≤ 5) (c : R)
    (g : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution n (c • g) = c ^ n • binarySubstitution n g := by
  rcases Nat.lt_or_ge n 4 with h3 | h4
  · interval_cases n <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [binarySubstitution, of_apply,
          smul_apply, smul_eq_mul] <;>
        norm_num [sum_range_succ, Nat.choose, Fin.val_succ] <;> ring
  · interval_cases n
    · exact binarySubstitution_four_smul c g
    · exact binarySubstitution_five_smul c g

/-- The `n`-th symmetric power of the standard representation of `2 × 2` matrices on
column vectors, for `n ≤ 5`: `A ↦ binarySubstitution n Aᵀ`, a monoid homomorphism to the
`(n + 1) × (n + 1)` matrices. -/
def symmetricPowerHom (n : ℕ) (hn : n ≤ 5) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun A := binarySubstitution n Aᵀ
  map_one' := by rw [transpose_one, binarySubstitution_one_of_le_five n hn]
  map_mul' A B := by rw [transpose_mul, binarySubstitution_mul_of_le_five n hn]

/-- The value of `symmetricPowerHom`. -/
theorem symmetricPowerHom_apply (n : ℕ) (hn : n ≤ 5) (A : Matrix (Fin 2) (Fin 2) R) :
    symmetricPowerHom n hn A = binarySubstitution n Aᵀ :=
  rfl

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
