import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinMember

/-!
# The bound on the projective linear automorphisms of Klein's cubic

The cubic is the form ∑ᵢ xᵢ² xᵢ₊₁ in five variables, with indices modulo five.
The bound below is an explicit premise over the coefficient field.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix

variable {K : Type*} [Field K]

/-- An invertible matrix `A` with `Klein(A w) = κ Klein(w)` for some `κ ≠ 0` and all `w`. -/
def IsKleinLinearAutomorphism (A : Matrix (Fin 5) (Fin 5) K) : Prop :=
  IsUnit A ∧ ∃ κ : K, κ ≠ 0 ∧ ∀ w : Fin 5 → K, kleinCubicForm (A *ᵥ w) = κ * kleinCubicForm w

variable (K) in
/-- Proportionality of linear automorphisms of Klein's cubic. -/
def kleinProjectiveSetoid : Setoid {A : Matrix (Fin 5) (Fin 5) K // IsKleinLinearAutomorphism A} where
  r A B := ∃ c : K, c ≠ 0 ∧ A.1 = c • B.1
  iseqv := by
    refine ⟨fun A => ⟨1, one_ne_zero, (one_smul _ _).symm⟩, ?_, ?_⟩
    · rintro A B ⟨c, hc, h⟩
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    · rintro A B C ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      exact ⟨c * d, mul_ne_zero hc hd, by rw [h, h', smul_smul]⟩

variable (K) in
/-- The projective linear automorphisms of Klein's cubic threefold: classes of linear
automorphisms up to a non-zero factor. -/
def KleinProjectiveAutomorphism : Type _ :=
  Quotient (kleinProjectiveSetoid K)

variable (K) in
/-- Adler's bound: the projective linear automorphisms of Klein's cubic threefold over
`K` form a finite set with at most `660` elements.  Over `ℂ` this follows from
[A. Adler, *On the automorphism group of a certain cubic threefold*, Amer. J. Math.
100 (1978), 1275–1280], which shows that the automorphism group of the threefold is
`PSL₂(F₁₁)`. -/
structure AdlerBound : Prop where
  finite : Finite (KleinProjectiveAutomorphism K)
  bound : Nat.card (KleinProjectiveAutomorphism K) ≤ 660

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
