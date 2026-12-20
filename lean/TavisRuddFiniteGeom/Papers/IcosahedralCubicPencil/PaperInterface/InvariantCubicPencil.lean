import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.InvariantCubicForms

/-!
# Reviewer terminals: the invariant cubic forms on `H` form a pencil

Cubic forms on the sum-zero hyperplane `H ⊂ K^Ω` are homogeneous cubic
polynomials in the coordinates `y₀, …, y₄` of `H` (the values at the five finite
points of `P¹(F₅)`; the value at `∞` is `-(y₀ + ⋯ + y₄)`).  `A₅ ≅ PSL₂(F₅)` acts
through all matrices `A ∈ SL₂(F₅)`, by `F(x) ↦ F(x ∘ σ_A)` with `σ_A` the
fractional linear map of `A` on `P¹(F₅)` (`IsSpecialLinearInvariant`).
`powerSumCubicOnH` and `paleyTriangleCubicOnH` are `s` and `c` on `H`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open MvPolynomial

/-- Over a field with `2, 3, 5 ≠ 0`, the `A₅`-invariant cubic forms on `H` are
exactly the combinations `α s + β c`. -/
theorem invariantCubicForms_eq_span {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3) :
    IsSpecialLinearInvariant F ↔
      ∃ α β : K, F = C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH :=
  invariantCubic_iff h2 h3 h5 F hF

/-- `s` and `c` are linearly independent on `H` when `2, 3 ≠ 0`, so the invariant
cubic forms form a pencil. -/
theorem invariantCubicForms_independent {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (α β : K)
    (h : C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH = (0 : MvPolynomial (Fin 5) K)) :
    α = 0 ∧ β = 0 :=
  onH_linearIndependent h2 h3 α β h

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
