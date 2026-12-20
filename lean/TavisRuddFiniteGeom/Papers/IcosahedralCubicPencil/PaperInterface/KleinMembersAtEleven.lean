import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinReductionEleven

/-!
# Reviewer terminals: Klein's members at the prime above `11`

The Klein members of the pencil are `9 s + ε (4 + η √-11) c` (`ε, η = ±1`), with
coefficients in `ℤ[√-11] ⊂ ℤ[(1 + √-11)/2]`.  Every ring homomorphism
`ℤ[√-11] → F₁₁`, in particular the restriction of the residue map of the
ring of integers at the prime `(√-11)`, is `a + b √-11 ↦ a mod 11`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- The residue map at `(√-11)` is the only ring homomorphism `ℤ[√-11] → F₁₁`,
and it sends `√-11` to `0`. -/
theorem kleinMembers_residueMap_unique :
    (∀ f : ℤ√(-11) →+* ZMod 11, f = reductionAtSqrtMinusEleven) ∧
      reductionAtSqrtMinusEleven Zsqrtd.sqrtd = 0 :=
  ⟨ringHom_eq_reductionAtSqrtMinusEleven, reductionAtSqrtMinusEleven_sqrtd⟩

/-- The Klein members `9 s + ε (4 + η √-11) c` reduce at `(√-11)` to the chordal
members `9 s + 4ε c` over `F₁₁`, whose parameter `t = 4/9` satisfies
`t² = 16/81 = 9/5` in `F₁₁`. -/
theorem kleinMembers_reduce_to_chordal (ε η : ℤ) (x : Fin 6 → ZMod 11) :
    (reductionAtSqrtMinusEleven 9 * powerSumCubic x +
        reductionAtSqrtMinusEleven ((ε : ℤ√(-11)) * (4 + (η : ℤ√(-11)) * Zsqrtd.sqrtd)) *
          paleyTriangleCubic x =
      9 * powerSumCubic x + (4 * ε : ZMod 11) * paleyTriangleCubic x) ∧
      ((4 : ZMod 11) / 9) ^ 2 = 16 / 81 ∧ (16 : ZMod 11) / 81 = 9 / 5 :=
  ⟨kleinMemberCubic_reduction ε η x, chordal_parameter_mod_eleven⟩

/-- The Klein parameter `z = 5 ± 8√-11` is a root of `z² - 10 z + 729`, reduces
to `5` at `(√-11)`, and `z² - 10 z + 729 = (z - 5)²` in `F₁₁[z]`. -/
theorem kleinParameter_mod_eleven (η : ℤ) (hη : η = 1 ∨ η = -1) :
    (5 + 8 * (η : ℤ√(-11)) * Zsqrtd.sqrtd) ^ 2 - 10 * (5 + 8 * (η : ℤ√(-11)) * Zsqrtd.sqrtd) +
        729 = 0 ∧
      reductionAtSqrtMinusEleven (5 + 8 * (η : ℤ√(-11)) * Zsqrtd.sqrtd) = 5 ∧
      (Polynomial.X ^ 2 - 10 * Polynomial.X + 729 : Polynomial (ZMod 11)) =
        (Polynomial.X - 5) ^ 2 :=
  ⟨kleinParameter_minimalPolynomial η hη, kleinParameter_reduction η,
    minimalPolynomial_mod_eleven⟩

/-- Over `F₁₁`, `2 s + 7 c = 10 (9 s + 4 c)`: the cubic `2 s + 7 c` is a non-zero
multiple of the reduction of a Klein member. -/
theorem matchingQuotientCubic_is_kleinReduction (x : Fin 6 → ZMod 11) :
    2 * powerSumCubic x + 7 * paleyTriangleCubic x =
      10 * (9 * powerSumCubic x + 4 * paleyTriangleCubic x) :=
  matchingQuotientCubic_eq x

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
