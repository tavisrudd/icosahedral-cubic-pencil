import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PencilForms
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Klein's members of the pencil at the prime above `11`

Klein's cubic occurs in the pencil as the members `X_t` with
`t = ±(4 ± √-11)/9`; multiplied by `9` their equations are
`9 s + ε (4 + η √-11) c` with signs `ε, η ∈ {1, -1}` (`kleinMemberCubic`).

The coefficients `9` and `ε (4 + η √-11)` lie in `ℤ[√-11]`, which is contained
in the ring of integers `ℤ[(1 + √-11)/2]` of `ℚ(√-11)`.  The prime of that ring
above `11` is `(√-11)`, with residue field `F₁₁`; on `ℤ[√-11]` its residue map
is the ring homomorphism `reductionAtSqrtMinusEleven : ℤ[√-11] → F₁₁` sending
`√-11` to `0`.  It is the only ring homomorphism `ℤ[√-11] → F₁₁`
(`ringHom_eq_reductionAtSqrtMinusEleven`), because the image of `√-11` squares
to `-11 = 0` in the field `F₁₁`.

Results:

* `kleinMemberCubic_reduction`: the reduction of `9 s + ε (4 + η √-11) c` is
  the chordal member `9 s + 4ε c` over `F₁₁`, whose parameter `t = 4/9`
  satisfies `t² = 16/81 = 9/5` (`chordal_parameter_mod_eleven`).
* `kleinParameter_minimalPolynomial`: the Klein parameter `z = 5 + 8η √-11`
  is a root of `z² - 10 z + 729`, and `z ≡ 5` at the prime
  (`kleinParameter_reduction`); `minimalPolynomial_mod_eleven`:
  `z² - 10 z + 729 = (z - 5)²` in `F₁₁[z]`.
* `matchingQuotientCubic_eq`: over `F₁₁`, `2 s + 7 c = 10 (9 s + 4 c)`, so the
  cubic `2 s + 7 c` is one of these reductions.

All statements are ring identities or kernel-checked finite computations.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The residue map of the prime `(√-11)` on `ℤ[√-11]`: `a + b √-11 ↦ a mod 11`. -/
def reductionAtSqrtMinusEleven : ℤ√(-11) →+* ZMod 11 :=
  Zsqrtd.lift ⟨0, by decide⟩

/-- The residue map sends `√-11` to `0`. -/
theorem reductionAtSqrtMinusEleven_sqrtd :
    reductionAtSqrtMinusEleven Zsqrtd.sqrtd = 0 := by
  simp [reductionAtSqrtMinusEleven]

/-- Every ring homomorphism `ℤ[√-11] → F₁₁` is the residue map at `(√-11)`. -/
theorem ringHom_eq_reductionAtSqrtMinusEleven (f : ℤ√(-11) →+* ZMod 11) :
    f = reductionAtSqrtMinusEleven := by
  have hsq : f Zsqrtd.sqrtd * f Zsqrtd.sqrtd = 0 := by
    rw [← map_mul, Zsqrtd.dmuld, map_intCast]
    decide
  have h0 : f Zsqrtd.sqrtd = 0 := mul_self_eq_zero.mp hsq
  rw [← Zsqrtd.lift.apply_symm_apply f, reductionAtSqrtMinusEleven]
  congr 1
  exact Subtype.ext h0

/-- The equation, multiplied by `9`, of the Klein member `t = ε (4 + η √-11)/9`
of the pencil: `9 s + ε (4 + η √-11) c`, with coordinates in a commutative
`ℤ[√-11]`-algebra written here over `ℤ[√-11]` itself. -/
def kleinMemberCubic (ε η : ℤ) (x : Fin 6 → ℤ√(-11)) : ℤ√(-11) :=
  9 * powerSumCubic x + ((ε : ℤ√(-11)) * (4 + (η : ℤ√(-11)) * Zsqrtd.sqrtd)) * paleyTriangleCubic x

/-- Reduction at `(√-11)` of the Klein members: applying the residue map to the
coefficients of `9 s + ε (4 + η √-11) c` gives `9 s + 4ε c` over `F₁₁`, for
every point `x` of `F₁₁^Ω`. -/
theorem kleinMemberCubic_reduction (ε η : ℤ) (x : Fin 6 → ZMod 11) :
    reductionAtSqrtMinusEleven 9 * powerSumCubic x +
        reductionAtSqrtMinusEleven ((ε : ℤ√(-11)) * (4 + (η : ℤ√(-11)) * Zsqrtd.sqrtd)) * paleyTriangleCubic x =
      9 * powerSumCubic x + (4 * ε : ZMod 11) * paleyTriangleCubic x := by
  simp only [map_mul, map_add, map_intCast, map_ofNat, reductionAtSqrtMinusEleven_sqrtd,
    mul_zero, add_zero]
  ring

/-- The reduced members are the chordal members: in `F₁₁` the parameter
`t = 4/9` satisfies `t² = 16/81 = 9/5`. -/
theorem chordal_parameter_mod_eleven :
    ((4 : ZMod 11) / 9) ^ 2 = 16 / 81 ∧ (16 : ZMod 11) / 81 = 9 / 5 := by
  constructor
  · rw [div_pow]
    norm_num
  · rw [div_eq_div_iff (by decide) (by decide)]
    decide

/-- The Klein parameter `z = 5 + 8η √-11` (`η = ±1`) is a root of
`z² - 10 z + 729`. -/
theorem kleinParameter_minimalPolynomial (η : ℤ) (hη : η = 1 ∨ η = -1) :
    (5 + 8 * (η : ℤ√(-11)) * Zsqrtd.sqrtd) ^ 2 - 10 * (5 + 8 * (η : ℤ√(-11)) * Zsqrtd.sqrtd) +
      729 = 0 := by
  rcases hη with rfl | rfl <;> decide

/-- The Klein parameter reduces to `z = 5` at `(√-11)`. -/
theorem kleinParameter_reduction (η : ℤ) :
    reductionAtSqrtMinusEleven (5 + 8 * (η : ℤ√(-11)) * Zsqrtd.sqrtd) = 5 := by
  rw [map_add, map_mul, reductionAtSqrtMinusEleven_sqrtd, mul_zero, add_zero]
  decide

/-- The minimal polynomial of the Klein parameter is a square modulo `11`:
`z² - 10 z + 729 = (z - 5)²` in `F₁₁[z]`. -/
theorem minimalPolynomial_mod_eleven :
    (Polynomial.X ^ 2 - 10 * Polynomial.X + 729 : Polynomial (ZMod 11)) =
      (Polynomial.X - 5) ^ 2 := by
  have h11 : (11 : Polynomial (ZMod 11)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (Polynomial (ZMod 11)) 11
  linear_combination 64 * h11

/-- Over `F₁₁` the cubic `2 s + 7 c` equals `10 (9 s + 4 c)`, a non-zero multiple
of the reduction of a Klein member. -/
theorem matchingQuotientCubic_eq (x : Fin 6 → ZMod 11) :
    2 * powerSumCubic x + 7 * paleyTriangleCubic x =
      10 * (9 * powerSumCubic x + 4 * paleyTriangleCubic x) := by
  have h11 : (11 : ZMod 11) = 0 := by decide
  linear_combination (-(8 * powerSumCubic x + 3 * paleyTriangleCubic x)) * h11

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
