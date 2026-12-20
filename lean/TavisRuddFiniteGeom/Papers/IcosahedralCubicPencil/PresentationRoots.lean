import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PresentationCharacteristic

/-!
# Presentations of a member and roots of the fibre cubic

Let `K` be a field with `2, 3, 5 ≠ 0` and `ζ ∈ K` a root of
`ζ⁴ + ζ³ + ζ² + ζ + 1`, with `√5 = 1 + 2(ζ + ζ⁴)`.  A point `(a : b)` of
`P Hom_{2A₅}(H, ∧²V^∨)` (the space has the basis `N₀, N_∞`) presents the member
`X_t` when the Pfaffian of `a N₀ + b N_∞` is a non-zero multiple of the equation
`s + t c` of `X_t` at the six-point coordinates of every binary quartic.

`presentation_iff_fibreCubic_root`: this happens exactly when `a ≠ 0` and
`ρ = √5 b / a` is a root of the fibre cubic `f_t(ρ) = 3ρ³ + 9tρ² + 9ρ - 5t`.
So the presentations of `X_t` with `V' ≅ V`, taken up to scalars, correspond by
`(a : b) ↦ √5 b / a` to the roots of `f_t`.

The comparison of the two sides uses the Pfaffian formula at the two quartics
`(0, 0, 1, 0, 0)` and `(1, 1, 0, 0, 0)`, where `(s, c)(λ(x))` is `(120, 0)` and
`(30, -10√5)` (`sixPoint_values`), and the identity
`a³ f_t(√5 b/a) = 3√5 b(3a² + 5b²) - t · 5a(a² - 9b²)`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

variable {K : Type*} [Field K]

/-- The values of `s` and `c` at the six-point coordinates of two quartics. -/
theorem sixPoint_values (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    powerSumCubic (sixPointCoordinates ζ ![0, 0, 1, 0, 0]) = 120 ∧
      paleyTriangleCubic (sixPointCoordinates ζ ![0, 0, 1, 0, 0]) = 0 ∧
      powerSumCubic (sixPointCoordinates ζ ![1, 1, 0, 0, 0]) = 30 ∧
      paleyTriangleCubic (sixPointCoordinates ζ ![1, 1, 0, 0, 0]) = -10 * sqrtFiveOf ζ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [powerSumCubic, sixPointCoordinates, Fin.sum_univ_six]
  · norm_num [paleyTriangleCubic, sixPointCoordinates, Fin.sum_univ_six, triangleSign,
      paleyMatrix]
  · simp [powerSumCubic, sixPointCoordinates, Fin.sum_univ_six]
    linear_combination (6 * ζ ^ 5 - 9 * ζ ^ 4 - 9 * ζ ^ 3 - 21 * ζ ^ 2 - 15 * ζ - 12) * hζ
  · simp [paleyTriangleCubic, sixPointCoordinates, Fin.sum_univ_six, triangleSign, paleyMatrix,
      sqrtFiveOf]
    linear_combination (-2 * ζ ^ 5 + ζ ^ 4 - 5 * ζ ^ 3 - 9 * ζ ^ 2 + 39 * ζ + 16) * hζ

/-- The presentations of `X_t` are the roots of the fibre cubic: the Pfaffian of
`a N₀ + b N_∞` is a non-zero multiple of `s + t c` at the six-point coordinates of
every quartic exactly when `a ≠ 0` and `f_t(√5 b / a) = 0`. -/
theorem presentation_iff_fibreCubic_root (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (a b t : K) :
    (∃ μ : K, μ ≠ 0 ∧ ∀ x : Fin 5 → K,
        pfaffianSix (presentationMatrix (a • ringTensor K presentationTensorZero +
          b • ringTensor K presentationTensorInfinity) x) =
          μ * (powerSumCubic (sixPointCoordinates ζ x) +
            t * paleyTriangleCubic (sixPointCoordinates ζ x))) ↔
      a ≠ 0 ∧ (fibreCubic t).toPoly.eval (sqrtFiveOf ζ * b / a) = 0 := by
  obtain ⟨vs1, vc1, vs2, vc2⟩ := sixPoint_values ζ hζ
  set r := sqrtFiveOf ζ with hrdef
  have hr : r ^ 2 = 5 := sqrtFiveOf_sq ζ hζ
  have hr0 : r ≠ 0 := by
    intro h
    apply h5
    rw [← hr, h]
    ring
  have h15 : (15 : K) ≠ 0 := by
    have : (15 : K) = 3 * 5 := by norm_num
    rw [this]; exact mul_ne_zero h3 h5
  have hformula : ∀ x : Fin 5 → K,
      15 * pfaffianSix (presentationMatrix (a • ringTensor K presentationTensorZero +
        b • ringTensor K presentationTensorInfinity) x) =
        -8 * (5 * a * (a ^ 2 - 9 * b ^ 2) * powerSumCubic (sixPointCoordinates ζ x) +
          3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) * paleyTriangleCubic (sixPointCoordinates ζ x)) := by
    intro x
    rw [pfaffian_presentationFormula ζ hζ a b x, hrdef]
    unfold sqrtFiveOf
    ring
  -- the key identity relating the fibre cubic to the two Pfaffian coefficients
  have hkey : a ≠ 0 → a ^ 3 * (fibreCubic t).toPoly.eval (r * b / a) =
      3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) - t * (5 * a * (a ^ 2 - 9 * b ^ 2)) := by
    intro ha
    have hρ : r * b / a * a = r * b := div_mul_cancel₀ _ ha
    rw [fibreCubic_eval]
    simp only [pfaffianMapNumerator, pfaffianMapDenominator]
    calc a ^ 3 * (3 * (r * b / a) * ((r * b / a) ^ 2 + 3 * 1 ^ 2) -
          t * (1 * (5 * 1 ^ 2 - 9 * (r * b / a) ^ 2)))
        = 3 * (r * b / a * a) ^ 3 + 9 * (r * b / a * a) * a ^ 2 -
            t * (5 * a ^ 3 - 9 * (r * b / a * a) ^ 2 * a) := by ring
      _ = 3 * (r * b) ^ 3 + 9 * (r * b) * a ^ 2 - t * (5 * a ^ 3 - 9 * (r * b) ^ 2 * a) := by
          rw [hρ]
      _ = 3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) - t * (5 * a * (a ^ 2 - 9 * b ^ 2)) := by
          linear_combination (3 * r * b ^ 3 + 9 * t * a * b ^ 2) * hr
  constructor
  · rintro ⟨μ, hμ, h⟩
    have e1 := hformula ![0, 0, 1, 0, 0]
    have e2 := hformula ![1, 1, 0, 0, 0]
    rw [h, vs1, vc1] at e1
    rw [h, vs2, vc2] at e2
    -- `15 μ = -8 A` and then `B = t A`
    have hA : 15 * μ = -8 * (5 * a * (a ^ 2 - 9 * b ^ 2)) := by
      have : (120 : K) * (15 * μ + 8 * (5 * a * (a ^ 2 - 9 * b ^ 2))) = 0 := by
        linear_combination e1
      have h120 : (120 : K) ≠ 0 := by
        have : (120 : K) = 2 ^ 3 * 3 * 5 := by norm_num
        rw [this]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) h3) h5
      linear_combination (mul_eq_zero.1 this).resolve_left h120
    have ha : a ≠ 0 := by
      rintro rfl
      apply hμ
      have : (15 : K) * μ = 0 := by rw [hA]; ring
      exact (mul_eq_zero.1 this).resolve_left h15
    refine ⟨ha, ?_⟩
    have hB : 3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) - t * (5 * a * (a ^ 2 - 9 * b ^ 2)) = 0 := by
      have : (80 : K) * r * (3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) -
          t * (5 * a * (a ^ 2 - 9 * b ^ 2))) = 0 := by
        linear_combination -e2 + (30 - 10 * t * r) * hA
      have h80 : (80 : K) * r ≠ 0 := by
        refine mul_ne_zero ?_ hr0
        have : (80 : K) = 2 ^ 4 * 5 := by norm_num
        rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) h5
      exact (mul_eq_zero.1 this).resolve_left h80
    have := hkey ha
    rw [hB] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha)
  · rintro ⟨ha, hroot⟩
    have hB : 3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) = t * (5 * a * (a ^ 2 - 9 * b ^ 2)) := by
      have := hkey ha
      rw [hroot, mul_zero] at this
      linear_combination -this
    have hA0 : 5 * a * (a ^ 2 - 9 * b ^ 2) ≠ 0 := by
      intro hA
      rcases pfaffianCoefficients_ne_zero h2 h3 h5 hr (Or.inl ha) with h | h
      · exact h hA
      · exact h (by rw [hB, hA, mul_zero])
    refine ⟨-8 / 15 * (5 * a * (a ^ 2 - 9 * b ^ 2)), ?_, fun x => ?_⟩
    · have h8 : (-8 / 15 : K) ≠ 0 := by
        have h8' : (8 : K) ≠ 0 := by
          have : (8 : K) = 2 ^ 3 := by norm_num
          rw [this]; exact pow_ne_zero _ h2
        exact div_ne_zero (neg_ne_zero.2 h8') h15
      exact mul_ne_zero h8 hA0
    · have hx := hformula x
      rw [hB] at hx
      field_simp
      linear_combination hx

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
