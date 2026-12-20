import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.EquivariantPresentationSpan
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PfaffianPresentationFormula
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PfaffianMap
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.ComputeDegree

/-!
# Characteristic hypotheses and symmetries of the Pfaffian map

* `ne_zero_of_charP`: in a field of prime characteristic `p ≥ 7`, the integers
  `2`, `3`, `5` are non-zero, so every result stated for fields with
  `2, 3, 5 ≠ 0` applies; `ne_zero_of_charZero` is the characteristic-zero case.
* `exists_primitive_fifth_root`: an algebraically closed field contains a root
  of `ζ⁴ + ζ³ + ζ² + ζ + 1`.
* `pfaffianMap_odd`: `N(-ρ, σ) = -N(ρ, σ)` and `D(-ρ, σ) = D(ρ, σ)`, so the
  Pfaffian map is odd, `(ρ, t) ↦ (-ρ, -t)`; `neg_eq_self_iff_of_two_ne_zero`:
  `ρ = -ρ` only at `ρ = 0` when `2 ≠ 0`, so on `P¹_ρ` the fixed points of
  `ρ ↦ -ρ` are `0` and `∞`.
* `pfaffian_presentation_ne_zero`: over a field with `2, 3, 5 ≠ 0` containing a
  primitive fifth root of unity, `Pf(a N₀ + b N_∞)` is not identically zero for
  `(a, b) ≠ (0, 0)`: it is non-zero at the quartic `x = (0, 0, 1, 0, 0)` or at
  `x = (1, 1, 0, 0, 0)`, where `(s, c)(λ(x))` is `(120, 0)` and `(30, -10√5)`.
* `fricke_not_preserve_branchValues`: the Fricke involution `t ↦ 1/(3t)` sends a
  chordal branch value (`5t² = 9`) to a value that is not a branch value
  (`5u² ≠ 9` and `3u² ≠ -1`), when `2, 3, 11 ≠ 0`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Polynomial

variable {K : Type*} [Field K]

/-- In a field of prime characteristic `p ≥ 7`, the integers `2`, `3`, `5` are
non-zero. -/
theorem ne_zero_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP K p] (h7 : 7 ≤ p) :
    (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 ∧ (5 : K) ≠ 0 := by
  have key : ∀ n : ℕ, 0 < n → n < 7 → (n : K) ≠ 0 := by
    intro n hn hlt h
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.le_of_dvd hn h
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast key 2 (by norm_num) (by norm_num)
  · exact_mod_cast key 3 (by norm_num) (by norm_num)
  · exact_mod_cast key 5 (by norm_num) (by norm_num)

/-- In a field of characteristic zero, `2`, `3`, `5` are non-zero. -/
theorem ne_zero_of_charZero [CharZero K] : (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 ∧ (5 : K) ≠ 0 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- An algebraically closed field contains a root of `ζ⁴ + ζ³ + ζ² + ζ + 1`. -/
theorem exists_primitive_fifth_root [IsAlgClosed K] :
    ∃ ζ : K, ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have hdeg : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]).degree ≠ 0 := by
    have : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]).degree = 4 := by compute_degree!
    rw [this]
    decide
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨ζ, ?_⟩
  simpa using hζ

/-- The Pfaffian map is odd: `N(-ρ, σ) = -N(ρ, σ)` and `D(-ρ, σ) = D(ρ, σ)`. -/
theorem pfaffianMap_odd (ρ σ : K) :
    pfaffianMapNumerator (-ρ) σ = -pfaffianMapNumerator ρ σ ∧
      pfaffianMapDenominator (-ρ) σ = pfaffianMapDenominator ρ σ := by
  constructor <;> simp only [pfaffianMapNumerator, pfaffianMapDenominator] <;> ring

/-- When `2 ≠ 0`, `ρ = -ρ` exactly for `ρ = 0`. -/
theorem neg_eq_self_iff_of_two_ne_zero (h2 : (2 : K) ≠ 0) (ρ : K) : -ρ = ρ ↔ ρ = 0 := by
  constructor
  · intro h
    have : 2 * ρ = 0 := by linear_combination -h
    exact (mul_eq_zero.1 this).resolve_left h2
  · rintro rfl
    simp

/-- `Pf(a N₀ + b N_∞)` is not identically zero for `(a, b) ≠ (0, 0)`, over a field with
`2, 3, 5 ≠ 0` containing a root `ζ` of `ζ⁴ + ζ³ + ζ² + ζ + 1`. -/
theorem pfaffian_presentation_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ x : Fin 5 → K, pfaffianSix (presentationMatrix (a • ringTensor K presentationTensorZero +
      b • ringTensor K presentationTensorInfinity) x) ≠ 0 := by
  by_contra hall
  push Not at hall
  have e1 := pfaffian_presentationFormula ζ hζ a b ![0, 0, 1, 0, 0]
  have e2 := pfaffian_presentationFormula ζ hζ a b ![1, 1, 0, 0, 0]
  rw [hall] at e1 e2
  have hs1 : powerSumCubic (sixPointCoordinates ζ ![0, 0, 1, 0, 0]) = 120 := by
    norm_num [powerSumCubic, sixPointCoordinates, Fin.sum_univ_six]
  have hc1 : paleyTriangleCubic (sixPointCoordinates ζ ![0, 0, 1, 0, 0]) = 0 := by
    norm_num [paleyTriangleCubic, sixPointCoordinates, Fin.sum_univ_six, triangleSign,
      paleyMatrix]
  have hs2 : powerSumCubic (sixPointCoordinates ζ ![1, 1, 0, 0, 0]) = 30 := by
    simp [powerSumCubic, sixPointCoordinates, Fin.sum_univ_six]
    linear_combination (6 * ζ ^ 5 - 9 * ζ ^ 4 - 9 * ζ ^ 3 - 21 * ζ ^ 2 - 15 * ζ - 12) * hζ
  have hc2 : paleyTriangleCubic (sixPointCoordinates ζ ![1, 1, 0, 0, 0]) =
      -10 * (1 + 2 * (ζ + ζ ^ 4)) := by
    simp [paleyTriangleCubic, sixPointCoordinates, Fin.sum_univ_six, triangleSign, paleyMatrix]
    linear_combination (-2 * ζ ^ 5 + ζ ^ 4 - 5 * ζ ^ 3 - 9 * ζ ^ 2 + 39 * ζ + 16) * hζ
  rw [hs1, hc1] at e1
  rw [hs2, hc2] at e2
  have hr := sqrtFiveOf_sq ζ hζ
  have hA : 5 * a * (a ^ 2 - 9 * b ^ 2) = 0 := by
    have h960 : (960 : K) * (5 * a * (a ^ 2 - 9 * b ^ 2)) = 0 := by linear_combination e1
    have : (960 : K) ≠ 0 := by
      have : (960 : K) = 2 ^ 6 * 3 * 5 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) h3) h5
    exact (mul_eq_zero.1 h960).resolve_left this
  have hbQ : b * (3 * a ^ 2 + 5 * b ^ 2) = 0 := by
    have h1200 : (1200 : K) * (b * (3 * a ^ 2 + 5 * b ^ 2)) = 0 := by
      unfold sqrtFiveOf at hr
      linear_combination -e2 + 240 * hA - 240 * b * (3 * a ^ 2 + 5 * b ^ 2) * hr
    have : (1200 : K) ≠ 0 := by
      have : (1200 : K) = 2 ^ 4 * 3 * 5 ^ 2 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) h3) (pow_ne_zero _ h5)
    exact (mul_eq_zero.1 h1200).resolve_left this
  have hB : 3 * sqrtFiveOf ζ * b * (3 * a ^ 2 + 5 * b ^ 2) = 0 := by
    rw [mul_assoc, hbQ, mul_zero]
  rcases pfaffianCoefficients_ne_zero h2 h3 h5 hr hab with h | h
  · exact h hA
  · exact h hB

/-- The Fricke involution `t ↦ 1/(3t)` does not preserve the branch values: if
`5t² = 9`, then `u = 1/(3t)` has `5u² ≠ 9` and `3u² ≠ -1`. -/
theorem fricke_not_preserve_branchValues (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h11 : (11 : K) ≠ 0) {t : K} (ht : 5 * t ^ 2 = 9) :
    ¬ (5 * (1 / (3 * t)) ^ 2 = 9 ∨ 3 * (1 / (3 * t)) ^ 2 = -1) := by
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0] at ht
    have h33 : (3 : K) * 3 = 0 := by linear_combination -ht
    exact h3 (mul_self_eq_zero.1 h33)
  rintro (h | h)
  · field_simp at h
    have h704 : (704 : K) = 0 := by linear_combination -5 * h - 81 * ht
    have : (704 : K) = 2 ^ 6 * 11 := by norm_num
    rw [this] at h704
    exact (mul_ne_zero (pow_ne_zero _ h2) h11) h704
  · field_simp at h
    have h96 : (96 : K) = 0 := by linear_combination 15 * h - 9 * ht
    have : (96 : K) = 2 ^ 5 * 3 := by norm_num
    rw [this] at h96
    exact (mul_ne_zero (pow_ne_zero _ h2) h3) h96

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
