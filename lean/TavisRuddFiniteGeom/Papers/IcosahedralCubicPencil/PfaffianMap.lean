import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Pfaffian map `P¹_ρ → P¹_t`, its fibres and its branch values

The Pfaffian map of the icosahedral pencil sends `ρ` to
`t = 3ρ(ρ² + 3)/(5 - 9ρ²)`.  In homogeneous coordinates `[ρ : σ]` it is
`[ρ : σ] ↦ [N(ρ, σ) : D(ρ, σ)]` with the binary cubics

* `N(ρ, σ) = 3ρ(ρ² + 3σ²)` (`pfaffianMapNumerator`) and
* `D(ρ, σ) = σ(5σ² - 9ρ²)` (`pfaffianMapDenominator`).

Throughout, `K` is a field in which `2`, `3` and `5` are non-zero, that is, of
characteristic `0` or `p ≥ 7`.

Results:

* `pfaffianMap_bezout_rho`, `pfaffianMap_bezout_sigma`: the integral Bézout
  identities `(32ρ² - 15σ²) N + 27ρσ D = 96 ρ⁵` and
  `27ρσ N + (9ρ² + 32σ²) D = 160 σ⁵`, so `N` and `D` have no common zero on
  `P¹` (`pfaffianMap_no_common_zero`).  The map is therefore given by two
  coprime binary cubics: it has degree three, and every fibre is the zero set
  of the non-zero binary cubic `t₁ N - t₀ D` (`fibreForm_ne_zero`).
* `pfaffianMap_surjective`: over an algebraically closed field every point
  `[t₀ : t₁]` of `P¹` has a preimage.
* `pfaffianCoefficients_ne_zero`: for `r² = 5` and `(a, b) ≠ (0, 0)`, the two
  coefficients `5a(a² - 9b²)` and `3r b(3a² + 5b²)` are not both zero; these are
  `D` and `N` at `[ρ : σ] = [r b : a]`.
* The fibre over a finite `t` is the root set of the fibre cubic
  `f_t(ρ) = 3ρ³ + 9tρ² + 9ρ - 5t` (`fibreCubic`, `mem_fibre_iff`), whose
  discriminant is `972 (3t² + 1)(5t² - 9)` (`fibreCubic_discr`), equal to
  `-3 (z - 5)(z + 27)(54/z)²` for `z = 9/t²` (`fibreCubic_discr_eq_modular`).
* The discriminant vanishes exactly for `5t² = 9` and `3t² = -1`
  (`fibreCubic_discr_eq_zero_iff`); there `f_t` has one double and one simple
  root (`fibreCubic_chordal_factorization`,
  `fibreCubic_fiveCusp_factorization`).  Over an algebraically closed field the
  number of distinct points of the fibre over a finite `t` is `2` at these four
  values and `3` otherwise (`fibreCubic_card_roots`), and the fibre over `∞` has
  three points `∞, ±r/3` with `r² = 5` (`pfaffianMap_fibre_infinity`).

All identities are polynomial identities proved by `ring`, `field_simp` and
`linear_combination`; root counts use Mathlib's cubic discriminant theory.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The numerator `N(ρ, σ) = 3ρ(ρ² + 3σ²)` of the Pfaffian map. -/
def pfaffianMapNumerator (ρ σ : R) : R :=
  3 * ρ * (ρ ^ 2 + 3 * σ ^ 2)

/-- The denominator `D(ρ, σ) = σ(5σ² - 9ρ²)` of the Pfaffian map. -/
def pfaffianMapDenominator (ρ σ : R) : R :=
  σ * (5 * σ ^ 2 - 9 * ρ ^ 2)

/-- Bézout identity eliminating `σ`: `(32ρ² - 15σ²) N + 27ρσ D = 96 ρ⁵`. -/
theorem pfaffianMap_bezout_rho (ρ σ : R) :
    (32 * ρ ^ 2 - 15 * σ ^ 2) * pfaffianMapNumerator ρ σ +
        27 * ρ * σ * pfaffianMapDenominator ρ σ = 96 * ρ ^ 5 := by
  unfold pfaffianMapNumerator pfaffianMapDenominator
  ring

/-- Bézout identity eliminating `ρ`: `27ρσ N + (9ρ² + 32σ²) D = 160 σ⁵`. -/
theorem pfaffianMap_bezout_sigma (ρ σ : R) :
    27 * ρ * σ * pfaffianMapNumerator ρ σ +
        (9 * ρ ^ 2 + 32 * σ ^ 2) * pfaffianMapDenominator ρ σ = 160 * σ ^ 5 := by
  unfold pfaffianMapNumerator pfaffianMapDenominator
  ring

/-- The binary cubic `t₁ N - t₀ D` cutting out the fibre over `[t₀ : t₁]`,
written in coefficients:
`3t₁ ρ³ + 9t₀ ρ²σ + 9t₁ ρσ² - 5t₀ σ³`. -/
theorem fibreForm_eq (t₀ t₁ ρ σ : R) :
    t₁ * pfaffianMapNumerator ρ σ - t₀ * pfaffianMapDenominator ρ σ =
      3 * t₁ * ρ ^ 3 + 9 * t₀ * ρ ^ 2 * σ + 9 * t₁ * ρ * σ ^ 2 - 5 * t₀ * σ ^ 3 := by
  unfold pfaffianMapNumerator pfaffianMapDenominator
  ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- `N` and `D` have no common zero on `P¹(K)` when `2` and `3` and `5` are
non-zero in `K`: a common zero `(ρ, σ)` has `ρ⁵ = σ⁵ = 0` by the Bézout
identities. -/
theorem pfaffianMap_no_common_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    {ρ σ : K} (hN : pfaffianMapNumerator ρ σ = 0) (hD : pfaffianMapDenominator ρ σ = 0) :
    ρ = 0 ∧ σ = 0 := by
  have hρ := pfaffianMap_bezout_rho ρ σ
  have hσ := pfaffianMap_bezout_sigma ρ σ
  rw [hN, hD] at hρ hσ
  have h96 : (96 : K) ≠ 0 := by
    have : (96 : K) = 2 ^ 5 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  have h160 : (160 : K) ≠ 0 := by
    have : (160 : K) = 2 ^ 5 * 5 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ h2) h5
  constructor
  · have : 96 * ρ ^ 5 = 0 := by rw [← hρ]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left h96)
  · have : 160 * σ ^ 5 = 0 := by rw [← hσ]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left h160)

/-- Degree three: for `[t₀ : t₁] ≠ [0 : 0]` the fibre form `t₁ N - t₀ D` is a
non-zero binary cubic; its coefficients `3t₁, 9t₀, 9t₁, -5t₀` are not all
zero. -/
theorem fibreForm_ne_zero (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {t₀ t₁ : K}
    (ht : t₀ ≠ 0 ∨ t₁ ≠ 0) : 3 * t₁ ≠ 0 ∨ -5 * t₀ ≠ 0 := by
  rcases ht with h | h
  · exact Or.inr (mul_ne_zero (neg_ne_zero.mpr h5) h)
  · exact Or.inl (mul_ne_zero h3 h)

/-- Non-vanishing of the Pfaffian coefficients: if `r² = 5` and
`(a, b) ≠ (0, 0)`, then `5a(a² - 9b²)` and `3r b(3a² + 5b²)` are not both zero.
They are `D` and `N` evaluated at `[ρ : σ] = [r b : a]`. -/
theorem pfaffianCoefficients_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) {r : K} (hr : r ^ 2 = 5) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    5 * a * (a ^ 2 - 9 * b ^ 2) ≠ 0 ∨ 3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hD, hN⟩ := hcon
  have hD' : pfaffianMapDenominator (r * b) a = 0 := by
    unfold pfaffianMapDenominator
    linear_combination hD - 9 * a * b ^ 2 * hr
  have hN' : pfaffianMapNumerator (r * b) a = 0 := by
    unfold pfaffianMapNumerator
    linear_combination hN + 3 * r * b ^ 3 * hr
  obtain ⟨hrb, ha⟩ := pfaffianMap_no_common_zero h2 h3 h5 hN' hD'
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h5 (by rw [← hr]; ring)
  have hb : b = 0 := (mul_eq_zero.mp hrb).resolve_left hr0
  rcases hab with h | h
  · exact h ha
  · exact h hb

/-- Surjectivity: over an algebraically closed field with `3 ≠ 0`, every
`[t₀ : t₁]` has a preimage `[ρ : σ] ≠ [0 : 0]` with `t₁ N(ρ, σ) = t₀ D(ρ, σ)`. -/
theorem pfaffianMap_surjective [IsAlgClosed K] (h3 : (3 : K) ≠ 0) (t₀ t₁ : K) :
    ∃ ρ σ : K, (ρ ≠ 0 ∨ σ ≠ 0) ∧
      t₁ * pfaffianMapNumerator ρ σ = t₀ * pfaffianMapDenominator ρ σ := by
  by_cases ht₁ : t₁ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [ht₁, pfaffianMapDenominator]
  · let P : Cubic K := ⟨3 * t₁, 9 * t₀, 9 * t₁, -5 * t₀⟩
    have hdeg : P.toPoly.degree ≠ 0 := by
      rw [Cubic.degree_of_a_ne_zero (show P.a ≠ 0 from mul_ne_zero h3 ht₁)]
      decide
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root P.toPoly hdeg
    refine ⟨ρ, 1, Or.inr one_ne_zero, ?_⟩
    have hev : 3 * t₁ * ρ ^ 3 + 9 * t₀ * ρ ^ 2 + 9 * t₁ * ρ + -5 * t₀ = 0 := by
      simpa [P, Cubic.toPoly, IsRoot] using hρ
    unfold pfaffianMapNumerator pfaffianMapDenominator
    linear_combination hev

/-- The fibre cubic `f_t(ρ) = 3ρ³ + 9tρ² + 9ρ - 5t` over a finite point `t`. -/
def fibreCubic (t : K) : Cubic K :=
  ⟨3, 9 * t, 9, -5 * t⟩

/-- Evaluation of the fibre cubic: `f_t(ρ) = N(ρ, 1) - t D(ρ, 1)`. -/
theorem fibreCubic_eval (t ρ : K) :
    (fibreCubic t).toPoly.eval ρ =
      pfaffianMapNumerator ρ 1 - t * pfaffianMapDenominator ρ 1 := by
  simp only [fibreCubic, Cubic.toPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    pfaffianMapNumerator, pfaffianMapDenominator]
  ring

/-- The fibre of the Pfaffian map over a finite `t` is the root set of `f_t`:
`ρ ∈ K` maps to `t` (that is, `D(ρ, 1) ≠ 0` and `t = N(ρ, 1)/D(ρ, 1)`) exactly
when `f_t(ρ) = 0`.  The point `ρ = ∞` maps to `∞`, since `D(1, 0) = 0` and
`N(1, 0) = 3`. -/
theorem mem_fibre_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (t ρ : K) :
    (pfaffianMapDenominator ρ 1 ≠ 0 ∧
        t = pfaffianMapNumerator ρ 1 / pfaffianMapDenominator ρ 1) ↔
      (fibreCubic t).toPoly.eval ρ = 0 := by
  rw [fibreCubic_eval]
  constructor
  · rintro ⟨hD, rfl⟩
    field_simp
    ring
  · intro h
    have hD : pfaffianMapDenominator ρ 1 ≠ 0 := by
      intro hD
      have hN : pfaffianMapNumerator ρ 1 = 0 := by rw [hD] at h; simpa using h
      exact one_ne_zero (pfaffianMap_no_common_zero h2 h3 h5 hN hD).2
    refine ⟨hD, ?_⟩
    rw [eq_div_iff hD]
    linear_combination -h

/-- The discriminant of the fibre cubic: `Δ(f_t) = 972 (3t² + 1)(5t² - 9)`. -/
theorem fibreCubic_discr (t : K) :
    (fibreCubic t).discr = 972 * (3 * t ^ 2 + 1) * (5 * t ^ 2 - 9) := by
  simp only [Cubic.discr, fibreCubic]
  ring

/-- The discriminant in the modular coordinate `z = 9/t²`:
`972 (3t² + 1)(5t² - 9) = -3 (z - 5)(z + 27)(54/z)²` for `t ≠ 0`. -/
theorem fibreCubic_discr_eq_modular (h3 : (3 : K) ≠ 0) {t : K} (ht : t ≠ 0) :
    (fibreCubic t).discr =
      -3 * (9 / t ^ 2 - 5) * (9 / t ^ 2 + 27) * (54 / (9 / t ^ 2)) ^ 2 := by
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h3
  rw [fibreCubic_discr]
  field_simp
  ring

/-- The branch values: the discriminant vanishes exactly at `5t² = 9` (the
chordal pair) and `3t² = -1` (the five-cusp pair). -/
theorem fibreCubic_discr_eq_zero_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (t : K) :
    (fibreCubic t).discr = 0 ↔ 5 * t ^ 2 = 9 ∨ 3 * t ^ 2 = -1 := by
  have h972 : (972 : K) ≠ 0 := by
    have : (972 : K) = 2 ^ 2 * 3 ^ 5 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  rw [fibreCubic_discr, mul_assoc, mul_eq_zero, or_iff_right h972, mul_eq_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm]

/-- At a chordal value `5t² = 9` the fibre cubic has the double root `-5t/3`
and the simple root `t/3`: `9 f_t(ρ) = (3ρ + 5t)²(3ρ - t)`. -/
theorem fibreCubic_chordal_factorization {t : K} (ht : 5 * t ^ 2 = 9) (ρ : K) :
    9 * (fibreCubic t).toPoly.eval ρ = (3 * ρ + 5 * t) ^ 2 * (3 * ρ - t) := by
  rw [fibreCubic_eval]
  unfold pfaffianMapNumerator pfaffianMapDenominator
  linear_combination (5 * t - 9 * ρ) * ht

/-- At a five-cusp value `3t² = -1` the fibre cubic has the double root `t`
and the simple root `-5t`: `f_t(ρ) = 3(ρ - t)²(ρ + 5t)`. -/
theorem fibreCubic_fiveCusp_factorization {t : K} (ht : 3 * t ^ 2 = -1) (ρ : K) :
    (fibreCubic t).toPoly.eval ρ = 3 * (ρ - t) ^ 2 * (ρ + 5 * t) := by
  rw [fibreCubic_eval]
  unfold pfaffianMapNumerator pfaffianMapDenominator
  linear_combination (9 * ρ - 5 * t) * ht

/-- The fibre cubic is a non-zero polynomial when `3 ≠ 0`. -/
theorem fibreCubic_toPoly_ne_zero (h3 : (3 : K) ≠ 0) (t : K) : (fibreCubic t).toPoly ≠ 0 :=
  Cubic.ne_zero_of_a_ne_zero (P := fibreCubic t) h3

/-- Membership in the root set of `f_t`. -/
theorem mem_roots_fibreCubic [DecidableEq K] (h3 : (3 : K) ≠ 0) (t ρ : K) :
    ρ ∈ (fibreCubic t).toPoly.roots.toFinset ↔ (fibreCubic t).toPoly.eval ρ = 0 := by
  rw [Multiset.mem_toFinset, mem_roots (fibreCubic_toPoly_ne_zero h3 t), IsRoot.def]

/-- Fibre counts over a finite point: over an algebraically closed field of
characteristic other than `2` and `3`, the fibre cubic `f_t` has exactly two distinct
roots when `(5t² - 9)(3t² + 1) = 0` and exactly three otherwise. -/
theorem fibreCubic_card_roots [IsAlgClosed K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (t : K) :
    (fibreCubic t).toPoly.roots.toFinset.card =
      if (5 * t ^ 2 - 9) * (3 * t ^ 2 + 1) = 0 then 2 else 3 := by
  split_ifs with hbr
  · rcases mul_eq_zero.mp hbr with hc | hf
    · have hc' : 5 * t ^ 2 = 9 := sub_eq_zero.mp hc
      have ht : t ≠ 0 := by
        rintro rfl
        have : (9 : K) = 3 ^ 2 := by norm_num
        exact pow_ne_zero 2 h3 (by rw [← this, ← hc']; ring)
      have hset : (fibreCubic t).toPoly.roots.toFinset = {-5 * t / 3, t / 3} := by
        ext ρ
        rw [mem_roots_fibreCubic h3, Finset.mem_insert, Finset.mem_singleton]
        have hf := fibreCubic_chordal_factorization hc' ρ
        have h9 : (9 : K) ≠ 0 := by
          have : (9 : K) = 3 ^ 2 := by norm_num
          rw [this]; exact pow_ne_zero 2 h3
        constructor
        · intro h
          rw [h, mul_zero] at hf
          rcases mul_eq_zero.mp hf.symm with h1 | h1
          · left
            field_simp
            linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
          · right
            field_simp
            linear_combination h1
        · rintro (rfl | rfl)
          · have : (9 : K) * (fibreCubic t).toPoly.eval (-5 * t / 3) = 0 := by
              rw [hf]; field_simp; ring
            exact (mul_eq_zero.mp this).resolve_left h9
          · have : (9 : K) * (fibreCubic t).toPoly.eval (t / 3) = 0 := by
              rw [hf]; field_simp; ring
            exact (mul_eq_zero.mp this).resolve_left h9
      rw [hset, Finset.card_pair]
      intro heq
      apply ht
      rw [div_eq_div_iff h3 h3] at heq
      have h18 : (18 : K) * t = 0 := by linear_combination -heq
      have h18' : (18 : K) ≠ 0 := by
        have : (18 : K) = 2 * 3 ^ 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 (pow_ne_zero 2 h3)
      exact (mul_eq_zero.mp h18).resolve_left h18'
    · have hf' : 3 * t ^ 2 = -1 := by linear_combination hf
      have ht : t ≠ 0 := by
        rintro rfl
        exact one_ne_zero (by linear_combination hf')
      have hset : (fibreCubic t).toPoly.roots.toFinset = {t, -5 * t} := by
        ext ρ
        rw [mem_roots_fibreCubic h3, Finset.mem_insert, Finset.mem_singleton,
          fibreCubic_fiveCusp_factorization hf']
        constructor
        · intro h
          rcases mul_eq_zero.mp h with h1 | h1
          · left
            rcases mul_eq_zero.mp h1 with h3' | h3'
            · exact absurd h3' h3
            · exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3')
          · right
            linear_combination h1
        · rintro (rfl | rfl) <;> ring
      rw [hset, Finset.card_pair]
      intro heq
      apply ht
      have h6 : (6 : K) * t = 0 := by linear_combination heq
      have h6' : (6 : K) ≠ 0 := by
        have : (6 : K) = 2 * 3 := by norm_num
        rw [this]; exact mul_ne_zero h2 h3
      exact (mul_eq_zero.mp h6).resolve_left h6'
  · have hd : (fibreCubic t).discr ≠ 0 := by
      rw [fibreCubic_discr]
      have h972 : (972 : K) ≠ 0 := by
        have : (972 : K) = 2 ^ 2 * 3 ^ 5 := by norm_num
        rw [this]
        exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
      intro h0
      apply hbr
      have : (972 : K) * ((5 * t ^ 2 - 9) * (3 * t ^ 2 + 1)) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left h972
    have key := Cubic.card_roots_of_discr_ne_zero (φ := RingHom.id K) (P := fibreCubic t)
      (show (fibreCubic t).a ≠ 0 from h3) (IsAlgClosed.splits _) hd
    rwa [Cubic.map_roots, Polynomial.map_id] at key

/-- The fibre over `∞`: besides `ρ = ∞`, the zeros of `D(ρ, 1) = 5 - 9ρ²` are
`ρ = ±r/3` with `r² = 5`, and these two are distinct; so the fibre over `∞`
has three points. -/
theorem pfaffianMap_fibre_infinity (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    {r : K} (hr : r ^ 2 = 5) (ρ : K) :
    (pfaffianMapDenominator ρ 1 = 0 ↔ ρ = r / 3 ∨ ρ = -r / 3) ∧ r / 3 ≠ -r / 3 ∧
      pfaffianMapDenominator (1 : K) 0 = 0 ∧ pfaffianMapNumerator (1 : K) 0 = 3 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h5 (by rw [← hr]; ring)
  refine ⟨?_, ?_, by simp [pfaffianMapDenominator], by simp [pfaffianMapNumerator]⟩
  · unfold pfaffianMapDenominator
    constructor
    · intro h
      have : (3 * ρ - r) * (3 * ρ + r) = 0 := by linear_combination -h - hr
      rcases mul_eq_zero.mp this with h1 | h1
      · left; field_simp; linear_combination h1
      · right; field_simp; linear_combination h1
    · rintro (rfl | rfl) <;> field_simp <;> linear_combination -9 * hr
  · intro heq
    apply hr0
    rw [div_eq_div_iff h3 h3] at heq
    have : (2 * 3 : K) * r = 0 := by linear_combination heq
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h3)

end Field

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
