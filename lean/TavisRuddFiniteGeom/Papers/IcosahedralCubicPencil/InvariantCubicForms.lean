import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.InvariantCubicCertificate
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The `A₅`-invariant cubic forms on `H` are the pencil spanned by `s` and `c`

A cubic form on the sum-zero hyperplane `H ⊂ K^Ω` is written in the coordinates
`y₀, …, y₄` of `H` (the values at the labels `1, …, 5`; the value at `∞` is
`-(y₀ + ⋯ + y₄)`, see `sumZeroLift`) as a homogeneous polynomial of degree three
in `MvPolynomial (Fin 5) K`.  A matrix `A ∈ SL₂(F₅)` acts on forms by the
substitution `F(x) ↦ F(x ∘ σ_A)`, where `σ_A` is its fractional linear map on the
labels; in the coordinates of `H` this is `aeval (hyperplaneSubstitution σ_A X)`.
The forms `s = ∑ x_ω³` and `c = ∑_{i<j<k} S_ij S_jk S_ki x_i x_j x_k`, restricted to
`H`, are `powerSumCubicOnH` and `paleyTriangleCubicOnH`.

`invariantCubic_iff`: over a field `K` with `2, 3, 5 ≠ 0`, a homogeneous cubic
form on `H` is invariant under every `A ∈ SL₂(F₅)` (equivalently under `PSL₂(F₅)
≅ A₅`, since `-1` acts trivially) exactly when it is `α s + β c` with `α, β ∈ K`.
`onH_linearIndependent`: `s` and `c` are linearly independent on `H`, so the
invariant cubic forms form a pencil.

Proof.  `s` and `c` are invariant by `powerSumCubic_comp_perm` and
`paleyTriangleCubic_comp_specialLinear`.  Conversely, the Reynolds sum of an
invariant `F` over sixty representatives of `PSL₂(F₅)` is `60 F`; a homogeneous
cubic is a combination of coordinate cubics `y_i y_j y_k`, and
`reynolds_coordinateCubic` writes `6` times the Reynolds sum of each of them as
an integral combination of `s` and `c`.  Dividing by `360` uses `2, 3, 5 ≠ 0`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open MvPolynomial Matrix

noncomputable section

section CommRing

variable {R : Type*} [CommRing R]

/-- The coordinates of `x ∘ σ` on `H`, for `x = sumZeroLift y`. -/
def hyperplaneSubstitution (σ : Fin 6 → Fin 6) (y : Fin 5 → R) : Fin 5 → R :=
  fun i => sumZeroLift y (σ i.succ)

/-- The form `s = ∑ x_ω³` on `H`, in the coordinates `y`. -/
def powerSumCubicOnH : MvPolynomial (Fin 5) R :=
  powerSumCubic (sumZeroLift X)

/-- The form `c` on `H`, in the coordinates `y`. -/
def paleyTriangleCubicOnH : MvPolynomial (Fin 5) R :=
  paleyTriangleCubic (sumZeroLift X)

/-- The points `sumZeroLift y` lie on `H`. -/
theorem sumZeroLift_sum (y : Fin 5 → R) : ∑ ω, sumZeroLift y ω = 0 := by
  simp [sumZeroLift, Fin.sum_univ_six]
  ring

/-- For a permutation `σ` of the labels, the substitution moves the lifted
coordinates by `σ`. -/
theorem aeval_hyperplaneSubstitution_sumZeroLift (σ : Equiv.Perm (Fin 6)) :
    (fun ω => aeval (hyperplaneSubstitution σ (X : Fin 5 → MvPolynomial (Fin 5) R))
        (sumZeroLift (X : Fin 5 → MvPolynomial (Fin 5) R) ω)) =
      sumZeroLift X ∘ σ := by
  have hsum : ∑ ω, sumZeroLift (X : Fin 5 → MvPolynomial (Fin 5) R) (σ ω) = 0 := by
    rw [Equiv.sum_comp σ (sumZeroLift X), sumZeroLift_sum]
  rw [Fin.sum_univ_succ] at hsum
  funext ω
  fin_cases ω
  · show aeval _ (sumZeroLift X 0) = sumZeroLift X (σ 0)
    have h0 : sumZeroLift (X : Fin 5 → MvPolynomial (Fin 5) R) 0 = -(X 0 + X 1 + X 2 + X 3 + X 4) :=
      rfl
    rw [h0]
    simp only [map_neg, map_add, aeval_X, hyperplaneSubstitution]
    simp only [Fin.sum_univ_five] at hsum
    linear_combination -hsum
  all_goals simp [sumZeroLift, hyperplaneSubstitution]
  all_goals rfl

/-- The invariance of a form `F` on `H` under `SL₂(F₅)` acting by fractional linear
maps of the labels. -/
def IsSpecialLinearInvariant (F : MvPolynomial (Fin 5) R) : Prop :=
  ∀ A : SpecialLinearGroup (Fin 2) (ZMod 5),
    aeval (hyperplaneSubstitution (mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1)) X) F = F

/-- `s` commutes with algebra homomorphisms applied to the coordinates. -/
theorem powerSumCubic_aeval {S : Type*} [CommRing S] [Algebra R S]
    (f : MvPolynomial (Fin 5) R →ₐ[R] S) (x : Fin 6 → MvPolynomial (Fin 5) R) :
    f (powerSumCubic x) = powerSumCubic (fun ω => f (x ω)) := by
  simp [powerSumCubic, map_sum, map_pow]

/-- `s` and `c` are invariant on `H`. -/
theorem onH_invariant :
    IsSpecialLinearInvariant (powerSumCubicOnH : MvPolynomial (Fin 5) R) ∧
      IsSpecialLinearInvariant (paleyTriangleCubicOnH : MvPolynomial (Fin 5) R) := by
  have hdet : ∀ A : SpecialLinearGroup (Fin 2) (ZMod 5), A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    intro A
    rw [← Matrix.det_fin_two, A.2]
    decide
  constructor
  · intro A
    have h := aeval_hyperplaneSubstitution_sumZeroLift (R := R) (mobiusPerm _ _ _ _ (hdet A))
    rw [show (mobiusPerm _ _ _ _ (hdet A) : Fin 6 → Fin 6) =
      mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1) from rfl] at h
    rw [powerSumCubicOnH, powerSumCubic_aeval, h]
    exact powerSumCubic_comp_perm (mobiusPerm _ _ _ _ (hdet A)) _
  · intro A
    have h := aeval_hyperplaneSubstitution_sumZeroLift (R := R) (mobiusPerm _ _ _ _ (hdet A))
    rw [show (mobiusPerm _ _ _ _ (hdet A) : Fin 6 → Fin 6) =
      mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1) from rfl] at h
    rw [paleyTriangleCubicOnH]
    have hmap := paleyTriangleCubic_map
      (aeval (hyperplaneSubstitution (mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1)) X) :
        MvPolynomial (Fin 5) R →ₐ[R] MvPolynomial (Fin 5) R).toRingHom (sumZeroLift X)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
    rw [← hmap]
    change paleyTriangleCubic (fun ω => aeval _ (sumZeroLift X ω)) = _
    rw [h]
    exact paleyTriangleCubic_comp_specialLinear A _

/-- The Reynolds sum over the sixty representatives of `PSL₂(F₅)`. -/
def cubicReynolds (F : MvPolynomial (Fin 5) R) : MvPolynomial (Fin 5) R :=
  ∑ t : Fin 60, aeval (hyperplaneSubstitution (psl2Permutation t) X) F

/-- The Reynolds sum is additive. -/
theorem cubicReynolds_add (F G : MvPolynomial (Fin 5) R) :
    cubicReynolds (F + G) = cubicReynolds F + cubicReynolds G := by
  simp [cubicReynolds, map_add, Finset.sum_add_distrib]

/-- The Reynolds sum commutes with scalars. -/
theorem cubicReynolds_smul (a : R) (F : MvPolynomial (Fin 5) R) :
    cubicReynolds (a • F) = a • cubicReynolds F := by
  simp [cubicReynolds, map_smul, Finset.smul_sum]

/-- The Reynolds sum of an invariant form is `60` times the form. -/
theorem cubicReynolds_of_invariant (F : MvPolynomial (Fin 5) R)
    (hF : IsSpecialLinearInvariant F) : cubicReynolds F = 60 * F := by
  have ht : ∀ t : Fin 60, aeval (hyperplaneSubstitution (psl2Permutation t) X) F = F := by
    intro t
    have hdet := psl2Representative_det t
    let A : SpecialLinearGroup (Fin 2) (ZMod 5) :=
      ⟨!![(psl2Representative t).1, (psl2Representative t).2.1;
          (psl2Representative t).2.2.1, (psl2Representative t).2.2.2], by
        rw [Matrix.det_fin_two_of]; exact hdet⟩
    have h := hF A
    have hperm : psl2Permutation t = mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
      funext i
      rw [psl2Permutation_eq]
      rfl
    rw [hperm]
    exact h
  simp only [cubicReynolds, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- `6` times the Reynolds sum of a coordinate cubic is a combination of `s` and `c`. -/
theorem cubicReynolds_coordinateCubic (i j k : Fin 5) :
    ∃ α β : R, 6 * cubicReynolds (X i * X j * X k) =
      C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH := by
  have key : ∀ i j k : Fin 5, i ≤ j → j ≤ k → ∃ α β : R, 6 * cubicReynolds (X i * X j * X k) =
      C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH := by
    intro i j k hij hjk
    refine ⟨reynoldsCoefficientS i j k, reynoldsCoefficientC i j k, ?_⟩
    simp only [powerSumCubicOnH, paleyTriangleCubicOnH]
    rw [← reynolds_coordinateCubic i j k hij hjk]
    simp [cubicReynolds, hyperplaneSubstitution]
  have hperm : ∀ a b c : Fin 5, (X a * X b * X c : MvPolynomial (Fin 5) R) = X b * X a * X c ∧
      (X a * X b * X c : MvPolynomial (Fin 5) R) = X a * X c * X b := fun a b c =>
    ⟨by ring, by ring⟩
  rcases le_total i j with hij | hij <;> rcases le_total j k with hjk | hjk <;>
    rcases le_total i k with hik | hik
  · exact key i j k hij hjk
  · exact key i j k hij hjk
  · rw [(hperm i j k).2]; exact key i k j hik hjk
  · rw [(hperm i j k).2, (hperm i k j).1]; exact key k i j hik hij
  · rw [(hperm i j k).1]; exact key j i k hij hik
  · rw [(hperm i j k).1, (hperm j i k).2]; exact key j k i hjk hik
  · rw [(hperm i j k).1, (hperm j i k).2, (hperm j k i).1]; exact key k j i hjk hij
  · rw [(hperm i j k).1, (hperm j i k).2, (hperm j k i).1]; exact key k j i hjk hij

/-- A homogeneous cubic is a combination of the coordinate cubics `y_i y_j y_k`. -/
theorem mem_span_coordinateCubics (F : MvPolynomial (Fin 5) R) (hF : F.IsHomogeneous 3) :
    F ∈ Submodule.span R (Set.range fun t : Fin 5 × Fin 5 × Fin 5 =>
      (X t.1 * X t.2.1 * X t.2.2 : MvPolynomial (Fin 5) R)) := by
  classical
  rw [← F.support_sum_monomial_coeff]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdeg : d.degree = 3 := by
    by_contra h
    exact (mem_support_iff.1 hd) (hF.coeff_eq_zero h)
  have hcard : Multiset.card (Finsupp.toMultiset d) = 3 := by
    rw [Finsupp.card_toMultiset, ← hdeg]
    rfl
  obtain ⟨i, j, k, hijk⟩ := Multiset.card_eq_three.1 hcard
  have hd' : d = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 := by
    rw [← Finsupp.toMultiset_toFinsupp d, hijk]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, add_assoc]
  have hmono : monomial d (F.coeff d) = F.coeff d • (X i * X j * X k) := by
    rw [hd', X, X, X, monomial_mul_monomial, monomial_mul_monomial, smul_monomial, smul_eq_mul, one_mul, mul_one,
      mul_one]
  rw [hmono]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j, k), rfl⟩)

/-- `6` times the Reynolds sum of a homogeneous cubic is a combination of `s` and `c`. -/
theorem cubicReynolds_homogeneous (F : MvPolynomial (Fin 5) R) (hF : F.IsHomogeneous 3) :
    ∃ α β : R, 6 * cubicReynolds F = C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH := by
  let S : Submodule R (MvPolynomial (Fin 5) R) :=
    { carrier := {P | ∃ α β : R, 6 * cubicReynolds P =
        C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH}
      add_mem' := by
        rintro P Q ⟨a, b, hP⟩ ⟨a', b', hQ⟩
        refine ⟨a + a', b + b', ?_⟩
        rw [cubicReynolds_add, mul_add, hP, hQ, C_add, C_add]
        ring
      zero_mem' := ⟨0, 0, by simp [cubicReynolds]⟩
      smul_mem' := by
        rintro r P ⟨a, b, hP⟩
        refine ⟨r * a, r * b, ?_⟩
        rw [cubicReynolds_smul, smul_eq_C_mul, mul_left_comm, hP, C_mul, C_mul]
        ring }
  have hle : Submodule.span R (Set.range fun t : Fin 5 × Fin 5 × Fin 5 =>
      (X t.1 * X t.2.1 * X t.2.2 : MvPolynomial (Fin 5) R)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact cubicReynolds_coordinateCubic t.1 t.2.1 t.2.2
  exact hle (mem_span_coordinateCubics F hF)

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field with `2, 3, 5 ≠ 0`, a homogeneous cubic form on `H` is invariant
under `SL₂(F₅)` exactly when it is `α s + β c`. -/
theorem invariantCubic_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (F : MvPolynomial (Fin 5) K) (hF : F.IsHomogeneous 3) :
    IsSpecialLinearInvariant F ↔
      ∃ α β : K, F = C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH := by
  constructor
  · intro hinv
    obtain ⟨α, β, h⟩ := cubicReynolds_homogeneous F hF
    rw [cubicReynolds_of_invariant F hinv] at h
    have h360 : (360 : K) ≠ 0 := by
      have : (360 : K) = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) h5
    have h' : (C (360 : K) : MvPolynomial (Fin 5) K) * F =
        C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH := by
      rw [← h, map_ofNat]
      ring
    refine ⟨α / 360, β / 360, ?_⟩
    calc F = C ((360 : K)⁻¹ * 360) * F := by rw [inv_mul_cancel₀ h360, C_1, one_mul]
      _ = C (360 : K)⁻¹ * (C (360 : K) * F) := by rw [C_mul, mul_assoc]
      _ = C (360 : K)⁻¹ * (C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH) := by rw [h']
      _ = C (α / 360) * powerSumCubicOnH + C (β / 360) * paleyTriangleCubicOnH := by
        rw [div_eq_inv_mul, div_eq_inv_mul, C_mul, C_mul]
        ring
  · rintro ⟨α, β, rfl⟩ A
    rw [map_add, map_mul, map_mul, aeval_C, aeval_C, (onH_invariant.1 A), (onH_invariant.2 A)]
    rfl

/-- `s` and `c` are linearly independent on `H` when `2, 3 ≠ 0`: evaluated at the
points with coordinates `(1, 1, 0, 0, 0)` and `(1, 0, 1, 0, 0)` they give
`(-6, -2)` and `(-6, 2)`. -/
theorem onH_linearIndependent (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (α β : K)
    (h : C α * powerSumCubicOnH + C β * paleyTriangleCubicOnH = (0 : MvPolynomial (Fin 5) K)) :
    α = 0 ∧ β = 0 := by
  have e1 := congrArg (eval ![1, 1, 0, 0, 0]) h
  have e2 := congrArg (eval ![1, 0, 1, 0, 0]) h
  simp [powerSumCubicOnH, paleyTriangleCubicOnH, powerSumCubic, paleyTriangleCubic,
    Fin.sum_univ_six, sumZeroLift, triangleSign, paleyMatrix] at e1 e2
  have hb : 4 * β = 0 := by linear_combination e2 - e1
  have ha : 12 * α = 0 := by linear_combination -e1 - e2
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h12 : (12 : K) ≠ 0 := by
    have : (12 : K) = 2 * 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  exact ⟨(mul_eq_zero.1 ha).resolve_left h12, (mul_eq_zero.1 hb).resolve_left h4⟩

end Field

end

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
