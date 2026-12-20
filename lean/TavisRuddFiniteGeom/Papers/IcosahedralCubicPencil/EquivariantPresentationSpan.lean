import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.EquivariantPresentations

/-!
# Every equivariant presentation is a combination of `N₀` and `N_∞`

Notation and conventions are those of `EquivariantPresentations`: `K` is a field
with `2, 3, 5 ≠ 0` and `ζ ∈ K` a root of `ζ⁴ + ζ³ + ζ² + ζ + 1`.

* `presentationAction_generatorS_apply`: `g_S = diag(ζ³, ζ²)` multiplies the
  entry `(k, i, j)` of a tensor by `ζ^{(12-k)+(15-i)+(15-j)}`.
* `eq_zero_of_not_weight`: a tensor fixed by `g_S` vanishes off the positions
  with `(12-k)+(15-i)+(15-j) ≡ 0 (mod 5)`.
* `weightEquations_of_fixed`: a skew tensor fixed by `g_S` and `g_T` satisfies
  `E v = 0`, where `v` lists its fifteen weight coordinates and `E` is the
  equation matrix of `EquivariantPresentationCertificate`, read in `K`.
* `eq_combination_of_fixed`: such a tensor is `a N₀ + b N_∞`.
* `mem_equivariantPresentationSpace_iff`, `presentationTensors_linearIndependent`
  and `finrank_equivariantPresentationSpace`: the space of equivariant
  presentations is spanned by the linearly independent `N₀`, `N_∞`, so it has
  dimension two.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open CyclotomicFiveInt Matrix

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)

/-- `g_S` multiplies the entry `(k, i, j)` of a tensor by
`ζ^{(12-k)+(15-i)+(15-j)}`. -/
theorem presentationAction_generatorS_apply (N : Fin 5 → Matrix (Fin 6) (Fin 6) K)
    (k : Fin 5) (i j : Fin 6) :
    presentationAction (modelGeneratorS.map (lift ζ hζ)) N k i j =
      ζ ^ ((12 - (k : ℕ)) + (15 - (i : ℕ)) + (15 - (j : ℕ))) * N k i j := by
  have hk : ∀ k : Fin 5,
      ![(ζ ^ 3) ^ 4, (ζ ^ 3) ^ 3 * ζ ^ 2, (ζ ^ 3) ^ 2 * (ζ ^ 2) ^ 2, ζ ^ 3 * (ζ ^ 2) ^ 3,
        (ζ ^ 2) ^ 4] k = ζ ^ (12 - (k : ℕ)) := by
    intro k
    fin_cases k <;> simp <;> ring
  have hi : ∀ i : Fin 6,
      ![(ζ ^ 3) ^ 5, (ζ ^ 3) ^ 4 * ζ ^ 2, (ζ ^ 3) ^ 3 * (ζ ^ 2) ^ 2, (ζ ^ 3) ^ 2 * (ζ ^ 2) ^ 3,
        ζ ^ 3 * (ζ ^ 2) ^ 4, (ζ ^ 2) ^ 5] i = ζ ^ (15 - (i : ℕ)) := by
    intro i
    fin_cases i <;> simp <;> ring
  rw [modelGeneratorS_map, presentationAction_diagonal, hk, hi, hi, pow_add, pow_add]
  ring

/-- A tensor fixed by `g_S` vanishes at every entry `(k, i, j)` with
`(12-k)+(15-i)+(15-j) ≢ 0 (mod 5)`. -/
theorem eq_zero_of_not_weight (h5 : (5 : K) ≠ 0) (N : Fin 5 → Matrix (Fin 6) (Fin 6) K)
    (hS : presentationAction (modelGeneratorS.map (lift ζ hζ)) N = N) (k : Fin 5) (i j : Fin 6)
    (hkij : ((12 - (k : ℕ)) + (15 - (i : ℕ)) + (15 - (j : ℕ))) % 5 ≠ 0) : N k i j = 0 := by
  have h := congrFun (congrFun (congrFun hS k) i) j
  rw [presentationAction_generatorS_apply] at h
  have hne := zeta_pow_ne_one ζ hζ h5 _ hkij
  have hprod : (ζ ^ ((12 - (k : ℕ)) + (15 - (i : ℕ)) + (15 - (j : ℕ))) - 1) * N k i j = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 hprod with h' | h'
  · exact absurd (sub_eq_zero.1 h') hne
  · exact h'

/-- An entry of a skew matrix below the diagonal is minus the transposed entry. -/
theorem skew_entry (N : Fin 5 → Matrix (Fin 6) (Fin 6) K) (hskew : ∀ k, (N k)ᵀ = -N k)
    (k : Fin 5) (i j : Fin 6) : N k i j = -N k j i := by
  have := congrFun (congrFun (hskew k) j) i
  simp only [transpose_apply, Matrix.neg_apply] at this
  exact this

/-- A skew matrix has zero diagonal when `2 ≠ 0`. -/
theorem skew_diag (h2 : (2 : K) ≠ 0) (N : Fin 5 → Matrix (Fin 6) (Fin 6) K)
    (hskew : ∀ k, (N k)ᵀ = -N k) (k : Fin 5) (i : Fin 6) : N k i i = 0 := by
  have := skew_entry N hskew k i i
  have h2N : 2 * N k i i = 0 := by linear_combination this
  exact (mul_eq_zero.1 h2N).resolve_left h2

/-- The weight coordinates of a tensor. -/
def weightCoordinates (N : Fin 5 → Matrix (Fin 6) (Fin 6) K) : Fin 15 → K :=
  fun m => N (weightPosition m).1 (weightPosition m).2.1 (weightPosition m).2.2

set_option maxHeartbeats 8000000 in
/-- A skew tensor fixed by `g_S` and by `g_T` satisfies the thirteen weight
equations `E v = 0`. -/
theorem weightEquations_of_fixed (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) K) (hskew : ∀ k, (N k)ᵀ = -N k)
    (hS : presentationAction (modelGeneratorS.map (lift ζ hζ)) N = N)
    (hT : presentationAction (modelScaledGeneratorT.map (lift ζ hζ)) N = (5 : K) ^ 7 • N) :
    (weightEquationMatrix modelScaledGeneratorT_quintic modelScaledGeneratorT_quartic).map
        (lift ζ hζ) *ᵥ weightCoordinates N = 0 := by
  have hzero : ∀ (k : Fin 5) (i j : Fin 6),
      ((12 - (k : ℕ)) + (15 - (i : ℕ)) + (15 - (j : ℕ))) % 5 ≠ 0 → N k i j = 0 :=
    eq_zero_of_not_weight ζ hζ h5 N hS
  have hlow : ∀ (k : Fin 5) (i j : Fin 6), j < i → N k i j = -N k j i :=
    fun k i j _ => skew_entry N hskew k i j
  have hdiag : ∀ (k : Fin 5) (i : Fin 6), N k i i = 0 := skew_diag h2 N hskew
  have hentry : ∀ (k : Fin 5) (a b : Fin 6),
      ∑ j : Fin 5, ∑ c : Fin 6, ∑ d : Fin 6, lift ζ hζ (modelScaledGeneratorT_quartic j k) *
          (lift ζ hζ (modelScaledGeneratorT_quintic c a) * N j c d *
            lift ζ hζ (modelScaledGeneratorT_quintic d b)) = (5 : K) ^ 7 * N k a b := by
    intro k a b
    have h := congrFun (congrFun (congrFun hT k) a) b
    rw [presentationAction_apply, quarticCoordinateAction_map, binarySubstitution_map,
      quarticCoordinateAction_modelScaledGeneratorT,
      binarySubstitution_five_modelScaledGeneratorT] at h
    simpa only [map_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] using h
  funext e
  have h := hentry (equationPosition e).1 (equationPosition e).2.1 (equationPosition e).2.2
  fin_cases e <;>
  · simp only [equationPosition, Fin.sum_univ_five, Fin.sum_univ_six] at h
    simp (disch := decide) only [hzero, hdiag, hlow] at h
    simp [mulVec, dotProduct, Fin.sum_univ_succ, weightEquationMatrix, weightCoordinates,
      weightPosition, equationPosition, Fin.isValue, Matrix.cons_val]
    linear_combination h

/-- Every skew position `(k, i, j)`, `i < j`, of weight zero is a weight position. -/
theorem weightPosition_cover : ∀ (k : Fin 5) (i j : Fin 6),
    ((12 - (k : ℕ)) + (15 - (i : ℕ)) + (15 - (j : ℕ))) % 5 = 0 → i < j →
      ∃ m, weightPosition m = (k, i, j) := by
  decide

/-- The weight coordinates of `N₀` and `N_∞` are the columns of `weightBasis`. -/
theorem weightPosition_presentationTensors : ∀ m : Fin 15,
    presentationTensorZero (weightPosition m).1 (weightPosition m).2.1 (weightPosition m).2.2 =
        weightBasis m 0 ∧
      presentationTensorInfinity (weightPosition m).1 (weightPosition m).2.1
        (weightPosition m).2.2 = weightBasis m 1 := by
  decide

/-- A skew tensor fixed by `g_S` with vanishing weight coordinates is zero. -/
theorem eq_zero_of_weightCoordinates (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (P : Fin 5 → Matrix (Fin 6) (Fin 6) K) (hskew : ∀ k, (P k)ᵀ = -P k)
    (hS : presentationAction (modelGeneratorS.map (lift ζ hζ)) P = P)
    (hv : weightCoordinates P = 0) : P = 0 := by
  have hpos : ∀ (k : Fin 5) (i j : Fin 6),
      ((12 - (k : ℕ)) + (15 - (i : ℕ)) + (15 - (j : ℕ))) % 5 = 0 → i < j → P k i j = 0 := by
    intro k i j hc hij
    obtain ⟨m, hm⟩ := weightPosition_cover k i j hc hij
    have := congrFun hv m
    simpa only [weightCoordinates, hm, Pi.zero_apply] using this
  funext k
  ext i j
  simp only [Pi.zero_apply, Matrix.zero_apply]
  by_cases hc : ((12 - (k : ℕ)) + (15 - (i : ℕ)) + (15 - (j : ℕ))) % 5 = 0
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact hpos k i j hc hij
    · exact skew_diag h2 P hskew k i
    · have hc' : ((12 - (k : ℕ)) + (15 - (j : ℕ)) + (15 - (i : ℕ))) % 5 = 0 := by
        rw [add_right_comm]; exact hc
      rw [skew_entry P hskew k i j, hpos k j i hc' hij, neg_zero]
  · exact eq_zero_of_not_weight ζ hζ h5 P hS k i j hc

/-- `g_S` fixes the tensors `N₀` and `N_∞` over `K`. -/
theorem presentationAction_generatorS_presentationTensors :
    presentationAction (modelGeneratorS.map (lift ζ hζ)) (castTensor K presentationTensorZero) =
        castTensor K presentationTensorZero ∧
      presentationAction (modelGeneratorS.map (lift ζ hζ))
          (castTensor K presentationTensorInfinity) = castTensor K presentationTensorInfinity := by
  rw [castTensor_eq_lift ζ hζ, castTensor_eq_lift ζ hζ, presentationAction_map,
    presentationAction_map, presentationAction_modelGeneratorS_tensorZero,
    presentationAction_modelGeneratorS_tensorInfinity]
  exact ⟨rfl, rfl⟩

/-- A skew tensor fixed by `g_S` and `g_T` is a combination of `N₀` and `N_∞`. -/
theorem eq_combination_of_fixed (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) K) (hskew : ∀ k, (N k)ᵀ = -N k)
    (hS : presentationAction (modelGeneratorS.map (lift ζ hζ)) N = N)
    (hT : presentationAction (modelScaledGeneratorT.map (lift ζ hζ)) N = (5 : K) ^ 7 • N) :
    ∃ a b : K, N = a • castTensor K presentationTensorZero +
      b • castTensor K presentationTensorInfinity := by
  have hE := weightEquations_of_fixed ζ hζ h2 h5 N hskew hS hT
  have hY : ((weightEquationCofactor *
      weightEquationMatrix modelScaledGeneratorT_quintic modelScaledGeneratorT_quartic).map
        (lift ζ hζ)) *ᵥ weightCoordinates N = 0 := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hE, Matrix.mulVec_zero]
  rw [weightEquation_certificate] at hY
  have hmap : ((weightCertificateDenominator : CyclotomicFiveInt) •
        (1 : Matrix (Fin 15) (Fin 15) CyclotomicFiveInt) -
      weightBasis.map (Int.cast) * weightCoordinateFunctional.map (Int.cast)).map (lift ζ hζ) =
      (weightCertificateDenominator : K) • (1 : Matrix (Fin 15) (Fin 15) K) -
        weightBasis.map (Int.cast : ℤ → K) * weightCoordinateFunctional.map (Int.cast) := by
    ext i j
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, map_sum, apply_ite]
  rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, sub_eq_zero] at hY
  set w := weightCoordinateFunctional.map (Int.cast : ℤ → K) *ᵥ weightCoordinates N with hw
  have hD : (weightCertificateDenominator : K) ≠ 0 := by
    have : (weightCertificateDenominator : K) = 2 ^ 4 * 3 * 5 ^ 7 := by
      simp [weightCertificateDenominator]; norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) h3) (pow_ne_zero _ h5)
  refine ⟨w 0 / weightCertificateDenominator, w 1 / weightCertificateDenominator, ?_⟩
  obtain ⟨h0, h1⟩ := presentationTensor_mem ζ hζ h5
  obtain ⟨hS0, hS1⟩ := presentationAction_generatorS_presentationTensors (K := K) ζ hζ
  set a := w 0 / (weightCertificateDenominator : K)
  set b := w 1 / (weightCertificateDenominator : K)
  set P := N + (-a) • castTensor K presentationTensorZero +
    (-b) • castTensor K presentationTensorInfinity with hP
  have hPskew : ∀ k, (P k)ᵀ = -P k := by
    intro k
    simp only [hP, Pi.add_apply, Pi.smul_apply, transpose_add, transpose_smul, hskew,
      h0.1 k, h1.1 k, smul_neg]
    abel
  have hPS : presentationAction (modelGeneratorS.map (lift ζ hζ)) P = P := by
    rw [hP, presentationAction_add, presentationAction_add, presentationAction_smul_right,
      presentationAction_smul_right, hS, hS0, hS1]
  have hPv : weightCoordinates P = 0 := by
    funext m
    have hm := congrFun hY m
    have hb := weightPosition_presentationTensors m
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply] at hm
    simp only [weightCoordinates, hP, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, castTensor, Matrix.map_apply, hb.1, hb.2, Pi.zero_apply]
    simp only [weightCoordinates] at hm
    simp only [a, b]
    field_simp
    linear_combination hm
  have hP0 := eq_zero_of_weightCoordinates ζ hζ h2 h5 P hPskew hPS hPv
  rw [hP] at hP0
  have : N = -((-a) • castTensor K presentationTensorZero +
      (-b) • castTensor K presentationTensorInfinity) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hP0
  rw [this, neg_add, neg_smul, neg_smul, neg_neg, neg_neg]

/-- A tensor lies in `Hom_{2A₅}(H, ∧²V^∨)` exactly when it is `a N₀ + b N_∞`. -/
theorem mem_equivariantPresentationSpace_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) (N : Fin 5 → Matrix (Fin 6) (Fin 6) K) :
    N ∈ equivariantPresentationSpace ζ hζ h5 ↔
      ∃ a b : K, N = a • castTensor K presentationTensorZero +
        b • castTensor K presentationTensorInfinity := by
  constructor
  · rintro ⟨hskew, hg⟩
    have hS := hg _ (Subgroup.subset_closure (Set.mem_insert _ _))
    have hT := hg _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    rw [binaryIcosahedralS_coe] at hS
    rw [presentationAction_T_iff] at hT
    exact eq_combination_of_fixed ζ hζ h2 h3 h5 N hskew hS hT
  · rintro ⟨a, b, rfl⟩
    obtain ⟨h0, h1⟩ := presentationTensor_mem ζ hζ h5
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- `N₀` and `N_∞` are linearly independent over a field with `2 ≠ 0`: their
entries at `(3, 1, 3)` are `4, -4` and at `(0, 3, 4)` are `-2, -2`. -/
theorem presentationTensors_linearIndependent (h2 : (2 : K) ≠ 0) :
    LinearIndependent K
      ![castTensor K presentationTensorZero, castTensor K presentationTensorInfinity] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have e1 := congrFun (congrFun (congrFun h 3) 1) 3
  have e2 := congrFun (congrFun (congrFun h 0) 3) 4
  have v1 : castTensor K presentationTensorZero 3 1 3 = 4 := by
    simp [castTensor, presentationTensorZero]
  have v2 : castTensor K presentationTensorInfinity 3 1 3 = -4 := by
    simp [castTensor, presentationTensorInfinity]
  have v3 : castTensor K presentationTensorZero 0 3 4 = -2 := by
    simp [castTensor, presentationTensorZero]
  have v4 : castTensor K presentationTensorInfinity 0 3 4 = -2 := by
    simp [castTensor, presentationTensorInfinity]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.zero_apply, v1, v2, v3, v4] at e1 e2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have hs : 8 * s = 0 := by linear_combination e1 - 2 * e2
  have ht : 8 * t = 0 := by linear_combination -e1 - 2 * e2
  exact ⟨(mul_eq_zero.1 hs).resolve_left h8, (mul_eq_zero.1 ht).resolve_left h8⟩

/-- `Hom_{2A₅}(H, ∧²V^∨)` has dimension two over a field with `2, 3, 5 ≠ 0`
containing a primitive fifth root of unity. -/
theorem finrank_equivariantPresentationSpace (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) : Module.finrank K (equivariantPresentationSpace ζ hζ h5) = 2 := by
  have hspan : equivariantPresentationSpace ζ hζ h5 = Submodule.span K
      (Set.range ![castTensor K presentationTensorZero,
        castTensor K presentationTensorInfinity]) := by
    ext N
    rw [mem_equivariantPresentationSpace_iff ζ hζ h2 h3 h5,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨![a, b], by simp [Fin.sum_univ_two]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
  rw [hspan, finrank_span_eq_card (presentationTensors_linearIndependent h2)]
  simp

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
