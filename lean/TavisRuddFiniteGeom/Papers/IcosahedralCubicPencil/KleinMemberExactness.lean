import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinLinearAutomorphisms
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PencilCommutant
import Mathlib.Algebra.Group.Conj

/-!
# Exactly four finite members of the pencil are projectively equivalent to Klein's cubic

Let `K` be a field with `2, 3, 11, 23 ≠ 0` containing a root `ζ` of the eleventh
cyclotomic polynomial.  The member `X_t = {s + t c = 0}` of the pencil is
*projectively equivalent to Klein's cubic* (`IsProjectivelyKlein t`) if some invertible
linear map `A` from the coordinates `y` of the sum-zero hyperplane `H` to `K⁵` satisfies
`Klein(A y) = κ (s + t c)(y)` for a `κ ≠ 0` and all `y`.

* `isProjectivelyKlein_of_sq`: if `(9t - 4)² = -11` or `(9t + 4)² = -11`, then `X_t` is
  projectively equivalent to Klein's cubic.
* `sq_of_isProjectivelyKlein`: under `AdlerBound K`, the converse holds.
* `isProjectivelyKlein_iff`: the equivalence, under `AdlerBound K`.

The four values `t = ±(4 ± √-11)/9` are those of the location theorem
`kleinMember_isomorphism` at the roots `ζ` and `ζ⁻¹`, composed with an odd element of
`PGL₂(F₅)`, which changes the sign of `c`.

Proof of the converse.  Conjugating the pencil's icosahedral group by `A` gives
linear automorphisms of Klein's cubic; under `AdlerBound` they are multiples of Weil
matrices `T(M_s)`, `T(M_t)` (`exists_weil_of_weilCubic_automorphism`).  The relations
`s² = t³ = (st)⁵ = 1` pass to `M_s`, `M_t` in `PSL₂(F₁₁)` because the Weil
representation is faithful on `PSL₂(F₁₁)`.  The finite classification of such pairs
(`pslEleven_involution_conjugate`, `pslEleven_pair_conjugate`) conjugates them to one of
four reference pairs, for which explicit intertwiners `Q_r` are known.  Then
`Q_r⁻¹ T(k) A` normalizes `R_s` and `R_t` up to scalars; the scalars form a character
of the icosahedral group, hence are `1`, and the commutant of `R_s`, `R_t` is the
scalars (`pencilGenerators_commutant`).  So `A` is a multiple of `T(k)⁻¹ Q_r`, and
comparing the pulled-back cubics gives `t = t_r`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix CyclotomicElevenInt

/-! ### Signs in `SL₂(F₁₁)` -/

/-- A matrix is equal to itself up to sign. -/
theorem EqUpToSign.refl (A : Matrix (Fin 2) (Fin 2) (ZMod 11)) : EqUpToSign A A := Or.inl rfl

/-- Multiplication preserves equality of each factor up to sign. -/
theorem EqUpToSign.mul {A B C D : Matrix (Fin 2) (Fin 2) (ZMod 11)} (h : EqUpToSign A B)
    (h' : EqUpToSign C D) : EqUpToSign (A * C) (B * D) := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (by rw [h, h'])
  · exact Or.inr (by rw [h, h', Matrix.mul_neg])
  · exact Or.inr (by rw [h, h', Matrix.neg_mul])
  · exact Or.inl (by rw [h, h', Matrix.neg_mul, Matrix.mul_neg, neg_neg])

/-- Natural powers preserve equality up to sign. -/
theorem EqUpToSign.pow {A B : Matrix (Fin 2) (Fin 2) (ZMod 11)} (h : EqUpToSign A B) (n : ℕ) :
    EqUpToSign (A ^ n) (B ^ n) := by
  induction n with
  | zero => exact EqUpToSign.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem coe_inv_specialLinear (k : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    ((k⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) : Matrix (Fin 2) (Fin 2) (ZMod 11)) =
      adjugateTwo (k : Matrix (Fin 2) (Fin 2) (ZMod 11)) := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

private theorem eqUpToSign_conj {k M : SpecialLinearGroup (Fin 2) (ZMod 11)}
    {X : Matrix (Fin 2) (Fin 2) (ZMod 11)} (h : EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) X) :
    EqUpToSign ((k * M * k⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) : Matrix (Fin 2) (Fin 2) (ZMod 11))
      ((k : Matrix (Fin 2) (Fin 2) (ZMod 11)) * X * adjugateTwo k) := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_inv_specialLinear]
  exact ((EqUpToSign.refl _).mul h).mul (EqUpToSign.refl _)

private theorem eqUpToSign_one_conj {k M : SpecialLinearGroup (Fin 2) (ZMod 11)}
    (h : EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) 1) :
    EqUpToSign ((k * M * k⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) 1 := by
  have := eqUpToSign_conj (k := k) h
  rw [Matrix.mul_one, ← coe_inv_specialLinear, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
    SpecialLinearGroup.coe_one] at this
  exact this

/-- The classification of pairs: if `M² = N³ = (MN)⁵ = 1` and `M, N ≠ 1` in `PSL₂(F₁₁)`,
some `k` conjugates `(M, N)` to one of the four reference pairs. -/
private theorem pslEleven_pair_classification (M N : SpecialLinearGroup (Fin 2) (ZMod 11))
    (hM2 : EqUpToSign ((M * M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) 1)
    (hM1 : ¬ EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) 1)
    (hN3 : EqUpToSign ((N ^ 3 : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) 1)
    (hN1 : ¬ EqUpToSign (N : Matrix (Fin 2) (Fin 2) (ZMod 11)) 1)
    (hMN : EqUpToSign (((M * N) ^ 5 : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) 1) :
    ∃ k : SpecialLinearGroup (Fin 2) (ZMod 11), ∃ r : Fin 4,
      EqUpToSign ((k * M * k⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) :
        Matrix (Fin 2) (Fin 2) (ZMod 11)) (pslElevenRep (weilReferenceFirst r)) ∧
      EqUpToSign ((k * N * k⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) :
        Matrix (Fin 2) (Fin 2) (ZMod 11)) (pslElevenRep (weilReferenceSecond r)) := by
  set i := pslElevenIndex M
  have hMi := pslElevenIndex_spec M
  have hi2 : EqUpToSign (pslElevenRep i * pslElevenRep i) 1 := by
    have := hMi.symm.mul hMi.symm
    rw [← SpecialLinearGroup.coe_mul] at this
    exact this.trans hM2
  have hi1 : ¬ EqUpToSign (pslElevenRep i) 1 := fun h => hM1 (hMi.trans h)
  set k1 := pslElevenSL (pslElevenInvolutionConjugator i)
  have hk1 : EqUpToSign ((k1 * M * k1⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) (pslElevenRep pslElevenFixedInvolution) :=
    (eqUpToSign_conj hMi).trans (pslEleven_involution_conjugate i hi2 hi1)
  set N' := k1 * N * k1⁻¹
  set j := pslElevenIndex N'
  have hNj := pslElevenIndex_spec N'
  have hj3 : EqUpToSign (pslElevenRep j ^ 3) 1 := by
    have h1 := hNj.symm.pow 3
    have hc : N' ^ 3 = k1 * N ^ 3 * k1⁻¹ := conj_pow
    rw [← SpecialLinearGroup.coe_pow, hc] at h1
    exact h1.trans (eqUpToSign_one_conj hN3)
  have hj1 : ¬ EqUpToSign (pslElevenRep j) 1 := by
    intro h
    apply hN1
    have h1 := eqUpToSign_one_conj (k := k1⁻¹) (hNj.trans h)
    rwa [inv_inv, show k1⁻¹ * N' * k1 = N by simp only [N']; group] at h1
  have hj5 : EqUpToSign ((pslElevenRep pslElevenFixedInvolution * pslElevenRep j) ^ 5) 1 := by
    have h1 := (hk1.symm.mul hNj.symm).pow 5
    have hc : (k1 * M * k1⁻¹ * N') ^ 5 = k1 * (M * N) ^ 5 * k1⁻¹ := by
      rw [show k1 * M * k1⁻¹ * N' = k1 * (M * N) * k1⁻¹ by simp only [N']; group, conj_pow]
    rw [← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_pow, hc] at h1
    exact h1.trans (eqUpToSign_one_conj hMN)
  obtain ⟨hA, hB⟩ := pslEleven_pair_conjugate j hj3 hj1 hj5
  set k2 := pslElevenSL (pslElevenPairConjugator j)
  refine ⟨k2 * k1, pslElevenPairReference j, ?_, ?_⟩
  · have := eqUpToSign_conj (k := k2) hk1
    rw [show k2 * (k1 * M * k1⁻¹) * k2⁻¹ = k2 * k1 * M * (k2 * k1)⁻¹ by group] at this
    exact this.trans hA
  · have := eqUpToSign_conj (k := k2) hNj
    rw [show k2 * N' * k2⁻¹ = k2 * k1 * N * (k2 * k1)⁻¹ by simp only [N']; group] at this
    exact this.trans hB

/-! ### The pencil's generators on `H` -/

section Pencil

variable {K : Type*} [Field K]

/-- `R_s` over `K`. -/
private def pencilInvolutionK : Matrix (Fin 5) (Fin 5) K := (Int.castRingHom K).mapMatrix pencilInvolutionMatrix

/-- `R_t` over `K`. -/
private def pencilOrderThreeK : Matrix (Fin 5) (Fin 5) K := (Int.castRingHom K).mapMatrix pencilOrderThreeMatrix

/-- `R_τ` over `K`. -/
private def pencilOddK : Matrix (Fin 5) (Fin 5) K := (Int.castRingHom K).mapMatrix pencilOddMatrix

/-- `R_τ⁻¹` over `K`. -/
private def pencilOddInverseK : Matrix (Fin 5) (Fin 5) K :=
  (Int.castRingHom K).mapMatrix pencilOddMatrixInverse

private theorem pencilGeneratorMatrices_relations :
    pencilInvolutionMatrix * pencilInvolutionMatrix = 1 ∧ pencilOrderThreeMatrix ^ 3 = 1 ∧
      (pencilInvolutionMatrix * pencilOrderThreeMatrix) ^ 5 = 1 ∧
      pencilOddMatrix * pencilOddMatrixInverse = 1 ∧ pencilInvolutionMatrix 0 1 = -1 ∧
      pencilOrderThreeMatrix 0 1 = 1 := by
  decide +kernel

private theorem pencilInvolutionK_sq : (pencilInvolutionK : Matrix (Fin 5) (Fin 5) K) * pencilInvolutionK = 1 := by
  rw [pencilInvolutionK, ← map_mul, pencilGeneratorMatrices_relations.1, map_one]

private theorem pencilOrderThreeK_cube : (pencilOrderThreeK : Matrix (Fin 5) (Fin 5) K) ^ 3 = 1 := by
  rw [pencilOrderThreeK, ← map_pow, pencilGeneratorMatrices_relations.2.1, map_one]

private theorem pencilGeneratorsK_product_fifth :
    ((pencilInvolutionK : Matrix (Fin 5) (Fin 5) K) * pencilOrderThreeK) ^ 5 = 1 := by
  rw [pencilInvolutionK, pencilOrderThreeK, ← map_mul, ← map_pow,
    pencilGeneratorMatrices_relations.2.2.1, map_one]

private theorem pencilOddK_mul_inverse : (pencilOddK : Matrix (Fin 5) (Fin 5) K) * pencilOddInverseK = 1 := by
  rw [pencilOddK, pencilOddInverseK, ← map_mul, pencilGeneratorMatrices_relations.2.2.2.1, map_one]

private theorem pencilInvolutionK_ne_smul_one (c : K) : (pencilInvolutionK : Matrix (Fin 5) (Fin 5) K) ≠ c • 1 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp only [pencilInvolutionK, RingHom.mapMatrix_apply, Matrix.map_apply,
    pencilGeneratorMatrices_relations.2.2.2.2.1, Matrix.smul_apply, Matrix.one_apply_ne
      (show (0 : Fin 5) ≠ 1 by decide), smul_zero] at this
  simp at this

private theorem pencilOrderThreeK_ne_smul_one (c : K) :
    (pencilOrderThreeK : Matrix (Fin 5) (Fin 5) K) ≠ c • 1 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp only [pencilOrderThreeK, RingHom.mapMatrix_apply, Matrix.map_apply,
    pencilGeneratorMatrices_relations.2.2.2.2.2, Matrix.smul_apply, Matrix.one_apply_ne
      (show (0 : Fin 5) ≠ 1 by decide), smul_zero] at this
  simp at this

private theorem mobiusLabel_involution :
    ∀ i, mobiusLabel (0 : ZMod 5) 1 4 0 i = ![1, 0, 5, 3, 4, 2] i := by decide

private theorem mobiusLabel_orderThree :
    ∀ i, mobiusLabel (0 : ZMod 5) 1 4 1 i = ![1, 2, 0, 5, 3, 4] i := by decide

private theorem mobiusLabel_odd :
    ∀ i, mobiusLabel (2 : ZMod 5) 0 0 1 i = ![0, 1, 3, 5, 2, 4] i := by decide

private theorem sumZeroLift_pencilInvolutionK (y : Fin 5 → K) :
    sumZeroLift (pencilInvolutionK *ᵥ y) = sumZeroLift y ∘ mobiusLabel 0 1 4 0 := by
  funext i
  rw [Function.comp_apply, mobiusLabel_involution]
  fin_cases i <;>
    simp [sumZeroLift, pencilInvolutionK, pencilInvolutionMatrix, mulVec, dotProduct,
      Fin.sum_univ_five] <;> ring

private theorem sumZeroLift_pencilOrderThreeK (y : Fin 5 → K) :
    sumZeroLift (pencilOrderThreeK *ᵥ y) = sumZeroLift y ∘ mobiusLabel 0 1 4 1 := by
  funext i
  rw [Function.comp_apply, mobiusLabel_orderThree]
  fin_cases i <;>
    simp [sumZeroLift, pencilOrderThreeK, pencilOrderThreeMatrix, mulVec, dotProduct,
      Fin.sum_univ_five] <;> ring

private theorem sumZeroLift_pencilOddK (y : Fin 5 → K) :
    sumZeroLift (pencilOddK *ᵥ y) = sumZeroLift y ∘ mobiusLabel 2 0 0 1 := by
  funext i
  rw [Function.comp_apply, mobiusLabel_odd]
  fin_cases i <;>
    simp [sumZeroLift, pencilOddK, pencilOddMatrix, mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private theorem powerSumCubic_comp_table (x : Fin 6 → K) (f : Fin 6 → Fin 6)
    (hf : Function.Bijective f) : powerSumCubic (x ∘ f) = powerSumCubic x := by
  simp only [powerSumCubic, Function.comp_apply]
  exact Equiv.sum_comp (Equiv.ofBijective f hf) (fun ω => x ω ^ 3)

private theorem pencilCubic_pencilInvolutionK (t : K) (y : Fin 5 → K) :
    pencilCubic t (sumZeroLift (pencilInvolutionK *ᵥ y)) = pencilCubic t (sumZeroLift y) := by
  rw [sumZeroLift_pencilInvolutionK, pencilCubic, pencilCubic,
    paleyTriangleCubic_comp_mobius 0 1 4 0 (by decide),
    powerSumCubic_comp_table _ _ (by
      have : (mobiusLabel (0 : ZMod 5) 1 4 0) = ![1, 0, 5, 3, 4, 2] := funext mobiusLabel_involution
      rw [this]; decide)]
  have : quadraticCharFive ((0 : ZMod 5) * 0 - 1 * 4) = 1 := by decide
  rw [this]; push_cast; ring

private theorem pencilCubic_pencilOrderThreeK (t : K) (y : Fin 5 → K) :
    pencilCubic t (sumZeroLift (pencilOrderThreeK *ᵥ y)) = pencilCubic t (sumZeroLift y) := by
  rw [sumZeroLift_pencilOrderThreeK, pencilCubic, pencilCubic,
    paleyTriangleCubic_comp_mobius 0 1 4 1 (by decide),
    powerSumCubic_comp_table _ _ (by
      have : (mobiusLabel (0 : ZMod 5) 1 4 1) = ![1, 2, 0, 5, 3, 4] := funext mobiusLabel_orderThree
      rw [this]; decide)]
  have : quadraticCharFive ((0 : ZMod 5) * 1 - 1 * 4) = 1 := by decide
  rw [this]; push_cast; ring

private theorem pencilCubic_pencilOddK (t : K) (y : Fin 5 → K) :
    pencilCubic t (sumZeroLift (pencilOddK *ᵥ y)) = pencilCubic (-t) (sumZeroLift y) := by
  rw [sumZeroLift_pencilOddK, pencilCubic, pencilCubic,
    paleyTriangleCubic_comp_mobius 2 0 0 1 (by decide),
    powerSumCubic_comp_table _ _ (by
      have : (mobiusLabel (2 : ZMod 5) 0 0 1) = ![0, 1, 3, 5, 2, 4] := funext mobiusLabel_odd
      rw [this]; decide)]
  have : quadraticCharFive ((2 : ZMod 5) * 1 - 0 * 0) = -1 := by decide
  rw [this]; push_cast; ring

end Pencil

/-! ### Model matrices, the conjugate root `ζ⁻¹ = ζ¹⁰` and the reference intertwiners -/

section References

variable {K : Type*} [Field K]

private theorem modelMatrixEleven_mul (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (X Y : Fin 5 → Fin 5 → CyclotomicElevenInt) :
    modelMatrixEleven ζ (modelMul5 X Y) = modelMatrixEleven ζ X * modelMatrixEleven ζ Y := by
  ext i j
  exact lift_matrix_product ζ hζ X Y i j

private theorem modelMatrixEleven_smul (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (c : CyclotomicElevenInt) (X : Fin 5 → Fin 5 → CyclotomicElevenInt) :
    modelMatrixEleven ζ (modelSmul5 c X) = lift ζ c • modelMatrixEleven ζ X := by
  ext i j
  simp [modelMatrixEleven, modelSmul5, lift_mul ζ hζ]

private theorem modelMatrixEleven_ofInt (ζ : K) (M : Matrix (Fin 5) (Fin 5) ℤ) :
    modelMatrixEleven ζ (modelOfInt5 M) = (Int.castRingHom K).mapMatrix M := by
  ext i j
  simp [modelMatrixEleven, modelOfInt5, lift_ofInt]

/-- `ζ¹⁰ = ζ⁻¹` is again a root of the eleventh cyclotomic polynomial. -/
private theorem cyclotomic_pow_ten (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    (ζ ^ 10) ^ 10 + (ζ ^ 10) ^ 9 + (ζ ^ 10) ^ 8 + (ζ ^ 10) ^ 7 + (ζ ^ 10) ^ 6 + (ζ ^ 10) ^ 5 +
      (ζ ^ 10) ^ 4 + (ζ ^ 10) ^ 3 + (ζ ^ 10) ^ 2 + ζ ^ 10 + 1 = 0 := by
  linear_combination (1 + (ζ - 1) * (ζ ^ 9 * (1) + ζ ^ 8 * (1 + ζ ^ 11) + ζ ^ 7 * (1 + ζ ^ 11 + ζ ^ 22) + ζ ^ 6 * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33) + ζ ^ 5 * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44) + ζ ^ 4 * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44 + ζ ^ 55) + ζ ^ 3 * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44 + ζ ^ 55 + ζ ^ 66) + ζ ^ 2 * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44 + ζ ^ 55 + ζ ^ 66 + ζ ^ 77) + ζ ^ 1 * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44 + ζ ^ 55 + ζ ^ 66 + ζ ^ 77 + ζ ^ 88))) * hζ

/-- Evaluation at `ζ¹⁰` is evaluation at `ζ` after the Galois conjugation
`modelGaloisInverse`. -/
private theorem lift_pow_ten (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (a : CyclotomicElevenInt) : lift (ζ ^ 10) a = lift ζ (modelGaloisInverse a) := by
  simp only [lift, modelGaloisInverse]
  push_cast
  linear_combination ((a.c1 : K) + (a.c2 : K) * (ζ ^ 9 * (ζ - 1) * (1)) + (a.c3 : K) * (ζ ^ 8 * (ζ - 1) * (1 + ζ ^ 11)) + (a.c4 : K) * (ζ ^ 7 * (ζ - 1) * (1 + ζ ^ 11 + ζ ^ 22)) + (a.c5 : K) * (ζ ^ 6 * (ζ - 1) * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33)) + (a.c6 : K) * (ζ ^ 5 * (ζ - 1) * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44)) + (a.c7 : K) * (ζ ^ 4 * (ζ - 1) * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44 + ζ ^ 55)) + (a.c8 : K) * (ζ ^ 3 * (ζ - 1) * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44 + ζ ^ 55 + ζ ^ 66)) + (a.c9 : K) * (ζ ^ 2 * (ζ - 1) * (1 + ζ ^ 11 + ζ ^ 22 + ζ ^ 33 + ζ ^ 44 + ζ ^ 55 + ζ ^ 66 + ζ ^ 77))) * hζ

private theorem lift_zero_sub (ζ : K) (a : CyclotomicElevenInt) : lift ζ (sub (ofInt 0) a) = -lift ζ a := by
  rw [lift_sub, lift_ofInt]; simp

end References

/-! ### The four reference pairs -/

section Main

variable {K : Type*} [Field K]

/-- An invertible `Q` (from the coordinates of `H` to the Weil coordinates) with
`T(A) Q = Q R_s`, `T(B) Q = Q R_t` and `Weil(Q y) = κ (s + t c)(y)`, `κ ≠ 0`. -/
private def IsWeilReference (ζ : K) (A B : Fin 660) (Q : Matrix (Fin 5) (Fin 5) K) (κ t : K) : Prop :=
  IsUnit Q ∧ weilMatrix ζ A * Q = Q * pencilInvolutionK ∧
    weilMatrix ζ B * Q = Q * pencilOrderThreeK ∧ κ ≠ 0 ∧
    ∀ y, kleinWeilCubic (Q *ᵥ y) = κ * pencilCubic t (sumZeroLift y)

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h11 : (11 : K) ≠ 0) (h23 : (23 : K) ≠ 0)

include h2 h3 h11 h23 in
private theorem isWeilReference_zero_one (ρ : K)
    (hρ : ρ ^ 10 + ρ ^ 9 + ρ ^ 8 + ρ ^ 7 + ρ ^ 6 + ρ ^ 5 + ρ ^ 4 + ρ ^ 3 + ρ ^ 2 + ρ + 1 = 0) :
    IsWeilReference ρ (weilReferenceFirst 0) (weilReferenceSecond 0) (kleinIntertwiner ρ)
        (kleinScale ρ / 3) ((4 - gaussSumEleven ρ) / 9) ∧
      IsWeilReference ρ (weilReferenceFirst 1) (weilReferenceSecond 1)
        (kleinIntertwiner ρ * pencilOddK) (kleinScale ρ / 3) (-((4 - gaussSumEleven ρ) / 9)) := by
  obtain ⟨-, -, hPN, h1518, hκ, hcubic⟩ := kleinMember_isomorphism h2 h3 h11 h23 ρ hρ
  have hg := gaussSumEleven_ne_zero ρ hρ h11
  have hP : IsUnit (kleinIntertwiner ρ) := isUnit_of_matrix_product _ ((1518 : K)⁻¹ • kleinIntertwinerInverse ρ)
    (by rw [Matrix.mul_smul, hPN, smul_smul, inv_mul_cancel₀ h1518, one_smul])
  have hτ : IsUnit (pencilOddK : Matrix (Fin 5) (Fin 5) K) :=
    isUnit_of_matrix_product _ _ pencilOddK_mul_inverse
  have hPmodel : kleinIntertwiner ρ = modelMatrixEleven ρ kleinIntertwinerModel := rfl
  have hint : ∀ (X : Fin 660) (Q : Fin 5 → Fin 5 → CyclotomicElevenInt)
      (R : Matrix (Fin 5) (Fin 5) ℤ),
      modelMul5 (weilModel X) Q = modelSmul5 gaussSumModel (modelMul5 Q (modelOfInt5 R)) →
      weilMatrix ρ X * modelMatrixEleven ρ Q =
        modelMatrixEleven ρ Q * (Int.castRingHom K).mapMatrix R := by
    intro X Q R h
    have h' := congrArg (modelMatrixEleven ρ) h
    rw [modelMatrixEleven_mul ρ hρ, modelMatrixEleven_smul ρ hρ, modelMatrixEleven_mul ρ hρ,
      modelMatrixEleven_ofInt] at h'
    rw [weilMatrix, Matrix.smul_mul, h', smul_smul]
    simp [gaussSumEleven, inv_mul_cancel₀ (show lift ρ gaussSumModel ≠ 0 from hg)]
  obtain ⟨i0, i1, i2, i3⟩ := weilReference_intertwining
  have hW : ∀ y, kleinWeilCubic (kleinIntertwiner ρ *ᵥ y) =
      kleinScale ρ / 3 * pencilCubic ((4 - gaussSumEleven ρ) / 9) (sumZeroLift y) := by
    intro y
    have := hcubic y
    rw [kleinCubicForm_kleinRelabel] at this
    field_simp
    linear_combination this
  refine ⟨⟨hP, ?_, ?_, div_ne_zero hκ h3, hW⟩, ⟨hP.mul hτ, ?_, ?_, div_ne_zero hκ h3, fun y => ?_⟩⟩
  · rw [hPmodel]; exact hint _ _ _ i0
  · rw [hPmodel]; exact hint _ _ _ i1
  · have := hint _ _ _ i2
    rwa [modelMatrixEleven_mul ρ hρ, modelMatrixEleven_ofInt, ← hPmodel] at this
  · have := hint _ _ _ i3
    rwa [modelMatrixEleven_mul ρ hρ, modelMatrixEleven_ofInt, ← hPmodel] at this
  · rw [← Matrix.mulVec_mulVec, hW, pencilCubic_pencilOddK]

/-- At `ζ¹⁰` the Weil matrices of the reference pairs `0`, `1` are those of the pairs `2`,
`3` at `ζ`. -/
private theorem weilMatrix_pow_ten (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    {i j : Fin 660}
    (hij : (fun a b => modelGaloisInverse (weilModel i a b)) =
      fun a b => sub (ofInt 0) (weilModel j a b)) :
    weilMatrix (ζ ^ 10) i = weilMatrix ζ j := by
  have hg : gaussSumEleven (ζ ^ 10) = -gaussSumEleven ζ := by
    rw [gaussSumEleven, lift_pow_ten ζ hζ, weilReference_galois.1, lift_zero_sub, gaussSumEleven]
  have hM : modelMatrixEleven (ζ ^ 10) (weilModel i) = -modelMatrixEleven ζ (weilModel j) := by
    ext a b
    have hentry : modelGaloisInverse (weilModel i a b) = sub (ofInt 0) (weilModel j a b) :=
      congrFun (congrFun hij a) b
    change lift (ζ ^ 10) (weilModel i a b) = -(lift ζ (weilModel j a b))
    rw [lift_pow_ten ζ hζ, hentry, lift_zero_sub]
  rw [weilMatrix, weilMatrix, hg, hM, inv_neg, neg_smul_neg]

include h2 h3 h11 h23 in
/-- The four reference pairs, with their parameters `t`. -/
private theorem isWeilReference_all (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    IsWeilReference ζ (weilReferenceFirst 0) (weilReferenceSecond 0) (kleinIntertwiner ζ)
        (kleinScale ζ / 3) ((4 - gaussSumEleven ζ) / 9) ∧
      IsWeilReference ζ (weilReferenceFirst 1) (weilReferenceSecond 1)
        (kleinIntertwiner ζ * pencilOddK) (kleinScale ζ / 3) (-((4 - gaussSumEleven ζ) / 9)) ∧
      IsWeilReference ζ (weilReferenceFirst 2) (weilReferenceSecond 2)
        (kleinIntertwiner (ζ ^ 10)) (kleinScale (ζ ^ 10) / 3) ((4 + gaussSumEleven ζ) / 9) ∧
      IsWeilReference ζ (weilReferenceFirst 3) (weilReferenceSecond 3)
        (kleinIntertwiner (ζ ^ 10) * pencilOddK) (kleinScale (ζ ^ 10) / 3)
        (-((4 + gaussSumEleven ζ) / 9)) := by
  obtain ⟨r0, r1⟩ := isWeilReference_zero_one h2 h3 h11 h23 ζ hζ
  obtain ⟨r2, r3⟩ := isWeilReference_zero_one h2 h3 h11 h23 (ζ ^ 10) (cyclotomic_pow_ten ζ hζ)
  obtain ⟨-, g0, g1, g2, g3⟩ := weilReference_galois
  have hg : gaussSumEleven (ζ ^ 10) = -gaussSumEleven ζ := by
    rw [gaussSumEleven, lift_pow_ten ζ hζ, weilReference_galois.1, lift_zero_sub, gaussSumEleven]
  rw [hg, sub_neg_eq_add] at r2 r3
  unfold IsWeilReference at r2 r3
  rw [weilMatrix_pow_ten ζ hζ g0, weilMatrix_pow_ten ζ hζ g1] at r2
  rw [weilMatrix_pow_ten ζ hζ g2, weilMatrix_pow_ten ζ hζ g3] at r3
  exact ⟨r0, r1, r2, r3⟩

/-! ### Semi-commutation and the scalar character -/

private theorem semiconj_pow {C X : Matrix (Fin 5) (Fin 5) K} {c : K} (h : C * X = c • (X * C)) (n : ℕ) :
    C * X ^ n = c ^ n • (X ^ n * C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc, pow_succ]

private theorem semiconj_mul {C X Y : Matrix (Fin 5) (Fin 5) K} {c d : K} (hX : C * X = c • (X * C))
    (hY : C * Y = d • (Y * C)) : C * (X * Y) = (c * d) • (X * Y * C) := by
  rw [← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.mul_assoc, hY, Matrix.mul_smul, smul_smul,
    ← Matrix.mul_assoc]

private theorem eq_one_of_smul_eq {C : Matrix (Fin 5) (Fin 5) K} (hC : IsUnit C) {a : K} (h : C = a • C) :
    a = 1 := by
  have hC0 : C ≠ 0 := fun h0 => by
    rw [h0] at hC
    exact not_isUnit_zero hC
  have : (a - 1) • C = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
  rcases smul_eq_zero.1 this with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 hC0

/-- If `C` normalizes `R_s` and `R_t` up to scalars, the scalars are `1`: they form a
character of the icosahedral group, which is perfect. -/
private theorem semiconj_scalars_eq_one {C : Matrix (Fin 5) (Fin 5) K} (hC : IsUnit C) {c d : K}
    (hs : C * pencilInvolutionK = c • (pencilInvolutionK * C))
    (ht : C * pencilOrderThreeK = d • (pencilOrderThreeK * C)) : c = 1 ∧ d = 1 := by
  have hc2 : c ^ 2 = 1 := by
    have := semiconj_pow hs 2
    rw [sq, pencilInvolutionK_sq, Matrix.mul_one, Matrix.one_mul] at this
    exact eq_one_of_smul_eq hC this
  have hd3 : d ^ 3 = 1 := by
    have := semiconj_pow ht 3
    rw [pencilOrderThreeK_cube, Matrix.mul_one, Matrix.one_mul] at this
    exact eq_one_of_smul_eq hC this
  have hcd5 : (c * d) ^ 5 = 1 := by
    have := semiconj_pow (semiconj_mul hs ht) 5
    rw [pencilGeneratorsK_product_fifth, Matrix.mul_one, Matrix.one_mul] at this
    exact eq_one_of_smul_eq hC this
  have hcd : c * d = 1 := by
    have h6 : (c * d) ^ 6 = 1 := by
      rw [mul_pow, show c ^ 6 = (c ^ 2) ^ 3 by ring, show d ^ 6 = (d ^ 3) ^ 2 by ring, hc2, hd3]
      ring
    linear_combination h6 - (c * d) * hcd5
  have hdc : d = c := by linear_combination c * hcd - d * hc2
  have hc : c = 1 := by
    have : c ^ 3 = 1 := by rw [← hdc]; exact hd3
    linear_combination this - c * hc2
  exact ⟨hc, hdc.trans hc⟩

/-! ### Separating `t` -/

private theorem pencilCubic_point_a (t : K) :
    pencilCubic t (sumZeroLift ![-1, 1, -1, 0, 0]) = -4 * t := by
  simp [pencilCubic, powerSumCubic, paleyTriangleCubic, sumZeroLift, Fin.sum_univ_six,
    triangleSign, paleyMatrix]
  ring

private theorem pencilCubic_point_b (t : K) :
    pencilCubic t (sumZeroLift ![-1, -1, 0, 0, 0]) = 6 + 2 * t := by
  simp [pencilCubic, powerSumCubic, paleyTriangleCubic, sumZeroLift, Fin.sum_univ_six,
    triangleSign, paleyMatrix]
  ring

include h2 h3 in
private theorem eq_of_pencilCubic_proportional {κ μ t t' : K} (hκ : κ ≠ 0)
    (h : ∀ y, κ * pencilCubic t (sumZeroLift y) = μ * pencilCubic t' (sumZeroLift y)) : t = t' := by
  have ha := h ![-1, 1, -1, 0, 0]
  have hb := h ![-1, -1, 0, 0, 0]
  rw [pencilCubic_point_a, pencilCubic_point_a] at ha
  rw [pencilCubic_point_b, pencilCubic_point_b] at hb
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hkt : κ * t = μ * t' := by
    apply mul_left_cancel₀ h4
    linear_combination -ha
  have hkl : κ = μ := by
    apply mul_left_cancel₀ h6
    linear_combination hb - 2 * hkt
  rw [← hkl] at hkt
  exact mul_left_cancel₀ hκ hkt

end Main

/-! ### The theorem -/

section Theorem

variable {K : Type*} [Field K]

/-- The member `X_t` is projectively equivalent to Klein's cubic: some invertible linear map
`A` from the coordinates `y` of `H` to `K⁵` carries Klein's cubic to a non-zero multiple of
`s + t c`. -/
def IsProjectivelyKlein (t : K) : Prop :=
  ∃ A : Matrix (Fin 5) (Fin 5) K, IsUnit A ∧ ∃ κ : K, κ ≠ 0 ∧
    ∀ y, kleinCubicForm (A *ᵥ y) = κ * pencilCubic t (sumZeroLift y)

variable (ζ : K)
  (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h11 : (11 : K) ≠ 0) (h23 : (23 : K) ≠ 0)

private theorem isProjectivelyKlein_of_isWeilReference {A B : Fin 660} {Q : Matrix (Fin 5) (Fin 5) K}
    {κ t : K} (h : IsWeilReference ζ A B Q κ t) : IsProjectivelyKlein t := by
  obtain ⟨hQ, -, -, hκ, hcubic⟩ := h
  refine ⟨kleinRelabelMatrix * Q, (isUnit_of_matrix_product _ _ kleinRelabelMatrix_mul_inverse).mul hQ,
    κ, hκ, fun y => ?_⟩
  rw [← Matrix.mulVec_mulVec, kleinCubicForm_kleinRelabelMatrix, hcubic]

include hζ h2 h3 h11 h23 in
/-- If `(9t - 4)² = -11` or `(9t + 4)² = -11`, then `X_t` is projectively equivalent to
Klein's cubic. -/
theorem isProjectivelyKlein_of_sq (t : K) (ht : (9 * t - 4) ^ 2 = -11 ∨ (9 * t + 4) ^ 2 = -11) :
    IsProjectivelyKlein t := by
  obtain ⟨r0, r1, r2, r3⟩ := isWeilReference_all h2 h3 h11 h23 ζ hζ
  have hg := gaussSumEleven_sq ζ hζ
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  rcases ht with ht | ht
  · have : (9 * t - 4 + gaussSumEleven ζ) * (9 * t - 4 - gaussSumEleven ζ) = 0 := by
      linear_combination ht - hg
    rcases mul_eq_zero.1 this with h | h
    · have : t = (4 - gaussSumEleven ζ) / 9 := by field_simp; linear_combination h
      rw [this]; exact isProjectivelyKlein_of_isWeilReference ζ r0
    · have : t = (4 + gaussSumEleven ζ) / 9 := by field_simp; linear_combination h
      rw [this]; exact isProjectivelyKlein_of_isWeilReference ζ r2
  · have : (9 * t + 4 - gaussSumEleven ζ) * (9 * t + 4 + gaussSumEleven ζ) = 0 := by
      linear_combination ht - hg
    rcases mul_eq_zero.1 this with h | h
    · have : t = -((4 - gaussSumEleven ζ) / 9) := by field_simp; linear_combination h
      rw [this]; exact isProjectivelyKlein_of_isWeilReference ζ r1
    · have : t = -((4 + gaussSumEleven ζ) / 9) := by field_simp; linear_combination h
      rw [this]; exact isProjectivelyKlein_of_isWeilReference ζ r3

private theorem weilRepresentation_eq_of_eqUpToSign {M N : SpecialLinearGroup (Fin 2) (ZMod 11)}
    (h : EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) N) :
    weilRepresentation ζ hζ h11 M = weilRepresentation ζ hζ h11 N := by
  rw [weilRepresentation_apply, weilRepresentation_apply,
    pslElevenIndex_eq (h.trans (pslElevenIndex_spec N))]

private theorem weilRepresentation_pslElevenSL (i : Fin 660) :
    weilRepresentation ζ hζ h11 (pslElevenSL i) = weilMatrix ζ i := by
  rw [weilRepresentation_apply, pslElevenIndex_eq (Or.inl rfl)]

private theorem conj_pow_matrix {P Pi X : Matrix (Fin 5) (Fin 5) K} (h : Pi * P = 1) (n : ℕ) :
    (P * X * Pi) ^ n = P * X ^ n * Pi := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    exact (mul_eq_one_comm.1 h).symm
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pi P, h, Matrix.one_mul]

set_option maxHeartbeats 2400000 in
include hζ h2 h3 h11 in
/-- Under Adler's bound, a member projectively equivalent to Klein's cubic has
`(9t - 4)² = -11` or `(9t + 4)² = -11`. -/
theorem sq_of_isProjectivelyKlein (h23 : (23 : K) ≠ 0) (hAdler : AdlerBound K) (t : K)
    (hK : IsProjectivelyKlein t) : (9 * t - 4) ^ 2 = -11 ∨ (9 * t + 4) ^ 2 = -11 := by
  obtain ⟨A, hA, κ, hκ, h⟩ := hK
  -- Weil coordinates
  set AW := kleinRelabelMatrixInverse * A with hAWdef
  have hAWunit : IsUnit AW := (isUnit_of_matrix_product _ _ kleinRelabelMatrixInverse_mul).mul hA
  have hW : ∀ y, kleinWeilCubic (AW *ᵥ y) = κ * pencilCubic t (sumZeroLift y) := by
    intro y
    rw [← kleinCubicForm_kleinRelabelMatrix, Matrix.mulVec_mulVec, hAWdef, ← Matrix.mul_assoc,
      kleinRelabelMatrix_mul_inverse, Matrix.one_mul, h]
  have hdet : IsUnit AW.det := (Matrix.isUnit_iff_isUnit_det AW).1 hAWunit
  set AWi := AW⁻¹
  have hAWi : AW * AWi = 1 := Matrix.mul_nonsing_inv AW hdet
  have hAWi' : AWi * AW = 1 := Matrix.nonsing_inv_mul AW hdet
  -- the conjugated generators are automorphisms of the Weil cubic
  have hconj : ∀ R : Matrix (Fin 5) (Fin 5) K,
      (∀ y, pencilCubic t (sumZeroLift (R *ᵥ y)) = pencilCubic t (sumZeroLift y)) →
      ∀ x, kleinWeilCubic ((AW * R * AWi) *ᵥ x) = 1 * kleinWeilCubic x := by
    intro R hR x
    rw [one_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW, hR, ← hW,
      Matrix.mulVec_mulVec, hAWi, Matrix.one_mulVec]
  have hunit : ∀ R : Matrix (Fin 5) (Fin 5) K, IsUnit R → IsUnit (AW * R * AWi) := fun R hR =>
    (hAWunit.mul hR).mul (isUnit_of_matrix_product _ _ hAWi')
  have hRs : IsUnit (pencilInvolutionK : Matrix (Fin 5) (Fin 5) K) :=
    isUnit_of_matrix_product _ _ pencilInvolutionK_sq
  have hRt : IsUnit (pencilOrderThreeK : Matrix (Fin 5) (Fin 5) K) :=
    isUnit_of_matrix_product _ (pencilOrderThreeK ^ 2) (by rw [← pow_succ', pencilOrderThreeK_cube])
  set BS := AW * pencilInvolutionK * AWi with hBSdef
  set BT := AW * pencilOrderThreeK * AWi with hBTdef
  obtain ⟨MS, cS, hcS, hBS⟩ := exists_weil_of_weilCubic_automorphism ζ hζ h2 h3 h11 hAdler BS
    (hunit _ hRs) 1 one_ne_zero (hconj _ (pencilCubic_pencilInvolutionK t))
  obtain ⟨MT, cT, hcT, hBT⟩ := exists_weil_of_weilCubic_automorphism ζ hζ h2 h3 h11 hAdler BT
    (hunit _ hRt) 1 one_ne_zero (hconj _ (pencilCubic_pencilOrderThreeK t))
  set T := weilRepresentation ζ hζ h11
  have hTS : T MS = cS⁻¹ • BS := by rw [hBS, smul_smul, inv_mul_cancel₀ hcS, one_smul]
  have hTT : T MT = cT⁻¹ • BT := by rw [hBT, smul_smul, inv_mul_cancel₀ hcT, one_smul]
  -- the relations in PSL₂(F₁₁)
  have hBSpow : ∀ n, BS ^ n = AW * pencilInvolutionK ^ n * AWi := conj_pow_matrix hAWi'
  have hBTpow : ∀ n, BT ^ n = AW * pencilOrderThreeK ^ n * AWi := conj_pow_matrix hAWi'
  have hBSBT : BS * BT = AW * (pencilInvolutionK * pencilOrderThreeK) * AWi := by
    simp only [hBSdef, hBTdef, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc AWi AW, hAWi', Matrix.one_mul]
  have hM2 : EqUpToSign ((MS * MS : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) 1 := by
    refine weilRepresentation_eq_smul_one ζ hζ h11 (MS * MS) (cS⁻¹ ^ 2) ?_
    change T (MS * MS) = _
    rw [← sq MS, map_pow, hTS, smul_pow, hBSpow,
      sq (pencilInvolutionK : Matrix (Fin 5) (Fin 5) K), pencilInvolutionK_sq,
      Matrix.mul_one, hAWi]
  have hN3 : EqUpToSign ((MT ^ 3 : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) 1 := by
    refine weilRepresentation_eq_smul_one ζ hζ h11 (MT ^ 3) (cT⁻¹ ^ 3) ?_
    change T (MT ^ 3) = _
    rw [map_pow, hTT, smul_pow, hBTpow, pencilOrderThreeK_cube, Matrix.mul_one, hAWi]
  have hMN : EqUpToSign (((MS * MT) ^ 5 : SpecialLinearGroup (Fin 2) (ZMod 11)) :
      Matrix (Fin 2) (Fin 2) (ZMod 11)) 1 := by
    refine weilRepresentation_eq_smul_one ζ hζ h11 ((MS * MT) ^ 5) ((cS⁻¹ * cT⁻¹) ^ 5) ?_
    change T ((MS * MT) ^ 5) = _
    rw [map_pow, map_mul, hTS, hTT, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hBSBT, smul_pow, conj_pow_matrix hAWi',
      pencilGeneratorsK_product_fifth, Matrix.mul_one, hAWi]
  have hnot : ∀ (M : SpecialLinearGroup (Fin 2) (ZMod 11)) (c : K) (B R : Matrix (Fin 5) (Fin 5) K),
      B = AW * R * AWi → B = c • T M → (∀ c' : K, R ≠ c' • 1) →
      ¬ EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) 1 := by
    intro M c B R hB hBM hR hM
    apply hR c
    have hT1 : T M = 1 := by
      exact (weilRepresentation_eq_of_eqUpToSign ζ hζ h11 (M := M) (N := 1)
        (by rw [SpecialLinearGroup.coe_one]; exact hM)).trans (map_one T)
    rw [hT1] at hBM
    have : R = AWi * B * AW := by
      rw [hB]; simp only [Matrix.mul_assoc]; rw [hAWi', Matrix.mul_one, ← Matrix.mul_assoc, hAWi',
        Matrix.one_mul]
    rw [this, hBM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAWi']
  have hM1 := hnot MS cS BS pencilInvolutionK hBSdef hBS pencilInvolutionK_ne_smul_one
  have hN1 := hnot MT cT BT pencilOrderThreeK hBTdef hBT pencilOrderThreeK_ne_smul_one
  -- the classification
  obtain ⟨k, r, hkS, hkT⟩ := pslEleven_pair_classification MS MT hM2 hM1 hN3 hN1 hMN
  set D := T k
  set Di := T k⁻¹
  have hDDi : D * Di = 1 := by unfold D Di; rw [← map_mul, mul_inv_cancel, map_one]
  have hDiD : Di * D = 1 := by unfold D Di; rw [← map_mul, inv_mul_cancel, map_one]
  have hkS' : D * T MS * Di = weilMatrix ζ (weilReferenceFirst r) := by
    unfold D Di
    rw [← map_mul, ← map_mul, ← weilRepresentation_pslElevenSL ζ hζ h11]
    exact weilRepresentation_eq_of_eqUpToSign ζ hζ h11 (M := k * MS * k⁻¹)
      (N := pslElevenSL (weilReferenceFirst r)) hkS
  have hkT' : D * T MT * Di = weilMatrix ζ (weilReferenceSecond r) := by
    unfold D Di
    rw [← map_mul, ← map_mul, ← weilRepresentation_pslElevenSL ζ hζ h11]
    exact weilRepresentation_eq_of_eqUpToSign ζ hζ h11 (M := k * MT * k⁻¹)
      (N := pslElevenSL (weilReferenceSecond r)) hkT
  set A1 := D * AW
  have hsemi : ∀ (B R : Matrix (Fin 5) (Fin 5) K) (c : K) (M : SpecialLinearGroup (Fin 2) (ZMod 11)),
      B = AW * R * AWi → B = c • T M → A1 * R = c • ((D * T M * Di) * A1) := by
    intro B R c M hB hBM
    have hBAW : B * AW = AW * R := by
      rw [hB]; simp only [Matrix.mul_assoc]; rw [hAWi', Matrix.mul_one]
    calc A1 * R = D * (B * AW) := by rw [hBAW]; simp only [A1, Matrix.mul_assoc]
      _ = c • ((D * T M * Di) * A1) := by
        rw [hBM]
        simp only [A1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Di D, hDiD, Matrix.one_mul]
  have hA1S := hsemi BS pencilInvolutionK cS MS hBSdef hBS
  have hA1T := hsemi BT pencilOrderThreeK cT MT hBTdef hBT
  rw [hkS'] at hA1S
  rw [hkT'] at hA1T
  have hA1W : ∀ y, kleinWeilCubic (A1 *ᵥ y) = κ * pencilCubic t (sumZeroLift y) := by
    intro y
    change kleinWeilCubic ((weilRepresentation ζ hζ h11 k * AW) *ᵥ y) = _
    rw [← Matrix.mulVec_mulVec, kleinWeilCubic_weilRepresentation ζ hζ h2 h3 h11, hW]
  have hA1unit : IsUnit A1 := (isUnit_of_matrix_product _ _ hDDi).mul hAWunit
  -- the reference pair
  obtain ⟨r0, r1, r2, r3⟩ := isWeilReference_all h2 h3 h11 h23 ζ hζ
  have href : ∃ (Q : Matrix (Fin 5) (Fin 5) K) (κr tr : K),
      IsWeilReference ζ (weilReferenceFirst r) (weilReferenceSecond r) Q κr tr ∧
      ((9 * tr - 4) ^ 2 = -11 ∨ (9 * tr + 4) ^ 2 = -11) := by
    have hg := gaussSumEleven_sq ζ hζ
    have h9 : (9 : K) ≠ 0 := by
      rw [show (9 : K) = 3 * 3 by norm_num]
      exact mul_ne_zero h3 h3
    have hdiv (x : K) : (9 : K) * (x / 9) = x := mul_div_cancel₀ x h9
    fin_cases r
    · exact ⟨_, _, _, r0, Or.inl (by rw [hdiv]; linear_combination hg)⟩
    · exact ⟨_, _, _, r1, Or.inr (by rw [mul_neg, hdiv]; linear_combination hg)⟩
    · exact ⟨_, _, _, r2, Or.inl (by rw [hdiv]; linear_combination hg)⟩
    · exact ⟨_, _, _, r3, Or.inr (by rw [mul_neg, hdiv]; linear_combination hg)⟩
  obtain ⟨Q, κr, tr, ⟨hQ, hQS, hQT, hκr, hQW⟩, htr⟩ := href
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  set Qi := Q⁻¹
  have hQQi : Q * Qi = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hQiQ : Qi * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  set C := Qi * A1
  have hCunit : IsUnit C := (isUnit_of_matrix_product _ _ hQiQ).mul hA1unit
  have hQi : ∀ (X R : Matrix (Fin 5) (Fin 5) K), X * Q = Q * R → Qi * X = R * Qi := by
    intro X R hX
    calc Qi * X = Qi * X * (Q * Qi) := by rw [hQQi, Matrix.mul_one]
      _ = Qi * (X * Q) * Qi := by simp only [Matrix.mul_assoc]
      _ = R * Qi := by rw [hX, ← Matrix.mul_assoc, hQiQ, Matrix.one_mul]
  have hCS : C * pencilInvolutionK = cS • (pencilInvolutionK * C) := by
    simp only [C, Matrix.mul_assoc]
    rw [hA1S, Matrix.mul_smul, ← Matrix.mul_assoc, hQi _ _ hQS, Matrix.mul_assoc]
  have hCT : C * pencilOrderThreeK = cT • (pencilOrderThreeK * C) := by
    simp only [C, Matrix.mul_assoc]
    rw [hA1T, Matrix.mul_smul, ← Matrix.mul_assoc, hQi _ _ hQT, Matrix.mul_assoc]
  obtain ⟨hcS1, hcT1⟩ := semiconj_scalars_eq_one hCunit hCS hCT
  rw [hcS1, one_smul] at hCS
  rw [hcT1, one_smul] at hCT
  have hCscalar := pencilGenerators_commutant h2 C hCS hCT
  set μ := C 0 0
  change C = μ • (1 : Matrix (Fin 5) (Fin 5) K) at hCscalar
  have hμ : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hCscalar
    rw [hCscalar] at hCunit
    exact not_isUnit_zero hCunit
  have hA1Q : A1 = μ • Q := by
    calc A1 = Q * C := by simp only [C]; rw [← Matrix.mul_assoc, hQQi, Matrix.one_mul]
      _ = μ • Q := by rw [hCscalar, Matrix.mul_smul, Matrix.mul_one]
  have hprop : ∀ y, κ * pencilCubic t (sumZeroLift y) =
      (μ ^ 3 * κr) * pencilCubic tr (sumZeroLift y) := by
    intro y
    rw [← hA1W, hA1Q, Matrix.smul_mulVec, kleinWeilCubic_smul, hQW, mul_assoc]
  have := eq_of_pencilCubic_proportional h2 h3 hκ hprop
  rw [this]
  exact htr

include hζ h2 h3 h11 h23 in
/-- **Klein's members.**  Let `K` be a field with `2, 3, 11, 23 ≠ 0` containing a root `ζ`
of the eleventh cyclotomic polynomial, and assume Adler's bound `AdlerBound K` (which holds
for `K = ℂ`).  The member `X_t` of the pencil is projectively equivalent to Klein's cubic
`∑_{i ∈ ℤ/5} w_i² w_{i+1}` exactly when `(9t - 4)² = -11` or `(9t + 4)² = -11`, that is,
`t ∈ {±(4 - √-11)/9, ±(4 + √-11)/9}`. -/
theorem isProjectivelyKlein_iff (hAdler : AdlerBound K) (t : K) :
    IsProjectivelyKlein t ↔ (9 * t - 4) ^ 2 = -11 ∨ (9 * t + 4) ^ 2 = -11 :=
  ⟨sq_of_isProjectivelyKlein ζ hζ h2 h3 h11 h23 hAdler t,
    isProjectivelyKlein_of_sq ζ hζ h2 h3 h11 h23 t⟩

end Theorem

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
