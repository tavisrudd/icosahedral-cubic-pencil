import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenEdges0
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenEdges1
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenEdges2
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenEdges3
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenCertificate
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PslElevenGroup
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinMember
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Weil representation of `SL₂(F₁₁)` on the odd functions on `F₁₁`

Let `K` be a field with `11 ≠ 0` and `ζ ∈ K` a root of the eleventh cyclotomic
polynomial, and let `g = ∑_x ζ^{x²}` be the quadratic Gauss sum, so `g² = -11`.  On
`K⁵`, the space of odd functions on `F₁₁` in the basis `e_x = δ_x - δ_{-x}`
(`x = 1, …, 5`), put `T_u = diag(ζ^{5x²})` and `T_w = g⁻¹ (ζ^{xy} - ζ^{-xy})_{y,x}`.

* `weilRepresentation ζ`: the monoid homomorphism `SL₂(F₁₁) → M₅(K)` sending
  `u = [[1, 1], [0, 1]]` to `T_u` and `w = [[0, -1], [1, 0]]` to `T_w`
  (`weilRepresentation_generator`).  It is defined on the
  660 listed representatives `A_i` by the matrices `g⁻¹ X_i` of `WeilElevenModel`
  and constant on `{A, -A}`.
* `weilRepresentation_eq_smul_one`: if `T(M)` is a scalar matrix, then `M = ±1`.
* `kleinWeilCubic_weilRepresentation`: when also `2, 3 ≠ 0`, the Weil cubic
  `w₀² w₂ + w₀ w₃² + w₁² w₄ - w₁ w₂² + w₃ w₄²` is invariant under every `T(M)`.

The generated modules `WeilElevenEdges0`–`3` check both generator steps for
each of the 660 indices by kernel reduction (`decide +kernel`).
`WeilElevenCertificate` checks the identity, scalar witnesses and generator
tensor identities in `CyclotomicElevenInt`. These identities are transported
to `K` by `CyclotomicElevenInt.lift`. `WeilElevenGroupCertificate` checks
the representative keys, generator steps and parent relations modulo eleven.
The representatives exhaust `SL₂(F₁₁)` up to sign by a count. They are pairwise
distinct up to sign by their strictly increasing keys, and
`|SL₂(F₁₁)| = 1320` (`Matrix.card_SL_field`).  That `u` and `w` generate `SL₂(F₁₁)`
follows from the breadth-first tree of the certificate.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open CyclotomicElevenInt Matrix

/-- The modulus eleven is prime, so `ZMod 11` carries a field structure. -/
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The matrix index type `Fin 2` has even cardinality. -/
instance : Fact (Even (Fintype.card (Fin 2))) := ⟨⟨1, rfl⟩⟩

/-! ### Representatives of `PSL₂(F₁₁)` -/

/-- Equality up to sign is symmetric on two-by-two matrices over `F₁₁`. -/
theorem EqUpToSign.symm {A B : Matrix (Fin 2) (Fin 2) (ZMod 11)} (h : EqUpToSign A B) :
    EqUpToSign B A := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

/-- Equality up to sign is transitive on two-by-two matrices over `F₁₁`. -/
theorem EqUpToSign.trans {A B C : Matrix (Fin 2) (Fin 2) (ZMod 11)} (h : EqUpToSign A B)
    (h' : EqUpToSign B C) : EqUpToSign A C := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (by rw [h, h'])
  · exact Or.inr (by rw [h, h'])
  · exact Or.inl (by rw [h, h', neg_neg])

/-- Right multiplication by a fixed matrix preserves equality up to sign. -/
theorem EqUpToSign.mul_right {A B : Matrix (Fin 2) (Fin 2) (ZMod 11)} (h : EqUpToSign A B)
    (C : Matrix (Fin 2) (Fin 2) (ZMod 11)) : EqUpToSign (A * C) (B * C) := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.neg_mul])

/-- The representative `A_i` as an element of `SL₂(F₁₁)`. -/
def pslElevenSL (i : Fin 660) : SpecialLinearGroup (Fin 2) (ZMod 11) :=
  ⟨pslElevenRep i, pslElevenRep_spec.1 i⟩

/-- The generators `u` and `w` as elements of `SL₂(F₁₁)`. -/
def pslElevenGeneratorSL (h : Fin 2) : SpecialLinearGroup (Fin 2) (ZMod 11) :=
  ⟨pslElevenGenerator h, by fin_cases h <;> decide⟩

private theorem pslElevenKey_strictMono : StrictMono fun i : Fin 660 => pslElevenKey (pslElevenRep i) :=
  Fin.strictMono_iff_lt_succ.2 pslElevenRep_spec.2.2.2.2.1

/-- The representatives are distinct up to sign. -/
theorem eq_of_eqUpToSign_pslElevenRep {i j : Fin 660}
    (h : EqUpToSign (pslElevenRep i) (pslElevenRep j)) : i = j := by
  have hk := pslElevenRep_spec.2.2.2.1
  rcases h with h | h
  · exact pslElevenKey_strictMono.injective (by simp only [h])
  · exfalso
    have h1 := hk j
    have h2 := hk i
    have hji : -pslElevenRep i = pslElevenRep j := by rw [h, neg_neg]
    rw [← h] at h1
    rw [hji] at h2
    omega

/-- `A_i ≠ -A_i`. -/
private theorem pslElevenRep_ne_neg (i : Fin 660) : pslElevenRep i ≠ -pslElevenRep i := by
  intro h
  have := pslElevenRep_spec.2.2.2.1 i
  rw [← h] at this
  exact lt_irrefl _ this

/-- `±A_i` as elements of `SL₂(F₁₁)`. -/
private def pslElevenSigned (p : Fin 660 × Bool) : SpecialLinearGroup (Fin 2) (ZMod 11) :=
  if p.2 then -pslElevenSL p.1 else pslElevenSL p.1

private theorem pslElevenSigned_injective : Function.Injective pslElevenSigned := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have h' := congrArg (fun M : SpecialLinearGroup (Fin 2) (ZMod 11) => (M : Matrix (Fin 2) (Fin 2) (ZMod 11))) h
  cases s <;> cases t <;>
    simp only [pslElevenSigned, pslElevenSL, if_true, if_false, Bool.false_eq_true,
      SpecialLinearGroup.coe_neg] at h'
  · rw [eq_of_eqUpToSign_pslElevenRep (Or.inl h')]
  · have hij := eq_of_eqUpToSign_pslElevenRep (Or.inr h')
    subst j
    exact absurd h' (pslElevenRep_ne_neg i)
  · change -pslElevenRep i = pslElevenRep j at h'
    have hij : i = j := eq_of_eqUpToSign_pslElevenRep (Or.inr (by rw [← h', neg_neg]))
    subst j
    exact absurd h'.symm (pslElevenRep_ne_neg i)
  · rw [eq_of_eqUpToSign_pslElevenRep (Or.inl (neg_injective h'))]

private theorem card_specialLinearGroup_two_zmod_eleven :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod 11)) = 1320 := by
  rw [Matrix.card_SL_field (𝔽 := ZMod 11) 2]
  rw [ZMod.card, Fin.prod_univ_two]
  decide +kernel

/-- Every element of `SL₂(F₁₁)` is `±A_i` for some index `i`. -/
private theorem exists_eqUpToSign_pslElevenRep (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    ∃ i : Fin 660, EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) (pslElevenRep i) := by
  have hb : Function.Bijective pslElevenSigned :=
    pslElevenSigned_injective.bijective_of_nat_card_le (by
      rw [card_specialLinearGroup_two_zmod_eleven]
      simp)
  obtain ⟨⟨i, s⟩, hs⟩ := hb.2 M
  refine ⟨i, ?_⟩
  rw [← hs]
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The index of `M ∈ SL₂(F₁₁)`: `M = ±A_i`. -/
noncomputable def pslElevenIndex (M : SpecialLinearGroup (Fin 2) (ZMod 11)) : Fin 660 :=
  (exists_eqUpToSign_pslElevenRep M).choose

/-- A matrix in `SL₂(F₁₁)` equals its indexed representative up to sign. -/
theorem pslElevenIndex_spec (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) (pslElevenRep (pslElevenIndex M)) :=
  (exists_eqUpToSign_pslElevenRep M).choose_spec

/-- An equality up to sign with the representative `A_i` identifies the index as `i`. -/
theorem pslElevenIndex_eq {M : SpecialLinearGroup (Fin 2) (ZMod 11)} {i : Fin 660}
    (h : EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) (pslElevenRep i)) :
    pslElevenIndex M = i :=
  eq_of_eqUpToSign_pslElevenRep ((pslElevenIndex_spec M).symm.trans h)

private theorem pslElevenIndex_mul_generator (M : SpecialLinearGroup (Fin 2) (ZMod 11)) (h : Fin 2) :
    pslElevenIndex (M * pslElevenGeneratorSL h) = weilNext h (pslElevenIndex M) := by
  apply pslElevenIndex_eq
  rw [SpecialLinearGroup.coe_mul]
  exact ((pslElevenIndex_spec M).mul_right _).trans (pslElevenRep_spec.2.1 h _).symm

private theorem pslElevenIndex_one : pslElevenIndex 1 = pslElevenIdentity :=
  pslElevenIndex_eq (Or.inl (by rw [SpecialLinearGroup.coe_one, pslElevenRep_spec.2.2.1]))

private theorem pslElevenIndex_neg (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    pslElevenIndex (-M) = pslElevenIndex M :=
  pslElevenIndex_eq (by
    rw [SpecialLinearGroup.coe_neg]
    rcases pslElevenIndex_spec M with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg]))

/-- `u` and `w` generate `SL₂(F₁₁)`. -/
private theorem closure_pslElevenGeneratorSL :
    Subgroup.closure (Set.range pslElevenGeneratorSL) = ⊤ := by
  set H := Subgroup.closure (Set.range pslElevenGeneratorSL)
  have hgen : ∀ h, pslElevenGeneratorSL h ∈ H := fun h => Subgroup.subset_closure ⟨h, rfl⟩
  have hneg : (-1 : SpecialLinearGroup (Fin 2) (ZMod 11)) ∈ H := by
    have : (-1 : SpecialLinearGroup (Fin 2) (ZMod 11)) =
        pslElevenGeneratorSL 1 * pslElevenGeneratorSL 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> decide
    rw [this]
    exact H.mul_mem (hgen 1) (hgen 1)
  have hsigned : ∀ M : SpecialLinearGroup (Fin 2) (ZMod 11), M ∈ H → -M ∈ H := by
    intro M hM
    have : -M = -1 * M := by rw [neg_mul, one_mul]
    rw [this]
    exact H.mul_mem hneg hM
  have hrep : ∀ n, ∀ i : Fin 660, weilDepth i = n → pslElevenSL i ∈ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      by_cases hid : i = pslElevenIdentity
      · subst hid
        have : pslElevenSL pslElevenIdentity = 1 := by
          apply Subtype.ext
          exact pslElevenRep_spec.2.2.1
        rw [this]
        exact H.one_mem
      · obtain ⟨hd, hnext⟩ := pslElevenRep_spec.2.2.2.2.2 i hid
        have hp := ih _ (hi ▸ hd) (weilParent i) rfl
        have hstep := pslElevenRep_spec.2.1 (weilParentGenerator i) (weilParent i)
        rw [hnext] at hstep
        rcases hstep with hs | hs
        · have : pslElevenSL i = pslElevenSL (weilParent i) *
              pslElevenGeneratorSL (weilParentGenerator i) := by
            apply Subtype.ext
            exact hs
          rw [this]
          exact H.mul_mem hp (hgen _)
        · have : pslElevenSL i = -(pslElevenSL (weilParent i) *
              pslElevenGeneratorSL (weilParentGenerator i)) := by
            apply Subtype.ext
            exact hs
          rw [this]
          exact hsigned _ (H.mul_mem hp (hgen _))
  rw [eq_top_iff]
  intro M _
  have hM := pslElevenIndex_spec M
  have hi := hrep _ (pslElevenIndex M) rfl
  rcases hM with h | h
  · have : M = pslElevenSL (pslElevenIndex M) := by apply Subtype.ext; exact h
    rw [this]
    exact hi
  · have : M = -pslElevenSL (pslElevenIndex M) := by
      apply Subtype.ext
      exact h
    rw [this]
    exact hsigned _ hi

/-! ### The representation over `K` -/

section Field

variable {K : Type*} [Field K] (ζ : K)

/-- A model `5 × 5` matrix evaluated at `ζ`. -/
def modelMatrixEleven (X : Fin 5 → Fin 5 → CyclotomicElevenInt) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun a b => lift ζ (X a b)

/-- `T_u = diag(ζ^{5x²})`. -/
def weilU : Matrix (Fin 5) (Fin 5) K :=
  Matrix.diagonal fun b => ζ ^ weilUExponent b

/-- `g T_w = (ζ^{xy} - ζ^{-xy})_{y,x}`. -/
def weilWScaled : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun k b => ζ ^ weilWExponent k b - ζ ^ weilWExponentNeg k b

/-- `T_w = g⁻¹ (ζ^{xy} - ζ^{-xy})_{y,x}`. -/
def weilW : Matrix (Fin 5) (Fin 5) K :=
  (gaussSumEleven ζ)⁻¹ • weilWScaled ζ

/-- The images `T_u`, `T_w` of the generators `u`, `w`. -/
def weilGenerator : Fin 2 → Matrix (Fin 5) (Fin 5) K :=
  ![weilU ζ, weilW ζ]

/-- `T(A_i) = g⁻¹ X_i`. -/
def weilMatrix (i : Fin 660) : Matrix (Fin 5) (Fin 5) K :=
  (gaussSumEleven ζ)⁻¹ • modelMatrixEleven ζ (weilModel i)

/-- The Weil representation of `SL₂(F₁₁)`, through the index of `M` up to sign. -/
private noncomputable def weilRepresentationMap (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    Matrix (Fin 5) (Fin 5) K :=
  weilMatrix ζ (pslElevenIndex M)

variable (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
include hζ

private theorem lift_mulZeta (a : CyclotomicElevenInt) : lift ζ (mulZeta a) = ζ * lift ζ a := by
  simp only [lift, mulZeta]
  push_cast
  linear_combination (-(a.c9 : K)) * hζ

private theorem lift_mulZetaPow (n : ℕ) (a : CyclotomicElevenInt) :
    lift ζ (mulZetaPow n a) = ζ ^ n * lift ζ a := by
  induction n with
  | zero => simp [mulZetaPow]
  | succ n ih => rw [mulZetaPow, lift_mulZeta ζ hζ, ih]; ring

omit hζ in
private theorem lift_gaussSumModel : lift ζ gaussSumModel =
    1 + 2 * ζ ^ 1 + 2 * ζ ^ 3 + 2 * ζ ^ 4 + 2 * ζ ^ 5 + 2 * ζ ^ 9 := by
  simp [lift, gaussSumModel]

private theorem lift_mulGauss (a : CyclotomicElevenInt) :
    lift ζ (mulGauss a) = gaussSumEleven ζ * lift ζ a := by
  simp only [mulGauss, lift_add, lift_mulZetaPow ζ hζ, gaussSumEleven, lift_gaussSumModel]
  ring

private theorem modelMatrixEleven_weilStepU (X : Fin 5 → Fin 5 → CyclotomicElevenInt) :
    modelMatrixEleven ζ (weilStepU X) = modelMatrixEleven ζ X * weilU ζ := by
  ext a b
  simp [modelMatrixEleven, weilStepU, weilU, lift_mulZetaPow ζ hζ, Matrix.mul_diagonal, mul_comm]

private theorem modelMatrixEleven_weilStepW (X : Fin 5 → Fin 5 → CyclotomicElevenInt) :
    modelMatrixEleven ζ (weilStepW X) = modelMatrixEleven ζ X * weilWScaled ζ := by
  ext a b
  simp only [modelMatrixEleven, weilStepW, weilStepWTerm, of_apply, lift_add, lift_sub,
    lift_mulZetaPow ζ hζ, Matrix.mul_apply, Fin.sum_univ_five, weilWScaled]
  ring

omit hζ in
/-- The generator steps for every index, from the four generated blocks. -/
private theorem weilModel_next (i : Fin 660) :
    weilStepU (weilModel i) = weilModel (weilNext 0 i) ∧
      weilStepW (weilModel i) = fun a b => mulGauss (weilModel (weilNext 1 i) a b) := by
  have hi := i.isLt
  by_cases h0 : i.val < 165
  · exact weilModel_next_block0 i (by omega) h0
  by_cases h1 : i.val < 330
  · exact weilModel_next_block1 i (by omega) h1
  by_cases h2 : i.val < 495
  · exact weilModel_next_block2 i (by omega) h2
  · exact weilModel_next_block3 i (by omega) (by omega)

/-- The quadratic Gauss sum at a root of the eleventh cyclotomic polynomial
is nonzero in characteristic different from eleven. -/
theorem gaussSumEleven_ne_zero (h11 : (11 : K) ≠ 0) : gaussSumEleven ζ ≠ 0 := by
  intro h
  have := gaussSumEleven_sq ζ hζ
  rw [h] at this
  apply h11
  simpa using this.symm

private theorem weilMatrix_next (h11 : (11 : K) ≠ 0) (h : Fin 2) (i : Fin 660) :
    weilMatrix ζ i * weilGenerator ζ h = weilMatrix ζ (weilNext h i) := by
  have hg := gaussSumEleven_ne_zero ζ hζ h11
  obtain ⟨hu, hw⟩ := weilModel_next i
  fin_cases h
  · simp only [weilGenerator, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, weilMatrix,
      Matrix.smul_mul, ← modelMatrixEleven_weilStepU ζ hζ, hu]
  · simp only [weilGenerator, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      weilMatrix, weilW, Matrix.smul_mul, Matrix.mul_smul, ← modelMatrixEleven_weilStepW ζ hζ, hw]
    have : modelMatrixEleven ζ (fun a b => mulGauss (weilModel (weilNext 1 i) a b)) =
        gaussSumEleven ζ • modelMatrixEleven ζ (weilModel (weilNext 1 i)) := by
      ext a b
      simp [modelMatrixEleven, lift_mulGauss ζ hζ]
    rw [this, smul_smul, smul_smul]
    congr 1
    field_simp

private theorem weilMatrix_identity (h11 : (11 : K) ≠ 0) : weilMatrix ζ pslElevenIdentity = 1 := by
  have hg := gaussSumEleven_ne_zero ζ hζ h11
  rw [weilMatrix, weilModel_identity]
  ext a b
  by_cases hab : a = b
  · subst b
    unfold gaussSumEleven at hg
    simp [modelMatrixEleven, gaussSumEleven, hg]
  · simp [modelMatrixEleven, hab, lift_ofInt]

private theorem weilRepresentationMap_one (h11 : (11 : K) ≠ 0) : weilRepresentationMap ζ 1 = 1 := by
  rw [weilRepresentationMap, pslElevenIndex_one, weilMatrix_identity ζ hζ h11]

private theorem weilRepresentationMap_mul_generator (h11 : (11 : K) ≠ 0)
    (M : SpecialLinearGroup (Fin 2) (ZMod 11)) (h : Fin 2) :
    weilRepresentationMap ζ (M * pslElevenGeneratorSL h) =
      weilRepresentationMap ζ M * weilGenerator ζ h := by
  rw [weilRepresentationMap, weilRepresentationMap, pslElevenIndex_mul_generator,
    weilMatrix_next ζ hζ h11]

private theorem weilRepresentationMap_generator (h11 : (11 : K) ≠ 0) (h : Fin 2) :
    weilRepresentationMap ζ (pslElevenGeneratorSL h) = weilGenerator ζ h := by
  have := weilRepresentationMap_mul_generator ζ hζ h11 1 h
  rwa [one_mul, weilRepresentationMap_one ζ hζ h11, one_mul] at this

private theorem weilRepresentationMap_mul (h11 : (11 : K) ≠ 0)
    (M N : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    weilRepresentationMap ζ (M * N) = weilRepresentationMap ζ M * weilRepresentationMap ζ N := by
  have hN : N ∈ Subgroup.closure (Set.range pslElevenGeneratorSL) := by
    rw [closure_pslElevenGeneratorSL]; trivial
  induction hN using Subgroup.closure_induction generalizing M with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rw [weilRepresentationMap_mul_generator ζ hζ h11, weilRepresentationMap_generator ζ hζ h11]
  | one => rw [mul_one, weilRepresentationMap_one ζ hζ h11, mul_one]
  | mul x y _ _ hx hy => rw [← mul_assoc, hy, hx, hy, mul_assoc]
  | inv x _ hx =>
    have hleft : weilRepresentationMap ζ x⁻¹ * weilRepresentationMap ζ x = 1 := by
      rw [← hx, inv_mul_cancel, weilRepresentationMap_one ζ hζ h11]
    have hright : weilRepresentationMap ζ x * weilRepresentationMap ζ x⁻¹ = 1 :=
      mul_eq_one_comm.1 hleft
    have h1 : weilRepresentationMap ζ (M * x⁻¹) * weilRepresentationMap ζ x =
        weilRepresentationMap ζ M := by
      rw [← hx, mul_assoc, inv_mul_cancel, mul_one]
    calc weilRepresentationMap ζ (M * x⁻¹)
        = weilRepresentationMap ζ (M * x⁻¹) * weilRepresentationMap ζ x *
            weilRepresentationMap ζ x⁻¹ := by rw [mul_assoc, hright, mul_one]
      _ = weilRepresentationMap ζ M * weilRepresentationMap ζ x⁻¹ := by rw [h1]

/-- The Weil representation `T : SL₂(F₁₁) → M₅(K)`, a monoid homomorphism with
`T(u) = T_u` and `T(w) = T_w`. -/
noncomputable def weilRepresentation (h11 : (11 : K) ≠ 0) :
    SpecialLinearGroup (Fin 2) (ZMod 11) →* Matrix (Fin 5) (Fin 5) K where
  toFun := weilRepresentationMap ζ
  map_one' := weilRepresentationMap_one ζ hζ h11
  map_mul' := weilRepresentationMap_mul ζ hζ h11

/-- The value of the Weil representation at `M` is the normalized matrix
for its index up to sign. -/
theorem weilRepresentation_apply (h11 : (11 : K) ≠ 0) (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    weilRepresentation ζ hζ h11 M = weilMatrix ζ (pslElevenIndex M) := rfl

/-- The generators `u` and `w` act by `T_u` and `T_w`, respectively. -/
theorem weilRepresentation_generator (h11 : (11 : K) ≠ 0) (h : Fin 2) :
    weilRepresentation ζ hζ h11 (pslElevenGeneratorSL h) = weilGenerator ζ h :=
  weilRepresentationMap_generator ζ hζ h11 h

/-- Negating a matrix in `SL₂(F₁₁)` leaves its Weil representation unchanged. -/
theorem weilRepresentation_neg (h11 : (11 : K) ≠ 0) (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    weilRepresentation ζ hζ h11 (-M) = weilRepresentation ζ hζ h11 M := by
  simp only [weilRepresentation_apply, pslElevenIndex_neg]

/-! ### Scalar elements -/

omit hζ in
private theorem intCast_ne_zero_of_dvd_eleven_pow (h11 : (11 : K) ≠ 0) {n : ℤ} (hn : n ≠ 0)
    (hd : n ∣ 11 ^ 30) : (n : K) ≠ 0 := by
  obtain ⟨m, hm⟩ := hd
  intro h
  have : ((11 ^ 30 : ℤ) : K) = 0 := by rw [hm]; push_cast; rw [h, zero_mul]
  rw [Int.cast_pow, Int.cast_ofNat] at this
  exact pow_ne_zero 30 h11 this

omit hζ in
private theorem lift_eq_c0 (x : CyclotomicElevenInt) (h1 : x.c1 = 0) (h2 : x.c2 = 0) (h3 : x.c3 = 0)
    (h4 : x.c4 = 0) (h5 : x.c5 = 0) (h6 : x.c6 = 0) (h7 : x.c7 = 0) (h8 : x.c8 = 0)
    (h9 : x.c9 = 0) : lift ζ x = x.c0 := by
  simp [lift, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- No `X_i` other than that of the identity is a scalar matrix. -/
private theorem weilMatrix_ne_smul_one (h11 : (11 : K) ≠ 0) (i : Fin 660) (hi : i ≠ pslElevenIdentity)
    (c : K) : weilMatrix ζ i ≠ c • 1 := by
  intro h
  have hg := gaussSumEleven_ne_zero ζ hζ h11
  have hX : modelMatrixEleven ζ (weilModel i) = (gaussSumEleven ζ * c) • 1 := by
    rw [weilMatrix] at h
    rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ hg, one_smul]
  obtain ⟨hpos, h1, h2, h3, h4, h5, h6, h7, h8, h9, h0, hdvd⟩ := weilModel_not_scalar i hi
  have hprod := lift_mul ζ hζ (weilWitnessEntry i) (weilWitnessCofactor i)
  rw [lift_eq_c0 ζ _ h1 h2 h3 h4 h5 h6 h7 h8 h9] at hprod
  have hzero : lift ζ (weilWitnessEntry i) = 0 := by
    have hentry : ∀ a b, lift ζ (weilModel i a b) = if a = b then gaussSumEleven ζ * c else 0 := by
      intro a b
      have := congrFun (congrFun hX a) b
      simp only [modelMatrixEleven, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at this
      exact this
    simp only [weilWitnessEntry]
    split_ifs with hab
    · rw [lift_sub, hentry, hentry, if_pos rfl, if_pos rfl, sub_self]
    · rw [hentry, if_neg hab]
  rw [hzero, zero_mul] at hprod
  exact intCast_ne_zero_of_dvd_eleven_pow h11 h0 hdvd hprod

/-- If `T(M)` is a scalar matrix, then `M = ±1`. -/
theorem weilRepresentation_eq_smul_one (h11 : (11 : K) ≠ 0)
    (M : SpecialLinearGroup (Fin 2) (ZMod 11)) (c : K)
    (h : weilRepresentation ζ hζ h11 M = c • 1) :
    EqUpToSign (M : Matrix (Fin 2) (Fin 2) (ZMod 11)) 1 := by
  by_cases hi : pslElevenIndex M = pslElevenIdentity
  · have := pslElevenIndex_spec M
    rw [hi, pslElevenRep_spec.2.2.1] at this
    exact this
  · exact absurd h (weilMatrix_ne_smul_one ζ hζ h11 _ hi c)

/-! ### Invariance of the Weil cubic -/

omit hζ in
private theorem modelMatrixEleven_weilGeneratorModel_zero :
    modelMatrixEleven ζ (weilGeneratorModel 0) = weilU ζ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [modelMatrixEleven, weilGeneratorModel, weilU, weilUExponent, lift] <;> ring

private theorem modelMatrixEleven_weilGeneratorModel_one :
    modelMatrixEleven ζ (weilGeneratorModel 1) = weilWScaled ζ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [modelMatrixEleven, weilGeneratorModel, weilWScaled, weilWExponent, weilWExponentNeg,
      lift] <;>
    first | ring1 | linear_combination hζ | linear_combination (-1 : K) * hζ

omit hζ in
set_option maxHeartbeats 8000000 in
/-- The cubic form of the pulled-back tensor is the Weil cubic of `A y`. -/
private theorem cubicOfTensor_weilCubicPullbackModel (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 +
    ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (A : Fin 5 → Fin 5 → CyclotomicElevenInt)
    (y : Fin 5 → K) :
    cubicOfTensor (fun j k l => lift ζ (weilCubicPullbackModel A j k l)) y =
      kleinWeilCubic (modelMatrixEleven ζ A *ᵥ y) := by
  simp only [weilCubicPullbackModel, lift_mul ζ hζ, lift_add, lift_sub]
  simp only [cubicOfTensor, kleinWeilCubic, modelMatrixEleven, mulVec, dotProduct,
    Fin.sum_univ_five, of_apply]
  ring

omit hζ in
private theorem cubicOfTensor_weilCubicTensor (y : Fin 5 → K) :
    cubicOfTensor (fun j k l => (weilCubicTensor j k l : K)) y = kleinWeilCubic y := by
  simp [cubicOfTensor, weilCubicTensor, kleinWeilCubic, Fin.sum_univ_five]
  ring

omit hζ in
private theorem cubicOfTensor_smul (c : K) (T : Fin 5 → Fin 5 → Fin 5 → K) (y : Fin 5 → K) :
    cubicOfTensor (fun j k l => c * T j k l) y = c * cubicOfTensor T y := by
  simp only [cubicOfTensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit hζ in
private theorem symTensor_lift (T : Fin 5 → Fin 5 → Fin 5 → CyclotomicElevenInt) :
    symTensor (fun j k l => lift ζ (T j k l)) = fun j k l => lift ζ (modelSymTensor T j k l) := by
  funext j k l
  simp [symTensor, modelSymTensor, lift_add]

omit hζ in
/-- Scaling the input vector by `c` scales the value of the Weil cubic by `c³`. -/
theorem kleinWeilCubic_smul (c : K) (v : Fin 5 → K) :
    kleinWeilCubic (c • v) = c ^ 3 * kleinWeilCubic v := by
  simp [kleinWeilCubic]
  ring

private theorem kleinWeilCubic_weilU (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (y : Fin 5 → K) :
    kleinWeilCubic (weilU ζ *ᵥ y) = kleinWeilCubic y := by
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hsym : symTensor (fun j k l => lift ζ (weilCubicPullbackModel (weilGeneratorModel 0) j k l)) =
      symTensor (fun j k l => (weilCubicTensor j k l : K)) := by
    rw [symTensor_lift, weilCubic_generator_tensors.1]
    funext j k l
    simp [symTensor, modelSymTensor, lift_add, lift_ofInt]
  have := six_mul_cubicOfTensor_eq hsym y
  rw [cubicOfTensor_weilCubicPullbackModel ζ hζ, cubicOfTensor_weilCubicTensor,
    modelMatrixEleven_weilGeneratorModel_zero] at this
  exact mul_left_cancel₀ h6 this

private theorem kleinWeilCubic_weilWScaled (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (y : Fin 5 → K) :
    kleinWeilCubic (weilWScaled ζ *ᵥ y) = -11 * gaussSumEleven ζ * kleinWeilCubic y := by
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have hsym : symTensor (fun j k l => lift ζ (weilCubicPullbackModel (weilGeneratorModel 1) j k l)) =
      symTensor (fun j k l => (-11 * gaussSumEleven ζ) * (weilCubicTensor j k l : K)) := by
    rw [symTensor_lift, weilCubic_generator_tensors.2]
    funext j k l
    simp [symTensor, modelSymTensor, lift_add, lift_mul ζ hζ, lift_ofInt, gaussSumEleven]
    ring
  have := six_mul_cubicOfTensor_eq hsym y
  rw [cubicOfTensor_weilCubicPullbackModel ζ hζ, cubicOfTensor_smul,
    cubicOfTensor_weilCubicTensor, modelMatrixEleven_weilGeneratorModel_one ζ hζ] at this
  exact mul_left_cancel₀ h6 this

private theorem kleinWeilCubic_weilGenerator (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h11 : (11 : K) ≠ 0)
    (h : Fin 2) (y : Fin 5 → K) :
    kleinWeilCubic (weilGenerator ζ h *ᵥ y) = kleinWeilCubic y := by
  fin_cases h
  · exact kleinWeilCubic_weilU ζ hζ h2 h3 y
  · have hg := gaussSumEleven_ne_zero ζ hζ h11
    have hsq := gaussSumEleven_sq ζ hζ
    simp only [weilGenerator, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      weilW, Matrix.smul_mulVec, kleinWeilCubic_smul, kleinWeilCubic_weilWScaled ζ hζ h2 h3]
    rw [← hsq]
    field_simp <;> ring

/-- The Weil cubic is invariant under the Weil representation. -/
theorem kleinWeilCubic_weilRepresentation (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h11 : (11 : K) ≠ 0) (M : SpecialLinearGroup (Fin 2) (ZMod 11)) (y : Fin 5 → K) :
    kleinWeilCubic (weilRepresentation ζ hζ h11 M *ᵥ y) = kleinWeilCubic y := by
  have hM : M ∈ Subgroup.closure (Set.range pslElevenGeneratorSL) := by
    rw [closure_pslElevenGeneratorSL]; trivial
  induction hM using Subgroup.closure_induction generalizing y with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rw [weilRepresentation_generator, kleinWeilCubic_weilGenerator ζ hζ h2 h3 h11]
  | one => rw [map_one, Matrix.one_mulVec]
  | mul x z _ _ hx hz => rw [map_mul, ← Matrix.mulVec_mulVec, hx, hz]
  | inv x _ hx =>
    rw [← hx, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]

end Field

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
