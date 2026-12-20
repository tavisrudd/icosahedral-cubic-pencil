import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralRepresentations
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralClassCertificate
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.CharacterCompleteness

/-!
# The irreducible representations of the binary icosahedral group

Let `K` be a field with `2, 3, 5 ≠ 0`, `ζ ∈ K` a root of `ζ⁴ + ζ³ + ζ² + ζ + 1` and
`G = binaryIcosahedralGroup ζ hζ h5 ⊂ SL₂(K)` the binary icosahedral group of the binary
model, of order `120`.  `binaryIcosahedralIrrep r` (`r : Fin 9`) lists the matrix
representations

  `Sym⁰ U, U, Sym² U, Sym³ U, Sym⁴ U, Sym⁵ U, U', Sym² U', U ⊗ U'`

of dimensions `1, 2, 3, 4, 5, 6, 2, 3, 4`, where `U` is the defining representation and
`U'` its Galois twist `ζ ↦ ζ²` (`BinaryIcosahedralRepresentations`).

* `binaryIcosahedralIrrep_character`: the character of representation `r` at the element
  `X_i` is the image in `K` of the tabulated value `characterValue r (icoClass i)`.
* `binaryIcosahedralIrrep_isIrreducible`: all nine are irreducible, over every such `K`
  (no hypothesis on algebraic closure or on the characteristic beyond `2, 3, 5 ≠ 0`).
* `binaryIcosahedralIrrep_orthonormal`: their characters are orthonormal,
  `|G|⁻¹ ∑_g χ_a(g) χ_b(g⁻¹) = δ_ab`.
* `binaryIcosahedralGroup_card_conjClasses`: `G` has nine conjugacy classes.  At most nine,
  because every element is conjugate to one of nine listed representatives (the
  conjugators are checked in `SL₂(F₅)` and transported along the isomorphism); at least
  nine, because the nine orthonormal characters are linearly independent class functions.
* `binaryIcosahedralIrrep_complete`: if `K` is algebraically closed, every irreducible
  representation of `G` over `K` is equivalent to one of the nine
  (`exists_equiv_of_orthonormal_characters`).

Every finite identity is a kernel check in `ℤ[ζ₅]` (`BinaryIcosahedralClassCertificate`,
`BinaryIcosahedralRepresentationCertificate`) transported to `K` by
`CyclotomicFiveInt.lift`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open CyclotomicFiveInt Matrix

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
include hζ

/-- The character of a model matrix representation: if `μ(X_i) = (f σ)⁻¹ f(T i)` and
`trace (T i) = σ · characterValue r (icoClass i)`, the character at `X_i` is
`f (characterValue r (icoClass i))`. -/
theorem model_character {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : binaryIcosahedralGroup ζ hζ h5 →* Matrix ι ι K)
        (T : Fin 120 → Matrix ι ι CyclotomicFiveInt)
    (σ : CyclotomicFiveInt) (hσ : lift ζ hζ σ ≠ 0)
    (hμ : ∀ i, μ (icoMember ζ hζ h5 i) = (lift ζ hζ σ)⁻¹ • (T i).map (lift ζ hζ)) (r : Fin 9)
    (htr : ∀ i, Matrix.trace (T i) = σ * characterValue r (icoClass i)) (i : Fin 120) :
    (matrixRepresentation μ).character (icoMember ζ hζ h5 i) =
      lift ζ hζ (characterValue r (icoClass i)) := by
  rw [matrixRepresentation_character, hμ, trace_smul, ← AddMonoidHom.map_trace, htr, map_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]

/-- Irreducibility of a model matrix representation from the kernel-checked witnesses. -/
theorem model_isIrreducible (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : binaryIcosahedralGroup ζ hζ h5 →* Matrix ι ι K)
    (T : Fin 120 → Matrix ι ι CyclotomicFiveInt) (σ : CyclotomicFiveInt) (hσ : lift ζ hζ σ ≠ 0)
    (hμ : ∀ i, μ (icoMember ζ hζ h5 i) = (lift ζ hζ σ)⁻¹ • (T i).map (lift ζ hζ)) (o : ι)
    (pCoef : Fin 5 → CyclotomicFiveInt) (sE : CyclotomicFiveInt)
        (hsE : HasNormDividingThirtyPower sE)
    (hE : ∀ a b, ∑ j, pCoef j * T (icoTorusIndex j) a b = if a = o ∧ b = o then sE else 0)
    {d : ℕ} (cIdx : Fin d → Fin 120) (C' : Fin d → ι → CyclotomicFiveInt) (sC : CyclotomicFiveInt)
    (hsC : HasNormDividingThirtyPower sC)
    (hC : ∀ a b, ∑ m, T (cIdx m) a o * C' m b = if a = b then sC else 0)
    (rIdx : Fin d → Fin 120) (R' : ι → Fin d → CyclotomicFiveInt) (sR : CyclotomicFiveInt)
    (hsR : HasNormDividingThirtyPower sR)
    (hR : ∀ a b, ∑ m, R' a m * T (rIdx m) o b = if a = b then sR else 0) :
    (matrixRepresentation μ).IsIrreducible :=
  isIrreducible_matrixRepresentation_of_model (lift ζ hζ) μ (icoMember ζ hζ h5) T σ hσ hμ o
    icoTorusIndex pCoef sE (lift_ne_zero_of_normDividingThirtyPower ζ hζ h5 h2 h3 hsE) hE
    cIdx C' sC (lift_ne_zero_of_normDividingThirtyPower ζ hζ h5 h2 h3 hsC) hC
    rIdx R' sR (lift_ne_zero_of_normDividingThirtyPower ζ hζ h5 h2 h3 hsR) hR

/-- The index sets of the nine representations. -/
def irrepIndex : Fin 9 → Type :=
  ![Fin 1, Fin 2, Fin 3, Fin 4, Fin 5, Fin 6, Fin 2, Fin 3, Fin 2 × Fin 2]

/-- The nine representations `Sym⁰ U, …, Sym⁵ U, U', Sym² U', U ⊗ U'` of the binary
icosahedral group, as matrix representations on `irrepIndex r → K`. -/
noncomputable def binaryIcosahedralIrrep (h2 : (2 : K) ≠ 0) :
    ∀ r : Fin 9, Representation K (binaryIcosahedralGroup ζ hζ h5) (irrepIndex r → K)
  | ⟨0, _⟩ => matrixRepresentation (ι := Fin (0 + 1))
      ((symmetricPowerHom 0 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
  | ⟨1, _⟩ => matrixRepresentation (ι := Fin (1 + 1))
      ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
  | ⟨2, _⟩ => matrixRepresentation (ι := Fin (2 + 1))
      ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
  | ⟨3, _⟩ => matrixRepresentation (ι := Fin (3 + 1))
      ((symmetricPowerHom 3 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
  | ⟨4, _⟩ => matrixRepresentation (ι := Fin (4 + 1))
      ((symmetricPowerHom 4 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
  | ⟨5, _⟩ => matrixRepresentation (ι := Fin (5 + 1))
      ((symmetricPowerHom 5 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
  | ⟨6, _⟩ => matrixRepresentation (ι := Fin (1 + 1))
      ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
  | ⟨7, _⟩ => matrixRepresentation (ι := Fin (2 + 1))
      ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
  | ⟨8, _⟩ => matrixRepresentation (ι := Fin 2 × Fin 2) (binaryIcosahedralKronecker ζ hζ h5 h2)
  | ⟨n + 9, h⟩ => absurd h (by omega)

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)

/-- The character of `binaryIcosahedralIrrep r` at `X_i` is the tabulated value. -/
theorem binaryIcosahedralIrrep_character (r : Fin 9) (i : Fin 120) :
    (binaryIcosahedralIrrep ζ hζ h5 h2 r).character (icoMember ζ hζ h5 i) =
      lift ζ hζ (characterValue r (icoClass i)) := by
  have hr := lift_sqrtFiveModel_ne_zero ζ hζ h5
  fin_cases r
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 0 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 0) (sqrtFiveModel ^ 0) (by simp)
        (symmetricPower_icoMember ζ hζ h5 0 (by norm_num)) 0 symmetricPower0_trace i
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 1) (sqrtFiveModel ^ 1) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 1 (by norm_num)) 1 symmetricPower1_trace i
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 2) (sqrtFiveModel ^ 2) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 2 (by norm_num)) 2 symmetricPower2_trace i
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 3 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 3) (sqrtFiveModel ^ 3) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 3 (by norm_num)) 3 symmetricPower3_trace i
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 4 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 4) (sqrtFiveModel ^ 4) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 4 (by norm_num)) 4 symmetricPower4_trace i
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 5 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 5) (sqrtFiveModel ^ 5) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 5 (by norm_num)) 5 symmetricPower5_trace i
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
        (twistedSymmetricPowerModel 1) ((-sqrtFiveModel) ^ 1) (by simp [hr])
        (twistedSymmetricPower_icoMember ζ hζ h5 h2 1 (by norm_num)) 6 twistedSymmetricPower1_trace i
  · exact model_character ζ hζ h5
        ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
        (twistedSymmetricPowerModel 2) ((-sqrtFiveModel) ^ 2) (by simp [hr])
        (twistedSymmetricPower_icoMember ζ hζ h5 h2 2 (by norm_num)) 7 twistedSymmetricPower2_trace i
  · exact model_character ζ hζ h5 (binaryIcosahedralKronecker ζ hζ h5 h2) (kroneckerModel)
        (sqrtFiveModel * -sqrtFiveModel) (by simp [hr])
        (kronecker_icoMember ζ hζ h5 h2) 8 kroneckerTwist_trace i

include h3 in
/-- The nine representations are irreducible. -/
theorem binaryIcosahedralIrrep_isIrreducible (r : Fin 9) :
    (binaryIcosahedralIrrep ζ hζ h5 h2 r).IsIrreducible := by
  have hr := lift_sqrtFiveModel_ne_zero ζ hζ h5
  fin_cases r
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 0 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 0) (sqrtFiveModel ^ 0) (by simp)
        (symmetricPower_icoMember ζ hζ h5 0 (by norm_num)) symmetricPower0Base
          symmetricPower0ProjectorCoeff symmetricPower0ProjectorScalar symmetricPower0_scalars.1
          symmetricPower0_projector
        symmetricPower0ColumnIndex symmetricPower0ColumnAdjugate symmetricPower0ColumnDeterminant
          symmetricPower0_scalars.2.1 symmetricPower0_columns
        symmetricPower0RowIndex symmetricPower0RowAdjugate symmetricPower0RowDeterminant
          symmetricPower0_scalars.2.2 symmetricPower0_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 1) (sqrtFiveModel ^ 1) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 1 (by norm_num)) symmetricPower1Base
          symmetricPower1ProjectorCoeff symmetricPower1ProjectorScalar symmetricPower1_scalars.1
          symmetricPower1_projector
        symmetricPower1ColumnIndex symmetricPower1ColumnAdjugate symmetricPower1ColumnDeterminant
          symmetricPower1_scalars.2.1 symmetricPower1_columns
        symmetricPower1RowIndex symmetricPower1RowAdjugate symmetricPower1RowDeterminant
          symmetricPower1_scalars.2.2 symmetricPower1_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 2) (sqrtFiveModel ^ 2) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 2 (by norm_num)) symmetricPower2Base
          symmetricPower2ProjectorCoeff symmetricPower2ProjectorScalar symmetricPower2_scalars.1
          symmetricPower2_projector
        symmetricPower2ColumnIndex symmetricPower2ColumnAdjugate symmetricPower2ColumnDeterminant
          symmetricPower2_scalars.2.1 symmetricPower2_columns
        symmetricPower2RowIndex symmetricPower2RowAdjugate symmetricPower2RowDeterminant
          symmetricPower2_scalars.2.2 symmetricPower2_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 3 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 3) (sqrtFiveModel ^ 3) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 3 (by norm_num)) symmetricPower3Base
          symmetricPower3ProjectorCoeff symmetricPower3ProjectorScalar symmetricPower3_scalars.1
          symmetricPower3_projector
        symmetricPower3ColumnIndex symmetricPower3ColumnAdjugate symmetricPower3ColumnDeterminant
          symmetricPower3_scalars.2.1 symmetricPower3_columns
        symmetricPower3RowIndex symmetricPower3RowAdjugate symmetricPower3RowDeterminant
          symmetricPower3_scalars.2.2 symmetricPower3_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 4 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 4) (sqrtFiveModel ^ 4) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 4 (by norm_num)) symmetricPower4Base
          symmetricPower4ProjectorCoeff symmetricPower4ProjectorScalar symmetricPower4_scalars.1
          symmetricPower4_projector
        symmetricPower4ColumnIndex symmetricPower4ColumnAdjugate symmetricPower4ColumnDeterminant
          symmetricPower4_scalars.2.1 symmetricPower4_columns
        symmetricPower4RowIndex symmetricPower4RowAdjugate symmetricPower4RowDeterminant
          symmetricPower4_scalars.2.2 symmetricPower4_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 5 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
        (symmetricPowerModel 5) (sqrtFiveModel ^ 5) (by simp [hr])
        (symmetricPower_icoMember ζ hζ h5 5 (by norm_num)) symmetricPower5Base
          symmetricPower5ProjectorCoeff symmetricPower5ProjectorScalar symmetricPower5_scalars.1
          symmetricPower5_projector
        symmetricPower5ColumnIndex symmetricPower5ColumnAdjugate symmetricPower5ColumnDeterminant
          symmetricPower5_scalars.2.1 symmetricPower5_columns
        symmetricPower5RowIndex symmetricPower5RowAdjugate symmetricPower5RowDeterminant
          symmetricPower5_scalars.2.2 symmetricPower5_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
        (twistedSymmetricPowerModel 1) ((-sqrtFiveModel) ^ 1) (by simp [hr])
        (twistedSymmetricPower_icoMember ζ hζ h5 h2 1 (by norm_num)) twistedSymmetricPower1Base
          twistedSymmetricPower1ProjectorCoeff twistedSymmetricPower1ProjectorScalar
          twistedSymmetricPower1_scalars.1 twistedSymmetricPower1_projector
        twistedSymmetricPower1ColumnIndex twistedSymmetricPower1ColumnAdjugate
          twistedSymmetricPower1ColumnDeterminant twistedSymmetricPower1_scalars.2.1
          twistedSymmetricPower1_columns
        twistedSymmetricPower1RowIndex twistedSymmetricPower1RowAdjugate
          twistedSymmetricPower1RowDeterminant twistedSymmetricPower1_scalars.2.2
          twistedSymmetricPower1_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3
        ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
        (twistedSymmetricPowerModel 2) ((-sqrtFiveModel) ^ 2) (by simp [hr])
        (twistedSymmetricPower_icoMember ζ hζ h5 h2 2 (by norm_num)) twistedSymmetricPower2Base
          twistedSymmetricPower2ProjectorCoeff twistedSymmetricPower2ProjectorScalar
          twistedSymmetricPower2_scalars.1 twistedSymmetricPower2_projector
        twistedSymmetricPower2ColumnIndex twistedSymmetricPower2ColumnAdjugate
          twistedSymmetricPower2ColumnDeterminant twistedSymmetricPower2_scalars.2.1
          twistedSymmetricPower2_columns
        twistedSymmetricPower2RowIndex twistedSymmetricPower2RowAdjugate
          twistedSymmetricPower2RowDeterminant twistedSymmetricPower2_scalars.2.2
          twistedSymmetricPower2_rows
  · exact model_isIrreducible ζ hζ h5 h2 h3 (binaryIcosahedralKronecker ζ hζ h5 h2)
        (kroneckerModel) (sqrtFiveModel * -sqrtFiveModel) (by simp [hr])
        (kronecker_icoMember ζ hζ h5 h2) kroneckerTwistBase kroneckerTwistProjectorCoeff
          kroneckerTwistProjectorScalar kroneckerTwist_scalars.1 kroneckerTwist_projector
        kroneckerTwistColumnIndex kroneckerTwistColumnAdjugate kroneckerTwistColumnDeterminant
          kroneckerTwist_scalars.2.1 kroneckerTwist_columns
        kroneckerTwistRowIndex kroneckerTwistRowAdjugate kroneckerTwistRowDeterminant
          kroneckerTwist_scalars.2.2 kroneckerTwist_rows

/-- The element of index `0` is the identity. -/
theorem icoMember_zero : icoMember ζ hζ h5 0 = 1 :=
  Subtype.ext (icoElementK_zero ζ hζ h5)

/-- The inverse of `X_i` is `X_{icoInverse i}`. -/
theorem icoMember_inv (i : Fin 120) :
    (icoMember ζ hζ h5 i)⁻¹ = icoMember ζ hζ h5 (icoInverse i) := by
  have h := icoMember_mul_eq ζ hζ h5 i (icoInverse i) 0 (by rw [icoSL_spec.1, icoInverse_spec])
  rw [icoMember_zero] at h
  exact (eq_inv_of_mul_eq_one_right h).symm

omit hζ in
/-- Summing a function of the class over the 120 elements, class by class. -/
theorem sum_icoClass (f : Fin 9 → CyclotomicFiveInt) :
    ∑ i : Fin 120, f (icoClass i) = ∑ c, (icoClassSize c : CyclotomicFiveInt) * f c := by
  rw [← Finset.sum_fiberwise Finset.univ icoClass (fun i => f (icoClass i))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f c) (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
    Finset.sum_const, icoClassSize_spec, nsmul_eq_mul]

include h2 h3 in
/-- `|G| = 120` is non-zero in `K`. -/
theorem binaryIcosahedralGroup_card_ne_zero :
    (Nat.card (binaryIcosahedralGroup ζ hζ h5) : K) ≠ 0 := by
  rw [binaryIcosahedralGroup_card ζ hζ h5 h2]
  have : ((120 : ℕ) : K) = 2 ^ 3 * 3 * 5 := by norm_num
  rw [this]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) h3) h5

include h3 in
/-- The characters of the nine representations are orthonormal:
`|G|⁻¹ ∑_g χ_a(g) χ_b(g⁻¹) = δ_ab`. -/
theorem binaryIcosahedralIrrep_orthonormal (a b : Fin 9) :
    (Nat.card (binaryIcosahedralGroup ζ hζ h5) : K)⁻¹ *
        ∑ g, (binaryIcosahedralIrrep ζ hζ h5 h2 a).character g *
          (binaryIcosahedralIrrep ζ hζ h5 h2 b).character g⁻¹ =
        if a = b then 1 else 0 := by
  have hcard := binaryIcosahedralGroup_card_ne_zero ζ hζ h5 h2 h3
  have h120 : (Nat.card (binaryIcosahedralGroup ζ hζ h5) : K) = 120 := by
    rw [binaryIcosahedralGroup_card ζ hζ h5 h2]; norm_num
  have hsum : ∑ i : Fin 120, (binaryIcosahedralIrrep ζ hζ h5 h2 a).character (icoMember ζ hζ h5 i) *
      (binaryIcosahedralIrrep ζ hζ h5 h2 b).character (icoMember ζ hζ h5 i)⁻¹ =
      lift ζ hζ (if a = b then 120 else 0) := by
    simp only [icoMember_inv, binaryIcosahedralIrrep_character ζ hζ h5 h2, icoClass_inverse,
      ← map_mul, ← map_sum]
    rw [sum_icoClass (fun c => characterValue a c * characterValue b c)]
    simp only [← mul_assoc]
    rw [characterValue_orthonormal a b]
  rw [← (icoMember_bijective ζ hζ h5 h2).sum_comp, hsum]
  rw [h120] at hcard ⊢
  split_ifs
  · rw [map_ofNat]
    exact inv_mul_cancel₀ hcard
  · simp

/-- Every element is conjugate to the representative of its class. -/
theorem icoMember_isConj_representative (i : Fin 120) :
    IsConj (icoMember ζ hζ h5 (icoClassRepresentative (icoClass i))) (icoMember ζ hζ h5 i) := by
  set c := icoConjugator i
  set p := icoClassRepresentative (icoClass i)
  have hdet : (icoSL c * icoSL i).det = 1 := by
    rw [det_mul, icoSL_spec.2.1, icoSL_spec.2.1, one_mul]
  obtain ⟨m, hm⟩ := icoSL_surjective _ hdet
  have h1 := icoMember_mul_eq ζ hζ h5 c i m hm
  have h2 := icoMember_mul_eq ζ hζ h5 p c m (hm.trans (icoConjugator_spec i))
  rw [isConj_iff]
  refine ⟨(icoMember ζ hζ h5 c)⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, h2, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]

/-- At most nine conjugacy classes: every element is conjugate to a representative. -/
theorem binaryIcosahedralGroup_card_conjClasses_le :
    Nat.card (ConjClasses (binaryIcosahedralGroup ζ hζ h5)) ≤ 9 := by
  have hs : Function.Surjective fun c : Fin 9 =>
      ConjClasses.mk (icoMember ζ hζ h5 (icoClassRepresentative c)) := by
    intro C
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
    refine ⟨icoClass (icoIndex ζ hζ h5 x), ?_⟩
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    have := icoMember_isConj_representative ζ hζ h5 (icoIndex ζ hζ h5 x)
    rwa [icoMember_icoIndex] at this
  have := Nat.card_le_card_of_surjective _ hs
  simpa using this

include h2 h3 in
/-- The binary icosahedral group has exactly nine conjugacy classes. -/
theorem binaryIcosahedralGroup_card_conjClasses :
    Nat.card (ConjClasses (binaryIcosahedralGroup ζ hζ h5)) = 9 :=
  le_antisymm (binaryIcosahedralGroup_card_conjClasses_le ζ hζ h5)
    (le_card_conjClasses_of_orthonormal (binaryIcosahedralIrrep ζ hζ h5 h2)
      (binaryIcosahedralIrrep_orthonormal ζ hζ h5 h2 h3))

include h2 h3 in
/-- Over an algebraically closed field with `2, 3, 5 ≠ 0`, every irreducible
representation of the binary icosahedral group is equivalent to one of the nine
representations `Sym⁰ U, …, Sym⁵ U, U', Sym² U', U ⊗ U'`. -/
theorem binaryIcosahedralIrrep_complete [IsAlgClosed K] {V : Type*} [AddCommGroup V]
    [Module K V] (ρ : Representation K (binaryIcosahedralGroup ζ hζ h5) V) [ρ.IsIrreducible] :
    ∃ r, Nonempty (ρ.Equiv (binaryIcosahedralIrrep ζ hζ h5 h2 r)) := by
  have := invertibleOfNonzero (binaryIcosahedralGroup_card_ne_zero ζ hζ h5 h2 h3)
  have := fun r => binaryIcosahedralIrrep_isIrreducible ζ hζ h5 h2 h3 r
  exact exists_equiv_of_orthonormal_characters (binaryIcosahedralIrrep ζ hζ h5 h2)
    (binaryIcosahedralGroup_card_conjClasses ζ hζ h5 h2 h3)
    (binaryIcosahedralIrrep_orthonormal ζ hζ h5 h2 h3) ρ

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
