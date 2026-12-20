import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateSymmetricPower0
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateSymmetricPower1
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateSymmetricPower2
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateSymmetricPower3
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateSymmetricPower4
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateTwistedSymmetricPower1
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateTwistedSymmetricPower2
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockCertificateKroneckerTwist
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralMultiplicities
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PfaffianSingularPoints

/-!
# Equivariant presentations on a direct sum of the nine model representations

Let `K` be a field with `2, 3, 5 ≠ 0` and `ζ ∈ K` a root of `ζ⁴ + ζ³ + ζ² + ζ + 1`, and let
`G = 2A₅ ⊂ SL₂(K)` be the binary icosahedral group (`binaryIcosahedralGroup`).  The nine
representations `ρ_r` (`r : Fin 9`, in the order `Sym⁰U, …, Sym⁵U, U', Sym²U', U ⊗ U'`)
are the matrix homomorphisms `irrepMatrix r`, the same homomorphisms that define
`binaryIcosahedralIrrep r` (`binaryIcosahedralIrrep_apply`); they act on `irrepIndex r → K`
and have dimension `irrepDim r`.

## Block sums

A list `r : Fin o → Fin 9` of types defines the representation
`V' = ρ_{r 0} ⊕ ⋯ ⊕ ρ_{r (o-1)}` on `(Σ i, irrepIndex (r i)) → K`, acting by the block
diagonal matrix `μ'(g)` (`blockSumMatrix`).  A linear map `N` from binary quartics
`H = Sym⁴U` to skew forms on `V'` is recorded by its five Gram matrices `N_k`, with
`N(x) = ∑ₖ x_k N_k` (`blockForm`).  It is a *block-sum presentation*
(`IsBlockSumPresentation`) when every `N_k` is skew and
`μ'(g)ᵀ N(x) μ'(g) = N(T(g) x)` for every `g ∈ G` and every `x`, where
`T(g) = quarticCoordinateAction g` is the substitution action on quartic coordinates.
Since `T` is a right action, `x ↦ T(g⁻¹) x` is a left action of `G` on `H`, and the
condition says that `N : H → ∧²V'^∨` is `G`-equivariant.

## The rank rule

The block of `N` between summands `i` and `j` is a block in the sense of
`BlockPresentations`; by the kernel-checked certificates `equivariantBlock_*` it vanishes
unless the types are *partners* (`IsBlockPartner`), i.e. one of the unordered pairs
`{1, Sym⁴U}`, `{U, Sym³U}`, `{Sym³U, U'}`, `{Sym²U, Sym²U}`, `{Sym²U, Sym²U'}`,
`{Sym²U', Sym²U'}`, `{Sym³U, Sym³U}`, `{U ⊗ U', U ⊗ U'}`
(`blockSum_entry_eq_zero_of_not_partner`).  The diagonal block of a summand `Sym⁴U`
vanishes as well: the two certified basis tensors of `Hom(H, Sym⁴U ⊗ Sym⁴U)` are symmetric,
and the block is skew.  If `dim V' = 6` and no summand is `Sym⁵U`, the rows of the summands
of one type `s` are then supported on the columns of the partner summands; when those are
fewer than the rows, `det N(x) = 0` for every `x` (`det_eq_zero_of_rows_supported`).

Counting rows and columns through the multiplicities `m_t` of the types
(`blockMultiplicity`) leaves exactly five lists besides `V' = Sym⁵U`
(`blockSumPresentation_rankRule`):
`U ⊕ Sym³U`, `Sym³U ⊕ U'`, `Sym²U ⊕ Sym²U`, `Sym²U ⊕ Sym²U'`, `Sym²U' ⊕ Sym²U'`
(`IsSurvivingBlockType`, read on multiplicities).  For every other list the Pfaffian of
`N(x)` in any ordering of the basis vanishes identically
(`blockSumPresentation_pfaffian_eq_zero`).

## Trust boundary

The block certificates are finite identities over the model `CyclotomicFiveInt` of
`ℤ[ζ₅]`, checked by kernel reduction in the generated modules `BlockCertificate*`; the
symmetry of the two `Sym⁴U` basis tensors is checked here by kernel reduction.  Everything
else is proved symbolically.  Only the elements `g_S = icoMember (icoNext 0 0)` and
`g_T = icoMember (icoNext 1 0)` of `G` are used.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open CyclotomicFiveInt Matrix

/-! ### The nine representations as matrices -/

/-- The index sets of the nine representations are finite types. -/
instance irrepIndex.instFintype : (r : Fin 9) → Fintype (irrepIndex r)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨3, _⟩ => inferInstanceAs (Fintype (Fin 4))
  | ⟨4, _⟩ => inferInstanceAs (Fintype (Fin 5))
  | ⟨5, _⟩ => inferInstanceAs (Fintype (Fin 6))
  | ⟨6, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨7, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨8, _⟩ => inferInstanceAs (Fintype (Fin 2 × Fin 2))
  | ⟨n + 9, h⟩ => absurd h (by omega)

/-- The index sets of the nine representations have decidable equality. -/
instance irrepIndex.instDecidableEq : (r : Fin 9) → DecidableEq (irrepIndex r)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 1))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨3, _⟩ => inferInstanceAs (DecidableEq (Fin 4))
  | ⟨4, _⟩ => inferInstanceAs (DecidableEq (Fin 5))
  | ⟨5, _⟩ => inferInstanceAs (DecidableEq (Fin 6))
  | ⟨6, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨7, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨8, _⟩ => inferInstanceAs (DecidableEq (Fin 2 × Fin 2))
  | ⟨n + 9, h⟩ => absurd h (by omega)

/-- The index set of `ρ_r` has `irrepDim r` elements. -/
theorem card_irrepIndex (r : Fin 9) : Fintype.card (irrepIndex r) = irrepDim r := by
  fin_cases r <;> rfl

/-- The scale `σ_r` relating the model matrix of `ρ_r` to `ρ_r`: `√5ⁿ` for `Sym^n U`,
`(-√5)ⁿ` for `Sym^n U'`, and `√5 · (-√5)` for `U ⊗ U'`. -/
def irrepScale : Fin 9 → CyclotomicFiveInt
  | ⟨0, _⟩ => sqrtFiveModel ^ 0
  | ⟨1, _⟩ => sqrtFiveModel ^ 1
  | ⟨2, _⟩ => sqrtFiveModel ^ 2
  | ⟨3, _⟩ => sqrtFiveModel ^ 3
  | ⟨4, _⟩ => sqrtFiveModel ^ 4
  | ⟨5, _⟩ => sqrtFiveModel ^ 5
  | ⟨6, _⟩ => (-sqrtFiveModel) ^ 1
  | ⟨7, _⟩ => (-sqrtFiveModel) ^ 2
  | ⟨8, _⟩ => sqrtFiveModel * -sqrtFiveModel
  | ⟨n + 9, h⟩ => absurd h (by omega)

/-- The model matrix `σ_r ρ_r(X_i)` over `CyclotomicFiveInt` (`symmetricPowerModel`,
`twistedSymmetricPowerModel`, `kroneckerModel`). -/
def irrepModel : (r : Fin 9) → Fin 120 → Matrix (irrepIndex r) (irrepIndex r) CyclotomicFiveInt
  | ⟨0, _⟩ => symmetricPowerModel 0
  | ⟨1, _⟩ => symmetricPowerModel 1
  | ⟨2, _⟩ => symmetricPowerModel 2
  | ⟨3, _⟩ => symmetricPowerModel 3
  | ⟨4, _⟩ => symmetricPowerModel 4
  | ⟨5, _⟩ => symmetricPowerModel 5
  | ⟨6, _⟩ => twistedSymmetricPowerModel 1
  | ⟨7, _⟩ => twistedSymmetricPowerModel 2
  | ⟨8, _⟩ => kroneckerModel
  | ⟨n + 9, h⟩ => absurd h (by omega)

section Representations

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
  (h2 : (2 : K) ≠ 0)

/-- The nine representations `Sym⁰U, …, Sym⁵U, U', Sym²U', U ⊗ U'` of the binary
icosahedral group as homomorphisms to matrices over `irrepIndex r`. -/
noncomputable def irrepMatrix :
    (r : Fin 9) → binaryIcosahedralGroup ζ hζ h5 →* Matrix (irrepIndex r) (irrepIndex r) K
  | ⟨0, _⟩ => (symmetricPowerHom 0 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5)
  | ⟨1, _⟩ => (symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5)
  | ⟨2, _⟩ => (symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5)
  | ⟨3, _⟩ => (symmetricPowerHom 3 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5)
  | ⟨4, _⟩ => (symmetricPowerHom 4 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5)
  | ⟨5, _⟩ => (symmetricPowerHom 5 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5)
  | ⟨6, _⟩ => (symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2)
  | ⟨7, _⟩ => (symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2)
  | ⟨8, _⟩ => binaryIcosahedralKronecker ζ hζ h5 h2
  | ⟨n + 9, h⟩ => absurd h (by omega)

/-- `binaryIcosahedralIrrep r` acts by the matrices `irrepMatrix r`. -/
theorem binaryIcosahedralIrrep_apply (r : Fin 9) (g : binaryIcosahedralGroup ζ hζ h5)
    (v : irrepIndex r → K) :
    binaryIcosahedralIrrep ζ hζ h5 h2 r g v = irrepMatrix ζ hζ h5 h2 r g *ᵥ v := by
  fin_cases r <;> exact matrixRepresentation_apply _ _ _

/-- At `X_i`, `ρ_r` is `σ_r⁻¹` times the image of the model matrix. -/
theorem irrepMatrix_icoMember (r : Fin 9) (i : Fin 120) :
    irrepMatrix ζ hζ h5 h2 r (icoMember ζ hζ h5 i) =
      (lift ζ hζ (irrepScale r))⁻¹ • (irrepModel r i).map (lift ζ hζ) := by
  fin_cases r
  · exact symmetricPower_icoMember ζ hζ h5 0 (by norm_num) i
  · exact symmetricPower_icoMember ζ hζ h5 1 (by norm_num) i
  · exact symmetricPower_icoMember ζ hζ h5 2 (by norm_num) i
  · exact symmetricPower_icoMember ζ hζ h5 3 (by norm_num) i
  · exact symmetricPower_icoMember ζ hζ h5 4 (by norm_num) i
  · exact symmetricPower_icoMember ζ hζ h5 5 (by norm_num) i
  · exact twistedSymmetricPower_icoMember ζ hζ h5 h2 1 (by norm_num) i
  · exact twistedSymmetricPower_icoMember ζ hζ h5 h2 2 (by norm_num) i
  · exact kronecker_icoMember ζ hζ h5 h2 i

/-- At `X_i`, the quartic coordinate action is `√5⁻⁴` times the image of the model action. -/
theorem quarticCoordinateAction_icoMember (i : Fin 120) :
    quarticCoordinateAction (binaryIcosahedralMatrix ζ hζ h5 (icoMember ζ hζ h5 i)) =
      (lift ζ hζ (sqrtFiveModel ^ 4))⁻¹ •
        (quarticCoordinateAction (Matrix.of (icoElement i))).map (lift ζ hζ) := by
  rw [show binaryIcosahedralMatrix ζ hζ h5 (icoMember ζ hζ h5 i) =
      (sqrtFiveOf ζ)⁻¹ • (Matrix.of (icoElement i)).map (lift ζ hζ) from
      icoElementK_coe ζ hζ h5 i,
    quarticCoordinateAction_smul, quarticCoordinateAction_map, map_pow,
    lift_sqrtFiveModel, inv_pow]

end Representations

/-! ### Blocks of a block-diagonal action -/

section Blocks

variable {K : Type*} [Field K] {o : ℕ} {ι : Fin o → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- The block of `X` between the summands `i` and `j`. -/
def sigmaBlock (X : Matrix (Σ i, ι i) (Σ i, ι i) K) (i j : Fin o) : Matrix (ι i) (ι j) K :=
  Matrix.of fun a b => X ⟨i, a⟩ ⟨j, b⟩

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
/-- Blocks of the Gram matrix are the Gram matrices of the blocks. -/
theorem sigmaBlock_blockForm (N : Fin 5 → Matrix (Σ i, ι i) (Σ i, ι i) K) (x : Fin 5 → K)
    (i j : Fin o) :
    sigmaBlock (blockForm N x) i j = blockForm (fun k => sigmaBlock (N k) i j) x := by
  ext a b
  simp [sigmaBlock, blockForm, Matrix.sum_apply]

omit [∀ i, DecidableEq (ι i)] in
/-- The block `(i, j)` of `Pᵀ X Q` for block-diagonal `P`, `Q` is `P_iᵀ X_ij Q_j`. -/
theorem sigmaBlock_transpose_mul_mul (P Q : ∀ i, Matrix (ι i) (ι i) K)
    (X : Matrix (Σ i, ι i) (Σ i, ι i) K) (i j : Fin o) :
    sigmaBlock ((blockDiagonal' P)ᵀ * X * blockDiagonal' Q) i j =
      (P i)ᵀ * sigmaBlock X i j * Q j := by
  have hL : ∀ (Y : Matrix (Σ i, ι i) (Σ i, ι i) K) i a q,
      ((blockDiagonal' P)ᵀ * Y) ⟨i, a⟩ q = ∑ a', P i a' a * Y ⟨i, a'⟩ q := by
    intro Y i a q
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [blockDiagonal'_apply_eq]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [transpose_apply, blockDiagonal'_apply_ne _ _ _ hi', zero_mul]
    · simp
  have hR : ∀ (Y : Matrix (Σ i, ι i) (Σ i, ι i) K) p j b,
      (Y * blockDiagonal' Q) p ⟨j, b⟩ = ∑ b', Y p ⟨j, b'⟩ * Q j b' b := by
    intro Y p j b
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp [blockDiagonal'_apply_eq]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [blockDiagonal'_apply_ne _ _ _ hj', mul_zero]
    · simp
  ext a b
  simp only [sigmaBlock, Matrix.of_apply, hR, hL, Matrix.mul_apply, transpose_apply]

end Blocks

/-! ### Partners and the vanishing of blocks -/

/-- The unordered pairs of types `{s, t}` with `Hom_G(H, ρ_s ⊗ ρ_t) ≠ 0` among the pairs
occurring in a six-dimensional representation, other than `{Sym⁴U, Sym⁴U}` and
`{Sym⁵U, Sym⁵U}`. -/
def blockPartnerPairs : List (Fin 9 × Fin 9) :=
  [(0, 4), (1, 3), (3, 6), (2, 2), (2, 7), (7, 7), (3, 3), (8, 8)]

/-- `s` and `t` are partners: `{s, t}` is one of `blockPartnerPairs`. -/
def IsBlockPartner (s t : Fin 9) : Prop :=
  (s, t) ∈ blockPartnerPairs ∨ (t, s) ∈ blockPartnerPairs

/-- Partnership is decidable. -/
instance : DecidableRel IsBlockPartner := fun _ _ => instDecidableOr

/-- Being partners is symmetric. -/
theorem isBlockPartner_comm {s t : Fin 9} : IsBlockPartner s t ↔ IsBlockPartner t s :=
  Or.comm

section Vanishing

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)

/-- The block condition at the model element `X_m`, as in the certificates. -/
def IsModelBlockFixed {s t : Fin 9} (M : Fin 5 → Matrix (irrepIndex s) (irrepIndex t) K)
    (m : Fin 120) : Prop :=
  ∀ x, ((lift ζ hζ (irrepScale s))⁻¹ • (irrepModel s m).map (lift ζ hζ))ᵀ * blockForm M x *
      ((lift ζ hζ (irrepScale t))⁻¹ • (irrepModel t m).map (lift ζ hζ)) =
    blockForm M (((lift ζ hζ (sqrtFiveModel ^ 4))⁻¹ •
      (quarticCoordinateAction (Matrix.of (icoElement m))).map (lift ζ hζ)) *ᵥ x)

set_option maxHeartbeats 2000000 in
include h5 h2 h3 in
/-- **Vanishing of non-partner blocks.**  For types `s ≤ t` that are not partners, with
`s ≠ Sym⁵U`, `{s, t} ≠ {Sym⁴U, Sym⁴U}`, and `d_s + d_t ≤ 6` or `s = t`, a block between
`ρ_s` and `ρ_t` fixed by `g_S` and `g_T` vanishes.  The proof reads the certificate
`equivariantBlock_*` of the pair, whose basis is empty. -/
theorem modelBlock_eq_zero (s t : Fin 9) (hst : s ≤ t) (hp : ¬ IsBlockPartner s t)
    (h44 : ¬ (s = 4 ∧ t = 4)) (hdim : irrepDim s + irrepDim t ≤ 6 ∨ s = t) (hs5 : s ≠ 5)
    (M : Fin 5 → Matrix (irrepIndex s) (irrepIndex t) K)
    (hS : IsModelBlockFixed ζ hζ M (icoNext 0 0)) (hT : IsModelBlockFixed ζ hζ M (icoNext 1 0)) :
    ∀ k a b, M k a b = 0 := by
  unfold IsModelBlockFixed at hS hT
  fin_cases s <;> fin_cases t
  all_goals try (exfalso; revert hst hp h44 hdim hs5; decide)
  all_goals intro k a b
  all_goals first
    | exact (equivariantBlock_symmetricPower0SymmetricPower0 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower0SymmetricPower1 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower0SymmetricPower2 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower0SymmetricPower3 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower0TwistedSymmetricPower1 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower0TwistedSymmetricPower2 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower0KroneckerTwist h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower1SymmetricPower1 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower1SymmetricPower2 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower1TwistedSymmetricPower1 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower1TwistedSymmetricPower2 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower1KroneckerTwist h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_symmetricPower2TwistedSymmetricPower1 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_twistedSymmetricPower1TwistedSymmetricPower1 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_twistedSymmetricPower1TwistedSymmetricPower2 h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)
    | exact (equivariantBlock_twistedSymmetricPower1KroneckerTwist h2 h3 h5 ζ hζ M hS hT).elim fun _ hc => (hc k a b).trans (Fin.sum_univ_zero _)

/-- The two certified basis tensors of `Hom(H, Sym⁴U ⊗ Sym⁴U)` are symmetric. -/
theorem symmetricPower4SymmetricPower4_basis_symmetric :
    ∀ (j : Fin 2) (k : Fin 5) (a b : Fin (4 + 1)),
      blockBasis symmetricPower4SymmetricPower4Positions symmetricPower4SymmetricPower4Basis j
          (k, a, b) =
        blockBasis symmetricPower4SymmetricPower4Positions symmetricPower4SymmetricPower4Basis j
          (k, b, a) := by
  decide +kernel

include h5 h2 h3 in
/-- A skew block of `Sym⁴U` against itself fixed by `g_S` and `g_T` vanishes. -/
theorem modelBlock_four_eq_zero (s : Fin 9) (hs : s = 4)
    (M : Fin 5 → Matrix (irrepIndex s) (irrepIndex s) K) (hskew : ∀ k a b, M k a b = -M k b a)
    (hS : IsModelBlockFixed ζ hζ M (icoNext 0 0)) (hT : IsModelBlockFixed ζ hζ M (icoNext 1 0)) :
    ∀ k a b, M k a b = 0 := by
  subst hs
  unfold IsModelBlockFixed at hS hT
  obtain ⟨c, hc⟩ := equivariantBlock_symmetricPower4SymmetricPower4 h2 h3 h5 ζ hζ M hS hT
  intro k a b
  have hba : M k b a = M k a b := by
    refine (hc k b a).trans (Eq.trans ?_ (hc k a b).symm)
    simp only [symmetricPower4SymmetricPower4_basis_symmetric _ k b a]
  have h2M : (2 : K) * M k a b = 0 := by linear_combination hskew k a b - hba
  exact (mul_eq_zero.1 h2M).resolve_left h2

end Vanishing

/-! ### Block-sum presentations -/

section BlockSum

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {o : ℕ} (r : Fin o → Fin 9)

/-- The block diagonal matrix of `g` on `V' = ⊕ᵢ ρ_{r i}`. -/
noncomputable def blockSumMatrix (g : binaryIcosahedralGroup ζ hζ h5) :
    Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K :=
  blockDiagonal' fun i => irrepMatrix ζ hζ h5 h2 (r i) g

/-- `N : H → ∧²V'^∨` on `V' = ⊕ᵢ ρ_{r i}`, recorded by its Gram matrices `N_k`, is
equivariant: every `N_k` is skew and `μ'(g)ᵀ N(x) μ'(g) = N(T(g) x)` for all `g ∈ G` and
all quartic coordinates `x`. -/
def IsBlockSumPresentation (N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K) :
    Prop :=
  (∀ k, (N k)ᵀ = -N k) ∧
    ∀ (g : binaryIcosahedralGroup ζ hζ h5) (x : Fin 5 → K),
      (blockSumMatrix ζ hζ h5 h2 r g)ᵀ * blockForm N x * blockSumMatrix ζ hζ h5 h2 r g =
        blockForm N (quarticCoordinateAction (binaryIcosahedralMatrix ζ hζ h5 g) *ᵥ x)

/-- The number of summands of type `t`. -/
def blockMultiplicity (t : Fin 9) : ℕ :=
  (Finset.univ.filter fun i => r i = t).card

/-- The multiplicity vectors of `U ⊕ Sym³U`, `Sym³U ⊕ U'`, `Sym²U ⊕ Sym²U`,
`Sym²U ⊕ Sym²U'` and `Sym²U' ⊕ Sym²U'`. -/
def IsSurvivingBlockType (m : Fin 9 → ℕ) : Prop :=
  m = ![0, 1, 0, 1, 0, 0, 0, 0, 0] ∨ m = ![0, 0, 0, 1, 0, 0, 1, 0, 0] ∨
    m = ![0, 0, 2, 0, 0, 0, 0, 0, 0] ∨ m = ![0, 0, 1, 0, 0, 0, 0, 1, 0] ∨
    m = ![0, 0, 0, 0, 0, 0, 0, 2, 0]

variable {r}

/-- In a six-dimensional block sum, two distinct summands have dimensions adding to at most
six. -/
theorem irrepDim_add_le_of_ne (hdim : ∑ i, irrepDim (r i) = 6) {i j : Fin o} (hij : i ≠ j) :
    irrepDim (r i) + irrepDim (r j) ≤ 6 := by
  rw [← hdim, ← Finset.sum_pair (f := fun l => irrepDim (r l)) hij]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A six-dimensional block sum with a summand `Sym⁵U` is `Sym⁵U` alone. -/
theorem eq_symmetricPower5_of_mem (hdim : ∑ i, irrepDim (r i) = 6) {i : Fin o} (hi : r i = 5) :
    o = 1 ∧ ∀ j, r j = 5 := by
  have hpos : ∀ t, 1 ≤ irrepDim t := by decide
  have hrest : ∀ j, j ≠ i → False := by
    intro j hj
    have := irrepDim_add_le_of_ne hdim hj
    rw [hi] at this
    have := hpos (r j)
    simp [irrepDim] at *
    omega
  have hsub : ∀ j, j = i := fun j => by_contra fun h => hrest j h
  refine ⟨?_, fun j => hsub j ▸ hi⟩
  have : Fintype.card (Fin o) = 1 := Fintype.card_eq_one_iff.2 ⟨i, hsub⟩
  simpa using this

variable (r)

/-- The block `(i, j)` of a block-sum presentation satisfies the model block condition at
every `X_m`. -/
theorem isModelBlockFixed_sigmaBlock
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N) (i j : Fin o) (m : Fin 120) :
    IsModelBlockFixed ζ hζ (fun k => sigmaBlock (N k) i j) m := by
  intro x
  have h := congrArg (fun X => sigmaBlock X i j) (hN.2 (icoMember ζ hζ h5 m) x)
  simp only [blockSumMatrix, sigmaBlock_transpose_mul_mul, sigmaBlock_blockForm,
    irrepMatrix_icoMember, quarticCoordinateAction_icoMember] at h
  exact h

include h3 in
/-- **Support of a block-sum presentation.**  If `dim V' = 6` and no summand is `Sym⁵U`, the
entry of every `N_k` between summands of non-partner types vanishes. -/
theorem blockSum_entry_eq_zero_of_not_partner (hdim : ∑ i, irrepDim (r i) = 6)
    (h5r : ∀ i, r i ≠ 5)
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N) (i j : Fin o) (hp : ¬ IsBlockPartner (r i) (r j))
    (k : Fin 5) (a : irrepIndex (r i)) (b : irrepIndex (r j)) : N k ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  have hskewN : ∀ k p q, N k p q = -N k q p := fun k p q => by
    have := congrFun (congrFun (hN.1 k) q) p
    rw [transpose_apply, Matrix.neg_apply] at this
    exact this
  -- the case of a pair of summands with `r i ≤ r j`
  have key : ∀ (i j : Fin o), r i ≤ r j → ¬ IsBlockPartner (r i) (r j) →
      ∀ k a b, N k ⟨i, a⟩ ⟨j, b⟩ = 0 := by
    intro i j hle hp k a b
    by_cases h44 : r i = 4 ∧ r j = 4
    · have hij : i = j := by
        by_contra hij
        have := irrepDim_add_le_of_ne hdim hij
        rw [h44.1, h44.2] at this
        simp [irrepDim] at this
      subst hij
      exact modelBlock_four_eq_zero ζ hζ h5 h2 h3 (r i) h44.1 (fun k => sigmaBlock (N k) i i)
        (fun k a b => hskewN k _ _) (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i i _)
        (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i i _) k a b
    · have hdim' : irrepDim (r i) + irrepDim (r j) ≤ 6 ∨ r i = r j := by
        by_cases hij : i = j
        · exact Or.inr (by rw [hij])
        · exact Or.inl (irrepDim_add_le_of_ne hdim hij)
      exact modelBlock_eq_zero ζ hζ h5 h2 h3 (r i) (r j) hle hp h44 hdim' (h5r i)
        (fun k => sigmaBlock (N k) i j) (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i j _)
        (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i j _) k a b
  rcases le_total (r i) (r j) with hle | hle
  · exact key i j hle hp k a b
  · rw [hskewN, key j i hle (fun h => hp (isBlockPartner_comm.1 h)) k b a, neg_zero]

end BlockSum

/-! ### The rank rule -/

/-- **Rank rule.**  If the rows in `rows` of a square matrix are supported on the columns in
`cols` and `|cols| < |rows|`, the determinant vanishes: every permutation sends some row of
`rows` to a column outside `cols`. -/
theorem det_eq_zero_of_rows_supported {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (rows cols : Finset ι) (hcard : cols.card < rows.card)
    (hsupp : ∀ i ∈ rows, ∀ j ∉ cols, M i j = 0) : M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi, hc⟩ : ∃ i ∈ rows, σ.symm i ∉ cols := by
    by_contra h
    have h' : ∀ i ∈ rows, σ.symm i ∈ cols := fun i hi => by_contra fun hc => h ⟨i, hi, hc⟩
    have := Finset.card_le_card_of_injOn σ.symm (by intro i hi; exact h' i hi)
      σ.symm.injective.injOn
    omega
  rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) (by simp [hsupp i hi _ hc]), smul_zero]

section RankRule

variable {o : ℕ} (r : Fin o → Fin 9)

/-- The summand coordinates whose summand type satisfies `Q` number
`∑_t [Q t] m_t d_t`. -/
theorem card_filter_type (Q : Fin 9 → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : Σ i, irrepIndex (r i) => Q (r p.1)).card =
      ∑ t, if Q t then blockMultiplicity r t * irrepDim t else 0 := by
  have h1 : (Finset.univ.filter fun p : Σ i, irrepIndex (r i) => Q (r p.1)).card =
      ∑ i, if Q (r i) then irrepDim (r i) else 0 := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [Finset.sum_const, Finset.card_univ, card_irrepIndex]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
    Finset.sum_const, smul_eq_mul, blockMultiplicity]
  split_ifs <;> ring

/-- The dimension of the block sum is `∑_t m_t d_t`. -/
theorem sum_irrepDim_eq (hdim : ∑ i, irrepDim (r i) = 6) :
    ∑ t, blockMultiplicity r t * irrepDim t = 6 := by
  rw [← hdim, ← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
    Finset.sum_const, smul_eq_mul, blockMultiplicity]

/-- A function on `Fin 9` equals a vector of nine values exactly when it agrees with it at
every index. -/
theorem eq_vecNine_iff (m : Fin 9 → ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    m = ![a0, a1, a2, a3, a4, a5, a6, a7, a8] ↔ m 0 = a0 ∧ m 1 = a1 ∧ m 2 = a2 ∧ m 3 = a3 ∧
      m 4 = a4 ∧ m 5 = a5 ∧ m 6 = a6 ∧ m 7 = a7 ∧ m 8 = a8 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    funext t; fin_cases t <;> simp [*]

/-- The arithmetic of the rank rule: a multiplicity vector of total dimension six with no
`Sym⁵U` either is one of the five surviving types, or has a type whose rows outnumber the
columns of its partners: `m₀ > 5 m₄` (type `1`), `5 m₄ > m₀` (type `Sym⁴U`),
`2 m_U > 4 m_{Sym³U}` (type `U`) or `2 m_{U'} > 4 m_{Sym³U}` (type `U'`). -/
theorem surviving_or_rank_drop (m : Fin 9 → ℕ)
    (hdim : ∑ t, m t * irrepDim t = 6) (h5 : m 5 = 0) :
    IsSurvivingBlockType m ∨ 5 * m 4 < m 0 ∨ m 0 < 5 * m 4 ∨ 4 * m 3 < 2 * m 1 ∨
      4 * m 3 < 2 * m 6 := by
  have hd : m 0 + m 1 * 2 + m 2 * 3 + m 3 * 4 + m 4 * 5 + m 5 * 6 + m 6 * 2 + m 7 * 3 +
      m 8 * 4 = 6 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at hdim
    simpa [irrepDim, add_assoc] using hdim
  rcases lt_trichotomy (5 * m 4) (m 0) with h04 | h04 | h04
  · exact Or.inr (Or.inl h04)
  swap
  · exact Or.inr (Or.inr (Or.inl h04))
  rcases lt_or_ge (4 * m 3) (2 * m 1) with h1 | h1
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  rcases lt_or_ge (4 * m 3) (2 * m 6) with h6 | h6
  · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))
  left
  simp only [IsSurvivingBlockType, eq_vecNine_iff]
  rcases (by omega : m 3 = 0 ∨ m 3 = 1) with h3 | h3
  · have : m 1 = 0 ∧ m 6 = 0 ∧ m 8 = 0 ∧ m 4 = 0 ∧ m 0 = 0 := by omega
    rcases (by omega : (m 2 = 2 ∧ m 7 = 0) ∨ (m 2 = 1 ∧ m 7 = 1) ∨ (m 2 = 0 ∧ m 7 = 2)) with
      h | h | h
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; omega
  · have : m 2 = 0 ∧ m 7 = 0 ∧ m 8 = 0 ∧ m 4 = 0 ∧ m 0 = 0 := by omega
    rcases (by omega : (m 1 = 1 ∧ m 6 = 0) ∨ (m 1 = 0 ∧ m 6 = 1)) with h | h
    · left; omega
    · right; left; omega

/-- The partner columns of the types `1`, `U`, `Sym⁴U` and `U'` number `5 m₄`, `4 m_{Sym³U}`,
`m₀` and `4 m_{Sym³U}`. -/
theorem partner_columns (m : Fin 9 → ℕ) :
    (∑ t, if IsBlockPartner 0 t then m t * irrepDim t else 0) = m 4 * 5 ∧
      (∑ t, if IsBlockPartner 1 t then m t * irrepDim t else 0) = m 3 * 4 ∧
      (∑ t, if IsBlockPartner 4 t then m t * irrepDim t else 0) = m 0 ∧
      (∑ t, if IsBlockPartner 6 t then m t * irrepDim t else 0) = m 3 * 4 := by
  simp only [Fin.sum_univ_castSucc]
  simp [IsBlockPartner, blockPartnerPairs, irrepDim]

end RankRule

section Trichotomy

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {o : ℕ} (r : Fin o → Fin 9)

include h3 in
/-- **The rank rule for block-sum presentations.**  Let `V' = ⊕ᵢ ρ_{r i}` have dimension six
and let `N` be a block-sum presentation on it.  Then `V' = Sym⁵U`, or the multiplicities of
the types are those of `U ⊕ Sym³U`, `Sym³U ⊕ U'`, `Sym²U ⊕ Sym²U`, `Sym²U ⊕ Sym²U'` or
`Sym²U' ⊕ Sym²U'`, or `det N(x) = 0` for every `x`. -/
theorem blockSumPresentation_rankRule (hdim : ∑ i, irrepDim (r i) = 6)
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N) :
    (o = 1 ∧ ∀ i, r i = 5) ∨ IsSurvivingBlockType (blockMultiplicity r) ∨
      ∀ x, (blockForm N x).det = 0 := by
  by_cases h5r : ∃ i, r i = 5
  · obtain ⟨i, hi⟩ := h5r
    exact Or.inl (eq_symmetricPower5_of_mem hdim hi)
  have h5r' : ∀ i, r i ≠ 5 := fun i hi => h5r ⟨i, hi⟩
  have hm5 : blockMultiplicity r 5 = 0 := by
    simp [blockMultiplicity, h5r']
  rcases surviving_or_rank_drop (blockMultiplicity r) (sum_irrepDim_eq r hdim) hm5 with h | h
  · exact Or.inr (Or.inl h)
  right; right
  intro x
  -- the rows of the summands of type `s` are supported on the columns of partner summands
  have drop : ∀ s,
      (∑ t, if IsBlockPartner s t then blockMultiplicity r t * irrepDim t else 0) <
        blockMultiplicity r s * irrepDim s → (blockForm N x).det = 0 := by
    intro s hlt
    have hrows := card_filter_type r (fun t => t = s)
    have hcols := card_filter_type r (fun t => IsBlockPartner s t)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrows hcols
    refine det_eq_zero_of_rows_supported _
      (Finset.univ.filter fun p : Σ i, irrepIndex (r i) => r p.1 = s)
      (Finset.univ.filter fun p : Σ i, irrepIndex (r i) => IsBlockPartner s (r p.1))
      (by rw [hrows, hcols]; exact hlt) fun p hp q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    simp only [blockForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [blockSum_entry_eq_zero_of_not_partner ζ hζ h5 h2 h3 r hdim h5r' hN i j
      (by rw [hp]; exact hq) k a b, mul_zero]
  obtain ⟨c0, c1, c4, c6⟩ := partner_columns (blockMultiplicity r)
  have d : irrepDim 0 = 1 ∧ irrepDim 1 = 2 ∧ irrepDim 4 = 5 ∧ irrepDim 6 = 2 := by decide
  rcases h with h | h | h | h
  · exact drop 0 (by rw [c0, d.1]; omega)
  · exact drop 4 (by rw [c4, d.2.2.1]; omega)
  · exact drop 1 (by rw [c1, d.2.1]; omega)
  · exact drop 6 (by rw [c6, d.2.2.2]; omega)

include h3 in
/-- **Pfaffians of the non-surviving block sums.**  In the situation of
`blockSumPresentation_rankRule`, unless `V' = Sym⁵U` or `V'` has one of the five surviving
types, the Pfaffian of `N(x)` vanishes for every `x` in every ordering `e` of the basis of
`V'`; so every non-zero `x₀` is a singular point of the cubic `x ↦ Pf N(x)`. -/
theorem blockSumPresentation_pfaffian_eq_zero (hdim : ∑ i, irrepDim (r i) = 6)
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N) (hV : ¬ (o = 1 ∧ ∀ i, r i = 5))
    (hsurv : ¬ IsSurvivingBlockType (blockMultiplicity r)) (e : (Σ i, irrepIndex (r i)) ≃ Fin 6) :
    (∀ x, pfaffianSix (reindex e e (blockForm N x)) = 0) ∧
      ∀ x₀ : Fin 5 → K, x₀ ≠ 0 →
        IsSingularPoint (fun x => pfaffianSix (reindex e e (blockForm N x))) x₀ := by
  have hdet : ∀ x, (blockForm N x).det = 0 := by
    rcases blockSumPresentation_rankRule ζ hζ h5 h2 h3 r hdim hN with h | h | h
    · exact absurd h hV
    · exact absurd h hsurv
    · exact h
  have hPf : ∀ x, pfaffianSix (reindex e e (blockForm N x)) = 0 := by
    intro x
    have hskew : ∀ p q, blockForm N x q p = -blockForm N x p q := by
      intro p q
      simp only [blockForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun (hN.1 k) p) q
      rw [transpose_apply, Matrix.neg_apply] at this
      rw [this, mul_neg]
    have hdiag : ∀ p, blockForm N x p p = 0 := by
      intro p
      have h := hskew p p
      have h2M : (2 : K) * blockForm N x p p = 0 := by linear_combination h
      exact (mul_eq_zero.1 h2M).resolve_left h2
    have hsq := det_eq_pfaffianSix_sq (reindex e e (blockForm N x))
      (fun i j => by simp only [reindex_apply, submatrix_apply]; exact hskew _ _)
      (fun i => by simp only [reindex_apply, submatrix_apply]; exact hdiag _)
    rw [det_reindex_self, hdet] at hsq
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq.symm
  exact ⟨hPf, fun x₀ hx₀ => isSingularPoint_of_eq_zero _ hPf x₀ hx₀⟩

end Trichotomy


end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
