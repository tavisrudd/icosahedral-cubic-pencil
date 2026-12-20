import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralCharacterTable

/-!
# Multiplicities of the irreducible representations of the binary icosahedral group

Let `K` be a field with `2, 3, 5 ≠ 0`, `ζ ∈ K` a root of `ζ⁴ + ζ³ + ζ² + ζ + 1`, and
`G = binaryIcosahedralGroup ζ hζ h5`, with the nine representations
`binaryIcosahedralIrrep r` (`Sym⁰ U, …, Sym⁵ U, U', Sym² U', U ⊗ U'`) of dimensions
`irrepDim r = 1, 2, 3, 4, 5, 6, 2, 3, 4`.  For a finite-dimensional representation `σ` of
`G` on `V` write `m_r = dim_K Hom_G(binaryIcosahedralIrrep r, σ)`.

* `finrank_eq_sum_multiplicity`: `dim V = ∑_r m_r · irrepDim r` as an identity in `K`.  The
  character of `σ` is `∑_r ⟪χ_σ, χ_r⟫ χ_r` (the nine characters are orthonormal and as many
  as the conjugacy classes, `character_eq_sum_of_orthonormal`), and `⟪χ_σ, χ_r⟫ = m_r` in
  `K` (`Representation.card_inv_mul_sum_char_mul_char_eq_finrank`); evaluate at `1`.
* `finrank_eq_sum_multiplicity_of_charZero`: in characteristic `0` the same identity holds
  in `ℕ`.  In characteristic `p ≥ 7` the first statement gives it only modulo `p`.
* `binaryIcosahedralIrrep_central`: the central element `-1 = X₆` acts on representation `r`
  by the sign `irrepCentralSign r = 1, -1, 1, -1, 1, -1, -1, 1, 1`.
* `multiplicity_eq_zero_of_central`: if `-1` acts on `V` by a scalar `ε` different from
  `irrepCentralSign r`, then `m_r = 0`.
* `sixDimensional_multiplicities_of_charZero`: in characteristic `0`, a six-dimensional `V`
  on which `-1` acts by `-1` has `2 m_U + 4 m_{Sym³U} + 6 m_{Sym⁵U} + 2 m_{U'} = 6` and no
  other constituent; one on which `-1` acts by `1` has
  `m_1 + 3 m_{Sym²U} + 5 m_{Sym⁴U} + 3 m_{Sym²U'} + 4 m_{U⊗U'} = 6` and no other constituent.

No hypothesis that `K` is algebraically closed is needed.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open CyclotomicFiveInt Matrix Module

/-- The dimensions of the nine representations. -/
def irrepDim : Fin 9 → ℕ := ![1, 2, 3, 4, 5, 6, 2, 3, 4]

/-- The index sets of the nine representations are finite. -/
instance irrepIndex.instFinite (r : Fin 9) : Finite (irrepIndex r) := by
  fin_cases r
  all_goals first
    | exact (inferInstance : Finite (Fin 1)) | exact (inferInstance : Finite (Fin 2))
    | exact (inferInstance : Finite (Fin 3)) | exact (inferInstance : Finite (Fin 4))
    | exact (inferInstance : Finite (Fin 5)) | exact (inferInstance : Finite (Fin 6))
    | exact (inferInstance : Finite (Fin 2 × Fin 2))

/-- The value of each character on the class of the identity is its dimension. -/
theorem characterValue_identity :
    ∀ r, characterValue r (icoClass 0) = ⟨irrepDim r, 0, 0, 0⟩ := by
  decide +kernel

/-- `Sym^n` sends `-1` to `(-1)ⁿ`. -/
theorem symmetricPowerHom_neg_one {R : Type*} [CommRing R] (n : ℕ) (hn : n ≤ 5) :
    symmetricPowerHom n hn (-1 : Matrix (Fin 2) (Fin 2) R) = (-1 : R) ^ n • 1 := by
  rw [symmetricPowerHom_apply, transpose_neg, transpose_one,
    show (-1 : Matrix (Fin 2) (Fin 2) R) = (-1 : R) • 1 by simp,
    binarySubstitution_smul_of_le_five n hn, binarySubstitution_one_of_le_five n hn]

/-- A matrix representation on which `g` acts by the matrix `c • 1` acts by `c`. -/
theorem matrixRepresentation_apply_of_eq_smul {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    {F : Type*} [Field F] (μ : G →* Matrix ι ι F) (g : G) (c : F) (h : μ g = c • 1)
    (v : ι → F) : matrixRepresentation μ g v = c • v := by
  rw [matrixRepresentation_apply, h, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The sign by which the central element `-1` acts on each of the nine representations. -/
def irrepCentralSign (K : Type*) [Field K] : Fin 9 → K := ![1, -1, 1, -1, 1, -1, -1, 1, 1]

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include hζ

/-- The element `X₆` is the central element `-1`. -/
theorem icoMember_six : ((icoMember ζ hζ h5 6 : binaryIcosahedralGroup ζ hζ h5) :
    SpecialLinearGroup (Fin 2) K) = -1 :=
  icoElementK_minus ζ hζ h5

/-- `-1` acts on representation `r` by `irrepCentralSign r`. -/
theorem binaryIcosahedralIrrep_central (r : Fin 9) (v : irrepIndex r → K) :
    binaryIcosahedralIrrep ζ hζ h5 h2 r (icoMember ζ hζ h5 6) v = irrepCentralSign K r • v := by
  have hU : binaryIcosahedralMatrix ζ hζ h5 (icoMember ζ hζ h5 6) = -1 := by
    simp only [binaryIcosahedralMatrix, MonoidHom.comp_apply, Subgroup.coe_subtype,
      SpecialLinearGroup.coeMonoidHom_apply, icoMember_six, SpecialLinearGroup.coe_neg,
      SpecialLinearGroup.coe_one]
  have hU' : binaryIcosahedralTwistMatrix ζ hζ h5 h2 (icoMember ζ hζ h5 6) = -1 := by
    simp only [binaryIcosahedralTwistMatrix, MonoidHom.comp_apply,
      SpecialLinearGroup.coeMonoidHom_apply, binaryIcosahedralTwist_icoMember ζ hζ h5 h2,
      icoElementK_minus (ζ ^ 2) (zeta_sq_root ζ hζ) h5, SpecialLinearGroup.coe_neg,
      SpecialLinearGroup.coe_one]
  have hK : binaryIcosahedralKronecker ζ hζ h5 h2 (icoMember ζ hζ h5 6) = irrepCentralSign K 8 • 1 := by
    simp only [binaryIcosahedralKronecker, MonoidHom.coe_mk, OneHom.coe_mk, hU, hU']
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, irrepCentralSign, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
  fin_cases r
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 0 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU, symmetricPowerHom_neg_one]; simp [irrepCentralSign]) v
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU, symmetricPowerHom_neg_one]; simp [irrepCentralSign, pow_succ])
          v
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU, symmetricPowerHom_neg_one]; simp [irrepCentralSign, pow_succ])
          v
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 3 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU, symmetricPowerHom_neg_one]; simp [irrepCentralSign, pow_succ])
          v
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 4 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU, symmetricPowerHom_neg_one]; simp [irrepCentralSign, pow_succ])
          v
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 5 (by norm_num)).comp (binaryIcosahedralMatrix ζ hζ h5))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU, symmetricPowerHom_neg_one]; simp [irrepCentralSign, pow_succ])
          v
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 1 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU', symmetricPowerHom_neg_one]; simp [irrepCentralSign, pow_succ])
          v
  · exact matrixRepresentation_apply_of_eq_smul
        ((symmetricPowerHom 2 (by norm_num)).comp (binaryIcosahedralTwistMatrix ζ hζ h5 h2))
      (icoMember ζ hζ h5 6) _
          (by rw [MonoidHom.comp_apply, hU', symmetricPowerHom_neg_one]; simp [irrepCentralSign, pow_succ])
          v
  · exact matrixRepresentation_apply_of_eq_smul (binaryIcosahedralKronecker ζ hζ h5 h2)
      (icoMember ζ hζ h5 6) _ (hK) v

/-- If `-1` acts on `V` by a scalar `ε ≠ irrepCentralSign r`, then `Hom_G(r, V) = 0`. -/
theorem multiplicity_eq_zero_of_central {V : Type*} [AddCommGroup V] [Module K V]
    (σ : Representation K (binaryIcosahedralGroup ζ hζ h5) V) (ε : K)
    (hε : ∀ w, σ (icoMember ζ hζ h5 6) w = ε • w) (r : Fin 9) (hr : irrepCentralSign K r ≠ ε) :
    finrank K (Representation.IntertwiningMap (binaryIcosahedralIrrep ζ hζ h5 h2 r) σ) = 0 := by
  have hz : ∀ f : Representation.IntertwiningMap (binaryIcosahedralIrrep ζ hζ h5 h2 r) σ,
      f = 0 := by
    intro f
    apply Representation.IntertwiningMap.ext
    ext v
    have h := Representation.IntertwiningMap.isIntertwining _ _ f (icoMember ζ hζ h5 6) v
    rw [binaryIcosahedralIrrep_central ζ hζ h5 h2 r v, hε, map_smul] at h
    have h' : (irrepCentralSign K r - ε) • f v = 0 := by rw [sub_smul, h, sub_self]
    have := (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hr)
    simpa using this
  have : Subsingleton (Representation.IntertwiningMap (binaryIcosahedralIrrep ζ hζ h5 h2 r) σ) :=
    ⟨fun f g => (hz f).trans (hz g).symm⟩
  exact Module.finrank_zero_of_subsingleton

include h3 in
/-- `dim V = ∑_r m_r · irrepDim r` in `K`, with `m_r = dim Hom_G(binaryIcosahedralIrrep r, V)`. -/
theorem finrank_eq_sum_multiplicity {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (σ : Representation K (binaryIcosahedralGroup ζ hζ h5) V) :
    (finrank K V : K) = ∑ r, (finrank K
      (Representation.IntertwiningMap (binaryIcosahedralIrrep ζ hζ h5 h2 r) σ) :
          K) * irrepDim r := by
  have := invertibleOfNonzero (binaryIcosahedralGroup_card_ne_zero ζ hζ h5 h2 h3)
  have h := character_eq_sum_of_orthonormal (binaryIcosahedralIrrep ζ hζ h5 h2)
    (binaryIcosahedralGroup_card_conjClasses ζ hζ h5 h2 h3)
    (binaryIcosahedralIrrep_orthonormal ζ hζ h5 h2 h3) σ 1
  rw [Representation.char_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  congr 1
  rw [← icoMember_zero ζ hζ h5, binaryIcosahedralIrrep_character ζ hζ h5 h2,
    characterValue_identity]
  simp [lift_apply]

include h3 in
/-- In characteristic `0`, `dim V = ∑_r m_r · irrepDim r` in `ℕ`. -/
theorem finrank_eq_sum_multiplicity_of_charZero [CharZero K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (σ : Representation K (binaryIcosahedralGroup ζ hζ h5) V) :
    finrank K V = ∑ r, finrank K
      (Representation.IntertwiningMap (binaryIcosahedralIrrep ζ hζ h5 h2 r) σ) * irrepDim r := by
  have h := finrank_eq_sum_multiplicity ζ hζ h5 h2 h3 σ
  exact_mod_cast h

include h3 in
/-- In characteristic `0`, the constituents of a six-dimensional representation on which
`-1` acts by a scalar: for the scalar `-1`, `2 m_U + 4 m_{Sym³U} + 6 m_{Sym⁵U} + 2 m_{U'} = 6`
and the other five multiplicities vanish; for the scalar `1`,
`m_1 + 3 m_{Sym²U} + 5 m_{Sym⁴U} + 3 m_{Sym²U'} + 4 m_{U⊗U'} = 6` and the other four vanish. -/
theorem sixDimensional_multiplicities_of_charZero [CharZero K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (σ : Representation K (binaryIcosahedralGroup ζ hζ h5) V) (hV : finrank K V = 6) :
    let m : Fin 9 → ℕ := fun r =>
      finrank K (Representation.IntertwiningMap (binaryIcosahedralIrrep ζ hζ h5 h2 r) σ)
    ((∀ w, σ (icoMember ζ hζ h5 6) w = -w) →
      2 * m 1 + 4 * m 3 + 6 * m 5 + 2 * m 6 = 6 ∧
        m 0 = 0 ∧ m 2 = 0 ∧ m 4 = 0 ∧ m 7 = 0 ∧ m 8 = 0) ∧
    ((∀ w, σ (icoMember ζ hζ h5 6) w = w) →
      m 0 + 3 * m 2 + 5 * m 4 + 3 * m 7 + 4 * m 8 = 6 ∧
        m 1 = 0 ∧ m 3 = 0 ∧ m 5 = 0 ∧ m 6 = 0) := by
  intro m
  have hsum : finrank K V = ∑ r, m r * irrepDim r :=
    finrank_eq_sum_multiplicity_of_charZero ζ hζ h5 h2 h3 σ
  have hexp : ∀ f : Fin 9 → ℕ, ∑ r, f r =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
    intro f
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  have hd : irrepDim 0 = 1 ∧ irrepDim 1 = 2 ∧ irrepDim 2 = 3 ∧ irrepDim 3 = 4 ∧
      irrepDim 4 = 5 ∧ irrepDim 5 = 6 ∧ irrepDim 6 = 2 ∧ irrepDim 7 = 3 ∧ irrepDim 8 = 4 := by
    decide
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
  rw [hV, hexp, d0, d1, d2, d3, d4, d5, d6, d7, d8] at hsum
  have hneg : (-1 : K) ≠ 1 := by
    intro h
    apply h2
    linear_combination -h
  constructor
  · intro hc
    have hc' : ∀ w, σ (icoMember ζ hζ h5 6) w = (-1 : K) • w := fun w => by rw [hc, neg_one_smul]
    have hz := fun r hr => multiplicity_eq_zero_of_central ζ hζ h5 h2 σ (-1) hc' r hr
    have h0 : m 0 = 0 := hz 0 (by simp [irrepCentralSign, hneg.symm])
    have h2' : m 2 = 0 := hz 2 (by simp [irrepCentralSign, hneg.symm])
    have h4 : m 4 = 0 := hz 4 (by simp [irrepCentralSign, hneg.symm])
    have h7 : m 7 = 0 := hz 7 (by simp [irrepCentralSign, hneg.symm])
    have h8 : m 8 = 0 := hz 8 (by simp [irrepCentralSign, hneg.symm])
    refine ⟨?_, h0, h2', h4, h7, h8⟩
    omega
  · intro hc
    have hc' : ∀ w, σ (icoMember ζ hζ h5 6) w = (1 : K) • w := fun w => by rw [hc, one_smul]
    have hz := fun r hr => multiplicity_eq_zero_of_central ζ hζ h5 h2 σ 1 hc' r hr
    have h1 : m 1 = 0 := hz 1 (by simp [irrepCentralSign, hneg])
    have h3' : m 3 = 0 := hz 3 (by simp [irrepCentralSign, hneg])
    have h5' : m 5 = 0 := hz 5 (by simp [irrepCentralSign, hneg])
    have h6 : m 6 = 0 := hz 6 (by simp [irrepCentralSign, hneg])
    refine ⟨?_, h1, h3', h5', h6⟩
    omega

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
