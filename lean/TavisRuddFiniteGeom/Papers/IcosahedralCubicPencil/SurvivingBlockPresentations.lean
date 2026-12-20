import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BlockSumPresentations

/-!
# Singular points of the surviving block-sum presentations

Let `K` be a field with `2, 3, 5 ≠ 0` and `ζ ∈ K` a root of `ζ⁴ + ζ³ + ζ² + ζ + 1`.  By
`blockSumPresentation_rankRule`, a block-sum presentation `N` on a six-dimensional
`V' = ⊕ᵢ ρ_{r i}` other than `Sym⁵U` has identically vanishing Pfaffian unless the types of
the summands are those of one of five *surviving families* (`survivingFamilyMultiplicity`):

| family | `V'`              | point `x₀ = e_k` | support of `N(x₀)` in each summand |
|--------|-------------------|------------------|------------------------------------|
| `0`    | `U ⊕ Sym³U`       | `k = 0`          | `U`: `{0}`, `Sym³U`: `{0, 1}`       |
| `1`    | `Sym³U ⊕ U'`      | `k = 1`          | `Sym³U`: `{0, 2}`, `U'`: `{1}`      |
| `2`    | `Sym²U ⊕ Sym²U`   | `k = 0`          | `Sym²U`: `{0}`                     |
| `3`    | `Sym²U ⊕ Sym²U'`  | `k = 2`          | `Sym²U`: `{1}`, `Sym²U'`: `{1}`     |
| `4`    | `Sym²U' ⊕ Sym²U'` | `k = 3`          | `Sym²U'`: `{0}`                    |

Here `e_k` is the `k`-th quartic coordinate vector, and indices refer to the bases of the
model representations (`irrepIndex`).  For each family, `N(e_k) = N_k` vanishes outside
these coordinates (`blockSum_slice_eq_zero`): a block between partner types is a
combination of the certified basis tensors, whose `k`-th slices are checked by kernel
reduction to vanish there; a non-partner block vanishes by
`blockSum_entry_eq_zero_of_not_partner`; and in family `3` the diagonal blocks of `Sym²U`
and `Sym²U'` vanish because their certified basis tensors are symmetric while `N` is skew.
In every family the support has at most three coordinates, so every four-by-four
sub-Pfaffian of `N(e_k)` vanishes in every ordering of the basis, and `e_k` is a singular
point of the cubic `x ↦ Pf N(x)` (`blockSumPresentation_singular_of_surviving`).

Together with `blockSumPresentation_pfaffian_eq_zero` this gives the block form of
item (5) of the Pfaffian theorem: if `V' ≠ Sym⁵U`, the Pfaffian cubic of every block-sum
presentation on `V'` has a singular point (`blockSumPresentation_singular`).

The slice supports and the symmetry of the basis tensors are checked by kernel reduction
over the model `CyclotomicFiveInt` of `ℤ[ζ₅]`; everything else is proved symbolically.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open CyclotomicFiveInt Matrix

/-! ### The five families -/

/-- The multiplicity vectors of the five surviving families, in the order of
`IsSurvivingBlockType`. -/
def survivingFamilyMultiplicity : Fin 5 → Fin 9 → ℕ :=
  ![![0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0]]

/-- A surviving multiplicity vector is that of one of the five families. -/
theorem exists_survivingFamily {m : Fin 9 → ℕ} (h : IsSurvivingBlockType m) :
    ∃ F, m = survivingFamilyMultiplicity F := by
  rcases h with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

/-- The quartic coordinate `k` of the singular point `e_k` of family `F`. -/
def survivingFamilyPoint : Fin 5 → Fin 5 := ![0, 1, 0, 2, 3]

/-- The coordinates of a summand of type `t` on which `N(e_k)` can be non-zero, for
family `F` (see the table in the module header; empty for types outside the family). -/
def survivingFamilySupport (F : Fin 5) : (t : Fin 9) → Finset (irrepIndex t)
  | ⟨1, _⟩ => ({0} : Finset (Fin 2))
  | ⟨2, _⟩ => if F = 2 then ({0} : Finset (Fin 3)) else ({1} : Finset (Fin 3))
  | ⟨3, _⟩ => if F = 0 then ({0, 1} : Finset (Fin 4)) else ({0, 2} : Finset (Fin 4))
  | ⟨6, _⟩ => ({1} : Finset (Fin 2))
  | ⟨7, _⟩ => if F = 3 then ({1} : Finset (Fin 3)) else ({0} : Finset (Fin 3))
  | _ => ∅

/-- The ordered pairs of types `s ≤ t` of family `F` whose blocks between distinct
summands, or the diagonal block of a summand when `s = t` and the family has two summands
of that type or the type is `Sym³U`, can be non-zero. -/
def survivingFamilyPairs : List (Fin 5 × Fin 9 × Fin 9) :=
  [(0, 1, 3), (0, 3, 3), (1, 3, 3), (1, 3, 6), (2, 2, 2), (3, 2, 7), (4, 7, 7)]

/-- In a surviving family, a pair of partner types `s ≤ t` occurring in the family is a
listed pair, or a diagonal pair `Sym²U, Sym²U` or `Sym²U', Sym²U'` of family `3`, where
that type occurs once. -/
theorem survivingFamily_pair_cases :
    ∀ (F : Fin 5) (s t : Fin 9), s ≤ t → IsBlockPartner s t →
      1 ≤ survivingFamilyMultiplicity F s → 1 ≤ survivingFamilyMultiplicity F t →
      (F, s, t) ∈ survivingFamilyPairs ∨
        (F = 3 ∧ s = t ∧ (s = 2 ∨ s = 7) ∧ survivingFamilyMultiplicity F s = 1) := by
  decide

/-! ### Slices of the certified blocks -/

section Slices

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)

/-- A block that is a combination of basis tensors vanishes at the slice `k` wherever every
basis tensor does. -/
theorem slice_eq_zero_of_combination {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {R : Type*} [CommRing R] (f : R →+* K)
    {w t : ℕ} {pos : Fin w → Fin 5 × ι × κ} {n : Matrix (Fin w) (Fin t) R}
    {M : Fin 5 → Matrix ι κ K} (k : Fin 5) (P : ι → κ → Prop)
    (hc : ∃ c : Fin t → K, ∀ k a b, M k a b = ∑ j, c j * f (blockBasis pos n j (k, a, b)))
    (hb : ∀ j a b, P a b → blockBasis pos n j (k, a, b) = 0) :
    ∀ a b, P a b → M k a b = 0 := by
  obtain ⟨c, hc⟩ := hc
  intro a b hab
  rw [hc]
  exact Finset.sum_eq_zero fun j _ => by rw [hb j a b hab, map_zero, mul_zero]

include h5 h2 h3 in
/-- **Slices of the partner blocks.**  For a listed pair `(F, s, t)` of a surviving family,
the slice `M_k` (`k = survivingFamilyPoint F`) of a block between `ρ_s` and `ρ_t` fixed by
`g_S` and `g_T` vanishes outside the family supports. -/
theorem modelBlock_slice_eq_zero (F : Fin 5) (s t : Fin 9) (hF : (F, s, t) ∈ survivingFamilyPairs)
    (M : Fin 5 → Matrix (irrepIndex s) (irrepIndex t) K)
    (hS : IsModelBlockFixed ζ hζ M (icoNext 0 0)) (hT : IsModelBlockFixed ζ hζ M (icoNext 1 0)) :
    ∀ a b, (a ∉ survivingFamilySupport F s ∨ b ∉ survivingFamilySupport F t) →
      M (survivingFamilyPoint F) a b = 0 := by
  unfold IsModelBlockFixed at hS hT
  simp only [survivingFamilyPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at hF
  rcases hF with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact slice_eq_zero_of_combination (lift ζ hζ) _ _
      (equivariantBlock_symmetricPower1SymmetricPower3 h2 h3 h5 ζ hζ M hS hT) (by decide +kernel)
  · exact slice_eq_zero_of_combination (lift ζ hζ) _ _
      (equivariantBlock_symmetricPower3SymmetricPower3 h2 h3 h5 ζ hζ M hS hT) (by decide +kernel)
  · exact slice_eq_zero_of_combination (lift ζ hζ) _ _
      (equivariantBlock_symmetricPower3SymmetricPower3 h2 h3 h5 ζ hζ M hS hT) (by decide +kernel)
  · exact slice_eq_zero_of_combination (lift ζ hζ) _ _
      (equivariantBlock_symmetricPower3TwistedSymmetricPower1 h2 h3 h5 ζ hζ M hS hT)
      (by decide +kernel)
  · exact slice_eq_zero_of_combination (lift ζ hζ) _ _
      (equivariantBlock_symmetricPower2SymmetricPower2 h2 h3 h5 ζ hζ M hS hT) (by decide +kernel)
  · exact slice_eq_zero_of_combination (lift ζ hζ) _ _
      (equivariantBlock_symmetricPower2TwistedSymmetricPower2 h2 h3 h5 ζ hζ M hS hT)
      (by decide +kernel)
  · exact slice_eq_zero_of_combination (lift ζ hζ) _ _
      (equivariantBlock_twistedSymmetricPower2TwistedSymmetricPower2 h2 h3 h5 ζ hζ M hS hT)
      (by decide +kernel)

/-- The certified basis tensor of `Hom(H, Sym²U ⊗ Sym²U)` is symmetric. -/
theorem symmetricPower2SymmetricPower2_basis_symmetric :
    ∀ (j : Fin 1) (k : Fin 5) (a b : Fin (2 + 1)),
      blockBasis symmetricPower2SymmetricPower2Positions symmetricPower2SymmetricPower2Basis j
          (k, a, b) =
        blockBasis symmetricPower2SymmetricPower2Positions symmetricPower2SymmetricPower2Basis j
          (k, b, a) := by
  decide +kernel

/-- The certified basis tensor of `Hom(H, Sym²U' ⊗ Sym²U')` is symmetric. -/
theorem twistedSymmetricPower2TwistedSymmetricPower2_basis_symmetric :
    ∀ (j : Fin 1) (k : Fin 5) (a b : Fin (2 + 1)),
      blockBasis twistedSymmetricPower2TwistedSymmetricPower2Positions
          twistedSymmetricPower2TwistedSymmetricPower2Basis j (k, a, b) =
        blockBasis twistedSymmetricPower2TwistedSymmetricPower2Positions
          twistedSymmetricPower2TwistedSymmetricPower2Basis j (k, b, a) := by
  decide +kernel

include h5 h2 h3 in
/-- A skew block of `Sym²U` or of `Sym²U'` against itself fixed by `g_S` and `g_T`
vanishes. -/
theorem modelBlock_symmetricPower2_eq_zero (s : Fin 9) (hs : s = 2 ∨ s = 7)
    (M : Fin 5 → Matrix (irrepIndex s) (irrepIndex s) K) (hskew : ∀ k a b, M k a b = -M k b a)
    (hS : IsModelBlockFixed ζ hζ M (icoNext 0 0)) (hT : IsModelBlockFixed ζ hζ M (icoNext 1 0)) :
    ∀ k a b, M k a b = 0 := by
  have key : ∀ k a b, M k b a = M k a b → M k a b = 0 := by
    intro k a b hba
    have h2M : (2 : K) * M k a b = 0 := by linear_combination hskew k a b - hba
    exact (mul_eq_zero.1 h2M).resolve_left h2
  unfold IsModelBlockFixed at hS hT
  rcases hs with rfl | rfl
  · obtain ⟨c, hc⟩ := equivariantBlock_symmetricPower2SymmetricPower2 h2 h3 h5 ζ hζ M hS hT
    intro k a b
    refine key k a b ((hc k b a).trans (Eq.trans ?_ (hc k a b).symm))
    simp only [symmetricPower2SymmetricPower2_basis_symmetric _ k b a]
  · obtain ⟨c, hc⟩ :=
      equivariantBlock_twistedSymmetricPower2TwistedSymmetricPower2 h2 h3 h5 ζ hζ M hS hT
    intro k a b
    refine key k a b ((hc k b a).trans (Eq.trans ?_ (hc k a b).symm))
    simp only [twistedSymmetricPower2TwistedSymmetricPower2_basis_symmetric _ k b a]

end Slices

/-! ### The support of `N(e_k)` and the singular point -/

section Singular

variable {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (h5 : (5 : K) ≠ 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {o : ℕ} (r : Fin o → Fin 9)

/-- A type occurring in the block sum has positive multiplicity. -/
theorem one_le_blockMultiplicity (i : Fin o) : 1 ≤ blockMultiplicity r (r i) :=
  Finset.card_pos.2 ⟨i, by simp⟩

/-- Two summands of a type of multiplicity one coincide. -/
theorem eq_of_blockMultiplicity_eq_one {i j : Fin o} (hij : r i = r j)
    (h1 : blockMultiplicity r (r i) = 1) : i = j := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have hi : i ∈ Finset.univ.filter fun l => r l = r i := by simp
  have hj : j ∈ Finset.univ.filter fun l => r l = r i := by simp [hij]
  rw [ha, Finset.mem_singleton] at hi hj
  rw [hi, hj]

include h3 in
/-- **Support of `N(e_k)`.**  For a block-sum presentation whose type multiplicities are those
of family `F`, the slice `N_k` (`k = survivingFamilyPoint F`) vanishes at every entry outside
the family supports. -/
theorem blockSum_slice_eq_zero (hdim : ∑ i, irrepDim (r i) = 6) (F : Fin 5)
    (hm : blockMultiplicity r = survivingFamilyMultiplicity F)
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N) (i j : Fin o) (a : irrepIndex (r i))
    (b : irrepIndex (r j))
    (hab : a ∉ survivingFamilySupport F (r i) ∨ b ∉ survivingFamilySupport F (r j)) :
    N (survivingFamilyPoint F) ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  have h5r : ∀ i, r i ≠ 5 := by
    intro i hi
    have := one_le_blockMultiplicity r i
    rw [hm, hi] at this
    fin_cases F <;> simp [survivingFamilyMultiplicity] at this
  have hskewN : ∀ k p q, N k p q = -N k q p := fun k p q => by
    have := congrFun (congrFun (hN.1 k) q) p
    rw [transpose_apply, Matrix.neg_apply] at this
    exact this
  have key : ∀ (i j : Fin o), r i ≤ r j → ∀ (a : irrepIndex (r i)) (b : irrepIndex (r j)),
      (a ∉ survivingFamilySupport F (r i) ∨ b ∉ survivingFamilySupport F (r j)) →
      N (survivingFamilyPoint F) ⟨i, a⟩ ⟨j, b⟩ = 0 := by
    intro i j hle a b hab
    by_cases hp : IsBlockPartner (r i) (r j)
    · have hmi := one_le_blockMultiplicity r i
      have hmj := one_le_blockMultiplicity r j
      rw [hm] at hmi hmj
      rcases survivingFamily_pair_cases F (r i) (r j) hle hp hmi hmj with hF | ⟨-, hst, hs, h1⟩
      · exact modelBlock_slice_eq_zero ζ hζ h5 h2 h3 F (r i) (r j) hF
          (fun k => sigmaBlock (N k) i j) (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i j _)
          (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i j _) a b hab
      · have hij : i = j := eq_of_blockMultiplicity_eq_one r hst (by rw [hm]; exact h1)
        subst hij
        exact modelBlock_symmetricPower2_eq_zero ζ hζ h5 h2 h3 (r i) hs
          (fun k => sigmaBlock (N k) i i) (fun k a b => hskewN k _ _)
          (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i i _)
          (isModelBlockFixed_sigmaBlock ζ hζ h5 h2 r hN i i _) _ a b
    · exact blockSum_entry_eq_zero_of_not_partner ζ hζ h5 h2 h3 r hdim h5r hN i j hp _ a b
  rcases le_total (r i) (r j) with hle | hle
  · exact key i j hle a b hab
  · rw [hskewN, key j i hle b a hab.symm, neg_zero]

/-- The coordinates of `V'` in the family supports. -/
def survivingSupportSet (F : Fin 5) : Finset (Σ i, irrepIndex (r i)) :=
  Finset.univ.filter fun p => p.2 ∈ survivingFamilySupport F (r p.1)

/-- The family supports have at most three coordinates in all. -/
theorem card_survivingSupportSet_le (F : Fin 5)
    (hm : blockMultiplicity r = survivingFamilyMultiplicity F) :
    (survivingSupportSet r F).card ≤ 3 := by
  have h1 : (survivingSupportSet r F).card = ∑ i, (survivingFamilySupport F (r i)).card := by
    rw [survivingSupportSet, Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    exact congrArg Finset.card (by ext a; simp)
  have h2 : ∑ i, (survivingFamilySupport F (r i)).card =
      ∑ t, blockMultiplicity r t * (survivingFamilySupport F t).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
      Finset.sum_const, smul_eq_mul, blockMultiplicity]
  rw [h1, h2, hm, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  fin_cases F <;> decide

include h3 in
/-- **Singular points of the surviving families.**  Let `N` be a block-sum presentation on
`V' = ⊕ᵢ ρ_{r i}` of dimension six whose type multiplicities are those of one of
`U ⊕ Sym³U`, `Sym³U ⊕ U'`, `Sym²U ⊕ Sym²U`, `Sym²U ⊕ Sym²U'`, `Sym²U' ⊕ Sym²U'`.  For every
ordering `e` of the basis of `V'`, the cubic `x ↦ Pf N(x)` has a singular point, the
quartic coordinate vector `e_k` of the family. -/
theorem blockSumPresentation_singular_of_surviving (hdim : ∑ i, irrepDim (r i) = 6)
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N)
    (hsurv : IsSurvivingBlockType (blockMultiplicity r)) (e : (Σ i, irrepIndex (r i)) ≃ Fin 6) :
    ∃ x₀ : Fin 5 → K, IsSingularPoint (fun x => pfaffianSix (reindex e e (blockForm N x))) x₀ := by
  obtain ⟨F, hm⟩ := exists_survivingFamily hsurv
  set k := survivingFamilyPoint F
  refine ⟨Pi.single k 1, ?_⟩
  have hx₀ : (Pi.single k 1 : Fin 5 → K) ≠ 0 := by
    intro h
    have := congrFun h k
    simp at this
  refine isSingularPoint_pfaffianSix_of_pfaffianFour (fun x => reindex e e (blockForm N x))
    (fun x y s => by ext; simp [blockForm, Finset.sum_add_distrib, add_smul, mul_smul,
      Finset.mul_sum]) _ hx₀ ?_
  intro a b c d hab hbc hcd
  refine pfaffianFour_eq_zero_of_support _ ((survivingSupportSet r F).map e.toEmbedding)
    (by rw [Finset.card_map]; exact card_survivingSupportSet_le r F hm) ?_ a b c d hab hbc hcd
  intro p q hpq
  have hform : ∀ p q, reindex e e (blockForm N (Pi.single k 1)) p q = N k (e.symm p) (e.symm q) := by
    intro p q
    simp only [reindex_apply, submatrix_apply]
    exact congrFun (congrFun (blockForm_single N k) _) _
  rw [hform] at hpq
  have hmem : ∀ u : Σ i, irrepIndex (r i), e u ∈ (survivingSupportSet r F).map e.toEmbedding ↔
      u.2 ∈ survivingFamilySupport F (r u.1) := by
    intro u
    simp [survivingSupportSet]
  have hzero : ∀ u v : Σ i, irrepIndex (r i),
      (u.2 ∉ survivingFamilySupport F (r u.1) ∨ v.2 ∉ survivingFamilySupport F (r v.1)) →
        N k u v = 0 := fun u v huv =>
    blockSum_slice_eq_zero ζ hζ h5 h2 h3 r hdim F hm hN u.1 v.1 u.2 v.2 huv
  refine ⟨?_, ?_⟩
  · rw [← e.apply_symm_apply p, hmem]
    exact by_contra fun hn => hpq (hzero _ _ (Or.inl hn))
  · rw [← e.apply_symm_apply q, hmem]
    exact by_contra fun hn => hpq (hzero _ _ (Or.inr hn))

include h3 in
/-- **Item (5) of the Pfaffian theorem, block form.**  Let `N` be a block-sum presentation on
`V' = ⊕ᵢ ρ_{r i}` of dimension six.  Then `V' = Sym⁵U`, or for every ordering `e` of the
basis of `V'` the cubic `x ↦ Pf N(x)` has a singular point.  In particular a smooth cubic
`Pf N(x) = 0` forces `V' = Sym⁵U`. -/
theorem blockSumPresentation_singular (hdim : ∑ i, irrepDim (r i) = 6)
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N) :
    (o = 1 ∧ ∀ i, r i = 5) ∨ ∀ e : (Σ i, irrepIndex (r i)) ≃ Fin 6,
      ∃ x₀ : Fin 5 → K, IsSingularPoint (fun x => pfaffianSix (reindex e e (blockForm N x))) x₀ := by
  by_cases hV : o = 1 ∧ ∀ i, r i = 5
  · exact Or.inl hV
  refine Or.inr fun e => ?_
  by_cases hsurv : IsSurvivingBlockType (blockMultiplicity r)
  · exact blockSumPresentation_singular_of_surviving ζ hζ h5 h2 h3 r hdim hN hsurv e
  · have hx₀ : (Pi.single 0 1 : Fin 5 → K) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
    exact ⟨Pi.single 0 1, (blockSumPresentation_pfaffian_eq_zero ζ hζ h5 h2 h3 r hdim hN hV hsurv
      e).2 _ hx₀⟩

end Singular

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
