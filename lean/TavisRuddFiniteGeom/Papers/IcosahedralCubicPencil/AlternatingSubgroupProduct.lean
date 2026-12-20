import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PencilForms
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# The alternating subgroup of `C₃ × S₅` and fixed vectors

Let `C₃ × S₅` be the product of a cyclic group of order three
(`Multiplicative (ZMod 3)`) with the symmetric group on five letters.

* `alternatingSubgroup_prod_unique`: every subgroup isomorphic to `A₅` is
  `{1} × A₅`.  The first projection restricted to it is a homomorphism from the
  simple non-abelian group `A₅` to an abelian group, hence trivial; the second
  projection then embeds it as a subgroup of index two of `S₅`, which is `A₅`.
* `permutation_fixes_ones`, `permutation_preserves_sumZero`: permutations of
  coordinates fix the vector `(1, …, 1)` of `K⁵` and preserve the sum-zero
  hyperplane, so `S₅`, hence `A₅`, acting by permutation matrices on `K⁵` has the
  invariant line `K · (1, …, 1)` and an invariant complement when `5 ≠ 0`: the
  decomposition `1 ⊕ 4`.
* `sumZero_fixed_eq_zero`: by contrast the representation `H` of the pencil
  (the sum-zero hyperplane of `K^Ω`, `Ω = P¹(F₅)`, with `PSL₂(F₅)` permuting
  coordinates by fractional linear maps) has no non-zero fixed vector when
  `6 ≠ 0`, because the action on `Ω` is transitive.  So the two
  five-dimensional actions are not isomorphic.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Equiv

/-- `A₅` is not commutative: the three-cycles `(0 1 2)` and `(0 1 3)` do not
commute. -/
theorem alternatingGroup_five_not_commutative :
    ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
  refine ⟨⟨swap 0 1 * swap 1 2, ?_⟩, ⟨swap 0 1 * swap 1 3, ?_⟩, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · intro h
    have := congrArg Subtype.val h
    revert this
    decide

/-- Every homomorphism from `A₅` to a commutative group is trivial. -/
theorem alternatingGroup_five_hom_trivial {C : Type*} [CommGroup C]
    (f : alternatingGroup (Fin 5) →* C) (a : alternatingGroup (Fin 5)) : f a = 1 := by
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (N := f.ker)
    (by simp) with h | h
  · exfalso
    obtain ⟨x, y, hxy⟩ := alternatingGroup_five_not_commutative
    apply hxy
    have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).1 h
    apply hinj
    rw [map_mul, map_mul, mul_comm]
  · have : a ∈ f.ker := by rw [h]; exact Subgroup.mem_top a
    exact this

/-- The subgroups of `C₃ × S₅` isomorphic to `A₅` are exactly `{1} × A₅`. -/
theorem alternatingSubgroup_prod_unique
    (H : Subgroup (Multiplicative (ZMod 3) × Perm (Fin 5)))
    (e : H ≃* alternatingGroup (Fin 5)) :
    H = (⊥ : Subgroup (Multiplicative (ZMod 3))).prod (alternatingGroup (Fin 5)) := by
  -- the first coordinate is trivial on `H`
  have hfst : ∀ h ∈ H, h.1 = 1 := by
    intro h hh
    have := alternatingGroup_five_hom_trivial
      (((MonoidHom.fst _ _).comp H.subtype).comp e.symm.toMonoidHom) (e ⟨h, hh⟩)
    simpa using this
  -- the second projection embeds `H` in `S₅`
  have hinj : Function.Injective ((MonoidHom.snd _ _).comp H.subtype) := by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · rw [hfst _ x.2, hfst _ y.2]
    · exact hxy
  let M : Subgroup (Perm (Fin 5)) := ((MonoidHom.snd _ _).comp H.subtype).range
  have hcardH : Nat.card H = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
    simp [Nat.factorial]
  have hcardM : Nat.card M = 60 := by
    rw [← hcardH]
    exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  have hindex : M.index = 2 := by
    have h := M.card_mul_index
    rw [hcardM, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
    norm_num [Nat.factorial] at h
    omega
  have hM : M = alternatingGroup (Fin 5) := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hindex
  ext ⟨c, σ⟩
  constructor
  · intro hh
    refine ⟨?_, ?_⟩
    · simpa using hfst _ hh
    · rw [← hM]
      exact ⟨⟨(c, σ), hh⟩, rfl⟩
  · rintro ⟨hc, hσ⟩
    rw [← hM] at hσ
    obtain ⟨⟨⟨c', σ'⟩, hh'⟩, hσ'⟩ := hσ
    simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
      MonoidHom.coe_snd] at hσ'
    have hc' : c' = 1 := hfst _ hh'
    have hc1 : c = 1 := by simpa using hc
    rw [hc1, ← hc', ← hσ']
    exact hh'

/-- Permutations of coordinates fix `(1, …, 1)`. -/
theorem permutation_fixes_ones {K : Type*} [Field K] (σ : Perm (Fin 5)) :
    (fun _ : Fin 5 => (1 : K)) ∘ σ = fun _ => 1 :=
  rfl

/-- Permutations of coordinates preserve the sum-zero hyperplane, and `K⁵` is the
direct sum of the line `K · (1, …, 1)` and that hyperplane when `5 ≠ 0`. -/
theorem permutation_preserves_sumZero {K : Type*} [Field K] (h5 : (5 : K) ≠ 0)
    (σ : Perm (Fin 5)) (v : Fin 5 → K) :
    ((∑ i, v i = 0) → ∑ i, (v ∘ σ) i = 0) ∧
      v = (fun _ => (∑ i, v i) / 5) + (fun i => v i - (∑ j, v j) / 5) ∧
      ∑ i, (v i - (∑ j, v j) / 5) = 0 := by
  refine ⟨fun h => by simpa [Function.comp_apply, Equiv.sum_comp σ v] using h, ?_, ?_⟩
  · funext i
    simp
  · rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp
    ring

/-- The pencil's representation `H` has no non-zero `PSL₂(F₅)`-fixed vector: a
vector of `K^Ω` with coordinate sum zero that is fixed by every `A ∈ SL₂(F₅)`
acting by fractional linear maps is zero, when `2, 3 ≠ 0`. -/
theorem sumZero_fixed_eq_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x : Fin 6 → K) (hx : ∑ ω, x ω = 0)
    (hfix : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5),
      x ∘ mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1) = x) : x = 0 := by
  let T : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 1; 0, 1], by decide⟩
  let S : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![0, -1; 1, 0], by decide⟩
  have hT := hfix T
  have hS := hfix S
  have hT' : ∀ i, x (mobiusLabel 1 1 0 1 i) = x i := fun i => congrFun hT i
  have hS' : ∀ i, x (mobiusLabel 0 (-1) 1 0 i) = x i := fun i => congrFun hS i
  have t1 : mobiusLabel 1 1 0 1 1 = 2 := by decide
  have t2 : mobiusLabel 1 1 0 1 2 = 3 := by decide
  have t3 : mobiusLabel 1 1 0 1 3 = 4 := by decide
  have t4 : mobiusLabel 1 1 0 1 4 = 5 := by decide
  have s0 : mobiusLabel 0 (-1) 1 0 0 = 1 := by decide
  have e1 := hT' 1
  have e2 := hT' 2
  have e3 := hT' 3
  have e4 := hT' 4
  have e0 := hS' 0
  rw [t1] at e1
  rw [t2] at e2
  rw [t3] at e3
  rw [t4] at e4
  rw [s0] at e0
  rw [Fin.sum_univ_six] at hx
  have hx0 : 6 * x 0 = 0 := by
    linear_combination hx - (5 * e0 + 4 * e1 + 3 * e2 + 2 * e3 + e4)
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have z0 : x 0 = 0 := (mul_eq_zero.1 hx0).resolve_left h6
  have z1 : x 1 = 0 := by rw [e0, z0]
  have z2 : x 2 = 0 := by rw [e1, z1]
  have z3 : x 3 = 0 := by rw [e2, z2]
  have z4 : x 4 = 0 := by rw [e3, z3]
  have z5 : x 5 = 0 := by rw [e4, z4]
  funext i
  fin_cases i <;> simp [z0, z1, z2, z3, z4, z5]

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
