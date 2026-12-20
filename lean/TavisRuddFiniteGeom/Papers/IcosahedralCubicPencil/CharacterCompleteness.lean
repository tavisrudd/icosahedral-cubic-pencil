import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Group.Conj

/-!
# Completeness of a list of irreducible characters

Let `G` be a finite group and `k` an algebraically closed field in which `|G|` is
invertible.  Write `⟪χ, ψ⟫ = |G|⁻¹ ∑_g χ(g) ψ(g⁻¹)`.

`exists_equiv_of_orthonormal_characters`: if `ρ₁, …, ρₙ` are irreducible
representations whose characters are orthonormal for `⟪·, ·⟫` and `n` is the number
of conjugacy classes of `G`, then every irreducible representation of `G` is
equivalent to one of them.

`le_card_conjClasses_of_orthonormal`: representations with orthonormal characters are at
most as many as the conjugacy classes (no hypothesis on `k` or on `|G|`).
`character_eq_sum_of_orthonormal`: if moreover they are as many as the classes, every
character `χ` is `∑ᵢ ⟪χ, χᵢ⟫ χᵢ`.

Proof of the first statement.  Characters are class functions.  The `n` characters `χᵢ`, viewed as
functions on the `n` conjugacy classes, are linearly independent by orthonormality,
hence a basis of the class functions.  If an irreducible `σ` were equivalent to no
`ρᵢ`, Schur orthogonality (`Representation.char_orthonormal`) would give
`⟪χᵢ, χ_σ⟫ = 0` for all `i`; writing `χ_σ = ∑ aᵢ χᵢ` gives `aᵢ = 0`, so `χ_σ = 0`,
contradicting `⟪χ_σ, χ_σ⟫ = 1`.  The statement holds for an arbitrary finite group;
nothing here is specific to the binary icosahedral group.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Module

variable {G k : Type*} [Group G] [Fintype G] [Field k]

/-- A class function on `G`, viewed as a function on the conjugacy classes. -/
def classFunctionOnClasses (χ : G → k) (hχ : ∀ g h : G, χ (h * g * h⁻¹) = χ g) :
    ConjClasses G → k :=
  Quotient.lift χ fun a b hab => by
    obtain ⟨c, hc⟩ := isConj_iff.1 hab
    rw [← hc, hχ]

/-- On the class of `g` the function takes the value `χ g`. -/
theorem classFunctionOnClasses_mk (χ : G → k) (hχ : ∀ g h : G, χ (h * g * h⁻¹) = χ g) (g : G) :
    classFunctionOnClasses χ hχ (ConjClasses.mk g) = χ g :=
  rfl

omit [Fintype G] in
/-- Expanding the pairing of a combination of characters, in the first argument. -/
theorem pairing_combination_left [Fintype G] {n : ℕ} (N : k) (a : Fin n → k) (χ : Fin n → G → k)
    (ψ : G → k) :
    N * ∑ g : G, (∑ i, a i * χ i g) * ψ g⁻¹ = ∑ i, a i * (N * ∑ g : G, χ i g * ψ g⁻¹) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  ring

omit [Fintype G] in
/-- Expanding the pairing of a combination of characters, in the second argument. -/
theorem pairing_combination_right [Fintype G] {n : ℕ} (N : k) (a : Fin n → k) (χ : Fin n → G → k)
    (ψ : G → k) :
    N * ∑ g : G, ψ g * (∑ i, a i * χ i g⁻¹) = ∑ i, a i * (N * ∑ g : G, ψ g * χ i g⁻¹) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  ring

/-- Representations whose characters are orthonormal for `⟪·, ·⟫` are at most as many as
the conjugacy classes: their characters are linearly independent functions on the
classes. -/
theorem le_card_conjClasses_of_orthonormal {n : ℕ} {W : Fin n → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (ρ : ∀ i, Representation k G (W i))
    (horth : ∀ i j, (Nat.card G : k)⁻¹ * ∑ g : G, (ρ i).character g * (ρ j).character g⁻¹ =
      if i = j then 1 else 0) :
    n ≤ Nat.card (ConjClasses G) := by
  classical
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have := Fintype.ofFinite (ConjClasses G)
  let c : Fin n → ConjClasses G → k := fun i =>
    classFunctionOnClasses (ρ i).character (fun g h => Representation.char_conj _ g h)
  have hc : ∀ i g, c i (ConjClasses.mk g) = (ρ i).character g := fun i g => rfl
  have hli : LinearIndependent k c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hpt : ∀ g : G, ∑ i, a i * (ρ i).character g = 0 := by
      intro g
      have := congrFun ha (ConjClasses.mk g)
      rw [Finset.sum_apply] at this
      simpa only [Pi.smul_apply, smul_eq_mul, hc, Pi.zero_apply] using this
    have key := pairing_combination_left (Nat.card G : k)⁻¹ a (fun i => (ρ i).character)
      (ρ j).character
    simp only [hpt, zero_mul, Finset.sum_const_zero, mul_zero, horth] at key
    simpa using key.symm
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this

/-- If `ρ₁, …, ρₙ` have orthonormal characters and `n` is the number of conjugacy classes,
then every character `χ` of a representation of `G` is the combination
`χ = ∑ᵢ ⟪χ, χᵢ⟫ χᵢ` of them. -/
theorem character_eq_sum_of_orthonormal {n : ℕ} {W : Fin n → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (ρ : ∀ i, Representation k G (W i))
    (hn : Nat.card (ConjClasses G) = n)
    (horth : ∀ i j, (Nat.card G : k)⁻¹ * ∑ g : G, (ρ i).character g * (ρ j).character g⁻¹ =
      if i = j then 1 else 0)
    {V : Type*} [AddCommGroup V] [Module k V] (σ : Representation k G V) (g : G) :
    σ.character g = ∑ i, ((Nat.card G : k)⁻¹ * ∑ h : G, σ.character h * (ρ i).character h⁻¹) *
      (ρ i).character g := by
  classical
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have := Fintype.ofFinite (ConjClasses G)
  let c : Fin n → ConjClasses G → k := fun i =>
    classFunctionOnClasses (ρ i).character (fun g h => Representation.char_conj _ g h)
  have hc : ∀ i g, c i (ConjClasses.mk g) = (ρ i).character g := fun i g => rfl
  have hli : LinearIndependent k c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hpt : ∀ g : G, ∑ i, a i * (ρ i).character g = 0 := by
      intro g
      have := congrFun ha (ConjClasses.mk g)
      rw [Finset.sum_apply] at this
      simpa only [Pi.smul_apply, smul_eq_mul, hc, Pi.zero_apply] using this
    have key := pairing_combination_left (Nat.card G : k)⁻¹ a (fun i => (ρ i).character)
      (ρ j).character
    simp only [hpt, zero_mul, Finset.sum_const_zero, mul_zero, horth] at key
    simpa using key.symm
  have hspan : Submodule.span k (Set.range c) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hn, Nat.card_eq_fintype_card]
  have hmem : classFunctionOnClasses σ.character (fun g h => Representation.char_conj _ g h) ∈
      Submodule.span k (Set.range c) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  have hσ : ∀ g : G, σ.character g = ∑ i, a i * (ρ i).character g := by
    intro g
    have := congrFun ha (ConjClasses.mk g)
    rw [Finset.sum_apply, classFunctionOnClasses_mk] at this
    rw [← this]
    simp only [Pi.smul_apply, smul_eq_mul, hc]
  have hcoef : ∀ j, (Nat.card G : k)⁻¹ * ∑ h : G, σ.character h * (ρ j).character h⁻¹ = a j := by
    intro j
    have key := pairing_combination_left (Nat.card G : k)⁻¹ a (fun i => (ρ i).character)
      (ρ j).character
    simp only [← hσ, horth] at key
    rw [key]
    simp
  rw [hσ g]
  simp only [hcoef]

variable [IsAlgClosed k] [Invertible (Nat.card G : k)]

/-- Orthonormal irreducible characters, as many as conjugacy classes, are complete:
every irreducible representation is equivalent to one of the given ones. -/
theorem exists_equiv_of_orthonormal_characters {n : ℕ} {W : Fin n → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (ρ : ∀ i, Representation k G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hn : Nat.card (ConjClasses G) = n)
    (horth : ∀ i j, (Nat.card G : k)⁻¹ * ∑ g : G, (ρ i).character g * (ρ j).character g⁻¹ =
      if i = j then 1 else 0)
    {V : Type*} [AddCommGroup V] [Module k V] (σ : Representation k G V) [σ.IsIrreducible] :
    ∃ i, Nonempty (Representation.Equiv σ (ρ i)) := by
  classical
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have := Fintype.ofFinite (ConjClasses G)
  by_contra hnone
  push Not at hnone
  have hzero : ∀ i, (Nat.card G : k)⁻¹ * ∑ g : G, (ρ i).character g * σ.character g⁻¹ = 0 := by
    intro i
    rw [Representation.char_orthonormal (ρ i) σ, if_neg]
    rintro ⟨e⟩
    exact (hnone i).false e
  -- the characters on conjugacy classes
  let c : Fin n → ConjClasses G → k := fun i =>
    classFunctionOnClasses (ρ i).character (fun g h => Representation.char_conj _ g h)
  have hc : ∀ i g, c i (ConjClasses.mk g) = (ρ i).character g := fun i g => rfl
  -- linear independence by orthonormality
  have hli : LinearIndependent k c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hpt : ∀ g : G, ∑ i, a i * (ρ i).character g = 0 := by
      intro g
      have := congrFun ha (ConjClasses.mk g)
      rw [Finset.sum_apply] at this
      simpa only [Pi.smul_apply, smul_eq_mul, hc, Pi.zero_apply] using this
    have key := pairing_combination_left (Nat.card G : k)⁻¹ a (fun i => (ρ i).character)
      (ρ j).character
    simp only [hpt, zero_mul, Finset.sum_const_zero, mul_zero, horth] at key
    simpa using key.symm
  -- spanning by counting
  have hspan : Submodule.span k (Set.range c) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hn, Nat.card_eq_fintype_card]
  have hmem : classFunctionOnClasses σ.character (fun g h => Representation.char_conj _ g h) ∈ Submodule.span k (Set.range c) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  have hσ : ∀ g : G, σ.character g = ∑ i, a i * (ρ i).character g := by
    intro g
    have := congrFun ha (ConjClasses.mk g)
    rw [Finset.sum_apply, classFunctionOnClasses_mk] at this
    rw [← this]
    simp only [Pi.smul_apply, smul_eq_mul, hc]
  -- every coefficient vanishes
  have ha0 : ∀ j, a j = 0 := by
    intro j
    have key := pairing_combination_right (Nat.card G : k)⁻¹ a (fun i => (ρ i).character)
      (ρ j).character
    have hrw : ∀ g : G, σ.character g⁻¹ = ∑ i, a i * (ρ i).character g⁻¹ := fun g => hσ g⁻¹
    simp only [← hrw, hzero j, horth] at key
    have : ∑ i, a i * (if j = i then (1 : k) else 0) = a j := by simp
    rw [this] at key
    exact key.symm
  -- the character of `σ` vanishes, contradicting `⟪χ_σ, χ_σ⟫ = 1`
  have hself := Representation.char_orthonormal σ σ
  rw [if_pos ⟨Representation.Equiv.refl σ⟩] at hself
  have : (Nat.card G : k)⁻¹ * ∑ g : G, σ.character g * σ.character g⁻¹ = 0 := by
    simp [hσ, ha0]
  rw [this] at hself
  exact zero_ne_one hself

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
