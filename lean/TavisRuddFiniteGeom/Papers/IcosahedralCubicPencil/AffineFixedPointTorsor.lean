import Mathlib.Algebra.Torsor.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Fixed points of an affine action and the first cohomology of a lattice

The group-theoretic part of the presentation-torsor argument, for an arbitrary
group `G`:

* `fixedPointsEquivInvariants`, `fixedPoints_vadd_mem`,
  `fixedPoints_vsub_mem_invariants`: let `G` act on an abelian group `J` by
  additive automorphisms and on a `J`-torsor `P` affinely with that linear part,
  `g • (j +ᵥ p) = g • j +ᵥ g • p`.  If the fixed set `P^G` is non-empty, then the
  invariant subgroup `J^G` acts on `P^G` simply transitively: translating by an
  invariant element preserves `P^G`, the difference of two fixed points is
  invariant, and every choice of base point `p₀ ∈ P^G` gives a bijection
  `P^G ≃ J^G`, `p ↦ p -ᵥ p₀`.
* For a lattice `L` in a `ℚ`-vector space `V` on which `G` acts linearly with
  `V^G = 0`, the torus `J = V/L` has `J^G ≅ H¹(G, L)`, through the connecting
  map `δ(v) = (g ↦ g • v - v)`.  Here `H¹(G, L)` is the quotient of the
  `L`-valued `1`-cocycles `c(gh) = c(g) + g • c(h)` by the coboundaries
  `g ↦ g • l - l` with `l ∈ L` (`oneCocycles`, `oneCoboundaries`), written out
  explicitly.  The three facts are: a class `v + L` is `G`-fixed exactly when
  `δ(v)` is `L`-valued (`mk_fixed_iff`); `δ(v)` is a coboundary exactly when
  `v ∈ L`, by `V^G = 0` (`connecting_mem_oneCoboundaries_iff`); and, for finite
  `G`, every `L`-valued cocycle is some `δ(v)` (`exists_connecting_eq`), by
  averaging, which proves `H¹(G, V) = 0`.  Together they say that `δ` induces
  an isomorphism from `(V/L)^G` onto `H¹(G, L)`.

The geometric inputs of the presentation-torsor argument (the intermediate
Jacobian `J = V/L` with `L = H₁(J, ℤ)`, its torsor of degree-two cycle classes,
and the identification of fixed points with presentations) are not
formalized here.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

section Torsor

variable (G : Type*) {J P : Type*} [Group G] [AddCommGroup J] [AddTorsor J P]
  [DistribMulAction G J] [MulAction G P]

/-- The invariant subgroup `J^G = {j | g • j = j for all g}`. -/
def invariants : AddSubgroup J where
  carrier := {j | ∀ g : G, g • j = j}
  zero_mem' := fun g => smul_zero g
  add_mem' := fun ha hb g => by rw [smul_add, ha g, hb g]
  neg_mem' := fun ha g => by rw [smul_neg, ha g]

variable {G}

/-- Translating a fixed point by an invariant element gives a fixed point. -/
theorem fixedPoints_vadd_mem
    (haff : ∀ (g : G) (j : J) (p : P), g • (j +ᵥ p) = g • j +ᵥ g • p)
    {j : J} (hj : j ∈ invariants G) {p : P} (hp : ∀ g : G, g • p = p) :
    ∀ g : G, g • (j +ᵥ p) = j +ᵥ p := fun g => by
  rw [haff, hj g, hp g]

/-- The difference of two fixed points is invariant. -/
theorem fixedPoints_vsub_mem_invariants
    (haff : ∀ (g : G) (j : J) (p : P), g • (j +ᵥ p) = g • j +ᵥ g • p)
    {p q : P} (hp : ∀ g : G, g • p = p) (hq : ∀ g : G, g • q = q) :
    q -ᵥ p ∈ invariants G := fun g => by
  have h := haff g (q -ᵥ p) p
  rw [vsub_vadd, hq g, hp g] at h
  exact vadd_right_cancel p (h.symm.trans (vsub_vadd q p).symm)

/-- A non-empty fixed set of an affine action is a torsor under the invariants
of the linear part: the choice of a fixed base point `p₀` identifies the fixed
set with `J^G` by `p ↦ p -ᵥ p₀`, with inverse `j ↦ j +ᵥ p₀`. -/
def fixedPointsEquivInvariants
    (haff : ∀ (g : G) (j : J) (p : P), g • (j +ᵥ p) = g • j +ᵥ g • p)
    (p₀ : P) (hp₀ : ∀ g : G, g • p₀ = p₀) :
    {p : P // ∀ g : G, g • p = p} ≃ invariants G (J := J) where
  toFun p := ⟨p.1 -ᵥ p₀, fixedPoints_vsub_mem_invariants haff hp₀ p.2⟩
  invFun j := ⟨j.1 +ᵥ p₀, fixedPoints_vadd_mem haff j.2 hp₀⟩
  left_inv p := Subtype.ext (vsub_vadd p.1 p₀)
  right_inv j := Subtype.ext (vadd_vsub j.1 p₀)

end Torsor

section Cohomology

variable {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]

/-- The `L`-valued `1`-cocycles: maps `c : G → V` with values in `L` and
`c(gh) = c(g) + g • c(h)`. -/
def oneCocycles (L : AddSubgroup V) : AddSubgroup (G → V) where
  carrier := {c | (∀ g, c g ∈ L) ∧ ∀ g h, c (g * h) = c g + g • c h}
  zero_mem' := ⟨fun _ => L.zero_mem, fun g h => by simp⟩
  add_mem' := fun {a b} ha hb =>
    ⟨fun g => L.add_mem (ha.1 g) (hb.1 g), fun g h => by
      simp only [Pi.add_apply, ha.2 g h, hb.2 g h, smul_add]
      abel⟩
  neg_mem' := fun {a} ha =>
    ⟨fun g => L.neg_mem (ha.1 g), fun g h => by
      simp only [Pi.neg_apply, ha.2 g h, smul_neg]
      abel⟩

/-- The `L`-valued `1`-coboundaries: maps `g ↦ g • l - l` with `l ∈ L`. -/
def oneCoboundaries (L : AddSubgroup V) : AddSubgroup (G → V) where
  carrier := {c | ∃ l ∈ L, ∀ g, c g = g • l - l}
  zero_mem' := ⟨0, L.zero_mem, fun g => by simp⟩
  add_mem' := fun {a b} ⟨l, hl, ha⟩ ⟨m, hm, hb⟩ =>
    ⟨l + m, L.add_mem hl hm, fun g => by
      simp only [Pi.add_apply, ha g, hb g, smul_add]
      abel⟩
  neg_mem' := fun {a} ⟨l, hl, ha⟩ =>
    ⟨-l, L.neg_mem hl, fun g => by
      simp only [Pi.neg_apply, ha g, smul_neg]
      abel⟩

variable (G) in
/-- The connecting map `δ(v) = (g ↦ g • v - v)`. -/
def connecting (v : V) : G → V :=
  fun g => g • v - v

/-- The class of `v` in `V/L` is fixed by `G` exactly when `δ(v)` takes values
in `L`. -/
theorem mk_fixed_iff (L : AddSubgroup V) (v : V) :
    (∀ g : G, (QuotientAddGroup.mk (g • v) : V ⧸ L) = QuotientAddGroup.mk v) ↔
      ∀ g : G, connecting G v g ∈ L := by
  refine forall_congr' fun g => ?_
  rw [QuotientAddGroup.eq, connecting]
  constructor
  · intro h
    have := L.neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this
  · intro h
    have := L.neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this

/-- `δ(v)` is a cocycle whenever it is `L`-valued. -/
theorem connecting_mem_oneCocycles (L : AddSubgroup V) {v : V}
    (hv : ∀ g : G, connecting G v g ∈ L) : connecting G v ∈ oneCocycles L :=
  ⟨hv, fun g h => by
    simp only [connecting, mul_smul, smul_sub]
    abel⟩

/-- With `V^G = 0`, `δ(v)` is a coboundary exactly when `v ∈ L`. -/
theorem connecting_mem_oneCoboundaries_iff (L : AddSubgroup V)
    (hinv : ∀ v : V, (∀ g : G, g • v = v) → v = 0) (v : V) :
    connecting G v ∈ oneCoboundaries L ↔ v ∈ L := by
  constructor
  · rintro ⟨l, hl, h⟩
    have hfix : ∀ g : G, g • (v - l) = v - l := fun g => by
      have := h g
      simp only [connecting] at this
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp this
    have : v - l = 0 := hinv _ hfix
    rw [sub_eq_zero.mp this]
    exact hl
  · intro hv
    exact ⟨v, hv, fun g => rfl⟩

/-- `H¹(G, V) = 0` for a finite group acting linearly on a `ℚ`-vector space, in
the form used: every `L`-valued cocycle is `δ(v)` for some `v ∈ V`, namely
`v = -(1/|G|) ∑_h c(h)`. -/
theorem exists_connecting_eq [Fintype G] [Module ℚ V] [SMulCommClass G ℚ V]
    (L : AddSubgroup V) {c : G → V} (hc : c ∈ oneCocycles L) :
    ∃ v : V, (∀ g : G, connecting G v g ∈ L) ∧ connecting G v = c := by
  set S : V := ∑ h, c h with hS
  set q : ℚ := (Fintype.card G : ℚ)⁻¹ with hq
  have hcard : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∀ g : G, S - g • S = (Fintype.card G : ℚ) • c g := fun g => by
    have h1 : ∑ h, c (g * h) = S := Equiv.sum_comp (Equiv.mulLeft g) c
    have h2 : ∑ h, c (g * h) = Fintype.card G • c g + g • S := by
      simp only [hc.2 g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        hS, Finset.smul_sum]
    rw [Nat.cast_smul_eq_nsmul ℚ]
    rw [h1] at h2
    exact sub_eq_iff_eq_add.mpr h2
  have hδ : connecting G (-(q • S)) = c := funext fun g => by
    simp only [connecting]
    rw [smul_neg, smul_comm g q S, sub_neg_eq_add, neg_add_eq_sub, ← smul_sub, key g, smul_smul,
      hq, inv_mul_cancel₀ hcard, one_smul]
  exact ⟨-(q • S), fun g => by rw [hδ]; exact hc.1 g, hδ⟩

end Cohomology

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
