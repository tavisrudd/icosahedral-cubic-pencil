import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.AffineFixedPointTorsor

/-!
# Reviewer terminals: the group theory of the presentation torsor

For a group `G` acting affinely on a torsor, a non-empty fixed set is a torsor
under the invariants of the linear part; and for a lattice `L` in a
`ℚ`-vector space `V` with `V^G = 0` and `G` finite, the invariants of `V/L`
are `H¹(G, L)`, through the connecting map `δ(v) = (g ↦ g • v - v)`.  These
are the group-theoretic steps of the presentation-torsor argument, stated for
an arbitrary group; the geometric identification of presentations with fixed
points of the degree-two Abel–Jacobi torsor is not part of these statements.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- A non-empty fixed set of an affine action is a torsor under the invariants
of the linear part: translation by an invariant element preserves fixed points,
the difference of two fixed points is invariant, and a fixed base point `p₀`
gives the bijection `p ↦ p -ᵥ p₀` from the fixed set onto `J^G`. -/
theorem affineFixedPoints_torsor {G J P : Type*} [Group G] [AddCommGroup J] [AddTorsor J P]
    [DistribMulAction G J] [MulAction G P]
    (haff : ∀ (g : G) (j : J) (p : P), g • (j +ᵥ p) = g • j +ᵥ g • p)
    (p₀ : P) (hp₀ : ∀ g : G, g • p₀ = p₀) :
    (∀ j ∈ invariants G (J := J), ∀ p : P, (∀ g : G, g • p = p) →
        ∀ g : G, g • (j +ᵥ p) = j +ᵥ p) ∧
      (∀ p q : P, (∀ g : G, g • p = p) → (∀ g : G, g • q = q) → q -ᵥ p ∈ invariants G) ∧
      Function.Bijective
        (fun p : {p : P // ∀ g : G, g • p = p} => (⟨p.1 -ᵥ p₀,
          fixedPoints_vsub_mem_invariants haff hp₀ p.2⟩ : invariants G (J := J))) :=
  ⟨fun _ hj _ hp => fixedPoints_vadd_mem haff hj hp,
    fun _ _ hp hq => fixedPoints_vsub_mem_invariants haff hp hq,
    (fixedPointsEquivInvariants haff p₀ hp₀).bijective⟩

/-- `(V/L)^G ≅ H¹(G, L)` for a finite group `G` acting linearly on a
`ℚ`-vector space `V` with `V^G = 0` and a subgroup `L`: the class of `v` is
fixed exactly when `δ(v)` is `L`-valued; such a `δ(v)` is a cocycle, and a
coboundary exactly when `v ∈ L`; and every `L`-valued cocycle is some `δ(v)`. -/
theorem torusInvariants_firstCohomology {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] [DistribMulAction G V] [SMulCommClass G ℚ V]
    (L : AddSubgroup V) (hinv : ∀ v : V, (∀ g : G, g • v = v) → v = 0) :
    (∀ v : V, (∀ g : G, (QuotientAddGroup.mk (g • v) : V ⧸ L) = QuotientAddGroup.mk v) ↔
        ∀ g : G, connecting G v g ∈ L) ∧
      (∀ v : V, (∀ g : G, connecting G v g ∈ L) → connecting G v ∈ oneCocycles L) ∧
      (∀ v : V, connecting G v ∈ oneCoboundaries L ↔ v ∈ L) ∧
      (∀ c ∈ oneCocycles (G := G) L, ∃ v : V, (∀ g : G, connecting G v g ∈ L) ∧
        connecting G v = c) :=
  ⟨mk_fixed_iff L, fun _ hv => connecting_mem_oneCocycles L hv,
    connecting_mem_oneCoboundaries_iff L hinv, fun _ hc => exists_connecting_eq L hc⟩

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
