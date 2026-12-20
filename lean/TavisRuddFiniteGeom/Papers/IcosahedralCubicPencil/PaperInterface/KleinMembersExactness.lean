import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinMemberExactness

/-!
# Reviewer terminal: exactly four finite members are projectively equivalent to Klein's cubic

Notation is that of `PaperInterface.SpecialMembers`: `pencilCubic t x = s(x) + t c(x)` is
the member `X_t`, evaluated at the point `sumZeroLift y` of `H` with coordinates
`y₀, …, y₄`, and `kleinCubicForm w = ∑_{i ∈ ℤ/5} w_i² w_{i+1}` is Klein's cubic.

The terminal is conditional on one named hypothesis, `AdlerBound K`: the projective
linear automorphisms of Klein's cubic threefold over `K` form a finite set with at most
`660` elements.  For `K = ℂ` this follows from A. Adler, *On the automorphism group of
a certain cubic threefold*, Amer. J. Math. 100 (1978), 1275–1280, which shows that the
automorphism group of the threefold is `PSL₂(F₁₁)`.  The field assumptions are explicit below. Lean does not prove `AdlerBound`.

The terminal compares members with Klein's cubic up to projective linear equivalence
(`IsProjectivelyKlein`).  Isomorphism of the cubic threefolds as abstract varieties is
the same relation by the theorem of Matsumura and Monsky that isomorphisms of smooth
hypersurfaces of dimension at least three and degree at least three are linear; that
step is not formalized here.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix

/-- **Klein's members (conditional on Adler's bound).**  Let `K` be a field with
`2, 3, 11, 23 ≠ 0` containing a root `ζ` of `ζ¹⁰ + ⋯ + ζ + 1`, and assume
`AdlerBound K`.  The finite member `X_t` is projectively equivalent to Klein's cubic (an
invertible linear map `A` with `Klein(A y) = κ (s + t c)(y)`, `κ ≠ 0`) exactly when
`(9t - 4)² = -11` or `(9t + 4)² = -11`. -/
theorem kleinMember_exactness {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h11 : (11 : K) ≠ 0) (h23 : (23 : K) ≠ 0) (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (hAdler : AdlerBound K) (t : K) :
    (∃ A : Matrix (Fin 5) (Fin 5) K, IsUnit A ∧ ∃ κ : K, κ ≠ 0 ∧
        ∀ y : Fin 5 → K, kleinCubicForm (A *ᵥ y) = κ * pencilCubic t (sumZeroLift y)) ↔
      (9 * t - 4) ^ 2 = -11 ∨ (9 * t + 4) ^ 2 = -11 :=
  isProjectivelyKlein_iff ζ hζ h2 h3 h11 h23 hAdler t

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
