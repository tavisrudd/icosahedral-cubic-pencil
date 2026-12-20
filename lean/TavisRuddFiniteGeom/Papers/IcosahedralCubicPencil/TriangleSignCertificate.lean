import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.ProjectiveLineFive

/-!
# Finite certificates for the triangle signs of the Paley matrix

Two exhaustive checks, both by kernel reduction (`decide +kernel`) over the
stated finite domain, with no external data:

* `triangleSign_mobius`: for every invertible matrix `[[a, b], [c, d]]` over
  `F₅` and every ordered triple of labels, moving the triple by the fractional
  linear map multiplies its triangle sign by the quadratic character of
  `ad - bc`.  So `PSL₂(F₅)` (determinant one) preserves every triangle sign,
  and an element of `PGL₂(F₅)` outside `PSL₂(F₅)` (non-square determinant)
  reverses every non-zero one.
* `mem_orbit_iff_triangleSign`: the twenty three-element subsets of `P¹(F₅)`
  form two `PSL₂(F₅)`-orbits, the orbit of `{∞, 0, 1}` (triangle sign `1`) and
  the orbit of `{∞, 0, 2}` (triangle sign `-1`).
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- Exhaustive check: for every invertible `[[a, b], [c, d]]` over `F₅` and all
labels `i, j, k`, the triangle sign of the moved triple is `χ(ad - bc)` times
the triangle sign of `(i, j, k)`, where `χ` is the quadratic character. -/
theorem triangleSign_mobius :
    ∀ a b c d : ZMod 5, a * d - b * c ≠ 0 → ∀ i j k : Fin 6,
      triangleSign (mobiusLabel a b c d i) (mobiusLabel a b c d j) (mobiusLabel a b c d k) =
        quadraticCharFive (a * d - b * c) * triangleSign i j k := by
  decide +kernel

/-- The fractional linear map of `[[a, b], [c, d]]` carries the three labels
`p, q, r` onto the set `{i, j, k}`. -/
def MapsTripleOnto (a b c d : ZMod 5) (p q r i j k : Fin 6) : Prop :=
  ∀ m : Fin 6,
    (m = mobiusLabel a b c d p ∨ m = mobiusLabel a b c d q ∨ m = mobiusLabel a b c d r) ↔
      (m = i ∨ m = j ∨ m = k)

instance (a b c d : ZMod 5) (p q r i j k : Fin 6) :
    Decidable (MapsTripleOnto a b c d p q r i j k) := by
  unfold MapsTripleOnto
  infer_instance

/-- The set `{i, j, k}` lies in the `PSL₂(F₅)`-orbit of the set `{p, q, r}`:
some matrix of determinant one carries `{p, q, r}` onto `{i, j, k}`. -/
def InTripleOrbit (p q r i j k : Fin 6) : Prop :=
  ∃ a b c d : ZMod 5, a * d - b * c = 1 ∧ MapsTripleOnto a b c d p q r i j k

instance (p q r i j k : Fin 6) : Decidable (InTripleOrbit p q r i j k) := by
  unfold InTripleOrbit
  infer_instance

/-- Exhaustive check over the twenty increasing label triples: a three-element
subset lies in the `PSL₂(F₅)`-orbit of `{∞, 0, 1}` (labels `0, 1, 2`) exactly
when its triangle sign is `1`, and in the orbit of `{∞, 0, 2}` (labels
`0, 1, 3`) exactly when its triangle sign is `-1`. -/
theorem mem_orbit_iff_triangleSign :
    ∀ i j k : Fin 6, i < j → j < k →
      (InTripleOrbit 0 1 2 i j k ↔ triangleSign i j k = 1) ∧
        (InTripleOrbit 0 1 3 i j k ↔ triangleSign i j k = -1) := by
  decide +kernel

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
