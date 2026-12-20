import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PencilForms

/-!
# Reviewer terminals: coordinates of the pencil

Statements about the cubic forms `s = ∑ x_ω³` (`powerSumCubic`),
`c = ∑_{i<j<k} S_ij S_jk S_ki x_i x_j x_k` (`paleyTriangleCubic`) and the orbit
form `g₃` (`orbitCubic`) on `R^Ω`, `Ω = P¹(F₅)`, over an arbitrary commutative
ring `R`.  Points of `Ω` are labelled by `Fin 6` with `0 ↦ ∞` and `i + 1 ↦ i`;
a matrix `[[a, b], [c, d]]` over `F₅` acts on `Ω` by `mobiusLabel a b c d` and
on forms by substitution.  The triangle-sign and orbit facts are exhaustive
kernel computations; the rest are ring identities.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- The triangle sign of the Paley matrix is constant on each of the two
`PSL₂(F₅)`-orbits of three-element subsets of `P¹(F₅)`: a subset `{i, j, k}`
(`i < j < k`) is in the orbit of `{∞, 0, 1}` exactly when its sign is `1`, and
in the orbit of `{∞, 0, 2}` exactly when its sign is `-1`. -/
theorem pencil_triangleSign_constant_on_orbits (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
    (InTripleOrbit 0 1 2 i j k ↔ triangleSign i j k = 1) ∧
      (InTripleOrbit 0 1 3 i j k ↔ triangleSign i j k = -1) :=
  mem_orbit_iff_triangleSign i j k hij hjk

/-- `PSL₂(F₅)`-invariance of `c`: every `A ∈ SL₂(F₅)`, acting on `P¹(F₅)` by
fractional linear maps, fixes the Paley triangle form under substitution. -/
theorem pencil_paleyTriangleCubic_invariant {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (x : Fin 6 → R) :
    paleyTriangleCubic (x ∘ mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1)) =
      paleyTriangleCubic x :=
  paleyTriangleCubic_comp_specialLinear A x

/-- An element of `PGL₂(F₅)` outside `PSL₂(F₅)`, represented by a matrix with
non-square determinant, changes the sign of `c`. -/
theorem pencil_paleyTriangleCubic_odd_sign {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) (hA : ¬ IsSquare A.det) (x : Fin 6 → R) :
    paleyTriangleCubic (x ∘ mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1)) =
      -paleyTriangleCubic x :=
  paleyTriangleCubic_comp_of_not_isSquare_det A hA x

/-- `s = ∑ x_ω³` is invariant under every permutation of `Ω`. -/
theorem pencil_powerSumCubic_invariant {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → R) :
    powerSumCubic (x ∘ σ) = powerSumCubic x :=
  powerSumCubic_comp_perm σ x

/-- The model identity on the sum-zero hyperplane `H`: for every `h` and every
`x` with `∑ x_ω = 0`, `(h - 1) s + 6 g₃ = h s + 3 c`, where `g₃` sums the
monomials of the `PSL₂(F₅)`-orbit of `{∞, 0, 1}`. -/
theorem pencil_model_identity_on_sumZero {R : Type*} [CommRing R]
    (h : R) (x : Fin 6 → R) (hx : ∑ ω, x ω = 0) :
    (h - 1) * powerSumCubic x + 6 * orbitCubic x =
      h * powerSumCubic x + 3 * paleyTriangleCubic x :=
  pencil_model_identity h x hx

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
