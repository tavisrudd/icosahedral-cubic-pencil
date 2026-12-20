import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.TriangleSignCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

/-!
# The cubic forms `s`, `c` and `g₃` of the icosahedral pencil

Coordinates are `x : Fin 6 → R` over an arbitrary commutative ring `R`, indexed
by the labels of `P¹(F₅)` fixed in `ProjectiveLineFive` (label `0` is `∞`,
label `i + 1` is `i ∈ F₅`).  The sum-zero hyperplane `H` is `∑ ω, x ω = 0`.

* `powerSumCubic x = ∑ ω, x ω ^ 3` is the form `s`.
* `paleyTriangleCubic x = ∑_{i<j<k} S_ij S_jk S_ki x_i x_j x_k` is the form `c`,
  a sum over the twenty three-element subsets of `P¹(F₅)` with their triangle
  signs.
* `orbitCubic x` is the form `g₃`: the sum of `x_i x_j x_k` over the
  `PSL₂(F₅)`-orbit of the subset `{∞, 0, 1}`.
* `pencilCubic t x = s + t c` is the member `X_t` of the pencil.

A matrix `[[a, b], [c, d]]` over `F₅` acts on forms by the substitution
`x_ω ↦ x_{(aω+b)/(cω+d)}`, that is `F ↦ F ∘ (x ↦ x ∘ mobiusLabel a b c d)`.

Terminal results:

* `paleyTriangleCubic_comp_mobius`: an invertible matrix multiplies `c` by the
  quadratic character of its determinant.  Hence `c` is invariant under
  `SL₂(F₅)`, that is under `PSL₂(F₅)` acting on `P¹(F₅)`
  (`paleyTriangleCubic_comp_specialLinear`), and an element of `PGL₂(F₅)` with
  non-square determinant changes its sign
  (`paleyTriangleCubic_comp_of_not_isSquare_det`).
* `powerSumCubic_comp_perm`: `s` is invariant under every permutation.
* `pencil_model_identity`: on `H`,
  `(h - 1) s + 6 g₃ = h s + 3 c` for every `h ∈ R`.

The invariance of `c` is first proved in the universal case
`R = ℤ[x_0, …, x_5]` and then specialized by evaluation.  In the universal ring
the ordered triangle sum equals `6 c`, and the ordered sum transforms by the
finite certificate `triangleSign_mobius`; division by `6` is valid there
because `ℤ[x_0, …, x_5]` is a domain of characteristic zero.  All finite steps
are kernel-checked; no external data is used.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Finset

variable {R : Type*} [CommRing R]

/-- The form `s = ∑_ω x_ω³` on `R^Ω`. -/
def powerSumCubic (x : Fin 6 → R) : R :=
  ∑ ω, x ω ^ 3

/-- The Paley triangle form `c = ∑_{i<j<k} S_ij S_jk S_ki x_i x_j x_k`, the sum
over the three-element subsets of `P¹(F₅)` weighted by their triangle signs. -/
def paleyTriangleCubic (x : Fin 6 → R) : R :=
  ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then (triangleSign i j k : R) * x i * x j * x k else 0

/-- The orbit form `g₃`: the sum of `x_i x_j x_k` over the three-element subsets
`{i, j, k}` in the `PSL₂(F₅)`-orbit of `{∞, 0, 1}`. -/
def orbitCubic (x : Fin 6 → R) : R :=
  ∑ i, ∑ j, ∑ k, if i < j ∧ j < k ∧ InTripleOrbit 0 1 2 i j k then x i * x j * x k else 0

/-- The member `X_t = {s + t c = 0}` of the pencil, as a cubic form. -/
def pencilCubic (t : R) (x : Fin 6 → R) : R :=
  powerSumCubic x + t * paleyTriangleCubic x

/-- The triangle form summed over all ordered triples of labels. -/
def orderedTriangleCubic (x : Fin 6 → R) : R :=
  ∑ i, ∑ j, ∑ k, (triangleSign i j k : R) * x i * x j * x k

/-- Expanding both sums: the ordered triangle sum is six times `c`, because the
triangle sign is symmetric in its three labels and vanishes when two coincide. -/
theorem orderedTriangleCubic_eq_six_mul (x : Fin 6 → R) :
    orderedTriangleCubic x = 6 * paleyTriangleCubic x := by
  simp only [orderedTriangleCubic, paleyTriangleCubic, Fin.sum_univ_six]
  simp [triangleSign, paleyMatrix]
  ring

/-- Reindexing by a permutation `σ` that multiplies every triangle sign by
`ε` with `ε² = 1` multiplies the ordered triangle sum by `ε`. -/
theorem orderedTriangleCubic_comp (σ : Equiv.Perm (Fin 6)) (ε : ℤ) (hε : ε * ε = 1)
    (hσ : ∀ i j k, triangleSign (σ i) (σ j) (σ k) = ε * triangleSign i j k)
    (x : Fin 6 → R) :
    orderedTriangleCubic (x ∘ σ) = (ε : R) * orderedTriangleCubic x := by
  have hx : orderedTriangleCubic x = (ε : R) * orderedTriangleCubic (x ∘ σ) := by
    calc orderedTriangleCubic x
        = ∑ i, ∑ j, ∑ k, (triangleSign (σ i) (σ j) (σ k) : R) * x (σ i) * x (σ j) * x (σ k) := by
          unfold orderedTriangleCubic
          refine (Fintype.sum_equiv σ _ _ fun i => ?_).symm
          refine Fintype.sum_equiv σ _ _ fun j => ?_
          exact Fintype.sum_equiv σ _ _ fun k => rfl
      _ = (ε : R) * orderedTriangleCubic (x ∘ σ) := by
          simp only [orderedTriangleCubic, mul_sum, hσ, Function.comp_apply]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          push_cast
          ring
  rw [hx, ← mul_assoc, ← Int.cast_mul, hε, Int.cast_one, one_mul]

/-- `c` commutes with ring homomorphisms applied to the coordinates. -/
theorem paleyTriangleCubic_map {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 6 → R) :
    paleyTriangleCubic (f ∘ x) = f (paleyTriangleCubic x) := by
  simp only [paleyTriangleCubic, map_sum, Function.comp_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- An invertible matrix `[[a, b], [c, d]]` over `F₅` multiplies the Paley
triangle form `c` by the quadratic character of `ad - bc`:
`c(x ∘ m) = χ(ad - bc) · c(x)`, over every commutative ring. -/
theorem paleyTriangleCubic_comp_mobius (a b c d : ZMod 5) (h : a * d - b * c ≠ 0)
    (x : Fin 6 → R) :
    paleyTriangleCubic (x ∘ mobiusLabel a b c d) =
      (quadraticCharFive (a * d - b * c) : R) * paleyTriangleCubic x := by
  set ε := quadraticCharFive (a * d - b * c) with hεdef
  have hε : ε * ε = 1 := by
    have key : ∀ u : ZMod 5, u ≠ 0 → quadraticCharFive u * quadraticCharFive u = 1 := by
      decide
    exact key _ h
  let σ := mobiusPerm a b c d h
  have hσ : ∀ i j k, triangleSign (σ i) (σ j) (σ k) = ε * triangleSign i j k :=
    triangleSign_mobius a b c d h
  -- the universal case
  let P := MvPolynomial (Fin 6) ℤ
  let X : Fin 6 → P := MvPolynomial.X
  have universal : paleyTriangleCubic (X ∘ σ) = (ε : P) * paleyTriangleCubic X := by
    have h6 : (6 : P) * paleyTriangleCubic (X ∘ σ) = 6 * ((ε : P) * paleyTriangleCubic X) := by
      rw [← orderedTriangleCubic_eq_six_mul, orderedTriangleCubic_comp σ ε hε hσ,
        orderedTriangleCubic_eq_six_mul]
      ring
    have hne : (6 : P) ≠ 0 := by
      simp
    exact mul_left_cancel₀ hne h6
  have hev := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) universal
  rw [← paleyTriangleCubic_map, map_mul, ← paleyTriangleCubic_map] at hev
  simpa [X, σ, Function.comp_def, mobiusPerm_apply] using hev

/-- `PSL₂(F₅)`-invariance of `c`: for every matrix `A ∈ SL₂(F₅)`, the
substitution `x_ω ↦ x_{A·ω}` fixes the Paley triangle form. -/
theorem paleyTriangleCubic_comp_specialLinear (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))
    (x : Fin 6 → R) :
    paleyTriangleCubic (x ∘ mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1)) =
      paleyTriangleCubic x := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.2
  rw [paleyTriangleCubic_comp_mobius _ _ _ _ (by rw [hdet]; decide), hdet,
    show quadraticCharFive 1 = 1 by decide]
  simp

/-- An element of `PGL₂(F₅)` outside `PSL₂(F₅)`, represented by a matrix
whose determinant is not a square in `F₅`, changes the sign of `c`. -/
theorem paleyTriangleCubic_comp_of_not_isSquare_det
    (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) (hA : ¬ IsSquare A.det) (x : Fin 6 → R) :
    paleyTriangleCubic (x ∘ mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1)) =
      -paleyTriangleCubic x := by
  rw [Matrix.det_fin_two] at hA
  have key : ∀ u : ZMod 5, ¬ IsSquare u → u ≠ 0 ∧ quadraticCharFive u = -1 := by
    decide
  obtain ⟨hne, hχ⟩ := key _ hA
  rw [paleyTriangleCubic_comp_mobius _ _ _ _ hne, hχ]
  simp

/-- The power-sum form `s` is invariant under every permutation of the six
coordinates. -/
theorem powerSumCubic_comp_perm (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → R) :
    powerSumCubic (x ∘ σ) = powerSumCubic x := by
  simp only [powerSumCubic, Function.comp_apply]
  exact Equiv.sum_comp σ (fun ω => x ω ^ 3)

/-- The orbit form `g₃` is the sum of the monomials of the three-element subsets
with triangle sign `1` (finite certificate `mem_orbit_iff_triangleSign`). -/
theorem orbitCubic_eq_positive_triangles (x : Fin 6 → R) :
    orbitCubic x =
      ∑ i, ∑ j, ∑ k, if i < j ∧ j < k ∧ triangleSign i j k = 1 then x i * x j * x k else 0 := by
  unfold orbitCubic
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hij : i < j
  · by_cases hjk : j < k
    · simp only [hij, hjk, true_and, (mem_orbit_iff_triangleSign i j k hij hjk).1]
    · simp [hjk]
  · simp [hij]

/-- The model identity of the pencil on the sum-zero hyperplane `H`: for every
`h ∈ R` and every `x` with `∑ x_ω = 0`,
`(h - 1) s(x) + 6 g₃(x) = h s(x) + 3 c(x)`, where `g₃` is the orbit form of
`{∞, 0, 1}`.  So the member `(h - 1) ∑ x_ω³ + 6 g₃ = 0` is `X_t` with `t = 3/h`. -/
theorem pencil_model_identity (h : R) (x : Fin 6 → R) (hx : ∑ ω, x ω = 0) :
    (h - 1) * powerSumCubic x + 6 * orbitCubic x = h * powerSumCubic x + 3 * paleyTriangleCubic x := by
  rw [orbitCubic_eq_positive_triangles]
  simp only [powerSumCubic, paleyTriangleCubic, Fin.sum_univ_six] at hx ⊢
  simp [triangleSign, paleyMatrix]
  linear_combination
    (-((x 0 + x 1 + x 2 + x 3 + x 4 + x 5) ^ 2 -
      3 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 0 * x 4 + x 0 * x 5 + x 1 * x 2 + x 1 * x 3 +
        x 1 * x 4 + x 1 * x 5 + x 2 * x 3 + x 2 * x 4 + x 2 * x 5 + x 3 * x 4 + x 3 * x 5 +
        x 4 * x 5))) * hx

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
