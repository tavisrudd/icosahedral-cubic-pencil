import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Linear substitutions acting on binary quartics, binary quintics and skew forms

Let `R` be a commutative ring and `g = [[g₀₀, g₀₁], [g₁₀, g₁₁]]` a `2 × 2` matrix
over `R`.  The substitution `(u, v) ↦ (g₀₀ u + g₀₁ v, g₁₀ u + g₁₁ v)` acts on
binary forms of degree `n` by `f ↦ f ∘ g`.

* `binarySubstitution n g` is its matrix in the monomial basis
  `e_i = u^{n-i} v^i`: the `j`-th column lists the coefficients of
  `e_j ∘ g = (g₀₀ u + g₀₁ v)^{n-j} (g₁₀ u + g₁₁ v)^j`
  (`binarySubstitution_five_form`).
* A binary quartic is written `ξ = ∑_k x_k (4 choose k) u^{4-k} v^k`, with
  coordinates `x : Fin 5 → R`.  `quarticCoordinateAction g` is the matrix
  sending the coordinates of `ξ` to those of `ξ ∘ g`
  (`quarticCoordinateAction_form`).
* An `R`-linear map `N : H → ∧²V^∨` from the quartics `H` to skew bilinear forms
  on the quintics `V` is recorded as five `6 × 6` matrices `N k`, the values on
  the coordinate vectors: `N(x) = ∑_k x_k N_k` is the Gram matrix of the form
  in the basis `e_0, …, e_5`.  `presentationAction g N` is the map
  `x ↦ S(g)ᵀ N(T(g) x) S(g)`, with `S = binarySubstitution 5` and
  `T = quarticCoordinateAction`; `N` is equivariant for `g` exactly when
  `presentationAction g N = N`, that is
  `N(ξ ∘ g)(e ∘ g, e' ∘ g) = N(ξ)(e, e')` for all quartics `ξ` and quintics
  `e, e'`.

The substitution action is a right action: `binarySubstitution n (g * h)` is
`binarySubstitution n h * binarySubstitution n g` for `n = 4, 5`
(`binarySubstitution_four_mul`, `binarySubstitution_five_mul`).  Consequently
`presentationAction (g * h) = presentationAction g ∘ presentationAction h`
(`presentationAction_mul`), so the set of matrices for which a given `N` is
equivariant is closed under products, and within a group under inverses.  All
identities are polynomial identities in the entries, checked by `ring`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Finset Matrix

variable {R : Type*} [CommRing R]

/-- The matrix of `f ↦ f ∘ g` on binary forms of degree `n` in the basis
`e_i = u^{n-i} v^i`: entry `(i, j)` is the coefficient of `u^{n-i} v^i` in
`(g₀₀ u + g₀₁ v)^{n-j} (g₁₀ u + g₁₁ v)^j`, expanded by the binomial theorem. -/
def binarySubstitution (n : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    ∑ k ∈ range (n - j + 1), ∑ l ∈ range (j + 1),
      if k + l = (i : ℕ) then
        ((((n - j).choose k * (j : ℕ).choose l : ℕ)) : R) *
          (g 0 0 ^ (n - j - k) * g 0 1 ^ k * g 1 0 ^ ((j : ℕ) - l) * g 1 1 ^ l)
      else 0

/-- The matrix sending the coordinates `x` of a binary quartic
`ξ = ∑_k x_k (4 choose k) u^{4-k} v^k` to the coordinates of `ξ ∘ g`. -/
def quarticCoordinateAction (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 5) (Fin 5) R :=
  (binarySubstitution 4 gᵀ)ᵀ

/-- The binary quartic with coordinates `x`, evaluated at `(u, v)`:
`∑_k x_k (4 choose k) u^{4-k} v^k`. -/
def binaryQuartic (x : Fin 5 → R) (u v : R) : R :=
  x 0 * u ^ 4 + 4 * x 1 * u ^ 3 * v + 6 * x 2 * u ^ 2 * v ^ 2 + 4 * x 3 * u * v ^ 3 + x 4 * v ^ 4

/-- The binary quintic `∑_i c_i u^{5-i} v^i`, evaluated at `(u, v)`. -/
def binaryQuintic (c : Fin 6 → R) (u v : R) : R :=
  c 0 * u ^ 5 + c 1 * u ^ 4 * v + c 2 * u ^ 3 * v ^ 2 + c 3 * u ^ 2 * v ^ 3 + c 4 * u * v ^ 4 +
    c 5 * v ^ 5

/-- `binarySubstitution 5 g` is the matrix of `f ↦ f ∘ g` on binary quintics:
the quintic with coefficient vector `S(g) c` is `f_c ∘ g`. -/
theorem binarySubstitution_five_form (g : Matrix (Fin 2) (Fin 2) R) (c : Fin 6 → R) (u v : R) :
    binaryQuintic (binarySubstitution 5 g *ᵥ c) u v =
      binaryQuintic c (g 0 0 * u + g 0 1 * v) (g 1 0 * u + g 1 1 * v) := by
  simp only [binaryQuintic, binarySubstitution, mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply]
  norm_num [sum_range_succ, Nat.choose, Fin.val_succ]
  ring

/-- `quarticCoordinateAction g` is the matrix of `ξ ↦ ξ ∘ g` on the
coordinates of binary quartics. -/
theorem quarticCoordinateAction_form (g : Matrix (Fin 2) (Fin 2) R) (x : Fin 5 → R) (u v : R) :
    binaryQuartic (quarticCoordinateAction g *ᵥ x) u v =
      binaryQuartic x (g 0 0 * u + g 0 1 * v) (g 1 0 * u + g 1 1 * v) := by
  simp only [binaryQuartic, quarticCoordinateAction, binarySubstitution, mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_zero, transpose_apply, of_apply]
  norm_num [sum_range_succ, Nat.choose, Fin.val_succ]
  ring

set_option maxHeartbeats 4000000 in
/-- The substitution action on binary quintics is a right action:
`(f ∘ g) ∘ h = f ∘ (g h)`. -/
theorem binarySubstitution_five_mul (g h : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution 5 (g * h) = binarySubstitution 5 h * binarySubstitution 5 g := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply,
      Matrix.mul_apply] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ] <;> ring

set_option maxHeartbeats 4000000 in
/-- The substitution action on binary quartics is a right action. -/
theorem binarySubstitution_four_mul (g h : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution 4 (g * h) = binarySubstitution 4 h * binarySubstitution 4 g := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply,
      Matrix.mul_apply] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ] <;> ring

/-- The identity substitution acts trivially on binary quintics. -/
theorem binarySubstitution_five_one :
    binarySubstitution 5 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ, Matrix.one_apply]

/-- The identity substitution acts trivially on binary quartics. -/
theorem binarySubstitution_four_one :
    binarySubstitution 4 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ, Matrix.one_apply]

set_option maxHeartbeats 4000000 in
/-- Scaling the substitution by `c` scales its action on quintics by `c⁵`. -/
theorem binarySubstitution_five_smul (c : R) (g : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution 5 (c • g) = c ^ 5 • binarySubstitution 5 g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply, smul_apply,
      smul_eq_mul] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ] <;> ring

set_option maxHeartbeats 4000000 in
/-- Scaling the substitution by `c` scales its action on quartics by `c⁴`. -/
theorem binarySubstitution_four_smul (c : R) (g : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution 4 (c • g) = c ^ 4 • binarySubstitution 4 g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply, smul_apply,
      smul_eq_mul] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ] <;> ring

/-- A diagonal substitution `u ↦ a u`, `v ↦ d v` acts diagonally on binary
quintics, by `a^{5-i} d^i` on `u^{5-i} v^i`. -/
theorem binarySubstitution_five_diagonal (a d : R) :
    binarySubstitution 5 !![a, 0; 0, d] =
      Matrix.diagonal ![a ^ 5, a ^ 4 * d, a ^ 3 * d ^ 2, a ^ 2 * d ^ 3, a * d ^ 4, d ^ 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [binarySubstitution, Fin.sum_univ_succ, Fin.sum_univ_zero, of_apply] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ, Matrix.diagonal_apply]

/-- A diagonal substitution acts diagonally on the coordinates of binary
quartics, by `a^{4-k} d^k` on `x_k`. -/
theorem quarticCoordinateAction_diagonal (a d : R) :
    quarticCoordinateAction !![a, 0; 0, d] =
      Matrix.diagonal ![a ^ 4, a ^ 3 * d, a ^ 2 * d ^ 2, a * d ^ 3, d ^ 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quarticCoordinateAction, binarySubstitution, Fin.sum_univ_succ,
      Fin.sum_univ_zero, of_apply, transpose_apply] <;>
    norm_num [sum_range_succ, Nat.choose, Fin.val_succ, Matrix.diagonal_apply]

/-- The substitution matrices commute with ring homomorphisms. -/
theorem binarySubstitution_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) :
    binarySubstitution n (g.map f) = (binarySubstitution n g).map f := by
  ext i j
  simp only [binarySubstitution, of_apply, map_apply, map_sum, apply_ite f, map_zero, map_mul,
    map_pow, map_natCast]

/-- The quartic coordinate action is a right action. -/
theorem quarticCoordinateAction_mul (g h : Matrix (Fin 2) (Fin 2) R) :
    quarticCoordinateAction (g * h) = quarticCoordinateAction h * quarticCoordinateAction g := by
  simp only [quarticCoordinateAction, transpose_mul, binarySubstitution_four_mul]

/-- The identity acts trivially on quartic coordinates. -/
theorem quarticCoordinateAction_one :
    quarticCoordinateAction (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp only [quarticCoordinateAction, transpose_one, binarySubstitution_four_one]

/-- Scaling the substitution by `c` scales the quartic coordinate action by `c⁴`. -/
theorem quarticCoordinateAction_smul (c : R) (g : Matrix (Fin 2) (Fin 2) R) :
    quarticCoordinateAction (c • g) = c ^ 4 • quarticCoordinateAction g := by
  simp only [quarticCoordinateAction, transpose_smul, binarySubstitution_four_smul]

/-- The quartic coordinate action commutes with ring homomorphisms. -/
theorem quarticCoordinateAction_map {S : Type*} [CommRing S] (f : R →+* S)
    (g : Matrix (Fin 2) (Fin 2) R) :
    quarticCoordinateAction (g.map f) = (quarticCoordinateAction g).map f := by
  simp only [quarticCoordinateAction, ← transpose_map, binarySubstitution_map]

/-- The Gram matrix `N(x) = ∑_k x_k N_k` of a linear map from binary quartics to
skew forms on binary quintics, at the quartic with coordinates `x`. -/
def presentationMatrix (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) (x : Fin 5 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  ∑ k, x k • N k

/-- The substitution `g` acting on linear maps `N` from binary quartics to
bilinear forms on binary quintics: `(g · N)(x) = S(g)ᵀ N(T(g) x) S(g)`, recorded by
its values `∑_j T(g)_{jk} S(g)ᵀ N_j S(g)` on the coordinate vectors
(`presentationMatrix_presentationAction`). -/
def presentationAction (g : Matrix (Fin 2) (Fin 2) R) (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) :
    Fin 5 → Matrix (Fin 6) (Fin 6) R :=
  fun k => ∑ j, quarticCoordinateAction g j k •
    ((binarySubstitution 5 g)ᵀ * N j * binarySubstitution 5 g)

/-- `(g · N)(x) = S(g)ᵀ N(T(g) x) S(g)`. -/
theorem presentationMatrix_presentationAction (g : Matrix (Fin 2) (Fin 2) R)
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) (x : Fin 5 → R) :
    presentationMatrix (presentationAction g N) x =
      (binarySubstitution 5 g)ᵀ * presentationMatrix N (quarticCoordinateAction g *ᵥ x) *
        binarySubstitution 5 g := by
  simp only [presentationMatrix, presentationAction, mulVec, dotProduct, Finset.smul_sum,
    smul_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

/-- The action on linear maps is a right action:
`(g h) · N = g · (h · N)`. -/
theorem presentationAction_mul (g h : Matrix (Fin 2) (Fin 2) R)
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) :
    presentationAction (g * h) N = presentationAction g (presentationAction h N) := by
  funext k
  simp only [presentationAction, quarticCoordinateAction_mul, binarySubstitution_five_mul,
    transpose_mul, Matrix.mul_apply, Finset.sum_smul, Matrix.mul_sum, Matrix.sum_mul, smul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp only [Matrix.mul_assoc]

/-- The identity acts trivially on linear maps. -/
theorem presentationAction_one (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) :
    presentationAction 1 N = N := by
  funext k
  simp [presentationAction, quarticCoordinateAction_one, binarySubstitution_five_one,
    Matrix.one_apply, ite_smul]

/-- Scaling the substitution by `c` scales its action on linear maps by `c¹⁴`. -/
theorem presentationAction_smul (c : R) (g : Matrix (Fin 2) (Fin 2) R)
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) :
    presentationAction (c • g) N = c ^ 14 • presentationAction g N := by
  funext k
  simp only [presentationAction, quarticCoordinateAction_smul, binarySubstitution_five_smul,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_smul,
    Finset.smul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

/-- The action on linear maps commutes with ring homomorphisms. -/
theorem presentationAction_map {S : Type*} [CommRing S] (f : R →+* S)
    (g : Matrix (Fin 2) (Fin 2) R) (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) :
    presentationAction (g.map f) (fun k => (N k).map f) =
      fun k => (presentationAction g N k).map f := by
  funext k
  simp only [presentationAction, quarticCoordinateAction_map, binarySubstitution_map,
    ← transpose_map, ← Matrix.map_mul, map_apply]
  rw [← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' (⇑f) _ _ (map_mul f)]

/-- The action on linear maps is additive. -/
theorem presentationAction_add (g : Matrix (Fin 2) (Fin 2) R)
    (N N' : Fin 5 → Matrix (Fin 6) (Fin 6) R) :
    presentationAction g (N + N') = presentationAction g N + presentationAction g N' := by
  funext k
  simp only [presentationAction, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, smul_add,
    Finset.sum_add_distrib]

/-- The action on linear maps commutes with scalars. -/
theorem presentationAction_smul_right (g : Matrix (Fin 2) (Fin 2) R) (c : R)
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) :
    presentationAction g (c • N) = c • presentationAction g N := by
  funext k
  simp only [presentationAction, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum, smul_comm c]

/-- The action on linear maps fixes zero. -/
theorem presentationAction_zero (g : Matrix (Fin 2) (Fin 2) R) :
    presentationAction g (0 : Fin 5 → Matrix (Fin 6) (Fin 6) R) = 0 := by
  funext k
  simp [presentationAction]

/-- The entries of `g · N`:
`(g · N)_k(a, b) = ∑_j ∑_c ∑_d T(g)_{jk} S(g)_{ca} N_j(c, d) S(g)_{db}`. -/
theorem presentationAction_apply (g : Matrix (Fin 2) (Fin 2) R)
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) R) (k : Fin 5) (a b : Fin 6) :
    presentationAction g N k a b =
      ∑ j, ∑ c : Fin 6, ∑ d : Fin 6, quarticCoordinateAction g j k *
        (binarySubstitution 5 g c a * N j c d * binarySubstitution 5 g d b) := by
  simp only [presentationAction, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- A diagonal substitution `diag(a, d)` acts on the entries of `N` by the
weights: `(g · N)_k(i, j) = t_k s_i N_k(i, j) s_j`, with `t_k = a^{4-k} d^k` and
`s_i = a^{5-i} d^i`. -/
theorem presentationAction_diagonal (a d : R) (N : Fin 5 → Matrix (Fin 6) (Fin 6) R)
    (k : Fin 5) (i j : Fin 6) :
    presentationAction !![a, 0; 0, d] N k i j =
      ![a ^ 4, a ^ 3 * d, a ^ 2 * d ^ 2, a * d ^ 3, d ^ 4] k *
        (![a ^ 5, a ^ 4 * d, a ^ 3 * d ^ 2, a ^ 2 * d ^ 3, a * d ^ 4, d ^ 5] i * N k i j *
          ![a ^ 5, a ^ 4 * d, a ^ 3 * d ^ 2, a ^ 2 * d ^ 3, a * d ^ 4, d ^ 5] j) := by
  rw [presentationAction_apply, binarySubstitution_five_diagonal,
    quarticCoordinateAction_diagonal]
  simp only [diagonal_apply]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite]

/-- If `N` is fixed by every element of a set `s` of matrices of determinant one,
it is fixed by every element of the subgroup of `SL₂(R)` they generate. -/
theorem presentationAction_eq_of_mem_closure (s : Set (SpecialLinearGroup (Fin 2) R))
    (N : Fin 5 → Matrix (Fin 6) (Fin 6) R)
    (hs : ∀ g ∈ s, presentationAction (g : Matrix (Fin 2) (Fin 2) R) N = N)
    {g : SpecialLinearGroup (Fin 2) R} (hg : g ∈ Subgroup.closure s) :
    presentationAction (g : Matrix (Fin 2) (Fin 2) R) N = N := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hs g hg
  | one => simpa using presentationAction_one N
  | mul g h _ _ ihg ihh => rw [SpecialLinearGroup.coe_mul, presentationAction_mul, ihh, ihg]
  | inv g _ ih =>
      calc presentationAction ((g⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) N
          = presentationAction ((g⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
              (presentationAction (g : Matrix (Fin 2) (Fin 2) R) N) := by rw [ih]
        _ = presentationAction ((g⁻¹ * g : SpecialLinearGroup (Fin 2) R) :
              Matrix (Fin 2) (Fin 2) R) N := by
            rw [SpecialLinearGroup.coe_mul, presentationAction_mul]
        _ = N := by simpa using presentationAction_one N

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
