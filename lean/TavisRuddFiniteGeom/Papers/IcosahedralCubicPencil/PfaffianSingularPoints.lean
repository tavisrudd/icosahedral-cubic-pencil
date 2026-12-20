import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.CentralCharacterPfaffian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Pfaffians of six-by-six skew matrices: squares, lines and singular points

`pfaffianSix` is the expansion along the first row of the Pfaffian of a six-by-six matrix
over a commutative ring.  This module records three facts about it.

* `det_eq_pfaffianSix_sq`: for a matrix `A` with `Aᵀ = -A` entrywise and vanishing diagonal,
  `det A = (Pf A)²`.  Both sides are polynomials in the fifteen strictly-upper-triangular
  entries, and the identity is checked by expanding both.
* `pfaffianSix_add_smul`: along a line, `Pf(A + sB) = Pf A + s D_A(B) + s² D_B(A) + s³ Pf B`,
  where `D_A(B)` (`pfaffianSixDerivative`) is the derivative of `Pf` at `A` in the direction
  `B`.
* `isSingularPoint_pfaffianSix_of_pfaffianFour`: if every four-by-four sub-Pfaffian
  `A_ab A_cd - A_ac A_bd + A_ad A_bc` (`a < b < c < d`) of `A = N(x₀)` vanishes, then `x₀`
  is a singular point of the cubic `x ↦ Pf N(x)` for every linear `N`.  In particular this
  holds when `N(x₀)` is supported on three indices (`pfaffianFour_eq_zero_of_support`),
  for example when `N(x₀)` has rank at most two in a basis adapted to its image.

A *singular point* of a function `f` on a vector space (`IsSingularPoint`) is a non-zero
vector `x₀` such that along every line through `x₀` the restriction of `f` vanishes to
order two at `x₀`: for every `y` there is `a` with `f(x₀ + s y) = s² a + s³ f(y)` for all
scalars `s`.  For a cubic form `f` this says `f(x₀) = 0` and that the differential of `f`
vanishes at `x₀`, which is the usual definition of a singular point of the projective
hypersurface `f = 0`, stated without derivatives.  The zero form is singular at every
non-zero vector.

Everything is proved by ring normalization; no computation is trusted.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix

section CommRing

variable {R : Type*} [CommRing R]

/-- The order-six skew-symmetric matrix with vanishing diagonal whose
strictly-upper-triangular entries are the fifteen given ring elements, listed
in row-major order. -/
def skewOfUpperEntries
    (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  !![    0,   a01,   a02,   a03,   a04, a05;
      -a01,     0,   a12,   a13,   a14, a15;
      -a02,  -a12,     0,   a23,   a24, a25;
      -a03,  -a13,  -a23,     0,   a34, a35;
      -a04,  -a14,  -a24,  -a34,     0, a45;
      -a05,  -a15,  -a25,  -a35,  -a45,   0]

/-- The determinant of the skew-symmetric matrix on fifteen free entries is
the square of its first-row Pfaffian expansion. -/
theorem det_skewOfUpperEntries_eq_pfaffianSix_sq
    (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : R) :
    Matrix.det (skewOfUpperEntries a01 a02 a03 a04 a05 a12 a13 a14 a15 a23
        a24 a25 a34 a35 a45) =
      pfaffianSix (skewOfUpperEntries a01 a02 a03 a04 a05 a12 a13 a14 a15 a23
        a24 a25 a34 a35 a45) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [skewOfUpperEntries, pfaffianSix, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- An order-six matrix with vanishing diagonal whose transpose is its negative is
determined by its fifteen strictly-upper-triangular entries. -/
theorem eq_skewOfUpperEntries (A : Matrix (Fin 6) (Fin 6) R)
    (hskew : ∀ i j, A j i = -A i j) (hdiag : ∀ i, A i i = 0) :
    A = skewOfUpperEntries (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5) (A 1 2)
      (A 1 3) (A 1 4) (A 1 5) (A 2 3) (A 2 4) (A 2 5) (A 3 4) (A 3 5)
      (A 4 5) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [skewOfUpperEntries, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue] <;>
    first
      | rfl
      | exact hdiag _
      | exact hskew _ _

/-- The determinant of an order-six skew-symmetric matrix with vanishing diagonal is the
square of its Pfaffian, in the first-row sign convention of `pfaffianSix`. -/
theorem det_eq_pfaffianSix_sq (A : Matrix (Fin 6) (Fin 6) R)
    (hskew : ∀ i j, A j i = -A i j) (hdiag : ∀ i, A i i = 0) :
    Matrix.det A = pfaffianSix A ^ 2 := by
  rw [eq_skewOfUpperEntries A hskew hdiag]
  exact det_skewOfUpperEntries_eq_pfaffianSix_sq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The four-by-four sub-Pfaffian `A_ab A_cd - A_ac A_bd + A_ad A_bc` on the indices
`a, b, c, d`. -/
def pfaffianFour (A : Matrix (Fin 6) (Fin 6) R) (a b c d : Fin 6) : R :=
  A a b * A c d - A a c * A b d + A a d * A b c

/-- The derivative of `pfaffianSix` at `A` in the direction `B`: the sum, over the fifteen
matching terms `A_ij A_kl A_mn` of the expansion, of the three terms with one factor taken
from `B`.  It equals `∑_{i<j} (-1)^{i+j+1} B_ij Pf_{ij}(A)` with `Pf_{ij}(A)` the
sub-Pfaffian on the complement of `{i, j}` (`pfaffianSixDerivative_eq`). -/
def pfaffianSixDerivative (A B : Matrix (Fin 6) (Fin 6) R) : R :=
  B 0 1 * pfaffianFour A 2 3 4 5 - B 0 2 * pfaffianFour A 1 3 4 5 +
    B 0 3 * pfaffianFour A 1 2 4 5 - B 0 4 * pfaffianFour A 1 2 3 5 +
    B 0 5 * pfaffianFour A 1 2 3 4 + B 1 2 * pfaffianFour A 0 3 4 5 -
    B 1 3 * pfaffianFour A 0 2 4 5 + B 1 4 * pfaffianFour A 0 2 3 5 -
    B 1 5 * pfaffianFour A 0 2 3 4 + B 2 3 * pfaffianFour A 0 1 4 5 -
    B 2 4 * pfaffianFour A 0 1 3 5 + B 2 5 * pfaffianFour A 0 1 3 4 +
    B 3 4 * pfaffianFour A 0 1 2 5 - B 3 5 * pfaffianFour A 0 1 2 4 +
    B 4 5 * pfaffianFour A 0 1 2 3

/-- The Pfaffian along a line: `Pf(A + sB) = Pf A + s D_A(B) + s² D_B(A) + s³ Pf B`. -/
theorem pfaffianSix_add_smul (A B : Matrix (Fin 6) (Fin 6) R) (s : R) :
    pfaffianSix (A + s • B) = pfaffianSix A + s * pfaffianSixDerivative A B +
      s ^ 2 * pfaffianSixDerivative B A + s ^ 3 * pfaffianSix B := by
  simp only [pfaffianSix, pfaffianSixDerivative, pfaffianFour, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The Pfaffian is the first-row combination of the sub-Pfaffians of the complements. -/
theorem pfaffianSix_eq_pfaffianFour (A : Matrix (Fin 6) (Fin 6) R) :
    pfaffianSix A = A 0 1 * pfaffianFour A 2 3 4 5 - A 0 2 * pfaffianFour A 1 3 4 5 +
      A 0 3 * pfaffianFour A 1 2 4 5 - A 0 4 * pfaffianFour A 1 2 3 5 +
      A 0 5 * pfaffianFour A 1 2 3 4 := by
  simp only [pfaffianSix, pfaffianFour]

/-- If every sub-Pfaffian `pfaffianFour A a b c d` with `a < b < c < d` vanishes, then
`Pf A = 0` and the derivative of `Pf` at `A` vanishes in every direction. -/
theorem pfaffianSix_and_derivative_eq_zero (A : Matrix (Fin 6) (Fin 6) R)
    (h : ∀ a b c d : Fin 6, a < b → b < c → c < d → pfaffianFour A a b c d = 0) :
    pfaffianSix A = 0 ∧ ∀ B, pfaffianSixDerivative A B = 0 := by
  refine ⟨?_, fun B => ?_⟩
  · rw [pfaffianSix_eq_pfaffianFour, h 2 3 4 5 (by decide) (by decide) (by decide),
      h 1 3 4 5 (by decide) (by decide) (by decide), h 1 2 4 5 (by decide) (by decide) (by decide),
      h 1 2 3 5 (by decide) (by decide) (by decide), h 1 2 3 4 (by decide) (by decide) (by decide)]
    ring
  · simp only [pfaffianSixDerivative, h 2 3 4 5 (by decide) (by decide) (by decide),
      h 1 3 4 5 (by decide) (by decide) (by decide), h 1 2 4 5 (by decide) (by decide) (by decide),
      h 1 2 3 5 (by decide) (by decide) (by decide), h 1 2 3 4 (by decide) (by decide) (by decide),
      h 0 3 4 5 (by decide) (by decide) (by decide), h 0 2 4 5 (by decide) (by decide) (by decide),
      h 0 2 3 5 (by decide) (by decide) (by decide), h 0 2 3 4 (by decide) (by decide) (by decide),
      h 0 1 4 5 (by decide) (by decide) (by decide), h 0 1 3 5 (by decide) (by decide) (by decide),
      h 0 1 3 4 (by decide) (by decide) (by decide), h 0 1 2 5 (by decide) (by decide) (by decide),
      h 0 1 2 4 (by decide) (by decide) (by decide), h 0 1 2 3 (by decide) (by decide) (by decide)]
    ring

/-- A matrix supported on three indices (every entry outside `S × S` vanishes, `|S| ≤ 3`)
has every sub-Pfaffian on four distinct indices equal to zero: each of the three products
`A_ab A_cd`, `A_ac A_bd`, `A_ad A_bc` would need all four indices in `S`. -/
theorem pfaffianFour_eq_zero_of_support (A : Matrix (Fin 6) (Fin 6) R) (S : Finset (Fin 6))
    (hS : S.card ≤ 3) (hA : ∀ i j, A i j ≠ 0 → i ∈ S ∧ j ∈ S) (a b c d : Fin 6)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : pfaffianFour A a b c d = 0 := by
  have hcard : ¬ ({a, b, c, d} : Finset (Fin 6)) ⊆ S := by
    intro hsub
    have h4 : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
    have := Finset.card_le_card hsub
    omega
  have hzero : ∀ i j k l : Fin 6, ({i, j, k, l} : Finset (Fin 6)) = {a, b, c, d} →
      A i j * A k l = 0 := by
    intro i j k l hijkl
    by_cases hij : A i j = 0
    · rw [hij, zero_mul]
    by_cases hkl : A k l = 0
    · rw [hkl, mul_zero]
    exfalso
    obtain ⟨hi, hj⟩ := hA i j hij
    obtain ⟨hk, hl⟩ := hA k l hkl
    apply hcard
    rw [← hijkl]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have e1 := hzero a b c d rfl
  have e2 := hzero a c b d (by ext; simp; tauto)
  have e3 := hzero a d b c (by ext; simp; tauto)
  simp only [pfaffianFour, e1, e2, e3]
  ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- `x₀` is a singular point of `f`: `x₀ ≠ 0` and along every line through `x₀` the
function vanishes to order two at `x₀`, `f(x₀ + s y) = s² a + s³ f(y)` for some `a`
depending on `y`.  For a cubic form this is the vanishing of `f` and of its differential
at `x₀`. -/
def IsSingularPoint {ι : Type*} (f : (ι → K) → K) (x₀ : ι → K) : Prop :=
  x₀ ≠ 0 ∧ ∀ y : ι → K, ∃ a : K, ∀ s : K, f (x₀ + s • y) = s ^ 2 * a + s ^ 3 * f y

/-- Every non-zero vector is a singular point of a function that vanishes identically. -/
theorem isSingularPoint_of_eq_zero {ι : Type*} (f : (ι → K) → K) (hf : ∀ x, f x = 0)
    (x₀ : ι → K) (hx₀ : x₀ ≠ 0) : IsSingularPoint f x₀ :=
  ⟨hx₀, fun y => ⟨0, fun s => by rw [hf, hf]; ring⟩⟩

/-- Let `N` be linear (`N(x₀ + s y) = N(x₀) + s N(y)`).  If every sub-Pfaffian of `N(x₀)`
on four increasing indices vanishes and `x₀ ≠ 0`, then `x₀` is a singular point of the cubic
`x ↦ Pf N(x)`. -/
theorem isSingularPoint_pfaffianSix_of_pfaffianFour {ι : Type*}
    (N : (ι → K) → Matrix (Fin 6) (Fin 6) K)
    (hN : ∀ x y (s : K), N (x + s • y) = N x + s • N y) (x₀ : ι → K) (hx₀ : x₀ ≠ 0)
    (h : ∀ a b c d : Fin 6, a < b → b < c → c < d → pfaffianFour (N x₀) a b c d = 0) :
    IsSingularPoint (fun x => pfaffianSix (N x)) x₀ := by
  obtain ⟨hPf, hD⟩ := pfaffianSix_and_derivative_eq_zero (N x₀) h
  refine ⟨hx₀, fun y => ⟨pfaffianSixDerivative (N y) (N x₀), fun s => ?_⟩⟩
  simp only [hN, pfaffianSix_add_smul, hPf, hD]
  ring

end Field

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
