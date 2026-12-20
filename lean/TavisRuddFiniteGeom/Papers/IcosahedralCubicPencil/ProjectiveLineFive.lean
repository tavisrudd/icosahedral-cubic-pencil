import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# The six points of `P¹(F₅)`, the Paley conference matrix, and Möbius maps

This module fixes the finite data behind the pencil of icosahedral cubics.

* The six points `Ω = P¹(F₅) = F₅ ∪ {∞}` are labelled by `Fin 6`: label `0` is
  `∞` and label `i + 1` is the residue `i ∈ F₅`.  The point of a label is
  `projectiveLinePoint`, with inverse `projectiveLineLabel`.
* The quadratic character of `F₅` is `quadraticCharFive`, with values `0`, `1`,
  `-1` in `ℤ`; it is computed by Euler's criterion `χ(a) ≡ a²`.
* The Paley conference matrix `paleyMatrix` of order six is
  `S_ab = χ(a - b)` for `a, b ∈ F₅`, `S_{a∞} = S_{∞a} = 1`, `S_{∞∞} = 0`.
  It is written as an explicit integer table, and
  `paleyMatrix_eq_paleyEntry` checks the table against that formula.
* For `a, b, c, d ∈ F₅`, `mobiusPoint a b c d` is the fractional linear map
  `w ↦ (a w + b)/(c w + d)` of `P¹(F₅)`.  Division by a non-zero `u ∈ F₅` is
  written as multiplication by `u³`, which is `u⁻¹` because `u⁴ = 1`
  (`mul_cube_eq_one_of_ne_zero`).  `mobiusLabel` is the same map on labels.
  When `ad - bc ≠ 0` the map is a permutation, `mobiusPerm`, with inverse the
  map of the adjugate matrix.

All finite facts in this module are checked by kernel reduction (`decide`),
by exhaustive evaluation over the stated finite domain.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- The point of `P¹(F₅) = F₅ ∪ {∞}` with a given label: `0 ↦ ∞` (written
`none`) and `i + 1 ↦ i`. -/
def projectiveLinePoint (i : Fin 6) : Option (ZMod 5) :=
  if i.val = 0 then none else some ((i.val - 1 : ℕ) : ZMod 5)

/-- The label of a point of `P¹(F₅)`: `∞ ↦ 0` and `w ↦ w + 1` for `w ∈ F₅`. -/
def projectiveLineLabel : Option (ZMod 5) → Fin 6
  | none => 0
  | some w => ⟨w.val + 1, Nat.succ_lt_succ (ZMod.val_lt w)⟩

/-- Labels and points correspond bijectively. -/
theorem projectiveLineLabel_point :
    ∀ i : Fin 6, projectiveLineLabel (projectiveLinePoint i) = i := by
  decide

/-- Points and labels correspond bijectively. -/
theorem projectiveLinePoint_label :
    ∀ w : Option (ZMod 5), projectiveLinePoint (projectiveLineLabel w) = w := by
  decide

/-- The quadratic character of `F₅` with values in `ℤ`: `0` at `0`, `1` on
the non-zero squares `{1, 4}` and `-1` on the non-squares `{2, 3}`.  It is
computed by Euler's criterion: for `a ≠ 0`, `a` is a square exactly when
`a² = 1`. -/
def quadraticCharFive (a : ZMod 5) : ℤ :=
  if a = 0 then 0 else if a ^ 2 = 1 then 1 else -1

/-- Euler's criterion in `F₅`: the non-zero squares are exactly the elements
with `a² = 1`, so `quadraticCharFive a = 1` exactly for non-zero squares. -/
theorem quadraticCharFive_eq_one_iff :
    ∀ a : ZMod 5, quadraticCharFive a = 1 ↔ a ≠ 0 ∧ ∃ r : ZMod 5, a = r * r := by
  decide

/-- In `F₅` every non-zero `u` satisfies `u * u³ = 1`, so `u³ = u⁻¹`. -/
theorem mul_cube_eq_one_of_ne_zero :
    ∀ u : ZMod 5, u ≠ 0 → u * u ^ 3 = 1 := by
  decide

/-- The entry `S_{pq}` of the Paley conference matrix at two points of
`P¹(F₅)`: `χ(a - b)` for finite points, `1` between `∞` and a finite point,
and `0` at `(∞, ∞)`. -/
def paleyEntry : Option (ZMod 5) → Option (ZMod 5) → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some a, some b => quadraticCharFive (a - b)

/-- The Paley conference matrix of order six, in the label order
`∞, 0, 1, 2, 3, 4`, as an explicit integer table. -/
def paleyMatrix (i j : Fin 6) : ℤ :=
  ![ ![0, 1, 1, 1, 1, 1],
    ![1, 0, 1, -1, -1, 1],
    ![1, 1, 0, 1, -1, -1],
    ![1, -1, 1, 0, 1, -1],
    ![1, -1, -1, 1, 0, 1],
    ![1, 1, -1, -1, 1, 0]] i j

/-- The explicit table is the Paley conference matrix defined by the quadratic
character of `F₅`. -/
theorem paleyMatrix_eq_paleyEntry :
    ∀ i j : Fin 6,
      paleyMatrix i j = paleyEntry (projectiveLinePoint i) (projectiveLinePoint j) := by
  decide +kernel

/-- The triangle sign `S_{ij} S_{jk} S_{ki}` of an ordered triple of labels.
It vanishes when two labels coincide, because the diagonal of `S` is zero. -/
def triangleSign (i j k : Fin 6) : ℤ :=
  paleyMatrix i j * paleyMatrix j k * paleyMatrix k i

/-- The fractional linear map `w ↦ (a w + b)/(c w + d)` of `P¹(F₅)`, with
`∞ ↦ a/c` and `-d/c ↦ ∞`.  Division by a non-zero `u` is multiplication by
`u³`, see `mul_cube_eq_one_of_ne_zero`. -/
def mobiusPoint (a b c d : ZMod 5) : Option (ZMod 5) → Option (ZMod 5)
  | none => if c = 0 then none else some (a * c ^ 3)
  | some w => if c * w + d = 0 then none else some ((a * w + b) * (c * w + d) ^ 3)

/-- The fractional linear map of the matrix `[[a, b], [c, d]]` on labels. -/
def mobiusLabel (a b c d : ZMod 5) (i : Fin 6) : Fin 6 :=
  projectiveLineLabel (mobiusPoint a b c d (projectiveLinePoint i))

/-- Exhaustive check over all invertible `2 × 2` matrices over `F₅`: the map of
the adjugate matrix `[[d, -b], [-c, a]]` inverts the map of `[[a, b], [c, d]]`
on the six labels. -/
theorem mobiusLabel_adjugate_left_inverse :
    ∀ a b c d : ZMod 5, a * d - b * c ≠ 0 → ∀ i : Fin 6,
      mobiusLabel d (-b) (-c) a (mobiusLabel a b c d i) = i := by
  decide +kernel

/-- The permutation of the six labels induced by an invertible matrix
`[[a, b], [c, d]]` over `F₅`. -/
def mobiusPerm (a b c d : ZMod 5) (h : a * d - b * c ≠ 0) : Equiv.Perm (Fin 6) where
  toFun := mobiusLabel a b c d
  invFun := mobiusLabel d (-b) (-c) a
  left_inv := mobiusLabel_adjugate_left_inverse a b c d h
  right_inv := by
    intro i
    have hdet : d * a - -b * -c ≠ 0 := by
      rw [show d * a - -b * -c = a * d - b * c by ring]
      exact h
    simpa using mobiusLabel_adjugate_left_inverse d (-b) (-c) a hdet i

/-- `mobiusPerm` acts by the fractional linear map on labels. -/
theorem mobiusPerm_apply (a b c d : ZMod 5) (h : a * d - b * c ≠ 0) (i : Fin 6) :
    mobiusPerm a b c d h i = mobiusLabel a b c d i :=
  rfl

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
