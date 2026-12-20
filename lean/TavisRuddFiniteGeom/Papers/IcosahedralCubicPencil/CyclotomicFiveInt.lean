import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A computable model of `ℤ[ζ₅]`

`CyclotomicFiveInt` is the ring `ℤ[ζ] / (ζ⁴ + ζ³ + ζ² + ζ + 1)`, written in the
power basis `1, ζ, ζ², ζ³`: an element is a quadruple of integers
`(c₀, c₁, c₂, c₃)` standing for `c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³`.  Multiplication
expands the product and reduces it with `ζ⁴ = -1 - ζ - ζ² - ζ³` and `ζ⁵ = 1`.
The ring axioms are proved componentwise by `ring`.

The ring exists so that identities between explicit matrices with entries in
`ℤ[ζ₅]` can be checked by kernel reduction (`decide`): equality of elements is
equality of integer quadruples.  Such identities are transported to any
commutative ring `R` containing a root `ζ` of the fifth cyclotomic polynomial
by the ring homomorphism `CyclotomicFiveInt.lift ζ hζ`, which sends the model's
`ζ` to `ζ`.  Nothing here asserts that `R` has characteristic zero or that `ζ`
generates a field: the transported identities hold in every such `R`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- An element `c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³` of `ℤ[ζ₅]`, in the power basis. -/
@[ext]
structure CyclotomicFiveInt where
  /-- The coefficient of `1`. -/
  c0 : ℤ
  /-- The coefficient of `ζ`. -/
  c1 : ℤ
  /-- The coefficient of `ζ²`. -/
  c2 : ℤ
  /-- The coefficient of `ζ³`. -/
  c3 : ℤ
  deriving DecidableEq

namespace CyclotomicFiveInt

instance : Zero CyclotomicFiveInt := ⟨⟨0, 0, 0, 0⟩⟩
instance : One CyclotomicFiveInt := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add CyclotomicFiveInt := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg CyclotomicFiveInt := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub CyclotomicFiveInt := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩

/-- The product in the power basis: the coefficients `d₀, …, d₆` of the
polynomial product are reduced by `ζ⁴ = -1 - ζ - ζ² - ζ³`, `ζ⁵ = 1`, `ζ⁶ = ζ`. -/
instance : Mul CyclotomicFiveInt :=
  ⟨fun a b =>
    let d0 := a.c0 * b.c0
    let d1 := a.c0 * b.c1 + a.c1 * b.c0
    let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
    let d3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
    let d4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
    let d5 := a.c2 * b.c3 + a.c3 * b.c2
    let d6 := a.c3 * b.c3
    ⟨d0 - d4 + d5, d1 - d4 + d6, d2 - d4, d3 - d4⟩⟩

instance : NatCast CyclotomicFiveInt := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast CyclotomicFiveInt := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : SMul ℕ CyclotomicFiveInt := ⟨fun n a => ⟨n * a.c0, n * a.c1, n * a.c2, n * a.c3⟩⟩
instance : SMul ℤ CyclotomicFiveInt := ⟨fun n a => ⟨n * a.c0, n * a.c1, n * a.c2, n * a.c3⟩⟩

/-- The zero element. -/
theorem zero_def : (0 : CyclotomicFiveInt) = ⟨0, 0, 0, 0⟩ := rfl
/-- The unit element. -/
theorem one_def : (1 : CyclotomicFiveInt) = ⟨1, 0, 0, 0⟩ := rfl
/-- Addition is componentwise. -/
theorem add_def (a b : CyclotomicFiveInt) :
    a + b = ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩ := rfl
/-- Negation is componentwise. -/
theorem neg_def (a : CyclotomicFiveInt) : -a = ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩ := rfl
/-- Subtraction is componentwise. -/
theorem sub_def (a b : CyclotomicFiveInt) :
    a - b = ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩ := rfl
/-- The product, reduced by `ζ⁴ = -1 - ζ - ζ² - ζ³` and `ζ⁵ = 1`. -/
theorem mul_def (a b : CyclotomicFiveInt) :
    a * b =
      ⟨a.c0 * b.c0 - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) + (a.c2 * b.c3 + a.c3 * b.c2),
        a.c0 * b.c1 + a.c1 * b.c0 - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) + a.c3 * b.c3,
        a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1),
        a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 -
          (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)⟩ := rfl
/-- A natural number is a constant. -/
theorem natCast_def (n : ℕ) : (n : CyclotomicFiveInt) = ⟨n, 0, 0, 0⟩ := rfl
/-- An integer is a constant. -/
theorem intCast_def (n : ℤ) : (n : CyclotomicFiveInt) = ⟨n, 0, 0, 0⟩ := rfl
/-- Scalar multiplication by a natural number is componentwise. -/
theorem nsmul_def (n : ℕ) (a : CyclotomicFiveInt) :
    n • a = ⟨n * a.c0, n * a.c1, n * a.c2, n * a.c3⟩ := rfl
/-- Scalar multiplication by an integer is componentwise. -/
theorem zsmul_def (n : ℤ) (a : CyclotomicFiveInt) :
    n • a = ⟨n * a.c0, n * a.c1, n * a.c2, n * a.c3⟩ := rfl

/-- `ℤ[ζ₅]` is a commutative ring; every axiom is a componentwise integer
polynomial identity. -/
instance : CommRing CyclotomicFiveInt where
  add_assoc a b c := by ext <;> simp only [add_def] <;> ring
  zero_add a := by ext <;> simp only [add_def, zero_def] <;> ring
  add_zero a := by ext <;> simp only [add_def, zero_def] <;> ring
  nsmul n a := n • a
  nsmul_zero a := by ext <;> simp only [nsmul_def, zero_def] <;> simp
  nsmul_succ n a := by ext <;> simp only [nsmul_def, add_def] <;> push_cast <;> ring
  zsmul n a := n • a
  zsmul_zero' a := by ext <;> simp only [zsmul_def, zero_def] <;> simp
  zsmul_succ' n a := by ext <;> simp only [zsmul_def, add_def] <;> push_cast <;> ring
  zsmul_neg' n a := by ext <;> simp only [zsmul_def, neg_def, Int.negSucc_eq] <;> push_cast <;> ring
  neg_add_cancel a := by ext <;> simp only [add_def, neg_def, zero_def] <;> ring
  add_comm a b := by ext <;> simp only [add_def] <;> ring
  sub_eq_add_neg a b := by ext <;> simp only [sub_def, add_def, neg_def] <;> ring
  mul_assoc a b c := by ext <;> simp only [mul_def] <;> ring
  one_mul a := by ext <;> simp only [mul_def, one_def] <;> ring
  mul_one a := by ext <;> simp only [mul_def, one_def] <;> ring
  zero_mul a := by ext <;> simp only [mul_def, zero_def] <;> ring
  mul_zero a := by ext <;> simp only [mul_def, zero_def] <;> ring
  left_distrib a b c := by ext <;> simp only [mul_def, add_def] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_def, add_def] <;> ring
  mul_comm a b := by ext <;> simp only [mul_def] <;> ring
  natCast_zero := by ext <;> simp [natCast_def, zero_def]
  natCast_succ n := by ext <;> simp [natCast_def, add_def, one_def]
  intCast_ofNat n := by ext <;> simp [intCast_def, natCast_def]
  intCast_negSucc n := by ext <;> simp [intCast_def, natCast_def, neg_def] <;> omega

/-- The class of `ζ`. -/
def zeta : CyclotomicFiveInt := ⟨0, 1, 0, 0⟩

section Lift

variable {R : Type*} [CommRing R]

/-- Evaluation at a root `ζ` of `ζ⁴ + ζ³ + ζ² + ζ + 1` in a commutative ring `R`:
`c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³ ↦ c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³`.  It is a ring
homomorphism because the reduction rules of the product hold for `ζ` in `R`. -/
def lift (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) : CyclotomicFiveInt →+* R where
  toFun a := a.c0 + a.c1 * ζ + a.c2 * ζ ^ 2 + a.c3 * ζ ^ 3
  map_one' := by simp [one_def]
  map_zero' := by simp [zero_def]
  map_add' a b := by simp only [add_def]; push_cast; ring
  map_mul' a b := by
    simp only [mul_def]
    push_cast
    linear_combination
      -((a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 : R) + (a.c2 * b.c3 + a.c3 * b.c2 : R) * (ζ - 1) +
        (a.c3 * b.c3 : R) * (ζ ^ 2 - ζ)) * hζ

/-- `lift ζ hζ` evaluates the power-basis coordinates at `ζ`. -/
theorem lift_apply (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (a : CyclotomicFiveInt) :
    lift ζ hζ a = a.c0 + a.c1 * ζ + a.c2 * ζ ^ 2 + a.c3 * ζ ^ 3 :=
  rfl

/-- `lift ζ hζ` sends the model's `ζ` to `ζ`. -/
theorem lift_zeta (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) : lift ζ hζ zeta = ζ := by
  simp [lift_apply, zeta]

end Lift

end CyclotomicFiveInt

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
