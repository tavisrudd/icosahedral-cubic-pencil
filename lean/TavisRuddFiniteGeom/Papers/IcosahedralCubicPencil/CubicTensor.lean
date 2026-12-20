import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Cubic forms from coefficient tensors

A tensor `T : Fin 5 → Fin 5 → Fin 5 → R` over a commutative ring defines the cubic
form `cubicOfTensor T y = ∑_{j,k,l} T_{jkl} y_j y_k y_l`.  Different tensors can give
the same form; the symmetrization `symTensor T` (the sum over the six orderings of
the indices) satisfies `cubicOfTensor (symTensor T) = 6 · cubicOfTensor T`
(`cubicOfTensor_symTensor`).  Hence two tensors with the same symmetrization define
forms whose sixfold multiples agree (`six_mul_cubicOfTensor_eq`).  This reduces an
identity between cubic forms to a finite comparison of coefficients, which can be
checked by kernel reduction.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

variable {R : Type*} [CommRing R]

/-- The cubic form `∑_{j,k,l} T_{jkl} y_j y_k y_l` of a tensor. -/
def cubicOfTensor (T : Fin 5 → Fin 5 → Fin 5 → R) (y : Fin 5 → R) : R :=
  ∑ j, ∑ k, ∑ l, T j k l * (y j * y k * y l)

/-- The symmetrization of a tensor: the sum over the six orderings of its indices. -/
def symTensor {M : Type*} [Add M] (T : Fin 5 → Fin 5 → Fin 5 → M) : Fin 5 → Fin 5 → Fin 5 → M :=
  fun j k l => T j k l + T j l k + T k j l + T k l j + T l j k + T l k j

set_option maxHeartbeats 4000000 in
/-- Symmetrizing a tensor multiplies its cubic form by six. -/
theorem cubicOfTensor_symTensor (T : Fin 5 → Fin 5 → Fin 5 → R) (y : Fin 5 → R) :
    cubicOfTensor (symTensor T) y = 6 * cubicOfTensor T y := by
  simp only [cubicOfTensor, symTensor, Fin.sum_univ_five]
  ring

/-- Tensors with equal symmetrizations define forms whose sixfold multiples agree. -/
theorem six_mul_cubicOfTensor_eq {T T' : Fin 5 → Fin 5 → Fin 5 → R}
    (h : symTensor T = symTensor T') (y : Fin 5 → R) :
    6 * cubicOfTensor T y = 6 * cubicOfTensor T' y := by
  rw [← cubicOfTensor_symTensor, ← cubicOfTensor_symTensor, h]

/-- The cubic form of `a (9 S + b C)` is `a (9 · form(S) + b · form(C))`. -/
theorem cubicOfTensor_combination (a b : R) (S C : Fin 5 → Fin 5 → Fin 5 → R)
    (y : Fin 5 → R) :
    cubicOfTensor (fun j k l => a * (9 * S j k l + b * C j k l)) y =
      a * (9 * cubicOfTensor S y + b * cubicOfTensor C y) := by
  simp only [cubicOfTensor, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
