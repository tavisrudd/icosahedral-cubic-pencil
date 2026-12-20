import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinMemberCertificate

/-!
# Klein's members of the pencil: an explicit isomorphism with Klein's cubic

Let `R` be a commutative ring and `ζ ∈ R` a root of `ζ¹⁰ + ζ⁹ + ⋯ + ζ + 1`.  The
intertwiner `kleinIntertwiner ζ`, the scale `kleinScale ζ = κ` and the Gauss sum
`gaussSumEleven ζ = g` are the images of the model data of `KleinMemberData` under
`CyclotomicElevenInt.lift ζ`.

* `kleinIntertwiner_cubic`: `6 · 27 · kleinWeilCubic(P y) = 6 κ (9 s + (4 - g) c)` on
  `H`, for every `y`.  Both sides are cubic forms of coefficient tensors; their
  symmetrizations agree by the kernel check `kleinTables_symmetrization`, and
  `six_mul_cubicOfTensor_eq` turns that into the identity.
* `kleinIntertwiner_inverse`: `N P = P N = 1518`.
* `gaussSumEleven_sq`: `g² = -11`.
* `kleinMember_isomorphism`: over a field with `2, 3, 11, 23 ≠ 0`, the linear map
  `y ↦ kleinRelabel (P y)` from `H` to `K⁵` is invertible, `κ ≠ 0`, and
  `3 · Klein(kleinRelabel (P y)) = κ (s + t c)` with `t = (4 - g)/9`, so
  `(9t - 4)² = -11`: the member `X_t` is isomorphic to Klein's cubic
  `∑_{i ∈ ℤ/5} w_i² w_{i+1}`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open CyclotomicElevenInt Matrix

section Ring

variable {R : Type*} [CommRing R]

/-- The intertwiner from the coordinates of `H` to the Weil coordinates. -/
def kleinIntertwiner (ζ : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j => lift ζ (kleinIntertwinerModel i j)

/-- `1518` times an inverse of the intertwiner. -/
def kleinIntertwinerInverse (ζ : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j => lift ζ (kleinIntertwinerInverseModel i j)

/-- The quadratic Gauss sum `∑_x (x/11) ζ^x`. -/
def gaussSumEleven (ζ : R) : R :=
  lift ζ gaussSumModel

/-- The scale `κ`. -/
def kleinScale (ζ : R) : R :=
  lift ζ kleinScaleModel

variable (ζ : R) (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
include hζ

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The pull-back tensor describes `27 · kleinWeilCubic(P y)`. -/
theorem cubicOfTensor_kleinPullbackTensor (y : Fin 5 → R) :
    cubicOfTensor (fun j k l => lift ζ (kleinPullbackTensor j k l)) y =
      27 * kleinWeilCubic (kleinIntertwiner ζ *ᵥ y) := by
  simp only [kleinPullbackTensor, lift_mul ζ hζ, lift_add, lift_sub, lift_ofInt]
  simp only [cubicOfTensor, kleinWeilCubic, kleinIntertwiner, mulVec, dotProduct,
    Fin.sum_univ_five, of_apply]
  push_cast
  ring

/-- The member tensor describes `κ (9 s + (4 - g) c)` on `H`. -/
theorem cubicOfTensor_kleinMemberTensor (y : Fin 5 → R) :
    cubicOfTensor (fun j k l => lift ζ (kleinMemberTensor j k l)) y =
      kleinScale ζ * (9 * powerSumCubic (sumZeroLift y) +
        (4 - gaussSumEleven ζ) * paleyTriangleCubic (sumZeroLift y)) := by
  calc cubicOfTensor (fun j k l => lift ζ (kleinMemberTensor j k l)) y
      = cubicOfTensor (fun j k l => kleinScale ζ * (9 * (powerSumTensor j k l : R) +
          (4 - gaussSumEleven ζ) * (paleyTensor j k l : R))) y := by
        congr 1
        funext j k l
        simp only [kleinMemberTensor, kleinScale, gaussSumEleven, lift_mul ζ hζ, lift_add,
          lift_sub, lift_ofInt]
        push_cast
        ring
    _ = _ := by
        rw [cubicOfTensor_combination, cubicOfTensor_powerSumTensor, cubicOfTensor_paleyTensor]

omit hζ in
/-- The lifted tensors have the same symmetrization. -/
theorem symTensor_klein_lift :
    symTensor (fun j k l => lift ζ (kleinPullbackTensor j k l)) =
      symTensor (fun j k l => lift ζ (kleinMemberTensor j k l)) := by
  funext j k l
  have h := congrArg (lift ζ) (congrFun (congrFun (congrFun kleinTables_symmetrization j) k) l)
  rw [← kleinPullbackTensor_eq_table, ← kleinMemberTensor_eq_table] at h
  simp only [lift_add] at h
  simp only [symTensor]
  exact h

/-- `6 · 27 · kleinWeilCubic(P y) = 6 κ (9 s + (4 - g) c)` on `H`. -/
theorem kleinIntertwiner_cubic (y : Fin 5 → R) :
    6 * (27 * kleinWeilCubic (kleinIntertwiner ζ *ᵥ y)) =
      6 * (kleinScale ζ * (9 * powerSumCubic (sumZeroLift y) +
        (4 - gaussSumEleven ζ) * paleyTriangleCubic (sumZeroLift y))) := by
  rw [← cubicOfTensor_kleinPullbackTensor ζ hζ, ← cubicOfTensor_kleinMemberTensor ζ hζ]
  exact six_mul_cubicOfTensor_eq (symTensor_klein_lift ζ) y

/-- Evaluation carries the model product of `5 × 5` matrices to the matrix product. -/
theorem lift_matrix_product (X Y : Fin 5 → Fin 5 → CyclotomicElevenInt) (i j : Fin 5) :
    lift ζ (add (add (add (add (mul (X i 0) (Y 0 j)) (mul (X i 1) (Y 1 j))) (mul (X i 2) (Y 2 j)))
      (mul (X i 3) (Y 3 j))) (mul (X i 4) (Y 4 j))) =
      ((Matrix.of fun i j => lift ζ (X i j)) * (Matrix.of fun i j => lift ζ (Y i j))) i j := by
  simp only [lift_add, lift_mul ζ hζ, Matrix.mul_apply, Fin.sum_univ_five, of_apply]

/-- `N P = 1518` and `P N = 1518`. -/
theorem kleinIntertwiner_inverse :
    kleinIntertwinerInverse ζ * kleinIntertwiner ζ = (1518 : R) • (1 : Matrix (Fin 5) (Fin 5) R) ∧
      kleinIntertwiner ζ * kleinIntertwinerInverse ζ =
        (1518 : R) • (1 : Matrix (Fin 5) (Fin 5) R) := by
  constructor
  · ext i j
    rw [kleinIntertwinerInverse, kleinIntertwiner, ← lift_matrix_product ζ hζ]
    have h := congrFun (congrFun kleinIntertwinerModel_left_inverse i) j
    rw [h]
    by_cases hij : i = j <;> simp [hij, lift_ofInt, Matrix.one_apply]
  · ext i j
    rw [kleinIntertwinerInverse, kleinIntertwiner, ← lift_matrix_product ζ hζ]
    have h := congrFun (congrFun kleinIntertwinerModel_right_inverse i) j
    rw [h]
    by_cases hij : i = j <;> simp [hij, lift_ofInt, Matrix.one_apply]

/-- `g² = -11`. -/
theorem gaussSumEleven_sq : gaussSumEleven ζ ^ 2 = -11 := by
  rw [gaussSumEleven, sq, ← lift_mul ζ hζ, gaussSumModel_sq, lift_ofInt]
  push_cast
  ring

end Ring

section Field

variable {K : Type*} [Field K]

/-- Klein's members: over a field with `2, 3, 11, 23 ≠ 0` and a root `ζ` of the
eleventh cyclotomic polynomial, with `g` the Gauss sum and `t = (4 - g)/9`
(so `(9t - 4)² = -11`), the linear map `y ↦ kleinRelabel (P y)` from `H` to `K⁵` is
invertible, `κ ≠ 0`, and `3 · Klein(kleinRelabel (P y)) = κ (s + t c)` on `H`: the
member `X_t` is isomorphic to Klein's cubic. -/
theorem kleinMember_isomorphism (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h11 : (11 : K) ≠ 0)
    (h23 : (23 : K) ≠ 0) (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    (9 * ((4 - gaussSumEleven ζ) / 9) - 4) ^ 2 = -11 ∧
      kleinIntertwinerInverse ζ * kleinIntertwiner ζ = (1518 : K) • (1 : Matrix (Fin 5) (Fin 5) K) ∧
      kleinIntertwiner ζ * kleinIntertwinerInverse ζ = (1518 : K) • (1 : Matrix (Fin 5) (Fin 5) K) ∧
      (1518 : K) ≠ 0 ∧ kleinScale ζ ≠ 0 ∧
      ∀ y : Fin 5 → K, 3 * kleinCubicForm (kleinRelabel (kleinIntertwiner ζ *ᵥ y)) =
        kleinScale ζ * pencilCubic ((4 - gaussSumEleven ζ) / 9) (sumZeroLift y) := by
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have h1518 : (1518 : K) ≠ 0 := by
    have : (1518 : K) = 2 * 3 * 11 * 23 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h11) h23
  obtain ⟨hNP, hPN⟩ := kleinIntertwiner_inverse ζ hζ
  have hcubic : ∀ y : Fin 5 → K, 3 * kleinCubicForm (kleinRelabel (kleinIntertwiner ζ *ᵥ y)) =
      kleinScale ζ * pencilCubic ((4 - gaussSumEleven ζ) / 9) (sumZeroLift y) := by
    intro y
    have h := kleinIntertwiner_cubic ζ hζ y
    rw [kleinCubicForm_kleinRelabel, pencilCubic]
    have h' : 27 * kleinWeilCubic (kleinIntertwiner ζ *ᵥ y) =
        kleinScale ζ * (9 * powerSumCubic (sumZeroLift y) +
          (4 - gaussSumEleven ζ) * paleyTriangleCubic (sumZeroLift y)) :=
      mul_left_cancel₀ h6 h
    field_simp
    linear_combination h'
  refine ⟨by rw [mul_div_cancel₀ _ h9]; linear_combination gaussSumEleven_sq ζ hζ, hNP, hPN,
    h1518, ?_, hcubic⟩
  -- κ ≠ 0: evaluate at `y = N w` with `w = (1, 0, 1, 0, 0)`, where the Weil cubic is `1`
  intro hκ
  set w : Fin 5 → K := ![1, 0, 1, 0, 0]
  have hPy : kleinIntertwiner ζ *ᵥ (kleinIntertwinerInverse ζ *ᵥ w) = (1518 : K) • w := by
    rw [Matrix.mulVec_mulVec, hPN, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h := hcubic (kleinIntertwinerInverse ζ *ᵥ w)
  rw [hPy, hκ, zero_mul] at h
  simp [kleinCubicForm, kleinRelabel, w, Fin.sum_univ_five] at h
  rcases h with h | h
  · exact h3 h
  · exact h1518 h

end Field

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
