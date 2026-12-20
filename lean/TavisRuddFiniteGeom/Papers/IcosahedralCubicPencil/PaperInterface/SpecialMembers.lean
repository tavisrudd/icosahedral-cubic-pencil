import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PresentationRoots
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.FermatMemberCertificate
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.AlternatingSubgroupProduct
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.KleinMember

/-!
# Reviewer terminals: presentations as roots, the Fermat and Klein members, the `C₃ × S₅` remark

Notation is that of `PaperInterface.EquivariantPresentationSpace`.  Cubic forms on
`H` are written either at the six-point coordinates `λ(x)` of a binary quartic or
at the point `sumZeroLift y` of `H` with coordinates `y₀, …, y₄`;
`pencilCubic t x = s(x) + t c(x)` is the member `X_t`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix

/-- The presentations of `X_t` with `V' ≅ V` are the roots of the fibre cubic: over a
field with `2, 3, 5 ≠ 0` containing a primitive fifth root of unity, `(a : b)`
presents `X_t` (its Pfaffian is a non-zero multiple of `s + t c`) exactly when
`a ≠ 0` and `ρ = √5 b / a` satisfies `3ρ³ + 9tρ² + 9ρ - 5t = 0`. -/
theorem rationalRho_presentations_eq_roots {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (a b t : K) :
    (∃ μ : K, μ ≠ 0 ∧ ∀ x : Fin 5 → K,
        pfaffianSix (presentationMatrix (a • ringTensor K presentationTensorZero +
          b • ringTensor K presentationTensorInfinity) x) =
          μ * (powerSumCubic (sixPointCoordinates ζ x) +
            t * paleyTriangleCubic (sixPointCoordinates ζ x))) ↔
      a ≠ 0 ∧ (fibreCubic t).toPoly.eval (sqrtFiveOf ζ * b / a) = 0 :=
  presentation_iff_fibreCubic_root h2 h3 h5 ζ hζ a b t

/-- The member with `t = 2ω + 1`, `t² = -3` (that is `z = -3`), is isomorphic to the
Fermat cubic: over a commutative ring with a primitive cube root of unity `ω`, the
five linear forms `ℓ = fermatForms ω` on `H` carry `9 X_t` to `∑ ℓ_i³`, and
`fermatInverse ω · ℓ = 6`, so `ℓ` is a linear isomorphism `H → R⁵` when `6` is a
unit. -/
theorem fermatMember_isomorphism {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    (2 * ω + 1) ^ 2 = -3 ∧
      (∀ y : Fin 5 → R, ∑ i, fermatForms ω y i ^ 3 = 9 * pencilCubic (2 * ω + 1) (sumZeroLift y)) ∧
      ∀ y : Fin 5 → R, fermatInverse ω *ᵥ fermatForms ω y = 6 • y :=
  ⟨by linear_combination 4 * hω, fun y => fermatForms_cube_sum ω hω y,
    fun y => fermatInverse_mul_forms ω hω y⟩

/-- Klein's members: over a field with `2, 3, 11, 23 ≠ 0` containing a root `ζ` of
`ζ¹⁰ + ⋯ + ζ + 1`, with `g = ∑_x (x/11) ζ^x` (a square root of `-11`) and
`t = (4 - g)/9`, the explicit linear map `y ↦ kleinRelabel (P y)` from `H` to `K⁵`
is invertible (`N P = P N = 1518`) and carries `X_t` to Klein's cubic
`∑_{i ∈ ℤ/5} w_i² w_{i+1}` up to the non-zero factor `κ/3`. -/
theorem kleinMember_location {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h11 : (11 : K) ≠ 0) (h23 : (23 : K) ≠ 0) (ζ : K)
    (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    (9 * ((4 - gaussSumEleven ζ) / 9) - 4) ^ 2 = -11 ∧
      kleinIntertwinerInverse ζ * kleinIntertwiner ζ = (1518 : K) • (1 : Matrix (Fin 5) (Fin 5) K) ∧
      kleinIntertwiner ζ * kleinIntertwinerInverse ζ = (1518 : K) • (1 : Matrix (Fin 5) (Fin 5) K) ∧
      (1518 : K) ≠ 0 ∧ kleinScale ζ ≠ 0 ∧
      ∀ y : Fin 5 → K, 3 * kleinCubicForm (kleinRelabel (kleinIntertwiner ζ *ᵥ y)) =
        kleinScale ζ * pencilCubic ((4 - gaussSumEleven ζ) / 9) (sumZeroLift y) :=
  kleinMember_isomorphism h2 h3 h11 h23 ζ hζ

/-- The subgroups of `C₃ × S₅` isomorphic to `A₅` are exactly `{1} × A₅`. -/
theorem hartlieb_alternating_subgroup (H : Subgroup (Multiplicative (ZMod 3) × Equiv.Perm (Fin 5)))
    (e : H ≃* alternatingGroup (Fin 5)) :
    H = (⊥ : Subgroup (Multiplicative (ZMod 3))).prod (alternatingGroup (Fin 5)) :=
  alternatingSubgroup_prod_unique H e

/-- Acting by permutations of coordinates on `K⁵` (`5 ≠ 0`), `A₅ < S₅` fixes the
vector `(1, …, 1)` and preserves the sum-zero hyperplane, and `K⁵` is the direct
sum of the two: the decomposition `1 ⊕ 4`. -/
theorem hartlieb_permutation_decomposition {K : Type*} [Field K] (h5 : (5 : K) ≠ 0)
    (σ : Equiv.Perm (Fin 5)) (v : Fin 5 → K) :
    (fun _ : Fin 5 => (1 : K)) ∘ σ = (fun _ => 1) ∧
      ((∑ i, v i = 0) → ∑ i, (v ∘ σ) i = 0) ∧
      v = (fun _ => (∑ i, v i) / 5) + (fun i => v i - (∑ j, v j) / 5) ∧
      ∑ i, (v i - (∑ j, v j) / 5) = 0 :=
  ⟨permutation_fixes_ones σ, permutation_preserves_sumZero h5 σ v⟩

/-- The pencil's representation `H` has no non-zero vector fixed by `PSL₂(F₅)` when
`2, 3 ≠ 0`, so it is not the permutation representation `1 ⊕ 4` of `A₅`. -/
theorem hartlieb_pencil_no_fixed_vector {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (x : Fin 6 → K) (hx : ∑ ω, x ω = 0)
    (hfix : ∀ A : SpecialLinearGroup (Fin 2) (ZMod 5),
      x ∘ mobiusLabel (A 0 0) (A 0 1) (A 1 0) (A 1 1) = x) : x = 0 :=
  sumZero_fixed_eq_zero h2 h3 x hx hfix

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
