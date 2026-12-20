import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PfaffianIdentityCertificate
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryFormActions

/-!
# The Pfaffian formula for `a N₀ + b N_∞`

Let `R` be a commutative ring and `ζ ∈ R` a root of `ζ⁴ + ζ³ + ζ² + ζ + 1`; put
`√5 = 1 + 2(ζ + ζ⁴)`.  For a tensor `N` (five Gram matrices) and the coordinates
`x` of a binary quartic, `presentationMatrix N x = ∑_k x_k N_k`.  The forms `s`
and `c` are evaluated at the six-point coordinates `λ(x) = sixPointCoordinates ζ x`.

* `pfaffian_binaryModel`: `Pf(α Q₁(x) + β Q₂(x)) = 80(5α³ - 18αβ² - 45β³) Cat(x)
  - 20β(3α - β)² K(x)`, a polynomial identity over `ℤ`.
* `presentationTensors_integral`: `7 N₀ = 5 Q₁ + Q₂` and `7 N_∞ = 3 Q₁ - 5 Q₂`.
* `pfaffian_presentationFormula`: `15 Pf(a N₀(x) + b N_∞(x)) =
  -8 [5a(a² - 9b²) s(λ(x)) + 3√5 b(3a² + 5b²) c(λ(x))]` over every such `R`;
  `pfaffian_presentationFormula_field` divides by `15` when `15 ≠ 0`.

The ring identity `5 Pf(a N₀ + b N_∞) = 5a(a² - 9b²) Pf(N₀) + b(3a² + 5b²) Pf(N_∞)`
(`pfaffian_presentationCombination`) reduces the formula to the two
specializations `3 Pf(N₀) = -8 s` and `Pf(N_∞) = -8√5 c` of
`PfaffianIdentityCertificate`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

variable {R : Type*} [CommRing R]

/-- An integral tensor viewed over a commutative ring. -/
def ringTensor (R : Type*) [CommRing R] (T : Fin 5 → Matrix (Fin 6) (Fin 6) ℤ) :
    Fin 5 → Matrix (Fin 6) (Fin 6) R :=
  fun k => (T k).map (Int.cast : ℤ → R)

/-- The Pfaffian of the binary model: `Pf(α Q₁(x) + β Q₂(x)) =
80(5α³ - 18αβ² - 45β³) Cat(x) - 20β(3α - β)² K(x)`. -/
theorem pfaffian_binaryModel (α β : R) (x : Fin 5 → R) :
    pfaffianSix (presentationMatrix (α • ringTensor R transvectantTensorOne +
        β • ringTensor R transvectantTensorTwo) x) =
      80 * (5 * α ^ 3 - 18 * α * β ^ 2 - 45 * β ^ 3) * catalecticant x -
        20 * β * (3 * α - β) ^ 2 * kleinCubic x := by
  simp only [pfaffianSix, presentationMatrix, ringTensor, transvectantTensorOne,
    transvectantTensorTwo, catalecticant, kleinCubic, Fin.sum_univ_five, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- `N₀` and `N_∞` are integral: `7 N₀ = 5 Q₁ + Q₂` and `7 N_∞ = 3 Q₁ - 5 Q₂`. -/
theorem presentationTensors_integral :
    7 • presentationTensorZero = 5 • transvectantTensorOne + transvectantTensorTwo ∧
      7 • presentationTensorInfinity = 3 • transvectantTensorOne - 5 • transvectantTensorTwo := by
  decide

/-- The Pfaffian of a combination is a combination of the Pfaffians:
`5 Pf(a N₀ + b N_∞) = 5a(a² - 9b²) Pf(N₀) + b(3a² + 5b²) Pf(N_∞)`. -/
theorem pfaffian_presentationCombination (a b : R) (x : Fin 5 → R) :
    5 * pfaffianSix (presentationMatrix (a • ringTensor R presentationTensorZero +
        b • ringTensor R presentationTensorInfinity) x) =
      5 * a * (a ^ 2 - 9 * b ^ 2) *
          pfaffianSix (presentationMatrix (ringTensor R presentationTensorZero) x) +
        b * (3 * a ^ 2 + 5 * b ^ 2) *
          pfaffianSix (presentationMatrix (ringTensor R presentationTensorInfinity) x) := by
  simp only [pfaffianSix, presentationMatrix, ringTensor, presentationTensorZero,
    presentationTensorInfinity, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-- The Gram matrix of an integral tensor at `x`. -/
theorem presentationMatrix_ringTensor (T : Fin 5 → Matrix (Fin 6) (Fin 6) ℤ) (x : Fin 5 → R) :
    presentationMatrix (ringTensor R T) x = ∑ k, x k • (T k).map (Int.cast : ℤ → R) :=
  rfl

/-- The Pfaffian formula over a commutative ring: `15 Pf(a N₀(x) + b N_∞(x)) =
-8 [5a(a² - 9b²) s(λ(x)) + 3√5 b(3a² + 5b²) c(λ(x))]`. -/
theorem pfaffian_presentationFormula (ζ : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    (a b : R) (x : Fin 5 → R) :
    15 * pfaffianSix (presentationMatrix (a • ringTensor R presentationTensorZero +
        b • ringTensor R presentationTensorInfinity) x) =
      -8 * (5 * a * (a ^ 2 - 9 * b ^ 2) * powerSumCubic (sixPointCoordinates ζ x) +
        3 * (1 + 2 * (ζ + ζ ^ 4)) * b * (3 * a ^ 2 + 5 * b ^ 2) *
          paleyTriangleCubic (sixPointCoordinates ζ x)) := by
  have h1 := pfaffian_presentationCombination a b x
  have h2 := pfaffianSix_tensorZero ζ hζ x
  have h3 := pfaffianSix_tensorInfinity ζ hζ x
  rw [presentationMatrix_ringTensor] at h1
  rw [presentationMatrix_ringTensor] at h1
  linear_combination 3 * h1 + 5 * a * (a ^ 2 - 9 * b ^ 2) * h2 +
    3 * b * (3 * a ^ 2 + 5 * b ^ 2) * h3

/-- The Pfaffian formula over a field with `15 ≠ 0`:
`Pf(a N₀(x) + b N_∞(x)) = -(8/15)[5a(a² - 9b²) s + 3√5 b(3a² + 5b²) c]` at
`λ(x)`. -/
theorem pfaffian_presentationFormula_field {K : Type*} [Field K] (h15 : (15 : K) ≠ 0)
    (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (a b : K) (x : Fin 5 → K) :
    pfaffianSix (presentationMatrix (a • ringTensor K presentationTensorZero +
        b • ringTensor K presentationTensorInfinity) x) =
      -(8 / 15) * (5 * a * (a ^ 2 - 9 * b ^ 2) * powerSumCubic (sixPointCoordinates ζ x) +
        3 * (1 + 2 * (ζ + ζ ^ 4)) * b * (3 * a ^ 2 + 5 * b ^ 2) *
          paleyTriangleCubic (sixPointCoordinates ζ x)) := by
  have h := pfaffian_presentationFormula ζ hζ a b x
  field_simp
  linear_combination h

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
