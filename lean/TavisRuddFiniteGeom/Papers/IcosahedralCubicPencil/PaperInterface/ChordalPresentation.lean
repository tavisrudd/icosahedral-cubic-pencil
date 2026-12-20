import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PresentationCharacteristic

/-!
# Reviewer terminals: the chordal presentation and the Fricke involution

Notation is that of `PaperInterface.EquivariantPresentationSpace`: `Q₁` is the
primitive integral transvectant tensor, `N₀, N_∞` the integral basis, `λ` the
six-point coordinates and `√5 = 1 + 2(ζ + ζ⁴)`.  The presentation `(a : b)`
corresponds to `ρ = √5 b / a`; the Pfaffian map is `t = N(ρ, 1)/D(ρ, 1)`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- At `a = 5b`, that is `ρ = 1/√5`, the presentation is `Q₁`: `5 N₀ + N_∞ = 4 Q₁`;
its Pfaffian is the chordal member `5 s + 3√5 c`, a multiple of `s + (3/√5) c`:
`3 Pf(Q₁) = -2 (5 s + 3√5 c)` at the six-point coordinates; and `Q₁` lies in
`Hom_{2A₅}(H, ∧²V^∨)`, being fixed by the two generators `g_S`, `g_T` of the binary
icosahedral group. -/
theorem chordalPresentation_transvectantOne :
    5 • presentationTensorZero + presentationTensorInfinity = 4 • transvectantTensorOne ∧
      (∀ {R : Type*} [CommRing R] (ζ : R), ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
        ∀ x : Fin 5 → R,
          3 * pfaffianSix (∑ k, x k • (transvectantTensorOne k).map (Int.cast : ℤ → R)) =
            -2 * (5 * powerSumCubic (sixPointCoordinates ζ x) +
              3 * (1 + 2 * (ζ + ζ ^ 4)) * paleyTriangleCubic (sixPointCoordinates ζ x))) ∧
      (∀ {K : Type*} [Field K] (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
        (h5 : (5 : K) ≠ 0),
        castTensor K transvectantTensorOne ∈ equivariantPresentationSpace ζ hζ h5) :=
  ⟨by decide, fun ζ hζ x => pfaffianSix_transvectantOne ζ hζ x,
    fun ζ hζ h5 => castTensor_mem ζ hζ h5 _ (by decide)
      presentationAction_modelGeneratorS_transvectantOne
      presentationAction_modelScaledGeneratorT_transvectantOne⟩

/-- The symmetry `(ρ, t) ↦ (-ρ, -t)`: the Pfaffian map is odd, and when `2 ≠ 0`
the only finite fixed point of `ρ ↦ -ρ` is `ρ = 0` (the other is `ρ = ∞`). -/
theorem chordalPresentation_odd_symmetry {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ ρ σ : K, pfaffianMapNumerator (-ρ) σ = -pfaffianMapNumerator ρ σ ∧
      pfaffianMapDenominator (-ρ) σ = pfaffianMapDenominator ρ σ) ∧
      ∀ ρ : K, -ρ = ρ ↔ ρ = 0 :=
  ⟨pfaffianMap_odd, neg_eq_self_iff_of_two_ne_zero h2⟩

/-- The Fricke involution `t ↦ 1/(3t)` does not preserve the branch values
`5t² = 9`, `3t² = -1` (when `2, 3, 11 ≠ 0`): the image of a chordal value is not a
branch value. -/
theorem fricke_branchValues_not_stable {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h11 : (11 : K) ≠ 0) {t : K} (ht : 5 * t ^ 2 = 9) :
    ¬ (5 * (1 / (3 * t)) ^ 2 = 9 ∨ 3 * (1 / (3 * t)) ^ 2 = -1) :=
  fricke_not_preserve_branchValues h2 h3 h11 ht

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
