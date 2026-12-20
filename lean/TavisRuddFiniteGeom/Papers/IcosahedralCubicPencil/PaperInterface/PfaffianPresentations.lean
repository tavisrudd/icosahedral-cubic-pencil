import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.SpecialFibres
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.CentralCharacterPfaffian
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.SurvivingBlockPresentations

/-!
# Reviewer terminals: the Pfaffian map and its fibres

The Pfaffian map is `[ρ : σ] ↦ [N : D]` with `N = 3ρ(ρ² + 3σ²)` and
`D = σ(5σ² - 9ρ²)`, that is `t = 3ρ(ρ² + 3)/(5 - 9ρ²)` in the affine
coordinate.  `K` is a field in which `2`, `3`, `5` are non-zero
(characteristic `0` or `p ≥ 7`) unless fewer hypotheses are stated.  The
fibre over a finite `t` is the root set of
`f_t(ρ) = 3ρ³ + 9tρ² + 9ρ - 5t` (`fibreCubic`).

These terminals cover items (2) and (3) of the Pfaffian theorem: the
coprimality and degree of the map, surjectivity, non-vanishing of the Pfaffian
coefficients, the discriminant, the branch values and the fibre counts; and
the explicit entries of the table of presentations.  They also cover the
block factorization behind the remark that the centre acts on `V'` by a scalar,
and item (5) for a representation `V'` given as a direct sum of the nine model
irreducible representations (`pfaffianTheorem_blockSum_singular`).
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- The Pfaffian map is given by two coprime binary cubics: the integral Bézout
identities `(32ρ² - 15σ²) N + 27ρσ D = 96 ρ⁵` and
`27ρσ N + (9ρ² + 32σ²) D = 160 σ⁵` hold, so `N` and `D` have no common zero on
`P¹(K)`. -/
theorem pfaffianMap_coprime {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) (ρ σ : K) :
    (32 * ρ ^ 2 - 15 * σ ^ 2) * pfaffianMapNumerator ρ σ +
          27 * ρ * σ * pfaffianMapDenominator ρ σ = 96 * ρ ^ 5 ∧
      27 * ρ * σ * pfaffianMapNumerator ρ σ +
          (9 * ρ ^ 2 + 32 * σ ^ 2) * pfaffianMapDenominator ρ σ = 160 * σ ^ 5 ∧
      (pfaffianMapNumerator ρ σ = 0 → pfaffianMapDenominator ρ σ = 0 → ρ = 0 ∧ σ = 0) :=
  ⟨pfaffianMap_bezout_rho ρ σ, pfaffianMap_bezout_sigma ρ σ,
    fun hN hD => pfaffianMap_no_common_zero h2 h3 h5 hN hD⟩

/-- Degree three: the fibre over `[t₀ : t₁] ≠ [0 : 0]` is cut out by the binary
cubic `t₁ N - t₀ D = 3t₁ ρ³ + 9t₀ ρ²σ + 9t₁ ρσ² - 5t₀ σ³`, which is not the zero
form. -/
theorem pfaffianMap_fibre_form {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (t₀ t₁ : K) (ht : t₀ ≠ 0 ∨ t₁ ≠ 0) :
    (∀ ρ σ : K, t₁ * pfaffianMapNumerator ρ σ - t₀ * pfaffianMapDenominator ρ σ =
      3 * t₁ * ρ ^ 3 + 9 * t₀ * ρ ^ 2 * σ + 9 * t₁ * ρ * σ ^ 2 - 5 * t₀ * σ ^ 3) ∧
      (3 * t₁ ≠ 0 ∨ -5 * t₀ ≠ 0) :=
  ⟨fun ρ σ => fibreForm_eq t₀ t₁ ρ σ, fibreForm_ne_zero h3 h5 ht⟩

/-- The Pfaffian map is onto `P¹` over an algebraically closed field with
`3 ≠ 0`. -/
theorem pfaffianMap_onto {K : Type*} [Field K] [IsAlgClosed K] (h3 : (3 : K) ≠ 0)
    (t₀ t₁ : K) :
    ∃ ρ σ : K, (ρ ≠ 0 ∨ σ ≠ 0) ∧
      t₁ * pfaffianMapNumerator ρ σ = t₀ * pfaffianMapDenominator ρ σ :=
  pfaffianMap_surjective h3 t₀ t₁

/-- The Pfaffian coefficients `5a(a² - 9b²)` and `3√5 b(3a² + 5b²)` of
`Pf(aN₀ + bN_∞)` never vanish together for `(a, b) ≠ (0, 0)`; here `r` is a
square root of `5`. -/
theorem pfaffianMap_coefficients_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {r : K} (hr : r ^ 2 = 5) {a b : K}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    5 * a * (a ^ 2 - 9 * b ^ 2) ≠ 0 ∨ 3 * r * b * (3 * a ^ 2 + 5 * b ^ 2) ≠ 0 :=
  pfaffianCoefficients_ne_zero h2 h3 h5 hr hab

/-- The fibre over a finite `t` is the root set of `f_t(ρ) = 3ρ³ + 9tρ² + 9ρ - 5t`:
`ρ` maps to `t` exactly when `f_t(ρ) = 0`. -/
theorem pfaffianMap_fibre_eq_roots {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (t ρ : K) :
    (pfaffianMapDenominator ρ 1 ≠ 0 ∧
        t = pfaffianMapNumerator ρ 1 / pfaffianMapDenominator ρ 1) ↔
      (fibreCubic t).toPoly.eval ρ = 0 :=
  mem_fibre_iff h2 h3 h5 t ρ

/-- The discriminant of the fibre cubic is `972 (3t² + 1)(5t² - 9)`, and for
`t ≠ 0` it equals `-3 (z - 5)(z + 27)(54/z)²` with `z = 9/t²`. -/
theorem fibreCubic_discriminant {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (t : K) :
    (fibreCubic t).discr = 972 * (3 * t ^ 2 + 1) * (5 * t ^ 2 - 9) ∧
      (t ≠ 0 → (fibreCubic t).discr =
        -3 * (9 / t ^ 2 - 5) * (9 / t ^ 2 + 27) * (54 / (9 / t ^ 2)) ^ 2) :=
  ⟨fibreCubic_discr t, fun ht => fibreCubic_discr_eq_modular h3 ht⟩

/-- The branch values are exactly the chordal pair `5t² = 9` and the five-cusp
pair `3t² = -1`, each simple: the fibre cubic has one double and one simple
root there, `9 f_t(ρ) = (3ρ + 5t)²(3ρ - t)` and `f_t(ρ) = 3(ρ - t)²(ρ + 5t)`. -/
theorem pfaffianMap_branch_values {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (t : K) :
    ((fibreCubic t).discr = 0 ↔ 5 * t ^ 2 = 9 ∨ 3 * t ^ 2 = -1) ∧
      (5 * t ^ 2 = 9 → ∀ ρ : K,
        9 * (fibreCubic t).toPoly.eval ρ = (3 * ρ + 5 * t) ^ 2 * (3 * ρ - t)) ∧
      (3 * t ^ 2 = -1 → ∀ ρ : K,
        (fibreCubic t).toPoly.eval ρ = 3 * (ρ - t) ^ 2 * (ρ + 5 * t)) :=
  ⟨fibreCubic_discr_eq_zero_iff h2 h3 t, fun ht ρ => fibreCubic_chordal_factorization ht ρ,
    fun ht ρ => fibreCubic_fiveCusp_factorization ht ρ⟩

/-- Presentation counts over an algebraically closed field of characteristic
`0` or `p ≥ 7`: over a finite `t` the fibre has two points when
`(5t² - 9)(3t² + 1) = 0` and three otherwise; over `t = ∞` it has the three
points `ρ = ∞` and `ρ = ±r/3`, `r² = 5`. -/
theorem pfaffianMap_presentation_counts {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (t : K)
    {r : K} (hr : r ^ 2 = 5) :
    (fibreCubic t).toPoly.roots.toFinset.card =
        (if (5 * t ^ 2 - 9) * (3 * t ^ 2 + 1) = 0 then 2 else 3) ∧
      (∀ ρ : K, pfaffianMapDenominator ρ 1 = 0 ↔ ρ = r / 3 ∨ ρ = -r / 3) ∧
      r / 3 ≠ -r / 3 ∧ pfaffianMapDenominator (1 : K) 0 = 0 ∧
      pfaffianMapNumerator (1 : K) 0 = 3 :=
  ⟨fibreCubic_card_roots h2 h3 t, fun ρ => (pfaffianMap_fibre_infinity h2 h3 h5 hr ρ).1,
    (pfaffianMap_fibre_infinity h2 h3 h5 hr 0).2.1,
    (pfaffianMap_fibre_infinity h2 h3 h5 hr 0).2.2.1,
    (pfaffianMap_fibre_infinity h2 h3 h5 hr 0).2.2.2⟩

/-- Explicit presentations of special members: the map is odd,
`f_{-t}(-ρ) = -f_t(ρ)`; the Segre fibre is `0, ±r` with `r² = -3`; the chordal
member `t = 3/r` (`r² = 5`) has `ρ = -r` double and `ρ = 1/r`; the Fermat members
`t² = -3` have square discriminant `432²`; and Klein's member
`t = (4 + s)/9` (`s² = -11`) has the root `ρ = (-2 + s)/3`. -/
theorem presentationTable_entries {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (h5 : (5 : K) ≠ 0) :
    (∀ t ρ : K, (fibreCubic (-t)).toPoly.eval (-ρ) = -(fibreCubic t).toPoly.eval ρ) ∧
      (∀ r : K, r ^ 2 = -3 → ∀ ρ : K,
        (fibreCubic 0).toPoly.eval ρ = 3 * ρ * (ρ - r) * (ρ + r)) ∧
      (∀ r : K, r ^ 2 = 5 → ∀ ρ : K,
        (fibreCubic (3 / r)).toPoly.eval ρ = 3 * (ρ + r) ^ 2 * (ρ - 1 / r)) ∧
      (∀ t : K, t ^ 2 = -3 → (fibreCubic t).discr = 432 ^ 2) ∧
      (∀ s : K, s ^ 2 = -11 →
        (fibreCubic ((4 + s) / 9)).toPoly.eval ((-2 + s) / 3) = 0) :=
  ⟨fibreCubic_eval_neg, fun _ hr ρ => fibreCubic_segre hr ρ,
    fun _ hr ρ => fibreCubic_chordal_roots hr h5 ρ, fun _ ht => fibreCubic_discr_fermat ht,
    fun _ hs => fibreCubic_klein_root hs h3⟩

/-- Block factorization behind the centre remark: a skew form `B` on
`V' = V'_+ ⊕ V'_-` fixed by the central sign `ε_m` (an adapted basis with
`dim V'_+ = m`), over a field with `2 ≠ 0`, has vanishing Pfaffian when `m` is
odd, and Pfaffian equal to the product of the Pfaffians of its two diagonal
blocks when `m = 2` or `m = 4`. -/
theorem presentation_pfaffian_of_centralSign {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (m : ℕ) (B : Matrix (Fin 6) (Fin 6) K)
    (hB : ∀ i j, centralSign m i * centralSign m j * B i j = B i j) :
    ((m = 1 ∨ m = 3 ∨ m = 5) → pfaffianSix B = 0) ∧
      (m = 2 → pfaffianSix B = B 0 1 * (B 2 3 * B 4 5 - B 2 4 * B 3 5 + B 2 5 * B 3 4)) ∧
      (m = 4 → pfaffianSix B = (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) * B 4 5) :=
  pfaffianSix_of_centralSign_fixed h2 m B hB

/-- Item (5), for `V'` a direct sum of model irreducible representations.  Over a field with
`2, 3, 5 ≠ 0` and a root `ζ` of `ζ⁴ + ζ³ + ζ² + ζ + 1`, let `V' = ⊕ᵢ ρ_{r i}` be a
six-dimensional direct sum of the nine representations `Sym⁰U, …, Sym⁵U, U', Sym²U', U ⊗ U'`
(`irrepMatrix`) of the binary icosahedral group, acting by block diagonal matrices, and let
`N : H → ∧²V'^∨` be equivariant (`IsBlockSumPresentation`: skew Gram matrices with
`μ'(g)ᵀ N(x) μ'(g) = N(T(g) x)` for every `g`).  Then `V' = Sym⁵U`, or for every ordering
of the basis of `V'` the cubic `x ↦ Pf N(x)` has a singular point (`IsSingularPoint`:
`x₀ ≠ 0` and `Pf N(x₀ + s y) = s² a + s³ Pf N(y)` along every line).  So a presentation
whose Pfaffian cubic is smooth has `V' = Sym⁵U`. -/
theorem pfaffianTheorem_blockSum_singular {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (ζ : K) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
    {o : ℕ} (r : Fin o → Fin 9) (hdim : ∑ i, irrepDim (r i) = 6)
    {N : Fin 5 → Matrix (Σ i, irrepIndex (r i)) (Σ i, irrepIndex (r i)) K}
    (hN : IsBlockSumPresentation ζ hζ h5 h2 r N) :
    (o = 1 ∧ ∀ i, r i = 5) ∨ ∀ e : (Σ i, irrepIndex (r i)) ≃ Fin 6,
      ∃ x₀ : Fin 5 → K,
        IsSingularPoint (fun x => pfaffianSix (Matrix.reindex e e (blockForm N x))) x₀ :=
  blockSumPresentation_singular ζ hζ h5 h2 h3 r hdim hN

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
