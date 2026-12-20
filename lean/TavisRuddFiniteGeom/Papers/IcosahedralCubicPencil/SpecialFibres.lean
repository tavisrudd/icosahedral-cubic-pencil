import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PfaffianMap

/-!
# Presentations of the special members

Explicit roots of the fibre cubic `f_t(ρ) = 3ρ³ + 9tρ² + 9ρ - 5t` at the
special members of the pencil, over any field `K`.  Square roots are supplied
as elements `r` with a stated square, so each statement covers both choices
of sign.

* Segre cubic, `t = 0`: `f_0(ρ) = 3ρ(ρ - r)(ρ + r)` with `r² = -3`, so the
  presentations are `ρ = 0, ±√-3` (`fibreCubic_segre`).
* Conference cubic, `t = ∞`: the fibre is `ρ = ∞, ±√5/3`
  (`pfaffianMap_fibre_infinity`).
* Chordal pair, `t = 3/r` with `r² = 5`: `f_t(ρ) = 3(ρ + r)²(ρ - 1/r)`, so the
  presentations are `ρ = -r` (double) and `ρ = 1/r` (`fibreCubic_chordal_roots`);
  `r ↦ -r` gives the other member of the pair.
* Five-cusp pair, `3t² = -1`: `ρ = t` (double) and `ρ = -5t`
  (`fibreCubic_fiveCusp_factorization`).
* Fermat cubic, `t² = -3`: the discriminant is `432²`, a square
  (`fibreCubic_discr_fermat`).
* Klein's cubic, `t = (4 + s)/9` with `s² = -11`: `ρ = (-2 + s)/3` is a root
  (`fibreCubic_klein_root`); the opposite member `-t` has the root `-ρ` by
  oddness of the map (`fibreCubic_eval_neg`).

These statements give the explicit entries of the table of presentations.  The
table's assertions that the Fermat fibre is irreducible over `ℚ(√-3)`, that the
two remaining Klein presentations are conjugate over `ℚ(√-11)`, and that the
fibre of the member `t² = 1/3` is irreducible over `ℚ(√3)`, are not formalized
here.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

variable {K : Type*} [Field K]

/-- The Pfaffian map is odd: `f_{-t}(-ρ) = -f_t(ρ)`. -/
theorem fibreCubic_eval_neg (t ρ : K) :
    (fibreCubic (-t)).toPoly.eval (-ρ) = -(fibreCubic t).toPoly.eval ρ := by
  rw [fibreCubic_eval, fibreCubic_eval]
  unfold pfaffianMapNumerator pfaffianMapDenominator
  ring

/-- Segre cubic `t = 0`: with `r² = -3`, `f_0(ρ) = 3ρ(ρ - r)(ρ + r)`. -/
theorem fibreCubic_segre {r : K} (hr : r ^ 2 = -3) (ρ : K) :
    (fibreCubic 0).toPoly.eval ρ = 3 * ρ * (ρ - r) * (ρ + r) := by
  rw [fibreCubic_eval]
  unfold pfaffianMapNumerator pfaffianMapDenominator
  linear_combination 3 * ρ * hr

/-- Chordal member `t = 3/r` with `r² = 5`: `f_t(ρ) = 3(ρ + r)²(ρ - 1/r)`, a
double root at `ρ = -r` and a simple root at `ρ = 1/r`. -/
theorem fibreCubic_chordal_roots {r : K} (hr : r ^ 2 = 5) (h5 : (5 : K) ≠ 0) (ρ : K) :
    (fibreCubic (3 / r)).toPoly.eval ρ = 3 * (ρ + r) ^ 2 * (ρ - 1 / r) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h5 (by rw [← hr]; ring)
  rw [fibreCubic_eval]
  unfold pfaffianMapNumerator pfaffianMapDenominator
  field_simp
  linear_combination (-(6 * ρ ^ 2) - 3 * ρ * r + 3) * hr

/-- Fermat cubic `t² = -3`: the discriminant of `f_t` is `432²`. -/
theorem fibreCubic_discr_fermat {t : K} (ht : t ^ 2 = -3) :
    (fibreCubic t).discr = 432 ^ 2 := by
  rw [fibreCubic_discr]
  linear_combination (14580 * t ^ 2 - 21384 - 43740) * ht

/-- Klein's cubic `t = (4 + s)/9` with `s² = -11`: `ρ = (-2 + s)/3` is a root of
`f_t`. -/
theorem fibreCubic_klein_root {s : K} (hs : s ^ 2 = -11) (h3 : (3 : K) ≠ 0) :
    (fibreCubic ((4 + s) / 9)).toPoly.eval ((-2 + s) / 3) = 0 := by
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h3
  rw [fibreCubic_eval]
  unfold pfaffianMapNumerator pfaffianMapDenominator
  field_simp
  linear_combination 18 * (s - 3) * hs

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
