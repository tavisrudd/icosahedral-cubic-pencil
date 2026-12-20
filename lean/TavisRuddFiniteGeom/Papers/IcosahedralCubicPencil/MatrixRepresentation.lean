import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Matrix.Basis

/-!
# Matrix representations and an elementary irreducibility criterion

Let `K` be a field, `G` a monoid and `ι` a finite index set.  A monoid homomorphism
`μ : G →* Matrix ι ι K` defines the representation `matrixRepresentation μ` of `G` on
column vectors `ι → K`, `g • v = μ g *ᵥ v`; its character is `g ↦ trace (μ g)`
(`matrixRepresentation_character`).

`isIrreducible_matrixRepresentation` is the elementary half of Burnside's theorem, in a
form that needs no hypothesis on `K` or on `G`.  Fix an index `o` and write `eₒ` for the
corresponding coordinate vector.  Suppose that

* the matrix unit `Eₒₒ` is a `K`-linear combination of the matrices `μ g`;
* the vectors `μ g eₒ` span `ι → K`;
* a vector `w` with `(μ g w)ₒ = 0` for every `g` is zero.

Then the representation is irreducible.  Indeed a non-zero invariant subspace `W`
contains some `w ≠ 0`, hence `u = μ g w` with `uₒ ≠ 0`; it is stable under every linear
combination of the `μ g`, so it contains `Eₒₒ u = uₒ eₒ`, hence `eₒ`, hence every
`μ g eₒ`, and so `W` is everything.

`isIrreducible_matrixRepresentation_of_model` derives the three hypotheses from
identities between matrices over a commutative ring `R` mapped to `K` by a ring
homomorphism `f`: the matrices of `μ` on a family of elements are `(f σ)⁻¹` times the
images of matrices `T i` over `R`, and explicit coefficients over `R` realize
`sE • Eₒₒ`, a right inverse of a matrix of columns `T i eₒ` and a left inverse of a
matrix of rows `eₒᵀ T i`, with scalars that `f` sends to non-zero elements.  These
identities over `R` are finite and can be checked by computation in `R`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix Module

variable {K G ι : Type*} [Field K] [Monoid G] [Fintype ι] [DecidableEq ι]

/-- The representation of `G` on column vectors `ι → K` given by a monoid homomorphism
to the `ι × ι` matrices: `g` acts by `v ↦ μ g *ᵥ v`. -/
def matrixRepresentation (μ : G →* Matrix ι ι K) : Representation K G (ι → K) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] (ι → K) →ₗ[K] ι → K).toRingEquiv.toMonoidHom.comp μ

/-- `g` acts by multiplication with `μ g`. -/
theorem matrixRepresentation_apply (μ : G →* Matrix ι ι K) (g : G) (v : ι → K) :
    matrixRepresentation μ g v = μ g *ᵥ v :=
  Matrix.toLin'_apply (μ g) v

/-- The character of a matrix representation is the trace of its matrices. -/
theorem matrixRepresentation_character (μ : G →* Matrix ι ι K) (g : G) :
    (matrixRepresentation μ).character g = (μ g).trace :=
  Matrix.trace_toLin'_eq (μ g)

/-- The elementary half of Burnside's theorem.  If the matrix unit `Eₒₒ` is a linear
combination of the matrices `μ g`, the vectors `μ g eₒ` span, and only the zero vector has
vanishing `o`-coordinate after every `μ g`, then the matrix representation is
irreducible. -/
theorem isIrreducible_matrixRepresentation (μ : G →* Matrix ι ι K) (o : ι)
    (hE : Matrix.single o o (1 : K) ∈ Submodule.span K (Set.range μ))
    (hcol : ∀ v : ι → K,
      v ∈ Submodule.span K (Set.range fun g => μ g *ᵥ Pi.single o (1 : K)))
    (hrow : ∀ w : ι → K, (∀ g, (μ g *ᵥ w) o = 0) → w = 0) :
    (matrixRepresentation μ).IsIrreducible := by
  have hne : (Pi.single o (1 : K) : ι → K) ≠ 0 := by
    intro h
    have := congrFun h o
    simp at this
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have hmem : (Pi.single o (1 : K) : ι → K) ∈ (⊤ : Subrepresentation (matrixRepresentation μ)).toSubmodule :=
      Submodule.mem_top
    rw [← h] at hmem
    exact hne ((Submodule.mem_bot K).1 hmem)
  · -- the matrices preserving `W` form a submodule containing every `μ g`
    let S : Submodule K (Matrix ι ι K) :=
      { carrier := {A | ∀ v ∈ W.toSubmodule, A *ᵥ v ∈ W.toSubmodule}
        add_mem' := fun {A B} hA hB v hv => by
          rw [Matrix.add_mulVec]
          exact W.toSubmodule.add_mem (hA v hv) (hB v hv)
        zero_mem' := fun v _ => by
          rw [Matrix.zero_mulVec]
          exact W.toSubmodule.zero_mem
        smul_mem' := fun c A hA v hv => by
          rw [Matrix.smul_mulVec]
          exact W.toSubmodule.smul_mem c (hA v hv) }
    have hS : Submodule.span K (Set.range μ) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩ v hv
      have := W.apply_mem_toSubmodule g hv
      rwa [matrixRepresentation_apply] at this
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W.toSubmodule, w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hW
      apply Subrepresentation.toSubmodule_injective
      exact (Submodule.eq_bot_iff _).2 hcon
    obtain ⟨g, hg⟩ : ∃ g, (μ g *ᵥ w) o ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw0 (hrow w hcon)
    have hu : μ g *ᵥ w ∈ W.toSubmodule := hS (Submodule.subset_span ⟨g, rfl⟩) w hwW
    have heo : (Pi.single o (1 : K) : ι → K) ∈ W.toSubmodule := by
      have h1 := hS hE _ hu
      rw [Matrix.single_mulVec_eq, one_mul] at h1
      have h2 := W.toSubmodule.smul_mem ((μ g *ᵥ w) o)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hg, one_smul] at h2
    have hspan : Submodule.span K (Set.range fun g => μ g *ᵥ Pi.single o (1 : K)) ≤
        W.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      exact hS (Submodule.subset_span ⟨h, rfl⟩) _ heo
    apply Subrepresentation.toSubmodule_injective
    exact eq_top_iff.2 fun v _ => hspan (hcol v)

/-- The three hypotheses of `isIrreducible_matrixRepresentation` from identities over a
commutative ring `R`.  The elements `e i` of `G` have matrices `(f σ)⁻¹ • f(T i)`; the
coefficients `pCoef` give `∑ⱼ pCoef j • T (pIdx j) = sE • Eₒₒ`; the columns `o` of the
`T (cIdx m)` have the right inverse `C' / sC`; the rows `o` of the `T (rIdx m)` have the
left inverse `R' / sR`; and `f` sends `σ`, `sE`, `sC`, `sR` to non-zero elements. -/
theorem isIrreducible_matrixRepresentation_of_model {R N : Type*} [CommRing R] (f : R →+* K)
    (μ : G →* Matrix ι ι K) (e : N → G) (T : N → Matrix ι ι R) (σ : R) (hσ : f σ ≠ 0)
    (hμ : ∀ i, μ (e i) = (f σ)⁻¹ • (T i).map f) (o : ι)
    {p : ℕ} (pIdx : Fin p → N) (pCoef : Fin p → R) (sE : R) (hsE : f sE ≠ 0)
    (hE : ∀ a b, ∑ j, pCoef j * T (pIdx j) a b = if a = o ∧ b = o then sE else 0)
    {d : ℕ} (cIdx : Fin d → N) (C' : Fin d → ι → R) (sC : R) (hsC : f sC ≠ 0)
    (hC : ∀ a b, ∑ m, T (cIdx m) a o * C' m b = if a = b then sC else 0)
    (rIdx : Fin d → N) (R' : ι → Fin d → R) (sR : R) (hsR : f sR ≠ 0)
    (hR : ∀ a b, ∑ m, R' a m * T (rIdx m) o b = if a = b then sR else 0) :
    (matrixRepresentation μ).IsIrreducible := by
  have hentry : ∀ i a b, μ (e i) a b = (f σ)⁻¹ * f (T i a b) := by
    intro i a b
    rw [hμ i]
    rfl
  apply isIrreducible_matrixRepresentation μ o
  · -- `Eₒₒ = (f sE)⁻¹ ∑ⱼ f(pCoef j) f(σ) μ(e (pIdx j))`
    have heq : Matrix.single o o (1 : K) =
        ∑ j, ((f sE)⁻¹ * (f (pCoef j) * f σ)) • μ (e (pIdx j)) := by
      ext a b
      have h := congrArg f (hE a b)
      simp only [map_sum, map_mul, apply_ite f, map_zero] at h
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hentry]
      have : ∀ j, (f sE)⁻¹ * (f (pCoef j) * f σ) * ((f σ)⁻¹ * f (T (pIdx j) a b)) =
          (f sE)⁻¹ * (f (pCoef j) * f (T (pIdx j) a b)) := by
        intro j
        field_simp
      simp only [this, ← Finset.mul_sum, h]
      by_cases hab : a = o ∧ b = o
      · obtain ⟨rfl, rfl⟩ := hab
        simp [hsE]
      · rw [if_neg hab]
        simp only [mul_zero, Matrix.single_apply]
        rw [if_neg]
        tauto
    rw [heq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro v
    have hv : v = ∑ m, ((f sC)⁻¹ * f σ * ∑ b, f (C' m b) * v b) •
        (μ (e (cIdx m)) *ᵥ Pi.single o (1 : K)) := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
        Matrix.col_apply, hentry]
      have hca : ∀ b, ∑ m, f (T (cIdx m) a o) * f (C' m b) = if a = b then f sC else 0 := by
        intro b
        have := congrArg f (hC a b)
        simpa only [map_sum, map_mul, apply_ite f, map_zero] using this
      have : ∀ m, (f sC)⁻¹ * f σ * (∑ b, f (C' m b) * v b) * ((f σ)⁻¹ * f (T (cIdx m) a o)) =
          (f sC)⁻¹ * ∑ b, f (T (cIdx m) a o) * f (C' m b) * v b := by
        intro m
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        field_simp
      simp only [this, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hca, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      field_simp
    rw [hv]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro w hw
    have hm : ∀ m, ∑ b, f (T (rIdx m) o b) * w b = 0 := by
      intro m
      have h := hw (e (rIdx m))
      simp only [Matrix.mulVec, dotProduct, hentry, mul_assoc] at h
      rw [← Finset.mul_sum] at h
      exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hσ)
    ext a
    have hra : ∀ b, ∑ m, f (R' a m) * f (T (rIdx m) o b) = if a = b then f sR else 0 := by
      intro b
      have := congrArg f (hR a b)
      simpa only [map_sum, map_mul, apply_ite f, map_zero] using this
    have key : ∑ m, f (R' a m) * ∑ b, f (T (rIdx m) o b) * w b = f sR * w a := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, hra, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [hm, mul_zero, Finset.sum_const_zero] at key
    exact (mul_eq_zero.1 key.symm).resolve_left hsR

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
