import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.Hypotheses.Adler
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenRepresentation

/-!
# Linear automorphisms of Klein's cubic and Adler's theorem

Let `K` be a field and `Klein(w) = ∑_{i ∈ ℤ/5} w_i² w_{i+1}` Klein's cubic form on `K⁵`.
An invertible matrix `A` is a *linear automorphism* of Klein's cubic
(`IsKleinLinearAutomorphism`) if `Klein(A w) = κ Klein(w)` for some `κ ≠ 0` and all
`w`; two of them are identified when they are proportional.  The classes form
`KleinProjectiveAutomorphism K`, the group of projective linear transformations of
`P⁴` preserving Klein's cubic threefold, viewed as a type.

`AdlerBound K` states that this type is finite of cardinality at most `660`.  For
`K = ℂ` it follows from Adler's theorem that the automorphism group of Klein's cubic
threefold is `PSL₂(F₁₁)`, of order `660` [A. Adler, *On the automorphism group of a
certain cubic threefold*, Amer. J. Math. 100 (1978), 1275–1280]: a projective linear
transformation preserving the threefold restricts to an automorphism of it, and only
the identity restricts to the identity, because the threefold is irreducible and spans `P⁴`.  This
module does not prove `AdlerBound`; theorems that use it take it as a hypothesis.

* `kleinWeilAutomorphism_isKleinLinearAutomorphism`: for `K` with `2, 3, 11 ≠ 0` and a
  root `ζ` of the eleventh cyclotomic polynomial, the Weil matrices `T(M)`
  (`WeilElevenRepresentation`), written in Klein's coordinates by the signed
  relabelling `L` with `Klein(L w) = Weil(w)`, are linear automorphisms.
* `kleinWeilClass_injective`: the 660 classes `[L T(A_i) L⁻¹]` are distinct.
* `exists_weil_of_kleinLinearAutomorphism`: under `AdlerBound K`, every linear
  automorphism of Klein's cubic is a non-zero multiple of some `L T(M) L⁻¹`;
  `exists_weil_of_weilCubic_automorphism` is the same statement for the Weil cubic,
  without `L`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix

section Definitions

variable {K : Type*} [Field K]

/-- A square matrix with a right inverse over a field is a unit. -/
theorem isUnit_of_matrix_product (A B : Matrix (Fin 5) (Fin 5) K) (h : A * B = 1) :
    IsUnit A :=
  ⟨⟨A, B, h, mul_eq_one_comm.1 h⟩, rfl⟩

/-- The signed relabelling `L` with `L w = (w₀, w₂, -w₁, w₄, w₃)`. -/
def kleinRelabelMatrix : Matrix (Fin 5) (Fin 5) K :=
  !![1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, -1, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]

/-- The inverse of `L`. -/
def kleinRelabelMatrixInverse : Matrix (Fin 5) (Fin 5) K :=
  !![1, 0, 0, 0, 0; 0, 0, -1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]

private theorem kleinRelabelMatrix_mulVec (w : Fin 5 → K) : kleinRelabelMatrix *ᵥ w = kleinRelabel w := by
  ext i
  fin_cases i <;> simp [kleinRelabelMatrix, kleinRelabel, mulVec, dotProduct, Fin.sum_univ_five]

/-- The signed coordinate change times its displayed inverse is the identity. -/
theorem kleinRelabelMatrix_mul_inverse :
    (kleinRelabelMatrix : Matrix (Fin 5) (Fin 5) K) * kleinRelabelMatrixInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kleinRelabelMatrix, kleinRelabelMatrixInverse, Matrix.mul_apply, Fin.sum_univ_five,
      Matrix.one_apply]

/-- The displayed inverse is also a left inverse of the signed coordinate change. -/
theorem kleinRelabelMatrixInverse_mul :
    (kleinRelabelMatrixInverse : Matrix (Fin 5) (Fin 5) K) * kleinRelabelMatrix = 1 :=
  mul_eq_one_comm.1 kleinRelabelMatrix_mul_inverse

/-- `Klein(L w) = Weil(w)`. -/
theorem kleinCubicForm_kleinRelabelMatrix (w : Fin 5 → K) :
    kleinCubicForm (kleinRelabelMatrix *ᵥ w) = kleinWeilCubic w := by
  rw [kleinRelabelMatrix_mulVec, kleinCubicForm_kleinRelabel]

end Definitions

section Weil

variable {K : Type*} [Field K] (ζ : K)
  (hζ : ζ ^ 10 + ζ ^ 9 + ζ ^ 8 + ζ ^ 7 + ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0)
  (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h11 : (11 : K) ≠ 0)

/-- The Weil matrix of `M` in Klein's coordinates, `L T(M) L⁻¹`. -/
noncomputable def kleinWeilAutomorphism (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    Matrix (Fin 5) (Fin 5) K :=
  kleinRelabelMatrix * weilRepresentation ζ hζ h11 M * kleinRelabelMatrixInverse

include h2 h3 in
/-- Conjugating each Weil operator by the signed relabelling preserves Klein’s cubic. -/
theorem kleinWeilAutomorphism_isKleinLinearAutomorphism (M : SpecialLinearGroup (Fin 2) (ZMod 11)) :
    IsKleinLinearAutomorphism (kleinWeilAutomorphism ζ hζ h11 M) := by
  refine ⟨?_, 1, one_ne_zero, fun w => ?_⟩
  · refine isUnit_of_matrix_product _ (kleinWeilAutomorphism ζ hζ h11 M⁻¹) ?_
    have : kleinRelabelMatrix * weilRepresentation ζ hζ h11 M * kleinRelabelMatrixInverse *
        (kleinRelabelMatrix * weilRepresentation ζ hζ h11 M⁻¹ * kleinRelabelMatrixInverse) =
        (1 : Matrix (Fin 5) (Fin 5) K) := by
      rw [show kleinRelabelMatrix * weilRepresentation ζ hζ h11 M * kleinRelabelMatrixInverse *
          (kleinRelabelMatrix * weilRepresentation ζ hζ h11 M⁻¹ * kleinRelabelMatrixInverse) =
          kleinRelabelMatrix * (weilRepresentation ζ hζ h11 M *
            (kleinRelabelMatrixInverse * kleinRelabelMatrix) * weilRepresentation ζ hζ h11 M⁻¹) *
            kleinRelabelMatrixInverse by simp only [Matrix.mul_assoc]]
      rw [kleinRelabelMatrixInverse_mul, Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one,
        Matrix.mul_one, kleinRelabelMatrix_mul_inverse]
    exact this
  · rw [one_mul, kleinWeilAutomorphism, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kleinCubicForm_kleinRelabelMatrix, kleinWeilCubic_weilRepresentation ζ hζ h2 h3 h11,
      ← kleinCubicForm_kleinRelabelMatrix, Matrix.mulVec_mulVec, kleinRelabelMatrix_mul_inverse,
      Matrix.one_mulVec]

include h2 h3 in
/-- The class of `L T(A_i) L⁻¹`. -/
noncomputable def kleinWeilClass (i : Fin 660) : KleinProjectiveAutomorphism K :=
  Quotient.mk _ ⟨kleinWeilAutomorphism ζ hζ h11 (pslElevenSL i),
    kleinWeilAutomorphism_isKleinLinearAutomorphism ζ hζ h2 h3 h11 _⟩

include h2 h3 in
/-- The 660 indexed Weil matrices give distinct projective automorphisms. -/
theorem kleinWeilClass_injective : Function.Injective (kleinWeilClass ζ hζ h2 h3 h11) := by
  intro i j h
  obtain ⟨c, hc, hcij⟩ := Quotient.exact h
  simp only [kleinWeilAutomorphism] at hcij
  have hT : weilRepresentation ζ hζ h11 (pslElevenSL i) =
      c • weilRepresentation ζ hζ h11 (pslElevenSL j) := by
    have := congrArg (fun X => kleinRelabelMatrixInverse * X * kleinRelabelMatrix) hcij
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      kleinRelabelMatrixInverse_mul, Matrix.one_mul] at this
    simp only [Matrix.mul_assoc, kleinRelabelMatrixInverse_mul, Matrix.mul_one] at this
    exact this
  have hscalar : weilRepresentation ζ hζ h11 (pslElevenSL i * (pslElevenSL j)⁻¹) = c • 1 := by
    rw [map_mul, hT, Matrix.smul_mul, ← map_mul, mul_inv_cancel, map_one]
  have hpm := weilRepresentation_eq_smul_one ζ hζ h11 _ c hscalar
  apply eq_of_eqUpToSign_pslElevenRep
  have hinv : ((pslElevenSL j)⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) * pslElevenSL j = 1 :=
    inv_mul_cancel _
  have hcoe : ((pslElevenSL i : Matrix (Fin 2) (Fin 2) (ZMod 11))) =
      ((pslElevenSL i * (pslElevenSL j)⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 11)) :
        Matrix (Fin 2) (Fin 2) (ZMod 11)) * pslElevenRep j := by
    change _ = _ * ((pslElevenSL j) : Matrix (Fin 2) (Fin 2) (ZMod 11))
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, hinv,
      SpecialLinearGroup.coe_one, Matrix.mul_one]
  have := hpm.mul_right (pslElevenRep j)
  rw [← hcoe, Matrix.one_mul] at this
  exact this

include h2 h3 in
/-- Under Adler's bound, every linear automorphism of Klein's cubic is a non-zero multiple
of a Weil matrix in Klein's coordinates. -/
theorem exists_weil_of_kleinLinearAutomorphism (hAdler : AdlerBound K)
    (A : Matrix (Fin 5) (Fin 5) K) (hA : IsKleinLinearAutomorphism A) :
    ∃ M : SpecialLinearGroup (Fin 2) (ZMod 11), ∃ c : K, c ≠ 0 ∧
      A = c • kleinWeilAutomorphism ζ hζ h11 M := by
  haveI := hAdler.finite
  have hbij := (kleinWeilClass_injective ζ hζ h2 h3 h11).bijective_of_nat_card_le
    (by simpa using hAdler.bound)
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk _ ⟨A, hA⟩)
  obtain ⟨c, hc, hcA⟩ := Quotient.exact hi
  refine ⟨pslElevenSL i, c⁻¹, inv_ne_zero hc, ?_⟩
  change kleinWeilAutomorphism ζ hζ h11 (pslElevenSL i) = c • A at hcA
  rw [hcA, smul_smul, inv_mul_cancel₀ hc, one_smul]

include h2 h3 in
/-- Under Adler's bound, every invertible `B` with `Weil(B x) = κ Weil(x)`, `κ ≠ 0`, is a
non-zero multiple of a Weil matrix `T(M)`. -/
theorem exists_weil_of_weilCubic_automorphism (hAdler : AdlerBound K)
    (B : Matrix (Fin 5) (Fin 5) K) (hB : IsUnit B) (κ : K) (hκ : κ ≠ 0)
    (h : ∀ x, kleinWeilCubic (B *ᵥ x) = κ * kleinWeilCubic x) :
    ∃ M : SpecialLinearGroup (Fin 2) (ZMod 11), ∃ c : K, c ≠ 0 ∧
      B = c • weilRepresentation ζ hζ h11 M := by
  set A : Matrix (Fin 5) (Fin 5) K := kleinRelabelMatrix * B * kleinRelabelMatrixInverse
  have hA : IsKleinLinearAutomorphism A := by
    refine ⟨?_, κ, hκ, fun w => ?_⟩
    · have hL : IsUnit (kleinRelabelMatrix : Matrix (Fin 5) (Fin 5) K) :=
        isUnit_of_matrix_product _ _ kleinRelabelMatrix_mul_inverse
      have hLi : IsUnit (kleinRelabelMatrixInverse : Matrix (Fin 5) (Fin 5) K) :=
        isUnit_of_matrix_product _ _ kleinRelabelMatrixInverse_mul
      exact (hL.mul hB).mul hLi
    · simp only [A, ← Matrix.mulVec_mulVec, kleinCubicForm_kleinRelabelMatrix, h]
      rw [← kleinCubicForm_kleinRelabelMatrix, Matrix.mulVec_mulVec, kleinRelabelMatrix_mul_inverse,
        Matrix.one_mulVec]
  obtain ⟨M, c, hc, hAM⟩ := exists_weil_of_kleinLinearAutomorphism ζ hζ h2 h3 h11 hAdler A hA
  refine ⟨M, c, hc, ?_⟩
  have := congrArg (fun X => kleinRelabelMatrixInverse * X * kleinRelabelMatrix) hAM
  simp only [A, kleinWeilAutomorphism, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
    kleinRelabelMatrixInverse_mul, Matrix.one_mul] at this
  simp only [Matrix.mul_assoc, kleinRelabelMatrixInverse_mul, Matrix.mul_one] at this
  exact this

end Weil

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
