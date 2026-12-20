import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.WeilElevenGroupCertificate
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The listed representatives of `PSL₂(F₁₁)` as matrices over `F₁₁`

The generated module `WeilElevenGroupCertificate` checks, by kernel reduction, facts
about stored matrices `NatMatrix` (natural-number entries `0, …, 10`, arithmetic reduced
modulo `11`).  This module transports them to `Matrix (Fin 2) (Fin 2) (ZMod 11)` through
`NatMatrix.toMatrix`, which respects products, negatives, adjugates and powers and is
injective on reduced entries.

* `pslElevenRep_spec`: every representative `A_i` has determinant `1`;
  `A_{weilNext h i} = ± A_i h` for the generators `u`, `w`; the identity index; the
  representative of each class `{A, -A}` has the smaller key and the keys increase
  strictly; the breadth-first tree of the generator steps.
* `pslEleven_involution_conjugate`, `pslEleven_pair_conjugate`: the classification
  tables, for matrices.  `EqUpToSign A B` means `A = ± B`, equality in `PSL₂(F₁₁)`.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

/-- The key `1331 a + 121 b + 11 c + d` of a matrix over `F₁₁` (entries read in
`0, …, 10`). -/
def pslElevenKey (A : Matrix (Fin 2) (Fin 2) (ZMod 11)) : ℕ :=
  (A 0 0).val * 1331 + (A 0 1).val * 121 + (A 1 0).val * 11 + (A 1 1).val

/-- Equality in `PSL₂(F₁₁)` of two matrices of `SL₂(F₁₁)`: `A = ± B`. -/
def EqUpToSign (A B : Matrix (Fin 2) (Fin 2) (ZMod 11)) : Prop :=
  A = B ∨ A = -B

/-- The adjugate `[[d, -b], [-c, a]]` of `[[a, b], [c, d]]`, the inverse in `SL₂`. -/
def adjugateTwo (A : Matrix (Fin 2) (Fin 2) (ZMod 11)) : Matrix (Fin 2) (Fin 2) (ZMod 11) :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

namespace NatMatrix

/-- All four stored entries are at most `10`. -/
def Reduced (x : NatMatrix) : Prop :=
  x.1 < 11 ∧ x.2.1 < 11 ∧ x.2.2.1 < 11 ∧ x.2.2.2 < 11

private theorem natCast_sub_mod (n : ℕ) : ((11 - n % 11 : ℕ) : ZMod 11) = -(n : ZMod 11) := by
  rw [Nat.cast_sub (Nat.mod_lt n (by norm_num)).le, ZMod.natCast_mod]
  rw [ZMod.natCast_self, zero_sub]

private theorem toMatrix_mul (x y : NatMatrix) : (x.mul y).toMatrix = x.toMatrix * y.toMatrix := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [toMatrix, mul, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod]

private theorem toMatrix_neg (x : NatMatrix) : x.neg.toMatrix = -x.toMatrix := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp [toMatrix, neg, natCast_sub_mod]

private theorem toMatrix_adj (x : NatMatrix) : x.adj.toMatrix = adjugateTwo x.toMatrix := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp [toMatrix, adj, adjugateTwo, natCast_sub_mod, ZMod.natCast_mod]

private theorem toMatrix_one : toMatrix (1, 0, 0, 1) = 1 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp [toMatrix, Matrix.one_apply]

private theorem toMatrix_pow (x : NatMatrix) (n : ℕ) : (x.pow n).toMatrix = x.toMatrix ^ n := by
  induction n with
  | zero => exact toMatrix_one
  | succ n ih => rw [NatMatrix.pow, toMatrix_mul, ih, pow_succ]

private theorem reduced_mul (x y : NatMatrix) : (x.mul y).Reduced :=
  ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
    Nat.mod_lt _ (by norm_num)⟩

private theorem reduced_neg (x : NatMatrix) : x.neg.Reduced :=
  ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
    Nat.mod_lt _ (by norm_num)⟩

private theorem reduced_pow (x : NatMatrix) (n : ℕ) : (x.pow n).Reduced := by
  cases n with
  | zero => simp [NatMatrix.pow, Reduced]
  | succ n => exact reduced_mul _ _

private theorem eq_of_natCast_eq {a b : ℕ} (ha : a < 11) (hb : b < 11) (h : (a : ZMod 11) = b) :
    a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b 11).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

private theorem toMatrix_injective {x y : NatMatrix} (hx : x.Reduced) (hy : y.Reduced)
    (h : x.toMatrix = y.toMatrix) : x = y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [toMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at h00 h01 h10 h11
  exact Prod.ext (eq_of_natCast_eq hx.1 hy.1 h00)
    (Prod.ext (eq_of_natCast_eq hx.2.1 hy.2.1 h01)
      (Prod.ext (eq_of_natCast_eq hx.2.2.1 hy.2.2.1 h10)
        (eq_of_natCast_eq hx.2.2.2 hy.2.2.2 h11)))

private theorem eqUpToSign_toMatrix {x y : NatMatrix} (h : x.EqUpToSign y) :
    TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.EqUpToSign x.toMatrix y.toMatrix := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, toMatrix_neg])

private theorem eqUpToSign_of_toMatrix {x y : NatMatrix} (hx : x.Reduced) (hy : y.Reduced)
    (h : TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.EqUpToSign x.toMatrix y.toMatrix) : x.EqUpToSign y := by
  rcases h with h | h
  · exact Or.inl (toMatrix_injective hx hy h)
  · exact Or.inr (toMatrix_injective hx (reduced_neg y) (by rw [h, toMatrix_neg]))

private theorem key_toMatrix {x : NatMatrix} (hx : x.Reduced) : pslElevenKey x.toMatrix = x.key := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨ha, hb, hc, hd⟩ := hx
  simp [pslElevenKey, key, toMatrix, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]

private theorem reduced_one : Reduced (1, 0, 0, 1) :=
  by simp [Reduced]

end NatMatrix

/-- The facts about the representatives, for matrices over `F₁₁`. -/
theorem pslElevenRep_spec :
    (∀ i, (pslElevenRep i).det = 1) ∧
      (∀ h i, EqUpToSign (pslElevenRep (weilNext h i)) (pslElevenRep i * pslElevenGenerator h)) ∧
      pslElevenRep pslElevenIdentity = 1 ∧
      (∀ i : Fin 660, pslElevenKey (pslElevenRep i) < pslElevenKey (-pslElevenRep i)) ∧
      (∀ i : Fin 659, pslElevenKey (pslElevenRep i.castSucc) < pslElevenKey (pslElevenRep i.succ)) ∧
      (∀ i, i ≠ pslElevenIdentity → weilDepth (weilParent i) < weilDepth i ∧
        weilNext (weilParentGenerator i) (weilParent i) = i) := by
  obtain ⟨hred, hdet, hnext, hid, hneg, hsucc, htree⟩ := pslElevenRepNat_spec
  refine ⟨fun i => ?_, fun h i => ?_, ?_, fun i => ?_, fun i => ?_, htree⟩
  · have h := (ZMod.natCast_eq_natCast_iff' _ _ 11).2 (hdet i)
    push_cast at h
    rw [pslElevenRep, NatMatrix.toMatrix, Matrix.det_fin_two_of]
    linear_combination h
  · rw [pslElevenRep, pslElevenRep, pslElevenGenerator, ← NatMatrix.toMatrix_mul]
    exact NatMatrix.eqUpToSign_toMatrix (hnext h i)
  · rw [pslElevenRep, hid, NatMatrix.toMatrix_one]
  · rw [pslElevenRep, ← NatMatrix.toMatrix_neg, NatMatrix.key_toMatrix (hred i),
      NatMatrix.key_toMatrix (NatMatrix.reduced_neg _)]
    exact hneg i
  · rw [pslElevenRep, pslElevenRep, NatMatrix.key_toMatrix (hred _), NatMatrix.key_toMatrix (hred _)]
    exact hsucc i

/-- Every involution of `PSL₂(F₁₁)` is conjugate to `x₀` by the listed element. -/
theorem pslEleven_involution_conjugate (i : Fin 660)
    (h2 : EqUpToSign (pslElevenRep i * pslElevenRep i) 1)
    (h1 : ¬ EqUpToSign (pslElevenRep i) 1) :
    EqUpToSign (pslElevenRep (pslElevenInvolutionConjugator i) * pslElevenRep i *
      adjugateTwo (pslElevenRep (pslElevenInvolutionConjugator i)))
      (pslElevenRep pslElevenFixedInvolution) := by
  have h2' : NatMatrix.EqUpToSign ((pslElevenRepNat i).mul (pslElevenRepNat i)) (1, 0, 0, 1) :=
    NatMatrix.eqUpToSign_of_toMatrix (NatMatrix.reduced_mul _ _) NatMatrix.reduced_one
      (by rw [NatMatrix.toMatrix_mul, NatMatrix.toMatrix_one]; exact h2)
  have h1' : ¬ NatMatrix.EqUpToSign (pslElevenRepNat i) (1, 0, 0, 1) := fun h =>
    h1 (by have := NatMatrix.eqUpToSign_toMatrix h; rwa [NatMatrix.toMatrix_one] at this)
  have := NatMatrix.eqUpToSign_toMatrix (pslElevenNat_involution_conjugate i h2' h1')
  rwa [NatMatrix.toMatrix_mul, NatMatrix.toMatrix_mul, NatMatrix.toMatrix_adj] at this

/-- For every `y` of order three with `x₀ y` of order five in `PSL₂(F₁₁)`, the listed
element conjugates `(x₀, y)` to the listed reference pair. -/
theorem pslEleven_pair_conjugate (j : Fin 660)
    (h3 : EqUpToSign (pslElevenRep j ^ 3) 1) (h1 : ¬ EqUpToSign (pslElevenRep j) 1)
    (h5 : EqUpToSign ((pslElevenRep pslElevenFixedInvolution * pslElevenRep j) ^ 5) 1) :
    EqUpToSign (pslElevenRep (pslElevenPairConjugator j) * pslElevenRep pslElevenFixedInvolution *
        adjugateTwo (pslElevenRep (pslElevenPairConjugator j)))
        (pslElevenRep (weilReferenceFirst (pslElevenPairReference j))) ∧
      EqUpToSign (pslElevenRep (pslElevenPairConjugator j) * pslElevenRep j *
        adjugateTwo (pslElevenRep (pslElevenPairConjugator j)))
        (pslElevenRep (weilReferenceSecond (pslElevenPairReference j))) := by
  have h3' : NatMatrix.EqUpToSign ((pslElevenRepNat j).pow 3) (1, 0, 0, 1) :=
    NatMatrix.eqUpToSign_of_toMatrix (NatMatrix.reduced_pow _ _) NatMatrix.reduced_one
      (by rw [NatMatrix.toMatrix_pow, NatMatrix.toMatrix_one]; exact h3)
  have h1' : ¬ NatMatrix.EqUpToSign (pslElevenRepNat j) (1, 0, 0, 1) := fun h =>
    h1 (by have := NatMatrix.eqUpToSign_toMatrix h; rwa [NatMatrix.toMatrix_one] at this)
  have h5' : NatMatrix.EqUpToSign (((pslElevenRepNat pslElevenFixedInvolution).mul
      (pslElevenRepNat j)).pow 5) (1, 0, 0, 1) :=
    NatMatrix.eqUpToSign_of_toMatrix (NatMatrix.reduced_pow _ _) NatMatrix.reduced_one
      (by rw [NatMatrix.toMatrix_pow, NatMatrix.toMatrix_mul, NatMatrix.toMatrix_one]; exact h5)
  obtain ⟨hA, hB⟩ := pslElevenNat_pair_conjugate j h3' h1' h5'
  have hA' := NatMatrix.eqUpToSign_toMatrix hA
  have hB' := NatMatrix.eqUpToSign_toMatrix hB
  rw [NatMatrix.toMatrix_mul, NatMatrix.toMatrix_mul, NatMatrix.toMatrix_adj] at hA' hB'
  exact ⟨hA', hB'⟩

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
