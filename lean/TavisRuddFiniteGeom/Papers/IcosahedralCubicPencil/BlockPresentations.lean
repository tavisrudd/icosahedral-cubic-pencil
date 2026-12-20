import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryIcosahedralCharacterData
import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.BinaryFormActions

/-!
# Equivariant blocks from model certificates

A *block* between two matrix representations of dimensions `ι` and `κ` is a family
`M : Fin 5 → Matrix ι κ K`, read as the matrix `blockForm M x = ∑ₖ xₖ Mₖ` of linear forms in
the coordinates `x` of a binary quartic.  For a group element acting by `A` on the first
factor, by `B` on the second and by `Q` on quartic coordinates, the block is *fixed* when
`Aᵀ · blockForm M x · B = blockForm M (Q x)` for every `x`.  In the applications
`A = σ_A⁻¹ Ã`, `B = σ_B⁻¹ B̃`, `Q = τ⁻¹ Q̃` with `Ã, B̃, Q̃` matrices over a ring `R` (the
model of `ℤ[ζ₅]`) read in the field `K` through a ring homomorphism `f : R →+* K`.

Clearing the scalars, fixedness is the linear system whose coefficient of the unknown
`v = (k, a', b')` in the equation `e = (m, a, b)` is `blockEquationCoeff`:
`τ Ã_{a'a} B̃_{b'b} [k = m] - σ_A σ_B Q̃_{km} [(a', b') = (a, b)]`
(`blockEquation_sum`).

* `blockEntry_eq_zero`: if the system of one element is diagonal, an unknown whose diagonal
  coefficient does not vanish in `K` is zero.
* `block_eq_combination`: let `pos : Fin w → Fin 5 × ι × κ` be injective, covering every
  unknown whose diagonal coefficient for a first element `S` vanishes in `K`.  If
  `Y E = D · 1 - n ℓ` for the coefficient matrix `E` of a second element `T` restricted to
  the columns `pos` and to a list `rows` of its equations, with `f D ≠ 0`, then every block fixed by `S` and `T` is a combination
  `∑ⱼ cⱼ f(blockBasis pos n j)` of the tensors whose entries at `pos u` are the columns of
  `n` and which vanish off `pos`.

The certificates themselves are finite identities over `R`, checked by kernel reduction
in the generated modules that use this one.
-/

namespace TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil

open Matrix Finset

section Generic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The matrix `∑ₖ xₖ Mₖ` of linear forms of a block, at the quartic coordinates `x`. -/
def blockForm {S : Type*} [Semiring S] (M : Fin 5 → Matrix ι κ S) (x : Fin 5 → S) :
    Matrix ι κ S :=
  ∑ k, x k • M k

/-- The coefficient of the unknown `v = (k, a', b')` in the equation `e = (m, a, b)` of
`τ Ãᵀ M(x) B̃ - σ M(Q̃ x) = 0`. -/
def blockEquationCoeff {R : Type*} [CommRing R] (τ σ : R) (A : Matrix ι ι R)
    (B : Matrix κ κ R) (Q : Matrix (Fin 5) (Fin 5) R) (e v : Fin 5 × ι × κ) : R :=
  (if v.1 = e.1 then τ * (A v.2.1 e.2.1 * B v.2.2 e.2.2) else 0) -
    (if v.2 = e.2 then σ * Q v.1 e.1 else 0)

/-- The tensor whose entry at `pos u` is `n u j` and which vanishes off `pos`. -/
def blockBasis {R : Type*} [CommRing R] {w t : ℕ} (pos : Fin w → Fin 5 × ι × κ)
    (n : Matrix (Fin w) (Fin t) R) (j : Fin t) (v : Fin 5 × ι × κ) : R :=
  ∑ u, if pos u = v then n u j else 0

/-- Diagonal matrices give a diagonal system: the coefficient of `v` in the equation
`e ≠ v` vanishes. -/
theorem blockEquationCoeff_eq_zero_of_diagonal {R : Type*} [CommRing R] (τ σ : R)
    (A : Matrix ι ι R) (B : Matrix κ κ R) (Q : Matrix (Fin 5) (Fin 5) R)
    (hA' : A = Matrix.diagonal fun i => A i i) (hB' : B = Matrix.diagonal fun i => B i i)
    (hQ' : Q = Matrix.diagonal fun i => Q i i) (e v : Fin 5 × ι × κ) (hev : e ≠ v) :
    blockEquationCoeff τ σ A B Q e v = 0 := by
  have hA : ∀ i j, i ≠ j → A i j = 0 := fun i j h => by
    rw [hA', Matrix.diagonal_apply_ne _ h]
  have hB : ∀ i j, i ≠ j → B i j = 0 := fun i j h => by
    rw [hB', Matrix.diagonal_apply_ne _ h]
  have hQ : ∀ i j, i ≠ j → Q i j = 0 := fun i j h => by
    rw [hQ', Matrix.diagonal_apply_ne _ h]
  obtain ⟨m, a, b⟩ := e
  obtain ⟨k, a', b'⟩ := v
  simp only [blockEquationCoeff]
  by_cases hk : k = m
  · subst hk
    have hab : a' ≠ a ∨ b' ≠ b := by
      by_contra h
      push_neg at h
      exact hev (by rw [h.1, h.2])
    rw [if_pos rfl, if_neg (fun h => hev (by rw [h])) ]
    rcases hab with h | h
    · rw [hA _ _ h, zero_mul, mul_zero, sub_zero]
    · rw [hB _ _ h, mul_zero, mul_zero, sub_zero]
  · rw [if_neg hk]
    by_cases h2 : (a', b') = (a, b)
    · rw [if_pos h2, hQ _ _ hk, mul_zero, sub_zero]
    · rw [if_neg h2, sub_zero]

variable {R : Type*} [CommRing R] {K : Type*} [Field K] (f : R →+* K)

/-- At the coordinate vector `eₘ` the matrix of linear forms is `Mₘ`. -/
theorem blockForm_single (M : Fin 5 → Matrix ι κ K) (m : Fin 5) :
    blockForm M (Pi.single m 1) = M m := by
  simp [blockForm, Pi.single_apply, ite_smul]

/-- Fixedness of a block, with the scalars cleared, is the linear system of
`blockEquationCoeff`. -/
theorem blockEquation_sum (τ σA σB : R) (A : Matrix ι ι R) (B : Matrix κ κ R)
    (Q : Matrix (Fin 5) (Fin 5) R) (hτ : f τ ≠ 0) (hA : f σA ≠ 0) (hB : f σB ≠ 0)
    (M : Fin 5 → Matrix ι κ K)
    (hfix : ∀ x, ((f σA)⁻¹ • A.map f)ᵀ * blockForm M x * ((f σB)⁻¹ • B.map f) =
      blockForm M (((f τ)⁻¹ • Q.map f) *ᵥ x))
    (e : Fin 5 × ι × κ) :
    ∑ v : Fin 5 × ι × κ, f (blockEquationCoeff τ (σA * σB) A B Q e v) * M v.1 v.2.1 v.2.2 = 0 := by
  obtain ⟨m, a, b⟩ := e
  have h := congrFun (congrFun (hfix (Pi.single m 1)) a) b
  rw [blockForm_single] at h
  simp only [blockForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, mulVec,
    dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  simp only [blockEquationCoeff, map_sub, map_mul, apply_ite f, map_zero, sub_mul, ite_mul,
    zero_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type, Prod.mk.injEq]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ite_and]
  rw [sub_eq_zero]
  calc ∑ x, ∑ y, f τ * (f (A x a) * f (B y b)) * M m x y
      = f τ * (f σA * f σB) *
          ∑ j, (∑ j₁, (f σA)⁻¹ * f (A j₁ a) * M m j₁ j) * ((f σB)⁻¹ * f (B j b)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp
    _ = f τ * (f σA * f σB) * ∑ x, (f τ)⁻¹ * f (Q x m) * M x a b := by rw [h]
    _ = ∑ x, f σA * f σB * f (Q x m) * M x a b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp

/-- An unknown whose equation is diagonal, with a coefficient non-zero in `K`, vanishes. -/
theorem blockEntry_eq_zero (τ σA σB : R) (A : Matrix ι ι R) (B : Matrix κ κ R)
    (Q : Matrix (Fin 5) (Fin 5) R) (hτ : f τ ≠ 0) (hA : f σA ≠ 0) (hB : f σB ≠ 0)
    (M : Fin 5 → Matrix ι κ K)
    (hfix : ∀ x, ((f σA)⁻¹ • A.map f)ᵀ * blockForm M x * ((f σB)⁻¹ • B.map f) =
      blockForm M (((f τ)⁻¹ • Q.map f) *ᵥ x))
    (hdiag : ∀ e v, e ≠ v → blockEquationCoeff τ (σA * σB) A B Q e v = 0)
    (v : Fin 5 × ι × κ) (hv : f (blockEquationCoeff τ (σA * σB) A B Q v v) ≠ 0) :
    M v.1 v.2.1 v.2.2 = 0 := by
  have h := blockEquation_sum f τ σA σB A B Q hτ hA hB M hfix v
  rw [Finset.sum_eq_single v (fun u _ hu => by rw [hdiag v u (Ne.symm hu), map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ v) h)] at h
  exact (mul_eq_zero.1 h).resolve_left hv

/-- **Blocks from certificates.**  Let `S` and `T` be two elements given by model data,
`pos` an injective list of the unknowns not killed by the diagonal system of `S`, and
`Y E = D · 1 - n ℓ` with `E` the system of `T` on the columns `pos` and the equations `rows`.  Then a block fixed by
`S` and `T` is a combination of the tensors `blockBasis pos n j` read in `K`. -/
theorem block_eq_combination {w t r : ℕ}
    (τ σA σB : R) (AS : Matrix ι ι R) (BS : Matrix κ κ R) (QS : Matrix (Fin 5) (Fin 5) R)
    (AT : Matrix ι ι R) (BT : Matrix κ κ R) (QT : Matrix (Fin 5) (Fin 5) R)
    (hτ : f τ ≠ 0) (hA : f σA ≠ 0) (hB : f σB ≠ 0)
    (pos : Fin w → Fin 5 × ι × κ) (rows : Fin r → Fin 5 × ι × κ) (Y : Matrix (Fin w) (Fin r) R)
    (n : Matrix (Fin w) (Fin t) R) (ℓ : Matrix (Fin t) (Fin w) R) (D : R) (hD : f D ≠ 0)
    (hdiag : ∀ e v, e ≠ v → blockEquationCoeff τ (σA * σB) AS BS QS e v = 0)
    (hcover : ∀ v, (∃ u, pos u = v) ∨ f (blockEquationCoeff τ (σA * σB) AS BS QS v v) ≠ 0)
    (hinj : Function.Injective pos)
    (hcert : Y * Matrix.of (fun i u => blockEquationCoeff τ (σA * σB) AT BT QT (rows i) (pos u)) =
      D • (1 : Matrix (Fin w) (Fin w) R) - n * ℓ)
    (M : Fin 5 → Matrix ι κ K)
    (hS : ∀ x, ((f σA)⁻¹ • AS.map f)ᵀ * blockForm M x * ((f σB)⁻¹ • BS.map f) =
      blockForm M (((f τ)⁻¹ • QS.map f) *ᵥ x))
    (hT : ∀ x, ((f σA)⁻¹ • AT.map f)ᵀ * blockForm M x * ((f σB)⁻¹ • BT.map f) =
      blockForm M (((f τ)⁻¹ • QT.map f) *ᵥ x)) :
    ∃ c : Fin t → K, ∀ k a b, M k a b = ∑ j, c j * f (blockBasis pos n j (k, a, b)) := by
  classical
  -- entries off `pos` vanish
  have hoff : ∀ v, (¬ ∃ u, pos u = v) → M v.1 v.2.1 v.2.2 = 0 := fun v hv =>
    blockEntry_eq_zero f τ σA σB AS BS QS hτ hA hB M hS hdiag v ((hcover v).resolve_left hv)
  set wv : Fin w → K := fun u => M (pos u).1 (pos u).2.1 (pos u).2.2 with hwv
  -- the system of `T` on the coordinates `wv`
  have hE : (Matrix.of (fun i u => blockEquationCoeff τ (σA * σB) AT BT QT (rows i) (pos u))).map f
      *ᵥ wv = 0 := by
    funext i
    set e := rows i
    have h := blockEquation_sum f τ σA σB AT BT QT hτ hA hB M hT e
    have hsub : ∑ v, f (blockEquationCoeff τ (σA * σB) AT BT QT e v) * M v.1 v.2.1 v.2.2 =
        ∑ v ∈ Finset.univ.image pos,
          f (blockEquationCoeff τ (σA * σB) AT BT QT e v) * M v.1 v.2.1 v.2.2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
      rw [hoff v fun ⟨u, hu⟩ => hv (Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩), mul_zero]
    rw [hsub, Finset.sum_image fun u _ u' _ h => hinj h] at h
    simpa [mulVec, dotProduct, hwv] using h
  have hY := congrArg (fun z => Y.map f *ᵥ z) hE
  simp only [mulVec_zero, mulVec_mulVec, ← Matrix.map_mul, hcert] at hY
  have hm : (D • (1 : Matrix (Fin w) (Fin w) R) - n * ℓ).map f =
      f D • (1 : Matrix (Fin w) (Fin w) K) - n.map f * ℓ.map f := by
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, map_sum,
      apply_ite f]
  rw [hm, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at hY
  refine ⟨fun j => (f D)⁻¹ * (ℓ.map f *ᵥ wv) j, fun k a b => ?_⟩
  by_cases hv : ∃ u, pos u = (k, a, b)
  · obtain ⟨u, hu⟩ := hv
    have hb : ∀ j, blockBasis pos n j (k, a, b) = n u j := by
      intro j
      rw [blockBasis, Finset.sum_eq_single u (fun u' _ hu' => ite_eq_right_iff.2 fun (h : pos u' = (k, a, b)) =>
        absurd (hinj (h.trans hu.symm)) hu') (fun h => absurd (Finset.mem_univ u) h), if_pos hu]
    have hu' := congrFun hY u
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply] at hu'
    simp only [hb]
    have hMk : M k a b = wv u := by simp [hwv, hu]
    rw [hMk]
    have : wv u = (f D)⁻¹ * ∑ x, f (n u x) * ∑ y, f (ℓ x y) * wv y := by
      rw [← hu', inv_mul_cancel_left₀ hD]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mulVec, dotProduct, Matrix.map_apply]
    ring
  · rw [hoff (k, a, b) hv]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have : blockBasis pos n j (k, a, b) = 0 :=
      Finset.sum_eq_zero fun u _ => ite_eq_right_iff.2 fun h => absurd ⟨u, h⟩ hv
    rw [this, map_zero, mul_zero]

end Generic

end TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil
