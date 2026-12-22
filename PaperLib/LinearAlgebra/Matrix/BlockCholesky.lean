module

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.LinearAlgebra.Matrix.BlockBorder

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Block Cholesky Factorization, Block `PosDef` Characterization, and Schur Complement Inverses

Block-triangular Cholesky factorization of $2 \times 2$ positive-definite real matrices on
`Fin m ⊕ Fin n` and `Fin (m + n)`, connecting positive-diagonal lower-triangular algebra,
`TauCeti.cholesky`, `Matrix.fromBlocks` Schur-complement positivity, block matrix inversion,
and `Matrix.blockBorder` bordering updates:

1. **Positive-diagonal lower-triangular inverse API & `TauCeti.cholesky` bridge**:
   reusing `Matrix.IsPosDiagLowerTriangular` and its core theory from
   `PaperLib.Analysis.Matrix.MinimalCholesky`, we establish right/left inverse identities
   (`Matrix.IsPosDiagLowerTriangular.mul_inv`, `Matrix.IsPosDiagLowerTriangular.inv_mul`), the
   Gram-inverse factorization `Matrix.IsPosDiagLowerTriangular.transpose_inv_mul_inv`, positivity
   of `L * Lᵀ`, order-isomorphic reindexing invariance, and the `TauCeti.cholesky` bridge
   (`TauCeti.PosDiagLowerTriangular.isPosDiagLowerTriangular`, `TauCeti.cholesky_congr`,
   `Matrix.PosDef.eq_cholesky_of_isPosDiagLowerTriangular`, `Matrix.PosDef.cholesky_mul_transpose`,
   `Matrix.PosDef.cholesky_inv_mul_transpose_inv`).
2. **General `fromBlocks` positive-definiteness characterization**:
   sharp Schur-complement characterizations `Matrix.PosDef.posDef_fromBlocks_iff₁₁`,
   `Matrix.PosDef.posDef_fromBlocks_iff₂₂`, `Matrix.posDef_fromBlocks_iff`,
   `Matrix.posDef_fromBlocks_iff₂₂`, block-diagonal `Matrix.posDef_fromBlocks_zero_iff` over
   arbitrary star rings, and Schur-complement positivity `Matrix.PosDef.schurComplement_toBlocks₁₁`
   and `Matrix.PosDef.schurComplement_toBlocks₂₂`.
3. **Lower-triangular block matrices & `finSumFinEquiv` order transport**:
   block characterizations on `m ⊕ n` and `m ⊕ₗ n`, strict monotonicity and order isomorphism
   `Matrix.finSumFinOrderIso : Fin m ⊕ₗ Fin n ≃o Fin (m + n)`, and preservation of
   `IsPosDiagLowerTriangular` along `finSumFinEquiv`.
4. **Block Cholesky factorization (`Matrix.blockCholesky`) & Schur-complement inverses**:
   explicit $2 \times 2$ block Cholesky factorization `Matrix.blockCholesky`, triangularity,
   reconstruction `L * Lᵀ = S`, block inverse formulas `Matrix.blockCholesky_inv` and
   `Matrix.blockCholesky_inv_eq`, whitening `L⁻¹ * S * (L⁻¹)ᵀ = 1`, Schur-complement Cholesky
   factorization `Matrix.schurComplement_eq_blockCholesky_botRight`, and block inverse equality
   `Matrix.fromBlocks_inv_mul_fromBlocks_eq_schurComplement`.
5. **`TauCeti.cholesky` transport on `Fin (m + n)` & `Matrix.blockBorder` specialization**:
   identification `Matrix.cholesky_reindex_finSumFinEquiv` and exact leading/trailing/off-diagonal
   submatrix formulas `Matrix.cholesky_submatrix_castAdd`, `Matrix.cholesky_submatrix_natAdd_schur`,
   `Matrix.cholesky_submatrix_natAdd_castAdd`, `Matrix.cholesky_submatrix_castAdd_natAdd`, plus
   the bordered Cholesky factor and inverse `Matrix.cholesky_blockBorder`,
   `Matrix.cholesky_blockBorder_inv`, `Matrix.cholesky_blockBorder_mul_inv`, and
   `Matrix.inv_blockBorder_eq_cholesky_transpose_inv_mul_inv`.
6. **Non-vacuity and sharpness witnesses**:
   explicit `Fin 1 ⊕ Fin 1` / `Fin 2` witnesses over `ℝ` computing `blockCholesky`,
   `TauCeti.cholesky` agreement, Schur complement, inverse, and failure of `PosDef` when the
   Schur complement is nonpositive.

## Main declarations

* `Matrix.IsPosDiagLowerTriangular.mul_inv`, `Matrix.IsPosDiagLowerTriangular.inv_mul`,
  `Matrix.IsPosDiagLowerTriangular.transpose_inv_mul_inv`,
  `Matrix.IsPosDiagLowerTriangular.posDef_mul_transpose`,
  `Matrix.IsPosDiagLowerTriangular.reindex`, `Matrix.isPosDiagLowerTriangular_reindex_iff`.
* `TauCeti.PosDiagLowerTriangular.isPosDiagLowerTriangular`, `TauCeti.cholesky_congr`,
  `Matrix.PosDef.cholesky_isPosDiagLowerTriangular`,
  `Matrix.PosDef.eq_cholesky_of_isPosDiagLowerTriangular`, `Matrix.PosDef.cholesky_mul_transpose`,
  `Matrix.PosDef.cholesky_inv_mul_transpose_inv`.
* `Matrix.PosDef.posDef_fromBlocks_iff₁₁`, `Matrix.PosDef.posDef_fromBlocks_iff₂₂`,
  `Matrix.posDef_fromBlocks_iff`, `Matrix.posDef_fromBlocks_iff₂₂`,
  `Matrix.posDef_fromBlocks_zero_iff`, `Matrix.PosDef.schurComplement_toBlocks₁₁`,
  `Matrix.PosDef.schurComplement_toBlocks₂₂`.
* `Matrix.isLowerTriangular_fromBlocks_iff`,
  `Matrix.isPosDiagLowerTriangular_fromBlocks_zero₁₂_iff`,
  `Matrix.fromBlocks_zero₁₂_isPosDiagLowerTriangular`,
  `Matrix.isLowerTriangular_reindex_toLex_fromBlocks_iff`,
  `Matrix.isPosDiagLowerTriangular_reindex_toLex_fromBlocks_zero₁₂_iff`,
  `Matrix.reindex_toLex_fromBlocks_zero₁₂_isPosDiagLowerTriangular`,
  `Matrix.finSumFinEquiv_strictMono_inl`, `Matrix.finSumFinEquiv_strictMono_inr`,
  `Matrix.finSumFinEquiv_lt_of_inl_inr`, `Matrix.finSumFinOrderIso`,
  `Matrix.isPosDiagLowerTriangular_reindex_finSumFinEquiv_fromBlocks_iff`,
  `Matrix.reindex_finSumFinEquiv_fromBlocks_isPosDiagLowerTriangular`.
* `Matrix.blockCholesky`, `Matrix.blockCholesky_def`, `Matrix.blockCholesky_eq_fromBlocks`,
  `Matrix.toBlocks₁₁_blockCholesky`, `Matrix.toBlocks₁₂_blockCholesky`,
  `Matrix.toBlocks₂₁_blockCholesky`, `Matrix.toBlocks₂₂_blockCholesky`,
  `Matrix.blockCholesky_isPosDiagLowerTriangular`,
  `Matrix.blockCholesky_reindex_toLex_isPosDiagLowerTriangular`,
  `Matrix.blockCholesky_reindex_finSumFinEquiv_isPosDiagLowerTriangular`,
  `Matrix.blockCholesky_mul_transpose`, `Matrix.isUnit_blockCholesky`,
  `Matrix.blockCholesky_inv`, `Matrix.blockCholesky_inv_eq`,
  `Matrix.blockCholesky_inv_mul_transpose`, `Matrix.blockCholesky_inv_mul_block`,
  `Matrix.schurComplement_eq_blockCholesky_botRight`,
  `Matrix.toBlocks₂₂_inv_eq_inv_schurComplement`,
  `Matrix.fromBlocks_inv_mul_fromBlocks_eq_schurComplement`.
* `Matrix.cholesky_reindex_finSumFinEquiv`, `Matrix.cholesky_submatrix_castAdd`,
  `Matrix.cholesky_submatrix_natAdd_schur`, `Matrix.cholesky_submatrix_natAdd_castAdd`,
  `Matrix.cholesky_submatrix_castAdd_natAdd`, `Matrix.cholesky_blockBorder`,
  `Matrix.cholesky_blockBorder_inv`, `Matrix.cholesky_blockBorder_mul_inv`,
  `Matrix.inv_blockBorder_eq_cholesky_transpose_inv_mul_inv`.
* `Matrix.blockCholesky_fin_two_witness`,
  `Matrix.not_posDef_fromBlocks_of_schurComplement_nonpos_witness`.

## References

* Akil Narayan, Liang Yan, Tao Zhou, *Optimal design for kernel interpolation: applications to
  uncertainty quantification*, arXiv:2104.06291 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Positive-Diagonal Lower-Triangular Inverse API & `TauCeti.cholesky` Bridge -/

section PosDiagInverseAPI

variable {ι R : Type*}

section OrderIsoTransport

variable {κ : Type*} [Preorder ι] [Preorder κ] [Zero R] [LT R]

/-- Reindexing rows and columns of a positive-diagonal lower-triangular matrix by an order
isomorphism preserves `IsPosDiagLowerTriangular`. -/
theorem IsPosDiagLowerTriangular.reindex {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) (e : ι ≃o κ) :
    (L.reindex e.toEquiv e.toEquiv).IsPosDiagLowerTriangular := by
  rw [reindex_apply]
  exact hL.submatrix e.symm.strictMono

/-- Reindexing by an order isomorphism preserves and reflects `IsPosDiagLowerTriangular`. -/
theorem isPosDiagLowerTriangular_reindex_iff {L : Matrix ι ι R} (e : ι ≃o κ) :
    (L.reindex e.toEquiv e.toEquiv).IsPosDiagLowerTriangular ↔ L.IsPosDiagLowerTriangular := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e⟩
  have hback : L = (L.reindex e.toEquiv e.toEquiv).reindex e.symm.toEquiv e.symm.toEquiv := by
    ext i j
    simp
  rw [hback]
  exact h.reindex e.symm

/-- Submatrix restriction along an order isomorphism preserves and reflects
`IsPosDiagLowerTriangular`. -/
@[simp]
theorem isPosDiagLowerTriangular_submatrix_orderIso_iff {L : Matrix ι ι R} (e : κ ≃o ι) :
    (L.submatrix e e).IsPosDiagLowerTriangular ↔ L.IsPosDiagLowerTriangular :=
  isPosDiagLowerTriangular_reindex_iff e.symm

end OrderIsoTransport

section FieldInv

variable [Fintype ι] [LinearOrder ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Right-inverse identity `L * L⁻¹ = 1` for a positive-diagonal lower-triangular matrix. -/
theorem IsPosDiagLowerTriangular.mul_inv {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) :
    L * L⁻¹ = 1 :=
  mul_nonsing_inv L hL.isUnit_det

/-- Left-inverse identity `L⁻¹ * L = 1` for a positive-diagonal lower-triangular matrix. -/
theorem IsPosDiagLowerTriangular.inv_mul {L : Matrix ι ι R} (hL : L.IsPosDiagLowerTriangular) :
    L⁻¹ * L = 1 :=
  nonsing_inv_mul L hL.isUnit_det

/-- Inverse of the Gram matrix `L * Lᵀ` for a positive-diagonal lower-triangular matrix:
`(L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹`. -/
theorem IsPosDiagLowerTriangular.transpose_inv_mul_inv {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) : (L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
  have hLT : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, hL.inv_mul, transpose_one]
  refine inv_eq_right_inv ?_
  calc
    (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹) = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hLT, Matrix.mul_one, hL.mul_inv]

end FieldInv

section PosDefGram

/-- The Gram matrix `L * Lᵀ` of a positive-diagonal lower-triangular matrix over a star-ordered
field with trivial star is positive definite. -/
theorem IsPosDiagLowerTriangular.posDef_mul_transpose [Fintype ι] [LinearOrder ι] [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [TrivialStar R] {L : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) : (L * Lᵀ).PosDef := by
  have hdet : IsUnit L.det := by
    rw [det_of_isLowerTriangular L hL.isLowerTriangular, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hL.diag_pos i).ne'
  have hunit : IsUnit L := (isUnit_iff_isUnit_det L).mpr hdet
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.mul_conjTranspose_self L (vecMul_injective_of_isUnit hunit)

end PosDefGram

end PosDiagInverseAPI

end Matrix

namespace TauCeti

/-- Dot-notation bridge: every `TauCeti.PosDiagLowerTriangular p` matrix satisfies
`Matrix.IsPosDiagLowerTriangular`. -/
theorem PosDiagLowerTriangular.isPosDiagLowerTriangular {p : ℕ}
    (L : PosDiagLowerTriangular p) : L.val.IsPosDiagLowerTriangular :=
  Matrix.isPosDiagLowerTriangular_of_tauCeti L

/-- Proof-irrelevance congruence for `TauCeti.cholesky` along equality of underlying matrices. -/
theorem cholesky_congr {p : ℕ} {A B : PosDefMatrix p}
    (hAB : (A.val : Matrix (Fin p) (Fin p) ℝ) = (B.val : Matrix (Fin p) (Fin p) ℝ)) :
    cholesky A = cholesky B := by
  cases A with
  | mk A₁ hA₂ =>
    cases B with
    | mk B₁ hB₂ =>
      have h1 : A₁ = B₁ := Subtype.ext hAB
      subst h1
      rfl

end TauCeti

namespace Matrix.PosDef

/-- The `TauCeti.cholesky` factor of a positive-definite `Fin p` real matrix satisfies
`Matrix.IsPosDiagLowerTriangular`. -/
theorem cholesky_isPosDiagLowerTriangular {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ((TauCeti.cholesky ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩,
      hS⟩).val).IsPosDiagLowerTriangular :=
  TauCeti.PosDiagLowerTriangular.isPosDiagLowerTriangular _

/-- Uniqueness of the `TauCeti.cholesky` factor: any `IsPosDiagLowerTriangular` matrix `L`
satisfying `L * Lᵀ = S` coincides with `TauCeti.cholesky` applied to `S`. -/
theorem eq_cholesky_of_isPosDiagLowerTriangular {p : ℕ} {S L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hL : L.IsPosDiagLowerTriangular) (hgram : L * Lᵀ = S) :
    L = (TauCeti.cholesky ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).val :=
  congrArg Subtype.val
    (TauCeti.eq_cholesky_of_mul_transpose_self_eq
      ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩ ⟨L, hL⟩ hgram)

/-- Cholesky reconstruction identity directly on `hS : S.PosDef`. -/
theorem cholesky_mul_transpose {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (TauCeti.cholesky ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).val *
      ((TauCeti.cholesky ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).val)ᵀ = S :=
  TauCeti.cholesky_mul_transpose ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩

/-- Inverse Cholesky factorization `S⁻¹ = (L⁻¹)ᵀ * L⁻¹` directly on `hS : S.PosDef`. -/
theorem cholesky_inv_mul_transpose_inv {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    S⁻¹ =
      ((TauCeti.cholesky ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).val⁻¹)ᵀ *
        (TauCeti.cholesky ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).val⁻¹ := by
  have hgram := hS.cholesky_mul_transpose
  conv_lhs => rw [← hgram]
  exact hS.cholesky_isPosDiagLowerTriangular.transpose_inv_mul_inv

end Matrix.PosDef

namespace Matrix

/-! ### 2. General `fromBlocks` Positive-Definiteness Characterization -/

section BlockPosDef

section RingSchur

variable {m n R : Type*} [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- **Positive-definite block Schur complement (top-left pivot)**: when `A` is positive definite
and invertible, `fromBlocks A B Bᴴ D` is positive definite if and only if the Schur complement
`D - Bᴴ * A⁻¹ * B` is positive definite. -/
theorem PosDef.posDef_fromBlocks_iff₁₁ [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m R} (B : Matrix m n R) (D : Matrix n n R) (hA : A.PosDef) [Invertible A] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  cases nonempty_fintype n
  rw [posDef_iff_dotProduct_mulVec, posDef_iff_dotProduct_mulVec,
    IsHermitian.fromBlocks₁₁ B D hA.1]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · have hne : -((A⁻¹ * B) *ᵥ y) ⊕ᵥ y ≠ 0 := by
      intro h0
      exact hy (funext fun j ↦ by simpa using congrFun h0 (Sum.inr j))
    have hpos := h hne
    rwa [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hA.1, neg_add_cancel,
      dotProduct_zero, zero_add, ← dotProduct_mulVec] at hpos
  · rw [dotProduct_mulVec, ← Sum.elim_comp_inl_inr w,
      schur_complement_eq₁₁ B D (w ∘ Sum.inl) (w ∘ Sum.inr) hA.1]
    by_cases hy : w ∘ Sum.inr = 0
    · have hx : w ∘ Sum.inl ≠ 0 := by
        intro hx0
        apply hw
        ext (i | j)
        · exact congrFun hx0 i
        · exact congrFun hy j
      have hterm : w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr) = w ∘ Sum.inl := by
        rw [hy, mulVec_zero, add_zero]
      rw [hterm, hy, star_zero, zero_vecMul, zero_dotProduct, add_zero, ← dotProduct_mulVec]
      exact hA.dotProduct_mulVec_pos hx
    · have h1 : 0 ≤ star (w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr)) ᵥ* A ⬝ᵥ
          (w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr)) := by
        rw [← dotProduct_mulVec]
        exact hA.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 < star (w ∘ Sum.inr) ᵥ* (D - Bᴴ * A⁻¹ * B) ⬝ᵥ (w ∘ Sum.inr) := by
        rw [← dotProduct_mulVec]
        exact h hy
      exact add_pos_of_nonneg_of_pos h1 h2

/-- **Positive-definite block Schur complement (bottom-right pivot)**: when `D` is positive
definite and invertible, `fromBlocks A B Bᴴ D` is positive definite if and only if
`A - B * D⁻¹ * Bᴴ` is positive definite. -/
theorem PosDef.posDef_fromBlocks_iff₂₂ [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) {D : Matrix n n R} (hD : D.PosDef) [Invertible D] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hswap : (fromBlocks D Bᴴ (Bᴴ)ᴴ A).PosDef := by
      simpa [fromBlocks_submatrix_sum_swap_sum_swap] using h.submatrix (Equiv.sumComm n m).injective
    simpa using (hD.posDef_fromBlocks_iff₁₁ Bᴴ A).mp hswap
  · have h1 : (fromBlocks D Bᴴ (Bᴴ)ᴴ A).PosDef :=
      (hD.posDef_fromBlocks_iff₁₁ Bᴴ A).mpr (by simpa using h)
    have h2 := h1.submatrix (Equiv.sumComm m n).injective
    simpa [fromBlocks_submatrix_sum_swap_sum_swap] using h2

end RingSchur

section FieldSchur

variable {m n K : Type*} [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]

/-- **Positive-definiteness of a `2 × 2` block Hermitian matrix (top-left Schur characterization)**:
over an ordered star field, `fromBlocks A B Bᴴ D` is positive definite if and only if `A` and
the Schur complement `D - Bᴴ * A⁻¹ * B` are both positive definite. -/
theorem posDef_fromBlocks_iff [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} :
    (fromBlocks A B Bᴴ D).PosDef ↔ A.PosDef ∧ (D - Bᴴ * A⁻¹ * B).PosDef := by
  constructor
  · intro h
    have hA : A.PosDef := h.submatrix Sum.inl_injective
    let _ : Invertible A := hA.isUnit.invertible
    exact ⟨hA, (hA.posDef_fromBlocks_iff₁₁ B D).mp h⟩
  · rintro ⟨hA, hS⟩
    let _ : Invertible A := hA.isUnit.invertible
    exact (hA.posDef_fromBlocks_iff₁₁ B D).mpr hS

/-- **Positive-definiteness of a `2 × 2` block Hermitian matrix (bottom-right Schur
characterization)**: over an ordered star field, `fromBlocks A B Bᴴ D` is positive definite if
and only if `D` and `A - B * D⁻¹ * Bᴴ` are both positive definite. -/
theorem posDef_fromBlocks_iff₂₂ [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} :
    (fromBlocks A B Bᴴ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᴴ).PosDef := by
  constructor
  · intro h
    have hD : D.PosDef := h.submatrix Sum.inr_injective
    let _ : Invertible D := hD.isUnit.invertible
    exact ⟨hD, (hD.posDef_fromBlocks_iff₂₂ A B).mp h⟩
  · rintro ⟨hD, hS⟩
    let _ : Invertible D := hD.isUnit.invertible
    exact (hD.posDef_fromBlocks_iff₂₂ A B).mpr hS

/-- The `(1,1)` Schur complement `S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂` of
a positive-definite block matrix `S` is positive definite. -/
theorem PosDef.schurComplement_toBlocks₁₁ [Fintype m] [Finite n] [DecidableEq m]
    {S : Matrix (m ⊕ n) (m ⊕ n) K} (hS : S.PosDef) :
    (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂).PosDef := by
  have h21 : S.toBlocks₂₁ = S.toBlocks₁₂ᴴ := by
    ext i j
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  have hblk : fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᴴ S.toBlocks₂₂ = S := by
    rw [← h21, fromBlocks_toBlocks]
  rw [h21]
  exact (posDef_fromBlocks_iff.mp (hblk.symm ▸ hS)).2

/-- The `(2,2)` Schur complement `S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁` of
a positive-definite block matrix `S` is positive definite. -/
theorem PosDef.schurComplement_toBlocks₂₂ [Finite m] [Fintype n] [DecidableEq n]
    {S : Matrix (m ⊕ n) (m ⊕ n) K} (hS : S.PosDef) :
    (S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁).PosDef := by
  have h21 : S.toBlocks₂₁ = S.toBlocks₁₂ᴴ := by
    ext i j
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  have hblk : fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᴴ S.toBlocks₂₂ = S := by
    rw [← h21, fromBlocks_toBlocks]
  rw [h21]
  exact (Matrix.posDef_fromBlocks_iff₂₂.mp (hblk.symm ▸ hS)).2

end FieldSchur

section BlockDiagonalPosDef

variable {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

omit [PartialOrder R] [AddLeftMono R] in
private lemma finsupp_sum_fromBlocks_zero {A : Matrix m m R} {D : Matrix n n R}
    (x : (m ⊕ n) →₀ R) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * fromBlocks A 0 0 D i j * xj) =
      ((x.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun i xi ↦
          (x.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun j xj ↦
            star xi * A i j * xj) +
        ((x.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun i xi ↦
          (x.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun j xj ↦
            star xi * D i j * xj) := by
  classical
  let x₁ : m →₀ R := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let x₂ : n →₀ R := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hx : x = Finsupp.mapDomain Sum.inl x₁ + Finsupp.mapDomain Sum.inr x₂ := by
    ext (i | j) <;> simp [x₁, x₂, Finsupp.mapDomain_apply, Sum.inl_injective, Sum.inr_injective]
  have hxsum : ∀ (f : (m ⊕ n) → R → R), (∀ i, f i 0 = 0) →
      (∀ i a b, f i (a + b) = f i a + f i b) →
      x.sum f = x₁.sum (fun i a ↦ f (Sum.inl i) a) + x₂.sum (fun j b ↦ f (Sum.inr j) b) := by
    intro f hf0 hfadd
    conv_lhs => rw [hx]
    rw [Finsupp.sum_add_index' hf0 hfadd, Finsupp.sum_mapDomain_index hf0 hfadd,
      Finsupp.sum_mapDomain_index hf0 hfadd]
  have houter := hxsum
    (fun i xi ↦ x.sum fun j xj ↦ star xi * fromBlocks A 0 0 D i j * xj)
    (fun i ↦ by simp)
    (fun i a b ↦ by simp only [star_add, add_mul, Finsupp.sum_add])
  rw [houter]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner := hxsum (fun j xj ↦ star (x₁ i) * fromBlocks A 0 0 D (Sum.inl i) j * xj)
      (fun j ↦ by simp) (fun j a b ↦ by simp only [mul_add])
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, zero_mul,
      Finsupp.sum, Finset.sum_const_zero, add_zero] at hinner
    exact hinner
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner := hxsum (fun j xj ↦ star (x₂ i) * fromBlocks A 0 0 D (Sum.inr i) j * xj)
      (fun j ↦ by simp) (fun j a b ↦ by simp only [mul_add])
    simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul,
      Finsupp.sum, Finset.sum_const_zero, zero_add] at hinner
    exact hinner

/-- **Positive-definiteness of a block-diagonal matrix**: over an arbitrary star ring with
`AddLeftMono`, `fromBlocks A 0 0 D` is positive definite if and only if `A` and `D` are both
positive definite. -/
theorem posDef_fromBlocks_zero_iff {A : Matrix m m R} {D : Matrix n n R} :
    (fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  classical
  refine ⟨fun h ↦ ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩,
    fun ⟨hA, hD⟩ ↦ ⟨hA.1.fromBlocks conjTranspose_zero hD.1, fun x hx ↦ ?_⟩⟩
  rw [finsupp_sum_fromBlocks_zero x]
  let x₁ : m →₀ R := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let x₂ : n →₀ R := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    apply hx
    ext (i | j)
    · exact congrFun (congrArg DFunLike.coe hboth.1) i
    · exact congrFun (congrArg DFunLike.coe hboth.2) j
  have h1nn : 0 ≤ x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj :=
    hA.posSemidef.2 x₁
  have h2nn : 0 ≤ x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * D i j * xj :=
    hD.posSemidef.2 x₂
  rcases hne with h1 | h2
  · have hpos := add_pos_of_pos_of_nonneg (hA.2 h1) h2nn
    simpa only [x₁, x₂] using hpos
  · have hpos := add_pos_of_nonneg_of_pos h1nn (hD.2 h2)
    simpa only [x₁, x₂] using hpos

end BlockDiagonalPosDef

end BlockPosDef

/-! ### 3. Lower-Triangular Block Matrices and `finSumFinEquiv` Order Transport -/

section TriangularBlocks

section DisjointOrder

variable {m n R : Type*} [LT m] [LT n] [Zero R]

/-- On `m ⊕ n` with the disjoint sum order, a `2 × 2` block matrix `fromBlocks A B C D` is
lower triangular if and only if `A` and `D` are lower triangular. -/
theorem isLowerTriangular_fromBlocks_iff (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) :
    (fromBlocks A B C D).IsLowerTriangular ↔ A.IsLowerTriangular ∧ D.IsLowerTriangular := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h (i := Sum.inl i) (j := Sum.inl j)
      (OrderDual.toDual_lt_toDual.mpr (Sum.inl_lt_inl_iff.mpr (OrderDual.toDual_lt_toDual.mp hij))),
      fun i j hij ↦ h (i := Sum.inr i) (j := Sum.inr j)
        (OrderDual.toDual_lt_toDual.mpr
          (Sum.inr_lt_inr_iff.mpr (OrderDual.toDual_lt_toDual.mp hij)))⟩,
    fun ⟨hA, hD⟩ x y hij ↦ ?_⟩
  have hij' : x < y := OrderDual.toDual_lt_toDual.mp hij
  rcases x with i | i <;> rcases y with j | j
  · exact hA (OrderDual.toDual_lt_toDual.mpr (Sum.inl_lt_inl_iff.mp hij'))
  · exact False.elim (Sum.not_inl_lt_inr hij')
  · exact False.elim (Sum.not_inr_lt_inl hij')
  · exact hD (OrderDual.toDual_lt_toDual.mpr (Sum.inr_lt_inr_iff.mp hij'))

/-- On `m ⊕ n` with the disjoint sum order, `fromBlocks L₁₁ 0 L₂₁ L₂₂` satisfies
`IsPosDiagLowerTriangular` if and only if `L₁₁` and `L₂₂` do. -/
theorem isPosDiagLowerTriangular_fromBlocks_zero₁₂_iff [LT R]
    (L₁₁ : Matrix m m R) (L₂₁ : Matrix n m R) (L₂₂ : Matrix n n R) :
    (fromBlocks L₁₁ 0 L₂₁ L₂₂).IsPosDiagLowerTriangular ↔
      L₁₁.IsPosDiagLowerTriangular ∧ L₂₂.IsPosDiagLowerTriangular := by
  simp only [isPosDiagLowerTriangular_iff, isLowerTriangular_fromBlocks_iff, Sum.forall,
    fromBlocks_apply₁₁, fromBlocks_apply₂₂]
  tauto

/-- A lower block-triangular matrix `fromBlocks L₁₁ 0 L₂₁ L₂₂` with `IsPosDiagLowerTriangular`
diagonal blocks satisfies `IsPosDiagLowerTriangular`. -/
theorem fromBlocks_zero₁₂_isPosDiagLowerTriangular [LT R] {L₁₁ : Matrix m m R}
    (h₁ : L₁₁.IsPosDiagLowerTriangular) (L₂₁ : Matrix n m R) {L₂₂ : Matrix n n R}
    (h₂ : L₂₂.IsPosDiagLowerTriangular) :
    (fromBlocks L₁₁ 0 L₂₁ L₂₂).IsPosDiagLowerTriangular :=
  (isPosDiagLowerTriangular_fromBlocks_zero₁₂_iff L₁₁ L₂₁ L₂₂).mpr ⟨h₁, h₂⟩

end DisjointOrder

section LexOrder

variable {m n R : Type*} [LT m] [LT n] [Zero R]

/-- On the lexicographic sum `m ⊕ₗ n`, `(fromBlocks A B C D).reindex toLex toLex` is lower
triangular if and only if `A` is lower triangular, `B = 0`, and `D` is lower triangular. -/
theorem isLowerTriangular_reindex_toLex_fromBlocks_iff (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) :
    ((fromBlocks A B C D).reindex toLex toLex).IsLowerTriangular ↔
      A.IsLowerTriangular ∧ B = 0 ∧ D.IsLowerTriangular := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, ?_, fun i j hij ↦ ?_⟩, fun ⟨hA, hB, hD⟩ a b hab ↦ ?_⟩
  · exact h (i := toLex (Sum.inl i)) (j := toLex (Sum.inl j))
      (OrderDual.toDual_lt_toDual.mpr
        (Sum.Lex.inl_lt_inl_iff.mpr (OrderDual.toDual_lt_toDual.mp hij)))
  · ext i j
    exact h (i := toLex (Sum.inl i)) (j := toLex (Sum.inr j))
      (OrderDual.toDual_lt_toDual.mpr (Sum.Lex.inl_lt_inr i j))
  · exact h (i := toLex (Sum.inr i)) (j := toLex (Sum.inr j))
      (OrderDual.toDual_lt_toDual.mpr
        (Sum.Lex.inr_lt_inr_iff.mpr (OrderDual.toDual_lt_toDual.mp hij)))
  · obtain ⟨x, rfl⟩ := toLex.surjective a
    obtain ⟨y, rfl⟩ := toLex.surjective b
    have hab' : toLex x < toLex y := OrderDual.toDual_lt_toDual.mp hab
    rcases x with i | i <;> rcases y with j | j
    · exact hA (OrderDual.toDual_lt_toDual.mpr (Sum.Lex.inl_lt_inl_iff.mp hab'))
    · simp [hB]
    · exact False.elim (Sum.Lex.not_inr_lt_inl hab')
    · exact hD (OrderDual.toDual_lt_toDual.mpr (Sum.Lex.inr_lt_inr_iff.mp hab'))

/-- On the lexicographic sum `m ⊕ₗ n`, `(fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex toLex toLex` satisfies
`IsPosDiagLowerTriangular` if and only if `L₁₁` and `L₂₂` do. -/
theorem isPosDiagLowerTriangular_reindex_toLex_fromBlocks_zero₁₂_iff [LT R]
    (L₁₁ : Matrix m m R) (L₂₁ : Matrix n m R) (L₂₂ : Matrix n n R) :
    ((fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex toLex toLex).IsPosDiagLowerTriangular ↔
      L₁₁.IsPosDiagLowerTriangular ∧ L₂₂.IsPosDiagLowerTriangular := by
  rw [isPosDiagLowerTriangular_iff, isLowerTriangular_reindex_toLex_fromBlocks_iff]
  refine ⟨fun ⟨⟨hA, _, hD⟩, hdiag⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact ⟨⟨hA, fun i ↦ hdiag (toLex (Sum.inl i))⟩, ⟨hD, fun j ↦ hdiag (toLex (Sum.inr j))⟩⟩
  · refine ⟨⟨h1.isLowerTriangular, rfl, h2.isLowerTriangular⟩, fun a ↦ ?_⟩
    obtain ⟨x, rfl⟩ := toLex.surjective a
    rcases x with i | j
    · exact h1.diag_pos i
    · exact h2.diag_pos j

/-- On `m ⊕ₗ n`, `(fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex toLex toLex` satisfies
`IsPosDiagLowerTriangular` whenever `L₁₁` and `L₂₂` do. -/
theorem reindex_toLex_fromBlocks_zero₁₂_isPosDiagLowerTriangular [LT R]
    {L₁₁ : Matrix m m R} (h₁ : L₁₁.IsPosDiagLowerTriangular) (L₂₁ : Matrix n m R)
    {L₂₂ : Matrix n n R} (h₂ : L₂₂.IsPosDiagLowerTriangular) :
    ((fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex toLex toLex).IsPosDiagLowerTriangular :=
  (isPosDiagLowerTriangular_reindex_toLex_fromBlocks_zero₁₂_iff L₁₁ L₂₁ L₂₂).mpr ⟨h₁, h₂⟩

end LexOrder

section FinSumOrder

/-- The left embedding `i ↦ finSumFinEquiv (Sum.inl i)` from `Fin m` to `Fin (m + n)` is
strictly monotone. -/
theorem finSumFinEquiv_strictMono_inl (m n : ℕ) :
    StrictMono (fun i : Fin m ↦ (finSumFinEquiv (Sum.inl i) : Fin (m + n))) := by
  intro i j hij
  simp only [finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] at hij ⊢
  exact hij

/-- The right embedding `j ↦ finSumFinEquiv (Sum.inr j)` from `Fin n` to `Fin (m + n)` is
strictly monotone. -/
theorem finSumFinEquiv_strictMono_inr (m n : ℕ) :
    StrictMono (fun j : Fin n ↦ (finSumFinEquiv (Sum.inr j) : Fin (m + n))) := by
  intro i j hij
  simp only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd] at hij ⊢
  omega

/-- Every left index `finSumFinEquiv (Sum.inl i)` precedes every right index
`finSumFinEquiv (Sum.inr j)` in `Fin (m + n)`. -/
theorem finSumFinEquiv_lt_of_inl_inr {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finSumFinEquiv (Sum.inl i) : Fin (m + n)) < finSumFinEquiv (Sum.inr j) := by
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
    Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- The canonical order isomorphism `Fin m ⊕ₗ Fin n ≃o Fin (m + n)` underlying `finSumFinEquiv`.
-/
def finSumFinOrderIso (m n : ℕ) : Fin m ⊕ₗ Fin n ≃o Fin (m + n) where
  toEquiv := ofLex.trans finSumFinEquiv
  map_rel_iff' := by
    intro a b
    obtain ⟨x, rfl⟩ := toLex.surjective a
    obtain ⟨y, rfl⟩ := toLex.surjective b
    dsimp only [Equiv.trans_apply, ofLex_toLex]
    rcases x with i | i <;> rcases y with j | j
    · simp only [finSumFinEquiv_apply_left, Fin.le_def, Fin.val_castAdd,
        Sum.Lex.toLex_le_toLex, Sum.lex_inl_inl]
    · exact iff_of_true
        (by rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.le_def,
          Fin.val_castAdd, Fin.val_natAdd]; omega)
        (Sum.Lex.sep _ _)
    · exact iff_of_false
        (by rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.le_def,
          Fin.val_natAdd, Fin.val_castAdd]; omega)
        Sum.lex_inr_inl
    · simp only [finSumFinEquiv_apply_right, Fin.le_def, Fin.val_natAdd,
        Sum.Lex.toLex_le_toLex, Sum.lex_inr_inr, add_le_add_iff_left]

@[simp, grind =]
theorem coe_finSumFinOrderIso (m n : ℕ) :
    ⇑(finSumFinOrderIso m n) = finSumFinEquiv ∘ ofLex := rfl

@[simp, grind =]
theorem finSumFinOrderIso_apply (m n : ℕ) (x : Fin m ⊕ₗ Fin n) :
    finSumFinOrderIso m n x = finSumFinEquiv (ofLex x) := rfl

@[simp, grind =]
theorem finSumFinOrderIso_symm_apply (m n : ℕ) (k : Fin (m + n)) :
    (finSumFinOrderIso m n).symm k = toLex (finSumFinEquiv.symm k) := rfl

/-- Transporting `fromBlocks L₁₁ 0 L₂₁ L₂₂` along `finSumFinEquiv` yields an
`IsPosDiagLowerTriangular` matrix on `Fin (m + n)` if and only if `L₁₁` and `L₂₂` are
`IsPosDiagLowerTriangular`. -/
theorem isPosDiagLowerTriangular_reindex_finSumFinEquiv_fromBlocks_iff {m n : ℕ} {R : Type*}
    [Zero R] [LT R] (L₁₁ : Matrix (Fin m) (Fin m) R) (L₂₁ : Matrix (Fin n) (Fin m) R)
    (L₂₂ : Matrix (Fin n) (Fin n) R) :
    ((fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex finSumFinEquiv finSumFinEquiv).IsPosDiagLowerTriangular ↔
      L₁₁.IsPosDiagLowerTriangular ∧ L₂₂.IsPosDiagLowerTriangular := by
  have hre : (fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex finSumFinEquiv finSumFinEquiv =
      ((fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex toLex toLex).reindex
        (finSumFinOrderIso m n).toEquiv (finSumFinOrderIso m n).toEquiv := by
    ext i j
    rfl
  rw [hre, isPosDiagLowerTriangular_reindex_iff (finSumFinOrderIso m n),
    isPosDiagLowerTriangular_reindex_toLex_fromBlocks_zero₁₂_iff]

/-- Transporting `fromBlocks L₁₁ 0 L₂₁ L₂₂` along `finSumFinEquiv` preserves
`IsPosDiagLowerTriangular`. -/
theorem reindex_finSumFinEquiv_fromBlocks_isPosDiagLowerTriangular {m n : ℕ} {R : Type*}
    [Zero R] [LT R] {L₁₁ : Matrix (Fin m) (Fin m) R} (h₁ : L₁₁.IsPosDiagLowerTriangular)
    (L₂₁ : Matrix (Fin n) (Fin m) R) {L₂₂ : Matrix (Fin n) (Fin n) R}
    (h₂ : L₂₂.IsPosDiagLowerTriangular) :
    ((fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex finSumFinEquiv finSumFinEquiv).IsPosDiagLowerTriangular :=
  (isPosDiagLowerTriangular_reindex_finSumFinEquiv_fromBlocks_iff L₁₁ L₂₁ L₂₂).mpr ⟨h₁, h₂⟩

end FinSumOrder

end TriangularBlocks

/-! ### 4. Block Cholesky Factorization and Schur-Complement Inverses -/

section BlockCholesky

variable {m n : ℕ}

/-- The $2 \times 2$ block Cholesky factor `fromBlocks L₁₁ 0 (S₂₁ * (L₁₁⁻¹)ᵀ) L₂₂` of a
positive-definite matrix `S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ`, where `L₁₁` is the
`TauCeti.cholesky` factor of `S.toBlocks₁₁` and `L₂₂` is the `TauCeti.cholesky` factor of the
Schur complement `S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂`. -/
noncomputable def blockCholesky {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  let hS₁₁ : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
  let hC : (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂).PosDef :=
    hS.schurComplement_toBlocks₁₁
  let L₁₁ : Matrix (Fin m) (Fin m) ℝ :=
    (TauCeti.cholesky ⟨⟨S.toBlocks₁₁, isHermitian_iff_isSelfAdjoint.mp hS₁₁.isHermitian⟩, hS₁₁⟩).val
  let L₂₂ : Matrix (Fin n) (Fin n) ℝ :=
    (TauCeti.cholesky
      ⟨⟨S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂,
        isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩, hC⟩).val
  fromBlocks L₁₁ 0 (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ) L₂₂

/-- Definitional formula for `Matrix.blockCholesky`. -/
theorem blockCholesky_def {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    blockCholesky hS =
      let hS₁₁ : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
      let hC : (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂).PosDef :=
        hS.schurComplement_toBlocks₁₁
      let L₁₁ : Matrix (Fin m) (Fin m) ℝ :=
        (TauCeti.cholesky
          ⟨⟨S.toBlocks₁₁, isHermitian_iff_isSelfAdjoint.mp hS₁₁.isHermitian⟩, hS₁₁⟩).val
      let L₂₂ : Matrix (Fin n) (Fin n) ℝ :=
        (TauCeti.cholesky
          ⟨⟨S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂,
            isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩, hC⟩).val
      fromBlocks L₁₁ 0 (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ) L₂₂ := rfl

@[simp, grind =]
theorem toBlocks₁₁_blockCholesky {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    (blockCholesky hS).toBlocks₁₁ =
      (TauCeti.cholesky
        ⟨⟨S.toBlocks₁₁,
          isHermitian_iff_isSelfAdjoint.mp (hS.submatrix Sum.inl_injective).isHermitian⟩,
          hS.submatrix Sum.inl_injective⟩).val := rfl

@[simp, grind =]
theorem toBlocks₁₂_blockCholesky {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    (blockCholesky hS).toBlocks₁₂ = 0 := rfl

@[simp, grind =]
theorem toBlocks₂₁_blockCholesky {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    (blockCholesky hS).toBlocks₂₁ = S.toBlocks₂₁ * ((blockCholesky hS).toBlocks₁₁⁻¹)ᵀ := rfl

@[simp, grind =]
theorem toBlocks₂₂_blockCholesky {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    (blockCholesky hS).toBlocks₂₂ =
      (TauCeti.cholesky
        ⟨⟨S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂,
          isHermitian_iff_isSelfAdjoint.mp hS.schurComplement_toBlocks₁₁.isHermitian⟩,
          hS.schurComplement_toBlocks₁₁⟩).val := rfl

private theorem toBlocks₁₂_transpose_eq_toBlocks₂₁
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    S.toBlocks₁₂ᵀ = S.toBlocks₂₁ := by
  ext i j
  exact (hS.isHermitian.apply (Sum.inl j) (Sum.inr i)).symm

private theorem toBlocks₂₁_transpose_eq_toBlocks₁₂
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    S.toBlocks₂₁ᵀ = S.toBlocks₁₂ := by
  ext i j
  exact (hS.isHermitian.apply (Sum.inr j) (Sum.inl i)).symm

/-- Alternative `fromBlocks` form of `Matrix.blockCholesky` writing the `(2,1)` block as
`(L₁₁⁻¹ * S.toBlocks₁₂)ᵀ`. -/
theorem blockCholesky_eq_fromBlocks {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    blockCholesky hS =
      fromBlocks (blockCholesky hS).toBlocks₁₁ 0
        (((blockCholesky hS).toBlocks₁₁⁻¹ * S.toBlocks₁₂)ᵀ)
        (blockCholesky hS).toBlocks₂₂ := by
  rw [blockCholesky_def, transpose_mul, toBlocks₁₂_transpose_eq_toBlocks₂₁ hS]
  rfl

/-- `Matrix.blockCholesky hS` satisfies `IsPosDiagLowerTriangular` on `Fin m ⊕ Fin n`. -/
theorem blockCholesky_isPosDiagLowerTriangular {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) : (blockCholesky hS).IsPosDiagLowerTriangular := by
  rw [blockCholesky_def]
  exact fromBlocks_zero₁₂_isPosDiagLowerTriangular
    (PosDef.cholesky_isPosDiagLowerTriangular _) _
    (PosDef.cholesky_isPosDiagLowerTriangular _)

/-- `(blockCholesky hS).reindex toLex toLex` satisfies `IsPosDiagLowerTriangular` on the
linearly ordered lexicographic sum `Fin m ⊕ₗ Fin n`. -/
theorem blockCholesky_reindex_toLex_isPosDiagLowerTriangular
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    ((blockCholesky hS).reindex toLex toLex).IsPosDiagLowerTriangular := by
  rw [blockCholesky_def]
  exact reindex_toLex_fromBlocks_zero₁₂_isPosDiagLowerTriangular
    (PosDef.cholesky_isPosDiagLowerTriangular _) _
    (PosDef.cholesky_isPosDiagLowerTriangular _)

/-- `(blockCholesky hS).reindex finSumFinEquiv finSumFinEquiv` satisfies
`IsPosDiagLowerTriangular` on `Fin (m + n)`. -/
theorem blockCholesky_reindex_finSumFinEquiv_isPosDiagLowerTriangular
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    ((blockCholesky hS).reindex finSumFinEquiv finSumFinEquiv).IsPosDiagLowerTriangular := by
  rw [blockCholesky_def]
  exact reindex_finSumFinEquiv_fromBlocks_isPosDiagLowerTriangular
    (PosDef.cholesky_isPosDiagLowerTriangular _) _
    (PosDef.cholesky_isPosDiagLowerTriangular _)

/-- **Block Cholesky reconstruction identity**: `blockCholesky hS * (blockCholesky hS)ᵀ = S`. -/
@[simp, grind =]
theorem blockCholesky_mul_transpose {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) : blockCholesky hS * (blockCholesky hS)ᵀ = S := by
  let hS₁₁ : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
  let hC : (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂).PosDef :=
    hS.schurComplement_toBlocks₁₁
  let L₁₁ := (blockCholesky hS).toBlocks₁₁
  let L₂₂ := (blockCholesky hS).toBlocks₂₂
  have hL₁₁_tri : L₁₁.IsPosDiagLowerTriangular := hS₁₁.cholesky_isPosDiagLowerTriangular
  have hL₁₁_mul : L₁₁ * L₁₁ᵀ = S.toBlocks₁₁ := hS₁₁.cholesky_mul_transpose
  have hL₁₁_inv_sq : (L₁₁⁻¹)ᵀ * L₁₁⁻¹ = S.toBlocks₁₁⁻¹ :=
    hS₁₁.cholesky_inv_mul_transpose_inv.symm
  have hL₂₂_mul : L₂₂ * L₂₂ᵀ = S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ :=
    hC.cholesky_mul_transpose
  have h12 : L₁₁ * (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ)ᵀ = S.toBlocks₁₂ := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hL₁₁_tri.mul_inv,
      Matrix.one_mul, toBlocks₂₁_transpose_eq_toBlocks₁₂ hS]
  have h21 : S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ * L₁₁ᵀ = S.toBlocks₂₁ := by
    rw [Matrix.mul_assoc, ← transpose_mul, hL₁₁_tri.mul_inv, transpose_one, Matrix.mul_one]
  have h22 : S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ * (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ)ᵀ + L₂₂ * L₂₂ᵀ = S.toBlocks₂₂ := by
    rw [transpose_mul, transpose_transpose, toBlocks₂₁_transpose_eq_toBlocks₁₂ hS]
    calc
      S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ * (L₁₁⁻¹ * S.toBlocks₁₂) + L₂₂ * L₂₂ᵀ
          = S.toBlocks₂₁ * ((L₁₁⁻¹)ᵀ * L₁₁⁻¹) * S.toBlocks₁₂ + L₂₂ * L₂₂ᵀ := by
              simp only [Matrix.mul_assoc]
      _ = S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ +
            (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂) := by
              rw [hL₁₁_inv_sq, hL₂₂_mul]
      _ = S.toBlocks₂₂ := add_sub_cancel _ _
  rw [blockCholesky_def, fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
  change fromBlocks (L₁₁ * L₁₁ᵀ + 0 * 0) (L₁₁ * (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ)ᵀ + 0 * L₂₂ᵀ)
      (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ * L₁₁ᵀ + L₂₂ * 0)
      (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ * (S.toBlocks₂₁ * (L₁₁⁻¹)ᵀ)ᵀ + L₂₂ * L₂₂ᵀ) = S
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [hL₁₁_mul, h12, h21, h22, fromBlocks_toBlocks]

/-- `Matrix.blockCholesky hS` is invertible. -/
theorem isUnit_blockCholesky {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    IsUnit (blockCholesky hS) := by
  rw [blockCholesky_def, isUnit_fromBlocks_zero₁₂]
  exact ⟨(PosDef.cholesky_isPosDiagLowerTriangular _).isUnit,
    (PosDef.cholesky_isPosDiagLowerTriangular _).isUnit⟩

/-- Explicit block inverse of `Matrix.blockCholesky hS`:
`(blockCholesky hS)⁻¹ = fromBlocks L₁₁⁻¹ 0 (-(L₂₂⁻¹ * L₂₁ * L₁₁⁻¹)) L₂₂⁻¹`. -/
theorem blockCholesky_inv {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    (blockCholesky hS)⁻¹ =
      fromBlocks (blockCholesky hS).toBlocks₁₁⁻¹ 0
        (-((blockCholesky hS).toBlocks₂₂⁻¹ * (blockCholesky hS).toBlocks₂₁ *
          (blockCholesky hS).toBlocks₁₁⁻¹))
        (blockCholesky hS).toBlocks₂₂⁻¹ := by
  have h1 : IsUnit (blockCholesky hS).toBlocks₁₁ :=
    (PosDef.cholesky_isPosDiagLowerTriangular _).isUnit
  have h2 : IsUnit (blockCholesky hS).toBlocks₂₂ :=
    (PosDef.cholesky_isPosDiagLowerTriangular _).isUnit
  conv_lhs => rw [blockCholesky_def]
  exact inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true h1 h2)

/-- Simplified block inverse of `Matrix.blockCholesky hS` with `(2,1)` block
`-(L₂₂⁻¹ * S.toBlocks₂₁ * S.toBlocks₁₁⁻¹)`. -/
theorem blockCholesky_inv_eq {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    (blockCholesky hS)⁻¹ =
      fromBlocks (blockCholesky hS).toBlocks₁₁⁻¹ 0
        (-((blockCholesky hS).toBlocks₂₂⁻¹ * S.toBlocks₂₁ * S.toBlocks₁₁⁻¹))
        (blockCholesky hS).toBlocks₂₂⁻¹ := by
  have hS₁₁ : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
  have hinv_sq : ((blockCholesky hS).toBlocks₁₁⁻¹)ᵀ * (blockCholesky hS).toBlocks₁₁⁻¹ =
      S.toBlocks₁₁⁻¹ := hS₁₁.cholesky_inv_mul_transpose_inv.symm
  rw [blockCholesky_inv hS, toBlocks₂₁_blockCholesky]
  congr 1
  simp only [Matrix.mul_assoc, hinv_sq]

/-- Inverse Cholesky factorization `S⁻¹ = ((blockCholesky hS)⁻¹)ᵀ * (blockCholesky hS)⁻¹`. -/
theorem blockCholesky_inv_mul_transpose {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) :
    S⁻¹ = ((blockCholesky hS)⁻¹)ᵀ * (blockCholesky hS)⁻¹ := by
  have hdet : IsUnit (blockCholesky hS).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_blockCholesky hS)
  have hmul : blockCholesky hS * (blockCholesky hS)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hinv : (blockCholesky hS)⁻¹ * blockCholesky hS = 1 := nonsing_inv_mul _ hdet
  have hLT : (blockCholesky hS)ᵀ * ((blockCholesky hS)⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, hinv, transpose_one]
  refine inv_eq_right_inv ?_
  calc
    S * (((blockCholesky hS)⁻¹)ᵀ * (blockCholesky hS)⁻¹)
        = (blockCholesky hS * (blockCholesky hS)ᵀ) *
            (((blockCholesky hS)⁻¹)ᵀ * (blockCholesky hS)⁻¹) := by
          rw [blockCholesky_mul_transpose hS]
    _ = blockCholesky hS * ((blockCholesky hS)ᵀ * ((blockCholesky hS)⁻¹)ᵀ) *
          (blockCholesky hS)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hLT, Matrix.mul_one, hmul]

/-- Exact block whitening identity `(blockCholesky hS)⁻¹ * S * ((blockCholesky hS)⁻¹)ᵀ = 1`. -/
theorem blockCholesky_inv_mul_block {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) :
    (blockCholesky hS)⁻¹ * S * ((blockCholesky hS)⁻¹)ᵀ = 1 := by
  have hdet : IsUnit (blockCholesky hS).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_blockCholesky hS)
  have hinv : (blockCholesky hS)⁻¹ * blockCholesky hS = 1 := nonsing_inv_mul _ hdet
  have hLT : (blockCholesky hS)ᵀ * ((blockCholesky hS)⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, hinv, transpose_one]
  calc
    (blockCholesky hS)⁻¹ * S * ((blockCholesky hS)⁻¹)ᵀ
        = (blockCholesky hS)⁻¹ * (blockCholesky hS * (blockCholesky hS)ᵀ) *
            ((blockCholesky hS)⁻¹)ᵀ := by rw [blockCholesky_mul_transpose hS]
    _ = ((blockCholesky hS)⁻¹ * blockCholesky hS) *
          ((blockCholesky hS)ᵀ * ((blockCholesky hS)⁻¹)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinv, hLT, Matrix.mul_one]

/-- The Schur complement `S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂` equals
`L₂₂ * L₂₂ᵀ` where `L₂₂ = (blockCholesky hS).toBlocks₂₂`. -/
theorem schurComplement_eq_blockCholesky_botRight
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ =
      (blockCholesky hS).toBlocks₂₂ * ((blockCholesky hS).toBlocks₂₂)ᵀ :=
  (PosDef.cholesky_mul_transpose hS.schurComplement_toBlocks₁₁).symm

/-- The bottom-right block `(S⁻¹).toBlocks₂₂` of `S⁻¹` equals the inverse of the Schur complement
`S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂`. -/
theorem toBlocks₂₂_inv_eq_inv_schurComplement {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) :
    (S⁻¹).toBlocks₂₂ = (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂)⁻¹ := by
  rw [blockCholesky_inv_mul_transpose hS, blockCholesky_inv_eq hS, fromBlocks_transpose,
    transpose_zero, fromBlocks_multiply, toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add,
    schurComplement_eq_blockCholesky_botRight hS]
  exact hS.schurComplement_toBlocks₁₁.cholesky_isPosDiagLowerTriangular.transpose_inv_mul_inv.symm

/-- **Block inverse via block Cholesky and Schur complement**: expanding
`((blockCholesky hS)⁻¹)ᵀ * (blockCholesky hS)⁻¹` yields `S⁻¹` in full `2 × 2` Schur-complement
block form. -/
theorem fromBlocks_inv_mul_fromBlocks_eq_schurComplement
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosDef) :
    ((blockCholesky hS)⁻¹)ᵀ * (blockCholesky hS)⁻¹ =
      let C := S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂
      fromBlocks
        (S.toBlocks₁₁⁻¹ + S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ * C⁻¹ * S.toBlocks₂₁ * S.toBlocks₁₁⁻¹)
        (-(S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ * C⁻¹))
        (-(C⁻¹ * S.toBlocks₂₁ * S.toBlocks₁₁⁻¹))
        C⁻¹ := by
  have hS₁₁ : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
  have hC : (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂).PosDef :=
    hS.schurComplement_toBlocks₁₁
  have hL₁₁_inv : ((blockCholesky hS).toBlocks₁₁⁻¹)ᵀ * (blockCholesky hS).toBlocks₁₁⁻¹ =
      S.toBlocks₁₁⁻¹ := hS₁₁.cholesky_inv_mul_transpose_inv.symm
  have hL₂₂_inv : ((blockCholesky hS).toBlocks₂₂⁻¹)ᵀ * (blockCholesky hS).toBlocks₂₂⁻¹ =
      (S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂)⁻¹ :=
    hC.cholesky_inv_mul_transpose_inv.symm
  have hS₁₁_symm : (S.toBlocks₁₁⁻¹)ᵀ = S.toBlocks₁₁⁻¹ := by
    rw [transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hS₁₁.isHermitian).eq]
  rw [blockCholesky_inv_eq hS, fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
  congr 1
  · rw [transpose_neg, transpose_mul, transpose_mul, hS₁₁_symm,
      toBlocks₂₁_transpose_eq_toBlocks₁₂ hS, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc
      ((blockCholesky hS).toBlocks₁₁⁻¹)ᵀ * (blockCholesky hS).toBlocks₁₁⁻¹ +
          S.toBlocks₁₁⁻¹ * (S.toBlocks₁₂ * ((blockCholesky hS).toBlocks₂₂⁻¹)ᵀ) *
            ((blockCholesky hS).toBlocks₂₂⁻¹ * S.toBlocks₂₁ * S.toBlocks₁₁⁻¹)
          = S.toBlocks₁₁⁻¹ +
              S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ *
                (((blockCholesky hS).toBlocks₂₂⁻¹)ᵀ * (blockCholesky hS).toBlocks₂₂⁻¹) *
                S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ := by
              rw [hL₁₁_inv]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL₂₂_inv]
  · rw [transpose_neg, transpose_mul, transpose_mul, hS₁₁_symm,
      toBlocks₂₁_transpose_eq_toBlocks₁₂ hS, Matrix.mul_zero, zero_add, Matrix.neg_mul]
    simp only [Matrix.mul_assoc, hL₂₂_inv]
  · rw [Matrix.zero_mul, zero_add, Matrix.mul_neg]
    simp only [← Matrix.mul_assoc, hL₂₂_inv]
  · rw [Matrix.zero_mul, zero_add, hL₂₂_inv]

end BlockCholesky

/-! ### 5. `TauCeti.cholesky` Transport on `Fin (m + n)` -/

section CholeskyTransport

variable {m n : ℕ}

/-- `TauCeti.cholesky` of a reindexed block matrix `S.reindex finSumFinEquiv finSumFinEquiv` equals
`(blockCholesky hS).reindex finSumFinEquiv finSumFinEquiv`. -/
theorem cholesky_reindex_finSumFinEquiv {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) :
    (TauCeti.cholesky
      ⟨⟨S.reindex finSumFinEquiv finSumFinEquiv,
        isHermitian_iff_isSelfAdjoint.mp
          (hS.submatrix finSumFinEquiv.symm.injective).isHermitian⟩,
        hS.submatrix finSumFinEquiv.symm.injective⟩).val =
      (blockCholesky hS).reindex finSumFinEquiv finSumFinEquiv := by
  have hS' : (S.reindex finSumFinEquiv finSumFinEquiv).PosDef :=
    hS.submatrix finSumFinEquiv.symm.injective
  have hL : ((blockCholesky hS).reindex finSumFinEquiv finSumFinEquiv).IsPosDiagLowerTriangular :=
    blockCholesky_reindex_finSumFinEquiv_isPosDiagLowerTriangular hS
  have hgram : ((blockCholesky hS).reindex finSumFinEquiv finSumFinEquiv) *
      ((blockCholesky hS).reindex finSumFinEquiv finSumFinEquiv)ᵀ =
      S.reindex finSumFinEquiv finSumFinEquiv := by
    rw [transpose_reindex, reindex_apply, reindex_apply, reindex_apply,
      submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, blockCholesky_mul_transpose hS]
  exact (hS'.eq_cholesky_of_isPosDiagLowerTriangular hL hgram).symm

private lemma cholesky_eq_reindex_blockCholesky {m n : ℕ}
    {M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hM : M.PosDef) :
    (TauCeti.cholesky ⟨⟨M, isHermitian_iff_isSelfAdjoint.mp hM.isHermitian⟩, hM⟩).val =
      (blockCholesky (hM.submatrix finSumFinEquiv.injective)).reindex
        finSumFinEquiv finSumFinEquiv := by
  let S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    M.reindex finSumFinEquiv.symm finSumFinEquiv.symm
  have hS : S.PosDef := hM.submatrix finSumFinEquiv.injective
  have hM_eq : S.reindex finSumFinEquiv finSumFinEquiv = M := by simp [S]
  have h1 := TauCeti.cholesky_congr (A := ⟨⟨M, isHermitian_iff_isSelfAdjoint.mp hM.isHermitian⟩,
      hM⟩) (B := ⟨⟨S.reindex finSumFinEquiv finSumFinEquiv,
      isHermitian_iff_isSelfAdjoint.mp
        (hS.submatrix finSumFinEquiv.symm.injective).isHermitian⟩,
      hS.submatrix finSumFinEquiv.symm.injective⟩) hM_eq.symm
  exact (congrArg Subtype.val h1).trans (cholesky_reindex_finSumFinEquiv hS)

/-- Leading `m × m` submatrix of `TauCeti.cholesky` on `Fin (m + n)` equals `TauCeti.cholesky` of
the leading `m × m` principal submatrix. -/
theorem cholesky_submatrix_castAdd {M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ} (hM : M.PosDef) :
    (TauCeti.cholesky ⟨⟨M, isHermitian_iff_isSelfAdjoint.mp hM.isHermitian⟩, hM⟩).val.submatrix
        (Fin.castAdd n) (Fin.castAdd n) =
      (TauCeti.cholesky
        ⟨⟨M.submatrix (Fin.castAdd n) (Fin.castAdd n),
          isHermitian_iff_isSelfAdjoint.mp
            (hM.submatrix (Fin.castAdd_injective m n)).isHermitian⟩,
          hM.submatrix (Fin.castAdd_injective m n)⟩).val := by
  have h11 : (M.reindex finSumFinEquiv.symm finSumFinEquiv.symm).toBlocks₁₁ =
      M.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
    ext i j; rfl
  have hsub : ((blockCholesky (hM.submatrix finSumFinEquiv.injective)).reindex
      finSumFinEquiv finSumFinEquiv).submatrix (Fin.castAdd n) (Fin.castAdd n) =
      (blockCholesky (hM.submatrix finSumFinEquiv.injective)).toBlocks₁₁ := by
    ext i j
    simp [reindex_apply, finSumFinEquiv_symm_apply_castAdd, toBlocks₁₁]
  rw [cholesky_eq_reindex_blockCholesky hM, hsub, toBlocks₁₁_blockCholesky]
  exact congrArg Subtype.val (TauCeti.cholesky_congr h11)

/-- Trailing `n × n` submatrix of `TauCeti.cholesky` on `Fin (m + n)` equals `TauCeti.cholesky`
of the Schur complement `M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂`. -/
theorem cholesky_submatrix_natAdd_schur {M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ}
    (hM : M.PosDef) :
    (TauCeti.cholesky ⟨⟨M, isHermitian_iff_isSelfAdjoint.mp hM.isHermitian⟩, hM⟩).val.submatrix
        (Fin.natAdd m) (Fin.natAdd m) =
      (TauCeti.cholesky
        ⟨⟨M.submatrix (Fin.natAdd m) (Fin.natAdd m) -
            M.submatrix (Fin.natAdd m) (Fin.castAdd n) *
              (M.submatrix (Fin.castAdd n) (Fin.castAdd n))⁻¹ *
              M.submatrix (Fin.castAdd n) (Fin.natAdd m),
          isHermitian_iff_isSelfAdjoint.mp
            (hM.submatrix finSumFinEquiv.injective).schurComplement_toBlocks₁₁.isHermitian⟩,
          (hM.submatrix finSumFinEquiv.injective).schurComplement_toBlocks₁₁⟩).val := by
  have hsub : ((blockCholesky (hM.submatrix finSumFinEquiv.injective)).reindex
      finSumFinEquiv finSumFinEquiv).submatrix (Fin.natAdd m) (Fin.natAdd m) =
      (blockCholesky (hM.submatrix finSumFinEquiv.injective)).toBlocks₂₂ := by
    ext i j
    simp [reindex_apply, finSumFinEquiv_symm_apply_natAdd, toBlocks₂₂]
  rw [cholesky_eq_reindex_blockCholesky hM, hsub, toBlocks₂₂_blockCholesky]
  exact congrArg Subtype.val (TauCeti.cholesky_congr rfl)

/-- Lower-left `n × m` submatrix of `TauCeti.cholesky` on `Fin (m + n)` equals
`M₂₁ * (L₁₁⁻¹)ᵀ`. -/
theorem cholesky_submatrix_natAdd_castAdd {M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ}
    (hM : M.PosDef) :
    (TauCeti.cholesky ⟨⟨M, isHermitian_iff_isSelfAdjoint.mp hM.isHermitian⟩, hM⟩).val.submatrix
        (Fin.natAdd m) (Fin.castAdd n) =
      M.submatrix (Fin.natAdd m) (Fin.castAdd n) *
        ((TauCeti.cholesky
          ⟨⟨M.submatrix (Fin.castAdd n) (Fin.castAdd n),
            isHermitian_iff_isSelfAdjoint.mp
              (hM.submatrix (Fin.castAdd_injective m n)).isHermitian⟩,
            hM.submatrix (Fin.castAdd_injective m n)⟩).val⁻¹)ᵀ := by
  have hsub : ((blockCholesky (hM.submatrix finSumFinEquiv.injective)).reindex
      finSumFinEquiv finSumFinEquiv).submatrix (Fin.natAdd m) (Fin.castAdd n) =
      (blockCholesky (hM.submatrix finSumFinEquiv.injective)).toBlocks₂₁ := by
    ext i j
    simp [reindex_apply, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
      toBlocks₂₁]
  rw [cholesky_eq_reindex_blockCholesky hM, hsub, toBlocks₂₁_blockCholesky]
  rfl

/-- Upper-right `m × n` submatrix of `TauCeti.cholesky` on `Fin (m + n)` vanishes. -/
theorem cholesky_submatrix_castAdd_natAdd {M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ}
    (hM : M.PosDef) :
    (TauCeti.cholesky ⟨⟨M, isHermitian_iff_isSelfAdjoint.mp hM.isHermitian⟩, hM⟩).val.submatrix
        (Fin.castAdd n) (Fin.natAdd m) = 0 := by
  ext i j
  exact (hM.cholesky_isPosDiagLowerTriangular.isLowerTriangular
    (OrderDual.toDual_lt_toDual.mpr (by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)))

end CholeskyTransport

/-! ### 6. Specialization to `Matrix.blockBorder` -/

section BlockBorderCholesky

variable {p : ℕ}

private def finSumUnitOrderIso (p : ℕ) : Fin p ⊕ₗ Unit ≃o Fin (p + 1) where
  toEquiv := ofLex.trans (TauCeti.finSumUnitEquiv p)
  map_rel_iff' := by
    intro a b
    obtain ⟨x, rfl⟩ := toLex.surjective a
    obtain ⟨y, rfl⟩ := toLex.surjective b
    dsimp only [Equiv.trans_apply, ofLex_toLex]
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩
    · simp only [TauCeti.finSumUnitEquiv_inl, Fin.castSucc_le_castSucc_iff,
        Sum.Lex.toLex_le_toLex, Sum.lex_inl_inl]
    · exact iff_of_true
        (by rw [TauCeti.finSumUnitEquiv_inl, TauCeti.finSumUnitEquiv_inr]; exact Fin.le_last _)
        (Sum.Lex.sep _ _)
    · exact iff_of_false
        (by rw [TauCeti.finSumUnitEquiv_inr, TauCeti.finSumUnitEquiv_inl]
            exact (Fin.castSucc_lt_last j).not_ge)
        Sum.lex_inr_inl
    · simp

/-- Exact Cholesky factor of `(blockBorder A₁₁ u s).reindex (finSumUnitEquiv p) ...`:
its leading `p × p` block is the Cholesky factor `L₁₁` of `A₁₁`, its border row is
`L₁₁⁻¹ *ᵥ u`, and its `(2,2)` corner is `Real.sqrt (schurComplementScalar A₁₁ u s)`. -/
theorem cholesky_blockBorder {A₁₁ : Matrix (Fin p) (Fin p) ℝ} (hA₁₁ : A₁₁.PosDef)
    (u : Fin p → ℝ) {s : ℝ} (hv : 0 < schurComplementScalar A₁₁ u s) :
    (TauCeti.cholesky
      ⟨⟨(blockBorder A₁₁ u s).reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p),
        isHermitian_iff_isSelfAdjoint.mp
          ((posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
            (TauCeti.finSumUnitEquiv p).symm.injective).isHermitian⟩,
        (posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
          (TauCeti.finSumUnitEquiv p).symm.injective⟩).val =
      (fromBlocks
        (TauCeti.cholesky ⟨⟨A₁₁, isHermitian_iff_isSelfAdjoint.mp hA₁₁.isHermitian⟩, hA₁₁⟩).val
        0
        (replicateRow Unit
          ((TauCeti.cholesky
            ⟨⟨A₁₁, isHermitian_iff_isSelfAdjoint.mp hA₁₁.isHermitian⟩, hA₁₁⟩).val⁻¹ *ᵥ u))
        (of fun _ _ ↦ Real.sqrt (schurComplementScalar A₁₁ u s))).reindex
        (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p) := by
  let L₁₁ :=
    (TauCeti.cholesky ⟨⟨A₁₁, isHermitian_iff_isSelfAdjoint.mp hA₁₁.isHermitian⟩, hA₁₁⟩).val
  let v := schurComplementScalar A₁₁ u s
  let L_b : Matrix (Fin p ⊕ Unit) (Fin p ⊕ Unit) ℝ :=
    fromBlocks L₁₁ 0 (replicateRow Unit (L₁₁⁻¹ *ᵥ u)) (of fun _ _ ↦ Real.sqrt v)
  have hL₁₁_tri : L₁₁.IsPosDiagLowerTriangular := hA₁₁.cholesky_isPosDiagLowerTriangular
  have hL₁₁_mul : L₁₁ * L₁₁ᵀ = A₁₁ := hA₁₁.cholesky_mul_transpose
  have hL₁₁_inv_sq : (L₁₁⁻¹)ᵀ * L₁₁⁻¹ = A₁₁⁻¹ := hA₁₁.cholesky_inv_mul_transpose_inv.symm
  have hre_tri : (L_b.reindex (TauCeti.finSumUnitEquiv p)
      (TauCeti.finSumUnitEquiv p)).IsPosDiagLowerTriangular := by
    have heq : L_b.reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p) =
        (L_b.reindex toLex toLex).reindex
          (finSumUnitOrderIso p).toEquiv (finSumUnitOrderIso p).toEquiv := by
      ext i j; rfl
    rw [heq, isPosDiagLowerTriangular_reindex_iff (finSumUnitOrderIso p)]
    refine reindex_toLex_fromBlocks_zero₁₂_isPosDiagLowerTriangular hL₁₁_tri _ ?_
    rw [isPosDiagLowerTriangular_iff]
    refine ⟨fun a b hab ↦ False.elim (lt_irrefl _ (Subsingleton.elim (α := Unit) a b ▸ hab)),
      fun _ ↦ Real.sqrt_pos.mpr hv⟩
  have hgram_b : L_b * L_bᵀ = blockBorder A₁₁ u s := by
    have h12 : L₁₁ * (replicateRow Unit (L₁₁⁻¹ *ᵥ u))ᵀ = replicateCol Unit u := by
      rw [transpose_replicateRow, ← replicateCol_mulVec, mulVec_mulVec, hL₁₁_tri.mul_inv,
        one_mulVec]
    have h21 : replicateRow Unit (L₁₁⁻¹ *ᵥ u) * L₁₁ᵀ = replicateRow Unit u := by
      rw [← transpose_transpose (replicateRow Unit (L₁₁⁻¹ *ᵥ u) * L₁₁ᵀ), transpose_mul,
        transpose_transpose, transpose_replicateRow, ← replicateCol_mulVec, mulVec_mulVec,
        hL₁₁_tri.mul_inv, one_mulVec, transpose_replicateCol]
    have h22 : replicateRow Unit (L₁₁⁻¹ *ᵥ u) * (replicateRow Unit (L₁₁⁻¹ *ᵥ u))ᵀ +
        (of fun _ _ : Unit ↦ Real.sqrt v) * (of fun _ _ : Unit ↦ Real.sqrt v)ᵀ =
        of fun _ _ : Unit ↦ s := by
      ext _ _
      rw [transpose_replicateRow, Matrix.add_apply, replicateRow_mul_replicateCol_apply]
      simp only [Matrix.mul_apply, Fintype.sum_unique, transpose_apply, of_apply]
      rw [Real.mul_self_sqrt hv.le]
      have hdot : (L₁₁⁻¹ *ᵥ u) ⬝ᵥ (L₁₁⁻¹ *ᵥ u) = u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, ← hL₁₁_inv_sq, mulVec_mulVec, dotProduct_comm]
      rw [hdot, schurComplementScalar_def]
      ring
    rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
    change fromBlocks (L₁₁ * L₁₁ᵀ + 0 * 0)
        (L₁₁ * (replicateRow Unit (L₁₁⁻¹ *ᵥ u))ᵀ + 0 * (of fun _ _ ↦ Real.sqrt v)ᵀ)
        (replicateRow Unit (L₁₁⁻¹ *ᵥ u) * L₁₁ᵀ + (of fun _ _ ↦ Real.sqrt v) * 0)
        (replicateRow Unit (L₁₁⁻¹ *ᵥ u) * (replicateRow Unit (L₁₁⁻¹ *ᵥ u))ᵀ +
          (of fun _ _ ↦ Real.sqrt v) * (of fun _ _ ↦ Real.sqrt v)ᵀ) = blockBorder A₁₁ u s
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [hL₁₁_mul, h12, h21, h22, ← blockBorder_def]
  have hgram : (L_b.reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p)) *
      (L_b.reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p))ᵀ =
      (blockBorder A₁₁ u s).reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p) := by
    rw [transpose_reindex, reindex_apply, reindex_apply, reindex_apply,
      submatrix_mul_equiv _ _ _ (TauCeti.finSumUnitEquiv p).symm, hgram_b]
  have hpd := (posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
    (TauCeti.finSumUnitEquiv p).symm.injective
  exact (hpd.eq_cholesky_of_isPosDiagLowerTriangular hre_tri hgram).symm

/-- Explicit inverse of the bordered Cholesky factor on `Fin (p + 1)`:
the border row of the inverse is `-(Real.sqrt v)⁻¹ • (A₁₁⁻¹ *ᵥ u)` and the `(2,2)` corner is
`(Real.sqrt v)⁻¹`, where `v = schurComplementScalar A₁₁ u s`. -/
theorem cholesky_blockBorder_inv {A₁₁ : Matrix (Fin p) (Fin p) ℝ} (hA₁₁ : A₁₁.PosDef)
    (u : Fin p → ℝ) {s : ℝ} (hv : 0 < schurComplementScalar A₁₁ u s) :
    ((TauCeti.cholesky
      ⟨⟨(blockBorder A₁₁ u s).reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p),
        isHermitian_iff_isSelfAdjoint.mp
          ((posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
            (TauCeti.finSumUnitEquiv p).symm.injective).isHermitian⟩,
        (posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
          (TauCeti.finSumUnitEquiv p).symm.injective⟩).val)⁻¹ =
      (fromBlocks
        (TauCeti.cholesky ⟨⟨A₁₁, isHermitian_iff_isSelfAdjoint.mp hA₁₁.isHermitian⟩, hA₁₁⟩).val⁻¹
        0
        (replicateRow Unit
          (-((Real.sqrt (schurComplementScalar A₁₁ u s))⁻¹ • (A₁₁⁻¹ *ᵥ u))))
        (of fun _ _ ↦ (Real.sqrt (schurComplementScalar A₁₁ u s))⁻¹)).reindex
        (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p) := by
  let L₁₁ :=
    (TauCeti.cholesky ⟨⟨A₁₁, isHermitian_iff_isSelfAdjoint.mp hA₁₁.isHermitian⟩, hA₁₁⟩).val
  let v := schurComplementScalar A₁₁ u s
  have hL₁₁_tri : L₁₁.IsPosDiagLowerTriangular := hA₁₁.cholesky_isPosDiagLowerTriangular
  have hL₁₁_inv_sq : (L₁₁⁻¹)ᵀ * L₁₁⁻¹ = A₁₁⁻¹ := hA₁₁.cholesky_inv_mul_transpose_inv.symm
  have hsqrt_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hD_inv : (of fun _ _ : Unit ↦ Real.sqrt v)⁻¹ =
      of fun _ _ : Unit ↦ (Real.sqrt v)⁻¹ := by
    refine inv_eq_right_inv ?_
    ext _ _
    simp [Matrix.mul_apply, mul_inv_cancel₀ hsqrt_ne]
  have hD_unit : IsUnit (of fun _ _ : Unit ↦ Real.sqrt v) :=
    ⟨⟨of fun _ _ ↦ Real.sqrt v, of fun _ _ ↦ (Real.sqrt v)⁻¹,
      by ext _ _; simp [Matrix.mul_apply, mul_inv_cancel₀ hsqrt_ne],
      by ext _ _; simp [Matrix.mul_apply, inv_mul_cancel₀ hsqrt_ne]⟩, rfl⟩
  have hrow : -((of fun _ _ : Unit ↦ Real.sqrt v)⁻¹ *
      replicateRow Unit (L₁₁⁻¹ *ᵥ u) * L₁₁⁻¹) =
      replicateRow Unit (-((Real.sqrt v)⁻¹ • (A₁₁⁻¹ *ᵥ u))) := by
    ext _ j
    rw [hD_inv, Matrix.neg_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_unique, of_apply,
      ← replicateRow_vecMul, replicateRow_apply, ← mulVec_transpose, mulVec_mulVec, hL₁₁_inv_sq,
      replicateRow_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [cholesky_blockBorder hA₁₁ u hv, inv_reindex,
    inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true hL₁₁_tri.isUnit hD_unit),
    hrow, hD_inv]

/-- Right-inverse identity for the bordered Cholesky factor and its explicit bordered inverse on
`Fin (p + 1)`. -/
theorem cholesky_blockBorder_mul_inv {A₁₁ : Matrix (Fin p) (Fin p) ℝ} (hA₁₁ : A₁₁.PosDef)
    (u : Fin p → ℝ) {s : ℝ} (hv : 0 < schurComplementScalar A₁₁ u s) :
    (TauCeti.cholesky
      ⟨⟨(blockBorder A₁₁ u s).reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p),
        isHermitian_iff_isSelfAdjoint.mp
          ((posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
            (TauCeti.finSumUnitEquiv p).symm.injective).isHermitian⟩,
        (posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
          (TauCeti.finSumUnitEquiv p).symm.injective⟩).val *
      (fromBlocks
        (TauCeti.cholesky ⟨⟨A₁₁, isHermitian_iff_isSelfAdjoint.mp hA₁₁.isHermitian⟩, hA₁₁⟩).val⁻¹
        0
        (replicateRow Unit
          (-((Real.sqrt (schurComplementScalar A₁₁ u s))⁻¹ • (A₁₁⁻¹ *ᵥ u))))
        (of fun _ _ ↦ (Real.sqrt (schurComplementScalar A₁₁ u s))⁻¹)).reindex
        (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p) = 1 := by
  let hpd := (posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
    (TauCeti.finSumUnitEquiv p).symm.injective
  rw [← cholesky_blockBorder_inv hA₁₁ u hv]
  exact hpd.cholesky_isPosDiagLowerTriangular.mul_inv

/-- Connecting the bordered Cholesky inverse with `Matrix.blockBorderInv`:
`B⁻¹ = (L_b⁻¹)ᵀ * L_b⁻¹ = blockBorderInv A₁₁ u (schurComplementScalar A₁₁ u s)` (after reindexing
along `TauCeti.finSumUnitEquiv p`). -/
theorem inv_blockBorder_eq_cholesky_transpose_inv_mul_inv
    {A₁₁ : Matrix (Fin p) (Fin p) ℝ} (hA₁₁ : A₁₁.PosDef)
    (u : Fin p → ℝ) {s : ℝ} (hv : 0 < schurComplementScalar A₁₁ u s) :
    let B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      (blockBorder A₁₁ u s).reindex (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p)
    let hB : B.PosDef :=
      (posDef_blockBorder_iff.mpr ⟨hA₁₁, hv⟩).submatrix
        (TauCeti.finSumUnitEquiv p).symm.injective
    let L := (TauCeti.cholesky ⟨⟨B, isHermitian_iff_isSelfAdjoint.mp hB.isHermitian⟩, hB⟩).val
    B⁻¹ = (L⁻¹)ᵀ * L⁻¹ ∧
      (L⁻¹)ᵀ * L⁻¹ =
        (blockBorderInv A₁₁ u (schurComplementScalar A₁₁ u s)).reindex
          (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p) := by
  intro B hB L
  have h1 : B⁻¹ = (L⁻¹)ᵀ * L⁻¹ := hB.cholesky_inv_mul_transpose_inv
  have hsymm : A₁₁.IsSymm := isHermitian_iff_isSymm.mp hA₁₁.isHermitian
  have hdet : IsUnit A₁₁.det := (isUnit_iff_isUnit_det A₁₁).mp hA₁₁.isUnit
  have h2 : B⁻¹ =
      (blockBorderInv A₁₁ u (schurComplementScalar A₁₁ u s)).reindex
        (TauCeti.finSumUnitEquiv p) (TauCeti.finSumUnitEquiv p) := by
    dsimp only [B]
    rw [inv_reindex, inv_blockBorder_of_isSymm hsymm hdet u hv.ne',
      ← blockBorderInv_eq_blockBorder_of_isSymm hsymm]
  exact ⟨h1, h1.symm.trans h2⟩

end BlockBorderCholesky

/-! ### 7. Non-Vacuity and Sharpness Witnesses on `Fin 1 ⊕ Fin 1` and `Fin 2` -/

section Witnesses

/-- Concrete positive-definite `2 × 2` block matrix `[[4, 2], [2, 10]]` on `Fin 1 ⊕ Fin 1`
exhibiting `blockCholesky = [[2, 0], [1, 3]]`, Schur complement `[[9]]`, agreement with
`TauCeti.cholesky` on `Fin 2`, and exact inverse `[[1/2, 0], [-1/6, 1/3]]`. -/
theorem blockCholesky_fin_two_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![10]]
    let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks A B Bᵀ D
    ∃ hS : S.PosDef,
      blockCholesky hS =
          fromBlocks (Matrix.of ![![2]]) 0 (Matrix.of ![![1]]) (Matrix.of ![![3]]) ∧
        S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ = Matrix.of ![![9]] ∧
        (TauCeti.cholesky
          ⟨⟨S.reindex finSumFinEquiv finSumFinEquiv,
            isHermitian_iff_isSelfAdjoint.mp
              (hS.submatrix finSumFinEquiv.symm.injective).isHermitian⟩,
            hS.submatrix finSumFinEquiv.symm.injective⟩).val =
          Matrix.of ![![2, 0], ![1, 3]] ∧
        (blockCholesky hS)⁻¹ =
          fromBlocks (Matrix.of ![![1 / 2]]) 0 (Matrix.of ![![-1 / 6]])
            (Matrix.of ![![1 / 3]]) := by
  intro A B D S
  have hA_diag : A = diagonal (fun _ ↦ (4 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [A]
  have hA : A.PosDef := by
    rw [hA_diag, posDef_diagonal_iff]
    intro _; norm_num
  have hAinv : A⁻¹ = Matrix.of ![![(1 / 4 : ℝ)]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply]
  have hschur_eq : D - Bᴴ * A⁻¹ * B = Matrix.of ![![9]] := by
    ext i j; fin_cases i; fin_cases j
    simp [B, D, hAinv, Matrix.mul_apply]; norm_num
  have hschur_diag : (D - Bᴴ * A⁻¹ * B) = diagonal (fun _ ↦ (9 : ℝ)) := by
    rw [hschur_eq]; ext i j; fin_cases i; fin_cases j; simp
  have hschur_pd : (D - Bᴴ * A⁻¹ * B).PosDef := by
    rw [hschur_diag, posDef_diagonal_iff]
    intro _; norm_num
  have hS : S.PosDef := by
    rw [show S = fromBlocks A B Bᴴ D by simp [S]]
    exact posDef_fromBlocks_iff.mpr ⟨hA, hschur_pd⟩
  have hL₁₁ : (blockCholesky hS).toBlocks₁₁ = Matrix.of ![![2]] := by
    rw [toBlocks₁₁_blockCholesky]
    refine (PosDef.eq_cholesky_of_isPosDiagLowerTriangular
      (hS.submatrix Sum.inl_injective) ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩ ?_).symm
    · fin_cases i; fin_cases j; simp at hij
    · fin_cases i; norm_num
    · ext i j; fin_cases i; fin_cases j
      simp [S, A, Matrix.mul_apply]; norm_num
  have hL₂₂ : (blockCholesky hS).toBlocks₂₂ = Matrix.of ![![3]] := by
    rw [toBlocks₂₂_blockCholesky]
    refine (PosDef.eq_cholesky_of_isPosDiagLowerTriangular
      hS.schurComplement_toBlocks₁₁ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩ ?_).symm
    · fin_cases i; fin_cases j; simp at hij
    · fin_cases i; norm_num
    · ext i j; fin_cases i; fin_cases j
      simp [S, B, D, hAinv, Matrix.mul_apply]; norm_num
  have hL₁₁_inv : (blockCholesky hS).toBlocks₁₁⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    rw [hL₁₁]
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hL₂₂_inv : (blockCholesky hS).toBlocks₂₂⁻¹ = Matrix.of ![![(1 / 3 : ℝ)]] := by
    rw [hL₂₂]
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hL₂₁ : (blockCholesky hS).toBlocks₂₁ = Matrix.of ![![1]] := by
    rw [toBlocks₂₁_blockCholesky, hL₁₁_inv]
    ext i j; fin_cases i; fin_cases j
    simp [S, B, Matrix.mul_apply]
  have hblk_chol : blockCholesky hS =
      fromBlocks (Matrix.of ![![2]]) 0 (Matrix.of ![![1]]) (Matrix.of ![![3]]) := by
    conv_lhs => rw [← fromBlocks_toBlocks (blockCholesky hS)]
    rw [hL₁₁, toBlocks₁₂_blockCholesky, hL₂₁, hL₂₂]
  have hschur_blocks : S.toBlocks₂₂ - S.toBlocks₂₁ * S.toBlocks₁₁⁻¹ * S.toBlocks₁₂ =
      Matrix.of ![![9]] := by
    simpa [S] using hschur_eq
  have htau : (TauCeti.cholesky
      ⟨⟨S.reindex finSumFinEquiv finSumFinEquiv,
        isHermitian_iff_isSelfAdjoint.mp
          (hS.submatrix finSumFinEquiv.symm.injective).isHermitian⟩,
        hS.submatrix finSumFinEquiv.symm.injective⟩).val =
      Matrix.of ![![2, 0], ![1, 3]] := by
    rw [cholesky_reindex_finSumFinEquiv hS, hblk_chol]
    have hs0 : (finSumFinEquiv.symm (0 : Fin 2) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := by decide
    have hs1 : (finSumFinEquiv.symm (1 : Fin 2) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reindex_apply, hs0, hs1]
  have hinv_chol : (blockCholesky hS)⁻¹ =
      fromBlocks (Matrix.of ![![1 / 2]]) 0 (Matrix.of ![![-1 / 6]]) (Matrix.of ![![1 / 3]]) := by
    rw [blockCholesky_inv hS, hL₁₁_inv, hL₂₂_inv, hL₂₁]
    congr 1
    ext i j; fin_cases i; fin_cases j
    simp; norm_num
  exact ⟨hS, hblk_chol, hschur_blocks, htau, hinv_chol⟩

/-- Sharpness witness: when the Schur complement `D - Bᵀ * A⁻¹ * B` is zero (`D = [[1]]`),
`fromBlocks A B Bᵀ D` fails `PosDef` even though both diagonal blocks `A = [[4]]` and `D = [[1]]`
are positive definite. -/
theorem not_posDef_fromBlocks_of_schurComplement_nonpos_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    A.PosDef ∧ D.PosDef ∧ ¬ (fromBlocks A B Bᵀ D).PosDef := by
  intro A B D
  have hA : A.PosDef := by
    rw [show A = diagonal (fun _ ↦ (4 : ℝ)) by ext i j; fin_cases i; fin_cases j; simp [A],
      posDef_diagonal_iff]
    intro _; norm_num
  have hD : D.PosDef := by
    rw [show D = diagonal (fun _ ↦ (1 : ℝ)) by ext i j; fin_cases i; fin_cases j; simp [D],
      posDef_diagonal_iff]
    intro _; norm_num
  have hAinv : A⁻¹ = Matrix.of ![![(1 / 4 : ℝ)]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply]
  have hnot : ¬ (D - Bᴴ * A⁻¹ * B).PosDef := by
    intro hpd
    have hpos : (0 : ℝ) < (D - Bᴴ * A⁻¹ * B) 0 0 := hpd.diag_pos
    simp [B, D, hAinv, Matrix.mul_apply] at hpos
    norm_num at hpos
  refine ⟨hA, hD, fun h ↦ hnot ?_⟩
  rw [show fromBlocks A B Bᵀ D = fromBlocks A B Bᴴ D by simp] at h
  exact (posDef_fromBlocks_iff.mp h).2

end Witnesses

end Matrix
