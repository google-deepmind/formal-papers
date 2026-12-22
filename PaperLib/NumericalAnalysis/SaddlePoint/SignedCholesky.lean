module

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Signed Cholesky Factorizations, Equality-Constrained KKT Systems, and Rank-Revealing Reductions

Reusable numerical linear algebra and quadratic optimization infrastructure for indefinite KKT
systems and rank-revealing factorizations over `ℝ`:

1. **Signed signature matrix (`Matrix.signedDiag`)**: `diag(I, -I)` symmetry, involutivity,
   invertibility, and signed dot-product action.
2. **Equality-constrained KKT matrix & Schur complement (`Matrix.kktMatrix`,
   `Matrix.kktTopLeftSchur`, `Matrix.kktProjectedInv`)**: symmetry, nonsingularity, block
   inverse, and PSD property of `Q⁻¹ - Q⁻¹ Eᵀ (E Q⁻¹ Eᵀ)⁻¹ E Q⁻¹` and `G * kktProjectedInv * Gᵀ`.
3. **Canonical signed Cholesky factorization (`Matrix.signedChol`)**: `TauCeti.PosDefMatrix`
   conversion, `signedChol hQ hE`, invertibility, lower triangularity and positive diagonal under
   `finSumFinEquiv`, and `Λ * signedDiag * Λᵀ = kktMatrix Q E`.
4. **Signed Gramians & equality-constrained QP optimality**: invertibility of signed factors,
   `G * kktProjectedInv Q E * Gᵀ = M_u * M_uᵀ - M_xi * M_xiᵀ`, KKT optimality, uniqueness, and
   dual optimal value identity.
5. **Rank-revealing reduction & witnesses**: `ker Fᵀ` basis extension (`J * F = fromRows Dbar 0`
   with `Dbar.HasFullRowRank`) and `Fin 2` + `Fin 1` / rank-1 witnesses.

## Main declarations

- Signed signature matrix: `Matrix.signedDiag`, `Matrix.signedDiag_def`,
  `Matrix.signedDiag_apply₁₁`–`₂₂`, `Matrix.signedDiag_transpose`, `Matrix.isSymm_signedDiag`,
  `Matrix.signedDiag_mul_signedDiag`, `Matrix.isUnit_signedDiag`, `Matrix.signedDiag_inv`,
  `Matrix.signedDiag_mulVec_sumElim`, `Matrix.dotProduct_signedDiag_mulVec_sumElim`.
- KKT matrix & Schur complement: `Matrix.kktMatrix`, `Matrix.kktMatrix_def`,
  `Matrix.kktMatrix_apply₁₁`–`₂₂`, `Matrix.kktMatrix_transpose`, `Matrix.isSymm_kktMatrix`,
  `Matrix.kktMatrix_mulVec_sumElim`, `Matrix.kktTopLeftSchur`, `Matrix.kktTopLeftSchur_def`,
  `Matrix.kktProjectedInv`, `Matrix.kktProjectedInv_def`, `Matrix.kktMatrix_mul_inv_blocks`,
  `Matrix.isUnit_kktMatrix_of_posDef`, `Matrix.kktMatrix_inv_eq`, `Matrix.isSymm_kktProjectedInv`,
  `Matrix.posSemidef_kktProjectedInv`, `Matrix.posSemidef_mul_kktProjectedInv_mul_transpose`.
- Signed Cholesky: `Matrix.toPosDefMatrix`, `Matrix.coe_toPosDefMatrix`,
  `Matrix.choleskyFactorOfPosDef`, `Matrix.choleskyFactorOfPosDef_def`,
  `Matrix.isLowerTriangular_choleskyFactorOfPosDef`, `Matrix.choleskyFactorOfPosDef_diag_pos`,
  `Matrix.isUnit_choleskyFactorOfPosDef`, `Matrix.choleskyFactorOfPosDef_mul_transpose`,
  `Matrix.signedChol`, `Matrix.signedChol_def`, `Matrix.signedChol_apply₁₁`–`₂₂`,
  `Matrix.isUnit_signedChol`, `Matrix.isLowerTriangular_signedChol_reindex`,
  `Matrix.signedChol_reindex_diag_pos`, `Matrix.signedChol_mul_signedDiag_mul_transpose`,
  `Matrix.inv_kktMatrix_eq_of_factor`, `Matrix.inv_transpose_mul_signedDiag_mul_inv_signedChol`.
- Signed Gramians, QP optimality, reduction & witnesses:
  `Matrix.isUnit_of_mul_signedDiag_mul_transpose_eq_kktMatrix`,
  `Matrix.signed_gramian_eq_of_kktMatrix_factor`, `Matrix.eqConQP_isMin_iff_kktMatrix`,
  `Matrix.eqConQP_unique_of_kktMatrix`, `Matrix.eqConQP_min_val_eq`,
  `Matrix.exists_isUnit_mul_eq_fromRows_zero`, `Matrix.exists_signedChol_witness`,
  `Matrix.exists_rankRevealing_fin_two_witness`.

## References

* Alberto Zaupa, Samuel Erickson, Mikael Johansson, *DAOCP: a dual active set solver for optimal
  control problems*, arXiv:2609.33451 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Signed Signature Matrix -/

section SignedDiag

variable (ι κ : Type*) [DecidableEq ι] [DecidableEq κ]

/-- Block diagonal signature matrix `diag(I_ι, -I_κ)` on `ι ⊕ κ`. -/
def signedDiag : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 0 (-1)

/-- Definitional unfolding of `Matrix.signedDiag`. -/
theorem signedDiag_def : signedDiag ι κ = fromBlocks 1 0 0 (-1) := by rfl

@[simp, grind =] theorem signedDiag_apply₁₁ (i j : ι) :
    signedDiag ι κ (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [signedDiag_def, Matrix.one_apply]

@[simp, grind =] theorem signedDiag_apply₁₂ (i : ι) (j : κ) :
    signedDiag ι κ (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem signedDiag_apply₂₁ (i : κ) (j : ι) :
    signedDiag ι κ (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem signedDiag_apply₂₂ (i j : κ) :
    signedDiag ι κ (Sum.inr i) (Sum.inr j) = if i = j then -1 else 0 := by
  simp only [signedDiag_def, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The signature matrix `signedDiag ι κ` equals its own transpose. -/
@[simp] theorem signedDiag_transpose : (signedDiag ι κ)ᵀ = signedDiag ι κ := by
  ext (i | i) (j | j) <;> simp [eq_comm]

/-- The signature matrix `signedDiag ι κ` is symmetric. -/
theorem isSymm_signedDiag : (signedDiag ι κ).IsSymm := signedDiag_transpose ι κ

/-- The signature matrix `signedDiag ι κ` squares to the identity matrix. -/
@[simp] theorem signedDiag_mul_signedDiag [Fintype ι] [Fintype κ] :
    signedDiag ι κ * signedDiag ι κ = 1 := by
  rw [signedDiag_def, fromBlocks_multiply]; simp [fromBlocks_one]

/-- The signature matrix `signedDiag ι κ` is invertible. -/
theorem isUnit_signedDiag [Fintype ι] [Fintype κ] : IsUnit (signedDiag ι κ) :=
  ⟨⟨signedDiag ι κ, signedDiag ι κ,
    signedDiag_mul_signedDiag ι κ, signedDiag_mul_signedDiag ι κ⟩, rfl⟩

/-- The signature matrix `signedDiag ι κ` is its own inverse. -/
@[simp] theorem signedDiag_inv [Fintype ι] [Fintype κ] : (signedDiag ι κ)⁻¹ = signedDiag ι κ :=
  Matrix.inv_eq_left_inv (signedDiag_mul_signedDiag ι κ)

/-- Action of `signedDiag ι κ` on a block vector `Sum.elim x y`. -/
theorem signedDiag_mulVec_sumElim [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    signedDiag ι κ *ᵥ Sum.elim x y = Sum.elim x (-y) := by
  rw [signedDiag_def, fromBlocks_mulVec]; simp [neg_mulVec]

/-- Signed quadratic form induced by `signedDiag ι κ`. -/
theorem dotProduct_signedDiag_mulVec_sumElim [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ) :
    Sum.elim x y ⬝ᵥ (signedDiag ι κ *ᵥ Sum.elim x y) = x ⬝ᵥ x - y ⬝ᵥ y := by
  simp [signedDiag_mulVec_sumElim, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

end SignedDiag

/-! ### 2. Equality-Constrained KKT Matrix and Schur-Complement Inverse -/

section KKTMatrix

variable {ι κ : Type*}

/-- Symmetric equality-constrained KKT matrix `[[Q, Eᵀ], [E, 0]]` on `ι ⊕ κ`. -/
def kktMatrix (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks Q Eᵀ E 0

/-- Definitional unfolding of `Matrix.kktMatrix`. -/
theorem kktMatrix_def (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) :
    kktMatrix Q E = fromBlocks Q Eᵀ E 0 := by rfl

@[simp, grind =] theorem kktMatrix_apply₁₁ (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) (i j : ι) :
    kktMatrix Q E (Sum.inl i) (Sum.inl j) = Q i j := by rfl

@[simp, grind =] theorem kktMatrix_apply₁₂ (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) (i : ι) (j : κ) :
    kktMatrix Q E (Sum.inl i) (Sum.inr j) = E j i := by rfl

@[simp, grind =] theorem kktMatrix_apply₂₁ (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) (i : κ) (j : ι) :
    kktMatrix Q E (Sum.inr i) (Sum.inl j) = E i j := by rfl

@[simp, grind =] theorem kktMatrix_apply₂₂ (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) (i j : κ) :
    kktMatrix Q E (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Transposing `kktMatrix Q E` transposes `Q`. -/
@[simp] theorem kktMatrix_transpose (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) :
    (kktMatrix Q E)ᵀ = kktMatrix Qᵀ E := by ext (i | i) (j | j) <;> rfl

/-- If `Q` is symmetric, then `kktMatrix Q E` is symmetric. -/
theorem isSymm_kktMatrix {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (E : Matrix κ ι ℝ) :
    (kktMatrix Q E).IsSymm := by rw [Matrix.IsSymm, kktMatrix_transpose, hQ.eq]

/-- Block matrix-vector action of `kktMatrix Q E` on `Sum.elim x ξ`. -/
theorem kktMatrix_mulVec_sumElim [Fintype ι] [Fintype κ] (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ)
    (x : ι → ℝ) (ξ : κ → ℝ) :
    kktMatrix Q E *ᵥ Sum.elim x ξ = Sum.elim (Q *ᵥ x + Eᵀ *ᵥ ξ) (E *ᵥ x) := by
  rw [kktMatrix_def, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Top-left Schur complement `E * Q⁻¹ * Eᵀ` associated with `kktMatrix Q E`. -/
noncomputable def kktTopLeftSchur [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (E : Matrix κ ι ℝ) : Matrix κ κ ℝ := E * Q⁻¹ * Eᵀ

/-- Definitional unfolding of `Matrix.kktTopLeftSchur`. -/
theorem kktTopLeftSchur_def [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) :
    kktTopLeftSchur Q E = E * Q⁻¹ * Eᵀ := by rfl

/-- Projected primal inverse block `Q⁻¹ - Q⁻¹ * Eᵀ * (E * Q⁻¹ * Eᵀ)⁻¹ * E * Q⁻¹`. -/
noncomputable def kktProjectedInv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  Q⁻¹ - Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹

/-- Definitional unfolding of `Matrix.kktProjectedInv`. -/
theorem kktProjectedInv_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (E : Matrix κ ι ℝ) :
    kktProjectedInv Q E = Q⁻¹ - Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹ := by rfl

end KKTMatrix

section KKTInverse

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Explicit right-inverse multiplication identity for `kktMatrix Q E` whenever `Q` and
`kktTopLeftSchur Q E` are invertible. -/
theorem kktMatrix_mul_inv_blocks {Q : Matrix ι ι ℝ} {E : Matrix κ ι ℝ}
    (hQ : IsUnit Q) (hS : IsUnit (kktTopLeftSchur Q E)) :
    kktMatrix Q E *
      fromBlocks (kktProjectedInv Q E) (Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹)
        ((kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹) (-(kktTopLeftSchur Q E)⁻¹) = 1 := by
  have hQ_mul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ)
  have hS_mul : kktTopLeftSchur Q E * (kktTopLeftSchur Q E)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((kktTopLeftSchur Q E).isUnit_iff_isUnit_det.mp hS)
  rw [kktMatrix_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kktProjectedInv_def, Matrix.mul_sub, hQ_mul]
    have ha : Q * (Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹) =
        (Q * Q⁻¹) * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹ := by simp only [Matrix.mul_assoc]
    rw [ha, hQ_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc, sub_add_cancel]
  · have ha : Q * (Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹) =
        (Q * Q⁻¹) * (Eᵀ * (kktTopLeftSchur Q E)⁻¹) := by simp only [Matrix.mul_assoc]
    rw [ha, hQ_mul, Matrix.one_mul, Matrix.mul_neg, add_neg_cancel]
  · rw [kktProjectedInv_def, Matrix.mul_sub, Matrix.zero_mul, add_zero]
    have ha : E * (Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹) =
        (kktTopLeftSchur Q E * (kktTopLeftSchur Q E)⁻¹) * E * Q⁻¹ := by
      rw [kktTopLeftSchur_def]; simp only [Matrix.mul_assoc]
    rw [ha, hS_mul, Matrix.one_mul, sub_self]
  · rw [Matrix.zero_mul, add_zero]
    have ha : E * (Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹) =
        kktTopLeftSchur Q E * (kktTopLeftSchur Q E)⁻¹ := by
      rw [kktTopLeftSchur_def]; simp only [Matrix.mul_assoc]
    rw [ha, hS_mul]

/-- If `Q` is positive definite and `E` has full row rank, then `kktMatrix Q E` is invertible. -/
theorem isUnit_kktMatrix_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {E : Matrix κ ι ℝ}
    (hE : E.HasFullRowRank) : IsUnit (kktMatrix Q E) := by
  have hmul := kktMatrix_mul_inv_blocks hQ.isUnit (hE.posDef_mul_inv_mul_transpose hQ).isUnit
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))

/-- Explicit block formula for `(kktMatrix Q E)⁻¹` when `Q.PosDef` and `E.HasFullRowRank`. -/
theorem kktMatrix_inv_eq {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {E : Matrix κ ι ℝ}
    (hE : E.HasFullRowRank) :
    (kktMatrix Q E)⁻¹ =
      fromBlocks (kktProjectedInv Q E) (Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹)
        ((kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹) (-(kktTopLeftSchur Q E)⁻¹) :=
  Matrix.inv_eq_right_inv
    (kktMatrix_mul_inv_blocks hQ.isUnit (hE.posDef_mul_inv_mul_transpose hQ).isUnit)

private theorem kktProjectedInv_mul_transpose {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {E : Matrix κ ι ℝ} (hE : E.HasFullRowRank) : kktProjectedInv Q E * Eᵀ = 0 := by
  have hS : IsUnit (kktTopLeftSchur Q E) := (hE.posDef_mul_inv_mul_transpose hQ).isUnit
  have hS_inv : (kktTopLeftSchur Q E)⁻¹ * kktTopLeftSchur Q E = 1 :=
    Matrix.nonsing_inv_mul _ ((kktTopLeftSchur Q E).isUnit_iff_isUnit_det.mp hS)
  rw [kktProjectedInv_def, Matrix.sub_mul]
  have ha : Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹ * Eᵀ =
      Q⁻¹ * Eᵀ * ((kktTopLeftSchur Q E)⁻¹ * kktTopLeftSchur Q E) := by
    rw [kktTopLeftSchur_def]; simp only [Matrix.mul_assoc]
  rw [ha, hS_inv, Matrix.mul_one, sub_self]

private theorem kktProjectedInv_eq_proj_mul_inv_mul_proj_transpose {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) {E : Matrix κ ι ℝ} (hE : E.HasFullRowRank) :
    let P : Matrix ι ι ℝ := 1 - Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E
    kktProjectedInv Q E = P * Q⁻¹ * Pᵀ := by
  intro P
  have hQinv_symm : Q⁻¹ᵀ = Q⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq
  have hS_symm : (kktTopLeftSchur Q E)⁻¹ᵀ = (kktTopLeftSchur Q E)⁻¹ := by
    rw [kktTopLeftSchur_def]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hE.posDef_mul_inv_mul_transpose hQ).inv.isHermitian.eq
  have hPQ : P * Q⁻¹ = kktProjectedInv Q E := by
    dsimp only [P]; rw [Matrix.sub_mul, Matrix.one_mul, kktProjectedInv_def]
  have hPt : Pᵀ = 1 - Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹ := by
    dsimp only [P]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQinv_symm, hS_symm, Matrix.mul_assoc]
  rw [hPQ, hPt, Matrix.mul_sub, Matrix.mul_one]
  have hzero : kktProjectedInv Q E * (Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E * Q⁻¹) = 0 := by
    simp only [← Matrix.mul_assoc, kktProjectedInv_mul_transpose hQ hE, Matrix.zero_mul]
  rw [hzero, sub_zero]

/-- Symmetry of `kktProjectedInv Q E` when `Q.PosDef` and `E.HasFullRowRank`. -/
theorem isSymm_kktProjectedInv {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {E : Matrix κ ι ℝ}
    (hE : E.HasFullRowRank) : (kktProjectedInv Q E).IsSymm := by
  have hQinv_symm : Q⁻¹ᵀ = Q⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq
  rw [kktProjectedInv_eq_proj_mul_inv_mul_proj_transpose hQ hE, Matrix.IsSymm,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQinv_symm,
    ← Matrix.mul_assoc]

/-- `kktProjectedInv Q E` is positive semidefinite when `Q.PosDef` and `E.HasFullRowRank`. -/
theorem posSemidef_kktProjectedInv {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {E : Matrix κ ι ℝ}
    (hE : E.HasFullRowRank) : (kktProjectedInv Q E).PosSemidef := by
  rw [kktProjectedInv_eq_proj_mul_inv_mul_proj_transpose hQ hE]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hQ.inv.posSemidef.mul_mul_conjTranspose_same (1 - Q⁻¹ * Eᵀ * (kktTopLeftSchur Q E)⁻¹ * E)

/-- For any `G : Matrix m ι ℝ`, `G * kktProjectedInv Q E * Gᵀ` is positive semidefinite
whenever `Q.PosDef` and `E.HasFullRowRank`. -/
theorem posSemidef_mul_kktProjectedInv_mul_transpose {m : Type*} [Finite m] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) {E : Matrix κ ι ℝ} (hE : E.HasFullRowRank) (G : Matrix m ι ℝ) :
    (G * kktProjectedInv Q E * Gᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_kktProjectedInv hQ hE).mul_mul_conjTranspose_same G

end KKTInverse

/-! ### 3. Canonical Signed Cholesky Factorization on `Fin n` and `Fin ρ` -/

section SignedCholesky

/-- Package a positive-definite `Fin p × Fin p` real matrix as a `TauCeti.PosDefMatrix p`. -/
def toPosDefMatrix {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    TauCeti.PosDefMatrix p :=
  ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩

/-- Definitional coercion of `toPosDefMatrix hA` back to `Matrix (Fin p) (Fin p) ℝ`. -/
@[simp] theorem coe_toPosDefMatrix {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    ((toPosDefMatrix hA).val : Matrix (Fin p) (Fin p) ℝ) = A := rfl

/-- Canonical lower-triangular Cholesky factor of a positive-definite `Fin p × Fin p` matrix. -/
noncomputable def choleskyFactorOfPosDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    Matrix (Fin p) (Fin p) ℝ := (TauCeti.cholesky (toPosDefMatrix hA)).val

/-- Definitional unfolding of `Matrix.choleskyFactorOfPosDef`. -/
theorem choleskyFactorOfPosDef_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    choleskyFactorOfPosDef hA = (TauCeti.cholesky (toPosDefMatrix hA)).val := by rfl

/-- The canonical Cholesky factor `choleskyFactorOfPosDef hA` is lower triangular. -/
theorem isLowerTriangular_choleskyFactorOfPosDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) : (choleskyFactorOfPosDef hA).IsLowerTriangular :=
  (TauCeti.cholesky (toPosDefMatrix hA)).property.1

/-- Every diagonal entry of `choleskyFactorOfPosDef hA` is strictly positive. -/
theorem choleskyFactorOfPosDef_diag_pos {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (i : Fin p) : 0 < choleskyFactorOfPosDef hA i i :=
  (TauCeti.cholesky (toPosDefMatrix hA)).property.2 i

/-- The canonical Cholesky factor `choleskyFactorOfPosDef hA` is invertible. -/
theorem isUnit_choleskyFactorOfPosDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    IsUnit (choleskyFactorOfPosDef hA) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_choleskyFactorOfPosDef hA)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (choleskyFactorOfPosDef_diag_pos hA i).ne'

/-- Reconstruction identity `L * Lᵀ = A` for `L = choleskyFactorOfPosDef hA`. -/
@[simp] theorem choleskyFactorOfPosDef_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) : choleskyFactorOfPosDef hA * (choleskyFactorOfPosDef hA)ᵀ = A :=
  TauCeti.cholesky_mul_transpose (toPosDefMatrix hA)

/-- Canonical signed Cholesky factor `fromBlocks L_Q 0 (E * L_Qᵀ⁻¹) L_S` of `kktMatrix Q E`. -/
noncomputable def signedChol {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) :
    Matrix (Fin n ⊕ Fin ρ) (Fin n ⊕ Fin ρ) ℝ :=
  let L_Q := choleskyFactorOfPosDef hQ
  let L_S := choleskyFactorOfPosDef (hE.posDef_mul_inv_mul_transpose hQ)
  fromBlocks L_Q 0 (E * L_Qᵀ⁻¹) L_S

/-- Definitional unfolding of `Matrix.signedChol`. -/
theorem signedChol_def {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) :
    signedChol hQ hE =
      fromBlocks (choleskyFactorOfPosDef hQ) 0 (E * (choleskyFactorOfPosDef hQ)ᵀ⁻¹)
        (choleskyFactorOfPosDef (hE.posDef_mul_inv_mul_transpose hQ)) := by rfl

@[simp, grind =] theorem signedChol_apply₁₁ {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) (i j : Fin n) :
    signedChol hQ hE (Sum.inl i) (Sum.inl j) = choleskyFactorOfPosDef hQ i j := by rfl

@[simp, grind =] theorem signedChol_apply₁₂ {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank)
    (i : Fin n) (j : Fin ρ) : signedChol hQ hE (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem signedChol_apply₂₁ {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank)
    (i : Fin ρ) (j : Fin n) :
    signedChol hQ hE (Sum.inr i) (Sum.inl j) =
      (E * (choleskyFactorOfPosDef hQ)ᵀ⁻¹) i j := by rfl

@[simp, grind =] theorem signedChol_apply₂₂ {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) (i j : Fin ρ) :
    signedChol hQ hE (Sum.inr i) (Sum.inr j) =
      choleskyFactorOfPosDef (hE.posDef_mul_inv_mul_transpose hQ) i j := by rfl

/-- The canonical signed Cholesky factor `signedChol hQ hE` is invertible. -/
theorem isUnit_signedChol {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) : IsUnit (signedChol hQ hE) := by
  rw [signedChol_def, isUnit_fromBlocks_zero₁₂]
  exact ⟨isUnit_choleskyFactorOfPosDef hQ,
    isUnit_choleskyFactorOfPosDef (hE.posDef_mul_inv_mul_transpose hQ)⟩

/-- Reindexing `signedChol hQ hE` by `finSumFinEquiv` yields a lower-triangular matrix. -/
theorem isLowerTriangular_signedChol_reindex {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) :
    ((signedChol hQ hE).reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular := by
  intro i j hij; have hlt : i < j := hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · rw [signedChol_apply₁₁]; rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
      Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hlt
    exact isLowerTriangular_choleskyFactorOfPosDef hQ (Fin.lt_def.mpr hlt)
  · exact signedChol_apply₁₂ hQ hE a b
  · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def,
      Fin.val_natAdd, Fin.val_castAdd] at hlt; omega
  · rw [signedChol_apply₂₂]; rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
      Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
    have hlt' : a < b := Fin.lt_def.mpr (by omega)
    exact isLowerTriangular_choleskyFactorOfPosDef (hE.posDef_mul_inv_mul_transpose hQ) hlt'

/-- Reindexing `signedChol hQ hE` by `finSumFinEquiv` yields strictly positive diagonal entries. -/
theorem signedChol_reindex_diag_pos {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) (i : Fin (n + ρ)) :
    0 < ((signedChol hQ hE).reindex finSumFinEquiv finSumFinEquiv) i i := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i; rw [finSumFinEquiv.symm_apply_apply]
  rcases x with a | a
  · rw [signedChol_apply₁₁]; exact choleskyFactorOfPosDef_diag_pos hQ a
  · rw [signedChol_apply₂₂]
    exact choleskyFactorOfPosDef_diag_pos (hE.posDef_mul_inv_mul_transpose hQ) a

/-- Signed Cholesky factorization identity `Λ * signedDiag (Fin n) (Fin ρ) * Λᵀ = kktMatrix Q E`. -/
theorem signedChol_mul_signedDiag_mul_transpose {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) :
    signedChol hQ hE * signedDiag (Fin n) (Fin ρ) * (signedChol hQ hE)ᵀ = kktMatrix Q E := by
  set L_Q := choleskyFactorOfPosDef hQ
  set L_S := choleskyFactorOfPosDef (hE.posDef_mul_inv_mul_transpose hQ)
  have hLQ_unit : IsUnit L_Q := isUnit_choleskyFactorOfPosDef hQ
  have hLQt_unit : IsUnit L_Qᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hLQ_mul_inv : L_Q * L_Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv L_Q (L_Q.isUnit_iff_isUnit_det.mp hLQ_unit)
  have hLQt_inv_mul : L_Qᵀ⁻¹ * L_Qᵀ = 1 :=
    Matrix.nonsing_inv_mul L_Qᵀ (L_Qᵀ.isUnit_iff_isUnit_det.mp hLQt_unit)
  have hQ_gram : L_Q * L_Qᵀ = Q := choleskyFactorOfPosDef_mul_transpose hQ
  have hS_gram : L_S * L_Sᵀ = E * Q⁻¹ * Eᵀ :=
    choleskyFactorOfPosDef_mul_transpose (hE.posDef_mul_inv_mul_transpose hQ)
  have hinvQ : L_Qᵀ⁻¹ * L_Q⁻¹ = Q⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv
    calc Q * (L_Qᵀ⁻¹ * L_Q⁻¹) = (L_Q * L_Qᵀ) * (L_Qᵀ⁻¹ * L_Q⁻¹) := by rw [hQ_gram]
      _ = L_Q * (L_Qᵀ * L_Qᵀ⁻¹) * L_Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv L_Qᵀ (L_Qᵀ.isUnit_iff_isUnit_det.mp hLQt_unit),
          Matrix.mul_one, hLQ_mul_inv]
  rw [signedChol_def, signedDiag_def, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, neg_zero, transpose_zero, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  rw [kktMatrix_def, fromBlocks_inj]
  refine ⟨hQ_gram, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hLQ_mul_inv, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hLQt_inv_mul, Matrix.mul_one]
  · calc E * L_Qᵀ⁻¹ * (L_Q⁻¹ * Eᵀ) + -L_S * L_Sᵀ
        = E * (L_Qᵀ⁻¹ * L_Q⁻¹) * Eᵀ - L_S * L_Sᵀ := by
          rw [Matrix.neg_mul]; simp only [Matrix.mul_assoc, sub_eq_add_neg]
      _ = E * Q⁻¹ * Eᵀ - E * Q⁻¹ * Eᵀ := by rw [hinvQ, hS_gram]
      _ = 0 := sub_self _

/-- Inverse factorization identity for `kktMatrix Q E` from any factor `L` satisfying
`L * signedDiag ι κ * Lᵀ = kktMatrix Q E`. -/
theorem inv_kktMatrix_eq_of_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Q : Matrix ι ι ℝ} {E : Matrix κ ι ℝ}
    {L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hL_unit : IsUnit L)
    (hL : L * signedDiag ι κ * Lᵀ = kktMatrix Q E) :
    Lᵀ⁻¹ * signedDiag ι κ * L⁻¹ = (kktMatrix Q E)⁻¹ := by
  have hLt_unit : IsUnit Lᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc kktMatrix Q E * (Lᵀ⁻¹ * signedDiag ι κ * L⁻¹)
      = (L * signedDiag ι κ * Lᵀ) * (Lᵀ⁻¹ * signedDiag ι κ * L⁻¹) := by rw [hL]
    _ = L * signedDiag ι κ * (Lᵀ * Lᵀ⁻¹) * signedDiag ι κ * L⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = L * (signedDiag ι κ * signedDiag ι κ) * L⁻¹ := by
        rw [Matrix.mul_nonsing_inv Lᵀ (Lᵀ.isUnit_iff_isUnit_det.mp hLt_unit), Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [signedDiag_mul_signedDiag, Matrix.mul_one,
        Matrix.mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL_unit)]

/-- Inverse factorization identity `Λᵀ⁻¹ * signedDiag (Fin n) (Fin ρ) * Λ⁻¹ = (kktMatrix Q E)⁻¹`
for `Λ = signedChol hQ hE`. -/
theorem inv_transpose_mul_signedDiag_mul_inv_signedChol {n ρ : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {E : Matrix (Fin ρ) (Fin n) ℝ} (hE : E.HasFullRowRank) :
    (signedChol hQ hE)ᵀ⁻¹ * signedDiag (Fin n) (Fin ρ) * (signedChol hQ hE)⁻¹ =
      (kktMatrix Q E)⁻¹ :=
  inv_kktMatrix_eq_of_factor (isUnit_signedChol hQ hE)
    (signedChol_mul_signedDiag_mul_transpose hQ hE)

end SignedCholesky

/-! ### 4. Signed Gramians and Equality-Constrained QP Optimality -/

section SignedGramianAndQP

variable {ι κ : Type*}

/-- Any factor `L` satisfying `L * signedDiag ι κ * Lᵀ = kktMatrix Q E` for `Q.PosDef` and
`E.HasFullRowRank` is invertible. -/
theorem isUnit_of_mul_signedDiag_mul_transpose_eq_kktMatrix [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {E : Matrix κ ι ℝ}
    (hE : E.HasFullRowRank) {L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hL : L * signedDiag ι κ * Lᵀ = kktMatrix Q E) : IsUnit L := by
  have hkkt : IsUnit (kktMatrix Q E).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kktMatrix_of_posDef hQ hE)
  have hdet : L.det * (signedDiag ι κ).det * L.det = (kktMatrix Q E).det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose] using congr_arg Matrix.det hL
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  rw [h0, zero_mul, zero_mul] at hdet
  exact (isUnit_iff_ne_zero.mp hkkt) hdet.symm

/-- Signed Gramian identity: if `L * signedDiag ι κ * Lᵀ = kktMatrix Q E` and
`L * fromRows M_uᵀ M_xiᵀ = fromRows Gᵀ 0`, then
`G * kktProjectedInv Q E * Gᵀ = M_u * M_uᵀ - M_xi * M_xiᵀ`. -/
theorem signed_gramian_eq_of_kktMatrix_factor {m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {E : Matrix κ ι ℝ}
    (hE : E.HasFullRowRank) {L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hL : L * signedDiag ι κ * Lᵀ = kktMatrix Q E) {M_u : Matrix m ι ℝ} {M_xi : Matrix m κ ℝ}
    {G : Matrix m ι ℝ} (hM : L * fromRows M_uᵀ M_xiᵀ = fromRows Gᵀ 0) :
    G * kktProjectedInv Q E * Gᵀ = M_u * M_uᵀ - M_xi * M_xiᵀ := by
  have hL_unit : IsUnit L := isUnit_of_mul_signedDiag_mul_transpose_eq_kktMatrix hQ hE hL
  have hinv_kkt : Lᵀ⁻¹ * signedDiag ι κ * L⁻¹ = (kktMatrix Q E)⁻¹ :=
    inv_kktMatrix_eq_of_factor hL_unit hL
  let B : Matrix (ι ⊕ κ) m ℝ := fromRows Gᵀ 0
  have hM_sol : fromRows M_uᵀ M_xiᵀ = L⁻¹ * B := by
    calc fromRows M_uᵀ M_xiᵀ = (L⁻¹ * L) * fromRows M_uᵀ M_xiᵀ := by
          rw [Matrix.nonsing_inv_mul L (L.isUnit_iff_isUnit_det.mp hL_unit), Matrix.one_mul]
      _ = L⁻¹ * B := by rw [Matrix.mul_assoc, hM]
  have hM_sol_t : (fromRows M_uᵀ M_xiᵀ)ᵀ = Bᵀ * Lᵀ⁻¹ := by
    rw [hM_sol, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have hLHS : Bᵀ * (kktMatrix Q E)⁻¹ * B = G * kktProjectedInv Q E * Gᵀ := by
    dsimp only [B]
    rw [kktMatrix_inv_eq hQ hE, transpose_fromRows, Matrix.transpose_transpose, transpose_zero,
      fromCols_mul_fromBlocks]
    simp only [Matrix.zero_mul, add_zero, fromCols_mul_fromRows, Matrix.mul_zero]
  have hRHS : Bᵀ * (Lᵀ⁻¹ * signedDiag ι κ * L⁻¹) * B = M_u * M_uᵀ - M_xi * M_xiᵀ := by
    have hassoc : Bᵀ * (Lᵀ⁻¹ * signedDiag ι κ * L⁻¹) * B =
        (Bᵀ * Lᵀ⁻¹) * signedDiag ι κ * (L⁻¹ * B) := by simp only [Matrix.mul_assoc]
    have hmid : fromCols M_u M_xi * signedDiag ι κ * fromRows M_uᵀ M_xiᵀ =
        M_u * M_uᵀ - M_xi * M_xiᵀ := by
      rw [signedDiag_def]
      simp [fromCols_mul_fromBlocks, fromCols_mul_fromRows, sub_eq_add_neg]
    rw [hassoc, ← hM_sol_t, ← hM_sol, transpose_fromRows]
    simpa only [Matrix.transpose_transpose] using hmid
  rw [← hLHS, ← hinv_kkt, hRHS]

private lemma eq_zero_of_forall_add_sq_nonneg {r c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * r + (1 / 2 : ℝ) * t ^ 2 * c) : r = 0 := by
  by_contra hr
  let d : ℝ := |c| + 1; have hd : 0 < d := by positivity
  have hc_lt : (1 / 2 : ℝ) * c - d < 0 := by
    have := le_abs_self c; have := abs_nonneg c; dsimp [d]; linarith
  have hsq : 0 < (r / d) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hr hd.ne')
  have hval := h (-r / d)
  have hrew : (-r / d) * r + (1 / 2 : ℝ) * (-r / d) ^ 2 * c =
      (r / d) ^ 2 * ((1 / 2 : ℝ) * c - d) := by field_simp [hd.ne']; ring
  rw [hrew] at hval
  linarith [mul_neg_of_pos_of_neg hsq hc_lt]

private lemma exists_transpose_mulVec_eq_of_forall_ker_dotProduct_eq_zero [Fintype ι] [Fintype κ]
    (E : Matrix κ ι ℝ) (v : ι → ℝ) (hv : ∀ d : ι → ℝ, E *ᵥ d = 0 → v ⬝ᵥ d = 0) :
    ∃ ξ : κ → ℝ, Eᵀ *ᵥ ξ = v := by
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Submodule.map e.toLinearMap (LinearMap.range Eᵀ.mulVecLin)
  obtain ⟨y, ⟨u, ⟨ξ, rfl⟩, rfl⟩, z, hz, hv_eq⟩ := K.exists_add_mem_mem_orthogonal (e v)
  let d : ι → ℝ := e.symm z
  have hvd : v = Eᵀ *ᵥ ξ + d := by
    apply e.injective; dsimp only [d]; rw [map_add, e.apply_symm_apply]; exact hv_eq
  have hEd : E *ᵥ d = 0 := by
    have hdot : ∀ η : κ → ℝ, (E *ᵥ d) ⬝ᵥ η = 0 := fun η ↦ by
      have horth : inner ℝ (e (Eᵀ *ᵥ η)) z = 0 :=
        (Submodule.mem_orthogonal K z).mp hz _ ⟨Eᵀ *ᵥ η, ⟨η, rfl⟩, rfl⟩
      have hinner : inner ℝ (e (Eᵀ *ᵥ η)) z = d ⬝ᵥ (Eᵀ *ᵥ η) := by
        rw [(e.apply_symm_apply z).symm]
        change inner ℝ (WithLp.toLp 2 (Eᵀ *ᵥ η)) (WithLp.toLp 2 d) = d ⬝ᵥ (Eᵀ *ᵥ η)
        rw [EuclideanSpace.inner_toLp_toLp]; simp
      rwa [hinner, dotProduct_mulVec, vecMul_transpose] at horth
    exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hdot (E *ᵥ d))
  have hdd : d ⬝ᵥ d = 0 := by
    have hdv : d = v - Eᵀ *ᵥ ξ := eq_sub_of_add_eq' hvd.symm
    calc d ⬝ᵥ d = (v - Eᵀ *ᵥ ξ) ⬝ᵥ d := by rw [← hdv]
      _ = v ⬝ᵥ d - (Eᵀ *ᵥ ξ) ⬝ᵥ d := by rw [sub_dotProduct]
      _ = 0 - ξ ⬝ᵥ (E *ᵥ d) := by
          rw [hv d hEd, dotProduct_comm (Eᵀ *ᵥ ξ) d, dotProduct_mulVec, vecMul_transpose,
            dotProduct_comm]
      _ = 0 := by rw [hEd, dotProduct_zero, sub_zero]
  have hd0 : d = 0 := dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hdd)
  exact ⟨ξ, by rw [hvd, hd0, add_zero]⟩

private lemma quad_obj_sub_of_isSymm [Fintype ι] {Q : Matrix ι ι ℝ} (hQ_symm : Q.IsSymm)
    (q x d : ι → ℝ) :
    ((1 / 2 : ℝ) * ((x + d) ⬝ᵥ (Q *ᵥ (x + d))) + q ⬝ᵥ (x + d)) -
      ((1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x) =
      (Q *ᵥ x + q) ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (Q *ᵥ d)) := by
  have hcross : x ⬝ᵥ (Q *ᵥ d) = d ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ_symm.eq, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add, hcross,
    add_dotProduct (Q *ᵥ x) q d, dotProduct_comm (Q *ᵥ x) d]
  ring

/-- Equality-constrained strictly convex QP optimality: for `Q.PosDef`, `x` minimizes
`(1 / 2) * (y ⬝ᵥ (Q *ᵥ y)) + q ⬝ᵥ y` over `{y | E *ᵥ y = b}` if and only if `E *ᵥ x = b` and
there exists a Lagrange multiplier `ξ` solving `kktMatrix Q E *ᵥ Sum.elim x ξ = Sum.elim (-q) b`. -/
theorem eqConQP_isMin_iff_kktMatrix [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (E : Matrix κ ι ℝ) (q : ι → ℝ) (b : κ → ℝ) (x : ι → ℝ) :
    (E *ᵥ x = b ∧ ∀ y : ι → ℝ, E *ᵥ y = b →
      (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x ≤
        (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + q ⬝ᵥ y) ↔
      E *ᵥ x = b ∧ ∃ ξ : κ → ℝ, kktMatrix Q E *ᵥ Sum.elim x ξ = Sum.elim (-q) b := by
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hQ.isHermitian.eq
  constructor
  · rintro ⟨hx, hmin⟩; refine ⟨hx, ?_⟩
    have hker : ∀ d : ι → ℝ, E *ᵥ d = 0 → -(Q *ᵥ x + q) ⬝ᵥ d = 0 := fun d hd ↦ by
      have h0 : (Q *ᵥ x + q) ⬝ᵥ d = 0 := by
        refine eq_zero_of_forall_add_sq_nonneg (c := d ⬝ᵥ (Q *ᵥ d)) fun t ↦ ?_
        have hfeas : E *ᵥ (x + t • d) = b := by
          rw [mulVec_add, mulVec_smul, hx, hd, smul_zero, add_zero]
        have hdiff := quad_obj_sub_of_isSymm hQ_symm q x (t • d)
        rw [dotProduct_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, smul_eq_mul] at hdiff
        linarith [hmin (x + t • d) hfeas]
      rw [neg_dotProduct, h0, neg_zero]
    obtain ⟨ξ, hξ⟩ := exists_transpose_mulVec_eq_of_forall_ker_dotProduct_eq_zero E
      (-(Q *ᵥ x + q)) hker
    refine ⟨ξ, ?_⟩; rw [kktMatrix_mulVec_sumElim, hx]; congr 1
    calc Q *ᵥ x + Eᵀ *ᵥ ξ = Q *ᵥ x + -(Q *ᵥ x + q) := by rw [hξ]
      _ = -q := by abel
  · rintro ⟨hx, ξ, hξ⟩; refine ⟨hx, fun y hy ↦ ?_⟩
    rw [kktMatrix_mulVec_sumElim] at hξ
    have hgrad : Q *ᵥ x + Eᵀ *ᵥ ξ = -q := funext fun i ↦ congr_fun hξ (Sum.inl i)
    have hdiff := quad_obj_sub_of_isSymm hQ_symm q x (y - x); rw [add_sub_cancel] at hdiff
    have hEd : E *ᵥ (y - x) = 0 := by rw [mulVec_sub, hy, hx, sub_self]
    have hlin : (Q *ᵥ x + q) ⬝ᵥ (y - x) = 0 := by
      have hq : Q *ᵥ x + q = -(Eᵀ *ᵥ ξ) := eq_neg_of_add_eq_zero_left (by
        calc (Q *ᵥ x + q) + Eᵀ *ᵥ ξ = (Q *ᵥ x + Eᵀ *ᵥ ξ) + q := by abel
          _ = -q + q := by rw [hgrad]
          _ = 0 := neg_add_cancel q)
      rw [hq, neg_dotProduct, dotProduct_comm (Eᵀ *ᵥ ξ), dotProduct_mulVec, vecMul_transpose,
        hEd, zero_dotProduct, neg_zero]
    have hquad : 0 ≤ (y - x) ⬝ᵥ (Q *ᵥ (y - x)) := by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (y - x)
    linarith

/-- Uniqueness of the KKT primal-dual pair `(x, ξ)` solving
`kktMatrix Q E *ᵥ Sum.elim x ξ = Sum.elim (-q) b` when `Q.PosDef` and `E.HasFullRowRank`. -/
theorem eqConQP_unique_of_kktMatrix [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {E : Matrix κ ι ℝ} (hE : E.HasFullRowRank) (q : ι → ℝ) (b : κ → ℝ)
    {x₁ x₂ : ι → ℝ} {ξ₁ ξ₂ : κ → ℝ}
    (h1 : kktMatrix Q E *ᵥ Sum.elim x₁ ξ₁ = Sum.elim (-q) b)
    (h2 : kktMatrix Q E *ᵥ Sum.elim x₂ ξ₂ = Sum.elim (-q) b) :
    x₁ = x₂ ∧ ξ₁ = ξ₂ := by
  classical
  obtain ⟨M, hM⟩ := isUnit_kktMatrix_of_posDef hQ hE
  have hinj : Function.Injective (kktMatrix Q E).mulVec := fun u v huv ↦ by
    rw [← hM] at huv
    have h' := congr_arg (fun w ↦ (↑M⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) *ᵥ w) huv
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using h'
  have hsum : Sum.elim x₁ ξ₁ = Sum.elim x₂ ξ₂ := hinj (h1.trans h2.symm)
  exact ⟨funext fun i ↦ congr_fun hsum (Sum.inl i), funext fun j ↦ congr_fun hsum (Sum.inr j)⟩

/-- Optimal value identity for the strictly convex equality-constrained quadratic program:
`(1 / 2) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x` equals
`-(1 / 2) * (Sum.elim q (-b) ⬝ᵥ ((kktMatrix Q E)⁻¹ *ᵥ Sum.elim q (-b)))`. -/
theorem eqConQP_min_val_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {E : Matrix κ ι ℝ} (hE : E.HasFullRowRank)
    (q : ι → ℝ) (b : κ → ℝ) {x : ι → ℝ}
    (hx : E *ᵥ x = b ∧ ∀ y : ι → ℝ, E *ᵥ y = b →
      (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x ≤
        (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + q ⬝ᵥ y) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x =
      -(1 / 2 : ℝ) * (Sum.elim q (-b) ⬝ᵥ ((kktMatrix Q E)⁻¹ *ᵥ Sum.elim q (-b))) := by
  obtain ⟨_, ξ, hξ⟩ := (eqConQP_isMin_iff_kktMatrix hQ E q b x).mp hx
  have hblk := hξ; rw [kktMatrix_mulVec_sumElim] at hblk
  have hgrad : Q *ᵥ x + Eᵀ *ᵥ ξ = -q := funext fun i ↦ congr_fun hblk (Sum.inl i)
  have hfeas : E *ᵥ x = b := funext fun j ↦ congr_fun hblk (Sum.inr j)
  have hxe : (Eᵀ *ᵥ ξ) ⬝ᵥ x = b ⬝ᵥ ξ := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hfeas, dotProduct_comm]
  have hQx : x ⬝ᵥ (Q *ᵥ x) = -(q ⬝ᵥ x) - b ⬝ᵥ ξ := by
    have hdot := congr_arg (fun w ↦ x ⬝ᵥ w) hgrad
    rw [dotProduct_add, dotProduct_neg, dotProduct_comm x (Eᵀ *ᵥ ξ), hxe, dotProduct_comm x q]
      at hdot; linarith
  have hsol : Sum.elim x ξ = -((kktMatrix Q E)⁻¹ *ᵥ Sum.elim q (-b)) := by
    have hneg : kktMatrix Q E *ᵥ Sum.elim x ξ = -Sum.elim q (-b) := by
      rw [hξ]; ext (i | j) <;> simp
    have hinv : (kktMatrix Q E)⁻¹ * kktMatrix Q E = 1 :=
      Matrix.nonsing_inv_mul _
        ((kktMatrix Q E).isUnit_iff_isUnit_det.mp (isUnit_kktMatrix_of_posDef hQ hE))
    calc Sum.elim x ξ = ((kktMatrix Q E)⁻¹ * kktMatrix Q E) *ᵥ Sum.elim x ξ := by
          rw [hinv, one_mulVec]
      _ = (kktMatrix Q E)⁻¹ *ᵥ (kktMatrix Q E *ᵥ Sum.elim x ξ) := by rw [mulVec_mulVec]
      _ = -((kktMatrix Q E)⁻¹ *ᵥ Sum.elim q (-b)) := by rw [hneg, mulVec_neg]
  have hdot_sum : Sum.elim q (-b) ⬝ᵥ Sum.elim x ξ = q ⬝ᵥ x - b ⬝ᵥ ξ := by
    simp [dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  calc (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + q ⬝ᵥ x
      = (1 / 2 : ℝ) * (Sum.elim q (-b) ⬝ᵥ Sum.elim x ξ) := by rw [hQx, hdot_sum]; ring
    _ = -(1 / 2 : ℝ) * (Sum.elim q (-b) ⬝ᵥ ((kktMatrix Q E)⁻¹ *ᵥ Sum.elim q (-b))) := by
        rw [hsol, dotProduct_neg]; ring

end SignedGramianAndQP

/-! ### 5. Rank-Revealing Left Reduction via Basis Extension on `ker Fᵀ` -/

section RankRevealing

/-- Every matrix `F : Matrix (Fin p) (Fin q) ℝ` admits a rank-revealing left reduction
`J * F = fromRows Dbar 0` with `pbar + σ = p`, `J` bijective (`Function.Bijective J.mulVec`), and
`Dbar` having full row rank. -/
theorem exists_isUnit_mul_eq_fromRows_zero {p q : ℕ} (F : Matrix (Fin p) (Fin q) ℝ) :
    ∃ (pbar σ : ℕ) (_ : pbar + σ = p)
      (J : Matrix (Fin pbar ⊕ Fin σ) (Fin p) ℝ)
      (Dbar : Matrix (Fin pbar) (Fin q) ℝ),
      Function.Bijective J.mulVec ∧ Dbar.HasFullRowRank ∧ J * F = fromRows Dbar 0 := by
  classical
  let K : Submodule ℝ (Fin p → ℝ) := LinearMap.ker Fᵀ.mulVecLin
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  let pbar : ℕ := Module.finrank ℝ W; let σ : ℕ := Module.finrank ℝ K
  have hdim : pbar + σ = p := by
    simpa only [pbar, σ, Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hKW.symm
  let bW : Module.Basis (Fin pbar) ℝ W := Module.finBasis ℝ W
  let bK : Module.Basis (Fin σ) ℝ K := Module.finBasis ℝ K
  let J₁ : Matrix (Fin pbar) (Fin p) ℝ := Matrix.of fun i l ↦ (bW i : Fin p → ℝ) l
  let J₂ : Matrix (Fin σ) (Fin p) ℝ := Matrix.of fun i l ↦ (bK i : Fin p → ℝ) l
  let J : Matrix (Fin pbar ⊕ Fin σ) (Fin p) ℝ := fromRows J₁ J₂
  let Dbar : Matrix (Fin pbar) (Fin q) ℝ := J₁ * F
  have hW_mem : ∀ c : Fin pbar → ℝ, (∑ i : Fin pbar, c i • (bW i : Fin p → ℝ)) ∈ W :=
    fun c ↦ W.sum_mem fun i _ ↦ W.smul_mem (c i) (bW i).property
  have hK_mem : ∀ c : Fin σ → ℝ, (∑ i : Fin σ, c i • (bK i : Fin p → ℝ)) ∈ K :=
    fun c ↦ K.sum_mem fun i _ ↦ K.smul_mem (c i) (bK i).property
  have hW_indep : ∀ c : Fin pbar → ℝ,
      (∑ i : Fin pbar, c i • (bW i : Fin p → ℝ)) = 0 → c = 0 := fun c hc ↦
    funext ((Fintype.linearIndependent_iff.mp bW.linearIndependent) c (Subtype.ext (by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using hc)))
  have hK_indep : ∀ c : Fin σ → ℝ,
      (∑ i : Fin σ, c i • (bK i : Fin p → ℝ)) = 0 → c = 0 := fun c hc ↦
    funext ((Fintype.linearIndependent_iff.mp bK.linearIndependent) c (Subtype.ext (by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using hc)))
  have hJ_vecMul_inj : Function.Injective J.vecMul := by
    have hker : ∀ c : Fin pbar ⊕ Fin σ → ℝ, c ᵥ* J = 0 → c = 0 := fun c hc ↦ by
      let u : Fin p → ℝ := ∑ i : Fin pbar, c (Sum.inl i) • (bW i : Fin p → ℝ)
      let v : Fin p → ℝ := ∑ j : Fin σ, c (Sum.inr j) • (bK j : Fin p → ℝ)
      have huv : u + v = 0 := by
        ext l; have hcl := congr_fun hc l; dsimp only [J] at hcl; rw [vecMul_fromRows] at hcl
        simpa only [u, v, J₁, J₂, Function.comp_apply, Pi.add_apply, Matrix.vecMul, dotProduct,
          Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hcl
      have huK : u ∈ K := (eq_neg_of_add_eq_zero_left huv) ▸ K.neg_mem (hK_mem _)
      have hu0 : u = 0 := (Submodule.mem_bot ℝ).mp
        (hKW.disjoint.eq_bot ▸ (⟨huK, hW_mem _⟩ : u ∈ K ⊓ W))
      have hv0 : v = 0 := by rwa [hu0, zero_add] at huv
      ext (i | j)
      · exact congr_fun (hW_indep _ hu0) i
      · exact congr_fun (hK_indep _ hv0) j
    intro c₁ c₂ hcc; change c₁ ᵥ* J = c₂ ᵥ* J at hcc
    exact sub_eq_zero.mp (hker (c₁ - c₂) (by rw [sub_vecMul, hcc, sub_self]))
  let e : Fin pbar ⊕ Fin σ ≃ Fin p := finSumFinEquiv.trans (finCongr hdim)
  let J' : Matrix (Fin p) (Fin p) ℝ := J.submatrix e.symm id
  have hJ'_vecMul_inj : Function.Injective J'.vecMul := by
    intro c₁ c₂ hc
    have h1 : ∀ c : Fin p → ℝ, c ᵥ* J' = (c ∘ e) ᵥ* J := fun c ↦ by
      ext l; simp only [J', Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
      refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change c₁ ᵥ* J' = c₂ ᵥ* J' at hc; rw [h1 c₁, h1 c₂] at hc
    have heq := hJ_vecMul_inj hc; ext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congr_fun heq (e.symm i)
  have hJ'_unit : IsUnit J' := Matrix.vecMul_injective_iff_isUnit.mp hJ'_vecMul_inj
  have hJ_bij : Function.Bijective J.mulVec := by
    have hrel : ∀ x : Fin p → ℝ, J' *ᵥ x = (J *ᵥ x) ∘ e.symm := fun x ↦ by ext i; rfl
    refine ⟨fun x₁ x₂ hx ↦ (Matrix.mulVec_injective_iff_isUnit.mpr hJ'_unit)
        (by rw [hrel, hrel, hx]), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hJ'_unit) (y ∘ e.symm)
    refine ⟨x, ?_⟩; ext i
    simpa only [hrel, Function.comp_apply, Equiv.symm_apply_apply] using congr_fun hx (e i)
  have hDbar_rank : Dbar.HasFullRowRank := by
    rw [hasFullRowRank_iff_transpose_mulVec_injective]
    have hker : ∀ c : Fin pbar → ℝ, Dbarᵀ *ᵥ c = 0 → c = 0 := fun c hc ↦ by
      have hmemK : J₁ᵀ *ᵥ c ∈ K := by
        change Fᵀ *ᵥ (J₁ᵀ *ᵥ c) = 0; rwa [mulVec_mulVec, ← Matrix.transpose_mul]
      have hsum_eq : J₁ᵀ *ᵥ c = ∑ i : Fin pbar, c i • (bW i : Fin p → ℝ) := by
        ext l; simp only [J₁, mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h0 : J₁ᵀ *ᵥ c = 0 := (Submodule.mem_bot ℝ).mp
        (hKW.disjoint.eq_bot ▸ (⟨hmemK, hsum_eq ▸ hW_mem c⟩ : J₁ᵀ *ᵥ c ∈ K ⊓ W))
      exact hW_indep c (hsum_eq.symm.trans h0)
    intro c₁ c₂ hcc; change Dbarᵀ *ᵥ c₁ = Dbarᵀ *ᵥ c₂ at hcc
    exact sub_eq_zero.mp (hker (c₁ - c₂) (by rw [mulVec_sub, hcc, sub_self]))
  have hJF : J * F = fromRows Dbar 0 := by
    rw [fromRows_mul]; congr 1; ext i j
    have hmem : Fᵀ *ᵥ (bK i : Fin p → ℝ) = 0 := (bK i).property
    simpa only [J₂, Matrix.mul_apply, Matrix.of_apply, mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.zero_apply, Pi.zero_apply, mul_comm] using congr_fun hmem j
  exact ⟨pbar, σ, hdim, J, Dbar, hJ_bij, hDbar_rank, hJF⟩

end RankRevealing

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` + `Fin 1` non-vacuity witness verifying `signedChol`,
`signedChol_mul_signedDiag_mul_transpose`, `isLowerTriangular_signedChol_reindex`,
`signedChol_reindex_diag_pos`, and `signed_gramian_eq_of_kktMatrix_factor`. -/
theorem exists_signedChol_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (E : Matrix (Fin 1) (Fin 2) ℝ)
      (hQ : Q.PosDef) (hE : E.HasFullRowRank)
      (G : Matrix (Fin 1) (Fin 2) ℝ) (M_u : Matrix (Fin 1) (Fin 2) ℝ)
      (M_xi : Matrix (Fin 1) (Fin 1) ℝ),
      let Λ := signedChol hQ hE
      Λ * signedDiag (Fin 2) (Fin 1) * Λᵀ = kktMatrix Q E ∧
      (Λ.reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular ∧
      (∀ i : Fin 3, 0 < (Λ.reindex finSumFinEquiv finSumFinEquiv) i i) ∧
      Λ * fromRows M_uᵀ M_xiᵀ = fromRows Gᵀ 0 ∧
      G * kktProjectedInv Q E * Gᵀ = M_u * M_uᵀ - M_xi * M_xiᵀ := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let E : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
  have hQ : Q.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hE : E.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y; refine ⟨![y 0, 0], ?_⟩; ext i
    have hi : i = 0 := Fin.eq_zero i; subst hi; simp [E, mulVec, dotProduct]
  let G : Matrix (Fin 1) (Fin 2) ℝ := !![3, 1]; let Λ := signedChol hQ hE
  let M : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ := Λ⁻¹ * fromRows Gᵀ 0
  let M_u : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun i j ↦ M (Sum.inl j) i
  let M_xi : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ M (Sum.inr j) i
  have hM_eq : fromRows M_uᵀ M_xiᵀ = M := by ext (i | i) j <;> rfl
  have hΛ_unit : IsUnit Λ := isUnit_signedChol hQ hE
  have hfac : Λ * fromRows M_uᵀ M_xiᵀ = fromRows Gᵀ 0 := by
    rw [hM_eq]
    calc Λ * (Λ⁻¹ * fromRows Gᵀ 0) = (Λ * Λ⁻¹) * fromRows Gᵀ 0 := (Matrix.mul_assoc _ _ _).symm
      _ = fromRows Gᵀ 0 := by
          rw [Matrix.mul_nonsing_inv Λ (Λ.isUnit_iff_isUnit_det.mp hΛ_unit), Matrix.one_mul]
  exact ⟨Q, E, hQ, hE, G, M_u, M_xi, signedChol_mul_signedDiag_mul_transpose hQ hE,
    isLowerTriangular_signedChol_reindex hQ hE, signedChol_reindex_diag_pos hQ hE, hfac,
    signed_gramian_eq_of_kktMatrix_factor hQ hE
      (signedChol_mul_signedDiag_mul_transpose hQ hE) hfac⟩

/-- Concrete `2 × 2` rank-1 witness for `exists_isUnit_mul_eq_fromRows_zero`, verifying that
`F = !![1, 1; 2, 2]` fails full row rank and every rank-revealing left reduction of `F` has
`pbar = 1` and `σ = 1`. -/
theorem exists_rankRevealing_fin_two_witness :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (pbar σ : ℕ) (_ : pbar + σ = 2)
      (J : Matrix (Fin pbar ⊕ Fin σ) (Fin 2) ℝ) (Dbar : Matrix (Fin pbar) (Fin 2) ℝ),
      ¬ F.HasFullRowRank ∧ pbar = 1 ∧ σ = 1 ∧
        Function.Bijective J.mulVec ∧ Dbar.HasFullRowRank ∧ J * F = fromRows Dbar 0 := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, 2]
  have hF : ¬ F.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]; intro hfull
    obtain ⟨x, hx⟩ := hfull ![0, 1]
    have h0 := congr_fun hx 0; have h1 := congr_fun hx 1
    simp only [F, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] at h0 h1; linarith
  obtain ⟨pbar, σ, hdim, J, Dbar, hJ, hDbar, hJF⟩ := exists_isUnit_mul_eq_fromRows_zero F
  have hpbar_ne : pbar ≠ 0 := by
    intro hp0
    have hJF0 : J * F = 0 := by
      rw [hJF]; ext (i | i) j
      · exact Fin.elim0 (hp0 ▸ i)
      · rfl
    have hFe0 : J *ᵥ (F *ᵥ ![1, 0]) = 0 := by rw [mulVec_mulVec, hJF0, zero_mulVec]
    have h0 := congr_fun (hJ.1 (hFe0.trans (mulVec_zero J).symm)) 0
    simp [F, mulVec, dotProduct] at h0
  have hσ_ne : σ ≠ 0 := by
    intro hσ0
    have hfrom_surj :
        Function.Surjective (fromRows Dbar (0 : Matrix (Fin σ) (Fin 2) ℝ)).mulVec := by
      intro y; obtain ⟨x, hx⟩ := hDbar.surjective_mulVec (fun i ↦ y (Sum.inl i))
      refine ⟨x, ?_⟩; rw [fromRows_mulVec]
      ext (i | i)
      · exact congr_fun hx i
      · exact Fin.elim0 (hσ0 ▸ i)
    apply hF; rw [hasFullRowRank_iff_surjective_mulVec]; intro y
    obtain ⟨x, hx⟩ := hfrom_surj (J *ᵥ y)
    refine ⟨x, hJ.1 ?_⟩; rw [mulVec_mulVec, hJF, hx]
  exact ⟨F, pbar, σ, hdim, J, Dbar, hF, by omega, by omega, hJ, hDbar, hJF⟩

end Witnesses

end Matrix
