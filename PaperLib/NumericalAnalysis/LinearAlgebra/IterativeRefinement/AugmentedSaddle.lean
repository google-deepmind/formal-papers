module

public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Augmented Least-Squares Saddle Systems, Block $LDL^T$ QR Solvers, and Björck Perturbation

For rectangular matrices `A : Matrix m n ℝ` and linear least-squares problems over `ℝ`, this module
develops Björck's augmented `(m ⊕ n) × (m ⊕ n)` saddle-point formulation, its explicit block inverse
and full-QR block `L D Lᵀ` solver, and Björck's two-sided and symmetric saddle-point perturbation
bounds:

1. **Björck's scaled and unscaled augmented saddle-point matrices
   (`PaperLib.Matrix.scaledAugmentedMatrix`, `PaperLib.Matrix.augmentedMatrix`)**: $2 \times 2$
   block definitions `[[α • 1, A], [Aᵀ, 0]]` and `[[1, A], [Aᵀ, 0]]`, block entry evaluation,
   bridge to `Matrix.stabilizedSaddleMatrix`, and partitioned matrix-vector multiplication on
   `Sum.elim r x`.
2. **Symmetry, least-squares equivalence, diagonal scaling, and split-preconditioning congruence**:
   symmetry, equivalence of `augmentedMatrix A *ᵥ Sum.elim r x = Sum.elim b 0` with
   `r = b - A *ᵥ x ∧ Aᵀ *ᵥ r = 0` and `Matrix.IsLeastSquaresSol`, scaled equivalence (`α ≠ 0`),
   asymmetric/symmetric diagonal scaling, and split-preconditioning congruences.
3. **Nullspace projector, explicit block inverse, full-QR block `L D Lᵀ`, and 4-step QR solver**:
   kernel characterization `A.complRangeProjector *ᵥ v = v ↔ Aᵀ *ᵥ v = 0`, explicit block inverses
   of `scaledAugmentedMatrix A α` and `augmentedMatrix A`, rectangular padding/splitting helpers
   (`PaperLib.Matrix.padRows`, `PaperLib.Matrix.padDiagBot`, `PaperLib.Matrix.vecTop`,
   `PaperLib.Matrix.vecBot`, `PaperLib.Matrix.vecJoin`), full-QR block `L D Lᵀ` and
   `complRangeProjector`, and `PaperLib.Matrix.augmentedQRExactSolve`.
4. **Björck's saddle-point perturbation theorem (`PaperLib.Matrix.twoSidedSaddleMatrix`)**: under
   `Function.Injective A.mulVec` and `β = (√2 + 1) * ε * rectCondNumber A < 1`
   (`χ = rectCondNumber A / √(1 - β)`), nonsingularity and sharp spectral-norm bounds for all four
   inverse blocks of `twoSidedSaddleMatrix (A + E₁) (A + E₂)`, closed-form and unit-leading coupled
   residual forward bounds, symmetric sharpening, and a `3 × 2` real witness with `E₁ ≠ E₂`.

## Main declarations

- `PaperLib.Matrix.scaledAugmentedMatrix`, `PaperLib.Matrix.augmentedMatrix`,
  `PaperLib.Matrix.scaledAugmentedMatrix_eq_stabilizedSaddleMatrix`,
  `PaperLib.Matrix.isSymm_scaledAugmentedMatrix`, `PaperLib.Matrix.isSymm_augmentedMatrix`,
  `PaperLib.Matrix.augmentedMatrix_mulVec_sumElim_eq_iff`,
  `PaperLib.Matrix.augmentedMatrix_mulVec_sumElim_ofLp_eq_iff_isLeastSquaresSol`,
  `PaperLib.Matrix.scaledAugmentedMatrix_mulVec_sumElim_inv_smul_eq_iff`,
  `PaperLib.Matrix.diagonal_scaling_augmentedMatrix`,
  `PaperLib.Matrix.symm_diagonal_congruence_augmentedMatrix`,
  `PaperLib.Matrix.splitPrecond_congruence_scaledAugmentedMatrix`,
  `PaperLib.Matrix.splitPrecond_qr_congruence_scaledAugmentedMatrix`,
  `PaperLib.Matrix.splitPrecond_qr_congruence_augmentedMatrix`.
- `PaperLib.Matrix.complRangeProjector_mulVec_eq_self_iff`,
  `PaperLib.Matrix.scaledAugmentedMatrix_inv`,
  `PaperLib.Matrix.isUnit_scaledAugmentedMatrix_of_mulVec_injective`,
  `PaperLib.Matrix.augmentedMatrix_inv`,
  `PaperLib.Matrix.isUnit_augmentedMatrix_of_mulVec_injective`, `PaperLib.Matrix.padRows`,
  `PaperLib.Matrix.padDiagBot`, `PaperLib.Matrix.vecTop`, `PaperLib.Matrix.vecBot`,
  `PaperLib.Matrix.vecJoin`, `PaperLib.Matrix.norm_toLp_vecJoin_sq`,
  `PaperLib.Matrix.augmentedMatrix_eq_ldl_of_qr`,
  `PaperLib.Matrix.complRangeProjector_eq_of_qr`,
  `PaperLib.Matrix.augmentedQRExactSolve`, `PaperLib.Matrix.augmentedQRExactSolve_spec`.
- `PaperLib.Matrix.twoSidedSaddleMatrix`,
  `PaperLib.Matrix.l2_opNorm_complRangeProjector_le_one`,
  `PaperLib.Matrix.bjorck_twoSidedSaddle_inverse_bounds`,
  `PaperLib.Matrix.bjorck_symmSaddle_inverse_bounds`,
  `PaperLib.Matrix.bjorck_symmSaddle_perturbation`,
  `PaperLib.Matrix.bjorck_twoSidedSaddle_perturbation`,
  `PaperLib.Matrix.exists_bjorck_twoSidedSaddle_witness_fin_three_two`.

## References

- Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  DOI `10.1137/1.9781611971484`.
- Å. Björck, *Iterative refinement of linear least squares solutions I*, BIT 7 (1967),
  DOI `10.1007/bf01939321`.
- Å. Björck, *Iterative refinement of linear least squares solutions II*, BIT 8 (1968),
  DOI `10.1007/bf01939974`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, DOI `10.56021/9781421407944`.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  DOI `10.1137/1.9780898718027`.
* Erin Carson, Ieva Daužickaitė, *A comparison of mixed precision iterative refinement
  approaches for least-squares problems*, arXiv:2405.18363 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Björck's scaled and unscaled augmented saddle-point matrices -/

section AugmentedDefs
variable {m n : Type*} [DecidableEq m]
/-- *Björck's scaled augmented saddle-point matrix* `[[α • 1, A], [Aᵀ, 0]]` on `m ⊕ n`. -/
def scaledAugmentedMatrix (A : Matrix m n ℝ) (α : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  _root_.Matrix.fromBlocks (α • 1) A Aᵀ 0
/-- Definitional expansion of `PaperLib.Matrix.scaledAugmentedMatrix`. -/
theorem scaledAugmentedMatrix_def (A : Matrix m n ℝ) (α : ℝ) :
    scaledAugmentedMatrix A α = _root_.Matrix.fromBlocks (α • 1) A Aᵀ 0 := by rfl
/-- *Björck's unscaled augmented saddle-point matrix* `scaledAugmentedMatrix A 1`. -/
def augmentedMatrix (A : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ := scaledAugmentedMatrix A 1
/-- Definitional expansion of `PaperLib.Matrix.augmentedMatrix` as `scaledAugmentedMatrix A 1`. -/
theorem augmentedMatrix_def (A : Matrix m n ℝ) :
    augmentedMatrix A = scaledAugmentedMatrix A 1 := by rfl
/-- Explicit `2 × 2` block representation `augmentedMatrix A = fromBlocks 1 A Aᵀ 0`. -/
theorem augmentedMatrix_eq_fromBlocks (A : Matrix m n ℝ) :
    augmentedMatrix A = _root_.Matrix.fromBlocks 1 A Aᵀ 0 := by
  rw [augmentedMatrix_def, scaledAugmentedMatrix_def, one_smul]
@[simp, grind =] theorem scaledAugmentedMatrix_apply₁₁ (A : Matrix m n ℝ) (α : ℝ) (i j : m) :
    scaledAugmentedMatrix A α (Sum.inl i) (Sum.inl j) = if i = j then α else 0 := by
  simp [scaledAugmentedMatrix_def, _root_.Matrix.one_apply]
@[simp, grind =] theorem scaledAugmentedMatrix_apply₁₂ (A : Matrix m n ℝ) (α : ℝ) (i : m) (j : n) :
    scaledAugmentedMatrix A α (Sum.inl i) (Sum.inr j) = A i j := by rfl
@[simp, grind =] theorem scaledAugmentedMatrix_apply₂₁ (A : Matrix m n ℝ) (α : ℝ) (i : n) (j : m) :
    scaledAugmentedMatrix A α (Sum.inr i) (Sum.inl j) = A j i := by rfl
@[simp, grind =] theorem scaledAugmentedMatrix_apply₂₂ (A : Matrix m n ℝ) (α : ℝ) (i j : n) :
    scaledAugmentedMatrix A α (Sum.inr i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem augmentedMatrix_apply₁₁ (A : Matrix m n ℝ) (i j : m) :
    augmentedMatrix A (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  rw [augmentedMatrix_def, scaledAugmentedMatrix_apply₁₁]
@[simp, grind =] theorem augmentedMatrix_apply₁₂ (A : Matrix m n ℝ) (i : m) (j : n) :
    augmentedMatrix A (Sum.inl i) (Sum.inr j) = A i j := by rfl
@[simp, grind =] theorem augmentedMatrix_apply₂₁ (A : Matrix m n ℝ) (i : n) (j : m) :
    augmentedMatrix A (Sum.inr i) (Sum.inl j) = A j i := by rfl
@[simp, grind =] theorem augmentedMatrix_apply₂₂ (A : Matrix m n ℝ) (i j : n) :
    augmentedMatrix A (Sum.inr i) (Sum.inr j) = 0 := by rfl
/-- `scaledAugmentedMatrix A α` coincides with `Matrix.stabilizedSaddleMatrix (α • 1) Aᵀ 0`. -/
theorem scaledAugmentedMatrix_eq_stabilizedSaddleMatrix (A : Matrix m n ℝ) (α : ℝ) :
    scaledAugmentedMatrix A α = _root_.Matrix.stabilizedSaddleMatrix (α • 1) Aᵀ 0 := by
  rw [scaledAugmentedMatrix_def, stabilizedSaddleMatrix_def, transpose_transpose, neg_zero]
/-- `augmentedMatrix A` coincides with `Matrix.stabilizedSaddleMatrix 1 Aᵀ 0`. -/
theorem augmentedMatrix_eq_stabilizedSaddleMatrix (A : Matrix m n ℝ) :
    augmentedMatrix A = _root_.Matrix.stabilizedSaddleMatrix 1 Aᵀ 0 := by
  rw [augmentedMatrix_def, scaledAugmentedMatrix_eq_stabilizedSaddleMatrix, one_smul]
/-- Block matrix-vector evaluation of `scaledAugmentedMatrix A α` on `Sum.elim r x`. -/
theorem scaledAugmentedMatrix_mulVec_sumElim [Fintype m] [Fintype n] (A : Matrix m n ℝ) (α : ℝ)
    (r : m → ℝ) (x : n → ℝ) :
    scaledAugmentedMatrix A α *ᵥ Sum.elim r x = Sum.elim (α • r + A *ᵥ x) (Aᵀ *ᵥ r) := by
  rw [scaledAugmentedMatrix_eq_stabilizedSaddleMatrix, stabilizedSaddleMatrix_mulVec_sumElim,
    transpose_transpose, smul_mulVec, one_mulVec, zero_mulVec, sub_zero]
/-- Block matrix-vector evaluation of `augmentedMatrix A` on `Sum.elim r x`. -/
theorem augmentedMatrix_mulVec_sumElim [Fintype m] [Fintype n] (A : Matrix m n ℝ) (r : m → ℝ)
    (x : n → ℝ) : augmentedMatrix A *ᵥ Sum.elim r x = Sum.elim (r + A *ᵥ x) (Aᵀ *ᵥ r) := by
  rw [augmentedMatrix_def, scaledAugmentedMatrix_mulVec_sumElim, one_smul]

end AugmentedDefs

/-! ### 2. Symmetry, least-squares equivalence, diagonal scaling, and split preconditioning -/

private lemma sum_elim_eq_iff {m n α : Type*} {u₁ u₂ : m → α} {v₁ v₂ : n → α} :
    Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩

section SymmetryAndScaling

section Symmetry
variable {m n : Type*} [DecidableEq m]
/-- `scaledAugmentedMatrix A α` is symmetric for every `α : ℝ`. -/
theorem isSymm_scaledAugmentedMatrix (A : Matrix m n ℝ) (α : ℝ) :
    (scaledAugmentedMatrix A α).IsSymm := by
  rw [scaledAugmentedMatrix_eq_stabilizedSaddleMatrix]
  exact isSymm_stabilizedSaddleMatrix (isSymm_one.smul α) isSymm_zero Aᵀ
@[simp, grind =] theorem transpose_scaledAugmentedMatrix (A : Matrix m n ℝ) (α : ℝ) :
    (scaledAugmentedMatrix A α)ᵀ = scaledAugmentedMatrix A α :=
  (isSymm_scaledAugmentedMatrix A α).eq
/-- `augmentedMatrix A` is symmetric. -/
theorem isSymm_augmentedMatrix (A : Matrix m n ℝ) : (augmentedMatrix A).IsSymm := by
  rw [augmentedMatrix_def]; exact isSymm_scaledAugmentedMatrix A 1
@[simp, grind =] theorem transpose_augmentedMatrix (A : Matrix m n ℝ) :
    (augmentedMatrix A)ᵀ = augmentedMatrix A := (isSymm_augmentedMatrix A).eq

end Symmetry

section LeastSquaresEquiv
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
/-- **Normal-equation equivalence for `augmentedMatrix A`**:
`augmentedMatrix A *ᵥ Sum.elim r x = Sum.elim b 0 ↔ r = b - A *ᵥ x ∧ Aᵀ *ᵥ r = 0`. -/
theorem augmentedMatrix_mulVec_sumElim_eq_iff (A : Matrix m n ℝ) (b r : m → ℝ) (x : n → ℝ) :
    augmentedMatrix A *ᵥ Sum.elim r x = Sum.elim b 0 ↔ r = b - A *ᵥ x ∧ Aᵀ *ᵥ r = 0 := by
  rw [augmentedMatrix_mulVec_sumElim, sum_elim_eq_iff]
  exact and_congr_left' ⟨eq_sub_of_add_eq, fun h ↦ by rw [h, sub_add_cancel]⟩
/-- **Euclidean least-squares equivalence for `augmentedMatrix A`**: `(r, x)` solves
`augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim b.ofLp 0` iff `r = b - A.toEuclideanLin x`
and `A.IsLeastSquaresSol b x`. -/
theorem augmentedMatrix_mulVec_sumElim_ofLp_eq_iff_isLeastSquaresSol [DecidableEq n]
    (A : Matrix m n ℝ) (b r : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim b.ofLp 0 ↔
      r = b - A.toEuclideanLin x ∧ A.IsLeastSquaresSol b x := by
  rw [augmentedMatrix_mulVec_sumElim_eq_iff, A.isLeastSquaresSol_iff_normal_mulVec]
  simp only [conjTranspose_eq_transpose_of_trivial]
  rw [show (r.ofLp = b.ofLp - A *ᵥ x.ofLp) ↔ r = b - A.toEuclideanLin x from
    ⟨fun h ↦ WithLp.ofLp_injective 2 h, congrArg WithLp.ofLp⟩]
  refine and_congr_right fun hr ↦ ?_
  have hr' : r.ofLp = b.ofLp - A *ᵥ x.ofLp := congrArg WithLp.ofLp hr
  rw [hr', mulVec_sub, mulVec_mulVec, sub_eq_zero, eq_comm]
/-- **Scaled normal-equation equivalence** (`α ≠ 0`): `scaledAugmentedMatrix A α *ᵥ
Sum.elim (α⁻¹ • r) x = Sum.elim b 0 ↔ r = b - A *ᵥ x ∧ Aᵀ *ᵥ r = 0`. -/
theorem scaledAugmentedMatrix_mulVec_sumElim_inv_smul_eq_iff (A : Matrix m n ℝ) {α : ℝ}
    (hα : α ≠ 0) (b r : m → ℝ) (x : n → ℝ) :
    scaledAugmentedMatrix A α *ᵥ Sum.elim (α⁻¹ • r) x = Sum.elim b 0 ↔
      r = b - A *ᵥ x ∧ Aᵀ *ᵥ r = 0 := by
  rw [scaledAugmentedMatrix_mulVec_sumElim, smul_smul, mul_inv_cancel₀ hα, one_smul,
    mulVec_smul, sum_elim_eq_iff, smul_eq_zero_iff_right (inv_ne_zero hα)]
  exact and_congr_left' ⟨eq_sub_of_add_eq, fun h ↦ by rw [h, sub_add_cancel]⟩

end LeastSquaresEquiv

section ScalingAndCongruence
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- **Asymmetric diagonal scaling identity** (`α ≠ 0`):
`diag(I_m, α⁻¹ I_n) * augmentedMatrix A * diag(α I_m, I_n) = scaledAugmentedMatrix A α`. -/
theorem diagonal_scaling_augmentedMatrix (A : Matrix m n ℝ) {α : ℝ} (hα : α ≠ 0) :
    fromBlocks (1 : Matrix m m ℝ) 0 0 (α⁻¹ • (1 : Matrix n n ℝ)) * augmentedMatrix A *
        fromBlocks (α • (1 : Matrix m m ℝ)) 0 0 (1 : Matrix n n ℝ) =
      scaledAugmentedMatrix A α := by
  rw [augmentedMatrix_eq_fromBlocks, scaledAugmentedMatrix_def, fromBlocks_multiply,
    fromBlocks_multiply]
  simp [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα]
/-- **Symmetric diagonal congruence identity** (`0 < α`):
`diag(√α I_m, (√α)⁻¹ I_n) * augmentedMatrix A * diag(√α I_m, (√α)⁻¹ I_n) =
scaledAugmentedMatrix A α`. -/
theorem symm_diagonal_congruence_augmentedMatrix (A : Matrix m n ℝ) {α : ℝ} (hα : 0 < α) :
    fromBlocks (Real.sqrt α • (1 : Matrix m m ℝ)) 0 0 ((Real.sqrt α)⁻¹ • (1 : Matrix n n ℝ)) *
        augmentedMatrix A *
        fromBlocks (Real.sqrt α • (1 : Matrix m m ℝ)) 0 0
          ((Real.sqrt α)⁻¹ • (1 : Matrix n n ℝ)) =
      scaledAugmentedMatrix A α := by
  have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [augmentedMatrix_eq_fromBlocks, scaledAugmentedMatrix_def, fromBlocks_multiply,
    fromBlocks_multiply]
  simp [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα.le,
    mul_inv_cancel₀ hne, inv_mul_cancel₀ hne]
/-- **Split-preconditioning congruence**: for nonsingular `M₁` and `M₂` with
`P = fromBlocks M₁ 0 0 M₂`, `P⁻¹ * scaledAugmentedMatrix A α * (P⁻¹)ᵀ =
fromBlocks (α • (M₁⁻¹ * (M₁⁻¹)ᵀ)) (M₁⁻¹ * A * (M₂⁻¹)ᵀ) (M₁⁻¹ * A * (M₂⁻¹)ᵀ)ᵀ 0`. -/
theorem splitPrecond_congruence_scaledAugmentedMatrix (A : Matrix m n ℝ) (α : ℝ)
    {M₁ : Matrix m m ℝ} {M₂ : Matrix n n ℝ} (hM₁ : IsUnit M₁) (hM₂ : IsUnit M₂) :
    let P := fromBlocks M₁ 0 0 M₂
    P⁻¹ * scaledAugmentedMatrix A α * (P⁻¹)ᵀ =
      fromBlocks (α • (M₁⁻¹ * (M₁⁻¹)ᵀ)) (M₁⁻¹ * A * (M₂⁻¹)ᵀ) (M₁⁻¹ * A * (M₂⁻¹)ᵀ)ᵀ 0 := by
  intro P
  have hPinv : P⁻¹ = fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := _root_.Matrix.inv_eq_right_inv <| by
    rw [fromBlocks_multiply]
    simp [mul_nonsing_inv M₁ (M₁.isUnit_iff_isUnit_det.mp hM₁),
      mul_nonsing_inv M₂ (M₂.isUnit_iff_isUnit_det.mp hM₂)]
  rw [hPinv, fromBlocks_transpose, transpose_zero, scaledAugmentedMatrix_def, fromBlocks_multiply,
    fromBlocks_multiply]
  simp [_root_.Matrix.mul_smul, transpose_mul, _root_.Matrix.mul_assoc]
/-- **QR-specialized split-preconditioning congruence (`0 < α`)**: `P = fromBlocks (√α • 1) 0 0
R_hatᵀ` transforms `scaledAugmentedMatrix A α` into
`augmentedMatrix ((Real.sqrt α)⁻¹ • (A * R_hat⁻¹))`. -/
theorem splitPrecond_qr_congruence_scaledAugmentedMatrix (A : Matrix m n ℝ) {α : ℝ} (hα : 0 < α)
    {R_hat : Matrix n n ℝ} (hR_hat : IsUnit R_hat) :
    let P := fromBlocks (Real.sqrt α • (1 : Matrix m m ℝ)) 0 0 R_hatᵀ
    P⁻¹ * scaledAugmentedMatrix A α * (P⁻¹)ᵀ =
      augmentedMatrix ((Real.sqrt α)⁻¹ • (A * R_hat⁻¹)) := by
  intro P
  have hs_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hM₁_mul : (Real.sqrt α • (1 : Matrix m m ℝ)) * ((Real.sqrt α)⁻¹ • 1) = 1 := by
    rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hs_ne, one_smul]
  have hM₂ : IsUnit R_hatᵀ :=
    R_hatᵀ.isUnit_iff_isUnit_det.mpr (det_transpose R_hat ▸ R_hat.isUnit_iff_isUnit_det.mp hR_hat)
  have hinv_sq : α * ((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hα.le, mul_inv_cancel₀ hα.ne']
  have hM₁ : IsUnit (Real.sqrt α • (1 : Matrix m m ℝ)) :=
    isUnit_iff_exists_inv.mpr ⟨(Real.sqrt α)⁻¹ • 1, hM₁_mul⟩
  rw [splitPrecond_congruence_scaledAugmentedMatrix A α hM₁ hM₂,
    _root_.Matrix.inv_eq_right_inv hM₁_mul, transpose_nonsing_inv, transpose_transpose,
    augmentedMatrix_eq_fromBlocks]
  simp [_root_.Matrix.smul_mul, smul_smul, hinv_sq]
/-- **Unscaled QR split-preconditioning congruence (`α = 1`)**: for `IsUnit R_hat` and
`P = fromBlocks 1 0 0 R_hatᵀ`, `P⁻¹ * augmentedMatrix A * (P⁻¹)ᵀ = augmentedMatrix (A * R_hat⁻¹)`.
-/
theorem splitPrecond_qr_congruence_augmentedMatrix (A : Matrix m n ℝ) {R_hat : Matrix n n ℝ}
    (hR_hat : IsUnit R_hat) :
    let P := fromBlocks (1 : Matrix m m ℝ) 0 0 R_hatᵀ
    P⁻¹ * augmentedMatrix A * (P⁻¹)ᵀ = augmentedMatrix (A * R_hat⁻¹) := by
  simpa [augmentedMatrix_def] using
    splitPrecond_qr_congruence_scaledAugmentedMatrix A zero_lt_one hR_hat

end ScalingAndCongruence
end SymmetryAndScaling

/-! ### 3. Explicit block inverse, full-QR block `LDLᵀ` factorization, and 4-step QR solver -/

section BlockInverseAndQRSolver

section ExplicitInverse
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
/-- **Kernel projection characterization of `Matrix.complRangeProjector`**:
`A.complRangeProjector *ᵥ v = v ↔ Aᵀ *ᵥ v = 0`. -/
theorem complRangeProjector_mulVec_eq_self_iff (A : Matrix m n ℝ) (v : m → ℝ) :
    A.complRangeProjector *ᵥ v = v ↔ Aᵀ *ᵥ v = 0 := by
  refine ⟨fun hv ↦ by rw [← hv, mulVec_mulVec, transpose_mul_complRangeProjector, zero_mulVec],
    fun hv ↦ ?_⟩
  have hpinv_v : A.pinv *ᵥ v = 0 := by
    calc A.pinv *ᵥ v = (A.pinv * (A * A.pinv)ᵀ) *ᵥ v := by
            rw [(isHermitian_mul_pinv A).isSymm.eq, ← _root_.Matrix.mul_assoc,
              pinv_mul_self_mul_pinv]
      _ = (A.pinv * A.pinvᵀ) *ᵥ (Aᵀ *ᵥ v) := by
            simp only [transpose_mul, _root_.Matrix.mul_assoc, mulVec_mulVec]
      _ = 0 := by rw [hv, mulVec_zero]
  rw [complRangeProjector_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, hpinv_v, mulVec_zero,
    sub_zero]

variable [DecidableEq n]

private lemma scaledAugmentedMatrix_mul_candidate_inv {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {α : ℝ} (hα : α ≠ 0) :
    scaledAugmentedMatrix A α *
        fromBlocks (α⁻¹ • A.complRangeProjector) A.pinvᵀ A.pinv (-α • (Aᵀ * A)⁻¹) = 1 := by
  have hdet : IsUnit (Aᵀ * A).det := (Aᵀ * A).isUnit_iff_isUnit_det.mp
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  have hpinv_T : A * (Aᵀ * A)⁻¹ = A.pinvᵀ := by
    have hpinv : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_mulVec_injective hA
    rw [hpinv, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
      transpose_transpose]
  have h11 : (α • (1 : Matrix m m ℝ)) * (α⁻¹ • A.complRangeProjector) + A * A.pinv = 1 := by
    rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hα, one_smul, complRangeProjector_eq_one_sub, ← rangeProjector_def,
      sub_add_cancel]
  have h12 : (α • (1 : Matrix m m ℝ)) * A.pinvᵀ + A * (-α • (Aᵀ * A)⁻¹) = 0 := by
    rw [_root_.Matrix.smul_mul, _root_.Matrix.one_mul, neg_smul, _root_.Matrix.mul_neg,
      _root_.Matrix.mul_smul, hpinv_T, add_neg_cancel]
  have h21 : Aᵀ * (α⁻¹ • A.complRangeProjector) = 0 := by
    rw [_root_.Matrix.mul_smul, transpose_mul_complRangeProjector, smul_zero]
  have h22 : Aᵀ * A.pinvᵀ = 1 := by
    rw [← hpinv_T, ← _root_.Matrix.mul_assoc, mul_nonsing_inv (Aᵀ * A) hdet]
  rw [scaledAugmentedMatrix_def, fromBlocks_multiply]
  simp only [_root_.Matrix.zero_mul, add_zero, h11, h12, h21, h22, fromBlocks_one]
/-- When `Function.Injective A.mulVec` and `α ≠ 0`, `scaledAugmentedMatrix A α` is nonsingular. -/
theorem isUnit_scaledAugmentedMatrix_of_mulVec_injective {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {α : ℝ} (hα : α ≠ 0) :
    IsUnit (scaledAugmentedMatrix A α) :=
  isUnit_iff_exists_inv.mpr ⟨_, scaledAugmentedMatrix_mul_candidate_inv hA hα⟩
/-- **Explicit `2 × 2` block inverse of `scaledAugmentedMatrix A α`** (`α ≠ 0`). -/
theorem scaledAugmentedMatrix_inv {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) {α : ℝ}
    (hα : α ≠ 0) :
    (scaledAugmentedMatrix A α)⁻¹ =
      fromBlocks (α⁻¹ • A.complRangeProjector) A.pinvᵀ A.pinv (-α • (Aᵀ * A)⁻¹) :=
  _root_.Matrix.inv_eq_right_inv (scaledAugmentedMatrix_mul_candidate_inv hA hα)
/-- When `Function.Injective A.mulVec`, `augmentedMatrix A` is nonsingular. -/
theorem isUnit_augmentedMatrix_of_mulVec_injective {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) : IsUnit (augmentedMatrix A) :=
  isUnit_scaledAugmentedMatrix_of_mulVec_injective hA one_ne_zero
/-- **Explicit `2 × 2` block inverse of `augmentedMatrix A`** under full column rank. -/
theorem augmentedMatrix_inv {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    (augmentedMatrix A)⁻¹ =
      fromBlocks A.complRangeProjector A.pinvᵀ A.pinv (-(Aᵀ * A)⁻¹) := by
  rw [augmentedMatrix_def, scaledAugmentedMatrix_inv hA one_ne_zero, inv_one, one_smul,
    neg_one_smul]
/-- **Unique solution formula for `augmentedMatrix A`** at full column rank. -/
theorem augmentedMatrix_mulVec_sumElim_eq_iff_of_mulVec_injective {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) (r f : m → ℝ) (x g : n → ℝ) :
    augmentedMatrix A *ᵥ Sum.elim r x = Sum.elim f g ↔
      r = A.complRangeProjector *ᵥ f + A.pinvᵀ *ᵥ g ∧
        x = A.pinv *ᵥ f - (Aᵀ * A)⁻¹ *ᵥ g := by
  have hdet := (augmentedMatrix A).isUnit_iff_isUnit_det.mp
    (isUnit_augmentedMatrix_of_mulVec_injective hA)
  have hinv_iff : augmentedMatrix A *ᵥ Sum.elim r x = Sum.elim f g ↔
      Sum.elim r x = (augmentedMatrix A)⁻¹ *ᵥ Sum.elim f g :=
    ⟨fun h ↦ by
        simpa [mulVec_mulVec, nonsing_inv_mul (augmentedMatrix A) hdet] using
          congrArg (fun v ↦ (augmentedMatrix A)⁻¹ *ᵥ v) h,
      fun h ↦ by
        simpa [mulVec_mulVec, mul_nonsing_inv (augmentedMatrix A) hdet] using
          congrArg (fun v ↦ augmentedMatrix A *ᵥ v) h⟩
  rw [hinv_iff, augmentedMatrix_inv hA, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, ← sub_eq_add_neg, sum_elim_eq_iff]

end ExplicitInverse

section FullQRBlockLDLT
variable {m n : ℕ}
/-- Row-pad `R : Matrix (Fin n) (Fin n) ℝ` to `Fin m` with trailing zero rows. -/
def padRows (m : ℕ) {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  of fun i j ↦ if hi : i.val < n then R ⟨i.val, hi⟩ j else 0

theorem padRows_def (m : ℕ) {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    padRows m R = of fun i j ↦ if hi : i.val < n then R ⟨i.val, hi⟩ j else 0 := by rfl
@[simp, grind =] theorem padRows_apply (m : ℕ) {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    padRows m R i j = if hi : i.val < n then R ⟨i.val, hi⟩ j else 0 := by rfl
/-- Top-block entry evaluation of `PaperLib.Matrix.padRows` along `Fin.castLE hnm`. -/
@[grind =] theorem padRows_castLE (hnm : n ≤ m) (R : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : padRows m R (Fin.castLE hnm i) j = R i j := by simp [padRows_apply, i.isLt]
/-- The diagonal orthogonal projector `diag(0_n, I_{m - n})` on `Fin m`. -/
def padDiagBot (m n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun i ↦ if i.val < n then 0 else 1

theorem padDiagBot_def (m n : ℕ) :
    padDiagBot m n = diagonal fun i : Fin m ↦ if i.val < n then 0 else 1 := by rfl
@[simp, grind =] theorem padDiagBot_apply (m n : ℕ) (i j : Fin m) :
    padDiagBot m n i j = if i = j then (if i.val < n then 0 else 1) else 0 := by
  rw [padDiagBot_def, diagonal_apply]
@[simp, grind =] theorem transpose_padDiagBot (m n : ℕ) :
    (padDiagBot m n)ᵀ = padDiagBot m n := by rw [padDiagBot_def, diagonal_transpose]
@[simp, grind =] theorem padDiagBot_mul_self (m n : ℕ) :
    padDiagBot m n * padDiagBot m n = padDiagBot m n := by
  rw [padDiagBot_def, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> ring
/-- Extract the leading `n` entries of `v : Fin m → ℝ` (`hnm : n ≤ m`). -/
def vecTop (hnm : n ≤ m) (v : Fin m → ℝ) : Fin n → ℝ := fun i ↦ v (Fin.castLE hnm i)
theorem vecTop_def (hnm : n ≤ m) (v : Fin m → ℝ) : vecTop hnm v = fun i ↦ v (Fin.castLE hnm i) := by
  rfl
@[simp, grind =] theorem vecTop_apply (hnm : n ≤ m) (v : Fin m → ℝ) (i : Fin n) :
    vecTop hnm v i = v (Fin.castLE hnm i) := by rfl
/-- Extract the trailing `m - n` entries of `v : Fin m → ℝ` (`hnm : n ≤ m`). -/
def vecBot (hnm : n ≤ m) (v : Fin m → ℝ) : Fin (m - n) → ℝ := fun i ↦ v ⟨n + i.val, by omega⟩
theorem vecBot_def (hnm : n ≤ m) (v : Fin m → ℝ) :
    vecBot hnm v = fun i ↦ v ⟨n + i.val, by omega⟩ := by rfl
@[simp, grind =] theorem vecBot_apply (hnm : n ≤ m) (v : Fin m → ℝ) (i : Fin (m - n)) :
    vecBot hnm v i = v ⟨n + i.val, by omega⟩ := by rfl

/-- Concatenate `u : Fin n → ℝ` and `w : Fin (m - n) → ℝ` into `Fin m → ℝ` (`hnm : n ≤ m`). -/
def vecJoin (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ) : Fin m → ℝ :=
  fun i ↦ if hi : i.val < n then u ⟨i.val, hi⟩ else w ⟨i.val - n, by omega⟩
theorem vecJoin_def (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ) :
    vecJoin hnm u w =
      fun i ↦ if hi : i.val < n then u ⟨i.val, hi⟩ else w ⟨i.val - n, by omega⟩ := by rfl
@[simp, grind =] theorem vecJoin_apply (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ)
    (i : Fin m) : vecJoin hnm u w i =
      if hi : i.val < n then u ⟨i.val, hi⟩ else w ⟨i.val - n, by omega⟩ := by rfl
@[simp, grind =] theorem vecTop_vecJoin (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ) :
    vecTop hnm (vecJoin hnm u w) = u := by ext i; simp [vecTop_apply, vecJoin_apply, i.isLt]
@[simp, grind =] theorem vecBot_vecJoin (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ) :
    vecBot hnm (vecJoin hnm u w) = w := by
  ext i; simp [vecBot_apply, vecJoin_apply, show ¬ (n + i.val < n) by omega]
@[simp, grind =] theorem vecJoin_vecTop_vecBot (hnm : n ≤ m) (v : Fin m → ℝ) :
    vecJoin hnm (vecTop hnm v) (vecBot hnm v) = v := by
  ext i; by_cases hi : i.val < n
  · simp [vecJoin_apply, hi, vecTop_apply, Fin.castLE]
  · simp only [vecJoin_apply, hi, ↓reduceDIte, vecBot_apply]; congr 1; ext; dsimp; omega
@[simp, grind =] theorem vecJoin_add (hnm : n ≤ m) (u₁ u₂ : Fin n → ℝ)
    (w₁ w₂ : Fin (m - n) → ℝ) :
    vecJoin hnm u₁ w₁ + vecJoin hnm u₂ w₂ = vecJoin hnm (u₁ + u₂) (w₁ + w₂) := by
  ext i; by_cases hi : i.val < n <;> simp [vecJoin_apply, hi]

private lemma sum_fin_split (hnm : n ≤ m) (f : Fin m → ℝ) :
    (∑ i : Fin m, f i) =
      (∑ i : Fin n, f (Fin.castLE hnm i)) + (∑ j : Fin (m - n), f ⟨n + j.val, by omega⟩) := by
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hnm)).toEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ congrArg f (by ext; simp [e]))
    (Finset.sum_congr rfl fun _ _ ↦ congrArg f (by ext; simp [e]))

/-- **Euclidean norm Pythagorean identity for `PaperLib.Matrix.vecJoin`**. -/
theorem norm_toLp_vecJoin_sq (hnm : n ≤ m) (u : Fin n → ℝ) (w : Fin (m - n) → ℝ) :
    ‖WithLp.toLp 2 (vecJoin hnm u w)‖ ^ 2 =
      ‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    sum_fin_split hnm]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [vecJoin_apply, i.isLt])
    (Finset.sum_congr rfl fun j _ ↦ by simp [vecJoin_apply, show ¬ (n + j.val < n) by omega])

@[simp, grind =] theorem transpose_padRows_mul_padRows (hnm : n ≤ m)
    (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ) : (padRows m R₁)ᵀ * padRows m R₂ = R₁ᵀ * R₂ := by
  ext i j; rw [_root_.Matrix.mul_apply, _root_.Matrix.mul_apply, sum_fin_split hnm]
  have hbot : ∑ k : Fin (m - n), (padRows m R₁)ᵀ i ⟨n + k.val, by omega⟩ *
      padRows m R₂ ⟨n + k.val, by omega⟩ j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [padRows_apply, show ¬ (n + k.val < n) by omega]
  rw [hbot, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma padRows_eq_padRows_one_mul (R : Matrix (Fin n) (Fin n) ℝ) :
    padRows m R = padRows m (1 : Matrix (Fin n) (Fin n) ℝ) * R := by
  ext i j; rw [padRows_apply, _root_.Matrix.mul_apply]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_congr rfl fun k _ ↦ show padRows m (1 : Matrix (Fin n) (Fin n) ℝ) i k * R k j =
      (if (⟨i.val, hi⟩ : Fin n) = k then 1 else 0) * R k j by
        simp [padRows_apply, hi, _root_.Matrix.one_apply]]; simp
  · simp only [hi, ↓reduceDIte]
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [padRows_apply, hi]).symm

private lemma one_sub_padRows_one_mul_transpose :
    (1 : Matrix (Fin m) (Fin m) ℝ) -
      padRows m (1 : Matrix (Fin n) (Fin n) ℝ) * (padRows m (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      padDiagBot m n := by
  ext i j
  rw [_root_.Matrix.sub_apply, _root_.Matrix.one_apply, padDiagBot_apply, _root_.Matrix.mul_apply]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · rw [Finset.sum_congr rfl fun k _ ↦ show
        padRows m (1 : Matrix (Fin n) (Fin n) ℝ) i k *
          (padRows m (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ k j =
        (if (⟨i.val, hi⟩ : Fin n) = k then (1 : ℝ) else 0) *
          (if (⟨j.val, hj⟩ : Fin n) = k then 1 else 0) by
            simp [padRows_apply, hi, hj, _root_.Matrix.one_apply]]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hij_ne : (⟨j.val, hj⟩ : Fin n) ≠ ⟨i.val, hi⟩ :=
          fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h.symm))
        simp [hij, hij_ne]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [padRows_apply, hj], sub_zero]
      simp [hij]
  · rw [Finset.sum_eq_zero fun k _ ↦ by simp [padRows_apply, hi], sub_zero]; split_ifs <;> rfl

/-- **Block `L D Lᵀ` factorization of `augmentedMatrix A` from a full QR factorization**. -/
theorem augmentedMatrix_eq_ldl_of_qr (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * padRows m R) :
    let L := fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 ((padRows m R)ᵀ * Qᵀ)
      (1 : Matrix (Fin n) (Fin n) ℝ)
    let D := fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (-(Rᵀ * R))
    augmentedMatrix A = L * D * Lᵀ := by
  intro L D
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hQ
  have hgram : Aᵀ * A = Rᵀ * R := by
    calc Aᵀ * A = (padRows m R)ᵀ * (Qᵀ * Q) * padRows m R := by
            rw [hA]; simp only [transpose_mul, _root_.Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [hQTQ, _root_.Matrix.mul_one, transpose_padRows_mul_padRows hnm]
  dsimp only [L, D]
  rw [show (padRows m R)ᵀ * Qᵀ = Aᵀ by rw [hA, transpose_mul], fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [augmentedMatrix_eq_fromBlocks, hgram]

/-- **Full-QR representation of `A.complRangeProjector`**. -/
theorem complRangeProjector_eq_of_qr (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) (hA : A = Q * padRows m R) :
    A.complRangeProjector = Q * padDiagBot m n * Qᵀ := by
  let Q₁ : Matrix (Fin m) (Fin n) ℝ := Q * padRows m 1
  have hQ₁ : Q₁.IsUnitaryCols := (IsUnitaryCols.of_mem_unitaryGroup hQ).mul <| by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial,
      transpose_padRows_mul_padRows hnm, transpose_one, _root_.Matrix.one_mul]
  have hAQ₁ : A = Q₁ * R := by rw [hA, padRows_eq_padRows_one_mul, ← _root_.Matrix.mul_assoc]
  have hQQT : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hQ
  have hAApinv : A * A.pinv = Q * (padRows m 1 * (padRows m (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ) *
      Qᵀ := by
    rw [IsUnitaryCols.pinv_eq_inv_mul_transpose hQ₁ hR hAQ₁, hAQ₁]
    calc (Q₁ * R) * (R⁻¹ * Q₁ᵀ) = Q₁ * (R * R⁻¹) * Q₁ᵀ := by simp only [_root_.Matrix.mul_assoc]
      _ = Q * (padRows m 1 * (padRows m (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ) * Qᵀ := by
          rw [mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR), _root_.Matrix.mul_one]
          simp only [Q₁, transpose_mul, _root_.Matrix.mul_assoc]
  rw [complRangeProjector_def, hAApinv, ← hQQT, ← one_sub_padRows_one_mul_transpose]
  simp only [_root_.Matrix.mul_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_one]

/-- *Björck's exact four-step QR solver* for `augmentedMatrix A *ᵥ Sum.elim δr δx = Sum.elim f g`
under `A = Q * padRows m R`. -/
noncomputable def augmentedQRExactSolve (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  let h := (Rᵀ)⁻¹ *ᵥ g; let k := Qᵀ *ᵥ f
  (Q *ᵥ vecJoin hnm h (vecBot hnm k), R⁻¹ *ᵥ (vecTop hnm k - h))

theorem augmentedQRExactSolve_def (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) :
    augmentedQRExactSolve hnm Q R f g =
      (Q *ᵥ vecJoin hnm ((Rᵀ)⁻¹ *ᵥ g) (vecBot hnm (Qᵀ *ᵥ f)),
        R⁻¹ *ᵥ (vecTop hnm (Qᵀ *ᵥ f) - (Rᵀ)⁻¹ *ᵥ g)) := by rfl
@[simp, grind =] theorem augmentedQRExactSolve_fst (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) :
    (augmentedQRExactSolve hnm Q R f g).1 =
      Q *ᵥ vecJoin hnm ((Rᵀ)⁻¹ *ᵥ g) (vecBot hnm (Qᵀ *ᵥ f)) := by rfl
@[simp, grind =] theorem augmentedQRExactSolve_snd (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) :
    (augmentedQRExactSolve hnm Q R f g).2 =
      R⁻¹ *ᵥ (vecTop hnm (Qᵀ *ᵥ f) - (Rᵀ)⁻¹ *ᵥ g) := by rfl

/-- **Exactness, uniqueness, and closed-form equivalence of
`PaperLib.Matrix.augmentedQRExactSolve`**. -/
theorem augmentedQRExactSolve_spec (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ unitaryGroup (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) (hA : A = Q * padRows m R)
    (f : Fin m → ℝ) (g : Fin n → ℝ) :
    let sol := augmentedQRExactSolve hnm Q R f g
    augmentedMatrix A *ᵥ Sum.elim sol.1 sol.2 = Sum.elim f g ∧
      (∀ r' : Fin m → ℝ, ∀ x' : Fin n → ℝ,
        augmentedMatrix A *ᵥ Sum.elim r' x' = Sum.elim f g ↔ r' = sol.1 ∧ x' = sol.2) ∧
      sol = (A.complRangeProjector *ᵥ f + A.pinvᵀ *ᵥ g,
        A.pinv *ᵥ f - (Aᵀ * A)⁻¹ *ᵥ g) := by
  intro sol
  have hQQT : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hQ
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hQ
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  have hinjA : Function.Injective A.mulVec := by
    have hQ₁ : (Q * padRows m (1 : Matrix (Fin n) (Fin n) ℝ)).IsUnitaryCols :=
      (IsUnitaryCols.of_mem_unitaryGroup hQ).mul <| by
        rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial,
          transpose_padRows_mul_padRows hnm, transpose_one, _root_.Matrix.one_mul]
    exact IsUnitaryCols.mulVec_injective_of_eq_mul_of_isUnit hQ₁ hR
      (by rw [hA, padRows_eq_padRows_one_mul, ← _root_.Matrix.mul_assoc])
  have hpad_mv (x : Fin n → ℝ) : padRows m R *ᵥ x = vecJoin hnm (R *ᵥ x) 0 := by
    ext i; by_cases hi : i.val < n <;> simp [mulVec, dotProduct, padRows_apply, vecJoin_apply, hi]
  have hpadT_mv (v : Fin m → ℝ) : (padRows m R)ᵀ *ᵥ v = Rᵀ *ᵥ vecTop hnm v := by
    ext i; rw [mulVec, dotProduct, sum_fin_split hnm]
    have hbot : ∑ k : Fin (m - n), (padRows m R)ᵀ i ⟨n + k.val, by omega⟩ *
        v ⟨n + k.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [padRows_apply, show ¬ (n + k.val < n) by omega]
    rw [hbot, add_zero, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [vecTop_apply]
  have hsol_eq : augmentedMatrix A *ᵥ Sum.elim sol.1 sol.2 = Sum.elim f g := by
    rw [augmentedMatrix_mulVec_sumElim, sum_elim_eq_iff]
    exact ⟨by rw [hA, ← mulVec_mulVec, augmentedQRExactSolve_snd, hpad_mv, mulVec_mulVec,
        mul_nonsing_inv R hdetR, one_mulVec, augmentedQRExactSolve_fst, ← mulVec_add, vecJoin_add,
        add_sub_cancel, add_zero, vecJoin_vecTop_vecBot, mulVec_mulVec, hQQT, one_mulVec],
      by rw [hA, transpose_mul, augmentedQRExactSolve_fst, mulVec_mulVec,
        _root_.Matrix.mul_assoc, hQTQ, _root_.Matrix.mul_one, hpadT_mv, vecTop_vecJoin,
        mulVec_mulVec, mul_nonsing_inv Rᵀ (det_transpose R ▸ hdetR), one_mulVec]⟩
  have hclosed := (augmentedMatrix_mulVec_sumElim_eq_iff_of_mulVec_injective hinjA
    sol.1 f sol.2 g).mp hsol_eq
  refine ⟨hsol_eq, fun r' x' ↦ ?_, Prod.ext hclosed.1 hclosed.2⟩
  rw [augmentedMatrix_mulVec_sumElim_eq_iff_of_mulVec_injective hinjA, ← hclosed.1, ← hclosed.2]

end FullQRBlockLDLT
end BlockInverseAndQRSolver

/-! ### 4. Björck's saddle-point perturbation theorem in two-sided and symmetric forms -/

section BjorckSaddlePerturbation

section TwoSidedDefs
variable {m n : Type*} [DecidableEq m]

/-- The *two-sided unscaled augmented saddle-point matrix* `[[1, A₁], [A₂ᵀ, 0]]` on `m ⊕ n`. -/
def twoSidedSaddleMatrix (A₁ A₂ : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  _root_.Matrix.fromBlocks 1 A₁ A₂ᵀ 0

theorem twoSidedSaddleMatrix_def (A₁ A₂ : Matrix m n ℝ) :
    twoSidedSaddleMatrix A₁ A₂ = _root_.Matrix.fromBlocks 1 A₁ A₂ᵀ 0 := by rfl
@[simp, grind =] theorem twoSidedSaddleMatrix_self (A : Matrix m n ℝ) :
    twoSidedSaddleMatrix A A = augmentedMatrix A := (augmentedMatrix_eq_fromBlocks A).symm
@[simp, grind =] theorem twoSidedSaddleMatrix_apply₁₁ (A₁ A₂ : Matrix m n ℝ) (i j : m) :
    twoSidedSaddleMatrix A₁ A₂ (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [twoSidedSaddleMatrix_def, _root_.Matrix.one_apply]
@[simp, grind =] theorem twoSidedSaddleMatrix_apply₁₂ (A₁ A₂ : Matrix m n ℝ) (i : m) (j : n) :
    twoSidedSaddleMatrix A₁ A₂ (Sum.inl i) (Sum.inr j) = A₁ i j := by rfl
@[simp, grind =] theorem twoSidedSaddleMatrix_apply₂₁ (A₁ A₂ : Matrix m n ℝ) (i : n) (j : m) :
    twoSidedSaddleMatrix A₁ A₂ (Sum.inr i) (Sum.inl j) = A₂ j i := by rfl
@[simp, grind =] theorem twoSidedSaddleMatrix_apply₂₂ (A₁ A₂ : Matrix m n ℝ) (i j : n) :
    twoSidedSaddleMatrix A₁ A₂ (Sum.inr i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem transpose_twoSidedSaddleMatrix (A₁ A₂ : Matrix m n ℝ) :
    (twoSidedSaddleMatrix A₁ A₂)ᵀ = twoSidedSaddleMatrix A₂ A₁ := by
  rw [twoSidedSaddleMatrix_def, twoSidedSaddleMatrix_def, fromBlocks_transpose, transpose_one,
    transpose_transpose, transpose_zero]

/-- Block matrix-vector evaluation of `twoSidedSaddleMatrix A₁ A₂` on `Sum.elim r x`. -/
theorem twoSidedSaddleMatrix_mulVec_sumElim [Fintype m] [Fintype n] (A₁ A₂ : Matrix m n ℝ)
    (r : m → ℝ) (x : n → ℝ) :
    twoSidedSaddleMatrix A₁ A₂ *ᵥ Sum.elim r x = Sum.elim (r + A₁ *ᵥ x) (A₂ᵀ *ᵥ r) := by
  rw [twoSidedSaddleMatrix_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero]

/-- **Block `L D U` factorization of `PaperLib.Matrix.twoSidedSaddleMatrix`**. -/
theorem twoSidedSaddleMatrix_eq_ldu [Fintype m] [Fintype n] [DecidableEq n]
    (A₁ A₂ : Matrix m n ℝ) :
    twoSidedSaddleMatrix A₁ A₂ =
      fromBlocks (1 : Matrix m m ℝ) 0 A₂ᵀ (1 : Matrix n n ℝ) *
        fromBlocks (1 : Matrix m m ℝ) 0 0 (-(A₂ᵀ * A₁)) *
        fromBlocks (1 : Matrix m m ℝ) A₁ 0 (1 : Matrix n n ℝ) := by
  rw [twoSidedSaddleMatrix_def, fromBlocks_multiply, fromBlocks_multiply]; simp

private lemma twoSidedSaddleMatrix_mul_candidate_inv [Fintype m] [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix m n ℝ} (hG : IsUnit (A₂ᵀ * A₁)) :
    let G := A₂ᵀ * A₁
    twoSidedSaddleMatrix A₁ A₂ *
        fromBlocks (1 - A₁ * G⁻¹ * A₂ᵀ) (A₁ * G⁻¹) (G⁻¹ * A₂ᵀ) (-G⁻¹) = 1 := by
  intro G
  have hdetG : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG
  have h21 : A₂ᵀ * (1 - A₁ * G⁻¹ * A₂ᵀ) = 0 := by
    calc A₂ᵀ * (1 - A₁ * G⁻¹ * A₂ᵀ) = A₂ᵀ - (A₂ᵀ * A₁) * G⁻¹ * A₂ᵀ := by
            rw [_root_.Matrix.mul_sub, _root_.Matrix.mul_one]; simp only [_root_.Matrix.mul_assoc]
      _ = 0 := by dsimp [G]; rw [mul_nonsing_inv _ hdetG, _root_.Matrix.one_mul, sub_self]
  have h11 : 1 - A₁ * G⁻¹ * A₂ᵀ + A₁ * (G⁻¹ * A₂ᵀ) = (1 : Matrix m m ℝ) := by
    rw [_root_.Matrix.mul_assoc A₁ G⁻¹ A₂ᵀ, sub_add_cancel]
  have h12 : A₁ * G⁻¹ + A₁ * -G⁻¹ = 0 := by rw [_root_.Matrix.mul_neg, add_neg_cancel]
  have h22 : A₂ᵀ * (A₁ * G⁻¹) = 1 := by
    rw [← _root_.Matrix.mul_assoc]; exact mul_nonsing_inv G hdetG
  rw [twoSidedSaddleMatrix_def, fromBlocks_multiply]
  simp only [_root_.Matrix.one_mul, _root_.Matrix.zero_mul, add_zero, h11, h12, h21, h22,
    fromBlocks_one]

/-- If `G = A₂ᵀ * A₁` is nonsingular, then `twoSidedSaddleMatrix A₁ A₂` is nonsingular. -/
theorem isUnit_twoSidedSaddleMatrix_of_isUnit_transpose_mul [Fintype m] [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix m n ℝ} (hG : IsUnit (A₂ᵀ * A₁)) : IsUnit (twoSidedSaddleMatrix A₁ A₂) :=
  isUnit_iff_exists_inv.mpr ⟨_, twoSidedSaddleMatrix_mul_candidate_inv hG⟩

/-- **Explicit `2 × 2` block inverse of `twoSidedSaddleMatrix A₁ A₂`** when `IsUnit (A₂ᵀ * A₁)`. -/
theorem twoSidedSaddleMatrix_inv_of_isUnit_transpose_mul [Fintype m] [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix m n ℝ} (hG : IsUnit (A₂ᵀ * A₁)) :
    let G := A₂ᵀ * A₁
    (twoSidedSaddleMatrix A₁ A₂)⁻¹ =
      fromBlocks (1 - A₁ * G⁻¹ * A₂ᵀ) (A₁ * G⁻¹) (G⁻¹ * A₂ᵀ) (-G⁻¹) :=
  _root_.Matrix.inv_eq_right_inv (twoSidedSaddleMatrix_mul_candidate_inv hG)

end TwoSidedDefs

section PerturbationBounds

private lemma toEuclideanLin_mul_apply_aux {m' n' p' : Type*} [Fintype n'] [Fintype p']
    [DecidableEq n'] [DecidableEq p'] (A : Matrix m' n' ℝ) (B : Matrix n' p' ℝ)
    (x : EuclideanSpace ℝ p') :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [_root_.Matrix.mulVec_mulVec])

private lemma norm_toEuclideanLin_le_opNorm_aux {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] (M : Matrix m' n' ℝ) (v : EuclideanSpace ℝ n') :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v.ofLp

private lemma opNorm_transpose_eq {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m']
    [DecidableEq n'] (M : Matrix m' n' ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose M

private lemma opNorm_pos_of_mulVec_injective {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] [Nonempty n'] {A : Matrix m' n' ℝ} (hA : Function.Injective A.mulVec) :
    0 < ‖A‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  obtain ⟨j⟩ := ‹Nonempty n'›
  have h10 : (1 : ℝ) = 0 := by
    simpa using congrFun (hA (by rw [h0, zero_mulVec, zero_mulVec] :
      A *ᵥ (Pi.single j 1 : n' → ℝ) = A *ᵥ 0)) j
  norm_num at h10

/-- Every complementary orthogonal range projector `A.complRangeProjector = 1 - A * A.pinv` has
Euclidean spectral operator norm at most `1`. -/
theorem l2_opNorm_complRangeProjector_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) : ‖A.complRangeProjector‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖A.complRangeProjector.toEuclideanLin v‖ ≤ 1 * ‖v‖; rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsymm : A.complRangeProjectorᴴ = A.complRangeProjector := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_complRangeProjector]
  have hinner : ⟪A.complRangeProjector.toEuclideanLin v, v⟫_ℝ =
      ‖A.complRangeProjector.toEuclideanLin v‖ ^ 2 := by
    calc ⟪A.complRangeProjector.toEuclideanLin v, v⟫_ℝ
        = ⟪A.complRangeProjectorᴴ.toEuclideanLin (A.complRangeProjector.toEuclideanLin v),
            v⟫_ℝ := by rw [hsymm, ← toEuclideanLin_mul_apply_aux, complRangeProjector_mul_self]
      _ = ‖A.complRangeProjector.toEuclideanLin v‖ ^ 2 := by
          rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
            real_inner_self_eq_norm_sq]
  have hcs := real_inner_le_norm (A.complRangeProjector.toEuclideanLin v) v
  by_cases h0 : ‖A.complRangeProjector.toEuclideanLin v‖ = 0
  · rw [h0, zero_pow two_ne_zero]; exact sq_nonneg ‖v‖
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact pow_le_pow_left₀ hpos.le (le_of_mul_le_mul_left (by nlinarith [hinner, hcs]) hpos) 2

private lemma one_sub_unitaryCols_opNorm_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q.IsUnitaryCols) :
    Q * Q.pinv = Q * Qᵀ ∧ ‖(1 : Matrix m m ℝ) - Q * Qᵀ‖ ≤ 1 := by
  have hpinv : Q * Q.pinv = Q * Qᵀ := by
    simpa [_root_.Matrix.mul_one] using congrArg (Q * ·)
      (IsUnitaryCols.pinv_eq_inv_mul_transpose hQ isUnit_one (_root_.Matrix.mul_one Q).symm)
  exact ⟨hpinv, by
    rw [← hpinv, ← complRangeProjector_def]; exact l2_opNorm_complRangeProjector_le_one Q⟩

private lemma bjorck_eta_inequalities {η : ℝ} (hη : 0 ≤ η) (hβ : (Real.sqrt 2 + 1) * η < 1) :
    η < 1 / 2 ∧ 2 * η + η ^ 2 ≤ (Real.sqrt 2 + 1) * η ∧
      1 - (Real.sqrt 2 + 1) * η ≤ (Real.sqrt (1 - η ^ 2) - η) ^ 2 ∧
      0 < Real.sqrt (1 - η ^ 2) - η ∧
      1 - (Real.sqrt 2 + 1) * η ≤ (1 - 2 * η ^ 2) ^ 2 ∧ 0 < 1 - 2 * η ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, hsq2]
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2, hsq2]
  have hη_lt : η < Real.sqrt 2 - 1 := by
    nlinarith [hβ, show (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 by nlinarith [hsq2], hsq2_gt]
  have hη_half : η < 1 / 2 := by linarith [hη_lt, hsq2_lt]
  have hsqrt_le : Real.sqrt (1 - η ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg η])).trans_eq Real.sqrt_one
  have hlt_sqrt : Real.sqrt (η ^ 2) < Real.sqrt (1 - η ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg η) (by nlinarith [hη, hη_lt, hsq2, hsq2_lt])
  rw [Real.sqrt_sq hη] at hlt_sqrt
  refine ⟨hη_half, by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη_lt.le)], ?_, by linarith,
    by nlinarith [sq_nonneg η, mul_nonneg hη (sub_nonneg.mpr hη_half.le), hsq2_gt],
    by nlinarith [hη, hη_half]⟩
  have hle1 : 2 * η * Real.sqrt (1 - η ^ 2) ≤ 2 * η :=
    (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (mul_one _)
  nlinarith [Real.sq_sqrt (by nlinarith [hη, hη_half] : 0 ≤ 1 - η ^ 2), hle1, hsq2_gt, hη]

private lemma isUnit_and_opNorm_inv_le_of_coercive {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hcoerc : ∀ w : EuclideanSpace ℝ n, γ * ‖w‖ ≤ ‖M.toEuclideanLin w‖) :
    IsUnit M ∧ ‖M⁻¹‖ ≤ γ⁻¹ := by
  have hunit : IsUnit M := mulVec_injective_iff_isUnit.mp fun u v huv ↦ by
    let w : EuclideanSpace ℝ n := WithLp.toLp 2 (u - v)
    have hle := hcoerc w
    rw [show M.toEuclideanLin w = 0 from
      WithLp.ofLp_injective 2 (by simp [w, toLpLin_apply, mulVec_sub, huv]), norm_zero] at hle
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hγ) (norm_nonneg _))))
  refine ⟨hunit, ?_⟩; rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le) fun y ↦ ?_
  change ‖M⁻¹.toEuclideanLin y‖ ≤ γ⁻¹ * ‖y‖
  have h := hcoerc (M⁻¹.toEuclideanLin y)
  rw [← toEuclideanLin_mul_apply_aux, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hunit)] at h
  simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at h
  rwa [inv_mul_eq_div, le_div_iff₀' hγ]

private lemma minSingularValue_ge_of_coercive {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} {γ : ℝ}
    (hcoerc : ∀ w : EuclideanSpace ℝ n, γ * ‖w‖ ≤ ‖M.toEuclideanLin w‖) :
    γ ≤ M.minSingularValue := by
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨Fintype.card n - 1, by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
  have h := hcoerc (M.toEuclideanLin.rightSingularBasis i₀)
  rwa [M.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀, mul_one,
    M.toEuclideanLin.norm_apply_rightSingularBasis i₀, ← minSingularValue_def] at h

private lemma minSingularValue_transpose_mul_comm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q₁ Q₂ : Matrix m n ℝ) :
    (Q₁ᵀ * Q₂).minSingularValue = (Q₂ᵀ * Q₁).minSingularValue := by
  classical
  have hadj : LinearMap.adjoint (Q₂ᵀ * Q₁).toEuclideanLin = (Q₁ᵀ * Q₂).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose]
  rw [minSingularValue_def, minSingularValue_def, ← hadj, LinearMap.singularValues_adjoint]

private lemma opNorm_one_sub_mul_transpose_le_of_coercive {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Q₁ Q₂ : Matrix m n ℝ} {c : ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hQ₂ : Q₂.IsUnitaryCols) (hc_nn : 0 ≤ c) (hc_le : c ≤ 1)
    (hσ : c ≤ (Q₁ᵀ * Q₂).minSingularValue) :
    ‖(1 - Q₁ * Q₁ᵀ) * Q₂‖ ≤ Real.sqrt (1 - c ^ 2) := by
  have h1_nn : 0 ≤ 1 - c ^ 2 := by nlinarith [hc_nn, hc_le]
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  change ‖((1 - Q₁ * Q₁ᵀ) * Q₂).toEuclideanLin w‖ ≤ Real.sqrt (1 - c ^ 2) * ‖w‖
  have hpyth := hQ₁.norm_sq_eq_add_norm_sq_sub_proj (Q₂.toEuclideanLin w)
  simp only [conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply_aux] at hpyth
  have hsub_eq : Q₂.toEuclideanLin w - (Q₁ * (Q₁ᵀ * Q₂)).toEuclideanLin w =
      ((1 - Q₁ * Q₁ᵀ) * Q₂).toEuclideanLin w := by
    rw [_root_.Matrix.sub_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc, map_sub,
      LinearMap.sub_apply]
  have hge := (mul_le_mul_of_nonneg_right hσ (norm_nonneg w)).trans
    ((Q₁ᵀ * Q₂).minSingularValue_mul_norm_le w)
  have hsq : c ^ 2 * ‖w‖ ^ 2 ≤ ‖(Q₁ᵀ * Q₂).toEuclideanLin w‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (mul_nonneg hc_nn (norm_nonneg w)) hge 2; rwa [mul_pow] at hp
  rw [hQ₂.norm_toEuclideanLin w, hsub_eq] at hpyth
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w))).mp
    (by rw [mul_pow, Real.sq_sqrt h1_nn]; linarith)

private lemma unitaryCols_perturbed_subspace_bounds {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {Q Qᵢ Δ : Matrix m n ℝ} {Sᵢ : Matrix n n ℝ}
    {η : ℝ} (hQ : Q.IsUnitaryCols) (hQᵢ : Qᵢ.IsUnitaryCols)
    (hB : Q + Δ = Qᵢ * Sᵢ) (hη : 0 ≤ η) (hη1 : η < 1) (hΔ : ‖Δ‖ ≤ η) :
    (∀ w : EuclideanSpace ℝ n, Real.sqrt (1 - η ^ 2) * ‖w‖ ≤ ‖(Qᵢᵀ * Q).toEuclideanLin w‖) ∧
      ‖(1 - Q * Qᵀ) * Qᵢ‖ ≤ η := by
  have hPi_B : (1 - Qᵢ * Qᵢᵀ) * (Q + Δ) = 0 := by
    have hQiTQi : Qᵢᵀ * Qᵢ = 1 := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQᵢ
    rw [hB, _root_.Matrix.sub_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc Qᵢ Qᵢᵀ (Qᵢ * Sᵢ),
      ← _root_.Matrix.mul_assoc Qᵢᵀ Qᵢ Sᵢ, hQiTQi, _root_.Matrix.one_mul, sub_self]
  have h1_nn : 0 ≤ 1 - η ^ 2 := by nlinarith [hη, hη1]
  have hcoerc_QiTQ : ∀ w : EuclideanSpace ℝ n,
      Real.sqrt (1 - η ^ 2) * ‖w‖ ≤ ‖(Qᵢᵀ * Q).toEuclideanLin w‖ := fun w ↦ by
    have hpyth := hQᵢ.norm_sq_eq_add_norm_sq_sub_proj (Q.toEuclideanLin w)
    simp only [conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply_aux] at hpyth
    have hproj_eq : Q.toEuclideanLin w - (Qᵢ * (Qᵢᵀ * Q)).toEuclideanLin w =
        -((1 - Qᵢ * Qᵢᵀ) * Δ).toEuclideanLin w := by
      have hzero : ((1 - Qᵢ * Qᵢᵀ) * (Q + Δ)).toEuclideanLin w = 0 := by simp [hPi_B]
      rw [_root_.Matrix.mul_add, map_add, LinearMap.add_apply, _root_.Matrix.sub_mul,
        _root_.Matrix.one_mul, _root_.Matrix.mul_assoc, map_sub, LinearMap.sub_apply] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    have hproj_le : ‖Q.toEuclideanLin w - (Qᵢ * (Qᵢᵀ * Q)).toEuclideanLin w‖ ≤ η * ‖w‖ := by
      rw [hproj_eq, norm_neg]
      exact ((norm_toEuclideanLin_le_opNorm_aux _ w).trans (mul_le_mul_of_nonneg_right
        ((l2_opNorm_mul _ _).trans (mul_le_mul (one_sub_unitaryCols_opNorm_le_one hQᵢ).2 hΔ
          (norm_nonneg Δ) zero_le_one)) (norm_nonneg w))).trans_eq (by ring)
    have hproj_sq := (pow_le_pow_left₀ (norm_nonneg _) hproj_le 2).trans_eq (mul_pow η ‖w‖ 2)
    rw [hQ.norm_toEuclideanLin w] at hpyth
    exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)) (norm_nonneg _)).mp
      (by rw [mul_pow, Real.sq_sqrt h1_nn]; linarith)
  refine ⟨hcoerc_QiTQ, ?_⟩
  have hsqrt_le : Real.sqrt (1 - η ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg η])).trans_eq Real.sqrt_one
  exact (opNorm_one_sub_mul_transpose_le_of_coercive hQ hQᵢ (Real.sqrt_nonneg _) hsqrt_le
    ((minSingularValue_ge_of_coercive hcoerc_QiTQ).trans_eq
      (minSingularValue_transpose_mul_comm Q Qᵢ).symm)).trans_eq
    (by rw [Real.sq_sqrt h1_nn, sub_sub_cancel, Real.sqrt_sq hη])

private lemma oblique_projector_opNorm_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] {Q₁ Q₂ : Matrix m n ℝ} {σ₀ : ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hQ₂ : Q₂.IsUnitaryCols) (hσ₀_pos : 0 < σ₀)
    (hcoerc : ∀ u : EuclideanSpace ℝ n, σ₀ * ‖u‖ ≤ ‖(Q₂ᵀ * Q₁).toEuclideanLin u‖) :
    IsUnit (Q₂ᵀ * Q₁) ∧ ‖(1 : Matrix m m ℝ) - Q₁ * (Q₂ᵀ * Q₁)⁻¹ * Q₂ᵀ‖ ≤ σ₀⁻¹ := by
  obtain ⟨hunit, hinv_le⟩ := isUnit_and_opNorm_inv_le_of_coercive hσ₀_pos hcoerc
  refine ⟨hunit, ?_⟩
  have hdet : IsUnit (Q₂ᵀ * Q₁).det := (Q₂ᵀ * Q₁).isUnit_iff_isUnit_det.mp hunit
  have hσ_ge : σ₀ ≤ (Q₂ᵀ * Q₁).minSingularValue := minSingularValue_ge_of_coercive hcoerc
  have hσ₀_le_one : σ₀ ≤ 1 := hσ_ge.trans (((Q₂ᵀ * Q₁).minSingularValue_le_opNorm).trans
    (((l2_opNorm_mul _ _).trans (mul_le_mul (IsUnitaryCols.l2_opNorm_transpose_le_one hQ₂)
      (IsUnitaryCols.l2_opNorm_le_one hQ₁)
      (norm_nonneg _) zero_le_one)).trans_eq (one_mul 1)))
  let R₁₂ : Matrix m n ℝ := (1 - Q₁ * Q₁ᵀ) * Q₂
  have hperp_norm_sq : ‖R₁₂ᵀ‖ ^ 2 ≤ 1 - σ₀ ^ 2 := by
    rw [opNorm_transpose_eq R₁₂]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (opNorm_one_sub_mul_transpose_le_of_coercive hQ₁ hQ₂ hσ₀_pos.le hσ₀_le_one
        (hσ_ge.trans_eq (minSingularValue_transpose_mul_comm Q₁ Q₂).symm)) 2).trans_eq
      (Real.sq_sqrt (by nlinarith [hσ₀_pos, hσ₀_le_one]))
  set P : Matrix m m ℝ := Q₁ * (Q₂ᵀ * Q₁)⁻¹ * Q₂ᵀ
  have hP_Q₁ : (1 - P) * Q₁ = 0 := by
    dsimp [P]; rw [_root_.Matrix.sub_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc _ Q₂ᵀ Q₁,
      _root_.Matrix.mul_assoc Q₁ _ (Q₂ᵀ * Q₁), nonsing_inv_mul (Q₂ᵀ * Q₁) hdet,
      _root_.Matrix.mul_one, sub_self]
  obtain ⟨hQ₁_pinv, hQ₁_proj_le⟩ := one_sub_unitaryCols_opNorm_le_one hQ₁
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ₀_pos.le) fun v ↦ ?_
  change ‖(1 - P).toEuclideanLin v‖ ≤ σ₀⁻¹ * ‖v‖
  let z : EuclideanSpace ℝ m := (1 - Q₁ * Q₁ᵀ).toEuclideanLin v
  have hz_le : ‖z‖ ≤ ‖v‖ := by
    simpa [z, one_mul] using (norm_toEuclideanLin_le_opNorm_aux (1 - Q₁ * Q₁ᵀ) v).trans
      (mul_le_mul_of_nonneg_right hQ₁_proj_le (norm_nonneg v))
  have hz_idem : (1 - Q₁ * Q₁ᵀ).toEuclideanLin z = z := by
    dsimp [z]; rw [← toEuclideanLin_mul_apply_aux, ← hQ₁_pinv, ← complRangeProjector_def,
      complRangeProjector_mul_self]
  have hQ₁Tz : Q₁ᵀ.toEuclideanLin z = 0 := by
    dsimp [z]; rw [← toEuclideanLin_mul_apply_aux, ← hQ₁_pinv, ← complRangeProjector_def,
      transpose_mul_complRangeProjector, map_zero, LinearMap.zero_apply]
  let y : EuclideanSpace ℝ n := ((Q₂ᵀ * Q₁)⁻¹ * Q₂ᵀ).toEuclideanLin z
  have hv_decomp : (1 - P).toEuclideanLin v = z - Q₁.toEuclideanLin y := by
    conv_lhs => rw [show v = Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin v) + z by
      dsimp [z]; rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply_aux]
      simp [toEuclideanLin, toLpLin_one]]
    rw [map_add, ← toEuclideanLin_mul_apply_aux, hP_Q₁, map_zero, LinearMap.zero_apply, zero_add,
      map_sub, LinearMap.sub_apply]
    simp only [P, y, toEuclideanLin_mul_apply_aux, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have horth : ⟪z, -(Q₁.toEuclideanLin y)⟫_ℝ = 0 := by
    rw [inner_neg_right, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hQ₁Tz, inner_zero_left, neg_zero]
  have hpyth_v : ‖(1 - P).toEuclideanLin v‖ ^ 2 = ‖z‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [hv_decomp, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z (-(Q₁.toEuclideanLin y)) horth,
      norm_neg, ← sq, ← sq, hQ₁.norm_toEuclideanLin y]
  have hy_eq : y = ((Q₂ᵀ * Q₁)⁻¹ * R₁₂ᵀ).toEuclideanLin z := by
    dsimp [y, R₁₂]; conv_lhs => rw [← hz_idem]
    rw [← toEuclideanLin_mul_apply_aux, transpose_mul, transpose_sub, transpose_one,
      transpose_mul, transpose_transpose, _root_.Matrix.mul_assoc]
  have hy_sq : ‖y‖ ^ 2 ≤ ((1 - σ₀ ^ 2) / σ₀ ^ 2) * ‖z‖ ^ 2 := by
    have hy_le : ‖y‖ ≤ (‖(Q₂ᵀ * Q₁)⁻¹‖ * ‖R₁₂ᵀ‖) * ‖z‖ :=
      hy_eq ▸ (norm_toEuclideanLin_le_opNorm_aux _ z).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg z))
    have hy_sq1 := (pow_le_pow_left₀ (norm_nonneg _) hy_le 2).trans_eq
      (by ring : ((‖(Q₂ᵀ * Q₁)⁻¹‖ * ‖R₁₂ᵀ‖) * ‖z‖) ^ 2 =
        (‖(Q₂ᵀ * Q₁)⁻¹‖ ^ 2 * ‖R₁₂ᵀ‖ ^ 2) * ‖z‖ ^ 2)
    have hinv_sq := (pow_le_pow_left₀ (norm_nonneg _) hinv_le 2).trans_eq (inv_pow σ₀ 2)
    refine hy_sq1.trans ?_; rw [div_eq_mul_inv, mul_comm (1 - σ₀ ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hinv_sq hperp_norm_sq (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg σ₀)))
      (sq_nonneg ‖z‖)
  have hσ_ne : σ₀ ≠ 0 := hσ₀_pos.ne'
  have htot_sq : ‖(1 - P).toEuclideanLin v‖ ^ 2 ≤ (σ₀⁻¹ * ‖v‖) ^ 2 := by
    calc ‖(1 - P).toEuclideanLin v‖ ^ 2 ≤ ‖z‖ ^ 2 + ((1 - σ₀ ^ 2) / σ₀ ^ 2) * ‖z‖ ^ 2 := by
            rw [hpyth_v]; linarith
      _ = (σ₀⁻¹) ^ 2 * ‖z‖ ^ 2 := by field_simp; ring
      _ ≤ (σ₀⁻¹ * ‖v‖) ^ 2 := (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) hz_le 2) (sq_nonneg _)).trans_eq (mul_pow _ _ 2).symm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hσ₀_pos.le) (norm_nonneg v))).mp
    htot_sq

private lemma bjorck_Q2T_B1_inv_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Q Q₂ Δ₁ : Matrix m n ℝ} {η β : ℝ} (hQ₂ : Q₂.IsUnitaryCols)
    (hcoerc_Q2Q : ∀ w : EuclideanSpace ℝ n,
      Real.sqrt (1 - η ^ 2) * ‖w‖ ≤ ‖(Q₂ᵀ * Q).toEuclideanLin w‖)
    (hΔ₁ : ‖Δ₁‖ ≤ η) (hdiff_pos : 0 < Real.sqrt (1 - η ^ 2) - η)
    (hdiff_sq : 1 - β ≤ (Real.sqrt (1 - η ^ 2) - η) ^ 2) (hβ_lt : β < 1) :
    ‖(Q₂ᵀ * (Q + Δ₁))⁻¹‖ ≤ 1 / Real.sqrt (1 - β) := by
  classical
  have hcoerc : ∀ w : EuclideanSpace ℝ n,
      (Real.sqrt (1 - η ^ 2) - η) * ‖w‖ ≤ ‖(Q₂ᵀ * (Q + Δ₁)).toEuclideanLin w‖ := fun w ↦ by
    have hsub : (Q₂ᵀ * Q).toEuclideanLin w =
        (Q₂ᵀ * (Q + Δ₁)).toEuclideanLin w - (Q₂ᵀ * Δ₁).toEuclideanLin w := by
      rw [_root_.Matrix.mul_add, map_add, LinearMap.add_apply, add_sub_cancel_right]
    have htri := hsub ▸
      norm_sub_le ((Q₂ᵀ * (Q + Δ₁)).toEuclideanLin w) ((Q₂ᵀ * Δ₁).toEuclideanLin w)
    have herr : ‖(Q₂ᵀ * Δ₁).toEuclideanLin w‖ ≤ η * ‖w‖ :=
      ((norm_toEuclideanLin_le_opNorm_aux _ w).trans (mul_le_mul_of_nonneg_right
        ((l2_opNorm_mul _ _).trans (mul_le_mul (IsUnitaryCols.l2_opNorm_transpose_le_one hQ₂) hΔ₁
          (norm_nonneg Δ₁) zero_le_one)) (norm_nonneg w))).trans_eq (by ring)
    linarith [hcoerc_Q2Q w]
  refine (isUnit_and_opNorm_inv_le_of_coercive hdiff_pos hcoerc).2.trans ?_; rw [one_div]
  exact inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hβ_lt))
    (by rw [← Real.sqrt_sq hdiff_pos.le]; exact Real.sqrt_le_sqrt hdiff_sq)

private lemma gram_inv_mul_transpose_qr {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B₁ B₂ Q₂ : Matrix m n ℝ} {R S₂ : Matrix n n ℝ}
    (hdetR : IsUnit R.det) (hdetS₂ : IsUnit S₂.det) (hB₂_qr : B₂ = Q₂ * S₂) :
    ((B₂ * R)ᵀ * (B₁ * R))⁻¹ * (B₂ * R)ᵀ = R⁻¹ * (Q₂ᵀ * B₁)⁻¹ * Q₂ᵀ := by
  have hdetRT : IsUnit Rᵀ.det := det_transpose R ▸ hdetR
  have hdetS₂T : IsUnit S₂ᵀ.det := det_transpose S₂ ▸ hdetS₂
  have hG : (B₂ * R)ᵀ * (B₁ * R) = Rᵀ * S₂ᵀ * (Q₂ᵀ * B₁) * R := by
    rw [hB₂_qr]; simp only [transpose_mul, _root_.Matrix.mul_assoc]
  rw [hG, _root_.Matrix.mul_inv_rev, _root_.Matrix.mul_inv_rev, _root_.Matrix.mul_inv_rev, hB₂_qr,
    transpose_mul, transpose_mul]
  calc R⁻¹ * ((Q₂ᵀ * B₁)⁻¹ * ((S₂ᵀ)⁻¹ * (Rᵀ)⁻¹)) * (Rᵀ * (S₂ᵀ * Q₂ᵀ))
      = R⁻¹ * (Q₂ᵀ * B₁)⁻¹ * ((S₂ᵀ)⁻¹ * ((Rᵀ)⁻¹ * Rᵀ) * S₂ᵀ) * Q₂ᵀ := by
          simp only [_root_.Matrix.mul_assoc]
    _ = R⁻¹ * (Q₂ᵀ * B₁)⁻¹ * Q₂ᵀ := by
        rw [nonsing_inv_mul Rᵀ hdetRT, _root_.Matrix.mul_one, nonsing_inv_mul S₂ᵀ hdetS₂T,
          _root_.Matrix.mul_one]

section MainTheorems
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]

/-- **Björck's two-sided saddle-point inverse and block norm bounds**: for full-column-rank
`A : Matrix m n ℝ` (`[Nonempty n]`), `0 ≤ ε`, `β := (√2 + 1) * ε * rectCondNumber A < 1`,
`χ := rectCondNumber A / √(1 - β)`, and `‖E₁‖, ‖E₂‖ ≤ ε * ‖A‖`, `A₁`, `A₂` have full column rank
and `G = A₂ᵀ * A₁` and `twoSidedSaddleMatrix A₁ A₂` are nonsingular with bounded inverse blocks. -/
theorem bjorck_twoSidedSaddle_inverse_bounds {A E₁ E₂ : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε)
    (hE₁ : ‖E₁‖ ≤ ε * ‖A‖) (hE₂ : ‖E₂‖ ≤ ε * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    let A₁ := A + E₁
    let A₂ := A + E₂
    let G := A₂ᵀ * A₁
    Function.Injective A₁.mulVec ∧ Function.Injective A₂.mulVec ∧ IsUnit G ∧
      IsUnit (twoSidedSaddleMatrix A₁ A₂) ∧
      (twoSidedSaddleMatrix A₁ A₂)⁻¹ =
        fromBlocks (1 - A₁ * G⁻¹ * A₂ᵀ) (A₁ * G⁻¹) (G⁻¹ * A₂ᵀ) (-G⁻¹) ∧
      ‖(1 : Matrix m m ℝ) - A₁ * G⁻¹ * A₂ᵀ‖ ≤ 1 / Real.sqrt (1 - β) ∧
      ‖A₁ * G⁻¹‖ ≤ χ / ‖A‖ ∧ ‖G⁻¹ * A₂ᵀ‖ ≤ χ / ‖A‖ ∧
      ‖G⁻¹‖ ≤ χ ^ 2 / ‖A‖ ^ 2 := by
  intro β χ A₁ A₂ G
  set η : ℝ := ε * rectCondNumber A
  have hη_nn : 0 ≤ η := mul_nonneg hε (rectCondNumber_nonneg A)
  have hβ_eq : β = (Real.sqrt 2 + 1) * η := by dsimp [β, η]; ring
  obtain ⟨hη_half, hquad, hdiff_sq_raw, hdiff_pos, h2η2_sq_raw, h2η2_pos⟩ :=
    bjorck_eta_inequalities hη_nn (hβ_eq ▸ hβ)
  have hη1 : η < 1 := by linarith [hη_half]
  have h1_sub_β_pos : 0 < 1 - β := sub_pos.mpr hβ
  have hA_pos : 0 < ‖A‖ := opNorm_pos_of_mulVec_injective hA
  obtain ⟨Q, R, hQ, -, hR, hAQR⟩ := exists_thin_polar_of_mulVec_injective hA
  have hdetR : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  have hRinv_norm : ‖R⁻¹‖ = ‖A.pinv‖ :=
    (IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hQ hR hAQR).symm
  have hRinv_eq : ‖R⁻¹‖ = rectCondNumber A / ‖A‖ := by
    rw [hRinv_norm, rectCondNumber_def, mul_div_cancel_left₀ _ hA_pos.ne']
  have hχ_div : ‖R⁻¹‖ * (1 / Real.sqrt (1 - β)) = χ / ‖A‖ := by rw [hRinv_eq]; dsimp [χ]; ring
  let Δ₁ := E₁ * R⁻¹; let Δ₂ := E₂ * R⁻¹; let B₁ := Q + Δ₁; let B₂ := Q + Δ₂
  have hΔ_bound {E : Matrix m n ℝ} (hE : ‖E‖ ≤ ε * ‖A‖) : ‖E * R⁻¹‖ ≤ η :=
    ((l2_opNorm_mul _ _).trans (mul_le_mul hE hRinv_norm.le (norm_nonneg _)
      (by positivity))).trans_eq (by dsimp [η]; rw [rectCondNumber_def]; ring)
  have hΔ₁_le : ‖Δ₁‖ ≤ η := hΔ_bound hE₁; have hΔ₂_le : ‖Δ₂‖ ≤ η := hΔ_bound hE₂
  have hA₁_eq : A₁ = B₁ * R := by
    dsimp [A₁, B₁, Δ₁]; rw [_root_.Matrix.add_mul, _root_.Matrix.mul_assoc, nonsing_inv_mul R hdetR,
      _root_.Matrix.mul_one, ← hAQR]
  have hA₂_eq : A₂ = B₂ * R := by
    dsimp [A₂, B₂, Δ₂]; rw [_root_.Matrix.add_mul, _root_.Matrix.mul_assoc, nonsing_inv_mul R hdetR,
      _root_.Matrix.mul_one, ← hAQR]
  have hinj_pert {E : Matrix m n ℝ} (hE : ‖E‖ ≤ ε * ‖A‖) : Function.Injective (A + E).mulVec :=
    (mulVec_injective_add_and_l2_opNorm_pinv_le hA
      (((mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans_eq
        (by dsimp [η]; rw [rectCondNumber_def]; ring)).trans_lt hη1)).1
  have hinj_A₁ := hinj_pert hE₁; have hinj_A₂ := hinj_pert hE₂
  have hinj_B {B M : Matrix m n ℝ} (hBM : M = B * R) (hinjM : Function.Injective M.mulVec) :
      Function.Injective B.mulVec := fun x y hxy ↦ by
    have h1 : M *ᵥ (R⁻¹ *ᵥ x) = M *ᵥ (R⁻¹ *ᵥ y) := by
      rw [hBM, mulVec_mulVec, _root_.Matrix.mul_assoc, mul_nonsing_inv R hdetR,
        _root_.Matrix.mul_one, mulVec_mulVec, _root_.Matrix.mul_assoc, mul_nonsing_inv R hdetR,
        _root_.Matrix.mul_one, hxy]
    simpa [mulVec_mulVec, mul_nonsing_inv R hdetR] using congrArg (R *ᵥ ·) (hinjM h1)
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ
  let F : Matrix n n ℝ := Qᵀ * Δ₁ + Δ₂ᵀ * Q + Δ₂ᵀ * Δ₁
  have hB₂TB₁ : B₂ᵀ * B₁ = 1 + F := by
    dsimp [B₁, B₂, F]
    simp only [transpose_add, _root_.Matrix.add_mul, _root_.Matrix.mul_add, hQTQ]; abel
  have hF_le : ‖F‖ ≤ β := by
    have h1 := ((l2_opNorm_mul _ _).trans (mul_le_mul
      (IsUnitaryCols.l2_opNorm_transpose_le_one hQ) hΔ₁_le
      (norm_nonneg _) zero_le_one)).trans_eq (one_mul η)
    have hΔ₂T_le : ‖Δ₂ᵀ‖ ≤ η := (opNorm_transpose_eq Δ₂).trans_le hΔ₂_le
    have h2 := ((l2_opNorm_mul _ _).trans (mul_le_mul hΔ₂T_le (IsUnitaryCols.l2_opNorm_le_one hQ)
      (norm_nonneg _) hη_nn)).trans_eq (mul_one η)
    have h3 := ((l2_opNorm_mul _ _).trans (mul_le_mul hΔ₂T_le hΔ₁_le
      (norm_nonneg _) hη_nn)).trans_eq (sq η).symm
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
      h3)).trans ((by ring : η + η + η ^ 2 = 2 * η + η ^ 2).trans_le (hβ_eq ▸ hquad))
  obtain ⟨h1F_unit, h1F_inv_raw⟩ := isUnit_add_and_l2_opNorm_inv_le isUnit_one
    (show ‖(1 : Matrix n n ℝ)⁻¹‖ * ‖F‖ < 1 by
      rw [inv_one]
      exact ((mul_le_mul_of_nonneg_right _root_.Matrix.l2_opNorm_one_le (norm_nonneg F)).trans_eq
        (one_mul _)).trans_lt (hF_le.trans_lt hβ))
  have h1F_inv_le : ‖(1 + F)⁻¹‖ ≤ 1 / (1 - β) := by
    have hone : ‖(1 : Matrix n n ℝ)⁻¹‖ = 1 := by
      rw [inv_one, ← diagonal_one, l2_opNorm_diagonal]; simp
    rw [hone, one_mul] at h1F_inv_raw
    exact h1F_inv_raw.trans (div_le_div_of_nonneg_left zero_le_one h1_sub_β_pos
      (sub_le_sub_left hF_le 1))
  have hG_fac : G = Rᵀ * (1 + F) * R := by
    dsimp [G]; rw [hA₁_eq, hA₂_eq]; simp only [transpose_mul, _root_.Matrix.mul_assoc]
    rw [← _root_.Matrix.mul_assoc B₂ᵀ B₁ R, hB₂TB₁]
  have hG_unit : IsUnit G := by
    rw [hG_fac]
    exact ((Rᵀ.isUnit_iff_isUnit_det.mpr (det_transpose R ▸ hdetR)).mul h1F_unit).mul hR
  have hG_inv_le : ‖G⁻¹‖ ≤ χ ^ 2 / ‖A‖ ^ 2 := by
    have hχ_sq : ‖R⁻¹‖ * (1 / (1 - β)) * ‖R⁻¹‖ = χ ^ 2 / ‖A‖ ^ 2 := by
      rw [hRinv_eq]; dsimp [χ]; rw [div_pow, Real.sq_sqrt h1_sub_β_pos.le]
      have hne1 : ‖A‖ ≠ 0 := hA_pos.ne'; have hne2 : 1 - β ≠ 0 := h1_sub_β_pos.ne'; field_simp
    have hG_inv_eq : G⁻¹ = R⁻¹ * (1 + F)⁻¹ * (R⁻¹)ᵀ := by
      rw [hG_fac, _root_.Matrix.mul_inv_rev, _root_.Matrix.mul_inv_rev, transpose_nonsing_inv,
        _root_.Matrix.mul_assoc]
    rw [hG_inv_eq]
    exact (((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (by
        rw [opNorm_transpose_eq R⁻¹]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1F_inv_le (norm_nonneg R⁻¹))
          (norm_nonneg R⁻¹))).trans_eq hχ_sq
  obtain ⟨Q₁, S₁, hQ₁, -, hS₁, hB₁_qr⟩ :=
    exists_thin_polar_of_mulVec_injective (hinj_B hA₁_eq hinj_A₁)
  obtain ⟨Q₂, S₂, hQ₂, -, hS₂, hB₂_qr⟩ :=
    exists_thin_polar_of_mulVec_injective (hinj_B hA₂_eq hinj_A₂)
  have hdetS₁ : IsUnit S₁.det := S₁.isUnit_iff_isUnit_det.mp hS₁
  have hdetS₂ : IsUnit S₂.det := S₂.isUnit_iff_isUnit_det.mp hS₂
  obtain ⟨hcoerc_Q1Q, hperp_Q1⟩ :=
    unitaryCols_perturbed_subspace_bounds hQ hQ₁ hB₁_qr hη_nn hη1 hΔ₁_le
  obtain ⟨hcoerc_Q2Q, hperp_Q2⟩ :=
    unitaryCols_perturbed_subspace_bounds hQ hQ₂ hB₂_qr hη_nn hη1 hΔ₂_le
  have hdiff_sq : 1 - β ≤ (Real.sqrt (1 - η ^ 2) - η) ^ 2 := by rwa [hβ_eq]
  have h2η2_sq : 1 - β ≤ (1 - 2 * η ^ 2) ^ 2 := by rwa [hβ_eq]
  have hGinv_A2T : G⁻¹ * A₂ᵀ = R⁻¹ * (Q₂ᵀ * B₁)⁻¹ * Q₂ᵀ := by
    dsimp [G]; rw [hA₁_eq, hA₂_eq]; exact gram_inv_mul_transpose_qr hdetR hdetS₂ hB₂_qr
  have hGinv_A2T_le : ‖G⁻¹ * A₂ᵀ‖ ≤ χ / ‖A‖ := by
    rw [hGinv_A2T, ← conjTranspose_eq_transpose_of_trivial,
      IsUnitaryCols.l2_opNorm_right_mul_conjTranspose hQ₂]
    exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (bjorck_Q2T_B1_inv_le hQ₂ hcoerc_Q2Q hΔ₁_le hdiff_pos hdiff_sq hβ)
      (norm_nonneg R⁻¹))).trans_eq hχ_div
  have hA1_Ginv_le : ‖A₁ * G⁻¹‖ ≤ χ / ‖A‖ := by
    have hA1_Ginv_T : (A₁ * G⁻¹)ᵀ = R⁻¹ * (Q₁ᵀ * B₂)⁻¹ * Q₁ᵀ := by
      rw [transpose_mul, transpose_nonsing_inv]
      dsimp [G]; rw [transpose_mul, transpose_transpose, hA₁_eq, hA₂_eq]
      exact gram_inv_mul_transpose_qr hdetR hdetS₁ hB₁_qr
    rw [← opNorm_transpose_eq (A₁ * G⁻¹), hA1_Ginv_T, ← conjTranspose_eq_transpose_of_trivial,
      IsUnitaryCols.l2_opNorm_right_mul_conjTranspose hQ₁]
    exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (bjorck_Q2T_B1_inv_le hQ₁ hcoerc_Q1Q hΔ₂_le hdiff_pos hdiff_sq hβ)
      (norm_nonneg R⁻¹))).trans_eq hχ_div
  have hcoerc_Q2Q1 : ∀ u : EuclideanSpace ℝ n,
      (1 - 2 * η ^ 2) * ‖u‖ ≤ ‖(Q₂ᵀ * Q₁).toEuclideanLin u‖ := fun u ↦ by
    have hsplit_Q₁ : Q₁ = Q * (Qᵀ * Q₁) + (1 - Q * Qᵀ) * Q₁ := by
      rw [_root_.Matrix.sub_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc, add_sub_cancel]
    have hlhs : (Q₂ᵀ * Q₁).toEuclideanLin u =
        (Q₂ᵀ * Q).toEuclideanLin ((Qᵀ * Q₁).toEuclideanLin u) +
          (Q₂ᵀ * ((1 - Q * Qᵀ) * Q₁)).toEuclideanLin u := by
      conv_lhs => rw [hsplit_Q₁]
      rw [_root_.Matrix.mul_add, map_add, LinearMap.add_apply, ← toEuclideanLin_mul_apply_aux,
        _root_.Matrix.mul_assoc]
    have hsub : (Q₂ᵀ * Q).toEuclideanLin ((Qᵀ * Q₁).toEuclideanLin u) =
        (Q₂ᵀ * Q₁).toEuclideanLin u - (Q₂ᵀ * ((1 - Q * Qᵀ) * Q₁)).toEuclideanLin u := by
      rw [hlhs, add_sub_cancel_right]
    have htri := hsub ▸ norm_sub_le ((Q₂ᵀ * Q₁).toEuclideanLin u)
      ((Q₂ᵀ * ((1 - Q * Qᵀ) * Q₁)).toEuclideanLin u)
    have hσ_QTQ1 : Real.sqrt (1 - η ^ 2) ≤ (Qᵀ * Q₁).minSingularValue :=
      (minSingularValue_ge_of_coercive hcoerc_Q1Q).trans_eq
        (minSingularValue_transpose_mul_comm Q Q₁).symm
    have hmain : (1 - η ^ 2) * ‖u‖ ≤
        ‖(Q₂ᵀ * Q).toEuclideanLin ((Qᵀ * Q₁).toEuclideanLin u)‖ := by
      have h2 := (mul_le_mul_of_nonneg_right hσ_QTQ1 (norm_nonneg u)).trans
        ((Qᵀ * Q₁).minSingularValue_mul_norm_le u)
      exact ((mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans
        (hcoerc_Q2Q _)).trans_eq' (by rw [← mul_assoc, Real.mul_self_sqrt (by nlinarith)])
    have hrem : ‖(Q₂ᵀ * ((1 - Q * Qᵀ) * Q₁)).toEuclideanLin u‖ ≤ η ^ 2 * ‖u‖ := by
      have hprod_eq : Q₂ᵀ * ((1 - Q * Qᵀ) * Q₁) =
          ((1 - Q * Qᵀ) * Q₂)ᵀ * ((1 - Q * Qᵀ) * Q₁) := by
        rw [transpose_mul, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
        simp only [_root_.Matrix.mul_assoc]
        rw [← _root_.Matrix.mul_assoc (1 - Q * Qᵀ) (1 - Q * Qᵀ) Q₁,
          ← (one_sub_unitaryCols_opNorm_le_one hQ).1, ← complRangeProjector_def,
          complRangeProjector_mul_self]
      rw [hprod_eq]
      exact ((norm_toEuclideanLin_le_opNorm_aux _ u).trans (mul_le_mul_of_nonneg_right
        ((l2_opNorm_mul _ _).trans (mul_le_mul ((opNorm_transpose_eq _).trans_le hperp_Q2)
          hperp_Q1 (norm_nonneg _) hη_nn)) (norm_nonneg u))).trans_eq (by ring)
    linarith
  obtain ⟨-, hoblique_le⟩ := oblique_projector_opNorm_bound hQ₁ hQ₂ h2η2_pos hcoerc_Q2Q1
  have hP_eq : A₁ * G⁻¹ * A₂ᵀ = Q₁ * (Q₂ᵀ * Q₁)⁻¹ * Q₂ᵀ := by
    have hQ2B1_inv : (Q₂ᵀ * B₁)⁻¹ = S₁⁻¹ * (Q₂ᵀ * Q₁)⁻¹ := by
      rw [hB₁_qr, ← _root_.Matrix.mul_assoc, _root_.Matrix.mul_inv_rev]
    rw [_root_.Matrix.mul_assoc A₁ G⁻¹ A₂ᵀ, hGinv_A2T, hQ2B1_inv, hA₁_eq, hB₁_qr]
    calc (Q₁ * S₁ * R) * (R⁻¹ * (S₁⁻¹ * (Q₂ᵀ * Q₁)⁻¹) * Q₂ᵀ)
        = Q₁ * (S₁ * (R * R⁻¹) * S₁⁻¹) * (Q₂ᵀ * Q₁)⁻¹ * Q₂ᵀ := by
          simp only [_root_.Matrix.mul_assoc]
      _ = Q₁ * (Q₂ᵀ * Q₁)⁻¹ * Q₂ᵀ := by
          rw [mul_nonsing_inv R hdetR, _root_.Matrix.mul_one, mul_nonsing_inv S₁ hdetS₁,
            _root_.Matrix.mul_one]
  have htopleft_le : ‖(1 : Matrix m m ℝ) - A₁ * G⁻¹ * A₂ᵀ‖ ≤ 1 / Real.sqrt (1 - β) := by
    rw [hP_eq, one_div]
    exact hoblique_le.trans (inv_anti₀ (Real.sqrt_pos.mpr h1_sub_β_pos)
      (by rw [← Real.sqrt_sq h2η2_pos.le]; exact Real.sqrt_le_sqrt h2η2_sq))
  exact ⟨hinj_A₁, hinj_A₂, hG_unit, isUnit_twoSidedSaddleMatrix_of_isUnit_transpose_mul hG_unit,
    twoSidedSaddleMatrix_inv_of_isUnit_transpose_mul hG_unit, htopleft_le, hA1_Ginv_le,
    hGinv_A2T_le, hG_inv_le⟩

omit [Nonempty n] in
private lemma saddle_error_system_of_perturbed {A E₁ E₂ : Matrix m n ℝ}
    {r r_hat f Δf : EuclideanSpace ℝ m} {x x_hat g Δg : EuclideanSpace ℝ n}
    (hunpert : augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim f.ofLp g.ofLp)
    (hpert : twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim r_hat.ofLp x_hat.ofLp =
      Sum.elim (f + Δf).ofLp (g + Δg).ofLp) :
    twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim (r_hat - r).ofLp (x_hat - x).ofLp =
      Sum.elim (Δf - E₁.toEuclideanLin x).ofLp (Δg - E₂ᵀ.toEuclideanLin r).ofLp := by
  rw [augmentedMatrix_mulVec_sumElim, sum_elim_eq_iff] at hunpert
  rw [twoSidedSaddleMatrix_mulVec_sumElim, sum_elim_eq_iff] at hpert ⊢
  refine ⟨?_, ?_⟩
  · change (r_hat.ofLp - r.ofLp) + (A + E₁) *ᵥ (x_hat.ofLp - x.ofLp) = Δf.ofLp - E₁ *ᵥ x.ofLp
    have h1 := hpert.1; change r_hat.ofLp + (A + E₁) *ᵥ x_hat.ofLp = f.ofLp + Δf.ofLp at h1
    rw [add_mulVec] at h1; rw [mulVec_sub, add_mulVec, add_mulVec]
    linear_combination h1 - hunpert.1
  · change (A + E₂)ᵀ *ᵥ (r_hat.ofLp - r.ofLp) = Δg.ofLp - E₂ᵀ *ᵥ r.ofLp
    have h2 := hpert.2; change (A + E₂)ᵀ *ᵥ r_hat.ofLp = g.ofLp + Δg.ofLp at h2
    rw [transpose_add, add_mulVec] at h2; rw [mulVec_sub, transpose_add, add_mulVec, add_mulVec]
    linear_combination h2 - hunpert.2

omit [Nonempty n] in
private lemma saddle_forward_from_block_inv {A_norm χ c_lead : ℝ} (hA_pos : 0 < A_norm)
    (hχ_nn : 0 ≤ χ) (hc_nn : 0 ≤ c_lead)
    {P_TL : Matrix m m ℝ} {P_TR : Matrix m n ℝ} {P_BL : Matrix n m ℝ} {P_BR : Matrix n n ℝ}
    {p dr : EuclideanSpace ℝ m} {q dx : EuclideanSpace ℝ n} {rhs_f rhs_g : ℝ}
    (hdr_eq : dr = P_TL.toEuclideanLin p + P_TR.toEuclideanLin q)
    (hdx_eq : dx = P_BL.toEuclideanLin p - P_BR.toEuclideanLin q)
    (hTL : ‖P_TL‖ ≤ c_lead) (hTR : ‖P_TR‖ ≤ χ / A_norm)
    (hBL : ‖P_BL‖ ≤ χ / A_norm) (hBR : ‖P_BR‖ ≤ χ ^ 2 / A_norm ^ 2)
    (hp : ‖p‖ ≤ rhs_f) (hq : ‖q‖ ≤ A_norm * rhs_g) :
    A_norm * ‖dx‖ ≤ χ * rhs_f + χ ^ 2 * rhs_g ∧ ‖dr‖ ≤ c_lead * rhs_f + χ * rhs_g := by
  have hA_ne : A_norm ≠ 0 := hA_pos.ne'
  have hdx : ‖dx‖ ≤ (χ / A_norm) * ‖p‖ + (χ ^ 2 / A_norm ^ 2) * ‖q‖ := by
    rw [hdx_eq]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_toEuclideanLin_le_opNorm_aux _ p).trans
        (mul_le_mul hBL le_rfl (norm_nonneg p) (div_nonneg hχ_nn hA_pos.le)))
      ((norm_toEuclideanLin_le_opNorm_aux _ q).trans
        (mul_le_mul hBR le_rfl (norm_nonneg q) (div_nonneg (sq_nonneg χ) (sq_nonneg A_norm)))))
  have hdr : ‖dr‖ ≤ c_lead * ‖p‖ + (χ / A_norm) * ‖q‖ := by
    rw [hdr_eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_toEuclideanLin_le_opNorm_aux _ p).trans
        (mul_le_mul hTL le_rfl (norm_nonneg p) hc_nn))
      ((norm_toEuclideanLin_le_opNorm_aux _ q).trans
        (mul_le_mul hTR le_rfl (norm_nonneg q) (div_nonneg hχ_nn hA_pos.le))))
  refine ⟨?_, ?_⟩
  · calc A_norm * ‖dx‖
        ≤ A_norm * ((χ / A_norm) * rhs_f + (χ ^ 2 / A_norm ^ 2) * (A_norm * rhs_g)) :=
          mul_le_mul_of_nonneg_left (hdx.trans (add_le_add
            (mul_le_mul_of_nonneg_left hp (div_nonneg hχ_nn hA_pos.le))
            (mul_le_mul_of_nonneg_left hq (div_nonneg (sq_nonneg χ) (sq_nonneg A_norm))))) hA_pos.le
      _ = χ * rhs_f + χ ^ 2 * rhs_g := by field_simp
  · calc ‖dr‖ ≤ c_lead * rhs_f + (χ / A_norm) * (A_norm * rhs_g) :=
          hdr.trans (add_le_add (mul_le_mul_of_nonneg_left hp hc_nn)
            (mul_le_mul_of_nonneg_left hq (div_nonneg hχ_nn hA_pos.le)))
      _ = c_lead * rhs_f + χ * rhs_g := by field_simp

/-- **Björck's symmetric saddle-point inverse bounds (`E₁ = E₂ = E`)**: `(A + E).mulVec` is
injective, `IsUnit (augmentedMatrix (A + E))`, `‖(A + E).complRangeProjector‖ ≤ 1`, and
`‖A‖ * ‖(A + E).pinv‖ ≤ rectCondNumber A / √(1 - β)`. -/
theorem bjorck_symmSaddle_inverse_bounds {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε) (hE : ‖E‖ ≤ ε * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    Function.Injective (A + E).mulVec ∧ IsUnit (augmentedMatrix (A + E)) ∧
      ‖(A + E).complRangeProjector‖ ≤ 1 ∧ ‖A‖ * ‖(A + E).pinv‖ ≤ χ := by
  intro β χ
  obtain ⟨hinj, -, -, hM_unit, -, -, -, hpinv_div, -⟩ :=
    bjorck_twoSidedSaddle_inverse_bounds hA hε hE hE hβ
  rw [twoSidedSaddleMatrix_self] at hM_unit
  have hA_pos : 0 < ‖A‖ := opNorm_pos_of_mulVec_injective hA
  have hpinv_eq : (A + E).pinv = ((A + E)ᵀ * (A + E))⁻¹ * (A + E)ᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_mulVec_injective hinj
  exact ⟨hinj, hM_unit, l2_opNorm_complRangeProjector_le_one (A + E),
    hpinv_eq ▸ (mul_le_mul_of_nonneg_left hpinv_div hA_pos.le).trans_eq
      (mul_div_cancel₀ χ hA_pos.ne')⟩

omit [Nonempty n] in
private lemma rhs_sub_opNorm_bounds {A E₁ E₂ : Matrix m n ℝ} {ε : ℝ} (hA_pos : 0 < ‖A‖)
    (hE₁ : ‖E₁‖ ≤ ε * ‖A‖) (hE₂ : ‖E₂‖ ≤ ε * ‖A‖) (Δf r : EuclideanSpace ℝ m)
    (Δg x : EuclideanSpace ℝ n) :
    ‖Δf - E₁.toEuclideanLin x‖ ≤ ‖Δf‖ + ε * ‖A‖ * ‖x‖ ∧
      ‖Δg - E₂ᵀ.toEuclideanLin r‖ ≤ ‖A‖ * (‖Δg‖ / ‖A‖ + ε * ‖r‖) := by
  have hA_ne : ‖A‖ ≠ 0 := hA_pos.ne'
  refine ⟨(norm_sub_le _ _).trans (add_le_add le_rfl ((norm_toEuclideanLin_le_opNorm_aux E₁ x).trans
    (mul_le_mul_of_nonneg_right hE₁ (norm_nonneg x)))), ?_⟩
  have hEr := (norm_toEuclideanLin_le_opNorm_aux E₂ᵀ r).trans
    (mul_le_mul_of_nonneg_right ((opNorm_transpose_eq E₂).trans_le hE₂) (norm_nonneg r))
  exact ((norm_sub_le _ _).trans (add_le_add le_rfl hEr)).trans_eq (by field_simp)

/-- **Björck's symmetric saddle-point perturbation theorem (`E₁ = E₂ = E`)**: under
`Function.Injective A.mulVec`, `0 ≤ ε`, `‖E‖ ≤ ε * ‖A‖`, and `β < 1`, `(r_hat - r, x_hat - x)`
satisfies the sharp forward bounds with unit leading factor on `‖r_hat - r‖`. -/
theorem bjorck_symmSaddle_perturbation {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε) (hE : ‖E‖ ≤ ε * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1)
    {r r_hat f Δf : EuclideanSpace ℝ m} {x x_hat g Δg : EuclideanSpace ℝ n}
    (hunpert : augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim f.ofLp g.ofLp)
    (hpert : augmentedMatrix (A + E) *ᵥ Sum.elim r_hat.ofLp x_hat.ofLp =
      Sum.elim (f + Δf).ofLp (g + Δg).ofLp) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    ‖A‖ * ‖x_hat - x‖ ≤ χ * (‖Δf‖ + ε * ‖A‖ * ‖x‖) + χ ^ 2 * (‖Δg‖ / ‖A‖ + ε * ‖r‖) ∧
      ‖r_hat - r‖ ≤ (‖Δf‖ + ε * ‖A‖ * ‖x‖) + χ * (‖Δg‖ / ‖A‖ + ε * ‖r‖) := by
  intro β χ
  have hA_pos : 0 < ‖A‖ := opNorm_pos_of_mulVec_injective hA
  have hχ_nn : 0 ≤ χ := div_nonneg (rectCondNumber_nonneg A) (Real.sqrt_nonneg _)
  obtain ⟨hinj_AE, -, -, -, -, -, -, hBL_le, hBR_le⟩ :=
    bjorck_twoSidedSaddle_inverse_bounds hA hε hE hE hβ
  rw [← twoSidedSaddleMatrix_self] at hpert
  have herr := saddle_error_system_of_perturbed hunpert hpert
  rw [twoSidedSaddleMatrix_self] at herr
  obtain ⟨hdr, hdx⟩ := (augmentedMatrix_mulVec_sumElim_eq_iff_of_mulVec_injective hinj_AE
    (r_hat - r).ofLp (Δf - E.toEuclideanLin x).ofLp
    (x_hat - x).ofLp (Δg - Eᵀ.toEuclideanLin r).ofLp).mp herr
  obtain ⟨hp_le, hq_le⟩ := rhs_sub_opNorm_bounds hA_pos hE hE Δf r Δg x
  have hpinv_le : ‖(A + E).pinv‖ ≤ χ / ‖A‖ := by
    have hpinv_eq : (A + E).pinv = ((A + E)ᵀ * (A + E))⁻¹ * (A + E)ᵀ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_mulVec_injective hinj_AE
    exact hpinv_eq ▸ hBL_le
  have hcomb := saddle_forward_from_block_inv hA_pos hχ_nn zero_le_one
    (WithLp.ofLp_injective 2 hdr) (WithLp.ofLp_injective 2 hdx)
    (l2_opNorm_complRangeProjector_le_one _) ((opNorm_transpose_eq _).trans_le hpinv_le)
    hpinv_le hBR_le hp_le hq_le
  exact ⟨hcomb.1, by simpa only [one_mul] using hcomb.2⟩

/-- **Björck's two-sided saddle-point forward perturbation theorem**: under
`Function.Injective A.mulVec`, `0 ≤ ε`, `‖E₁‖ ≤ ε * ‖A‖`, `‖E₂‖ ≤ ε * ‖A‖`, and
`β := (√2 + 1) * ε * rectCondNumber A < 1` (`χ := rectCondNumber A / √(1 - β)`), all three forward
sensitivity bounds hold (including the unit-leading coupled residual bound). -/
theorem bjorck_twoSidedSaddle_perturbation {A E₁ E₂ : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε)
    (hE₁ : ‖E₁‖ ≤ ε * ‖A‖) (hE₂ : ‖E₂‖ ≤ ε * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1)
    {r r_hat f Δf : EuclideanSpace ℝ m} {x x_hat g Δg : EuclideanSpace ℝ n}
    (hunpert : augmentedMatrix A *ᵥ Sum.elim r.ofLp x.ofLp = Sum.elim f.ofLp g.ofLp)
    (hpert : twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim r_hat.ofLp x_hat.ofLp =
      Sum.elim (f + Δf).ofLp (g + Δg).ofLp) :
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    ‖A‖ * ‖x_hat - x‖ ≤ χ * (‖Δf‖ + ε * ‖A‖ * ‖x‖) + χ ^ 2 * (‖Δg‖ / ‖A‖ + ε * ‖r‖) ∧
      ‖r_hat - r‖ ≤ (1 / Real.sqrt (1 - β)) * (‖Δf‖ + ε * ‖A‖ * ‖x‖) +
        χ * (‖Δg‖ / ‖A‖ + ε * ‖r‖) ∧
      ‖r_hat - r‖ ≤ (‖Δf‖ + ε * ‖A‖ * ‖x‖) +
        χ * (‖Δg‖ / ‖A‖ + ε * ‖r‖ + 2 * ε * ‖r_hat‖) := by
  intro β χ
  have hA_pos : 0 < ‖A‖ := opNorm_pos_of_mulVec_injective hA
  have hA_ne : ‖A‖ ≠ 0 := hA_pos.ne'
  have hχ_nn : 0 ≤ χ := div_nonneg (rectCondNumber_nonneg A) (Real.sqrt_nonneg _)
  set A₁ := A + E₁; set A₂ := A + E₂; set G := A₂ᵀ * A₁
  obtain ⟨-, -, -, hM_unit, hM_inv, hTL_le, hTR_le, hBL_le, hBR_le⟩ :=
    bjorck_twoSidedSaddle_inverse_bounds hA hε hE₁ hE₂ hβ
  have hdetM := (twoSidedSaddleMatrix A₁ A₂).isUnit_iff_isUnit_det.mp hM_unit
  let p := Δf - E₁.toEuclideanLin x; let q := Δg - E₂ᵀ.toEuclideanLin r
  obtain ⟨hp_le, hq_le⟩ := rhs_sub_opNorm_bounds hA_pos hE₁ hE₂ Δf r Δg x
  have hinv_app : Sum.elim (r_hat - r).ofLp (x_hat - x).ofLp =
      (twoSidedSaddleMatrix A₁ A₂)⁻¹ *ᵥ Sum.elim p.ofLp q.ofLp := by
    have h1 := congrArg (fun v ↦ (twoSidedSaddleMatrix A₁ A₂)⁻¹ *ᵥ v)
      (saddle_error_system_of_perturbed hunpert hpert)
    rwa [mulVec_mulVec, nonsing_inv_mul _ hdetM, one_mulVec] at h1
  rw [hM_inv, fromBlocks_mulVec] at hinv_app
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, ← sub_eq_add_neg,
    sum_elim_eq_iff] at hinv_app
  obtain ⟨hbound_x, hbound_r1⟩ := saddle_forward_from_block_inv hA_pos hχ_nn (by positivity)
    (WithLp.ofLp_injective 2 hinv_app.1) (WithLp.ofLp_injective 2 hinv_app.2)
    hTL_le hTR_le hBL_le hBR_le hp_le hq_le
  refine ⟨hbound_x, hbound_r1, ?_⟩
  let Δg' : EuclideanSpace ℝ n := Δg + (E₁ - E₂)ᵀ.toEuclideanLin r_hat
  have hsymm_pert : augmentedMatrix (A + E₁) *ᵥ Sum.elim r_hat.ofLp x_hat.ofLp =
      Sum.elim (f + Δf).ofLp (g + Δg').ofLp := by
    rw [twoSidedSaddleMatrix_mulVec_sumElim, sum_elim_eq_iff] at hpert
    rw [augmentedMatrix_mulVec_sumElim, sum_elim_eq_iff]
    refine ⟨hpert.1, ?_⟩
    change (A + E₁)ᵀ *ᵥ r_hat.ofLp = g.ofLp + (Δg.ofLp + (E₁ - E₂)ᵀ *ᵥ r_hat.ofLp)
    have h2 := hpert.2; change (A + E₂)ᵀ *ᵥ r_hat.ofLp = g.ofLp + Δg.ofLp at h2
    rw [transpose_add, add_mulVec] at h2 ⊢; rw [transpose_sub, sub_mulVec]; linear_combination h2
  have hsymm_r := (bjorck_symmSaddle_perturbation hA hε hE₁ hβ hunpert hsymm_pert).2
  have hΔg'_le : ‖Δg'‖ ≤ ‖Δg‖ + 2 * ε * ‖A‖ * ‖r_hat‖ := by
    have hdiff_E : ‖(E₁ - E₂)ᵀ‖ ≤ 2 * ε * ‖A‖ :=
      (opNorm_transpose_eq _).trans_le ((norm_sub_le E₁ E₂).trans (by linarith [hE₁, hE₂]))
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_toEuclideanLin_le_opNorm_aux (E₁ - E₂)ᵀ r_hat).trans
        (mul_le_mul_of_nonneg_right hdiff_E (norm_nonneg r_hat))))
  have hdiv_le : ‖Δg'‖ / ‖A‖ ≤ ‖Δg‖ / ‖A‖ + 2 * ε * ‖r_hat‖ :=
    (div_le_div_of_nonneg_right hΔg'_le hA_pos.le).trans_eq (by field_simp)
  exact hsymm_r.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hχ_nn))

end MainTheorems

section WitnessFinThreeTwo

private lemma l2_opNorm_diagonal_fin_two_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max a b := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_)
    (max_le ?_ ?_)
  · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  · simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0
  · simpa [Real.norm_eq_abs, abs_of_nonneg hb] using norm_le_pi_norm ![a, b] 1

/-- **Concrete `3 × 2` non-vacuity witness for
`PaperLib.Matrix.bjorck_twoSidedSaddle_perturbation`** with
distinct perturbations `E₁ ≠ E₂` satisfying `β < 1`, `IsUnit ((A + E₂)ᵀ * (A + E₁))`, and
`IsUnit (twoSidedSaddleMatrix (A + E₁) (A + E₂))`. -/
theorem exists_bjorck_twoSidedSaddle_witness_fin_three_two :
    ∃ (A E₁ E₂ : Matrix (Fin 3) (Fin 2) ℝ) (ε : ℝ),
      Function.Injective A.mulVec ∧ 0 < ε ∧ E₁ ≠ E₂ ∧
      ‖E₁‖ ≤ ε * ‖A‖ ∧ ‖E₂‖ ≤ ε * ‖A‖ ∧
      (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1 ∧
      IsUnit ((A + E₂)ᵀ * (A + E₁)) ∧
      IsUnit (twoSidedSaddleMatrix (A + E₁) (A + E₂)) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
  let E₁ : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![0, 0], ![0, 0], ![1 / 10, 0]]
  let E₂ : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![0, 0], ![0, 0], ![0, 1 / 10]]
  let ε : ℝ := 1 / 20
  let Q₀ : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hQ₀ : Q₀.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₀, _root_.Matrix.mul_apply, Fin.sum_univ_three]
  have hR₀_unit : IsUnit R₀ := R₀.isUnit_iff_isUnit_det.mpr
    ((show R₀.det = 2 by simp [R₀, det_diagonal, Fin.prod_univ_two]) ▸ (by norm_num))
  have hR₀_inv : R₀⁻¹ = diagonal ![2⁻¹, 1] := _root_.Matrix.inv_eq_right_inv <| by
    rw [show R₀ = diagonal ![2, 1] from rfl, diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![(2 : ℝ), 1] i) * (![2⁻¹, 1] i)) = 1 := by
      funext i; fin_cases i <;> norm_num
    rw [hmul]; rfl
  have hAQR : A = Q₀ * R₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q₀, R₀, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hinjA, -, hnormA_eq, -, hcondA_eq⟩ := IsUnitaryCols.thin_qr_conditioning hQ₀ hR₀_unit hAQR
  have hnormR₀ : ‖R₀‖ = 2 :=
    (l2_opNorm_diagonal_fin_two_aux (by norm_num) zero_le_one).trans (by norm_num)
  have hnormR₀_inv : ‖R₀⁻¹‖ = 1 := by
    rw [hR₀_inv, l2_opNorm_diagonal_fin_two_aux (by norm_num) zero_le_one]; norm_num
  have hnormA : ‖A‖ = 2 := hnormA_eq.trans hnormR₀
  have hcondA : rectCondNumber A = 2 := by
    rw [hcondA_eq, l2CondNumber_def, hnormR₀, hnormR₀_inv, mul_one]
  have hne : E₁ ≠ E₂ := fun h ↦ by simpa [E₁, E₂] using congrFun (congrFun h 2) 0
  have hE₁_gram : E₁ᴴ * E₁ = diagonal ![(1 / 10 : ℝ) ^ 2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E₁, _root_.Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hE₂_gram : E₂ᴴ * E₂ = diagonal ![0, (1 / 10 : ℝ) ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E₂, _root_.Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hE₁_norm : ‖E₁‖ ≤ ε * ‖A‖ := by
    have hsq : ‖E₁‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, hE₁_gram,
        l2_opNorm_diagonal_fin_two_aux (by positivity) le_rfl, max_eq_left (by positivity)]
    rw [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq, hnormA]; dsimp [ε]; norm_num
  have hE₂_norm : ‖E₂‖ ≤ ε * ‖A‖ := by
    have hsq : ‖E₂‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, hE₂_gram,
        l2_opNorm_diagonal_fin_two_aux le_rfl (by positivity), max_eq_right (by positivity)]
    rw [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq, hnormA]; dsimp [ε]; norm_num
  have hβ_lt : (Real.sqrt 2 + 1) * ε * rectCondNumber A < 1 := by
    have hsq2_lt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hcondA]; dsimp [ε]; linarith
  obtain ⟨-, -, hG_unit, hM_unit, -⟩ :=
    bjorck_twoSidedSaddle_inverse_bounds hinjA (by dsimp [ε]; positivity) hE₁_norm hE₂_norm hβ_lt
  exact ⟨A, E₁, E₂, ε, hinjA, by dsimp [ε]; positivity, hne, hE₁_norm, hE₂_norm, hβ_lt,
    hG_unit, hM_unit⟩

end WitnessFinThreeTwo
end PerturbationBounds
end BjorckSaddlePerturbation

end PaperLib.Matrix
