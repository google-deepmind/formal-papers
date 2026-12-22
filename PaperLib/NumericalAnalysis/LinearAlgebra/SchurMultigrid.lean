module

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Two-Level Schur-Complement Multigrid, Prolongator Smoothing, and Local Kernel Reproduction

Algebraic, block-diagonalization, positive-definiteness, and graph-locality foundations for
two-level Schur-complement algebraic multigrid (ideal AMG / operator-adapted wavelets) and
weighted-Jacobi prolongator smoothing on partitioned index spaces `C ⊕ F`.

## Main declarations

- Ideal prolongation and Schur transfer: `Matrix.fineInjection`, `Matrix.fineInjection_def`,
  `Matrix.fineInjection_apply_inl`, `Matrix.fineInjection_apply_inr`,
  `Matrix.fineInjection_mulVec`, `Matrix.idealProlongation`, `Matrix.idealProlongation_def`,
  `Matrix.transpose_fineInjection_mulVec`, `Matrix.idealProlongation_apply_inl`,
  `Matrix.idealProlongation_apply_inr`, `Matrix.idealProlongation_zero_left`,
  `Matrix.idealProlongation_mulVec`, `Matrix.schurTransferMatrix`,
  `Matrix.schurTransferMatrix_def`, `Matrix.schurTransferMatrix_eq_blockLowerShear`,
  `Matrix.toBlocks₁₁_schurTransferMatrix`, `Matrix.toBlocks₁₂_schurTransferMatrix`,
  `Matrix.toBlocks₂₁_schurTransferMatrix`, `Matrix.toBlocks₂₂_schurTransferMatrix`,
  `Matrix.schurTransferMatrix_zero_left`, `Matrix.schurTransferMatrix_eq_fromCols`,
  `Matrix.isUnit_schurTransferMatrix`, `Matrix.inv_schurTransferMatrix`,
  `Matrix.det_schurTransferMatrix`, `Matrix.fromBlocks_mul_idealProlongation`,
  `Matrix.fineInjection_transpose_mul_idealProlongation`,
  `Matrix.idealProlongation_transpose_mul_idealProlongation`,
  `Matrix.schurTransferMatrix_transpose_mul_schurTransferMatrix`,
  `Matrix.inv_fromBlocks_eq_schurTransferMatrix_mul`,
  `Matrix.inv_fromBlocks_eq_idealProlongation_add_fineInjection`,
  `Matrix.inv_schurTransferMatrix_mul_inv_mul_schurTransferMatrix`,
  `Matrix.isBlockDiag_inv_schurTransferMatrix_mul_inv_iff`,
  `Matrix.isBlockDiag_inv_schurTransferMatrix_mul_inv_tfae`,
  `Matrix.isBlockDiag_inv_schurTransferMatrix_mul_inv_iff_eq_zero`,
  `Matrix.fromRows_one_mulVec_injective`, `Matrix.idealProlongation_mulVec_injective`.
- SPD specialization, Jacobi smoothing, locality, and witnesses: `Matrix.PosDef.toBlocks₁₁`,
  `Matrix.PosDef.toBlocks₂₂`, `Matrix.PosDef.galerkinCoarse_fromRows_one`,
  `Matrix.PosDef.schurComplement₂₂_posDef`, `Matrix.jacobiProlongationStep`,
  `Matrix.PosDef.inv_fromBlocks_eq_idealProlongation_add_fineInjection`,
  `Matrix.jacobiProlongationStep_def`, `Matrix.jacobiProlongationStep_zero_omega`,
  `Matrix.jacobiProlongationBlock`, `Matrix.jacobiProlongationBlock_zero`,
  `Matrix.jacobiProlongationBlock_succ`, `Matrix.jacobiProlongation`,
  `Matrix.jacobiProlongation_def`, `Matrix.jacobiProlongation_zero`,
  `Matrix.jacobiProlongation_apply_inl`, `Matrix.jacobiProlongation_apply_inr`,
  `Matrix.jacobiProlongation_mulVec_inl`, `Matrix.jacobiProlongation_mulVec_inr`,
  `Matrix.jacobiProlongation_succ_mulVec_inr`, `Matrix.symmSupportGraph`,
  `Matrix.jacobiProlongation_succ_mulVec_inr_of_diag_ne_zero`, `Matrix.symmSupportGraph_adj`,
  `Matrix.jacobiProlongation_local_kernel_reproduction`,
  `Matrix.jacobiProlongation_local_kernel_reproduction_symmSupportGraph`,
  `Matrix.exists_schurMultigrid_posDef_witness`,
  `Matrix.exists_jacobiProlongation_local_kernel_witness`.

## References

* Kumar Kaushik Ranjan, *Learned smoothing in operator-adapted multigrid: controlled accuracy
  gains and computational limits*, arXiv:2610.30692 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

private lemma mul_nonsing_inv_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)

private lemma nonsing_inv_mul_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)

private lemma inv_mul_eq_zero_iff_of_isUnit {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] {U : Matrix m m R} (hU : IsUnit U) (X : Matrix m n R) :
    U⁻¹ * X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_zero]⟩
  have hm := congr_arg (U * ·) h
  rwa [← Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hU, Matrix.one_mul, Matrix.mul_zero] at hm

private lemma inv_fromBlocks_diag {C F R : Type*} [Fintype C] [Fintype F] [DecidableEq C]
    [DecidableEq F] [CommRing R] {S : Matrix C C R} {A_FF : Matrix F F R}
    (hS : IsUnit S) (hFF : IsUnit A_FF) :
    (fromBlocks S (0 : Matrix C F R) (0 : Matrix F C R) A_FF)⁻¹ =
      fromBlocks S⁻¹ 0 0 A_FF⁻¹ := by
  simpa only [Matrix.zero_mul, Matrix.mul_zero, neg_zero] using
    inv_fromBlocks_zero₁₂_of_isUnit_iff S 0 A_FF (iff_of_true hS hFF)

/-! ### 1. Ideal prolongation, fine injection, and two-level Schur block diagonalization -/

section FineInjection

/-- Canonical fine-grid injection matrix `fromRows 0 1` embedding `F` into `C ⊕ F`. -/
def fineInjection (C F R : Type*) [DecidableEq F] [Zero R] [One R] : Matrix (C ⊕ F) F R :=
  fromRows (0 : Matrix C F R) (1 : Matrix F F R)

/-- Definitional formula for `Matrix.fineInjection`. -/
theorem fineInjection_def (C F R : Type*) [DecidableEq F] [Zero R] [One R] :
    fineInjection C F R = fromRows (0 : Matrix C F R) (1 : Matrix F F R) := rfl

@[simp, grind =] theorem fineInjection_apply_inl (C F R : Type*) [DecidableEq F] [Zero R]
    [One R] (c : C) (f : F) : fineInjection C F R (Sum.inl c) f = 0 := rfl

@[simp, grind =] theorem fineInjection_apply_inr (C F R : Type*) [DecidableEq F] [Zero R]
    [One R] (f f' : F) : fineInjection C F R (Sum.inr f) f' = (1 : Matrix F F R) f f' := rfl

@[simp, grind =] theorem fineInjection_mulVec (C : Type*) {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] (x_F : F → R) :
    fineInjection C F R *ᵥ x_F = Sum.elim (0 : C → R) x_F := by
  rw [fineInjection_def, fromRows_mulVec, zero_mulVec, one_mulVec]

@[simp, grind =] theorem transpose_fineInjection_mulVec {C F R : Type*} [Fintype C] [Fintype F]
    [DecidableEq F] [Semiring R] (x : C ⊕ F → R) :
    (fineInjection C F R)ᵀ *ᵥ x = x ∘ Sum.inr := by
  rw [fineInjection_def, transpose_fromRows, transpose_zero, transpose_one, fromCols_mulVec,
    zero_mulVec, one_mulVec, zero_add]

end FineInjection

section IdealProlongationAndTransfer

variable {C F R : Type*} [CommRing R] [Fintype F] [DecidableEq C] [DecidableEq F]

/-- Two-level ideal AMG prolongation matrix `fromRows 1 (-(A_FF⁻¹ * A_FC))`. -/
noncomputable def idealProlongation (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    Matrix (C ⊕ F) C R := fromRows 1 (-(A_FF⁻¹ * A_FC))

/-- Definitional formula for `Matrix.idealProlongation`. -/
theorem idealProlongation_def (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    idealProlongation A_FC A_FF = fromRows 1 (-(A_FF⁻¹ * A_FC)) := rfl

@[simp, grind =] theorem idealProlongation_apply_inl (A_FC : Matrix F C R) (A_FF : Matrix F F R)
    (c c' : C) : idealProlongation A_FC A_FF (Sum.inl c) c' = (1 : Matrix C C R) c c' := rfl

@[simp, grind =] theorem idealProlongation_apply_inr (A_FC : Matrix F C R) (A_FF : Matrix F F R)
    (f : F) (c : C) : idealProlongation A_FC A_FF (Sum.inr f) c = -(A_FF⁻¹ * A_FC) f c := rfl

@[simp, grind =] theorem idealProlongation_zero_left (A_FF : Matrix F F R) :
    idealProlongation (0 : Matrix F C R) A_FF = fromRows 1 0 := by simp [idealProlongation_def]

@[simp, grind =] theorem idealProlongation_mulVec [Fintype C] (A_FC : Matrix F C R)
    (A_FF : Matrix F F R) (x_C : C → R) :
    idealProlongation A_FC A_FF *ᵥ x_C = Sum.elim x_C (-(A_FF⁻¹ *ᵥ (A_FC *ᵥ x_C))) := by
  rw [idealProlongation_def, fromRows_mulVec, one_mulVec, neg_mulVec, mulVec_mulVec]

/-- Two-level unitriangular Schur transfer matrix `fromBlocks 1 0 (-(A_FF⁻¹ * A_FC)) 1`. -/
noncomputable def schurTransferMatrix (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    Matrix (C ⊕ F) (C ⊕ F) R := fromBlocks 1 0 (-(A_FF⁻¹ * A_FC)) 1

/-- Definitional formula for `Matrix.schurTransferMatrix`. -/
theorem schurTransferMatrix_def (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    schurTransferMatrix A_FC A_FF = fromBlocks 1 0 (-(A_FF⁻¹ * A_FC)) 1 := rfl

/-- `Matrix.schurTransferMatrix` coincides with `blockLowerShear (-(A_FF⁻¹ * A_FC))`. -/
theorem schurTransferMatrix_eq_blockLowerShear (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    schurTransferMatrix A_FC A_FF = blockLowerShear (-(A_FF⁻¹ * A_FC)) := rfl

@[simp, grind =] theorem toBlocks₁₁_schurTransferMatrix (A_FC : Matrix F C R)
    (A_FF : Matrix F F R) : (schurTransferMatrix A_FC A_FF).toBlocks₁₁ = 1 :=
  toBlocks_fromBlocks₁₁ _ _ _ _

@[simp, grind =] theorem toBlocks₁₂_schurTransferMatrix (A_FC : Matrix F C R)
    (A_FF : Matrix F F R) : (schurTransferMatrix A_FC A_FF).toBlocks₁₂ = 0 :=
  toBlocks_fromBlocks₁₂ _ _ _ _

@[simp, grind =] theorem toBlocks₂₁_schurTransferMatrix (A_FC : Matrix F C R)
    (A_FF : Matrix F F R) : (schurTransferMatrix A_FC A_FF).toBlocks₂₁ = -(A_FF⁻¹ * A_FC) :=
  toBlocks_fromBlocks₂₁ _ _ _ _

@[simp, grind =] theorem toBlocks₂₂_schurTransferMatrix (A_FC : Matrix F C R)
    (A_FF : Matrix F F R) : (schurTransferMatrix A_FC A_FF).toBlocks₂₂ = 1 :=
  toBlocks_fromBlocks₂₂ _ _ _ _

@[simp, grind =] theorem schurTransferMatrix_zero_left (A_FF : Matrix F F R) :
    schurTransferMatrix (0 : Matrix F C R) A_FF = 1 := by simp [schurTransferMatrix_def]

/-- Column-partitioned form of `Matrix.schurTransferMatrix` uniting `idealProlongation` and
`fineInjection`. -/
theorem schurTransferMatrix_eq_fromCols (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    schurTransferMatrix A_FC A_FF =
      fromCols (idealProlongation A_FC A_FF) (fineInjection C F R) := by
  rw [idealProlongation_def, fineInjection_def, fromCols_fromRows_eq_fromBlocks,
    schurTransferMatrix_def]

variable [Fintype C]

/-- `Matrix.schurTransferMatrix` is always a unit as a lower unitriangular block matrix. -/
theorem isUnit_schurTransferMatrix (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    IsUnit (schurTransferMatrix A_FC A_FF) :=
  (blockLowerShearUnit (-(A_FF⁻¹ * A_FC))).isUnit

/-- Explicit inverse `(schurTransferMatrix A_FC A_FF)⁻¹` equals
`fromBlocks 1 0 (A_FF⁻¹ * A_FC) 1`. -/
theorem inv_schurTransferMatrix (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    (schurTransferMatrix A_FC A_FF)⁻¹ = fromBlocks 1 0 (A_FF⁻¹ * A_FC) 1 := by
  rw [schurTransferMatrix_def,
    inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true isUnit_one isUnit_one)]
  simp

@[simp, grind =] theorem det_schurTransferMatrix (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    (schurTransferMatrix A_FC A_FF).det = 1 := det_blockLowerShear _

/-- Applying `fromBlocks A_CC A_CF A_FC A_FF` to `idealProlongation A_FC A_FF` annihilates the
fine rows and yields `genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹` on the coarse rows when
`A_FF` is a unit. -/
theorem fromBlocks_mul_idealProlongation (A_CC : Matrix C C R) (A_CF : Matrix C F R)
    {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF) :
    fromBlocks A_CC A_CF A_FC A_FF * idealProlongation A_FC A_FF =
      fromRows (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹) (0 : Matrix F C R) := by
  rw [idealProlongation_def, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_neg,
    ← Matrix.mul_assoc, ← sub_eq_add_neg, ← genSchurComplement₂₂_def, Matrix.mul_one,
    Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hFF, Matrix.one_mul,
    add_neg_cancel]

/-- **`A`-orthogonality**: when `A_FF` is a unit,
`(fineInjection C F R)ᵀ * fromBlocks A_CC A_CF A_FC A_FF * idealProlongation A_FC A_FF = 0`. -/
theorem fineInjection_transpose_mul_idealProlongation (A_CC : Matrix C C R) (A_CF : Matrix C F R)
    {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF) :
    (fineInjection C F R)ᵀ * fromBlocks A_CC A_CF A_FC A_FF *
      idealProlongation A_FC A_FF = 0 := by
  rw [Matrix.mul_assoc, fromBlocks_mul_idealProlongation A_CC A_CF hFF, fineInjection_def,
    transpose_fromRows, transpose_zero, transpose_one, fromCols_mul_fromRows, Matrix.zero_mul,
    Matrix.one_mul, zero_add]

/-- **Galerkin coarse matrix equals Schur complement**: when `A_FF` is a unit,
`(idealProlongation A_FC A_FF)ᵀ * fromBlocks A_CC A_CF A_FC A_FF * idealProlongation A_FC A_FF =
genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹`. -/
theorem idealProlongation_transpose_mul_idealProlongation (A_CC : Matrix C C R)
    (A_CF : Matrix C F R) {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF) :
    (idealProlongation A_FC A_FF)ᵀ * fromBlocks A_CC A_CF A_FC A_FF *
      idealProlongation A_FC A_FF =
      genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹ := by
  rw [Matrix.mul_assoc, fromBlocks_mul_idealProlongation A_CC A_CF hFF, idealProlongation_def,
    transpose_fromRows, transpose_one, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero,
    add_zero]

/-- **Symmetric two-level Schur block diagonalization**: when `A_FF` is a unit and
`fromBlocks A_CC A_CF A_FC A_FF` is symmetric, congruence by `schurTransferMatrix A_FC A_FF`
yields `fromBlocks (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹) 0 0 A_FF`. -/
theorem schurTransferMatrix_transpose_mul_schurTransferMatrix {A_CC : Matrix C C R}
    {A_CF : Matrix C F R} {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF)
    (hSymm : (fromBlocks A_CC A_CF A_FC A_FF).IsSymm) :
    (schurTransferMatrix A_FC A_FF)ᵀ * fromBlocks A_CC A_CF A_FC A_FF *
      schurTransferMatrix A_FC A_FF =
      fromBlocks (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹) 0 0 A_FF := by
  have hSymm_blocks := (fromBlocks_transpose A_CC A_CF A_FC A_FF).symm.trans hSymm.eq
  have hCF : A_FCᵀ = A_CF := congrArg Matrix.toBlocks₁₂ hSymm_blocks
  have hFF_symm : A_FFᵀ = A_FF := congrArg Matrix.toBlocks₂₂ hSymm_blocks
  have hT_trans : (schurTransferMatrix A_FC A_FF)ᵀ = blockUpperShear (-(A_CF * A_FF⁻¹)) := by
    rw [schurTransferMatrix_eq_blockLowerShear, transpose_blockLowerShear, transpose_neg,
      transpose_mul, hCF, transpose_nonsing_inv, hFF_symm]
  rw [hT_trans, schurTransferMatrix_eq_blockLowerShear]
  refine blockUpperShear_mul_fromBlocks_mul_blockLowerShear A_CC ?_ ?_
  · rw [Matrix.mul_assoc, nonsing_inv_mul_of_isUnit hFF, Matrix.mul_one]
  · rw [mul_nonsing_inv_of_isUnit hFF, Matrix.one_mul]

/-- **Factored two-level inverse decomposition**: when `A_FF` is a unit,
`A := fromBlocks A_CC A_CF A_FC A_FF` is symmetric, and
`S := genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹` is a unit, `A⁻¹` factors as
`T * (fromBlocks S 0 0 A_FF)⁻¹ * Tᵀ` where `T = schurTransferMatrix A_FC A_FF`. -/
theorem inv_fromBlocks_eq_schurTransferMatrix_mul {A_CC : Matrix C C R} {A_CF : Matrix C F R}
    {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF)
    (hSymm : (fromBlocks A_CC A_CF A_FC A_FF).IsSymm)
    (hS : IsUnit (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)) :
    (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ =
      schurTransferMatrix A_FC A_FF *
        (fromBlocks (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹) 0 0 A_FF)⁻¹ *
        (schurTransferMatrix A_FC A_FF)ᵀ := by
  set A := fromBlocks A_CC A_CF A_FC A_FF
  set D := fromBlocks (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)
    (0 : Matrix C F R) (0 : Matrix F C R) A_FF
  set T := schurTransferMatrix A_FC A_FF
  have hT_inv_trans : (T⁻¹)ᵀ * Tᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv_of_isUnit (isUnit_schurTransferMatrix A_FC A_FF),
      transpose_one]
  have hmul_T : Tᵀ * (A * (T * D⁻¹ * Tᵀ)) = Tᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [schurTransferMatrix_transpose_mul_schurTransferMatrix hFF hSymm,
      mul_nonsing_inv_of_isUnit (isUnit_fromBlocks_zero₁₂.mpr ⟨hS, hFF⟩), Matrix.one_mul]
  have hleft := congr_arg ((T⁻¹)ᵀ * ·) hmul_T
  rw [← Matrix.mul_assoc, hT_inv_trans, Matrix.one_mul] at hleft
  exact Matrix.inv_eq_right_inv hleft

/-- **Additive two-level inverse decomposition**: under the hypotheses of
`Matrix.inv_fromBlocks_eq_schurTransferMatrix_mul`, `(fromBlocks A_CC A_CF A_FC A_FF)⁻¹`
decomposes into `idealProlongation A_FC A_FF * S⁻¹ * (idealProlongation A_FC A_FF)ᵀ +
fineInjection C F R * A_FF⁻¹ * (fineInjection C F R)ᵀ`. -/
theorem inv_fromBlocks_eq_idealProlongation_add_fineInjection {A_CC : Matrix C C R}
    {A_CF : Matrix C F R} {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF)
    (hSymm : (fromBlocks A_CC A_CF A_FC A_FF).IsSymm)
    (hS : IsUnit (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)) :
    (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ =
      idealProlongation A_FC A_FF *
          (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)⁻¹ *
          (idealProlongation A_FC A_FF)ᵀ +
        fineInjection C F R * A_FF⁻¹ * (fineInjection C F R)ᵀ := by
  rw [inv_fromBlocks_eq_schurTransferMatrix_mul hFF hSymm hS, inv_fromBlocks_diag hS hFF,
    schurTransferMatrix_eq_fromCols, transpose_fromCols, fromCols_mul_fromBlocks,
    Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromRows]

/-- **Primal vs. dual transfer relation for `A⁻¹`**: under the hypotheses of
`Matrix.inv_fromBlocks_eq_schurTransferMatrix_mul`, letting `T := schurTransferMatrix A_FC A_FF`
and `D := fromBlocks (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹) 0 0 A_FF`, one has
`T⁻¹ * (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ * T = D⁻¹ * (Tᵀ * T)`. -/
theorem inv_schurTransferMatrix_mul_inv_mul_schurTransferMatrix {A_CC : Matrix C C R}
    {A_CF : Matrix C F R} {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF)
    (hSymm : (fromBlocks A_CC A_CF A_FC A_FF).IsSymm)
    (hS : IsUnit (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)) :
    let T := schurTransferMatrix A_FC A_FF
    let D := fromBlocks (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹) 0 0 A_FF
    T⁻¹ * (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ * T = D⁻¹ * (Tᵀ * T) := by
  dsimp only; rw [inv_fromBlocks_eq_schurTransferMatrix_mul hFF hSymm hS]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (schurTransferMatrix A_FC A_FF)⁻¹,
    nonsing_inv_mul_of_isUnit (isUnit_schurTransferMatrix A_FC A_FF), Matrix.one_mul]

/-- **Primal vs. dual transfer block-diagonality obstruction**: under the hypotheses of
`Matrix.inv_fromBlocks_eq_schurTransferMatrix_mul`, letting `T := schurTransferMatrix A_FC A_FF`,
primal similarity `T⁻¹ * (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ * T` has vanishing off-diagonal
blocks if and only if `Tᵀ * T` has vanishing off-diagonal blocks, if and only if `A_FC = 0`. -/
theorem isBlockDiag_inv_schurTransferMatrix_mul_inv_iff {A_CC : Matrix C C R}
    {A_CF : Matrix C F R} {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF)
    (hSymm : (fromBlocks A_CC A_CF A_FC A_FF).IsSymm)
    (hS : IsUnit (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)) :
    let T := schurTransferMatrix A_FC A_FF
    let M := T⁻¹ * (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ * T
    ((M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0) ↔
        ((Tᵀ * T).toBlocks₁₂ = 0 ∧ (Tᵀ * T).toBlocks₂₁ = 0)) ∧
      (((Tᵀ * T).toBlocks₁₂ = 0 ∧ (Tᵀ * T).toBlocks₂₁ = 0) ↔ A_FC = 0) := by
  dsimp only
  set S := genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹
  set T := schurTransferMatrix A_FC A_FF
  set M := T⁻¹ * (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ * T
  have hprod : M =
      fromBlocks (S⁻¹ * (Tᵀ * T).toBlocks₁₁) (S⁻¹ * (Tᵀ * T).toBlocks₁₂)
        (A_FF⁻¹ * (Tᵀ * T).toBlocks₂₁) (A_FF⁻¹ * (Tᵀ * T).toBlocks₂₂) := by
    rw [show M = (fromBlocks S 0 0 A_FF)⁻¹ * (Tᵀ * T) from
        inv_schurTransferMatrix_mul_inv_mul_schurTransferMatrix hFF hSymm hS,
      inv_fromBlocks_diag hS hFF]
    conv_lhs => rhs; rw [← fromBlocks_toBlocks (Tᵀ * T)]
    simp [fromBlocks_multiply]
  have h12_iff : M.toBlocks₁₂ = 0 ↔ (Tᵀ * T).toBlocks₁₂ = 0 := by
    rw [hprod, toBlocks_fromBlocks₁₂]; exact inv_mul_eq_zero_iff_of_isUnit hS _
  have h21_iff : M.toBlocks₂₁ = 0 ↔ (Tᵀ * T).toBlocks₂₁ = 0 := by
    rw [hprod, toBlocks_fromBlocks₂₁]; exact inv_mul_eq_zero_iff_of_isUnit hFF _
  have hGram : Tᵀ * T = fromBlocks (1 + (-(A_FF⁻¹ * A_FC)ᵀ) * (-(A_FF⁻¹ * A_FC)))
      (-(A_FF⁻¹ * A_FC)ᵀ) (-(A_FF⁻¹ * A_FC)) 1 := by
    simp [T, schurTransferMatrix_def, fromBlocks_transpose, fromBlocks_multiply]
  refine ⟨and_congr h12_iff h21_iff, ?_⟩
  rw [hGram, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
  refine ⟨fun ⟨_, h21⟩ ↦ ?_, fun h0 ↦ by simp [h0]⟩
  exact (inv_mul_eq_zero_iff_of_isUnit hFF A_FC).mp (neg_eq_zero.mp h21)

/-- Three-way `List.TFAE` formulation of
`Matrix.isBlockDiag_inv_schurTransferMatrix_mul_inv_iff`. -/
theorem isBlockDiag_inv_schurTransferMatrix_mul_inv_tfae {A_CC : Matrix C C R}
    {A_CF : Matrix C F R} {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF)
    (hSymm : (fromBlocks A_CC A_CF A_FC A_FF).IsSymm)
    (hS : IsUnit (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)) :
    let T := schurTransferMatrix A_FC A_FF
    let M := T⁻¹ * (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ * T
    List.TFAE [M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0,
      (Tᵀ * T).toBlocks₁₂ = 0 ∧ (Tᵀ * T).toBlocks₂₁ = 0, A_FC = 0] := by
  have h := isBlockDiag_inv_schurTransferMatrix_mul_inv_iff hFF hSymm hS
  tfae_have 1 ↔ 2 := h.1; tfae_have 2 ↔ 3 := h.2; tfae_finish

/-- Direct equivalence between primal transfer block-diagonality and decoupling `A_FC = 0`. -/
theorem isBlockDiag_inv_schurTransferMatrix_mul_inv_iff_eq_zero {A_CC : Matrix C C R}
    {A_CF : Matrix C F R} {A_FC : Matrix F C R} {A_FF : Matrix F F R} (hFF : IsUnit A_FF)
    (hSymm : (fromBlocks A_CC A_CF A_FC A_FF).IsSymm)
    (hS : IsUnit (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)) :
    let T := schurTransferMatrix A_FC A_FF
    let M := T⁻¹ * (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ * T
    (M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0) ↔ A_FC = 0 :=
  let h := isBlockDiag_inv_schurTransferMatrix_mul_inv_iff hFF hSymm hS
  h.1.trans h.2

end IdealProlongationAndTransfer

section PosDefSpecialization

private lemma genSchurComplement₂₂_submatrix_apply {C C' F R : Type*} [Fintype F] [CommRing R]
    (A_CC : Matrix C C R) (A_CF : Matrix C F R) (A_FC : Matrix F C R)
    (A_FF_inv : Matrix F F R) (ι : C' → C) (i j : C') :
    genSchurComplement₂₂ (A_CC.submatrix ι ι) (A_CF.submatrix ι id)
      (A_FC.submatrix id ι) A_FF_inv i j =
      genSchurComplement₂₂ A_CC A_CF A_FC A_FF_inv (ι i) (ι j) := by
  simp [Matrix.mul_apply]

/-- Any row-partitioned prolongation matrix `fromRows 1 X` has injective column action `mulVec`. -/
theorem fromRows_one_mulVec_injective {C F R : Type*} [Fintype C] [DecidableEq C] [Semiring R]
    (X : Matrix F C R) : Function.Injective (fromRows (1 : Matrix C C R) X).mulVec := by
  intro u v huv; ext c
  simpa [fromRows_mulVec] using congr_fun huv (Sum.inl c)

/-- The ideal prolongation matrix `idealProlongation A_FC A_FF` has injective `mulVec`. -/
theorem idealProlongation_mulVec_injective {C F R : Type*} [CommRing R] [Fintype C] [Fintype F]
    [DecidableEq C] [DecidableEq F] (A_FC : Matrix F C R) (A_FF : Matrix F F R) :
    Function.Injective (idealProlongation A_FC A_FF).mulVec :=
  fromRows_one_mulVec_injective (-(A_FF⁻¹ * A_FC))

/-- Top-left `(1,1)` block of a positive-definite `2 × 2` block matrix is `PosDef`. -/
theorem PosDef.toBlocks₁₁ {C F R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix (C ⊕ F) (C ⊕ F) R} (hM : M.PosDef) : M.toBlocks₁₁.PosDef :=
  hM.submatrix Sum.inl_injective

/-- Bottom-right `(2,2)` block of a positive-definite `2 × 2` block matrix is `PosDef`. -/
theorem PosDef.toBlocks₂₂ {C F R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix (C ⊕ F) (C ⊕ F) R} (hM : M.PosDef) : M.toBlocks₂₂.PosDef :=
  hM.submatrix Sum.inr_injective

/-- **Positive definiteness of Galerkin coarse operators**: for any `A.PosDef` over `ℝ` and any
`X : Matrix F C ℝ`, `amgCoarseMatrix (fromRows 1 X)ᵀ A (fromRows 1 X)` is positive definite. -/
theorem PosDef.galerkinCoarse_fromRows_one {C F : Type*} [Fintype C] [Fintype F] [DecidableEq C]
    {A : Matrix (C ⊕ F) (C ⊕ F) ℝ} (hA : A.PosDef) (X : Matrix F C ℝ) :
    (amgCoarseMatrix (fromRows (1 : Matrix C C ℝ) X)ᵀ A (fromRows 1 X)).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posDef_amgCoarseMatrix hA (fromRows_one_mulVec_injective X)

/-- Positive definiteness of the Schur complement of a positive-definite block matrix over `ℝ`. -/
theorem PosDef.schurComplement₂₂_posDef {C F : Type*} [Fintype F] [DecidableEq F]
    {A_CC : Matrix C C ℝ} {A_CF : Matrix C F ℝ} {A_FC : Matrix F C ℝ} {A_FF : Matrix F F ℝ}
    (hA : (fromBlocks A_CC A_CF A_FC A_FF).PosDef) :
    (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹).PosDef := by
  classical
  have hSymm_blocks := (fromBlocks_transpose A_CC A_CF A_FC A_FF).symm.trans hA.isHermitian.eq
  have hCC : A_CCᵀ = A_CC := congrArg Matrix.toBlocks₁₁ hSymm_blocks
  have hCF : A_FCᵀ = A_CF := congrArg Matrix.toBlocks₁₂ hSymm_blocks
  have hFC : A_CFᵀ = A_FC := by rw [← hCF, transpose_transpose]
  have hFF_symm : A_FFᵀ = A_FF := congrArg Matrix.toBlocks₂₂ hSymm_blocks
  have hS_herm : (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_genSchurComplement₂₂,
      hCC, hCF, hFC, transpose_nonsing_inv, hFF_symm]
  refine ⟨hS_herm, fun x hx ↦ ?_⟩
  let s : Finset C := x.support
  let ι : s → C := Subtype.val
  have hsub_eq : (fromBlocks A_CC A_CF A_FC A_FF).submatrix (Sum.map ι id) (Sum.map ι id) =
      fromBlocks (A_CC.submatrix ι ι) (A_CF.submatrix ι id) (A_FC.submatrix id ι) A_FF := by
    ext (i | i) (j | j) <;> rfl
  have hA_s : (fromBlocks (A_CC.submatrix ι ι) (A_CF.submatrix ι id)
      (A_FC.submatrix id ι) A_FF).PosDef :=
    hsub_eq ▸
      hA.submatrix (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)
  have hFF_unit : IsUnit A_FF := (hA_s.toBlocks₂₂ : A_FF.PosDef).isUnit
  have hS_s : (genSchurComplement₂₂ (A_CC.submatrix ι ι) (A_CF.submatrix ι id)
      (A_FC.submatrix id ι) A_FF⁻¹).PosDef := by
    rw [← idealProlongation_transpose_mul_idealProlongation _ _ hFF_unit, ← amgCoarseMatrix_def]
    exact hA_s.galerkinCoarse_fromRows_one _
  let x_s : s → ℝ := fun c ↦ x c.val
  have hx_s : x_s ≠ 0 := by
    obtain ⟨c₀, hc₀⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact fun h0 ↦ (Finsupp.mem_support_iff.mp hc₀) (congr_fun h0 ⟨c₀, hc₀⟩)
  have hquad : star x_s ⬝ᵥ (genSchurComplement₂₂ (A_CC.submatrix ι ι)
        (A_CF.submatrix ι id) (A_FC.submatrix id ι) A_FF⁻¹ *ᵥ x_s) =
      x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹ i j * xj := by
    simp only [dotProduct, mulVec, star_trivial, x_s,
      genSchurComplement₂₂_submatrix_apply A_CC A_CF A_FC A_FF⁻¹ ι]
    rw [Finset.sum_coe_sort s fun i ↦
      x i * ∑ j : s, genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹ i (ι j) * x (ι j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_coe_sort s
      fun j ↦ x i * (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹ i j * x j)]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simpa only [← hquad] using hS_s.dotProduct_mulVec_pos hx_s

/-- **Positive-definite two-level inverse decomposition**: if `fromBlocks A_CC A_CF A_FC A_FF` is
positive definite over `ℝ`, then its inverse decomposes into the coarse ideal-prolongation
Galerkin inverse plus the fine-grid smoother correction. -/
theorem PosDef.inv_fromBlocks_eq_idealProlongation_add_fineInjection {C F : Type*}
    [Fintype C] [Fintype F] [DecidableEq C] [DecidableEq F]
    {A_CC : Matrix C C ℝ} {A_CF : Matrix C F ℝ} {A_FC : Matrix F C ℝ} {A_FF : Matrix F F ℝ}
    (hA : (fromBlocks A_CC A_CF A_FC A_FF).PosDef) :
    (fromBlocks A_CC A_CF A_FC A_FF)⁻¹ =
      idealProlongation A_FC A_FF * (genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹)⁻¹ *
          (idealProlongation A_FC A_FF)ᵀ +
        fineInjection C F ℝ * A_FF⁻¹ * (fineInjection C F ℝ)ᵀ :=
  _root_.Matrix.inv_fromBlocks_eq_idealProlongation_add_fineInjection
    (hA.toBlocks₂₂ : A_FF.PosDef).isUnit hA.isHermitian hA.schurComplement₂₂_posDef.isUnit

end PosDefSpecialization

/-! ### 2. Weighted-Jacobi prolongator smoothing and graph-local kernel reproduction -/

section JacobiProlongation

variable {C F K : Type*} [Field K] [Fintype F] [DecidableEq F]

/-- One weighted-Jacobi prolongator smoothing step on the fine block. -/
noncomputable def jacobiProlongationStep (A_FC : Matrix F C K) (A_FF : Matrix F F K)
    (ω : K) (X : Matrix F C K) : Matrix F C K :=
  X + ω • ((diagonal (Matrix.diag A_FF))⁻¹ * (-A_FC - A_FF * X))

/-- Definitional formula for `Matrix.jacobiProlongationStep`. -/
theorem jacobiProlongationStep_def (A_FC : Matrix F C K) (A_FF : Matrix F F K)
    (ω : K) (X : Matrix F C K) :
    jacobiProlongationStep A_FC A_FF ω X =
      X + ω • ((diagonal (Matrix.diag A_FF))⁻¹ * (-A_FC - A_FF * X)) := rfl

@[simp, grind =] theorem jacobiProlongationStep_zero_omega (A_FC : Matrix F C K)
    (A_FF : Matrix F F K) (X : Matrix F C K) :
    jacobiProlongationStep A_FC A_FF 0 X = X := by simp [jacobiProlongationStep_def]

/-- Fine-block iterate of `m` weighted-Jacobi prolongator smoothing steps starting from `P_F`. -/
noncomputable def jacobiProlongationBlock (A_FC : Matrix F C K) (A_FF : Matrix F F K)
    (ω : K) (P_F : Matrix F C K) : ℕ → Matrix F C K
  | 0 => P_F
  | m + 1 => jacobiProlongationStep A_FC A_FF ω (jacobiProlongationBlock A_FC A_FF ω P_F m)

@[simp, grind =] theorem jacobiProlongationBlock_zero (A_FC : Matrix F C K) (A_FF : Matrix F F K)
    (ω : K) (P_F : Matrix F C K) : jacobiProlongationBlock A_FC A_FF ω P_F 0 = P_F := rfl

@[simp, grind =] theorem jacobiProlongationBlock_succ (A_FC : Matrix F C K) (A_FF : Matrix F F K)
    (ω : K) (P_F : Matrix F C K) (m : ℕ) :
    jacobiProlongationBlock A_FC A_FF ω P_F (m + 1) =
      jacobiProlongationStep A_FC A_FF ω (jacobiProlongationBlock A_FC A_FF ω P_F m) := rfl

/-- Full two-level weighted-Jacobi smoothed prolongator after `m` steps from `fromRows 1 P_F`. -/
noncomputable def jacobiProlongation [DecidableEq C] (A_FC : Matrix F C K)
    (A_FF : Matrix F F K) (ω : K) (P_F : Matrix F C K) (m : ℕ) : Matrix (C ⊕ F) C K :=
  fromRows 1 (jacobiProlongationBlock A_FC A_FF ω P_F m)

/-- Definitional formula for `Matrix.jacobiProlongation`. -/
theorem jacobiProlongation_def [DecidableEq C] (A_FC : Matrix F C K) (A_FF : Matrix F F K)
    (ω : K) (P_F : Matrix F C K) (m : ℕ) :
    jacobiProlongation A_FC A_FF ω P_F m =
      fromRows 1 (jacobiProlongationBlock A_FC A_FF ω P_F m) := rfl

@[simp, grind =] theorem jacobiProlongation_zero [DecidableEq C] (A_FC : Matrix F C K)
    (A_FF : Matrix F F K) (ω : K) (P_F : Matrix F C K) :
    jacobiProlongation A_FC A_FF ω P_F 0 = fromRows 1 P_F := rfl

@[simp, grind =] theorem jacobiProlongation_apply_inl [DecidableEq C] (A_FC : Matrix F C K)
    (A_FF : Matrix F F K) (ω : K) (P_F : Matrix F C K) (m : ℕ) (c c' : C) :
    jacobiProlongation A_FC A_FF ω P_F m (Sum.inl c) c' = (1 : Matrix C C K) c c' := rfl

@[simp, grind =] theorem jacobiProlongation_apply_inr [DecidableEq C] (A_FC : Matrix F C K)
    (A_FF : Matrix F F K) (ω : K) (P_F : Matrix F C K) (m : ℕ) (f : F) (c : C) :
    jacobiProlongation A_FC A_FF ω P_F m (Sum.inr f) c =
      jacobiProlongationBlock A_FC A_FF ω P_F m f c := rfl

@[simp, grind =] theorem jacobiProlongation_mulVec_inl [Fintype C] [DecidableEq C]
    (A_FC : Matrix F C K) (A_FF : Matrix F F K) (ω : K) (P_F : Matrix F C K) (m : ℕ)
    (v : C → K) (c : C) :
    (jacobiProlongation A_FC A_FF ω P_F m *ᵥ v) (Sum.inl c) = v c := by
  rw [jacobiProlongation_def, fromRows_mulVec, Sum.elim_inl, one_mulVec]

/-- Fine-row action `(jacobiProlongation A_FC A_FF ω P_F m *ᵥ v) (Sum.inr g)`. -/
theorem jacobiProlongation_mulVec_inr [Fintype C] [DecidableEq C] (A_FC : Matrix F C K)
    (A_FF : Matrix F F K) (ω : K) (P_F : Matrix F C K) (m : ℕ) (v : C → K) (g : F) :
    (jacobiProlongation A_FC A_FF ω P_F m *ᵥ v) (Sum.inr g) =
      (jacobiProlongationBlock A_FC A_FF ω P_F m *ᵥ v) g := rfl

/-- Row-wise action of one weighted-Jacobi prolongator smoothing step on fine node `g`. -/
theorem jacobiProlongation_succ_mulVec_inr [Fintype C] [DecidableEq C] (A_FC : Matrix F C K)
    (A_FF : Matrix F F K) (ω : K) (P_F : Matrix F C K) (m : ℕ) (v : C → K) (g : F) :
    (jacobiProlongation A_FC A_FF ω P_F (m + 1) *ᵥ v) (Sum.inr g) =
      (jacobiProlongation A_FC A_FF ω P_F m *ᵥ v) (Sum.inr g) +
        ω * Ring.inverse A_FF.diag g * (-(A_FC *ᵥ v) g -
          (A_FF *ᵥ (jacobiProlongationBlock A_FC A_FF ω P_F m *ᵥ v)) g) := by
  simp_rw [jacobiProlongation_mulVec_inr]
  rw [jacobiProlongationBlock_succ, jacobiProlongationStep_def, add_mulVec, Pi.add_apply,
    smul_mulVec, Pi.smul_apply, smul_eq_mul, inv_diagonal, ← mulVec_mulVec, mulVec_diagonal,
    sub_mulVec, neg_mulVec, ← mulVec_mulVec, Pi.sub_apply, Pi.neg_apply, mul_assoc]

/-- Row-wise action of one weighted-Jacobi prolongator smoothing step when all diagonal entries
of `A_FF` are nonzero. -/
theorem jacobiProlongation_succ_mulVec_inr_of_diag_ne_zero [Fintype C] [DecidableEq C]
    (A_FC : Matrix F C K) {A_FF : Matrix F F K} (hdiag : ∀ i : F, A_FF i i ≠ 0)
    (ω : K) (P_F : Matrix F C K) (m : ℕ) (v : C → K) (g : F) :
    (jacobiProlongation A_FC A_FF ω P_F (m + 1) *ᵥ v) (Sum.inr g) =
      (jacobiProlongation A_FC A_FF ω P_F m *ᵥ v) (Sum.inr g) +
        ω * (A_FF g g)⁻¹ * (-(A_FC *ᵥ v) g -
          (A_FF *ᵥ (jacobiProlongationBlock A_FC A_FF ω P_F m *ᵥ v)) g) := by
  have hmul : A_FF g g * Ring.inverse A_FF.diag g = 1 :=
    congr_fun
      (Ring.mul_inverse_cancel A_FF.diag (Pi.isUnit_iff.mpr fun i ↦ (hdiag i).isUnit)) g
  rw [jacobiProlongation_succ_mulVec_inr, eq_inv_of_mul_eq_one_right hmul]

end JacobiProlongation

section SupportGraphAndLocalKernel

/-- Undirected sparsity graph of a square matrix `A`: `u ≠ v` are adjacent iff
`A u v ≠ 0 ∨ A v u ≠ 0`. -/
def symmSupportGraph {V R : Type*} [Zero R] (A : Matrix V V R) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem symmSupportGraph_adj {V R : Type*} [Zero R] (A : Matrix V V R) (u v : V) :
    (symmSupportGraph A).Adj u v ↔ u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0) := Iff.rfl

private theorem jacobiProlongation_local_kernel_invariant {C F K : Type*} [Field K]
    [Fintype C] [Fintype F] [DecidableEq C] [DecidableEq F]
    {G : SimpleGraph (C ⊕ F)} {A_CC : Matrix C C K} {A_CF : Matrix C F K}
    {A_FC : Matrix F C K} {A_FF : Matrix F F K}
    (hG : ∀ u v, u ≠ v → fromBlocks A_CC A_CF A_FC A_FF u v ≠ 0 → G.Adj u v)
    (hdiag : ∀ g : F, A_FF g g ≠ 0) {ω : K} {P_F : Matrix F C K} {t : C ⊕ F → K}
    {f : F} {m : ℕ} (hP : ∀ i : C ⊕ F,
      G.edist (Sum.inr f) i ≤ m → (fromRows 1 P_F *ᵥ (t ∘ Sum.inl)) i = t i)
    (hAt : ∀ g : F, G.edist (Sum.inr f) (Sum.inr g) < m →
      (fromBlocks A_CC A_CF A_FC A_FF *ᵥ t) (Sum.inr g) = 0) :
    ∀ j ≤ m, ∀ i : C ⊕ F, G.edist (Sum.inr f) i ≤ ((m - j : ℕ) : ℕ∞) →
      (jacobiProlongation A_FC A_FF ω P_F j *ᵥ (t ∘ Sum.inl)) i = t i := by
  intro j; induction j with
  | zero => intro _ i hi; simpa using hP i hi
  | succ j ih =>
    intro hj i hi
    have ih_j := ih (Nat.le_of_succ_le hj)
    cases i with
    | inl c => exact jacobiProlongation_mulVec_inl A_FC A_FF ω P_F (j + 1) (t ∘ Sum.inl) c
    | inr g =>
      set A := fromBlocks A_CC A_CF A_FC A_FF
      set p := jacobiProlongation A_FC A_FF ω P_F j *ᵥ (t ∘ Sum.inl)
      have hle_j : G.edist (Sum.inr f) (Sum.inr g) ≤ ((m - j : ℕ) : ℕ∞) :=
        hi.trans (Nat.cast_le.mpr (by omega))
      have hAp_zero : (A *ᵥ p) (Sum.inr g) = 0 := by
        refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
          (hAt g (lt_of_le_of_lt hi (Nat.cast_lt.mpr (by omega))))
        by_cases hau : A (Sum.inr g) u = 0
        · simp [hau]
        · have hu_edist : G.edist (Sum.inr f) u ≤ ((m - j : ℕ) : ℕ∞) := by
            rcases eq_or_ne (Sum.inr g) u with rfl | hne
            · exact hle_j
            · have hed1 := SimpleGraph.edist_eq_one_iff_adj.mpr (hG (Sum.inr g) u hne hau)
              have hadd : ((m - (j + 1) : ℕ) : ℕ∞) + 1 = ((m - j : ℕ) : ℕ∞) := by
                exact_mod_cast (by omega : m - (j + 1) + 1 = m - j)
              exact hadd ▸ (G.edist_triangle (u := Sum.inr f) (v := Sum.inr g) (w := u)).trans
                (hed1 ▸ add_le_add_left hi 1)
          rw [ih_j u hu_edist]
      have hp_inl : p ∘ Sum.inl = t ∘ Sum.inl :=
        funext (jacobiProlongation_mulVec_inl A_FC A_FF ω P_F j (t ∘ Sum.inl))
      have hrow : (A *ᵥ p) (Sum.inr g) = (A_FC *ᵥ (t ∘ Sum.inl)) g +
          (A_FF *ᵥ (jacobiProlongationBlock A_FC A_FF ω P_F j *ᵥ (t ∘ Sum.inl))) g := by
        simp only [A, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, hp_inl]; rfl
      rw [jacobiProlongation_succ_mulVec_inr_of_diag_ne_zero A_FC hdiag ω P_F j (t ∘ Sum.inl) g,
        show -(A_FC *ᵥ (t ∘ Sum.inl)) g -
          (A_FF *ᵥ (jacobiProlongationBlock A_FC A_FF ω P_F j *ᵥ (t ∘ Sum.inl))) g = 0 by
          linear_combination -hrow.symm.trans hAp_zero, mul_zero, add_zero]
      exact ih_j (Sum.inr g) hle_j

/-- **Graph-local kernel reproduction**: if `G` contains the off-diagonal support of
`A := fromBlocks A_CC A_CF A_FC A_FF`, `A_FF` has nonzero diagonal, `fromRows 1 P_F` reproduces `t`
on the closed `m`-ball around fine node `f`, and `(A *ᵥ t)` vanishes on fine nodes strictly within
distance `m` of `f`, then `m` weighted-Jacobi prolongator smoothing steps reproduce `t` at `f`. -/
theorem jacobiProlongation_local_kernel_reproduction {C F K : Type*} [Field K]
    [Fintype C] [Fintype F] [DecidableEq C] [DecidableEq F]
    {G : SimpleGraph (C ⊕ F)} {A_CC : Matrix C C K} {A_CF : Matrix C F K}
    {A_FC : Matrix F C K} {A_FF : Matrix F F K}
    (hG : ∀ u v, u ≠ v → fromBlocks A_CC A_CF A_FC A_FF u v ≠ 0 → G.Adj u v)
    (hdiag : ∀ g : F, A_FF g g ≠ 0) {ω : K} {P_F : Matrix F C K} {t : C ⊕ F → K}
    {f : F} {m : ℕ} (hP : ∀ i : C ⊕ F,
      G.edist (Sum.inr f) i ≤ m → (fromRows 1 P_F *ᵥ (t ∘ Sum.inl)) i = t i)
    (hAt : ∀ g : F, G.edist (Sum.inr f) (Sum.inr g) < m →
      (fromBlocks A_CC A_CF A_FC A_FF *ᵥ t) (Sum.inr g) = 0) :
    (jacobiProlongation A_FC A_FF ω P_F m *ᵥ (t ∘ Sum.inl)) (Sum.inr f) = t (Sum.inr f) := by
  simpa using jacobiProlongation_local_kernel_invariant hG hdiag hP hAt m le_rfl (Sum.inr f)

/-- Specialization of `Matrix.jacobiProlongation_local_kernel_reproduction` to
`symmSupportGraph (fromBlocks A_CC A_CF A_FC A_FF)`. -/
theorem jacobiProlongation_local_kernel_reproduction_symmSupportGraph {C F K : Type*} [Field K]
    [Fintype C] [Fintype F] [DecidableEq C] [DecidableEq F]
    {A_CC : Matrix C C K} {A_CF : Matrix C F K} {A_FC : Matrix F C K} {A_FF : Matrix F F K}
    (hdiag : ∀ g : F, A_FF g g ≠ 0) {ω : K} {P_F : Matrix F C K} {t : C ⊕ F → K}
    {f : F} {m : ℕ}
    (hP : ∀ i : C ⊕ F,
      (symmSupportGraph (fromBlocks A_CC A_CF A_FC A_FF)).edist (Sum.inr f) i ≤ m →
        (fromRows 1 P_F *ᵥ (t ∘ Sum.inl)) i = t i)
    (hAt : ∀ g : F,
      (symmSupportGraph (fromBlocks A_CC A_CF A_FC A_FF)).edist (Sum.inr f) (Sum.inr g) < m →
        (fromBlocks A_CC A_CF A_FC A_FF *ᵥ t) (Sum.inr g) = 0) :
    (jacobiProlongation A_FC A_FF ω P_F m *ᵥ (t ∘ Sum.inl)) (Sum.inr f) = t (Sum.inr f) :=
  jacobiProlongation_local_kernel_reproduction
    (G := symmSupportGraph (fromBlocks A_CC A_CF A_FC A_FF))
    (fun _ _ hne huv ↦ ⟨hne, Or.inl huv⟩) hdiag hP hAt

end SupportGraphAndLocalKernel

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Active SPD Schur-multigrid and primal block-diagonality obstruction witness on
`Fin 1 ⊕ Fin 1`**: verifies ideal prolongation, positive-definite Schur complement `[3 / 2]`,
additive two-level inverse decomposition, and failure of primal block-diagonality when
`A_FC = [1] ≠ 0`. -/
theorem exists_schurMultigrid_posDef_witness :
    Nontrivial (Fin 1 ⊕ Fin 1) ∧
      let A_CC : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
      let A_CF : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
      let A_FC : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
      let A_FF : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
      let A := fromBlocks A_CC A_CF A_FC A_FF
      let S := genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹
      let T := schurTransferMatrix A_FC A_FF
      A.PosDef ∧
        idealProlongation A_FC A_FF = fromRows 1 (Matrix.of fun _ _ ↦ -(2⁻¹ : ℝ)) ∧
        (S = Matrix.of fun _ _ ↦ (3 / 2 : ℝ)) ∧ S.PosDef ∧
        A⁻¹ = idealProlongation A_FC A_FF * S⁻¹ * (idealProlongation A_FC A_FF)ᵀ +
          fineInjection (Fin 1) (Fin 1) ℝ * A_FF⁻¹ *
            (fineInjection (Fin 1) (Fin 1) ℝ)ᵀ ∧ A_FC ≠ 0 ∧
        ¬ ((T⁻¹ * A⁻¹ * T).toBlocks₁₂ = 0 ∧
            (T⁻¹ * A⁻¹ * T).toBlocks₂₁ = 0) := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  intro A_CC A_CF A_FC A_FF A S T
  have hSymm : A.IsSymm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    have hne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun | Sum.inl i => by fin_cases i; exact h.1
                           | Sum.inr i => by fin_cases i; exact h.2)
    have hquad : star x ⬝ᵥ (A *ᵥ x) = 2 * x (Sum.inl 0) ^ 2 +
        2 * (x (Sum.inl 0) * x (Sum.inr 0)) + 2 * x (Sum.inr 0) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, star_trivial, A,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, A_CC, A_CF, A_FC, A_FF, Matrix.of_apply]
      ring
    rw [hquad]
    rcases hne with h0 | h1 <;>
      nlinarith [mul_self_pos.mpr ‹_›, sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0))]
  have hFF_inv : A_FF⁻¹ = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, A_FF])
  have hP : idealProlongation A_FC A_FF = fromRows 1 (Matrix.of fun _ _ ↦ -(2⁻¹ : ℝ)) := by
    rw [idealProlongation_def, hFF_inv]
    congr 1; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, A_FC]
  have hS_eq : S = Matrix.of fun _ _ ↦ (3 / 2 : ℝ) := by
    rw [show S = genSchurComplement₂₂ A_CC A_CF A_FC A_FF⁻¹ from rfl,
      genSchurComplement₂₂_def, hFF_inv]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, A_CC, A_CF, A_FC]; norm_num
  have hS_pd : S.PosDef := hA.schurComplement₂₂_posDef
  have hFC_ne : A_FC ≠ 0 := fun h0 ↦ by simpa [A_FC] using congr_fun (congr_fun h0 0) 0
  exact ⟨hA, hP, hS_eq, hS_pd, hA.inv_fromBlocks_eq_idealProlongation_add_fineInjection, hFC_ne,
    (isBlockDiag_inv_schurTransferMatrix_mul_inv_iff_eq_zero
      (hA.toBlocks₂₂ : A_FF.PosDef).isUnit hSymm hS_pd.isUnit).not.mpr hFC_ne⟩

/-- **Graph-local kernel reproduction and boundary failure witness on `Fin 1 ⊕ Fin 2`**: on the
3-point path Laplacian, one weighted-Jacobi prolongator smoothing step reproduces `t = (2, 1, 0)`
at the interior fine node `inr 0` where `(A *ᵥ t) (inr 0) = 0` and fails at the boundary fine
node `inr 1` where `(A *ᵥ t) (inr 1) ≠ 0`. -/
theorem exists_jacobiProlongation_local_kernel_witness :
    Nontrivial (Fin 1 ⊕ Fin 2) ∧
      let A_CC : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
      let A_CF : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
      let A_FC : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
      let A_FF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
      let A := fromBlocks A_CC A_CF A_FC A_FF
      let P_F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2⁻¹ else 0
      let t : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 2) (fun i ↦ if i = 0 then 1 else 0)
      (∀ g : Fin 2, A_FF g g ≠ 0) ∧ (fromRows 1 P_F *ᵥ (t ∘ Sum.inl)) = t ∧
        (A *ᵥ t) (Sum.inr 0) = 0 ∧ (A *ᵥ t) (Sum.inr 1) ≠ 0 ∧
        (jacobiProlongation A_FC A_FF 1 P_F 1 *ᵥ (t ∘ Sum.inl)) (Sum.inr 0) = t (Sum.inr 0) ∧
        (jacobiProlongation A_FC A_FF 1 P_F 1 *ᵥ (t ∘ Sum.inl)) (Sum.inr 1) ≠
          t (Sum.inr 1) := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  intro A_CC A_CF A_FC A_FF A P_F t
  have hdiag : ∀ g : Fin 2, A_FF g g ≠ 0 := fun g ↦ by fin_cases g <;> simp [A_FF]
  have hP_eq : fromRows 1 P_F *ᵥ (t ∘ Sum.inl) = t := by
    ext (i | i) <;> fin_cases i <;> simp [P_F, t, mulVec, dotProduct]
  have hAt0 : (A *ᵥ t) (Sum.inr 0) = 0 := by
    simp only [A, mulVec, dotProduct, A_FC, A_FF, t]; norm_num
  have hAt1 : (A *ᵥ t) (Sum.inr 1) ≠ 0 := by
    simp only [A, mulVec, dotProduct, A_FC, A_FF, t]; norm_num
  have hed01 : (symmSupportGraph A).edist (Sum.inr 0) (Sum.inr 1) = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr ⟨by decide, Or.inl (by simp [A, A_FF])⟩
  refine ⟨hdiag, hP_eq, hAt0, hAt1, ?_, ?_⟩
  · refine jacobiProlongation_local_kernel_reproduction_symmSupportGraph
      (A_CC := A_CC) (A_CF := A_CF) hdiag (fun i _ ↦ by rw [hP_eq]) fun g hg ↦ ?_
    fin_cases g
    · exact hAt0
    · exact absurd (hed01 ▸ (hg : (symmSupportGraph A).edist (Sum.inr 0) (Sum.inr 1) < 1))
        (lt_irrefl 1)
  · rw [jacobiProlongation_succ_mulVec_inr_of_diag_ne_zero A_FC hdiag 1 P_F 0 (t ∘ Sum.inl) 1,
      jacobiProlongation_zero, jacobiProlongationBlock_zero]
    simp [P_F, t, mulVec, dotProduct, A_FC, A_FF]

end Witnesses

end Matrix
