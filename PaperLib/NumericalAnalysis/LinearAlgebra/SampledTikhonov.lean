module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Algebra.Order.Star.Real

/-!
# Sampled and Limited-Memory Tikhonov Regularization

Deterministic linear-algebraic and variational theory of sequential sampled Tikhonov (`sTik`),
windowed limited-memory sampled Tikhonov (`slimTik`), and sampled generalized cross-validation
(`sGCV`) methods for block-partitioned regularized Euclidean linear least-squares over `ℝ`:

1. **Memory-block sampled Tikhonov subproblems (`Matrix.sampledTikObj`, `Matrix.sampledTikNormal`,
   `Matrix.sampledTikInvCurvature`, `Matrix.sampledTikBatchGrad`, `Matrix.sampledTikStep`)**:
   positive definiteness, shifted normal equations, exact quadratic excess, unique global
   minimization, and memoryless (`M = 0`) Sherman–Morrison–Woodbury / block Kaczmarz duality.
2. **Sequential `sTik` and windowed `slimTik` over block streams
   (`NumericalAnalysis.sTikTrajectory`, `NumericalAnalysis.slimTikWindow`,
   `NumericalAnalysis.slimTikStepAt`, `NumericalAnalysis.slimTikObjAt`)**: prefix normal-equation
   telescoping, initial-iterate independence, one-epoch full-Tikhonov exactness, global optimality
   of `slimTikObjAt`, `slimTik = sTik` for `j.val ≤ r`, and `r = 0` dual reduction.
3. **Sampled generalized cross-validation and Kronecker block replication
   (`Matrix.sampledTikInfluence`, `Matrix.sGcvDenom`, `Matrix.sGcvObj`)**: Woodbury inverse
   identity and positivity of `1 - sampledTikInfluence`, strict bounds `0 ≤ trace < card q`
   (`0 < sGcvDenom`), and Kronecker factorization under `M₀ ⊗ₖ 1` and `A₀ ⊗ₖ 1` with vectorized
   multi-target update formulas.
4. **Concrete `Fin 2` witnesses**: `2 × 2` witnesses for initial-iterate independence, one-epoch
   exactness, `slimTik` (`r = 0`) vs `sTik` (`r = 1`) separation, `0 < trace < 2`, and sharpness.

## Main declarations

- `Matrix.sampledTikObj`, `Matrix.sampledTikNormal`, `Matrix.sampledTikInvCurvature`,
  `Matrix.sampledTikBatchGrad`, `Matrix.sampledTikStep`, `Matrix.posDef_sampledTikNormal`,
  `Matrix.sampledTikNormal_mulVec_eq_iff`, `Matrix.sampledTikObj_eq_add_quad`,
  `Matrix.isLeast_sampledTikObj`, `Matrix.sampledTikObj_le_forall_iff`,
  `Matrix.sampledTikStep_zero_mem_eq_dual`.
- `NumericalAnalysis.sTikNormalAt`, `NumericalAnalysis.sTikInvCurvatureAt`,
  `NumericalAnalysis.sTikStepAt`, `NumericalAnalysis.sTikTrajectory`,
  `NumericalAnalysis.sTikTrajectory_prefix_normal_eq`,
  `NumericalAnalysis.sTikTrajectory_succ_indep_init`,
  `NumericalAnalysis.sTikTrajectory_last_eq_full_tikhonov`, `NumericalAnalysis.slimTikWindow`,
  `NumericalAnalysis.slimTikNormalAt`, `NumericalAnalysis.slimTikInvCurvatureAt`,
  `NumericalAnalysis.slimTikStepAt`, `NumericalAnalysis.slimTikObjAt`,
  `NumericalAnalysis.slimTikTrajectory`, `NumericalAnalysis.slimTikObjAt_le_forall_iff`,
  `NumericalAnalysis.slimTikStepAt_eq_sTikStepAt_of_le`,
  `NumericalAnalysis.slimTikStepAt_zero_eq_dual`.
- `Matrix.sampledTikInfluence`, `Matrix.inv_one_sub_sampledTikInfluence`,
  `Matrix.posDef_one_sub_sampledTikInfluence`, `Matrix.trace_sampledTikInfluence_lt_card`,
  `Matrix.sGcvDenom`, `Matrix.sGcvDenom_pos`, `Matrix.sGcvObj`,
  `Matrix.sampledTikNormal_kronecker_one`, `Matrix.sampledTikInvCurvature_kronecker_one`,
  `Matrix.trace_sampledTikInfluence_kronecker_one`.

## References

* Elizabeth Newman, Julianne Chung, Matthias Chung, Lars Ruthotto, *slimTrain -- A Stochastic
  Approximation Method for Training Separable Deep Neural Networks*, arXiv:2109.14002 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Kronecker

section MemoryBlockHelpers

open Matrix

private lemma norm_toLp_two_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma mulVec_dotProduct_eq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) : (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma posSemidef_transpose_mul_self_real {ι κ : Type*} [Fintype ι] [Finite κ]
    (B : Matrix ι κ ℝ) : (Bᵀ * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self B

private lemma posSemidef_self_mul_transpose_real {ι κ : Type*} [Finite ι] [Fintype κ]
    (B : Matrix ι κ ℝ) : (B * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose B

end MemoryBlockHelpers

namespace Matrix

/-! ### 1. General memory-block sampled Tikhonov subproblem -/

section MemoryBlockDefs

variable {p q n : Type*}

/-- Quadratic objective of a memory-block sampled Tikhonov subproblem. -/
noncomputable def sampledTikObj [Fintype p] [Fintype q] [Fintype n] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ) (lam lamPrev : ℝ) (w : n → ℝ) : ℝ :=
  (1 / 2) * (‖WithLp.toLp 2 (M *ᵥ w - M *ᵥ wPrev)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ w - b)‖ ^ 2 +
    ‖WithLp.toLp 2 (Real.sqrt (lam + lamPrev) • w -
      (lamPrev / Real.sqrt (lam + lamPrev)) • wPrev)‖ ^ 2)

/-- Definitional formula for `Matrix.sampledTikObj`. -/
theorem sampledTikObj_def [Fintype p] [Fintype q] [Fintype n] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    (b : q → ℝ) (wPrev : n → ℝ) (lam lamPrev : ℝ) (w : n → ℝ) :
    sampledTikObj M A b wPrev lam lamPrev w =
      (1 / 2) * (‖WithLp.toLp 2 (M *ᵥ w - M *ᵥ wPrev)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ w - b)‖ ^ 2 +
        ‖WithLp.toLp 2 (Real.sqrt (lam + lamPrev) • w -
          (lamPrev / Real.sqrt (lam + lamPrev)) • wPrev)‖ ^ 2) := by rfl

/-- `Matrix.sampledTikObj` is nonnegative everywhere. -/
theorem sampledTikObj_nonneg [Fintype p] [Fintype q] [Fintype n] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ) (lam lamPrev : ℝ) (w : n → ℝ) :
    0 ≤ sampledTikObj M A b wPrev lam lamPrev w := by rw [sampledTikObj_def]; positivity

@[simp, grind =]
theorem sampledTikObj_zero_mem [Fintype p] [Fintype q] [Fintype n] (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) (lam lamPrev : ℝ) (w : n → ℝ) :
    sampledTikObj (0 : Matrix p n ℝ) A b wPrev lam lamPrev w =
      (1 / 2) * (‖WithLp.toLp 2 (A *ᵥ w - b)‖ ^ 2 +
        ‖WithLp.toLp 2 (Real.sqrt (lam + lamPrev) • w -
          (lamPrev / Real.sqrt (lam + lamPrev)) • wPrev)‖ ^ 2) := by simp [sampledTikObj_def]

/-- At `lamPrev = 0` and `0 ≤ lam`, the damping term simplifies to `lam * ‖WithLp.toLp 2 w‖ ^ 2`. -/
theorem sampledTikObj_zero_lamPrev [Fintype p] [Fintype q] [Fintype n] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : n → ℝ) :
    sampledTikObj M A b wPrev lam 0 w =
      (1 / 2) * (‖WithLp.toLp 2 (M *ᵥ w - M *ᵥ wPrev)‖ ^ 2 +
        ‖WithLp.toLp 2 (A *ᵥ w - b)‖ ^ 2 + lam * ‖WithLp.toLp 2 w‖ ^ 2) := by
  rw [sampledTikObj_def]; simp only [add_zero, zero_div, zero_smul, sub_zero]
  rw [norm_toLp_two_sq_eq_dotProduct (Real.sqrt lam • w), norm_toLp_two_sq_eq_dotProduct w,
    smul_dotProduct, dotProduct_smul, smul_smul, Real.mul_self_sqrt hlam, smul_eq_mul]

/-- Dot-product expansion of `Matrix.sampledTikObj` whenever `0 < lam + lamPrev`. -/
theorem sampledTikObj_eq_dotProduct [Fintype p] [Fintype q] [Fintype n] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev)
    (w : n → ℝ) :
    sampledTikObj M A b wPrev lam lamPrev w =
      (1 / 2) * (((M *ᵥ w - M *ᵥ wPrev) ⬝ᵥ (M *ᵥ w - M *ᵥ wPrev)) +
        ((A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b)) + ((lam + lamPrev) * (w ⬝ᵥ w) -
          2 * lamPrev * (w ⬝ᵥ wPrev) + (lamPrev ^ 2 / (lam + lamPrev)) * (wPrev ⬝ᵥ wPrev))) := by
  have hs_ne : Real.sqrt (lam + lamPrev) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hs_sq : Real.sqrt (lam + lamPrev) * Real.sqrt (lam + lamPrev) = lam + lamPrev :=
    Real.mul_self_sqrt hlam.le
  rw [sampledTikObj_def, norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct,
    norm_toLp_two_sq_eq_dotProduct]
  congr 1; congr 1
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sub]
  rw [dotProduct_comm wPrev w, ← mul_assoc, hs_sq, ← mul_assoc, mul_div_cancel₀ _ hs_ne,
    ← mul_assoc, div_mul_cancel₀ _ hs_ne, ← mul_assoc, div_mul_div_comm, hs_sq, sq]; ring

/-- Damped normal matrix `(lam + lamPrev) • 1 + (Mᵀ * M + Aᵀ * A)`. -/
noncomputable def sampledTikNormal [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) : Matrix n n ℝ :=
  (lam + lamPrev) • 1 + (Mᵀ * M + Aᵀ * A)

/-- Definitional formula for `Matrix.sampledTikNormal`. -/
theorem sampledTikNormal_def [Fintype p] [Fintype q] [DecidableEq n] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    sampledTikNormal M A lam lamPrev = (lam + lamPrev) • 1 + (Mᵀ * M + Aᵀ * A) := by rfl

@[simp, grind =]
theorem sampledTikNormal_apply [Fintype p] [Fintype q] [DecidableEq n] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) (lam lamPrev : ℝ) (i j : n) :
    sampledTikNormal M A lam lamPrev i j =
      (if i = j then lam + lamPrev else 0) + ((Mᵀ * M) i j + (Aᵀ * A) i j) := by
  simp [sampledTikNormal_def, Matrix.one_apply]

@[simp, grind =]
theorem sampledTikNormal_zero_mem [Fintype p] [Fintype q] [DecidableEq n] (A : Matrix q n ℝ)
    (lam lamPrev : ℝ) :
    sampledTikNormal (0 : Matrix p n ℝ) A lam lamPrev = (lam + lamPrev) • 1 + Aᵀ * A := by
  simp [sampledTikNormal_def]

@[simp, grind =]
theorem sampledTikNormal_zero_right [Fintype p] [Fintype q] [DecidableEq n] (M : Matrix p n ℝ)
    (lam lamPrev : ℝ) :
    sampledTikNormal M (0 : Matrix q n ℝ) lam lamPrev = (lam + lamPrev) • 1 + Mᵀ * M := by
  simp [sampledTikNormal_def]

/-- Matrix-vector product expansion for `Matrix.sampledTikNormal`. -/
theorem sampledTikNormal_mulVec [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) (v : n → ℝ) :
    sampledTikNormal M A lam lamPrev *ᵥ v =
      (lam + lamPrev) • v + (Mᵀ *ᵥ (M *ᵥ v) + Aᵀ *ᵥ (A *ᵥ v)) := by
  simp [sampledTikNormal_def, add_mulVec, smul_mulVec, mulVec_mulVec]

/-- Inverse curvature matrix `(sampledTikNormal M A lam lamPrev)⁻¹`. -/
noncomputable def sampledTikInvCurvature [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) : Matrix n n ℝ :=
  (sampledTikNormal M A lam lamPrev)⁻¹

/-- Definitional formula for `Matrix.sampledTikInvCurvature`. -/
theorem sampledTikInvCurvature_def [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    sampledTikInvCurvature M A lam lamPrev = (sampledTikNormal M A lam lamPrev)⁻¹ := by rfl

/-- Current mini-batch Tikhonov gradient `Aᵀ *ᵥ (A *ᵥ wPrev - b) + lam • wPrev`. -/
noncomputable def sampledTikBatchGrad [Fintype q] [Fintype n]
    (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ) (lam : ℝ) : n → ℝ :=
  Aᵀ *ᵥ (A *ᵥ wPrev - b) + lam • wPrev

/-- Definitional formula for `Matrix.sampledTikBatchGrad`. -/
theorem sampledTikBatchGrad_def [Fintype q] [Fintype n] (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) (lam : ℝ) :
    sampledTikBatchGrad A b wPrev lam = Aᵀ *ᵥ (A *ᵥ wPrev - b) + lam • wPrev := by rfl

@[simp, grind =]
theorem sampledTikBatchGrad_apply [Fintype q] [Fintype n] (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) (lam : ℝ) (i : n) :
    sampledTikBatchGrad A b wPrev lam i = (Aᵀ *ᵥ (A *ᵥ wPrev - b)) i + lam * wPrev i := by rfl

@[simp, grind =]
theorem sampledTikBatchGrad_zero_matrix [Fintype q] [Fintype n] (b : q → ℝ) (wPrev : n → ℝ)
    (lam : ℝ) : sampledTikBatchGrad (0 : Matrix q n ℝ) b wPrev lam = lam • wPrev := by
  simp [sampledTikBatchGrad_def]

@[simp, grind =]
theorem sampledTikBatchGrad_zero_wPrev [Fintype q] [Fintype n] (A : Matrix q n ℝ) (b : q → ℝ)
    (lam : ℝ) : sampledTikBatchGrad A b 0 lam = -(Aᵀ *ᵥ b) := by
  simp [sampledTikBatchGrad_def, mulVec_neg]

/-- Memory-block sampled Tikhonov update step
`wPrev - sampledTikInvCurvature M A lam lamPrev *ᵥ sampledTikBatchGrad A b wPrev lam`. -/
noncomputable def sampledTikStep [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ) (lam lamPrev : ℝ) : n → ℝ :=
  wPrev - sampledTikInvCurvature M A lam lamPrev *ᵥ sampledTikBatchGrad A b wPrev lam

/-- Definitional formula for `Matrix.sampledTikStep`. -/
theorem sampledTikStep_def [Fintype p] [Fintype q] [Fintype n] [DecidableEq n] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ) (lam lamPrev : ℝ) :
    sampledTikStep M A b wPrev lam lamPrev =
      wPrev - sampledTikInvCurvature M A lam lamPrev *ᵥ sampledTikBatchGrad A b wPrev lam := by
  rfl

@[simp, grind =]
theorem sampledTikStep_zero_rhs_zero_wPrev [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    sampledTikStep M A 0 0 lam lamPrev = 0 := by simp [sampledTikStep_def]

end MemoryBlockDefs

section MemoryBlockNormalPosDef

variable {p q n : Type*} [Fintype p] [Fintype q] [DecidableEq n]

/-- `Matrix.sampledTikNormal` is symmetric for all `lam, lamPrev : ℝ`. -/
theorem isSymm_sampledTikNormal (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    (sampledTikNormal M A lam lamPrev).IsSymm := by
  rw [IsSymm, sampledTikNormal_def, transpose_add, transpose_add, transpose_smul, transpose_one,
    transpose_mul, transpose_transpose, transpose_mul, transpose_transpose]

/-- `Matrix.sampledTikNormal` is Hermitian for all `lam, lamPrev : ℝ`. -/
theorem isHermitian_sampledTikNormal (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    (sampledTikNormal M A lam lamPrev).IsHermitian := by
  simpa only [isHermitian_iff_isSymm] using isSymm_sampledTikNormal M A lam lamPrev

/-- For `0 ≤ lam + lamPrev`, `Matrix.sampledTikNormal` is positive semidefinite. -/
theorem posSemidef_sampledTikNormal [Finite n] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 ≤ lam + lamPrev) :
    (sampledTikNormal M A lam lamPrev).PosSemidef := by
  rw [sampledTikNormal_def]
  exact (PosSemidef.one.smul hlam).add
    ((posSemidef_transpose_mul_self_real M).add (posSemidef_transpose_mul_self_real A))

/-- For `0 < lam + lamPrev`, `Matrix.sampledTikNormal` is symmetric positive definite. -/
theorem posDef_sampledTikNormal [Finite n] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) : (sampledTikNormal M A lam lamPrev).PosDef := by
  rw [sampledTikNormal_def]
  exact (PosDef.one.smul hlam).add_posSemidef
    ((posSemidef_transpose_mul_self_real M).add (posSemidef_transpose_mul_self_real A))

end MemoryBlockNormalPosDef

section MemoryBlockTheory

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]

/-- For `0 < lam + lamPrev`, `Matrix.sampledTikNormal` is nonsingular (`IsUnit`). -/
theorem isUnit_sampledTikNormal (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) : IsUnit (sampledTikNormal M A lam lamPrev) :=
  (posDef_sampledTikNormal M A hlam).isUnit

/-- `Matrix.sampledTikInvCurvature` is symmetric for all `lam, lamPrev : ℝ`. -/
theorem isSymm_sampledTikInvCurvature (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    (sampledTikInvCurvature M A lam lamPrev).IsSymm := by
  rw [sampledTikInvCurvature_def, IsSymm, transpose_nonsing_inv,
    (isSymm_sampledTikNormal M A lam lamPrev).eq]

/-- `Matrix.sampledTikInvCurvature` is Hermitian for all `lam, lamPrev : ℝ`. -/
theorem isHermitian_sampledTikInvCurvature (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    (lam lamPrev : ℝ) : (sampledTikInvCurvature M A lam lamPrev).IsHermitian := by
  simpa only [isHermitian_iff_isSymm] using isSymm_sampledTikInvCurvature M A lam lamPrev

/-- For `0 ≤ lam + lamPrev`, `Matrix.sampledTikInvCurvature` is positive semidefinite. -/
theorem posSemidef_sampledTikInvCurvature (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 ≤ lam + lamPrev) :
    (sampledTikInvCurvature M A lam lamPrev).PosSemidef := by
  rw [sampledTikInvCurvature_def]; exact (posSemidef_sampledTikNormal M A hlam).inv

/-- For `0 < lam + lamPrev`, `Matrix.sampledTikInvCurvature` is symmetric positive definite. -/
theorem posDef_sampledTikInvCurvature (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    (sampledTikInvCurvature M A lam lamPrev).PosDef := by
  rw [sampledTikInvCurvature_def]; exact (posDef_sampledTikNormal M A hlam).inv

/-- For `0 < lam + lamPrev`, `sampledTikNormal * sampledTikInvCurvature = 1`. -/
theorem sampledTikNormal_mul_sampledTikInvCurvature (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    sampledTikNormal M A lam lamPrev * sampledTikInvCurvature M A lam lamPrev = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_sampledTikNormal M A hlam))

/-- For `0 < lam + lamPrev`, `sampledTikInvCurvature * sampledTikNormal = 1`. -/
theorem sampledTikInvCurvature_mul_sampledTikNormal (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    sampledTikInvCurvature M A lam lamPrev * sampledTikNormal M A lam lamPrev = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_sampledTikNormal M A hlam))

/-- **Normal equations for `Matrix.sampledTikStep`.** -/
theorem sampledTikNormal_mulVec_sampledTikStep (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    sampledTikNormal M A lam lamPrev *ᵥ sampledTikStep M A b wPrev lam lamPrev =
      (lamPrev • 1 + Mᵀ * M) *ᵥ wPrev + Aᵀ *ᵥ b := by
  rw [sampledTikStep_def, mulVec_sub, mulVec_mulVec,
    sampledTikNormal_mul_sampledTikInvCurvature M A hlam, one_mulVec, sampledTikNormal_mulVec,
    sampledTikBatchGrad_def, mulVec_sub, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    add_smul]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Resolved inverse-curvature formula for `Matrix.sampledTikStep` when `0 < lam + lamPrev`. -/
theorem sampledTikStep_eq_invCurvature_mulVec (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    sampledTikStep M A b wPrev lam lamPrev =
      sampledTikInvCurvature M A lam lamPrev *ᵥ ((lamPrev • 1 + Mᵀ * M) *ᵥ wPrev + Aᵀ *ᵥ b) := by
  rw [← sampledTikNormal_mulVec_sampledTikStep M A b wPrev hlam, mulVec_mulVec,
    sampledTikInvCurvature_mul_sampledTikNormal M A hlam, one_mulVec]

/-- **Normal-equation characterization of `Matrix.sampledTikStep`.** -/
theorem sampledTikNormal_mulVec_eq_iff (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) {w : n → ℝ} :
    sampledTikNormal M A lam lamPrev *ᵥ w = (lamPrev • 1 + Mᵀ * M) *ᵥ wPrev + Aᵀ *ᵥ b ↔
      w = sampledTikStep M A b wPrev lam lamPrev :=
  ⟨fun hw ↦ (posDef_sampledTikNormal M A hlam).mulVec_injective
    (hw.trans (sampledTikNormal_mulVec_sampledTikStep M A b wPrev hlam).symm),
   fun hw ↦ hw ▸ sampledTikNormal_mulVec_sampledTikStep M A b wPrev hlam⟩

/-- **Exact quadratic excess identity for `Matrix.sampledTikObj`.** -/
theorem sampledTikObj_eq_add_quad (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) (w : n → ℝ) :
    sampledTikObj M A b wPrev lam lamPrev w =
      sampledTikObj M A b wPrev lam lamPrev (sampledTikStep M A b wPrev lam lamPrev) +
        (1 / 2) * ((w - sampledTikStep M A b wPrev lam lamPrev) ⬝ᵥ
          (sampledTikNormal M A lam lamPrev *ᵥ
            (w - sampledTikStep M A b wPrev lam lamPrev))) := by
  set wS := sampledTikStep M A b wPrev lam lamPrev
  set d := w - wS
  have hw : w = wS + d := (add_sub_cancel wS w).symm
  have hnorm_eq : sampledTikNormal M A lam lamPrev *ᵥ wS =
      (lamPrev • 1 + Mᵀ * M) *ᵥ wPrev + Aᵀ *ᵥ b :=
    sampledTikNormal_mulVec_sampledTikStep M A b wPrev hlam
  have hstat : d ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ wS - M *ᵥ wPrev)) + d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ wS - b)) +
      (lam + lamPrev) * (d ⬝ᵥ wS) - lamPrev * (d ⬝ᵥ wPrev) = 0 := by
    have h0 : d ⬝ᵥ (sampledTikNormal M A lam lamPrev *ᵥ wS -
        ((lamPrev • 1 + Mᵀ * M) *ᵥ wPrev + Aᵀ *ᵥ b)) = 0 := by
      rw [sub_eq_zero.mpr hnorm_eq, dotProduct_zero]
    rw [sampledTikNormal_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at h0
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, mulVec_sub] at h0 ⊢
    linarith
  have hM : (M *ᵥ w - M *ᵥ wPrev) ⬝ᵥ (M *ᵥ w - M *ᵥ wPrev) =
      (M *ᵥ wS - M *ᵥ wPrev) ⬝ᵥ (M *ᵥ wS - M *ᵥ wPrev) +
        2 * (d ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ wS - M *ᵥ wPrev))) + d ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ d)) := by
    have hsplit : M *ᵥ w - M *ᵥ wPrev = (M *ᵥ wS - M *ᵥ wPrev) + M *ᵥ d := by
      rw [hw, mulVec_add]; abel
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (M *ᵥ wS - M *ᵥ wPrev) (M *ᵥ d), mulVec_dotProduct_eq_transpose,
      mulVec_dotProduct_eq_transpose]; ring
  have hA : (A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b) =
      (A *ᵥ wS - b) ⬝ᵥ (A *ᵥ wS - b) +
        2 * (d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ wS - b))) + d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ d)) := by
    have hsplit : A *ᵥ w - b = (A *ᵥ wS - b) + A *ᵥ d := by rw [hw, mulVec_add]; abel
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (A *ᵥ wS - b) (A *ᵥ d), mulVec_dotProduct_eq_transpose,
      mulVec_dotProduct_eq_transpose]; ring
  have hW1 : w ⬝ᵥ w = wS ⬝ᵥ wS + 2 * (d ⬝ᵥ wS) + d ⬝ᵥ d := by
    conv_lhs => rw [hw]; rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm wS d]
    ring
  have hW2 : w ⬝ᵥ wPrev = wS ⬝ᵥ wPrev + d ⬝ᵥ wPrev := by
    conv_lhs => rw [hw]; exact add_dotProduct wS d wPrev
  have hNquad : d ⬝ᵥ (sampledTikNormal M A lam lamPrev *ᵥ d) =
      (lam + lamPrev) * (d ⬝ᵥ d) + d ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ d)) + d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ d)) := by
    rw [sampledTikNormal_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  rw [sampledTikObj_eq_dotProduct M A b wPrev hlam w,
    sampledTikObj_eq_dotProduct M A b wPrev hlam wS]
  change _ = _ + (1 / 2) * (d ⬝ᵥ (sampledTikNormal M A lam lamPrev *ᵥ d))
  rw [hM, hA, hW1, hW2, hNquad]; linarith

/-- For `0 < lam + lamPrev`, `sampledTikStep` minimizes `sampledTikObj` over `n → ℝ`. -/
theorem sampledTikObj_sampledTikStep_le (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) (u : n → ℝ) :
    sampledTikObj M A b wPrev lam lamPrev (sampledTikStep M A b wPrev lam lamPrev) ≤
      sampledTikObj M A b wPrev lam lamPrev u := by
  rw [sampledTikObj_eq_add_quad M A b wPrev hlam u]
  have hnn : 0 ≤ (u - sampledTikStep M A b wPrev lam lamPrev) ⬝ᵥ
      (sampledTikNormal M A lam lamPrev *ᵥ (u - sampledTikStep M A b wPrev lam lamPrev)) := by
    simpa only [star_trivial] using
      (posSemidef_sampledTikNormal M A hlam.le).dotProduct_mulVec_nonneg _
  linarith

/-- `IsLeast` global optimality of `Matrix.sampledTikStep` for `0 < lam + lamPrev`. -/
theorem isLeast_sampledTikObj (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    IsLeast (Set.range (sampledTikObj M A b wPrev lam lamPrev))
      (sampledTikObj M A b wPrev lam lamPrev (sampledTikStep M A b wPrev lam lamPrev)) :=
  ⟨⟨sampledTikStep M A b wPrev lam lamPrev, rfl⟩,
    by rintro _ ⟨u, rfl⟩; exact sampledTikObj_sampledTikStep_le M A b wPrev hlam u⟩

/-- **Unique global minimization characterization (`iff`) of `Matrix.sampledTikStep`.** -/
theorem sampledTikObj_le_forall_iff (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) {w : n → ℝ} :
    (∀ u, sampledTikObj M A b wPrev lam lamPrev w ≤ sampledTikObj M A b wPrev lam lamPrev u) ↔
      w = sampledTikStep M A b wPrev lam lamPrev := by
  refine ⟨fun hw ↦ ?_, fun hw u ↦ hw ▸ sampledTikObj_sampledTikStep_le M A b wPrev hlam u⟩
  by_contra hne
  have hpos : 0 < (w - sampledTikStep M A b wPrev lam lamPrev) ⬝ᵥ
      (sampledTikNormal M A lam lamPrev *ᵥ (w - sampledTikStep M A b wPrev lam lamPrev)) := by
    simpa only [star_trivial] using
      (posDef_sampledTikNormal M A hlam).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hle := hw (sampledTikStep M A b wPrev lam lamPrev)
  rw [sampledTikObj_eq_add_quad M A b wPrev hlam w] at hle; linarith

/-- **Minimum-value attainment equivalence for `Matrix.sampledTikObj`.** -/
theorem sampledTikObj_eq_min_iff (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (wPrev : n → ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) {w : n → ℝ} :
    sampledTikObj M A b wPrev lam lamPrev w =
      sampledTikObj M A b wPrev lam lamPrev (sampledTikStep M A b wPrev lam lamPrev) ↔
      w = sampledTikStep M A b wPrev lam lamPrev :=
  ⟨fun heq ↦ (sampledTikObj_le_forall_iff M A b wPrev hlam).mp fun u ↦
    heq.trans_le (sampledTikObj_sampledTikStep_le M A b wPrev hlam u),
   fun hw ↦ congrArg (sampledTikObj M A b wPrev lam lamPrev) hw⟩

end MemoryBlockTheory

section DualRowPosDef

/-- For `0 < μ`, the dual row-space Gram shift `μ • 1 + A * Aᵀ` is symmetric positive definite. -/
theorem posDef_smul_one_add_mul_transpose {q n : Type*} [Finite q] [DecidableEq q] [Fintype n]
    (A : Matrix q n ℝ) {μ : ℝ} (hμ : 0 < μ) : (μ • (1 : Matrix q q ℝ) + A * Aᵀ).PosDef :=
  (PosDef.one.smul hμ).add_posSemidef (posSemidef_self_mul_transpose_real A)

/-- For `0 < μ`, `μ • 1 + A * Aᵀ` is nonsingular (`IsUnit`). -/
theorem isUnit_smul_one_add_mul_transpose {q n : Type*} [Fintype q] [DecidableEq q] [Fintype n]
    (A : Matrix q n ℝ) {μ : ℝ} (hμ : 0 < μ) : IsUnit (μ • (1 : Matrix q q ℝ) + A * Aᵀ) :=
  (posDef_smul_one_add_mul_transpose A hμ).isUnit

end DualRowPosDef

section MemorylessWoodburyDual

variable {p q n : Type*} [Fintype p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]

/-- **Sherman–Morrison–Woodbury inverse-curvature formula in the memoryless case `M = 0`.** -/
theorem sampledTikInvCurvature_zero_mem_eq_sub (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    sampledTikInvCurvature (0 : Matrix p n ℝ) A lam lamPrev =
      (lam + lamPrev)⁻¹ • (1 : Matrix n n ℝ) -
        (lam + lamPrev)⁻¹ • (Aᵀ * ((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ)⁻¹ * A) := by
  set μ := lam + lamPrev
  set Q := μ • (1 : Matrix q q ℝ) + A * Aᵀ
  have hQ : Q * Q⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_smul_one_add_mul_transpose A hlam))
  rw [sampledTikInvCurvature_def, sampledTikNormal_zero_mem]; refine inv_eq_right_inv ?_
  have hpush : (μ • (1 : Matrix n n ℝ) + Aᵀ * A) * Aᵀ = Aᵀ * Q := by
    simp [Q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hmid : (μ • (1 : Matrix n n ℝ) + Aᵀ * A) * (μ⁻¹ • (Aᵀ * Q⁻¹ * A)) = μ⁻¹ • (Aᵀ * A) := by
    calc (μ • (1 : Matrix n n ℝ) + Aᵀ * A) * (μ⁻¹ • (Aᵀ * Q⁻¹ * A))
        = μ⁻¹ • (((μ • (1 : Matrix n n ℝ) + Aᵀ * A) * Aᵀ) * Q⁻¹ * A) := by simp [Matrix.mul_assoc]
      _ = μ⁻¹ • (Aᵀ * (Q * Q⁻¹) * A) := by rw [hpush]; simp [Matrix.mul_assoc]
      _ = μ⁻¹ • (Aᵀ * A) := by rw [hQ, Matrix.mul_one]
  rw [Matrix.mul_sub, hmid, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, Matrix.mul_smul, Matrix.mul_one,
    add_sub_cancel_right]

/-- **Push-through identity for memoryless `sampledTikInvCurvature`.** -/
theorem sampledTikInvCurvature_zero_mem_mul_transpose (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    sampledTikInvCurvature (0 : Matrix p n ℝ) A lam lamPrev * Aᵀ =
      Aᵀ * ((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ)⁻¹ := by
  have hdetN := (isUnit_iff_isUnit_det _).mp (isUnit_sampledTikNormal (0 : Matrix p n ℝ) A hlam)
  have hdetQ := (isUnit_iff_isUnit_det _).mp (isUnit_smul_one_add_mul_transpose A hlam)
  have hinter : sampledTikNormal (0 : Matrix p n ℝ) A lam lamPrev * Aᵀ =
      Aᵀ * ((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ) := by
    rw [sampledTikNormal_zero_mem]
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  calc sampledTikInvCurvature (0 : Matrix p n ℝ) A lam lamPrev * Aᵀ
      = sampledTikInvCurvature (0 : Matrix p n ℝ) A lam lamPrev * Aᵀ *
          (((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ) *
            ((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ)⁻¹) := by
          rw [mul_nonsing_inv _ hdetQ, Matrix.mul_one]
    _ = (sampledTikInvCurvature (0 : Matrix p n ℝ) A lam lamPrev *
          sampledTikNormal (0 : Matrix p n ℝ) A lam lamPrev) * Aᵀ *
            ((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ)⁻¹ := by
          rw [sampledTikInvCurvature_def]; simp only [Matrix.mul_assoc, hinter]
    _ = Aᵀ * ((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ)⁻¹ := by
          rw [sampledTikInvCurvature_def, nonsing_inv_mul _ hdetN, Matrix.one_mul]

/-- **Memoryless regularized block Kaczmarz / Sherman–Morrison–Woodbury dual update.** -/
theorem sampledTikStep_zero_mem_eq_dual (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    sampledTikStep (0 : Matrix p n ℝ) A b wPrev lam lamPrev =
      (lamPrev / (lam + lamPrev)) • wPrev +
        Aᵀ *ᵥ (((lam + lamPrev) • (1 : Matrix q q ℝ) + A * Aᵀ)⁻¹ *ᵥ
          (b - (lamPrev / (lam + lamPrev)) • (A *ᵥ wPrev))) := by
  symm; rw [← sampledTikNormal_mulVec_eq_iff (0 : Matrix p n ℝ) A b wPrev hlam]
  set μ := lam + lamPrev
  set Q := μ • (1 : Matrix q q ℝ) + A * Aᵀ
  have hQ : Q * Q⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_smul_one_add_mul_transpose A hlam))
  have hmul : (μ • (1 : Matrix n n ℝ) + Aᵀ * A) * Aᵀ = Aᵀ * Q := by
    simp [Q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hterm2 : (μ • (1 : Matrix n n ℝ) + Aᵀ * A) *ᵥ
      (Aᵀ *ᵥ (Q⁻¹ *ᵥ (b - (lamPrev / μ) • (A *ᵥ wPrev)))) =
      Aᵀ *ᵥ (b - (lamPrev / μ) • (A *ᵥ wPrev)) := by
    rw [mulVec_mulVec, mulVec_mulVec, hmul, Matrix.mul_assoc, hQ, Matrix.mul_one]
  rw [sampledTikNormal_zero_mem, mulVec_add, hterm2, add_mulVec, smul_mulVec, one_mulVec,
    smul_smul, mul_div_cancel₀ _ hlam.ne', mulVec_smul, ← mulVec_mulVec, mulVec_sub, mulVec_smul]
  simp only [transpose_zero, Matrix.zero_mul, add_zero, smul_mulVec, one_mulVec]; abel

end MemorylessWoodburyDual

end Matrix

namespace NumericalAnalysis

open Matrix

/-! ### 2. Sequential `sTik` and windowed `slimTik` over block streams -/

section BlockStreamStacking

variable {k : ℕ} {m : Fin k → Type*} {n : Type*}

/-- Full row-stacked matrix `(Σ i : Fin k, m i) × n` assembled from `k` blocks. -/
def blockStreamMatrix (A : (i : Fin k) → Matrix (m i) n ℝ) : Matrix (Σ i : Fin k, m i) n ℝ :=
  Matrix.of fun ir col ↦ A ir.1 ir.2 col

/-- Definitional formula for `NumericalAnalysis.blockStreamMatrix`. -/
theorem blockStreamMatrix_def (A : (i : Fin k) → Matrix (m i) n ℝ) :
    blockStreamMatrix A = Matrix.of fun ir col ↦ A ir.1 ir.2 col := by rfl

@[simp, grind =]
theorem blockStreamMatrix_apply (A : (i : Fin k) → Matrix (m i) n ℝ) (ir : Σ i : Fin k, m i)
    (col : n) : blockStreamMatrix A ir col = A ir.1 ir.2 col := by rfl

/-- Full row-stacked right-hand side vector `(Σ i : Fin k, m i) → ℝ`. -/
def blockStreamRhs (b : (i : Fin k) → m i → ℝ) : (Σ i : Fin k, m i) → ℝ := fun ir ↦ b ir.1 ir.2

/-- Definitional formula for `NumericalAnalysis.blockStreamRhs`. -/
theorem blockStreamRhs_def (b : (i : Fin k) → m i → ℝ) :
    blockStreamRhs b = fun ir ↦ b ir.1 ir.2 := by rfl

@[simp, grind =]
theorem blockStreamRhs_apply (b : (i : Fin k) → m i → ℝ) (ir : Σ i : Fin k, m i) :
    blockStreamRhs b ir = b ir.1 ir.2 := by rfl

/-- Window `{i : Fin k | i < j ∧ j.val ≤ i.val + r}` retained by `slimTik` at step `j`. -/
def slimTikWindow (r : ℕ) (j : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦ i < j ∧ j.val ≤ i.val + r

/-- Definitional formula for `NumericalAnalysis.slimTikWindow`. -/
theorem slimTikWindow_def (r : ℕ) (j : Fin k) :
    slimTikWindow r j = Finset.univ.filter fun i : Fin k ↦ i < j ∧ j.val ≤ i.val + r := by rfl

@[simp, grind =]
theorem mem_slimTikWindow {r : ℕ} {j i : Fin k} :
    i ∈ slimTikWindow r j ↔ i < j ∧ j.val ≤ i.val + r := by simp [slimTikWindow_def]

@[simp, grind =]
theorem slimTikWindow_zero (j : Fin k) : slimTikWindow 0 j = ∅ := by
  ext i; simp only [mem_slimTikWindow, Finset.notMem_empty, iff_false, Fin.lt_def]; omega

/-- Whenever `j.val ≤ r`, `slimTikWindow r j` retains all prior indices `{i | i < j}`. -/
theorem slimTikWindow_eq_filter_lt_of_le {r : ℕ} {j : Fin k} (hj : j.val ≤ r) :
    slimTikWindow r j = Finset.univ.filter (· < j) := by
  ext i; simp only [mem_slimTikWindow, Finset.mem_filter, Finset.mem_univ, true_and]; omega

end BlockStreamStacking

section BlockStreamHelpers

private def finsetBlockMatrix {k : ℕ} {m : Fin k → Type*} {n : Type*}
    (A : (i : Fin k) → Matrix (m i) n ℝ) (S : Finset (Fin k)) : Matrix (Σ i : S, m i.val) n ℝ :=
  Matrix.of fun ir col ↦ A ir.1.val ir.2 col

private lemma transpose_finsetBlockMatrix_mul_self {k : ℕ} {m : Fin k → Type*} {n : Type*}
    [∀ i, Fintype (m i)] (A : (i : Fin k) → Matrix (m i) n ℝ) (S : Finset (Fin k)) :
    (finsetBlockMatrix A S)ᵀ * finsetBlockMatrix A S = ∑ i ∈ S, (A i)ᵀ * A i := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.sum_apply, transpose_apply, finsetBlockMatrix, of_apply,
    Fintype.sum_sigma, Finset.univ_eq_attach]
  exact Finset.sum_attach S fun i ↦ ∑ r : m i, A i r c₁ * A i r c₂

private lemma norm_toLp_finsetBlockMatrix_sub_sq {k : ℕ} {m : Fin k → Type*} {n : Type*}
    [∀ i, Fintype (m i)] [Fintype n] (A : (i : Fin k) → Matrix (m i) n ℝ) (S : Finset (Fin k))
    (w wPrev : n → ℝ) :
    ‖WithLp.toLp 2 (finsetBlockMatrix A S *ᵥ w - finsetBlockMatrix A S *ᵥ wPrev)‖ ^ 2 =
      ∑ i ∈ S, ‖WithLp.toLp 2 (A i *ᵥ w - A i *ᵥ wPrev)‖ ^ 2 := by
  simp only [norm_toLp_two_sq_eq_dotProduct, dotProduct, Pi.sub_apply, mulVec,
    finsetBlockMatrix, of_apply, Fintype.sum_sigma, Finset.univ_eq_attach]
  exact Finset.sum_attach S fun i ↦ ∑ r : m i,
    (A i r ⬝ᵥ w - A i r ⬝ᵥ wPrev) * (A i r ⬝ᵥ w - A i r ⬝ᵥ wPrev)

private lemma sum_filter_le_eq_add_lt {k : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin k → α) (j : Fin k) :
    (∑ i : Fin k with i ≤ j, f i) = f j + ∑ i : Fin k with i < j, f i := by
  have hfilt : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
    ext i; simp [le_iff_eq_or_lt]
  have hmem : j ∉ Finset.univ.filter (· < j) := by simp
  rw [hfilt, Finset.sum_insert hmem]

end BlockStreamHelpers

section BlockStreams

variable {k : ℕ} {m : Fin k → Type*} {n : Type*} [∀ i, Fintype (m i)]

/-- Gram decomposition of `NumericalAnalysis.blockStreamMatrix`. -/
theorem transpose_blockStreamMatrix_mul_self (A : (i : Fin k) → Matrix (m i) n ℝ) :
    (blockStreamMatrix A)ᵀ * blockStreamMatrix A = ∑ i : Fin k, (A i)ᵀ * A i := by
  ext c₁ c₂; simp [Matrix.mul_apply, Matrix.sum_apply, blockStreamMatrix, Fintype.sum_sigma]

/-- Adjoint right-hand side decomposition of `NumericalAnalysis.blockStreamMatrix` and
`NumericalAnalysis.blockStreamRhs`. -/
theorem transpose_blockStreamMatrix_mulVec_rhs (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) :
    (blockStreamMatrix A)ᵀ *ᵥ blockStreamRhs b = ∑ i : Fin k, (A i)ᵀ *ᵥ b i := by
  ext col; simp [mulVec, dotProduct, blockStreamMatrix, blockStreamRhs, Fintype.sum_sigma]

/-- Sequential `sTik` normal matrix at block index `j : Fin k`. -/
noncomputable def sTikNormalAt [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) : Matrix n n ℝ :=
  (lam + ∑ i : Fin k with i < j, Lam i) • 1 + ∑ i : Fin k with i ≤ j, (A i)ᵀ * A i

/-- Definitional formula for `NumericalAnalysis.sTikNormalAt`. -/
theorem sTikNormalAt_def [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ) (Lam : Fin k → ℝ)
    (j : Fin k) (lam : ℝ) :
    sTikNormalAt A Lam j lam =
      (lam + ∑ i : Fin k with i < j, Lam i) • 1 + ∑ i : Fin k with i ≤ j, (A i)ᵀ * A i := by rfl

private lemma sTikNormalAt_eq_sampledTikNormal [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) :
    sTikNormalAt A Lam j lam =
      sampledTikNormal (finsetBlockMatrix A (Finset.univ.filter (· < j))) (A j)
        lam (∑ i : Fin k with i < j, Lam i) := by
  rw [sTikNormalAt_def, sampledTikNormal_def, transpose_finsetBlockMatrix_mul_self,
    sum_filter_le_eq_add_lt (fun i ↦ (A i)ᵀ * A i) j, add_comm ((A j)ᵀ * A j)]

/-- Sequential `sTik` inverse curvature matrix `B_j(lam) = (sTikNormalAt A Lam j lam)⁻¹`. -/
noncomputable def sTikInvCurvatureAt [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) : Matrix n n ℝ :=
  (sTikNormalAt A Lam j lam)⁻¹

/-- Definitional formula for `NumericalAnalysis.sTikInvCurvatureAt`. -/
theorem sTikInvCurvatureAt_def [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) :
    sTikInvCurvatureAt A Lam j lam = (sTikNormalAt A Lam j lam)⁻¹ := by rfl

/-- Sequential `sTik` update step at block index `j : Fin k`. -/
noncomputable def sTikStepAt [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ) (lam : ℝ) : n → ℝ :=
  wPrev - sTikInvCurvatureAt A Lam j lam *ᵥ sampledTikBatchGrad (A j) (b j) wPrev lam

/-- Definitional formula for `NumericalAnalysis.sTikStepAt`. -/
theorem sTikStepAt_def [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ) (lam : ℝ) :
    sTikStepAt A b Lam j wPrev lam =
      wPrev - sTikInvCurvatureAt A Lam j lam *ᵥ sampledTikBatchGrad (A j) (b j) wPrev lam := by
  rfl

private lemma sTikStepAt_eq_sampledTikStep [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ) (j : Fin k)
    (wPrev : n → ℝ) (lam : ℝ) :
    sTikStepAt A b Lam j wPrev lam =
      sampledTikStep (finsetBlockMatrix A (Finset.univ.filter (· < j))) (A j) (b j) wPrev
        lam (∑ i : Fin k with i < j, Lam i) := by
  rw [sTikStepAt_def, sTikInvCurvatureAt_def, sTikNormalAt_eq_sampledTikNormal,
    sampledTikStep_def, sampledTikInvCurvature_def]

/-- Recursive sequential `sTik` trajectory `Fin (k + 1) → (n → ℝ)`. -/
noncomputable def sTikTrajectory [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ) (w₀ : n → ℝ) : Fin (k + 1) → n → ℝ :=
  Fin.induction w₀ fun j wPrev ↦ sTikStepAt A b Lam j wPrev (Lam j)

/-- At step `0`, `NumericalAnalysis.sTikTrajectory` equals `w₀`. -/
@[simp, grind =]
theorem sTikTrajectory_zero [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ) (w₀ : n → ℝ) :
    sTikTrajectory A b Lam w₀ 0 = w₀ := by simp [sTikTrajectory]

/-- At `j.succ`, `NumericalAnalysis.sTikTrajectory` applies `sTikStepAt` to
`sTikTrajectory ... j.castSucc`. -/
@[simp, grind =]
theorem sTikTrajectory_succ [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ) (w₀ : n → ℝ) (j : Fin k) :
    sTikTrajectory A b Lam w₀ j.succ =
      sTikStepAt A b Lam j (sTikTrajectory A b Lam w₀ j.castSucc) (Lam j) := by
  simp [sTikTrajectory]

/-- One-step normal-equation recurrence along `NumericalAnalysis.sTikTrajectory`. -/
theorem sTikTrajectory_one_step_normal_eq [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (w₀ : n → ℝ) {j : Fin k} (hj : 0 < ∑ i : Fin k with i ≤ j, Lam i) :
    ((∑ i : Fin k with i ≤ j, Lam i) • (1 : Matrix n n ℝ) +
      ∑ i : Fin k with i ≤ j, (A i)ᵀ * A i) *ᵥ sTikTrajectory A b Lam w₀ j.succ =
      ((∑ i : Fin k with i < j, Lam i) • (1 : Matrix n n ℝ) +
        ∑ i : Fin k with i < j, (A i)ᵀ * A i) *ᵥ sTikTrajectory A b Lam w₀ j.castSucc +
        (A j)ᵀ *ᵥ b j := by
  have hj' : 0 < Lam j + ∑ i : Fin k with i < j, Lam i := by rwa [← sum_filter_le_eq_add_lt Lam j]
  have hstep := sampledTikNormal_mulVec_sampledTikStep
    (finsetBlockMatrix A (Finset.univ.filter (· < j))) (A j) (b j)
    (sTikTrajectory A b Lam w₀ j.castSucc) hj'
  rw [← sTikNormalAt_eq_sampledTikNormal, ← sTikStepAt_eq_sampledTikStep,
    transpose_finsetBlockMatrix_mul_self, sTikNormalAt_def,
    ← sum_filter_le_eq_add_lt Lam j] at hstep
  simpa only [sTikTrajectory_succ] using hstep

/-- **Exact prefix normal-equation telescoping for `sTikTrajectory`.** -/
theorem sTikTrajectory_prefix_normal_eq [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (w₀ : n → ℝ) {idx : Fin k}
    (hpos : ∀ j : Fin k, j ≤ idx → 0 < ∑ i : Fin k with i ≤ j, Lam i) :
    ((∑ i : Fin k with i ≤ idx, Lam i) • (1 : Matrix n n ℝ) +
      ∑ i : Fin k with i ≤ idx, (A i)ᵀ * A i) *ᵥ sTikTrajectory A b Lam w₀ idx.succ =
      ∑ i : Fin k with i ≤ idx, (A i)ᵀ *ᵥ b i := by
  rcases idx with ⟨t, ht⟩
  induction t with
  | zero =>
      rw [sTikTrajectory_one_step_normal_eq A b Lam w₀ (hpos ⟨0, ht⟩ le_rfl)]
      have hlt : Finset.univ.filter (· < (⟨0, ht⟩ : Fin k)) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.lt_def]; omega
      have hle : Finset.univ.filter (· ≤ (⟨0, ht⟩ : Fin k)) = {⟨0, ht⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      simp [hlt, hle]
  | succ t ih =>
      let j : Fin k := ⟨t + 1, ht⟩
      let j' : Fin k := ⟨t, Nat.lt_of_succ_lt ht⟩
      have hrec := sTikTrajectory_one_step_normal_eq A b Lam w₀ (hpos j le_rfl)
      have hcast : j.castSucc = j'.succ := rfl
      have hfilt : Finset.univ.filter (· < j) = Finset.univ.filter (· ≤ j') := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
          j, j']; omega
      have hih := ih (Nat.lt_of_succ_lt ht) (fun u hu ↦ hpos u (hu.trans (Nat.le_succ t)))
      change ((∑ i : Fin k with i ≤ j, Lam i) • (1 : Matrix n n ℝ) +
          ∑ i : Fin k with i ≤ j, (A i)ᵀ * A i) *ᵥ sTikTrajectory A b Lam w₀ j.succ =
        ∑ i : Fin k with i ≤ j, (A i)ᵀ *ᵥ b i
      rw [hrec, hcast, hfilt, hih, sum_filter_le_eq_add_lt (fun i ↦ (A i)ᵀ *ᵥ b i) j, hfilt,
        add_comm]

/-- Closed-form prefix Tikhonov formula for `sTikTrajectory A b Lam w₀ idx.succ`. -/
theorem sTikTrajectory_succ_eq_inv_mulVec [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (w₀ : n → ℝ) {idx : Fin k}
    (hpos : ∀ j : Fin k, j ≤ idx → 0 < ∑ i : Fin k with i ≤ j, Lam i) :
    sTikTrajectory A b Lam w₀ idx.succ =
      (((∑ i : Fin k with i ≤ idx, Lam i) • (1 : Matrix n n ℝ) +
        ∑ i : Fin k with i ≤ idx, (A i)ᵀ * A i)⁻¹) *ᵥ
        (∑ i : Fin k with i ≤ idx, (A i)ᵀ *ᵥ b i) := by
  have hM_pos : (((∑ i : Fin k with i ≤ idx, Lam i) • (1 : Matrix n n ℝ) +
      ∑ i : Fin k with i ≤ idx, (A i)ᵀ * A i)).PosDef :=
    (PosDef.one.smul (hpos idx le_rfl)).add_posSemidef
      (posSemidef_sum _ fun i _ ↦ posSemidef_transpose_mul_self_real (A i))
  have hdet := (isUnit_iff_isUnit_det _).mp hM_pos.isUnit
  rw [← sTikTrajectory_prefix_normal_eq A b Lam w₀ hpos, mulVec_mulVec, nonsing_inv_mul _ hdet,
    one_mulVec]

/-- **Initial-iterate independence of `sTikTrajectory`.** -/
theorem sTikTrajectory_succ_indep_init [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (w₀ w₀' : n → ℝ) {idx : Fin k}
    (hpos : ∀ j : Fin k, j ≤ idx → 0 < ∑ i : Fin k with i ≤ j, Lam i) :
    sTikTrajectory A b Lam w₀ idx.succ = sTikTrajectory A b Lam w₀' idx.succ := by
  rw [sTikTrajectory_succ_eq_inv_mulVec A b Lam w₀ hpos,
    sTikTrajectory_succ_eq_inv_mulVec A b Lam w₀' hpos]

/-- **One-epoch full-Tikhonov exactness of `sTikTrajectory`.** -/
theorem sTikTrajectory_last_eq_full_tikhonov [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (w₀ : n → ℝ) (hk : 0 < k) (hpos : ∀ j : Fin k, 0 < ∑ i : Fin k with i ≤ j, Lam i) :
    sTikTrajectory A b Lam w₀ ⟨k, Nat.lt_succ_self k⟩ =
      (((∑ i : Fin k, Lam i) • (1 : Matrix n n ℝ) +
        ∑ i : Fin k, (A i)ᵀ * A i)⁻¹) *ᵥ (∑ i : Fin k, (A i)ᵀ *ᵥ b i) := by
  let idx : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hsucc : idx.succ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.sub_add_cancel hk)
  have huniv : Finset.univ.filter (· ≤ idx) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx, Fin.le_def]
    exact iff_true_intro (Nat.le_sub_one_of_lt i.isLt)
  rw [← hsucc, sTikTrajectory_succ_eq_inv_mulVec A b Lam w₀ (fun j _ ↦ hpos j), huniv]

/-- Specialization of one-epoch exactness when `0 < Lam i` for all `i : Fin k`. -/
theorem sTikTrajectory_last_eq_full_tikhonov_of_pos [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (w₀ : n → ℝ) (hk : 0 < k) (hLam : ∀ i : Fin k, 0 < Lam i) :
    sTikTrajectory A b Lam w₀ ⟨k, Nat.lt_succ_self k⟩ =
      (((∑ i : Fin k, Lam i) • (1 : Matrix n n ℝ) +
        ∑ i : Fin k, (A i)ᵀ * A i)⁻¹) *ᵥ (∑ i : Fin k, (A i)ᵀ *ᵥ b i) :=
  sTikTrajectory_last_eq_full_tikhonov A b Lam w₀ hk fun j ↦
    Finset.sum_pos (fun i _ ↦ hLam i) ⟨j, by simp⟩

/-- Identification of the one-epoch `sTikTrajectory` output with the stacked normal system. -/
theorem sTikTrajectory_last_eq_blockStream [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (w₀ : n → ℝ) (hk : 0 < k) (hpos : ∀ j : Fin k, 0 < ∑ i : Fin k with i ≤ j, Lam i) :
    sTikTrajectory A b Lam w₀ ⟨k, Nat.lt_succ_self k⟩ =
      (((∑ i : Fin k, Lam i) • (1 : Matrix n n ℝ) +
        (blockStreamMatrix A)ᵀ * blockStreamMatrix A)⁻¹) *ᵥ
        ((blockStreamMatrix A)ᵀ *ᵥ blockStreamRhs b) := by
  rw [sTikTrajectory_last_eq_full_tikhonov A b Lam w₀ hk hpos,
    transpose_blockStreamMatrix_mul_self, transpose_blockStreamMatrix_mulVec_rhs]

/-- Windowed limited-memory `slimTik` normal matrix (`T_j(lam)⁻¹`) at step `j : Fin k`. -/
noncomputable def slimTikNormalAt [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) : Matrix n n ℝ :=
  (lam + ∑ i : Fin k with i < j, Lam i) • 1 +
    ((∑ i ∈ slimTikWindow r j, (A i)ᵀ * A i) + (A j)ᵀ * A j)

/-- Definitional formula for `NumericalAnalysis.slimTikNormalAt`. -/
theorem slimTikNormalAt_def [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ) (r : ℕ)
    (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) :
    slimTikNormalAt A r Lam j lam =
      (lam + ∑ i : Fin k with i < j, Lam i) • 1 +
        ((∑ i ∈ slimTikWindow r j, (A i)ᵀ * A i) + (A j)ᵀ * A j) := by rfl

private lemma slimTikNormalAt_eq_sampledTikNormal [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) :
    slimTikNormalAt A r Lam j lam =
      sampledTikNormal (finsetBlockMatrix A (slimTikWindow r j)) (A j)
        lam (∑ i : Fin k with i < j, Lam i) := by
  rw [slimTikNormalAt_def, sampledTikNormal_def, transpose_finsetBlockMatrix_mul_self]

/-- Windowed limited-memory `slimTik` inverse curvature matrix `T_j(lam)` at step `j : Fin k`. -/
noncomputable def slimTikInvCurvatureAt [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) :
    Matrix n n ℝ := (slimTikNormalAt A r Lam j lam)⁻¹

/-- Definitional formula for `NumericalAnalysis.slimTikInvCurvatureAt`. -/
theorem slimTikInvCurvatureAt_def [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (lam : ℝ) :
    slimTikInvCurvatureAt A r Lam j lam = (slimTikNormalAt A r Lam j lam)⁻¹ := by rfl

/-- Windowed limited-memory `slimTik` update step at block index `j : Fin k` with depth `r`. -/
noncomputable def slimTikStepAt [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ)
    (lam : ℝ) : n → ℝ :=
  wPrev - slimTikInvCurvatureAt A r Lam j lam *ᵥ sampledTikBatchGrad (A j) (b j) wPrev lam

/-- Definitional formula for `NumericalAnalysis.slimTikStepAt`. -/
theorem slimTikStepAt_def [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ) (lam : ℝ) :
    slimTikStepAt A b r Lam j wPrev lam =
      wPrev - slimTikInvCurvatureAt A r Lam j lam *ᵥ sampledTikBatchGrad (A j) (b j) wPrev lam := by
  rfl

private lemma slimTikStepAt_eq_sampledTikStep [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ)
    (j : Fin k) (wPrev : n → ℝ) (lam : ℝ) :
    slimTikStepAt A b r Lam j wPrev lam =
      sampledTikStep (finsetBlockMatrix A (slimTikWindow r j)) (A j) (b j) wPrev
        lam (∑ i : Fin k with i < j, Lam i) := by
  rw [slimTikStepAt_def, slimTikInvCurvatureAt_def, slimTikNormalAt_eq_sampledTikNormal,
    sampledTikStep_def, sampledTikInvCurvature_def]

/-- Windowed limited-memory `slimTik` subproblem objective at step `j : Fin k`. -/
noncomputable def slimTikObjAt [Fintype n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ)
    (lam : ℝ) (w : n → ℝ) : ℝ :=
  (1 / 2) * ((∑ i ∈ slimTikWindow r j, ‖WithLp.toLp 2 (A i *ᵥ w - A i *ᵥ wPrev)‖ ^ 2) +
    ‖WithLp.toLp 2 (A j *ᵥ w - b j)‖ ^ 2 +
    ‖WithLp.toLp 2 (Real.sqrt (lam + ∑ i : Fin k with i < j, Lam i) • w -
      ((∑ i : Fin k with i < j, Lam i) /
        Real.sqrt (lam + ∑ i : Fin k with i < j, Lam i)) • wPrev)‖ ^ 2)

/-- Definitional formula for `NumericalAnalysis.slimTikObjAt`. -/
theorem slimTikObjAt_def [Fintype n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ)
    (lam : ℝ) (w : n → ℝ) :
    slimTikObjAt A b r Lam j wPrev lam w =
      (1 / 2) * ((∑ i ∈ slimTikWindow r j, ‖WithLp.toLp 2 (A i *ᵥ w - A i *ᵥ wPrev)‖ ^ 2) +
        ‖WithLp.toLp 2 (A j *ᵥ w - b j)‖ ^ 2 +
        ‖WithLp.toLp 2 (Real.sqrt (lam + ∑ i : Fin k with i < j, Lam i) • w -
          ((∑ i : Fin k with i < j, Lam i) /
            Real.sqrt (lam + ∑ i : Fin k with i < j, Lam i)) • wPrev)‖ ^ 2) := by rfl

private lemma slimTikObjAt_eq_sampledTikObj [Fintype n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ)
    (lam : ℝ) (w : n → ℝ) :
    slimTikObjAt A b r Lam j wPrev lam w =
      sampledTikObj (finsetBlockMatrix A (slimTikWindow r j)) (A j) (b j) wPrev
        lam (∑ i : Fin k with i < j, Lam i) w := by
  rw [slimTikObjAt_def, sampledTikObj_def, norm_toLp_finsetBlockMatrix_sub_sq]

/-- Recursive windowed `slimTik` trajectory `Fin (k + 1) → (n → ℝ)` with memory depth `r`. -/
noncomputable def slimTikTrajectory [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ)
    (w₀ : n → ℝ) : Fin (k + 1) → n → ℝ :=
  Fin.induction w₀ fun j wPrev ↦ slimTikStepAt A b r Lam j wPrev (Lam j)

@[simp, grind =]
theorem slimTikTrajectory_zero [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (w₀ : n → ℝ) :
    slimTikTrajectory A b r Lam w₀ 0 = w₀ := by simp [slimTikTrajectory]

@[simp, grind =]
theorem slimTikTrajectory_succ [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (w₀ : n → ℝ) (j : Fin k) :
    slimTikTrajectory A b r Lam w₀ j.succ =
      slimTikStepAt A b r Lam j (slimTikTrajectory A b r Lam w₀ j.castSucc) (Lam j) := by
  simp [slimTikTrajectory]

/-- Exact quadratic excess identity for `NumericalAnalysis.slimTikObjAt` around
`NumericalAnalysis.slimTikStepAt`. -/
theorem slimTikObjAt_eq_add_quad [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ) {lam : ℝ}
    (hlam : 0 < lam + ∑ i : Fin k with i < j, Lam i) (w : n → ℝ) :
    slimTikObjAt A b r Lam j wPrev lam w =
      slimTikObjAt A b r Lam j wPrev lam (slimTikStepAt A b r Lam j wPrev lam) +
        (1 / 2) * ((w - slimTikStepAt A b r Lam j wPrev lam) ⬝ᵥ
          (slimTikNormalAt A r Lam j lam *ᵥ (w - slimTikStepAt A b r Lam j wPrev lam))) := by
  rw [slimTikObjAt_eq_sampledTikObj, slimTikObjAt_eq_sampledTikObj,
    slimTikStepAt_eq_sampledTikStep, slimTikNormalAt_eq_sampledTikNormal]
  exact sampledTikObj_eq_add_quad _ _ _ _ hlam w

/-- `IsLeast` optimality of `NumericalAnalysis.slimTikStepAt` for
`NumericalAnalysis.slimTikObjAt`. -/
theorem isLeast_slimTikObjAt [Fintype n] [DecidableEq n] (A : (i : Fin k) → Matrix (m i) n ℝ)
    (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ) (j : Fin k) (wPrev : n → ℝ) {lam : ℝ}
    (hlam : 0 < lam + ∑ i : Fin k with i < j, Lam i) :
    IsLeast (Set.range (slimTikObjAt A b r Lam j wPrev lam))
      (slimTikObjAt A b r Lam j wPrev lam (slimTikStepAt A b r Lam j wPrev lam)) := by
  have heq := funext (slimTikObjAt_eq_sampledTikObj A b r Lam j wPrev lam)
  rw [heq, slimTikStepAt_eq_sampledTikStep]; exact isLeast_sampledTikObj _ _ _ _ hlam

/-- **Unique global minimization characterization (`iff`) of `NumericalAnalysis.slimTikStepAt`.** -/
theorem slimTikObjAt_le_forall_iff [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (r : ℕ) (Lam : Fin k → ℝ)
    (j : Fin k) (wPrev : n → ℝ) {lam : ℝ} (hlam : 0 < lam + ∑ i : Fin k with i < j, Lam i)
    {w : n → ℝ} :
    (∀ u, slimTikObjAt A b r Lam j wPrev lam w ≤ slimTikObjAt A b r Lam j wPrev lam u) ↔
      w = slimTikStepAt A b r Lam j wPrev lam := by
  simp only [slimTikObjAt_eq_sampledTikObj, slimTikStepAt_eq_sampledTikStep]
  exact sampledTikObj_le_forall_iff _ _ _ _ hlam

/-- Whenever `j.val ≤ r`, `slimTikNormalAt` agrees identically with `sTikNormalAt`. -/
theorem slimTikNormalAt_eq_sTikNormalAt_of_le [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) {r : ℕ} (Lam : Fin k → ℝ) {j : Fin k} (hj : j.val ≤ r)
    (lam : ℝ) : slimTikNormalAt A r Lam j lam = sTikNormalAt A Lam j lam := by
  rw [slimTikNormalAt_def, slimTikWindow_eq_filter_lt_of_le hj, sTikNormalAt_def,
    sum_filter_le_eq_add_lt (fun i ↦ (A i)ᵀ * A i) j, add_comm ((A j)ᵀ * A j)]

/-- Whenever `j.val ≤ r`, `slimTikInvCurvatureAt` agrees identically with `sTikInvCurvatureAt`. -/
theorem slimTikInvCurvatureAt_eq_sTikInvCurvatureAt_of_le [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) {r : ℕ} (Lam : Fin k → ℝ) {j : Fin k} (hj : j.val ≤ r)
    (lam : ℝ) : slimTikInvCurvatureAt A r Lam j lam = sTikInvCurvatureAt A Lam j lam := by
  rw [slimTikInvCurvatureAt_def, slimTikNormalAt_eq_sTikNormalAt_of_le A Lam hj lam,
    sTikInvCurvatureAt_def]

/-- **Exact `slimTik = sTik` agreement within the memory horizon `j.val ≤ r`.** -/
theorem slimTikStepAt_eq_sTikStepAt_of_le [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) {r : ℕ} (Lam : Fin k → ℝ)
    {j : Fin k} (hj : j.val ≤ r) (wPrev : n → ℝ) (lam : ℝ) :
    slimTikStepAt A b r Lam j wPrev lam = sTikStepAt A b Lam j wPrev lam := by
  rw [slimTikStepAt_def, slimTikInvCurvatureAt_eq_sTikInvCurvatureAt_of_le A Lam hj lam,
    sTikStepAt_def]

/-- Whenever `k ≤ r + 1`, the entire `slimTikTrajectory` coincides with `sTikTrajectory`. -/
theorem slimTikTrajectory_eq_sTikTrajectory_of_le [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) {r : ℕ} (hr : k ≤ r + 1)
    (Lam : Fin k → ℝ) (w₀ : n → ℝ) (idx : Fin (k + 1)) :
    slimTikTrajectory A b r Lam w₀ idx = sTikTrajectory A b Lam w₀ idx := by
  induction idx using Fin.induction with
  | zero => simp
  | succ j ih =>
      rw [slimTikTrajectory_succ, sTikTrajectory_succ, ih,
        slimTikStepAt_eq_sTikStepAt_of_le A b Lam (by omega)]

/-- **Memoryless `r = 0` specialization of `slimTikStepAt`.** -/
theorem slimTikStepAt_zero_eq_dual [Fintype n] [DecidableEq n]
    (A : (i : Fin k) → Matrix (m i) n ℝ) (b : (i : Fin k) → m i → ℝ) (Lam : Fin k → ℝ)
    (j : Fin k) [DecidableEq (m j)] (wPrev : n → ℝ) {lam : ℝ}
    (hlam : 0 < lam + ∑ i : Fin k with i < j, Lam i) :
    slimTikStepAt A b 0 Lam j wPrev lam =
      ((∑ i : Fin k with i < j, Lam i) / (lam + ∑ i : Fin k with i < j, Lam i)) • wPrev +
        (A j)ᵀ *ᵥ (((lam + ∑ i : Fin k with i < j, Lam i) • (1 : Matrix (m j) (m j) ℝ) +
          A j * (A j)ᵀ)⁻¹ *ᵥ
          (b j - ((∑ i : Fin k with i < j, Lam i) /
            (lam + ∑ i : Fin k with i < j, Lam i)) • (A j *ᵥ wPrev))) := by
  have hnorm : slimTikNormalAt A 0 Lam j lam =
      sampledTikNormal (0 : Matrix Unit n ℝ) (A j) lam (∑ i : Fin k with i < j, Lam i) := by
    rw [slimTikNormalAt_def, slimTikWindow_zero, Finset.sum_empty, zero_add,
      sampledTikNormal_zero_mem]
  have hstep : slimTikStepAt A b 0 Lam j wPrev lam =
      sampledTikStep (0 : Matrix Unit n ℝ) (A j) (b j) wPrev
        lam (∑ i : Fin k with i < j, Lam i) := by
    rw [slimTikStepAt_def, slimTikInvCurvatureAt_def, hnorm, sampledTikStep_def,
      sampledTikInvCurvature_def]
  rw [hstep, sampledTikStep_zero_mem_eq_dual (p := Unit) (A j) (b j) wPrev hlam]

end BlockStreams

end NumericalAnalysis

namespace Matrix

/-! ### 3. Sampled generalized cross-validation (`sGCV`) and Kronecker block replication -/

section InfluenceAndSGCV

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]

/-- Sampled Tikhonov influence matrix `A * sampledTikInvCurvature M A lam lamPrev * Aᵀ`. -/
noncomputable def sampledTikInfluence
    (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) : Matrix q q ℝ :=
  A * sampledTikInvCurvature M A lam lamPrev * Aᵀ

/-- Definitional formula for `Matrix.sampledTikInfluence`. -/
theorem sampledTikInfluence_def (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    sampledTikInfluence M A lam lamPrev = A * sampledTikInvCurvature M A lam lamPrev * Aᵀ := by rfl

@[simp, grind =]
theorem sampledTikInfluence_zero_right (M : Matrix p n ℝ) (lam lamPrev : ℝ) :
    sampledTikInfluence M (0 : Matrix q n ℝ) lam lamPrev = 0 := by simp [sampledTikInfluence_def]

/-- `Matrix.sampledTikInfluence` is symmetric for all `lam, lamPrev : ℝ`. -/
theorem isSymm_sampledTikInfluence (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    (sampledTikInfluence M A lam lamPrev).IsSymm := by
  rw [sampledTikInfluence_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_sampledTikInvCurvature M A lam lamPrev).eq, Matrix.mul_assoc]

/-- `Matrix.sampledTikInfluence` is Hermitian for all `lam, lamPrev : ℝ`. -/
theorem isHermitian_sampledTikInfluence (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    (sampledTikInfluence M A lam lamPrev).IsHermitian := by
  simpa only [isHermitian_iff_isSymm] using isSymm_sampledTikInfluence M A lam lamPrev

/-- For `0 ≤ lam + lamPrev`, `Matrix.sampledTikInfluence` is positive semidefinite. -/
theorem posSemidef_sampledTikInfluence (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 ≤ lam + lamPrev) :
    (sampledTikInfluence M A lam lamPrev).PosSemidef := by
  rw [sampledTikInfluence_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_sampledTikInvCurvature M A hlam).mul_mul_conjTranspose_same A

/-- For `0 ≤ lam + lamPrev`, `(sampledTikInfluence M A lam lamPrev).trace` is nonnegative. -/
theorem trace_sampledTikInfluence_nonneg (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 ≤ lam + lamPrev) :
    0 ≤ (sampledTikInfluence M A lam lamPrev).trace :=
  (posSemidef_sampledTikInfluence M A hlam).trace_nonneg

/-- For `0 < lam + lamPrev`, the influence trace is strictly positive if and only if `A ≠ 0`. -/
theorem trace_sampledTikInfluence_pos_iff_ne_zero (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    0 < (sampledTikInfluence M A lam lamPrev).trace ↔ A ≠ 0 := by
  refine ⟨fun hpos hA ↦ by simp [hA] at hpos, fun hA ↦ ?_⟩
  have hex : ∃ i j, A i j ≠ 0 := by by_contra! hall; exact hA (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hr₀ : A i₀ ≠ 0 := fun h ↦ hij₀ (congrFun h j₀)
  set B := sampledTikInvCurvature M A lam lamPrev
  have hdiag_eq : sampledTikInfluence M A lam lamPrev i₀ i₀ = A i₀ ⬝ᵥ (B *ᵥ A i₀) := by
    simp only [sampledTikInfluence_def, B, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiag_pos : 0 < sampledTikInfluence M A lam lamPrev i₀ i₀ := by
    rw [hdiag_eq]
    simpa only [star_trivial] using
      (posDef_sampledTikInvCurvature M A hlam).dotProduct_mulVec_pos hr₀
  have hpsd := posSemidef_sampledTikInfluence M A hlam.le
  have hle_sum : sampledTikInfluence M A lam lamPrev i₀ i₀ ≤
      (sampledTikInfluence M A lam lamPrev).trace := by
    rw [Matrix.trace]
    exact Finset.single_le_sum (fun i _ ↦ hpsd.diag_nonneg (i := i)) (Finset.mem_univ i₀)
  exact hdiag_pos.trans_le hle_sum

private lemma one_sub_sampledTikInfluence_mul_capacitance [DecidableEq q] (M : Matrix p n ℝ)
    (A : Matrix q n ℝ) {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    ((1 : Matrix q q ℝ) - sampledTikInfluence M A lam lamPrev) *
      ((1 : Matrix q q ℝ) + A * ((lam + lamPrev) • (1 : Matrix n n ℝ) + Mᵀ * M)⁻¹ * Aᵀ) = 1 := by
  let C : Matrix n n ℝ := (lam + lamPrev) • 1 + Mᵀ * M
  have hC : C.PosDef :=
    (PosDef.one.smul hlam).add_posSemidef (posSemidef_transpose_mul_self_real M)
  have hC_mul : C * C⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hC.isUnit)
  set G := sampledTikNormal M A lam lamPrev
  have hG_def : G = C + Aᵀ * A := by simp [G, C, sampledTikNormal_def, add_assoc]
  have hGC : G * (C⁻¹ * Aᵀ) = Aᵀ * ((1 : Matrix q q ℝ) + A * C⁻¹ * Aᵀ) := by
    calc G * (C⁻¹ * Aᵀ) = (C * C⁻¹) * Aᵀ + Aᵀ * A * C⁻¹ * Aᵀ := by
          rw [hG_def, Matrix.add_mul]; simp [Matrix.mul_assoc]
      _ = Aᵀ * ((1 : Matrix q q ℝ) + A * C⁻¹ * Aᵀ) := by
          rw [hC_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have hAG : A * C⁻¹ * Aᵀ = sampledTikInfluence M A lam lamPrev *
      ((1 : Matrix q q ℝ) + A * C⁻¹ * Aᵀ) := by
    calc A * C⁻¹ * Aᵀ = A * ((sampledTikInvCurvature M A lam lamPrev * G) * (C⁻¹ * Aᵀ)) := by
          rw [sampledTikInvCurvature_mul_sampledTikNormal M A hlam, Matrix.one_mul,
            Matrix.mul_assoc]
      _ = sampledTikInfluence M A lam lamPrev * ((1 : Matrix q q ℝ) + A * C⁻¹ * Aᵀ) := by
          rw [Matrix.mul_assoc _ G, hGC, sampledTikInfluence_def]; simp [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.one_mul, ← hAG, add_sub_cancel_right]

/-- **Woodbury influence-complement inverse.** For `0 < lam + lamPrev`,
`(1 - sampledTikInfluence M A lam lamPrev)⁻¹ = 1 + A * ((lam + lamPrev) • 1 + Mᵀ * M)⁻¹ * Aᵀ`.
-/
theorem inv_one_sub_sampledTikInfluence [DecidableEq q] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    ((1 : Matrix q q ℝ) - sampledTikInfluence M A lam lamPrev)⁻¹ =
      (1 : Matrix q q ℝ) + A * ((lam + lamPrev) • (1 : Matrix n n ℝ) + Mᵀ * M)⁻¹ * Aᵀ :=
  inv_eq_right_inv (one_sub_sampledTikInfluence_mul_capacitance M A hlam)

/-- **Woodbury residual-operator positivity.** For `0 < lam + lamPrev`,
`1 - sampledTikInfluence M A lam lamPrev` is symmetric positive definite. -/
theorem posDef_one_sub_sampledTikInfluence [DecidableEq q] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    ((1 : Matrix q q ℝ) - sampledTikInfluence M A lam lamPrev).PosDef := by
  have hC : ((lam + lamPrev) • (1 : Matrix n n ℝ) + Mᵀ * M).PosDef :=
    (PosDef.one.smul hlam).add_posSemidef (posSemidef_transpose_mul_self_real M)
  have hcap_pd : ((1 : Matrix q q ℝ) +
      A * ((lam + lamPrev) • (1 : Matrix n n ℝ) + Mᵀ * M)⁻¹ * Aᵀ).PosDef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.one.add_posSemidef (hC.inv.posSemidef.mul_mul_conjTranspose_same A)
  rw [← inv_eq_left_inv (one_sub_sampledTikInfluence_mul_capacitance M A hlam)]; exact hcap_pd.inv

/-- **Upper influence-trace bound.** For `0 < lam + lamPrev`, `trace ≤ Fintype.card q`. -/
theorem trace_sampledTikInfluence_le_card (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    (sampledTikInfluence M A lam lamPrev).trace ≤ Fintype.card q := by
  classical
  have hnn := (posDef_one_sub_sampledTikInfluence M A hlam).posSemidef.trace_nonneg
  rw [trace_sub, trace_one] at hnn; linarith

/-- **Strict upper influence-trace bound on nonempty blocks.** -/
theorem trace_sampledTikInfluence_lt_card [Nonempty q] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) :
    (sampledTikInfluence M A lam lamPrev).trace < Fintype.card q := by
  classical
  have hpos := (posDef_one_sub_sampledTikInfluence M A hlam).trace_pos
  rw [trace_sub, trace_one] at hpos; linarith

/-- Effective degrees-of-freedom denominator `Fintype.card q - trace(sampledTikInfluence ...)`. -/
noncomputable def sGcvDenom (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) : ℝ :=
  (Fintype.card q : ℝ) - (sampledTikInfluence M A lam lamPrev).trace

/-- Definitional formula for `Matrix.sGcvDenom`. -/
theorem sGcvDenom_def (M : Matrix p n ℝ) (A : Matrix q n ℝ) (lam lamPrev : ℝ) :
    sGcvDenom M A lam lamPrev =
      (Fintype.card q : ℝ) - (sampledTikInfluence M A lam lamPrev).trace := by rfl

/-- For `0 < lam + lamPrev`, `sGcvDenom` is nonnegative. -/
theorem sGcvDenom_nonneg (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) : 0 ≤ sGcvDenom M A lam lamPrev :=
  sub_nonneg.mpr (trace_sampledTikInfluence_le_card M A hlam)

/-- **Strict positivity of `sGcvDenom` on nonempty blocks.** -/
theorem sGcvDenom_pos [Nonempty q] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    {lam lamPrev : ℝ} (hlam : 0 < lam + lamPrev) : 0 < sGcvDenom M A lam lamPrev :=
  sub_pos.mpr (trace_sampledTikInfluence_lt_card M A hlam)

/-- Sampled generalized cross-validation (`sGCV`) objective. -/
noncomputable def sGcvObj (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ)
    (lam lamPrev : ℝ) : ℝ :=
  (Fintype.card q : ℝ) *
    ‖WithLp.toLp 2 (A *ᵥ sampledTikStep M A b wPrev lam lamPrev - b)‖ ^ 2 /
    (sGcvDenom M A lam lamPrev) ^ 2

/-- Definitional formula for `Matrix.sGcvObj`. -/
theorem sGcvObj_def (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ)
    (lam lamPrev : ℝ) :
    sGcvObj M A b wPrev lam lamPrev =
      (Fintype.card q : ℝ) *
        ‖WithLp.toLp 2 (A *ᵥ sampledTikStep M A b wPrev lam lamPrev - b)‖ ^ 2 /
        (sGcvDenom M A lam lamPrev) ^ 2 := by rfl

/-- `Matrix.sGcvObj` is nonnegative everywhere. -/
theorem sGcvObj_nonneg (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ) (wPrev : n → ℝ)
    (lam lamPrev : ℝ) : 0 ≤ sGcvObj M A b wPrev lam lamPrev := by rw [sGcvObj_def]; positivity

end InfluenceAndSGCV

section KroneckerBatchGrad

/-- Vectorized batch-gradient decoupling under `Z_Aᵀ ⊗ₖ 1` for `W * Z_A ≈ C`. -/
theorem sampledTikBatchGrad_kronecker_one_vec {q n t : Type*} [Fintype q] [Fintype n] [Fintype t]
    [DecidableEq t] (Z_A : Matrix n q ℝ) (C : Matrix t q ℝ) (WPrev : Matrix t n ℝ) (lam : ℝ) :
    sampledTikBatchGrad (Z_Aᵀ ⊗ₖ (1 : Matrix t t ℝ)) C.vec WPrev.vec lam =
      ((WPrev * Z_A - C) * Z_Aᵀ + lam • WPrev).vec := by
  have htr : (Z_Aᵀ ⊗ₖ (1 : Matrix t t ℝ))ᵀ = Z_A ⊗ₖ (1 : Matrix t t ℝ) := by
    rw [← kroneckerMap_transpose]; simp
  rw [sampledTikBatchGrad_def, kronecker_mulVec_vec, Matrix.one_mul, transpose_transpose,
    ← vec_sub, htr, kronecker_mulVec_vec, Matrix.one_mul, ← vec_smul, ← vec_add]

/-- **Kronecker block-replication identity for `Matrix.sampledTikNormal`.** -/
theorem sampledTikNormal_kronecker_one {p q n t : Type*} [Fintype p] [Fintype q] [DecidableEq n]
    [Fintype t] [DecidableEq t] (M₀ : Matrix p n ℝ) (A₀ : Matrix q n ℝ) (lam lamPrev : ℝ) :
    sampledTikNormal (M₀ ⊗ₖ (1 : Matrix t t ℝ)) (A₀ ⊗ₖ (1 : Matrix t t ℝ)) lam lamPrev =
      sampledTikNormal M₀ A₀ lam lamPrev ⊗ₖ (1 : Matrix t t ℝ) := by
  have htrM : (M₀ ⊗ₖ (1 : Matrix t t ℝ))ᵀ = M₀ᵀ ⊗ₖ (1 : Matrix t t ℝ) := by
    rw [← kroneckerMap_transpose]; simp
  have htrA : (A₀ ⊗ₖ (1 : Matrix t t ℝ))ᵀ = A₀ᵀ ⊗ₖ (1 : Matrix t t ℝ) := by
    rw [← kroneckerMap_transpose]; simp
  rw [sampledTikNormal_def, sampledTikNormal_def, htrM, htrA, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, ← one_kronecker_one (α := ℝ) (m := n) (n := t),
    ← smul_kronecker, ← add_kronecker, ← add_kronecker]

end KroneckerBatchGrad

section KroneckerReplication

variable {p q n t : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
  [Fintype t] [DecidableEq t]

private lemma inv_kronecker_one (N : Matrix n n ℝ) :
    (N ⊗ₖ (1 : Matrix t t ℝ))⁻¹ = N⁻¹ ⊗ₖ (1 : Matrix t t ℝ) := by
  rcases isEmpty_or_nonempty t with ht | ht
  · ext ⟨_, x⟩; exact ht.elim x
  · by_cases hN : IsUnit N
    · refine inv_eq_right_inv ?_
      rw [← mul_kronecker_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hN),
        Matrix.mul_one, one_kronecker_one]
    · have hdetN : N.det = 0 := by rwa [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hN
      have hdetK : ¬ IsUnit (N ⊗ₖ (1 : Matrix t t ℝ)).det := by
        rw [det_kronecker, hdetN, zero_pow Fintype.card_ne_zero, zero_mul]; exact not_isUnit_zero
      rw [nonsing_inv_apply_not_isUnit _ hdetK,
        nonsing_inv_apply_not_isUnit N (by rwa [← isUnit_iff_isUnit_det]), zero_kronecker]

/-- **Kronecker block-replication identity for `Matrix.sampledTikInvCurvature`.** -/
theorem sampledTikInvCurvature_kronecker_one (M₀ : Matrix p n ℝ) (A₀ : Matrix q n ℝ)
    (lam lamPrev : ℝ) :
    sampledTikInvCurvature (M₀ ⊗ₖ (1 : Matrix t t ℝ)) (A₀ ⊗ₖ (1 : Matrix t t ℝ)) lam lamPrev =
      sampledTikInvCurvature M₀ A₀ lam lamPrev ⊗ₖ (1 : Matrix t t ℝ) := by
  rw [sampledTikInvCurvature_def, sampledTikNormal_kronecker_one, inv_kronecker_one,
    sampledTikInvCurvature_def]

/-- **Kronecker block-replication identity for `Matrix.sampledTikInfluence`.** -/
theorem sampledTikInfluence_kronecker_one (M₀ : Matrix p n ℝ) (A₀ : Matrix q n ℝ)
    (lam lamPrev : ℝ) :
    sampledTikInfluence (M₀ ⊗ₖ (1 : Matrix t t ℝ)) (A₀ ⊗ₖ (1 : Matrix t t ℝ)) lam lamPrev =
      sampledTikInfluence M₀ A₀ lam lamPrev ⊗ₖ (1 : Matrix t t ℝ) := by
  have htrA : (A₀ ⊗ₖ (1 : Matrix t t ℝ))ᵀ = A₀ᵀ ⊗ₖ (1 : Matrix t t ℝ) := by
    rw [← kroneckerMap_transpose]; simp
  rw [sampledTikInfluence_def, sampledTikInvCurvature_kronecker_one, htrA, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, sampledTikInfluence_def]

/-- **Kronecker influence-trace scaling identity.** -/
theorem trace_sampledTikInfluence_kronecker_one (M₀ : Matrix p n ℝ) (A₀ : Matrix q n ℝ)
    (lam lamPrev : ℝ) :
    (sampledTikInfluence (M₀ ⊗ₖ (1 : Matrix t t ℝ)) (A₀ ⊗ₖ (1 : Matrix t t ℝ))
      lam lamPrev).trace =
      (Fintype.card t : ℝ) * (sampledTikInfluence M₀ A₀ lam lamPrev).trace := by
  rw [sampledTikInfluence_kronecker_one, trace_kronecker, trace_one, mul_comm]

/-- **Kronecker `sGcvDenom` scaling identity.** -/
theorem sGcvDenom_kronecker_one (M₀ : Matrix p n ℝ) (A₀ : Matrix q n ℝ) (lam lamPrev : ℝ) :
    sGcvDenom (M₀ ⊗ₖ (1 : Matrix t t ℝ)) (A₀ ⊗ₖ (1 : Matrix t t ℝ)) lam lamPrev =
      (Fintype.card t : ℝ) * sGcvDenom M₀ A₀ lam lamPrev := by
  rw [sGcvDenom_def, sGcvDenom_def, Fintype.card_prod, Nat.cast_mul,
    trace_sampledTikInfluence_kronecker_one]; ring

/-- Vectorized step decoupling under `Z_Mᵀ ⊗ₖ 1` and `Z_Aᵀ ⊗ₖ 1`. -/
theorem sampledTikStep_kronecker_one_vec (Z_M : Matrix n p ℝ) (Z_A : Matrix n q ℝ)
    (C : Matrix t q ℝ) (WPrev : Matrix t n ℝ) (lam lamPrev : ℝ) :
    sampledTikStep (Z_Mᵀ ⊗ₖ (1 : Matrix t t ℝ)) (Z_Aᵀ ⊗ₖ (1 : Matrix t t ℝ))
      C.vec WPrev.vec lam lamPrev =
      (WPrev - ((WPrev * Z_A - C) * Z_Aᵀ + lam • WPrev) *
        sampledTikInvCurvature Z_Mᵀ Z_Aᵀ lam lamPrev).vec := by
  rw [sampledTikStep_def, sampledTikInvCurvature_kronecker_one,
    sampledTikBatchGrad_kronecker_one_vec, kronecker_mulVec_vec, Matrix.one_mul,
    (isSymm_sampledTikInvCurvature Z_Mᵀ Z_Aᵀ lam lamPrev).eq, ← vec_sub]

end KroneckerReplication

end Matrix

namespace NumericalAnalysis

open Matrix

/-! ### 4. Concrete `Fin 2` witnesses and sharpness counterexamples -/

section FinTwoWitnesses

private def witnessStreamA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]]]

private def witnessStreamB : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 3]]

private def witnessLam : Fin 2 → ℝ := ![1, 1]

private lemma inv_diagonal_fin_two {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    (Matrix.of ![![d₀, (0 : ℝ)], ![0, d₁]])⁻¹ = Matrix.of ![![d₀⁻¹, (0 : ℝ)], ![0, d₁⁻¹]] := by
  refine inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hd₀, hd₁]

/-- **(a) Concrete `2 × 2` witness on `Fin 2` for `sTikTrajectory` initial-iterate independence
and one-epoch full-Tikhonov exactness.** -/
theorem exists_sTik_indep_and_exact_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ)
      (Lam : Fin 2 → ℝ) (w₀ w₀' : Fin 2 → ℝ),
      w₀ ≠ w₀' ∧
      sTikTrajectory A b Lam w₀ ⟨2, by decide⟩ = sTikTrajectory A b Lam w₀' ⟨2, by decide⟩ ∧
      sTikTrajectory A b Lam w₀ ⟨2, by decide⟩ =
        (((∑ i : Fin 2, Lam i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ∑ i : Fin 2, (A i)ᵀ * A i)⁻¹) *ᵥ (∑ i : Fin 2, (A i)ᵀ *ᵥ b i) ∧
      sTikTrajectory A b Lam w₀ ⟨2, by decide⟩ = ![2 / 3, 1] := by
  have hLam_pos : ∀ i : Fin 2, 0 < witnessLam i := fun i ↦ by fin_cases i <;> simp [witnessLam]
  refine ⟨witnessStreamA, witnessStreamB, witnessLam, ![0, 0], ![5, -7],
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    sTikTrajectory_succ_indep_init witnessStreamA witnessStreamB witnessLam ![0, 0] ![5, -7]
      (idx := 1) fun j _ ↦ Finset.sum_pos (fun i _ ↦ hLam_pos i) ⟨j, by simp⟩,
    sTikTrajectory_last_eq_full_tikhonov_of_pos witnessStreamA witnessStreamB witnessLam
      ![0, 0] (by decide) hLam_pos, ?_⟩
  rw [sTikTrajectory_last_eq_full_tikhonov_of_pos witnessStreamA witnessStreamB witnessLam
    ![0, 0] (by decide) hLam_pos]
  have hmat : ((∑ i : Fin 2, witnessLam i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ∑ i : Fin 2, (witnessStreamA i)ᵀ * witnessStreamA i) =
      Matrix.of ![![(3 : ℝ), 0], ![0, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessLam, witnessStreamA, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
  have hrhs : (∑ i : Fin 2, (witnessStreamA i)ᵀ *ᵥ witnessStreamB i) = ![(2 : ℝ), 3] := by
    ext i; fin_cases i <;>
      simp [witnessStreamA, witnessStreamB, Fin.sum_univ_two, mulVec, dotProduct]
  rw [hmat, hrhs, inv_diagonal_fin_two (by norm_num) (by norm_num)]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-- **(b) Concrete `2 × 2` witness on `Fin 2` separating `slimTikStepAt` (`r = 0`) from
`slimTikStepAt` (`r = 1`) and `sTikStepAt` at block index `1`.** -/
theorem exists_slimTik_ne_sTik_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ)
      (Lam : Fin 2 → ℝ) (wPrev : Fin 2 → ℝ),
      slimTikStepAt A b 1 Lam 1 wPrev (Lam 1) = sTikStepAt A b Lam 1 wPrev (Lam 1) ∧
      slimTikStepAt A b 0 Lam 1 wPrev (Lam 1) ≠ sTikStepAt A b Lam 1 wPrev (Lam 1) := by
  refine ⟨witnessStreamA, witnessStreamB, witnessLam, ![1, 0],
    slimTikStepAt_eq_sTikStepAt_of_le witnessStreamA witnessStreamB witnessLam le_rfl ![1, 0]
      (witnessLam 1), ?_⟩
  have hlt1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
  have hle1 : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by ext i; fin_cases i <;> simp
  have hlam : (0 : ℝ) < witnessLam 1 + ∑ i : Fin 2 with i < 1, witnessLam i := by
    rw [hlt1]; simp [witnessLam]
  have hslim0 : slimTikStepAt witnessStreamA witnessStreamB 0 witnessLam 1 ![1, 0]
      (witnessLam 1) 0 = 1 / 2 := by
    rw [slimTikStepAt_zero_eq_dual witnessStreamA witnessStreamB witnessLam 1 ![1, 0] hlam, hlt1]
    have hQ : ((witnessLam 1 + ∑ i ∈ ({0} : Finset (Fin 2)), witnessLam i) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) + witnessStreamA 1 * (witnessStreamA 1)ᵀ) =
        Matrix.of ![![(2 : ℝ), 0], ![0, 3]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessLam, witnessStreamA, Function.swap_def, vecHead, vecTail] <;> norm_num
    rw [hQ, inv_diagonal_fin_two (by norm_num) (by norm_num)]
    simp [witnessLam, witnessStreamA, witnessStreamB, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hstik : sTikStepAt witnessStreamA witnessStreamB witnessLam 1 ![1, 0]
      (witnessLam 1) 0 = 2 / 3 := by
    have hstep := sTikNormalAt_eq_sampledTikNormal witnessStreamA witnessLam 1 (witnessLam 1)
    have hstep2 := sTikStepAt_eq_sampledTikStep witnessStreamA witnessStreamB witnessLam 1
      ![1, 0] (witnessLam 1)
    rw [hstep2, sampledTikStep_eq_invCurvature_mulVec _ _ _ _ hlam, sampledTikInvCurvature_def,
      ← hstep, transpose_finsetBlockMatrix_mul_self witnessStreamA, hlt1]
    have hN : sTikNormalAt witnessStreamA witnessLam 1 (witnessLam 1) =
        Matrix.of ![![(3 : ℝ), 0], ![0, 3]] := by
      rw [sTikNormalAt_def, hlt1, hle1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [witnessLam, witnessStreamA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hrhs : ((∑ i ∈ ({0} : Finset (Fin 2)), witnessLam i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ∑ i ∈ ({0} : Finset (Fin 2)), (witnessStreamA i)ᵀ * witnessStreamA i) *ᵥ ![1, 0] +
        (witnessStreamA 1)ᵀ *ᵥ witnessStreamB 1 = ![(2 : ℝ), 3] := by
      ext i; fin_cases i <;>
        simp [witnessLam, witnessStreamA, witnessStreamB, Matrix.mul_apply, mulVec, dotProduct,
          Fin.sum_univ_two]
      norm_num
    rw [hN, hrhs, inv_diagonal_fin_two (by norm_num) (by norm_num)]
    simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  intro heq; have h0 := congrFun heq 0; rw [hslim0, hstik] at h0; norm_num at h0

/-- **(c) Concrete `2 × 2` witness on `Fin 2` exhibiting the strict influence-trace sandwich
`0 < (sampledTikInfluence M A lam lamPrev).trace < 2`.** -/
theorem exists_sampledTikInfluence_trace_sandwich_fin_two :
    ∃ (M A : Matrix (Fin 2) (Fin 2) ℝ) (lam lamPrev : ℝ),
      0 < lam + lamPrev ∧
      0 < (sampledTikInfluence M A lam lamPrev).trace ∧
      (sampledTikInfluence M A lam lamPrev).trace < 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := witnessStreamA 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := witnessStreamA 1
  have hlam : (0 : ℝ) < 1 + 1 := by norm_num
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1; simp [A, witnessStreamA] at h11
  refine ⟨M, A, 1, 1, hlam, (trace_sampledTikInfluence_pos_iff_ne_zero M A hlam).mpr hA_ne, ?_⟩
  simpa using trace_sampledTikInfluence_lt_card M A hlam

/-- Negative optimality witness on `Fin 2`: a vector failing to minimize `sampledTikObj`. -/
theorem exists_not_sampledTikObj_min_fin_two :
    ∃ (M A : Matrix (Fin 2) (Fin 2) ℝ) (b wPrev : Fin 2 → ℝ) (lam lamPrev : ℝ) (w : Fin 2 → ℝ),
      0 < lam + lamPrev ∧
      ¬ ∀ u, sampledTikObj M A b wPrev lam lamPrev w ≤
        sampledTikObj M A b wPrev lam lamPrev u := by
  refine ⟨0, 1, ![2, 0], 0, 1, 0, 0, by norm_num, ?_⟩
  rw [sampledTikObj_le_forall_iff 0 1 ![2, 0] 0 (by norm_num),
    sampledTikStep_eq_invCurvature_mulVec 0 1 ![2, 0] 0 (by norm_num)]
  intro h; have h0 := congrFun h 0
  have hN : sampledTikInvCurvature (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      1 0 = Matrix.of ![![(2 : ℝ)⁻¹, 0], ![0, (2 : ℝ)⁻¹]] := by
    rw [sampledTikInvCurvature_def]
    have hnorm : sampledTikNormal (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        1 0 = Matrix.of ![![(2 : ℝ), 0], ![0, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hnorm, inv_diagonal_fin_two (by norm_num) (by norm_num)]
  rw [hN] at h0; simp [mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- Sharpness counterexample on `Fin 2`: when total damping `∑ i, Lam i > 0` (`Lam = ![-1, 2]`)
holds but step-`0` prefix damping makes `sTikNormalAt` singular, `sTikTrajectory` after `2` blocks
fails to match the full Tikhonov solution. -/
theorem exists_sTikTrajectory_ne_full_tikhonov_of_zero_prefix_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ)
      (Lam : Fin 2 → ℝ) (w₀ : Fin 2 → ℝ),
      0 < ∑ i : Fin 2, Lam i ∧
      sTikTrajectory A b Lam w₀ ⟨2, by decide⟩ ≠
        (((∑ i : Fin 2, Lam i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ∑ i : Fin 2, (A i)ᵀ * A i)⁻¹) *ᵥ (∑ i : Fin 2, (A i)ᵀ *ᵥ b i) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 0]
  let b : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
  let Lam : Fin 2 → ℝ := ![-1, 2]
  refine ⟨A, b, Lam, 0, by simp [Lam, Fin.sum_univ_two], ?_⟩
  have hlt0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
  have hle0 : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
  have hN0 : sTikNormalAt A Lam 0 (Lam 0) = 0 := by
    rw [sTikNormalAt_def, hlt0, hle0]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Lam]
  have hw1 : sTikTrajectory A b Lam 0 ⟨1, by decide⟩ = 0 := by
    change sTikTrajectory A b Lam 0 (0 : Fin 2).succ = 0
    have hc0 : (0 : Fin 2).castSucc = 0 := rfl
    rw [sTikTrajectory_succ, hc0, sTikTrajectory_zero, sTikStepAt_def, sTikInvCurvatureAt_def, hN0]
    simp
  have hw2 : sTikTrajectory A b Lam 0 ⟨2, by decide⟩ = 0 := by
    change sTikTrajectory A b Lam 0 (1 : Fin 2).succ = 0
    rw [sTikTrajectory_succ]
    change sTikStepAt A b Lam 1 (sTikTrajectory A b Lam 0 ⟨1, by decide⟩) (Lam 1) = 0
    rw [hw1, sTikStepAt_def]; simp [A, b]
  have hfull : (((∑ i : Fin 2, Lam i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ∑ i : Fin 2, (A i)ᵀ * A i)⁻¹ *ᵥ ∑ i : Fin 2, (A i)ᵀ *ᵥ b i) 0 = 1 / 2 := by
    have hmat : ((∑ i : Fin 2, Lam i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ∑ i : Fin 2, (A i)ᵀ * A i) = Matrix.of ![![(2 : ℝ), 0], ![0, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Lam, Fin.sum_univ_two]
    have hrhs : (∑ i : Fin 2, (A i)ᵀ *ᵥ b i) = ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [A, b, Fin.sum_univ_two, mulVec, dotProduct]
    rw [hmat, hrhs, inv_diagonal_fin_two (by norm_num) (by norm_num)]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  intro heq; have h0 := congrFun heq 0; rw [hw2, hfull] at h0; simp at h0

end FinTwoWitnesses

end NumericalAnalysis
