module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Row/Column `ℓ¹` Matrix Norms, Schur's Test, and Jacobi Spectral Contraction

For finite matrices `A : Matrix ι κ α`, this module develops row and column `ℓ¹` matrix norms,
Schur's test for the Euclidean spectral operator norm (`Matrix.Norms.L2Operator`) over `[RCLike 𝕜]`,
and spectral-norm contraction criteria for right- and left-scaled Jacobi iteration matrices under
strict diagonal dominance.

## Main declarations

- **Row/column `ℓ¹` norms and vector bounds**: `Matrix.rowL1Norm`, `Matrix.colL1Norm`,
  `Matrix.maxRowL1Norm`, `Matrix.maxColL1Norm`, `Matrix.norm_mulVec_le_maxRowL1Norm_mul`,
  `Matrix.sum_norm_mulVec_le_maxColL1Norm_mul`.
- **Schur's test**: `Matrix.norm_toEuclideanLin_le_sqrt_mul_of_rowL1_colL1`,
  `Matrix.l2_opNorm_le_sqrt_mul_of_rowL1_colL1`,
  `Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1`, `Matrix.l2_opNorm_le_of_rowL1_of_colL1`,
  `Matrix.l2_opNorm_le_maxRowL1_of_isHermitian`, `Matrix.l2_opNorm_le_maxRowL1_of_isSymm`.
- **Jacobi iteration and contraction**: `Matrix.rightJacobiIter`, `Matrix.leftJacobiIter`,
  `Matrix.colL1Norm_rightJacobiIter`, `Matrix.rowL1Norm_rightJacobiIter`,
  `Matrix.rowL1Norm_leftJacobiIter`, `Matrix.colL1Norm_leftJacobiIter`,
  `Matrix.l2_opNorm_rightJacobiIter_lt_one`,
  `Matrix.l2_opNorm_rightJacobiIter_lt_one_of_const_diag`,
  `Matrix.l2_opNorm_leftJacobiIter_lt_one`,
  `Matrix.l2_opNorm_leftJacobiIter_lt_one_of_const_diag`.
- **Witnesses and sharpness counterexample**: `Matrix.schurSharpWitness`,
  `Matrix.schurSharpWitness_bounds`, `Matrix.jacobiContractionWitness`,
  `Matrix.jacobiContractionWitness_spec`, `Matrix.jacobiSharpCounterexample`,
  `Matrix.jacobiSharpCounterexample_isStrictlyRowDiagDominant`,
  `Matrix.jacobiSharpCounterexample_isStrictlyColDiagDominant`,
  `Matrix.one_lt_l2_opNorm_rightJacobiIter_jacobiSharpCounterexample`.

## References

* Ziyang Yuan, Hui Zhang, Hongxia Wang, *Sparse Sampling Kaczmarz-Motzkin Method with Linear
  Convergence*, arXiv:2101.04807 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix NNReal

namespace Matrix

/-! ### Row and column `ℓ¹` matrix norms -/

section L1Sums

variable {ι κ α : Type*}

/-- The `ℓ¹` norm `∑ j, ‖A i j‖` of row `i` of a matrix `A : Matrix ι κ α`. -/
noncomputable def rowL1Norm [Fintype κ] [Norm α] (A : Matrix ι κ α) (i : ι) : ℝ := ∑ j, ‖A i j‖

/-- Definitional expansion of `Matrix.rowL1Norm`. -/
theorem rowL1Norm_def [Fintype κ] [Norm α] (A : Matrix ι κ α) (i : ι) :
    rowL1Norm A i = ∑ j, ‖A i j‖ := rfl

/-- The `ℓ¹` norm `∑ i, ‖A i j‖` of column `j` of a matrix `A : Matrix ι κ α`. -/
noncomputable def colL1Norm [Fintype ι] [Norm α] (A : Matrix ι κ α) (j : κ) : ℝ := ∑ i, ‖A i j‖

/-- Definitional expansion of `Matrix.colL1Norm`. -/
theorem colL1Norm_def [Fintype ι] [Norm α] (A : Matrix ι κ α) (j : κ) :
    colL1Norm A j = ∑ i, ‖A i j‖ := rfl

/-- Column `ℓ¹` norm of `A` expressed as the row `ℓ¹` norm of `Aᵀ`. -/
theorem colL1Norm_eq_rowL1Norm_transpose [Fintype ι] [Norm α] (A : Matrix ι κ α) (j : κ) :
    colL1Norm A j = rowL1Norm Aᵀ j := rfl

@[simp, grind =] theorem rowL1Norm_transpose [Fintype ι] [Norm α] (A : Matrix ι κ α) (j : κ) :
    rowL1Norm Aᵀ j = colL1Norm A j := rfl

@[simp, grind =] theorem colL1Norm_transpose [Fintype κ] [Norm α] (A : Matrix ι κ α) (i : ι) :
    colL1Norm Aᵀ i = rowL1Norm A i := rfl

end L1Sums

section L1SumsSeminormed

variable {ι κ α : Type*} [SeminormedAddCommGroup α]

/-- Every row `ℓ¹` norm over a seminormed additive group is nonnegative. -/
theorem rowL1Norm_nonneg [Fintype κ] (A : Matrix ι κ α) (i : ι) : 0 ≤ rowL1Norm A i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every column `ℓ¹` norm over a seminormed additive group is nonnegative. -/
theorem colL1Norm_nonneg [Fintype ι] (A : Matrix ι κ α) (j : κ) : 0 ≤ colL1Norm A j :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =] theorem rowL1Norm_zero [Fintype κ] (i : ι) :
    rowL1Norm (0 : Matrix ι κ α) i = 0 := by simp [rowL1Norm_def]

@[simp, grind =] theorem colL1Norm_zero [Fintype ι] (j : κ) :
    colL1Norm (0 : Matrix ι κ α) j = 0 := by simp [colL1Norm_def]

@[simp, grind =] theorem rowL1Norm_neg [Fintype κ] (A : Matrix ι κ α) (i : ι) :
    rowL1Norm (-A) i = rowL1Norm A i := by simp [rowL1Norm_def]

@[simp, grind =] theorem colL1Norm_neg [Fintype ι] (A : Matrix ι κ α) (j : κ) :
    colL1Norm (-A) j = colL1Norm A j := by simp [colL1Norm_def]

/-- Triangle inequality for `Matrix.rowL1Norm`. -/
theorem rowL1Norm_add_le [Fintype κ] (A B : Matrix ι κ α) (i : ι) :
    rowL1Norm (A + B) i ≤ rowL1Norm A i + rowL1Norm B i := by
  rw [rowL1Norm_def, rowL1Norm_def, rowL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ norm_add_le (A i j) (B i j)

/-- Triangle inequality for `Matrix.colL1Norm`. -/
theorem colL1Norm_add_le [Fintype ι] (A B : Matrix ι κ α) (j : κ) :
    colL1Norm (A + B) j ≤ colL1Norm A j + colL1Norm B j := rowL1Norm_add_le Aᵀ Bᵀ j

@[simp, grind =] theorem rowL1Norm_smul {R : Type*} [SeminormedRing R] [Module R α]
    [NormSMulClass R α] [Fintype κ] (c : R) (A : Matrix ι κ α) (i : ι) :
    rowL1Norm (c • A) i = ‖c‖ * rowL1Norm A i := by
  simp [rowL1Norm_def, norm_smul, Finset.mul_sum]

@[simp, grind =] theorem colL1Norm_smul {R : Type*} [SeminormedRing R] [Module R α]
    [NormSMulClass R α] [Fintype ι] (c : R) (A : Matrix ι κ α) (j : κ) :
    colL1Norm (c • A) j = ‖c‖ * colL1Norm A j := by
  simp [colL1Norm_def, norm_smul, Finset.mul_sum]

@[simp, grind =] theorem rowL1Norm_conjTranspose [StarAddMonoid α] [NormedStarGroup α] [Fintype ι]
    (A : Matrix ι κ α) (j : κ) : rowL1Norm Aᴴ j = colL1Norm A j := by
  simp [rowL1Norm_def, colL1Norm_def]

@[simp, grind =] theorem colL1Norm_conjTranspose [StarAddMonoid α] [NormedStarGroup α] [Fintype κ]
    (A : Matrix ι κ α) (i : ι) : colL1Norm Aᴴ i = rowL1Norm A i := by
  simp [rowL1Norm_def, colL1Norm_def]

/-- Column `ℓ¹` norm of `A` expressed as the row `ℓ¹` norm of `Aᴴ`. -/
theorem colL1Norm_eq_rowL1Norm_conjTranspose [StarAddMonoid α] [NormedStarGroup α] [Fintype ι]
    (A : Matrix ι κ α) (j : κ) : colL1Norm A j = rowL1Norm Aᴴ j :=
  (rowL1Norm_conjTranspose A j).symm

end L1SumsSeminormed

section MaxL1Norms

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup α]

/-- The maximum row `ℓ¹` norm `sup_i ∑_j ‖A i j‖` (induced `ℓ∞ → ℓ∞` matrix norm), equal to `0`
when the row index type `ι` is empty. -/
noncomputable def maxRowL1Norm (A : Matrix ι κ α) : ℝ :=
  ↑(Finset.univ.sup fun i ↦ (⟨rowL1Norm A i, rowL1Norm_nonneg A i⟩ : ℝ≥0))

/-- Definitional expansion of `Matrix.maxRowL1Norm`. -/
theorem maxRowL1Norm_def (A : Matrix ι κ α) :
    maxRowL1Norm A = ↑(Finset.univ.sup fun i ↦ (⟨rowL1Norm A i, rowL1Norm_nonneg A i⟩ : ℝ≥0)) := rfl

/-- The maximum column `ℓ¹` norm `sup_j ∑_i ‖A i j‖` (induced `ℓ¹ → ℓ¹` matrix norm), equal to `0`
when the column index type `κ` is empty. -/
noncomputable def maxColL1Norm (A : Matrix ι κ α) : ℝ :=
  ↑(Finset.univ.sup fun j ↦ (⟨colL1Norm A j, colL1Norm_nonneg A j⟩ : ℝ≥0))

/-- Definitional expansion of `Matrix.maxColL1Norm`. -/
theorem maxColL1Norm_def (A : Matrix ι κ α) :
    maxColL1Norm A = ↑(Finset.univ.sup fun j ↦ (⟨colL1Norm A j, colL1Norm_nonneg A j⟩ : ℝ≥0)) := rfl

@[simp] theorem maxRowL1Norm_of_isEmpty [IsEmpty ι] (A : Matrix ι κ α) : maxRowL1Norm A = 0 := by
  simp [maxRowL1Norm_def]

@[simp] theorem maxColL1Norm_of_isEmpty [IsEmpty κ] (A : Matrix ι κ α) : maxColL1Norm A = 0 := by
  simp [maxColL1Norm_def]

@[simp] theorem maxRowL1Norm_nonneg (A : Matrix ι κ α) : 0 ≤ maxRowL1Norm A :=
  maxRowL1Norm_def A ▸ NNReal.coe_nonneg _

@[simp] theorem maxColL1Norm_nonneg (A : Matrix ι κ α) : 0 ≤ maxColL1Norm A :=
  maxColL1Norm_def A ▸ NNReal.coe_nonneg _

@[simp] theorem rowL1Norm_le_maxRowL1Norm (A : Matrix ι κ α) (i : ι) :
    rowL1Norm A i ≤ maxRowL1Norm A :=
  NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun r : ι ↦ (⟨rowL1Norm A r, rowL1Norm_nonneg A r⟩ : ℝ≥0))
      (Finset.mem_univ i))

@[simp] theorem colL1Norm_le_maxColL1Norm (A : Matrix ι κ α) (j : κ) :
    colL1Norm A j ≤ maxColL1Norm A := rowL1Norm_le_maxRowL1Norm Aᵀ j

/-- Universal upper-bound characterization of `Matrix.maxRowL1Norm`. -/
theorem maxRowL1Norm_le_iff (A : Matrix ι κ α) {R : ℝ} :
    maxRowL1Norm A ≤ R ↔ 0 ≤ R ∧ ∀ i, rowL1Norm A i ≤ R := by
  refine ⟨fun h ↦ ⟨(maxRowL1Norm_nonneg A).trans h,
      fun i ↦ (rowL1Norm_le_maxRowL1Norm A i).trans h⟩, fun ⟨hR, hi⟩ ↦ ?_⟩
  rw [maxRowL1Norm_def]
  have hle : (Finset.univ.sup fun i ↦ (⟨rowL1Norm A i, rowL1Norm_nonneg A i⟩ : ℝ≥0)) ≤ ⟨R, hR⟩ :=
    Finset.sup_le fun i _ ↦ hi i
  exact NNReal.coe_le_coe.mpr hle

/-- Universal upper-bound characterization of `Matrix.maxColL1Norm`. -/
theorem maxColL1Norm_le_iff (A : Matrix ι κ α) {C : ℝ} :
    maxColL1Norm A ≤ C ↔ 0 ≤ C ∧ ∀ j, colL1Norm A j ≤ C := maxRowL1Norm_le_iff Aᵀ

/-- Universal strict upper-bound characterization of `Matrix.maxRowL1Norm`. -/
theorem maxRowL1Norm_lt_iff (A : Matrix ι κ α) {R : ℝ} :
    maxRowL1Norm A < R ↔ 0 < R ∧ ∀ i, rowL1Norm A i < R := by
  refine ⟨fun h ↦ ⟨(maxRowL1Norm_nonneg A).trans_lt h,
      fun i ↦ (rowL1Norm_le_maxRowL1Norm A i).trans_lt h⟩, fun ⟨hR, hi⟩ ↦ ?_⟩
  rw [maxRowL1Norm_def]
  have hlt :
      (Finset.univ.sup fun i ↦ (⟨rowL1Norm A i, rowL1Norm_nonneg A i⟩ : ℝ≥0)) < ⟨R, hR.le⟩ :=
    (Finset.sup_lt_iff (show (0 : ℝ≥0) < ⟨R, hR.le⟩ from hR)).mpr fun i _ ↦ hi i
  exact NNReal.coe_lt_coe.mpr hlt

/-- Universal strict upper-bound characterization of `Matrix.maxColL1Norm`. -/
theorem maxColL1Norm_lt_iff (A : Matrix ι κ α) {C : ℝ} :
    maxColL1Norm A < C ↔ 0 < C ∧ ∀ j, colL1Norm A j < C := maxRowL1Norm_lt_iff Aᵀ

/-- Maximum column `ℓ¹` norm of `A` equals maximum row `ℓ¹` norm of `Aᵀ`. -/
theorem maxColL1Norm_eq_maxRowL1Norm_transpose (A : Matrix ι κ α) :
    maxColL1Norm A = maxRowL1Norm Aᵀ := rfl

@[simp, grind =] theorem maxRowL1Norm_transpose (A : Matrix ι κ α) :
    maxRowL1Norm Aᵀ = maxColL1Norm A := rfl

@[simp, grind =] theorem maxColL1Norm_transpose (A : Matrix ι κ α) :
    maxColL1Norm Aᵀ = maxRowL1Norm A := rfl

@[simp, grind =] theorem maxRowL1Norm_conjTranspose [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix ι κ α) : maxRowL1Norm Aᴴ = maxColL1Norm A := by
  simp only [maxRowL1Norm_def, maxColL1Norm_def, rowL1Norm_conjTranspose]

@[simp, grind =] theorem maxColL1Norm_conjTranspose [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix ι κ α) : maxColL1Norm Aᴴ = maxRowL1Norm A := by
  simp only [maxRowL1Norm_def, maxColL1Norm_def, colL1Norm_conjTranspose]

/-- Maximum column `ℓ¹` norm of `A` equals maximum row `ℓ¹` norm of `Aᴴ`. -/
theorem maxColL1Norm_eq_maxRowL1Norm_conjTranspose [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix ι κ α) : maxColL1Norm A = maxRowL1Norm Aᴴ :=
  (maxRowL1Norm_conjTranspose A).symm

@[simp, grind =] theorem maxRowL1Norm_zero : maxRowL1Norm (0 : Matrix ι κ α) = 0 :=
  le_antisymm ((maxRowL1Norm_le_iff _).mpr ⟨le_rfl, fun _ ↦ by simp⟩) (maxRowL1Norm_nonneg _)

@[simp, grind =] theorem maxColL1Norm_zero : maxColL1Norm (0 : Matrix ι κ α) = 0 :=
  le_antisymm ((maxColL1Norm_le_iff _).mpr ⟨le_rfl, fun _ ↦ by simp⟩) (maxColL1Norm_nonneg _)

@[simp, grind =] theorem maxRowL1Norm_neg (A : Matrix ι κ α) :
    maxRowL1Norm (-A) = maxRowL1Norm A := by simp only [maxRowL1Norm_def, rowL1Norm_neg]

@[simp, grind =] theorem maxColL1Norm_neg (A : Matrix ι κ α) :
    maxColL1Norm (-A) = maxColL1Norm A := by simp only [maxColL1Norm_def, colL1Norm_neg]

@[simp, grind =] theorem maxRowL1Norm_smul {R : Type*} [SeminormedRing R] [Module R α]
    [NormSMulClass R α] (c : R) (A : Matrix ι κ α) :
    maxRowL1Norm (c • A) = ‖c‖ * maxRowL1Norm A := by
  refine le_antisymm ?_ ?_
  · exact (maxRowL1Norm_le_iff (c • A)).mpr ⟨mul_nonneg (norm_nonneg c) (maxRowL1Norm_nonneg A),
      fun i ↦ by
        rw [rowL1Norm_smul]
        exact mul_le_mul_of_nonneg_left (rowL1Norm_le_maxRowL1Norm A i) (norm_nonneg c)⟩
  · by_cases hc : ‖c‖ = 0
    · rw [hc, zero_mul]; exact maxRowL1Norm_nonneg _
    · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
      rw [← le_div_iff₀' hcpos]
      refine (maxRowL1Norm_le_iff A).mpr ⟨div_nonneg (maxRowL1Norm_nonneg _) hcpos.le, fun i ↦ ?_⟩
      rw [le_div_iff₀' hcpos, ← rowL1Norm_smul]
      exact rowL1Norm_le_maxRowL1Norm (c • A) i

@[simp, grind =] theorem maxColL1Norm_smul {R : Type*} [SeminormedRing R] [Module R α]
    [NormSMulClass R α] (c : R) (A : Matrix ι κ α) :
    maxColL1Norm (c • A) = ‖c‖ * maxColL1Norm A := by
  rw [maxColL1Norm_eq_maxRowL1Norm_transpose, transpose_smul, maxRowL1Norm_smul,
    maxRowL1Norm_transpose]

/-- Subadditivity of `Matrix.maxRowL1Norm`. -/
theorem maxRowL1Norm_add_le (A B : Matrix ι κ α) :
    maxRowL1Norm (A + B) ≤ maxRowL1Norm A + maxRowL1Norm B :=
  (maxRowL1Norm_le_iff _).mpr ⟨add_nonneg (maxRowL1Norm_nonneg A) (maxRowL1Norm_nonneg B),
    fun i ↦ (rowL1Norm_add_le A B i).trans
      (add_le_add (rowL1Norm_le_maxRowL1Norm A i) (rowL1Norm_le_maxRowL1Norm B i))⟩

/-- Subadditivity of `Matrix.maxColL1Norm`. -/
theorem maxColL1Norm_add_le (A B : Matrix ι κ α) :
    maxColL1Norm (A + B) ≤ maxColL1Norm A + maxColL1Norm B := maxRowL1Norm_add_le Aᵀ Bᵀ

/-- For a Hermitian matrix, the maximum column `ℓ¹` norm equals the maximum row `ℓ¹` norm. -/
theorem maxColL1Norm_eq_maxRowL1Norm_of_isHermitian [StarAddMonoid α] [NormedStarGroup α]
    {A : Matrix ι ι α} (hA : A.IsHermitian) : maxColL1Norm A = maxRowL1Norm A := by
  rw [maxColL1Norm_eq_maxRowL1Norm_conjTranspose, hA.eq]

/-- For a symmetric matrix, the maximum column `ℓ¹` norm equals the maximum row `ℓ¹` norm. -/
theorem maxColL1Norm_eq_maxRowL1Norm_of_isSymm {A : Matrix ι ι α} (hA : A.IsSymm) :
    maxColL1Norm A = maxRowL1Norm A := by
  rw [maxColL1Norm_eq_maxRowL1Norm_transpose, hA.eq]

end MaxL1Norms

section InducedVectorBounds

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [SeminormedRing α]

/-- Induced `ℓ∞ → ℓ∞` vector bound: `‖A *ᵥ x‖ ≤ maxRowL1Norm A * ‖x‖` in the `Pi` sup norm. -/
theorem norm_mulVec_le_maxRowL1Norm_mul (A : Matrix ι κ α) (x : κ → α) :
    ‖A *ᵥ x‖ ≤ maxRowL1Norm A * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (maxRowL1Norm_nonneg A) (norm_nonneg x))).mpr
    fun i ↦ ?_
  calc ‖(A *ᵥ x) i‖ = ‖∑ j, A i j * x j‖ := rfl
    _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
    _ ≤ ∑ j, ‖A i j‖ * ‖x‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
    _ = rowL1Norm A i * ‖x‖ := by rw [rowL1Norm_def, Finset.sum_mul]
    _ ≤ maxRowL1Norm A * ‖x‖ :=
        mul_le_mul_of_nonneg_right (rowL1Norm_le_maxRowL1Norm A i) (norm_nonneg x)

/-- Induced `ℓ¹ → ℓ¹` vector bound: `∑ i, ‖(A *ᵥ x) i‖ ≤ maxColL1Norm A * ∑ j, ‖x j‖`. -/
theorem sum_norm_mulVec_le_maxColL1Norm_mul (A : Matrix ι κ α) (x : κ → α) :
    ∑ i, ‖(A *ᵥ x) i‖ ≤ maxColL1Norm A * ∑ j, ‖x j‖ := by
  calc ∑ i, ‖(A *ᵥ x) i‖
      ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x j‖ := Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    _ = ∑ j, colL1Norm A j * ‖x j‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
    _ ≤ ∑ j, maxColL1Norm A * ‖x j‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (colL1Norm_le_maxColL1Norm A j) (norm_nonneg _)
    _ = maxColL1Norm A * ∑ j, ‖x j‖ := by rw [Finset.mul_sum]

end InducedVectorBounds

/-! ### General Schur test for the Euclidean spectral operator norm -/

section SchurTest

open scoped Matrix.Norms.L2Operator

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜]

/-- **Schur's test (vector form)** over `[RCLike 𝕜]`: if every row `ℓ¹` norm of `A : Matrix ι κ 𝕜`
is at most `R ≥ 0` and every column `ℓ¹` norm is at most `C ≥ 0`, then
`‖toEuclideanLin A x‖ ≤ Real.sqrt (R * C) * ‖x‖` for every `x : EuclideanSpace 𝕜 κ`. -/
theorem norm_toEuclideanLin_le_sqrt_mul_of_rowL1_colL1 (A : Matrix ι κ 𝕜) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hrow : ∀ i, rowL1Norm A i ≤ R) (hcol : ∀ j, colL1Norm A j ≤ C)
    (x : EuclideanSpace 𝕜 κ) : ‖toEuclideanLin A x‖ ≤ Real.sqrt (R * C) * ‖x‖ := by
  have hsq : ‖toEuclideanLin A x‖ ^ 2 ≤ R * C * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow_cs : ∀ i : ι,
        ‖(toEuclideanLin A x).ofLp i‖ ^ 2 ≤ R * ∑ j : κ, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := fun i ↦ by
      have hle : ‖(toEuclideanLin A x).ofLp i‖ ≤
          ∑ j : κ, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x.ofLp j‖) := by
        calc ‖(toEuclideanLin A x).ofLp i‖ = ‖∑ j : κ, A i j * x.ofLp j‖ := rfl
          _ ≤ ∑ j : κ, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
          _ = ∑ j : κ, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x.ofLp j‖) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : κ ↦ Real.sqrt ‖A i j‖) (fun j : κ ↦ Real.sqrt ‖A i j‖ * ‖x.ofLp j‖)
      have h1 : ∑ j : κ, (Real.sqrt ‖A i j‖) ^ 2 = rowL1Norm A i := by
        rw [rowL1Norm_def]; exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (norm_nonneg _)
      have h2 : ∑ j : κ, (Real.sqrt ‖A i j‖ * ‖x.ofLp j‖) ^ 2 =
          ∑ j : κ, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [h1, h2] at hcs
      exact ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs).trans
        (mul_le_mul_of_nonneg_right (hrow i)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))
    calc ∑ i : ι, ‖(toEuclideanLin A x).ofLp i‖ ^ 2
        ≤ ∑ i : ι, R * ∑ j : κ, ‖A i j‖ * ‖x.ofLp j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow_cs i
      _ = R * ∑ j : κ, colL1Norm A j * ‖x.ofLp j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
      _ ≤ R * ∑ j : κ, C * ‖x.ofLp j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
      _ = R * C * ∑ j : κ, ‖x.ofLp j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
  have hle_sq : ‖toEuclideanLin A x‖ ^ 2 ≤ (Real.sqrt (R * C) * ‖x‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hR hC)]
  exact le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- **Schur's test** for the Euclidean spectral operator norm over `[RCLike 𝕜]`: if every row `ℓ¹`
norm of `A : Matrix ι κ 𝕜` is at most `R ≥ 0` and every column `ℓ¹` norm is at most `C ≥ 0`, then
`‖A‖ ≤ Real.sqrt (R * C)`. -/
theorem l2_opNorm_le_sqrt_mul_of_rowL1_colL1 (A : Matrix ι κ 𝕜) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hrow : ∀ i, rowL1Norm A i ≤ R) (hcol : ∀ j, colL1Norm A j ≤ C) :
    ‖A‖ ≤ Real.sqrt (R * C) := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (norm_toEuclideanLin_le_sqrt_mul_of_rowL1_colL1 A hR hC hrow hcol)

/-- **Schur's test (envelope form)**: `‖A‖ ≤ Real.sqrt (maxRowL1Norm A * maxColL1Norm A)` for every
finite matrix `A : Matrix ι κ 𝕜` over `[RCLike 𝕜]`. -/
theorem l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 (A : Matrix ι κ 𝕜) :
    ‖A‖ ≤ Real.sqrt (maxRowL1Norm A * maxColL1Norm A) :=
  l2_opNorm_le_sqrt_mul_of_rowL1_colL1 A (maxRowL1Norm_nonneg A) (maxColL1Norm_nonneg A)
    (rowL1Norm_le_maxRowL1Norm A) (colL1Norm_le_maxColL1Norm A)

/-- **Symmetric Schur test**: if every row `ℓ¹` norm and every column `ℓ¹` norm of `A` is at most
`R ≥ 0`, then `‖A‖ ≤ R`. -/
theorem l2_opNorm_le_of_rowL1_of_colL1 (A : Matrix ι κ 𝕜) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i, rowL1Norm A i ≤ R) (hcol : ∀ j, colL1Norm A j ≤ R) : ‖A‖ ≤ R :=
  (l2_opNorm_le_sqrt_mul_of_rowL1_colL1 A hR hR hrow hcol).trans_eq (Real.sqrt_mul_self hR)

/-- For a Hermitian square matrix over `[RCLike 𝕜]`, `‖A‖ ≤ maxRowL1Norm A`. -/
theorem l2_opNorm_le_maxRowL1_of_isHermitian [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) : ‖A‖ ≤ maxRowL1Norm A :=
  (l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 A).trans_eq <| by
    rw [maxColL1Norm_eq_maxRowL1Norm_of_isHermitian hA, Real.sqrt_mul_self (maxRowL1Norm_nonneg A)]

/-- For a symmetric square matrix over `[RCLike 𝕜]`, `‖A‖ ≤ maxRowL1Norm A`. -/
theorem l2_opNorm_le_maxRowL1_of_isSymm [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsSymm) : ‖A‖ ≤ maxRowL1Norm A :=
  (l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 A).trans_eq <| by
    rw [maxColL1Norm_eq_maxRowL1Norm_of_isSymm hA, Real.sqrt_mul_self (maxRowL1Norm_nonneg A)]

end SchurTest

/-! ### Right- and left-scaled Jacobi matrices and diagonal-dominance contraction -/

section JacobiIter

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [DivisionRing K]

/-- The right-scaled Jacobi iteration matrix `1 - M * diagonal (fun j ↦ (M j j)⁻¹)` of `M`. -/
def rightJacobiIter (M : Matrix ι ι K) : Matrix ι ι K := 1 - M * diagonal (fun j ↦ (M j j)⁻¹)

/-- Definitional expansion of `Matrix.rightJacobiIter`. -/
theorem rightJacobiIter_def (M : Matrix ι ι K) :
    rightJacobiIter M = 1 - M * diagonal (fun j ↦ (M j j)⁻¹) := rfl

/-- The left-scaled Jacobi iteration matrix `1 - diagonal (fun i ↦ (M i i)⁻¹) * M` of `M`. -/
def leftJacobiIter (M : Matrix ι ι K) : Matrix ι ι K := 1 - diagonal (fun i ↦ (M i i)⁻¹) * M

/-- Definitional expansion of `Matrix.leftJacobiIter`. -/
theorem leftJacobiIter_def (M : Matrix ι ι K) :
    leftJacobiIter M = 1 - diagonal (fun i ↦ (M i i)⁻¹) * M := rfl

/-- Entrywise formula for `Matrix.rightJacobiIter`. -/
theorem rightJacobiIter_apply (M : Matrix ι ι K) (i j : ι) :
    rightJacobiIter M i j = (if i = j then 1 else 0) - M i j * (M j j)⁻¹ := by
  simp [rightJacobiIter_def, Matrix.one_apply, Matrix.mul_diagonal]

/-- Entrywise formula for `Matrix.leftJacobiIter`. -/
theorem leftJacobiIter_apply (M : Matrix ι ι K) (i j : ι) :
    leftJacobiIter M i j = (if i = j then 1 else 0) - (M i i)⁻¹ * M i j := by
  simp [leftJacobiIter_def, Matrix.one_apply, Matrix.diagonal_mul]

@[simp, grind =] theorem rightJacobiIter_apply_diag {M : Matrix ι ι K} {j : ι} (h : M j j ≠ 0) :
    rightJacobiIter M j j = 0 := by simp [rightJacobiIter_apply, mul_inv_cancel₀ h]

@[simp, grind =] theorem rightJacobiIter_apply_ne (M : Matrix ι ι K) {i j : ι} (h : i ≠ j) :
    rightJacobiIter M i j = -(M i j) * (M j j)⁻¹ := by simp [rightJacobiIter_apply, h]

@[simp, grind =] theorem leftJacobiIter_apply_diag {M : Matrix ι ι K} {i : ι} (h : M i i ≠ 0) :
    leftJacobiIter M i i = 0 := by simp [leftJacobiIter_apply, inv_mul_cancel₀ h]

@[simp, grind =] theorem leftJacobiIter_apply_ne (M : Matrix ι ι K) {i j : ι} (h : i ≠ j) :
    leftJacobiIter M i j = -(M i i)⁻¹ * M i j := by simp [leftJacobiIter_apply, h]

@[simp, grind =] theorem transpose_rightJacobiIter {F : Type*} [Field F] (M : Matrix ι ι F) :
    (rightJacobiIter M)ᵀ = leftJacobiIter Mᵀ := by simp [rightJacobiIter_def, leftJacobiIter_def]

@[simp, grind =] theorem transpose_leftJacobiIter {F : Type*} [Field F] (M : Matrix ι ι F) :
    (leftJacobiIter M)ᵀ = rightJacobiIter Mᵀ := by simp [rightJacobiIter_def, leftJacobiIter_def]

end JacobiIter

section JacobiL1Norms

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- Column `ℓ¹` norm of `rightJacobiIter M` at column `j` with `M j j ≠ 0`. -/
theorem colL1Norm_rightJacobiIter {M : Matrix ι ι K} {j : ι} (h : M j j ≠ 0) :
    colL1Norm (rightJacobiIter M) j = M.offDiagColSum j / ‖M j j‖ := by
  rw [colL1Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    rightJacobiIter_apply_diag h, norm_zero, zero_add, offDiagColSum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [rightJacobiIter_apply_ne M (Finset.ne_of_mem_erase hi), norm_mul, norm_neg, norm_inv,
    div_eq_mul_inv]

/-- Row `ℓ¹` norm of `rightJacobiIter M` at row `i` when every diagonal entry is nonzero. -/
theorem rowL1Norm_rightJacobiIter {M : Matrix ι ι K} (h : ∀ j, M j j ≠ 0) (i : ι) :
    rowL1Norm (rightJacobiIter M) i = ∑ j ∈ Finset.univ.erase i, ‖M i j‖ / ‖M j j‖ := by
  rw [rowL1Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    rightJacobiIter_apply_diag (h i), norm_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [rightJacobiIter_apply_ne M (Finset.ne_of_mem_erase hj).symm, norm_mul, norm_neg, norm_inv,
    div_eq_mul_inv]

/-- Row `ℓ¹` norm of `leftJacobiIter M` at row `i` with `M i i ≠ 0`. -/
theorem rowL1Norm_leftJacobiIter {M : Matrix ι ι K} {i : ι} (h : M i i ≠ 0) :
    rowL1Norm (leftJacobiIter M) i = M.offDiagRowSum i / ‖M i i‖ := by
  rw [← colL1Norm_transpose, transpose_leftJacobiIter, colL1Norm_rightJacobiIter (M := Mᵀ) h,
    offDiagColSum_transpose, transpose_apply]

/-- Column `ℓ¹` norm of `leftJacobiIter M` at column `j` when every diagonal entry is nonzero. -/
theorem colL1Norm_leftJacobiIter {M : Matrix ι ι K} (h : ∀ i, M i i ≠ 0) (j : ι) :
    colL1Norm (leftJacobiIter M) j = ∑ i ∈ Finset.univ.erase j, ‖M i j‖ / ‖M i i‖ := by
  rw [← rowL1Norm_transpose, transpose_leftJacobiIter, rowL1Norm_rightJacobiIter (M := Mᵀ) h]; rfl

end JacobiL1Norms

section JacobiContraction

open scoped Matrix.Norms.L2Operator

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma l2_opNorm_lt_one_of_maxRowL1_maxColL1 {B : Matrix ι ι 𝕜}
    (hrow : maxRowL1Norm B < 1) (hcol : maxColL1Norm B < 1) : ‖B‖ < 1 := by
  have hmul : maxRowL1Norm B * maxColL1Norm B < 1 := by
    calc maxRowL1Norm B * maxColL1Norm B
        ≤ maxRowL1Norm B * 1 := mul_le_mul_of_nonneg_left hcol.le (maxRowL1Norm_nonneg B)
      _ = maxRowL1Norm B := mul_one _
      _ < 1 := hrow
  exact (l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 B).trans_lt
    ((Real.sqrt_lt_sqrt (mul_nonneg (maxRowL1Norm_nonneg B) (maxColL1Norm_nonneg B)) hmul).trans_eq
      Real.sqrt_one)

/-- **Right Jacobi spectral contraction**: if `M : Matrix ι ι 𝕜` is strictly column diagonally
dominant and every column-weighted off-diagonal row sum `∑ j ≠ i, ‖M i j‖ / ‖M j j‖` is strictly
less than `1`, then `‖rightJacobiIter M‖ < 1` in the Euclidean operator norm. -/
theorem l2_opNorm_rightJacobiIter_lt_one {M : Matrix ι ι 𝕜} (hcol : M.IsStrictlyColDiagDominant)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ / ‖M j j‖ < 1) : ‖rightJacobiIter M‖ < 1 := by
  refine l2_opNorm_lt_one_of_maxRowL1_maxColL1 ?_ ?_
  · exact (maxRowL1Norm_lt_iff _).mpr ⟨zero_lt_one, fun i ↦ by
      rw [rowL1Norm_rightJacobiIter hcol.diag_ne_zero i]; exact hrow i⟩
  · exact (maxColL1Norm_lt_iff _).mpr ⟨zero_lt_one, fun j ↦ by
      rw [colL1Norm_rightJacobiIter (hcol.diag_ne_zero j)]
      exact (div_lt_one (norm_pos_iff.mpr (hcol.diag_ne_zero j))).mpr (hcol j)⟩

/-- **Constant-diagonal right Jacobi spectral contraction**: if `M : Matrix ι ι 𝕜` is both strictly
row and strictly column diagonally dominant and its diagonal entries have constant norm, then
`‖rightJacobiIter M‖ < 1`. -/
theorem l2_opNorm_rightJacobiIter_lt_one_of_const_diag {M : Matrix ι ι 𝕜}
    (hrow : M.IsStrictlyRowDiagDominant) (hcol : M.IsStrictlyColDiagDominant)
    (hdiag : ∃ d : ℝ, ∀ j, ‖M j j‖ = d) : ‖rightJacobiIter M‖ < 1 := by
  obtain ⟨d, hd⟩ := hdiag
  refine l2_opNorm_rightJacobiIter_lt_one hcol fun i ↦ ?_
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ / ‖M j j‖ = M.offDiagRowSum i / ‖M i i‖ := by
    rw [offDiagRowSum_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hd j, hd i]
  rw [hsum]; exact (div_lt_one (hrow.norm_diag_pos i)).mpr (hrow i)

/-- **Left Jacobi spectral contraction**: if `M : Matrix ι ι 𝕜` is strictly row diagonally dominant
and every row-weighted off-diagonal column sum `∑ i ≠ j, ‖M i j‖ / ‖M i i‖` is strictly less than
`1`, then `‖leftJacobiIter M‖ < 1` in the Euclidean operator norm. -/
theorem l2_opNorm_leftJacobiIter_lt_one {M : Matrix ι ι 𝕜} (hrow : M.IsStrictlyRowDiagDominant)
    (hcol : ∀ j, ∑ i ∈ Finset.univ.erase j, ‖M i j‖ / ‖M i i‖ < 1) : ‖leftJacobiIter M‖ < 1 := by
  refine l2_opNorm_lt_one_of_maxRowL1_maxColL1 ?_ ?_
  · exact (maxRowL1Norm_lt_iff _).mpr ⟨zero_lt_one, fun i ↦ by
      rw [rowL1Norm_leftJacobiIter (hrow.diag_ne_zero i)]
      exact (div_lt_one (hrow.norm_diag_pos i)).mpr (hrow i)⟩
  · exact (maxColL1Norm_lt_iff _).mpr ⟨zero_lt_one, fun j ↦ by
      rw [colL1Norm_leftJacobiIter hrow.diag_ne_zero j]; exact hcol j⟩

/-- **Constant-diagonal left Jacobi spectral contraction**: if `M : Matrix ι ι 𝕜` is both strictly
row and strictly column diagonally dominant and its diagonal entries have constant norm, then
`‖leftJacobiIter M‖ < 1`. -/
theorem l2_opNorm_leftJacobiIter_lt_one_of_const_diag {M : Matrix ι ι 𝕜}
    (hrow : M.IsStrictlyRowDiagDominant) (hcol : M.IsStrictlyColDiagDominant)
    (hdiag : ∃ d : ℝ, ∀ i, ‖M i i‖ = d) : ‖leftJacobiIter M‖ < 1 := by
  obtain ⟨d, hd⟩ := hdiag
  refine l2_opNorm_leftJacobiIter_lt_one hrow fun j ↦ ?_
  have hsum : ∑ i ∈ Finset.univ.erase j, ‖M i j‖ / ‖M i i‖ = M.offDiagColSum j / ‖M j j‖ := by
    rw [offDiagColSum_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i, hd j]
  rw [hsum]; exact (div_lt_one (norm_pos_iff.mpr (hcol.diag_ne_zero j))).mpr (hcol j)

end JacobiContraction

/-! ### Sharpness counterexample and nontrivial witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- An asymmetric `2 × 2` real matrix `[[1, 1], [0, 0]]` attaining exact equality in Schur's test
with `maxRowL1Norm = 2` and `maxColL1Norm = 1`. -/
def schurSharpWitness : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional expansion of `Matrix.schurSharpWitness`. -/
theorem schurSharpWitness_def :
    schurSharpWitness = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem schurSharpWitness_apply (i j : Fin 2) :
    schurSharpWitness i j = if i = 0 then 1 else 0 := rfl

/-- Nontrivial sharpness witness for Schur's test: `schurSharpWitness` satisfies
`maxRowL1Norm = 2`, `maxColL1Norm = 1`, and `‖schurSharpWitness‖ = √(2 * 1)`. -/
theorem schurSharpWitness_bounds :
    maxRowL1Norm schurSharpWitness = 2 ∧ maxColL1Norm schurSharpWitness = 1 ∧
    ‖schurSharpWitness‖ =
      Real.sqrt (maxRowL1Norm schurSharpWitness * maxColL1Norm schurSharpWitness) := by
  have hrow0 : rowL1Norm schurSharpWitness 0 = 2 := by simp [rowL1Norm_def]
  have hrow1 : rowL1Norm schurSharpWitness 1 = 0 := by simp [rowL1Norm_def]
  have hmaxR : maxRowL1Norm schurSharpWitness = 2 :=
    le_antisymm
      ((maxRowL1Norm_le_iff _).mpr ⟨by norm_num, fun i ↦ by fin_cases i <;> simp [hrow0, hrow1]⟩)
      (hrow0 ▸ rowL1Norm_le_maxRowL1Norm _ 0)
  have hcol : ∀ j : Fin 2, colL1Norm schurSharpWitness j = 1 := fun j ↦ by
    fin_cases j <;> simp [colL1Norm_def, Fin.sum_univ_two]
  have hmaxC : maxColL1Norm schurSharpWitness = 1 :=
    le_antisymm ((maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ (hcol j).le⟩)
      (hcol 0 ▸ colL1Norm_le_maxColL1Norm _ 0)
  refine ⟨hmaxR, hmaxC, le_antisymm (l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 _) ?_⟩
  rw [hmaxR, hmaxC, mul_one]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x]; norm_num
  have hAx : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (schurSharpWitness *ᵥ x)‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [mulVec, dotProduct, Fin.sum_univ_two, x]; norm_num
  have hsq : 4 ≤ ‖schurSharpWitness‖ ^ 2 * 2 := by
    calc (4 : ℝ) = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (schurSharpWitness *ᵥ x)‖ ^ 2 := hAx.symm
      _ ≤ (‖schurSharpWitness‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (schurSharpWitness.l2_opNorm_mulVec x) 2
      _ = ‖schurSharpWitness‖ ^ 2 * 2 := by rw [mul_pow, hx]
  exact (Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ≤ ‖schurSharpWitness‖ ^ 2)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

/-- A `2 × 2` symmetric strictly diagonally dominant matrix `[[2, 1], [1, 2]]` with constant
diagonal entries providing a nontrivial positive witness for Jacobi spectral contraction. -/
def jacobiContractionWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional expansion of `Matrix.jacobiContractionWitness`. -/
theorem jacobiContractionWitness_def :
    jacobiContractionWitness = Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1 := rfl

@[simp, grind =] theorem jacobiContractionWitness_apply (i j : Fin 2) :
    jacobiContractionWitness i j = if i = j then 2 else 1 := rfl

/-- Nontrivial positive witness for `l2_opNorm_rightJacobiIter_lt_one` and
`l2_opNorm_leftJacobiIter_lt_one`: `jacobiContractionWitness` is strictly row and column diagonally
dominant and both of its Jacobi iteration matrices are strict Euclidean contractions. -/
theorem jacobiContractionWitness_spec :
    jacobiContractionWitness.IsStrictlyRowDiagDominant ∧
    jacobiContractionWitness.IsStrictlyColDiagDominant ∧
    ‖rightJacobiIter jacobiContractionWitness‖ < 1 ∧
    ‖leftJacobiIter jacobiContractionWitness‖ < 1 := by
  have hrow : jacobiContractionWitness.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [offDiagRowSum_def, Fin.sum_univ_two]
  have hcol : jacobiContractionWitness.IsStrictlyColDiagDominant := fun j ↦ by
    fin_cases j <;> simp [offDiagColSum_def, Fin.sum_univ_two]
  have hdiag : ∃ d : ℝ, ∀ i, ‖jacobiContractionWitness i i‖ = d := ⟨2, fun i ↦ by simp⟩
  exact ⟨hrow, hcol,
    l2_opNorm_rightJacobiIter_lt_one_of_const_diag hrow hcol hdiag,
    l2_opNorm_leftJacobiIter_lt_one_of_const_diag hrow hcol hdiag⟩

/-- Explicit `3 × 3` real matrix `[[10, -4/5, -4/5], [0, 1, 0], [0, 0, 1]]` demonstrating that
simultaneous strict row and strict column diagonal dominance does not suffice for
`‖rightJacobiIter M‖ < 1` without a weighted-row or constant-diagonal hypothesis. -/
noncomputable def jacobiSharpCounterexample : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 10 | 0, 1 | 0, 2 => -(4 / 5 : ℝ) | 1, 1 | 2, 2 => 1 | _, _ => 0

/-- Definitional expansion of `Matrix.jacobiSharpCounterexample`. -/
theorem jacobiSharpCounterexample_def :
    jacobiSharpCounterexample = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 10 | 0, 1 | 0, 2 => -(4 / 5 : ℝ) | 1, 1 | 2, 2 => 1 | _, _ => 0 := rfl

@[simp, grind =] theorem jacobiSharpCounterexample_apply (i j : Fin 3) :
    jacobiSharpCounterexample i j = match i, j with
      | 0, 0 => 10 | 0, 1 | 0, 2 => -(4 / 5 : ℝ) | 1, 1 | 2, 2 => 1 | _, _ => 0 := rfl

/-- `jacobiSharpCounterexample` is strictly row diagonally dominant. -/
theorem jacobiSharpCounterexample_isStrictlyRowDiagDominant :
    jacobiSharpCounterexample.IsStrictlyRowDiagDominant := fun i ↦ by
  fin_cases i
  · simp [offDiagRowSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub]; norm_num
  · simp [offDiagRowSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub]
  · simp [offDiagRowSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub]

/-- `jacobiSharpCounterexample` is strictly column diagonally dominant. -/
theorem jacobiSharpCounterexample_isStrictlyColDiagDominant :
    jacobiSharpCounterexample.IsStrictlyColDiagDominant := fun j ↦ by
  fin_cases j
  · simp [offDiagColSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub]
  · simp [offDiagColSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub]; norm_num
  · simp [offDiagColSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub]; norm_num

/-- Sharpness counterexample: although `jacobiSharpCounterexample` is both strictly row and
strictly column diagonally dominant, its right-scaled Jacobi iteration matrix satisfies
`1 < ‖rightJacobiIter jacobiSharpCounterexample‖`. -/
theorem one_lt_l2_opNorm_rightJacobiIter_jacobiSharpCounterexample :
    1 < ‖rightJacobiIter jacobiSharpCounterexample‖ := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := rightJacobiIter jacobiSharpCounterexample
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
  have hx : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x]; norm_num
  have hB00 : B 0 0 = 0 := rightJacobiIter_apply_diag (by simp)
  have hB01 : B 0 1 = 4 / 5 := by
    change rightJacobiIter jacobiSharpCounterexample 0 1 = 4 / 5
    rw [rightJacobiIter_apply_ne _ (by decide)]; simp
  have hB02 : B 0 2 = 4 / 5 := by
    change rightJacobiIter jacobiSharpCounterexample 0 2 = 4 / 5
    rw [rightJacobiIter_apply_ne _ (by decide)]; simp
  have hBx0 : (B *ᵥ x) 0 = 8 / 5 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, x, hB00, hB01, hB02]; norm_num
  have hBx : (64 / 25 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (B *ᵥ x)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖((EuclideanSpace.equiv (Fin 3) ℝ).symm (B *ᵥ x)).ofLp 0‖ ^ 2 = 64 / 25 := by
      simp [hBx0]; norm_num
    nlinarith [sq_nonneg ‖((EuclideanSpace.equiv (Fin 3) ℝ).symm (B *ᵥ x)).ofLp 1‖,
      sq_nonneg ‖((EuclideanSpace.equiv (Fin 3) ℝ).symm (B *ᵥ x)).ofLp 2‖]
  have hsq : (64 / 25 : ℝ) ≤ ‖B‖ ^ 2 * 2 := by
    calc (64 / 25 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (B *ᵥ x)‖ ^ 2 := hBx
      _ ≤ (‖B‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec x) 2
      _ = ‖B‖ ^ 2 * 2 := by rw [mul_pow, hx]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg B) (by linarith : (1 : ℝ) ^ 2 < ‖B‖ ^ 2)

end Witnesses

end Matrix
