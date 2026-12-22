module

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm

import PaperLib.NumericalAnalysis.LinearAlgebra.GohbergSemencul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Vector $\ell^1$ Norm, Matrix $1$-Norm, and Scoped `PaperLib.Matrix.Norms.L1Operator` Instances

This module develops the induced vector $\ell^1$ norm `PaperLib.Matrix.vecNormL1` over arbitrary
normed types, extends the maximum absolute column-sum norm `Matrix.maxColL1Norm` (from
`PaperLib.Analysis.Matrix.OperatorNormSchur` and
`PaperLib.NumericalAnalysis.LinearAlgebra.GohbergSemencul`) with algebraic, matrix-power,
vector-action, and $\ell^\infty$-equivalence bounds, and endows finite matrices with the scoped
`PaperLib.Matrix.Norms.L1Operator` normed group, normed space, normed ring, normed algebra, and
completeness instances whose topology and uniformity coincide definitionally with the native
product matrix topology and uniformity.

## Main definitions

- **Vector $\ell^1$ norm**: `PaperLib.Matrix.vecNormL1`.
- **Scoped `PaperLib.Matrix.Norms.L1Operator` instances and topology**:
  `PaperLib.Matrix.l1OpUniformSpace`, `PaperLib.Matrix.l1OpTopologicalSpace`,
  `PaperLib.Matrix.l1OpSeminormedAddCommGroup`, `PaperLib.Matrix.l1OpNormedAddCommGroup`,
  `PaperLib.Matrix.l1OpNormedSpace`, `PaperLib.Matrix.l1OpNonUnitalSemiNormedRing`,
  `PaperLib.Matrix.l1OpSemiNormedRing`, `PaperLib.Matrix.l1OpNonUnitalNormedRing`,
  `PaperLib.Matrix.l1OpNormedRing`, `PaperLib.Matrix.l1OpNormedAlgebra`.
- **Concrete `Fin 2` witnesses**: `PaperLib.Matrix.oneNormSepWitness`,
  `PaperLib.Matrix.oneNormAttainVec`.

## Main results

- **Vector $\ell^1$ norm**: `PaperLib.Matrix.vecNormL1_def`, `PaperLib.Matrix.vecNormL1_zero`,
  `PaperLib.Matrix.vecNormL1_neg`, `PaperLib.Matrix.vecNormL1_smul`,
  `PaperLib.Matrix.vecNormL1_nonneg`, `PaperLib.Matrix.norm_apply_le_vecNormL1`,
  `PaperLib.Matrix.vecNormL1_eq_zero_iff`, `PaperLib.Matrix.vecNormL1_add_le`,
  `PaperLib.Matrix.vecNormL1_sub_le`, `PaperLib.Matrix.vecNormL1_sub_comm`,
  `PaperLib.Matrix.vecNormL1_sum_le`, `PaperLib.Matrix.vecNormL1_single`,
  `PaperLib.Matrix.vecNormL1_eq_piLp_norm`.
- **Induced matrix $1$-norm API**: `PaperLib.Matrix.maxRowL1Norm_eq_linfty_opNorm`,
  `PaperLib.Matrix.maxColL1Norm_eq_linfty_opNorm_transpose`,
  `PaperLib.Matrix.maxColL1Norm_sum_le`, `PaperLib.Matrix.maxColL1Norm_eq_zero_iff`,
  `PaperLib.Matrix.norm_apply_le_maxColL1Norm`, `PaperLib.Matrix.maxColL1Norm_one_le`,
  `PaperLib.Matrix.maxColL1Norm_diagonal`, `PaperLib.Matrix.maxColL1Norm_replicateCol`,
  `PaperLib.Matrix.maxColL1Norm_replicateRow`, `PaperLib.Matrix.maxColL1Norm_pow_le`,
  `PaperLib.Matrix.vecNormL1_mulVec_le_maxColL1Norm`,
  `PaperLib.Matrix.exists_unit_vecNormL1_mulVec_eq_maxColL1Norm`,
  `PaperLib.Matrix.maxColL1Norm_le_card_mul_maxRowL1Norm`,
  `PaperLib.Matrix.maxRowL1Norm_le_card_mul_maxColL1Norm`.
- **Scoped `PaperLib.Matrix.Norms.L1Operator` topology and operator bounds**:
  `PaperLib.Matrix.isUniformInducing_transpose`, `PaperLib.Matrix.l1OpUniformSpace_eq`,
  `PaperLib.Matrix.l1OpTopologicalSpace_eq`, `PaperLib.Matrix.l1OpIsBoundedSMul`,
  `PaperLib.Matrix.l1OpNormSMulClass`, `PaperLib.Matrix.l1OpNormOneClass`,
  `PaperLib.Matrix.l1OpCompleteSpace`, `PaperLib.Matrix.l1_opNorm_def`,
  `PaperLib.Matrix.l1_opNNNorm_def`, `PaperLib.Matrix.l1_opNorm_one_le`,
  `PaperLib.Matrix.l1_opNorm_diagonal`, `PaperLib.Matrix.l1_opNorm_replicateCol`,
  `PaperLib.Matrix.l1_opNorm_replicateRow`, `PaperLib.Matrix.l1_opNorm_mul`,
  `PaperLib.Matrix.l1_opNorm_pow_le`, `PaperLib.Matrix.l1_opNorm_mulVec`,
  `PaperLib.Matrix.l1_opNorm_exp_le`, `PaperLib.Matrix.l1_opNorm_exp_add_of_commute`,
  `PaperLib.Matrix.summable_l1_opNorm_log_term`,
  `PaperLib.Matrix.hasSum_log_of_l1_opNorm_sub_one_lt_one`,
  `PaperLib.Matrix.l1_opNorm_log_le`.
- **Concrete `Fin 2` witnesses**: `PaperLib.Matrix.oneNormSepWitness_def`,
  `PaperLib.Matrix.oneNormSepWitness_apply`, `PaperLib.Matrix.oneNormAttainVec_def`,
  `PaperLib.Matrix.oneNormAttainVec_apply`,
  `PaperLib.Matrix.exists_maxColL1Norm_ne_maxRowL1Norm`,
  `PaperLib.Matrix.exists_l1_opNorm_ne_linfty_opNorm`,
  `PaperLib.Matrix.oneNormSepWitness_attainment`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
* N. J. Higham, *Functions of Matrices*, Society for Industrial and Applied Mathematics,
  Philadelphia, PA, 2008, `doi:10.1137/1.9780898717778`.
* Siyu Yang, Dongping Li, *Efficient and accurate computation to the $\varphi$-function and its
  action on a vector*, arXiv:2101.09674 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal Topology Uniformity

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Vector $\ell^1$ norm -/

section VecNormL1

variable {ι α : Type*} [Fintype ι] [Norm α]

/-- The finite $\ell^1$ norm $\sum_{i \in \iota} \|v_i\|$ of a vector $v : \iota \to \alpha$. -/
noncomputable def vecNormL1 (v : ι → α) : ℝ := ∑ i : ι, ‖v i‖

/-- Definitional expansion of `PaperLib.Matrix.vecNormL1`. -/
theorem vecNormL1_def (v : ι → α) : vecNormL1 v = ∑ i : ι, ‖v i‖ := by rfl

end VecNormL1

section VecNormL1Seminormed

variable {ι α : Type*} [Fintype ι] [SeminormedAddCommGroup α]

/-- The $\ell^1$ norm of the zero vector is `0`. -/
@[simp, grind =]
theorem vecNormL1_zero : vecNormL1 (0 : ι → α) = 0 := by
  simp [vecNormL1_def]

/-- The $\ell^1$ norm is invariant under negation. -/
@[simp, grind =]
theorem vecNormL1_neg (v : ι → α) : vecNormL1 (-v) = vecNormL1 v := by
  simp [vecNormL1_def]

/-- Homogeneity of `PaperLib.Matrix.vecNormL1` under scalar multiplication. -/
@[simp, grind =]
theorem vecNormL1_smul {R : Type*} [SeminormedRing R] [Module R α] [NormSMulClass R α]
    (c : R) (v : ι → α) : vecNormL1 (c • v) = ‖c‖ * vecNormL1 v := by
  simp [vecNormL1_def, norm_smul, Finset.mul_sum]

/-- The $\ell^1$ norm of any vector over a seminormed additive group is nonnegative. -/
theorem vecNormL1_nonneg (v : ι → α) : 0 ≤ vecNormL1 v :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every coordinate norm is bounded by the $\ell^1$ norm. -/
theorem norm_apply_le_vecNormL1 (v : ι → α) (i : ι) : ‖v i‖ ≤ vecNormL1 v :=
  Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)

/-- Triangle inequality for `PaperLib.Matrix.vecNormL1`. -/
theorem vecNormL1_add_le (u v : ι → α) : vecNormL1 (u + v) ≤ vecNormL1 u + vecNormL1 v := by
  rw [vecNormL1_def, vecNormL1_def, vecNormL1_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le (u i) (v i)

/-- Difference triangle inequality for `PaperLib.Matrix.vecNormL1`. -/
theorem vecNormL1_sub_le (u v : ι → α) : vecNormL1 (u - v) ≤ vecNormL1 u + vecNormL1 v := by
  simpa only [sub_eq_add_neg, vecNormL1_neg] using vecNormL1_add_le u (-v)

/-- Symmetry of the $\ell^1$ distance between two vectors. -/
theorem vecNormL1_sub_comm (u v : ι → α) : vecNormL1 (u - v) = vecNormL1 (v - u) := by
  rw [← vecNormL1_neg, neg_sub]

/-- Finite-sum triangle inequality for `PaperLib.Matrix.vecNormL1`. -/
theorem vecNormL1_sum_le {κ : Type*} (s : Finset κ) (f : κ → ι → α) :
    vecNormL1 (∑ k ∈ s, f k) ≤ ∑ k ∈ s, vecNormL1 (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecNormL1_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

/-- The $\ell^1$ norm of a single-coordinate vector `Pi.single i a` equals `‖a‖`. -/
@[simp, grind =]
theorem vecNormL1_single [DecidableEq ι] (i : ι) (a : α) :
    vecNormL1 (Pi.single i a) = ‖a‖ := by
  rw [vecNormL1_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]

/-- Identification of `PaperLib.Matrix.vecNormL1` with the canonical norm on `PiLp 1`. -/
theorem vecNormL1_eq_piLp_norm (v : ι → α) : vecNormL1 v = ‖WithLp.toLp 1 v‖ := by
  rw [vecNormL1_def, PiLp.norm_eq_of_L1]

end VecNormL1Seminormed

section VecNormL1Normed

variable {ι α : Type*} [Fintype ι] [NormedAddCommGroup α]

/-- Over a normed additive group, `PaperLib.Matrix.vecNormL1` vanishes if and only if the vector is
zero. -/
@[simp, grind =]
theorem vecNormL1_eq_zero_iff {v : ι → α} : vecNormL1 v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ norm_eq_zero.mp ?_, fun h ↦ h ▸ vecNormL1_zero⟩
  exact le_antisymm ((norm_apply_le_vecNormL1 v i).trans_eq h) (norm_nonneg _)

end VecNormL1Normed

/-! ### Extended API for `Matrix.maxColL1Norm` and `Matrix.maxRowL1Norm` -/

section MaxColL1NormSeminormed

variable {l m n α : Type*} [Fintype l] [Fintype m] [Fintype n] [SeminormedAddCommGroup α]

omit [Fintype m] in
private lemma rowL1Norm_eq_coe_sum_nnnorm (A : Matrix m n α) (i : m) :
    (⟨rowL1Norm A i, rowL1Norm_nonneg A i⟩ : ℝ≥0) = ∑ j : n, ‖A i j‖₊ := by
  ext
  simp [rowL1Norm_def, NNReal.coe_sum]

/-- `Matrix.maxRowL1Norm` coincides with Mathlib's scoped `L∞` operator norm. -/
theorem maxRowL1Norm_eq_linfty_opNorm (A : Matrix m n α) :
    open scoped _root_.Matrix.Norms.Operator in maxRowL1Norm A = ‖A‖ := by
  open scoped _root_.Matrix.Norms.Operator in
  rw [maxRowL1Norm_def, _root_.Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact rowL1Norm_eq_coe_sum_nnnorm A i

/-- `Matrix.maxColL1Norm` of `A` coincides with Mathlib's scoped `L∞` operator norm of `Aᵀ`. -/
theorem maxColL1Norm_eq_linfty_opNorm_transpose (A : Matrix m n α) :
    open scoped _root_.Matrix.Norms.Operator in maxColL1Norm A = ‖Aᵀ‖ := by
  rw [maxColL1Norm_eq_maxRowL1Norm_transpose, maxRowL1Norm_eq_linfty_opNorm]

/-- Finite-sum triangle inequality for `Matrix.maxColL1Norm`. -/
theorem maxColL1Norm_sum_le {κ : Type*} (s : Finset κ) (f : κ → Matrix m n α) :
    maxColL1Norm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, maxColL1Norm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (maxColL1Norm_add_le (f a) (∑ k ∈ s, f k)).trans (add_le_add le_rfl ih)

/-- Every matrix entry norm is bounded by `Matrix.maxColL1Norm`. -/
theorem norm_apply_le_maxColL1Norm (A : Matrix m n α) (i : m) (j : n) :
    ‖A i j‖ ≤ maxColL1Norm A :=
  (Finset.single_le_sum (fun r _ ↦ norm_nonneg (A r j)) (Finset.mem_univ i)).trans
    (by simpa only [colL1Norm_def] using colL1Norm_le_maxColL1Norm A j)

/-- `Matrix.maxColL1Norm` of a diagonal matrix equals the supremum norm of its diagonal vector. -/
@[simp, grind =]
theorem maxColL1Norm_diagonal [DecidableEq n] (v : n → α) :
    maxColL1Norm (diagonal v) = ‖v‖ := by
  open scoped _root_.Matrix.Norms.Operator in
  rw [maxColL1Norm_eq_linfty_opNorm_transpose, diagonal_transpose,
    _root_.Matrix.linfty_opNorm_diagonal]

/-- `Matrix.maxColL1Norm` of a column-replicated matrix over a nonempty index type equals the
vector $\ell^1$ norm `PaperLib.Matrix.vecNormL1`. -/
@[simp, grind =]
theorem maxColL1Norm_replicateCol {ι : Type*} [Fintype ι] [Nonempty ι] (v : m → α) :
    maxColL1Norm (replicateCol ι v) = vecNormL1 v := by
  have hcol : ∀ j : ι, colL1Norm (replicateCol ι v) j = vecNormL1 v := fun _ ↦ by
    simp [colL1Norm_def, vecNormL1_def]
  refine le_antisymm ((maxColL1Norm_le_iff _).mpr ⟨vecNormL1_nonneg v, fun j ↦ (hcol j).le⟩) ?_
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  simpa only [hcol j₀] using colL1Norm_le_maxColL1Norm (replicateCol ι v) j₀

/-- `Matrix.maxColL1Norm` of a row-replicated matrix over a unique row index equals `‖v‖`. -/
@[simp, grind =]
theorem maxColL1Norm_replicateRow {ι : Type*} [Unique ι] (v : n → α) :
    maxColL1Norm (replicateRow ι v) = ‖v‖ := by
  open scoped _root_.Matrix.Norms.Operator in
  rw [maxColL1Norm_eq_linfty_opNorm_transpose, transpose_replicateRow,
    _root_.Matrix.linfty_opNorm_replicateCol]

/-- Dimension comparison bound $\|A\|_1 \le |m| \|A\|_\infty$ for $A \in \alpha^{m \times n}$. -/
theorem maxColL1Norm_le_card_mul_maxRowL1Norm (A : Matrix m n α) :
    maxColL1Norm A ≤ (Fintype.card m : ℝ) * maxRowL1Norm A := by
  refine (maxColL1Norm_le_iff A).mpr
    ⟨mul_nonneg (Nat.cast_nonneg _) (maxRowL1Norm_nonneg A), fun j ↦ ?_⟩
  calc colL1Norm A j = ∑ i : m, ‖A i j‖ := colL1Norm_def A j
    _ ≤ ∑ i : m, rowL1Norm A i := Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (fun c _ ↦ norm_nonneg (A i c)) (Finset.mem_univ j)
    _ ≤ ∑ _i : m, maxRowL1Norm A := Finset.sum_le_sum fun i _ ↦ rowL1Norm_le_maxRowL1Norm A i
    _ = (Fintype.card m : ℝ) * maxRowL1Norm A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Dimension comparison bound $\|A\|_\infty \le |n| \|A\|_1$ for $A \in \alpha^{m \times n}$. -/
theorem maxRowL1Norm_le_card_mul_maxColL1Norm (A : Matrix m n α) :
    maxRowL1Norm A ≤ (Fintype.card n : ℝ) * maxColL1Norm A := by
  simpa only [maxColL1Norm_transpose, maxRowL1Norm_transpose] using
    maxColL1Norm_le_card_mul_maxRowL1Norm Aᵀ

end MaxColL1NormSeminormed

section MaxColL1NormNormed

variable {m n α : Type*} [Fintype m] [Fintype n] [NormedAddCommGroup α]

/-- Over a normed additive group, `Matrix.maxColL1Norm` vanishes iff the matrix is zero. -/
@[simp, grind =]
theorem maxColL1Norm_eq_zero_iff {A : Matrix m n α} : maxColL1Norm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ext fun i j ↦ norm_eq_zero.mp ?_, fun h ↦ h ▸ maxColL1Norm_zero⟩
  exact le_antisymm ((norm_apply_le_maxColL1Norm A i j).trans_eq h) (norm_nonneg _)

end MaxColL1NormNormed

section MaxColL1NormOne

variable {n α : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup α] [One α]
  [NormOneClass α]

/-- The $1$-norm of the identity matrix is at most `1` (including when the index type is empty). -/
theorem maxColL1Norm_one_le : maxColL1Norm (1 : Matrix n n α) ≤ 1 := by
  rw [← _root_.Matrix.diagonal_one, maxColL1Norm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le

end MaxColL1NormOne

section MaxColL1NormNonUnitalRing

variable {l m n α : Type*} [Fintype l] [Fintype m] [Fintype n] [NonUnitalSeminormedRing α]

/-- Induced $\ell^1 \to \ell^1$ matrix-vector bound
`vecNormL1 (A *ᵥ v) ≤ maxColL1Norm A * vecNormL1 v` over any non-unital seminormed ring. -/
theorem vecNormL1_mulVec_le_maxColL1Norm (A : Matrix m n α) (v : n → α) :
    vecNormL1 (A *ᵥ v) ≤ maxColL1Norm A * vecNormL1 v := by
  calc vecNormL1 (A *ᵥ v) = ∑ i : m, ‖∑ j : n, A i j * v j‖ := by
        simp only [vecNormL1_def, mulVec, dotProduct]
    _ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖v j‖ := Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    _ = ∑ j : n, colL1Norm A j * ‖v j‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
    _ ≤ ∑ j : n, maxColL1Norm A * ‖v j‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (colL1Norm_le_maxColL1Norm A j) (norm_nonneg _)
    _ = maxColL1Norm A * vecNormL1 v := by rw [← Finset.mul_sum, vecNormL1_def]

end MaxColL1NormNonUnitalRing

section MaxColL1NormRing

variable {m n α : Type*} [Fintype m] [Fintype n] [SeminormedRing α] [NormOneClass α]

/-- Matrix-power $1$-norm bound $\|A^k\|_1 \le \|A\|_1^k$ for every $k \in \mathbb{N}$. -/
theorem maxColL1Norm_pow_le [DecidableEq n] (A : Matrix n n α) (k : ℕ) :
    maxColL1Norm (A ^ k) ≤ maxColL1Norm A ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using maxColL1Norm_one_le (n := n) (α := α)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (maxColL1Norm_mul_le (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (maxColL1Norm_nonneg A))

/-- Exact attainment of `Matrix.maxColL1Norm` as the induced $\ell^1$ operator norm on unit
standard basis vectors `Pi.single j₀ 1` when `n` is nonempty. -/
theorem exists_unit_vecNormL1_mulVec_eq_maxColL1Norm [Nonempty n] (A : Matrix m n α) :
    ∃ v : n → α, vecNormL1 v = 1 ∧ vecNormL1 (A *ᵥ v) = maxColL1Norm A := by
  classical
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset n) Finset.univ_nonempty
    fun j : n ↦ (⟨colL1Norm A j, colL1Norm_nonneg A j⟩ : ℝ≥0)
  refine ⟨Pi.single j₀ (1 : α), by simp, ?_⟩
  have hcol : maxColL1Norm A = colL1Norm A j₀ := by
    rw [maxColL1Norm_def]
    exact congrArg NNReal.toReal hj₀
  have hmul : A *ᵥ Pi.single j₀ (1 : α) = fun i ↦ A i j₀ := by
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hmul, hcol, colL1Norm_def, vecNormL1_def]

end MaxColL1NormRing

/-! ### Scoped `PaperLib.Matrix.Norms.L1Operator` instances -/

section L1OpInstances

noncomputable section

/-- `_root_.Matrix.transpose` is uniformly inducing between product matrix uniformities. -/
theorem isUniformInducing_transpose {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] :
    @IsUniformInducing (Matrix m n α) (Matrix n m α) (_root_.Matrix.instUniformSpace m n α)
      (_root_.Matrix.linftyOpSeminormedAddCommGroup (m := n) (n := m) (α := α)).toUniformSpace
      _root_.Matrix.transpose := by
  refine ⟨?_⟩
  change Filter.comap (Prod.map _root_.Matrix.transpose _root_.Matrix.transpose)
      (𝓤 (Matrix n m α)) = 𝓤 (Matrix m n α)
  rw [_root_.Matrix.uniformity, _root_.Matrix.uniformity, Filter.comap_iInf, iInf_comm]
  refine iInf_congr fun i ↦ ?_
  rw [Filter.comap_iInf]
  refine iInf_congr fun j ↦ ?_
  rw [Filter.comap_comap]
  rfl

/-- Seminormed additive commutative group instance for the matrix $1$-norm `Matrix.maxColL1Norm`,
with uniformity and topology definitionally equal to `_root_.Matrix.instUniformSpace` and
`_root_.Matrix.instTopologicalSpace`. -/
@[expose, instance_reducible, local instance]
protected def l1OpSeminormedAddCommGroup {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : SeminormedAddCommGroup (Matrix m n α) :=
  { _root_.Matrix.addCommGroup with
    toPseudoMetricSpace :=
      @IsUniformInducing.comapPseudoMetricSpace (Matrix m n α) (Matrix n m α)
        (_root_.Matrix.instUniformSpace m n α)
        (_root_.Matrix.linftyOpSeminormedAddCommGroup
          (m := n) (n := m) (α := α)).toPseudoMetricSpace
        _root_.Matrix.transpose isUniformInducing_transpose
    norm := maxColL1Norm
    dist_eq := fun A B ↦ by
      let mLinf := _root_.Matrix.linftyOpSeminormedAddCommGroup (m := n) (n := m) (α := α)
      change @dist _ mLinf.toPseudoMetricSpace.toDist Aᵀ Bᵀ = maxColL1Norm (-A + B)
      rw [mLinf.dist_eq]
      change @Norm.norm _ mLinf.toNorm (-Aᵀ + Bᵀ) = maxColL1Norm (-A + B)
      rw [← transpose_neg, ← transpose_add]
      exact (maxRowL1Norm_eq_linfty_opNorm (-A + B)ᵀ).symm }

/-- The uniform space underlying `PaperLib.Matrix.l1OpSeminormedAddCommGroup`. -/
protected abbrev l1OpUniformSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : UniformSpace (Matrix m n α) :=
  (PaperLib.Matrix.l1OpSeminormedAddCommGroup
    (m := m) (n := n) (α := α)).toPseudoMetricSpace.toUniformSpace

/-- The uniform structure of the matrix $1$-norm is definitionally equal to
`_root_.Matrix.instUniformSpace`. -/
theorem l1OpUniformSpace_eq (m n : Type*) [Fintype m] [Fintype n] (α : Type*)
    [SeminormedAddCommGroup α] :
    PaperLib.Matrix.l1OpUniformSpace m n α = _root_.Matrix.instUniformSpace m n α :=
  rfl

/-- The topological space underlying `PaperLib.Matrix.l1OpSeminormedAddCommGroup`. -/
protected abbrev l1OpTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (PaperLib.Matrix.l1OpUniformSpace m n α).toTopologicalSpace

/-- The topology of the matrix $1$-norm is definitionally equal to
`_root_.Matrix.instTopologicalSpace`. -/
theorem l1OpTopologicalSpace_eq (m n : Type*) [Fintype m] [Fintype n] (α : Type*)
    [SeminormedAddCommGroup α] :
    PaperLib.Matrix.l1OpTopologicalSpace m n α =
      (inferInstance : TopologicalSpace (Matrix m n α)) :=
  rfl

/-- Normed additive commutative group instance for the matrix $1$-norm. -/
@[expose, instance_reducible, local instance]
protected def l1OpNormedAddCommGroup {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] : NormedAddCommGroup (Matrix m n α) :=
  { PaperLib.Matrix.l1OpSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {A B} h ↦ by
      rw [dist_eq_norm] at h
      exact sub_eq_zero.mp (maxColL1Norm_eq_zero_iff.mp h) }

/-- Bounded scalar multiplication for the matrix $1$-norm. -/
@[local instance]
protected theorem l1OpIsBoundedSMul {R m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α] [IsBoundedSMul R α] :
    IsBoundedSMul R (Matrix m n α) :=
  .of_norm_smul_le fun r A ↦ by
    change maxColL1Norm (r • A) ≤ ‖r‖ * maxColL1Norm A
    refine (maxColL1Norm_le_iff _).mpr ⟨mul_nonneg (norm_nonneg r) (maxColL1Norm_nonneg A),
      fun j ↦ ?_⟩
    calc colL1Norm (r • A) j = ∑ i : m, ‖r • A i j‖ := colL1Norm_def (r • A) j
      _ ≤ ∑ i : m, ‖r‖ * ‖A i j‖ := Finset.sum_le_sum fun i _ ↦ norm_smul_le r (A i j)
      _ = ‖r‖ * colL1Norm A j := by rw [← Finset.mul_sum, colL1Norm_def]
      _ ≤ ‖r‖ * maxColL1Norm A :=
          mul_le_mul_of_nonneg_left (colL1Norm_le_maxColL1Norm A j) (norm_nonneg r)

/-- Strict homogeneity of scalar multiplication for the matrix $1$-norm. -/
@[local instance]
protected theorem l1OpNormSMulClass {R m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedRing R] [SeminormedAddCommGroup α] [Module R α] [NormSMulClass R α] :
    NormSMulClass R (Matrix m n α) :=
  ⟨fun r A ↦ maxColL1Norm_smul r A⟩

/-- Normed space instance for the matrix $1$-norm. -/
@[expose, instance_reducible, local instance]
protected def l1OpNormedSpace {R m n α : Type*} [Fintype m] [Fintype n] [NormedField R]
    [SeminormedAddCommGroup α] [NormedSpace R α] : NormedSpace R (Matrix m n α) :=
  ⟨fun r A ↦ (maxColL1Norm_smul r A).le⟩

/-- Non-unital seminormed ring instance for square matrices under the $1$-norm. -/
@[expose, instance_reducible, local instance]
protected def l1OpNonUnitalSemiNormedRing {n α : Type*} [Fintype n]
    [NonUnitalSeminormedRing α] : NonUnitalSeminormedRing (Matrix n n α) :=
  { PaperLib.Matrix.l1OpSeminormedAddCommGroup, _root_.Matrix.instNonUnitalRing with
    norm_mul_le := fun A B ↦ by
      refine (maxColL1Norm_le_iff _).mpr
        ⟨mul_nonneg (maxColL1Norm_nonneg A) (maxColL1Norm_nonneg B), fun k ↦ ?_⟩
      calc colL1Norm (A * B) k = ∑ i : n, ‖∑ j : n, A i j * B j k‖ := by
            simp only [colL1Norm_def, _root_.Matrix.mul_apply]
        _ ≤ ∑ i : n, ∑ j : n, ‖A i j‖ * ‖B j k‖ := Finset.sum_le_sum fun i _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
        _ = ∑ j : n, colL1Norm A j * ‖B j k‖ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
        _ ≤ ∑ j : n, maxColL1Norm A * ‖B j k‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (colL1Norm_le_maxColL1Norm A j) (norm_nonneg _)
        _ = maxColL1Norm A * colL1Norm B k := by rw [← Finset.mul_sum, colL1Norm_def]
        _ ≤ maxColL1Norm A * maxColL1Norm B :=
            mul_le_mul_of_nonneg_left (colL1Norm_le_maxColL1Norm B k) (maxColL1Norm_nonneg A) }

/-- `NormOneClass` instance for nonempty square matrices under the $1$-norm. -/
@[local instance]
protected theorem l1OpNormOneClass {n α : Type*} [Fintype n] [SeminormedRing α]
    [NormOneClass α] [DecidableEq n] [Nonempty n] : NormOneClass (Matrix n n α) :=
  ⟨maxColL1Norm_one⟩

/-- Seminormed ring instance for square matrices under the $1$-norm. -/
@[expose, instance_reducible, local instance]
protected def l1OpSemiNormedRing {n α : Type*} [Fintype n] [SeminormedRing α]
    [DecidableEq n] : SeminormedRing (Matrix n n α) :=
  { PaperLib.Matrix.l1OpNonUnitalSemiNormedRing, _root_.Matrix.instRing with }

/-- Non-unital normed ring instance for square matrices under the $1$-norm. -/
@[expose, instance_reducible, local instance]
protected def l1OpNonUnitalNormedRing {n α : Type*} [Fintype n] [NonUnitalNormedRing α] :
    NonUnitalNormedRing (Matrix n n α) :=
  { PaperLib.Matrix.l1OpNonUnitalSemiNormedRing with
    eq_of_dist_eq_zero := eq_of_dist_eq_zero }

/-- Normed ring instance for square matrices under the $1$-norm. -/
@[expose, instance_reducible, local instance]
protected def l1OpNormedRing {n α : Type*} [Fintype n] [NormedRing α] [DecidableEq n] :
    NormedRing (Matrix n n α) :=
  { PaperLib.Matrix.l1OpSemiNormedRing with
    eq_of_dist_eq_zero := eq_of_dist_eq_zero }

/-- Normed algebra instance for square matrices under the $1$-norm. -/
@[expose, instance_reducible, local instance]
protected def l1OpNormedAlgebra {R n α : Type*} [Fintype n] [NormedField R]
    [SeminormedRing α] [NormedAlgebra R α] [DecidableEq n] :
    NormedAlgebra R (Matrix n n α) :=
  { PaperLib.Matrix.l1OpNormedSpace, _root_.Matrix.instAlgebra with }

/-- Finite matrices over a complete normed additive group are complete for the $1$-norm
uniformity. -/
protected theorem l1OpCompleteSpace {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] [CompleteSpace α] :
    @CompleteSpace (Matrix m n α)
      (PaperLib.Matrix.l1OpNormedAddCommGroup (m := m) (n := n) (α := α)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Matrix m n α))

end

namespace Norms.L1Operator

attribute [scoped instance]
  PaperLib.Matrix.l1OpSeminormedAddCommGroup
  PaperLib.Matrix.l1OpNormedAddCommGroup
  PaperLib.Matrix.l1OpIsBoundedSMul
  PaperLib.Matrix.l1OpNormSMulClass
  PaperLib.Matrix.l1OpNormedSpace
  PaperLib.Matrix.l1OpNonUnitalSemiNormedRing
  PaperLib.Matrix.l1OpNormOneClass
  PaperLib.Matrix.l1OpSemiNormedRing
  PaperLib.Matrix.l1OpNonUnitalNormedRing
  PaperLib.Matrix.l1OpNormedRing
  PaperLib.Matrix.l1OpNormedAlgebra
  PaperLib.Matrix.l1OpCompleteSpace

end Norms.L1Operator

end L1OpInstances

section L1OperatorNormAPI

open scoped PaperLib.Matrix.Norms.L1Operator

variable {l m n α : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- Under `open scoped PaperLib.Matrix.Norms.L1Operator`, `‖A‖` is definitionally
`A.maxColL1Norm`. -/
theorem l1_opNorm_def [SeminormedAddCommGroup α] (A : Matrix m n α) :
    ‖A‖ = A.maxColL1Norm :=
  rfl

/-- Under `open scoped PaperLib.Matrix.Norms.L1Operator`, `‖A‖₊` is the column-sum supremum in
`ℝ≥0`. -/
theorem l1_opNNNorm_def [SeminormedAddCommGroup α] (A : Matrix m n α) :
    ‖A‖₊ = (Finset.univ : Finset n).sup fun j : n ↦ ∑ i : m, ‖A i j‖₊ := by
  ext
  rw [coe_nnNorm, l1_opNorm_def, maxColL1Norm_def]
  congr 1
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  ext
  simp [colL1Norm_def, NNReal.coe_sum]

/-- Identity $1$-norm bound `‖(1 : Matrix n n α)‖ ≤ 1` under
`open scoped PaperLib.Matrix.Norms.L1Operator` (including empty index types). -/
theorem l1_opNorm_one_le [DecidableEq n] [SeminormedAddCommGroup α] [One α] [NormOneClass α] :
    ‖(1 : Matrix n n α)‖ ≤ 1 :=
  maxColL1Norm_one_le

/-- Diagonal matrix $1$-norm under `open scoped PaperLib.Matrix.Norms.L1Operator`. -/
@[simp]
theorem l1_opNorm_diagonal [DecidableEq n] [SeminormedAddCommGroup α] (v : n → α) :
    ‖diagonal v‖ = ‖v‖ :=
  maxColL1Norm_diagonal v

/-- Column-replicated matrix $1$-norm under `open scoped PaperLib.Matrix.Norms.L1Operator`. -/
@[simp]
theorem l1_opNorm_replicateCol {ι : Type*} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup α]
    (v : m → α) : ‖replicateCol ι v‖ = vecNormL1 v :=
  maxColL1Norm_replicateCol v

/-- Row-replicated matrix $1$-norm under `open scoped PaperLib.Matrix.Norms.L1Operator`. -/
@[simp]
theorem l1_opNorm_replicateRow {ι : Type*} [Unique ι] [SeminormedAddCommGroup α] (v : n → α) :
    ‖replicateRow ι v‖ = ‖v‖ :=
  maxColL1Norm_replicateRow v

/-- Submultiplicativity of `‖·‖` under `open scoped PaperLib.Matrix.Norms.L1Operator`. -/
theorem l1_opNorm_mul [NonUnitalSeminormedRing α] (A : Matrix l m α) (B : Matrix m n α) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  change maxColL1Norm (A * B) ≤ maxColL1Norm A * maxColL1Norm B
  refine (maxColL1Norm_le_iff _).mpr
    ⟨mul_nonneg (maxColL1Norm_nonneg A) (maxColL1Norm_nonneg B), fun k ↦ ?_⟩
  calc colL1Norm (A * B) k = ∑ i : l, ‖∑ j : m, A i j * B j k‖ := by
        simp only [colL1Norm_def, _root_.Matrix.mul_apply]
    _ ≤ ∑ i : l, ∑ j : m, ‖A i j‖ * ‖B j k‖ := Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
    _ = ∑ j : m, colL1Norm A j * ‖B j k‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [colL1Norm_def, Finset.sum_mul]
    _ ≤ ∑ j : m, maxColL1Norm A * ‖B j k‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (colL1Norm_le_maxColL1Norm A j) (norm_nonneg _)
    _ = maxColL1Norm A * colL1Norm B k := by rw [← Finset.mul_sum, colL1Norm_def]
    _ ≤ maxColL1Norm A * maxColL1Norm B :=
        mul_le_mul_of_nonneg_left (colL1Norm_le_maxColL1Norm B k) (maxColL1Norm_nonneg A)

/-- Power bound `‖A ^ k‖ ≤ ‖A‖ ^ k` under `open scoped PaperLib.Matrix.Norms.L1Operator`
(including empty index types). -/
theorem l1_opNorm_pow_le [DecidableEq n] [SeminormedRing α] [NormOneClass α] (A : Matrix n n α)
    (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k :=
  maxColL1Norm_pow_le A k

/-- Vector action bound under `open scoped PaperLib.Matrix.Norms.L1Operator`. -/
theorem l1_opNorm_mulVec [NonUnitalSeminormedRing α] (A : Matrix m n α) (v : n → α) :
    vecNormL1 (A *ᵥ v) ≤ ‖A‖ * vecNormL1 v :=
  vecNormL1_mulVec_le_maxColL1Norm A v

end L1OperatorNormAPI

section L1OpExpLog

open scoped PaperLib.Matrix.Norms.L1Operator

variable {n α : Type*} [Fintype n] [DecidableEq n]

private lemma norm_exp_rat_term_le [NormedRing α] [NormOneClass α] [NormedAlgebra ℚ α]
    (A : Matrix n n α) (k : ℕ) :
    ‖((k.factorial : ℚ)⁻¹) • (A ^ k)‖ ≤ ‖A‖ ^ k / k.factorial := by
  rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (maxColL1Norm_pow_le A k) (Nat.cast_nonneg _)

/-- Matrix exponential $1$-norm bound `‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖` under
`open scoped PaperLib.Matrix.Norms.L1Operator`. -/
theorem l1_opNorm_exp_le [NormedRing α] [NormOneClass α] [NormedAlgebra ℚ α] [CompleteSpace α]
    (A : Matrix n n α) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (A ^ k)) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A
  have hnorm_sum : Summable fun k : ℕ ↦ ‖((k.factorial : ℚ)⁻¹) • (A ^ k)‖ :=
    (Real.summable_pow_div_factorial ‖A‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_exp_rat_term_le A)
  calc ‖NormedSpace.exp A‖ ≤ ∑' k : ℕ, ‖((k.factorial : ℚ)⁻¹) • (A ^ k)‖ := by
        rw [← hsum.tsum_eq]
        exact norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ‖A‖ ^ k / k.factorial :=
        Summable.tsum_le_tsum (norm_exp_rat_term_le A) hnorm_sum
          (Real.summable_pow_div_factorial ‖A‖)
    _ = Real.exp ‖A‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Commuting matrices satisfy `NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B`
under `open scoped PaperLib.Matrix.Norms.L1Operator`, directly exercising
`PaperLib.Matrix.l1OpNormedRing`, `PaperLib.Matrix.l1OpNormedAlgebra`, and
`PaperLib.Matrix.l1OpCompleteSpace`. -/
theorem l1_opNorm_exp_add_of_commute [NormedRing α] [NormedAlgebra ℚ α] [CompleteSpace α]
    {A B : Matrix n n α} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute h

private lemma norm_log_rat_term_succ_le [NormedRing α] [NormOneClass α] [NormedAlgebra ℚ α]
    (A : Matrix n n α) (k : ℕ) :
    ‖((-1 : ℚ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℚ)) • (A - 1) ^ (k + 1)‖ ≤
      ‖A - 1‖ ^ (k + 1) := by
  rw [norm_smul, div_eq_mul_inv, norm_mul, norm_inv, ← Rat.norm_cast_real, ← Rat.norm_cast_real,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_natCast]
  have hle : (((k + 1 : ℕ) : ℝ)⁻¹) * ‖(A - 1) ^ (k + 1)‖ ≤ 1 * ‖A - 1‖ ^ (k + 1) :=
    mul_le_mul (inv_le_one_of_one_le₀ (by norm_cast; omega))
      (maxColL1Norm_pow_le (A - 1) (k + 1)) (norm_nonneg _) zero_le_one
  simpa only [one_mul] using hle

/-- When `‖A - 1‖ < 1` in the matrix $1$-norm, the termwise norms of the `NormedSpace.log`
power series are summable under `open scoped PaperLib.Matrix.Norms.L1Operator`. -/
theorem summable_l1_opNorm_log_term [NormedRing α] [NormOneClass α] [NormedAlgebra ℚ α]
    {A : Matrix n n α} (hA : ‖A - 1‖ < 1) :
    Summable fun k : ℕ ↦ ‖((-1 : ℚ) ^ (k + 1) / k) • (A - 1) ^ k‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg _) hA).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rcases k with _ | k
  · simp
  · exact norm_log_rat_term_succ_le A k

/-- When `‖A - 1‖ < 1` in the matrix $1$-norm, the `NormedSpace.log` power series converges
absolutely and sums to `NormedSpace.log A` under
`open scoped PaperLib.Matrix.Norms.L1Operator`. -/
theorem hasSum_log_of_l1_opNorm_sub_one_lt_one [NormedRing α] [NormOneClass α]
    [NormedAlgebra ℚ α] [CompleteSpace α] {A : Matrix n n α} (hA : ‖A - 1‖ < 1) :
    HasSum (fun k : ℕ ↦ ((-1 : ℚ) ^ (k + 1) / k) • (A - 1) ^ k) (NormedSpace.log A) := by
  have hsum : Summable fun k : ℕ ↦ ((-1 : ℚ) ^ (k + 1) / k) • (A - 1) ^ k :=
    (summable_l1_opNorm_log_term hA).of_norm
  rw [NormedSpace.log_eq_tsum ℚ]
  exact hsum.hasSum

/-- Matrix $1$-norm bound `‖NormedSpace.log A‖ ≤ ‖A - 1‖ / (1 - ‖A - 1‖)` when `‖A - 1‖ < 1`
under `open scoped PaperLib.Matrix.Norms.L1Operator`. -/
theorem l1_opNorm_log_le [NormedRing α] [NormOneClass α] [NormedAlgebra ℚ α] [CompleteSpace α]
    {A : Matrix n n α} (hA : ‖A - 1‖ < 1) :
    ‖NormedSpace.log A‖ ≤ ‖A - 1‖ / (1 - ‖A - 1‖) := by
  have hhas := hasSum_log_of_l1_opNorm_sub_one_lt_one hA
  have hnorm_sum := summable_l1_opNorm_log_term hA
  have hgeom : Summable fun k : ℕ ↦ ‖A - 1‖ ^ (k + 1) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hA).comp_injective Nat.succ_injective
  calc ‖NormedSpace.log A‖ ≤ ∑' k : ℕ, ‖((-1 : ℚ) ^ (k + 1) / k) • (A - 1) ^ k‖ := by
        rw [← hhas.tsum_eq]
        exact norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' k : ℕ, ‖((-1 : ℚ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℚ)) • (A - 1) ^ (k + 1)‖ := by
        rw [hnorm_sum.tsum_eq_zero_add]
        simp
    _ ≤ ∑' k : ℕ, ‖A - 1‖ ^ (k + 1) :=
        Summable.tsum_le_tsum (norm_log_rat_term_succ_le A)
          (hnorm_sum.comp_injective Nat.succ_injective) hgeom
    _ = ‖A - 1‖ * ∑' k : ℕ, ‖A - 1‖ ^ k := by
        simp_rw [pow_succ', tsum_mul_left]
    _ = ‖A - 1‖ / (1 - ‖A - 1‖) := by
        rw [tsum_geometric_of_lt_one (norm_nonneg _) hA, div_eq_mul_inv]

end L1OpExpLog

/-! ### Concrete `Fin 2` separation and attainment witnesses -/

section Witnesses

/-- Concrete $2 \times 2$ real matrix `[[1, -2], [3, 4]]` with `maxColL1Norm = 6` and
`maxRowL1Norm = 7`. -/
def oneNormSepWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => -2
    | 1, 0 => 3
    | 1, 1 => 4

/-- Definitional expansion of `PaperLib.Matrix.oneNormSepWitness`. -/
theorem oneNormSepWitness_def :
    oneNormSepWitness = _root_.Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (1 : ℝ) | 0, 1 => -2 | 1, 0 => 3 | 1, 1 => 4 := by rfl

@[simp, grind =]
theorem oneNormSepWitness_apply (i j : Fin 2) :
    oneNormSepWitness i j = match i, j with
      | 0, 0 => 1 | 0, 1 => -2 | 1, 0 => 3 | 1, 1 => 4 := by rfl

/-- Unit $\ell^1$ coordinate vector `[0, 1]` attaining the matrix $1$-norm of
`PaperLib.Matrix.oneNormSepWitness`. -/
def oneNormAttainVec : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1

/-- Definitional expansion of `PaperLib.Matrix.oneNormAttainVec`. -/
theorem oneNormAttainVec_def :
    oneNormAttainVec = fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 1 := by rfl

@[simp, grind =]
theorem oneNormAttainVec_apply (j : Fin 2) :
    oneNormAttainVec j = if j = 0 then 0 else 1 := by rfl

/-- Exact evaluation and strict separation of the $1$-norm and $\infty$-norm on
`PaperLib.Matrix.oneNormSepWitness`. -/
theorem exists_maxColL1Norm_ne_maxRowL1Norm :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.maxColL1Norm ≠ A.maxRowL1Norm := by
  refine ⟨oneNormSepWitness, ?_⟩
  have hcol0 : colL1Norm oneNormSepWitness 0 = 4 := by
    simp [colL1Norm_def, Fin.sum_univ_two]; norm_num
  have hcol1 : colL1Norm oneNormSepWitness 1 = 6 := by
    simp [colL1Norm_def, Fin.sum_univ_two]; norm_num
  have hrow0 : rowL1Norm oneNormSepWitness 0 = 3 := by
    simp [rowL1Norm_def, Fin.sum_univ_two]; norm_num
  have hrow1 : rowL1Norm oneNormSepWitness 1 = 7 := by
    simp [rowL1Norm_def, Fin.sum_univ_two]; norm_num
  have hmaxC : maxColL1Norm oneNormSepWitness = 6 := by
    refine le_antisymm ((maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ ?_⟩)
      (hcol1 ▸ colL1Norm_le_maxColL1Norm _ 1)
    fin_cases j <;> dsimp <;> linarith
  have hmaxR : maxRowL1Norm oneNormSepWitness = 7 := by
    refine le_antisymm ((maxRowL1Norm_le_iff _).mpr ⟨by norm_num, fun i ↦ ?_⟩)
      (hrow1 ▸ rowL1Norm_le_maxRowL1Norm _ 1)
    fin_cases i <;> dsimp <;> linarith
  rw [hmaxC, hmaxR]
  norm_num

/-- Strict separation between the scoped `PaperLib.Matrix.Norms.L1Operator` norm and Mathlib's
scoped `_root_.Matrix.Norms.Operator` ($\ell^\infty$ operator) norm on `Fin 2`. -/
theorem exists_l1_opNorm_ne_linfty_opNorm :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (open scoped PaperLib.Matrix.Norms.L1Operator in ‖A‖) ≠
        (open scoped _root_.Matrix.Norms.Operator in ‖A‖) := by
  obtain ⟨A, hA⟩ := exists_maxColL1Norm_ne_maxRowL1Norm
  refine ⟨A, ?_⟩
  rw [l1_opNorm_def, ← maxRowL1Norm_eq_linfty_opNorm]
  exact hA

/-- Concrete `Fin 2` attainment witness: `oneNormAttainVec` has unit $\ell^1$ norm and
`oneNormSepWitness *ᵥ oneNormAttainVec` attains `oneNormSepWitness.maxColL1Norm = 6`. -/
theorem oneNormSepWitness_attainment :
    vecNormL1 oneNormAttainVec = 1 ∧
      vecNormL1 (oneNormSepWitness *ᵥ oneNormAttainVec) = oneNormSepWitness.maxColL1Norm ∧
      oneNormSepWitness.maxColL1Norm = 6 := by
  have hcol0 : colL1Norm oneNormSepWitness 0 = 4 := by
    simp [colL1Norm_def, Fin.sum_univ_two]; norm_num
  have hcol1 : colL1Norm oneNormSepWitness 1 = 6 := by
    simp [colL1Norm_def, Fin.sum_univ_two]; norm_num
  have hmaxC : maxColL1Norm oneNormSepWitness = 6 := by
    refine le_antisymm ((maxColL1Norm_le_iff _).mpr ⟨by norm_num, fun j ↦ ?_⟩)
      (hcol1 ▸ colL1Norm_le_maxColL1Norm _ 1)
    fin_cases j <;> dsimp <;> linarith
  have hv : vecNormL1 oneNormAttainVec = 1 := by
    simp [vecNormL1_def, Fin.sum_univ_two]
  have hAv : vecNormL1 (oneNormSepWitness *ᵥ oneNormAttainVec) = 6 := by
    simp [vecNormL1_def, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hv, hAv.trans hmaxC.symm, hmaxC⟩

end Witnesses

end PaperLib.Matrix
