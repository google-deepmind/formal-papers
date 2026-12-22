module

public import PaperLib.Analysis.SequenceSpace.BKSpace

import Mathlib.Analysis.PSeries

/-!
# Bounded-Variation Sequence Spaces `bv_p`, `bv`, and `bv_0`

This module formalizes the backward-difference triangle $\Delta$, its summation inverse
$\Delta^{-1}$, the bounded-variation Banach BK-spaces $bv_p := (\ell_p)_\Delta$ ($1 \le p \le
\infty$), $bv := bv_1$, and $bv_0 := bv \cap c_0$, the forward-difference continuous linear
equivalence $bv_0 \simeq \ell_1$, the direct-sum decomposition $bv = bv_0 \oplus \mathbb{K} e$,
strict inclusion chains and $\ell_\infty$ incomparability for $1 < p < \infty$, the step-sequence
Schauder basis of $bv_p$ ($1 \le p < \infty$), non-separability and absence of metric/Schauder
bases on $bv_\infty$, and the $\beta$-duals $cs^\beta = bv$ and $bv^\beta = cs$.

## Main declarations

* **Backward-difference and summation triangles**: `SequenceSpace.bvBackDiffMatrix`,
  `SequenceSpace.bvBackDiffMatrix_eq_neg_one_pow`,
  `SequenceSpace.isLowerTriangularMatrix_bvBackDiffMatrix`,
  `SequenceSpace.isTriangleMatrix_bvBackDiffMatrix`,
  `SequenceSpace.matrixTransform_bvBackDiffMatrix_zero`,
  `SequenceSpace.matrixTransform_bvBackDiffMatrix_succ`, `SequenceSpace.sumTriangleMatrix`,
  `SequenceSpace.isTriangleMatrix_sumTriangleMatrix`,
  `SequenceSpace.matrixTransform_sumTriangleMatrix_apply`,
  `SequenceSpace.triMatrixInv_bvBackDiffMatrix_eq_sumTriangleMatrix`.
* **Bounded-variation sequence predicates and BK-spaces**: `SequenceSpace.MemBVpSeq`,
  `SequenceSpace.MemBvSeq`, `SequenceSpace.bvSeqNorm`, `SequenceSpace.MemBv0Seq`,
  `SequenceSpace.BVSeq`, `SequenceSpace.bvToSeqLM`, `SequenceSpace.range_bvToSeqLM`,
  `SequenceSpace.isBKSpace_bvSeq`, `SequenceSpace.bvSeqLinearIsometryEquiv`,
  `SequenceSpace.norm_bvSeq_one_eq_bvSeqNorm`, `SequenceSpace.bvConstOne`,
  `SequenceSpace.bvLimCLM`, `SequenceSpace.bv0Submodule`, `SequenceSpace.isClosed_bv0Submodule`,
  `SequenceSpace.bv0ToSeqLM`, `SequenceSpace.range_bv0ToSeqLM`,
  `SequenceSpace.isBKSpace_bv0Submodule`, `SequenceSpace.bv0ForwardDiffEquiv`,
  `SequenceSpace.norm_bv0ForwardDiffEquiv_le`,
  `SequenceSpace.norm_bv0Submodule_le_two_mul_norm_bv0ForwardDiffEquiv`,
  `SequenceSpace.isCompl_bv0Submodule_span_bvConstOne`,
  `SequenceSpace.bv0Submodule_sup_span_bvConstOne`, `SequenceSpace.l1_ssubset_bv0`,
  `SequenceSpace.bv0_ssubset_bv`, `SequenceSpace.bv_ssubset_c`.
* **Inclusions and $\ell_\infty$ incomparability for $bv_p$**: `SequenceSpace.lp_ssubset_bvp`,
  `SequenceSpace.bvp_ssubset_bvs`, `SequenceSpace.not_bvp_subset_lInfty`,
  `SequenceSpace.not_lInfty_subset_bvp`.
* **Schauder basis of $bv_p$ ($1 \le p < \infty$) and non-separability of $bv_\infty$**:
  `SequenceSpace.bvStepSeq`, `SequenceSpace.matrixTransform_sumTriangleMatrix_unitSeq`,
  `SequenceSpace.bvSchauderBasis`, `SequenceSpace.bvToSeqLM_bvSchauderBasis`,
  `SequenceSpace.bvSchauderBasis_coord_apply`, `SequenceSpace.hasSum_bvSchauderBasis`,
  `SequenceSpace.not_separableSpace_lp_infty`, `SequenceSpace.not_separableSpace_bvSeq_infty`,
  `SequenceSpace.IsMetricBasis.separableSpace`,
  `SequenceSpace.not_exists_isMetricBasis_bvSeq_infty`,
  `SequenceSpace.isEmpty_schauderBasis_bvSeq_infty`.
* **$\beta$-duals of $cs$ and $bv$**: `SequenceSpace.betaDual_cs_eq_bv`,
  `SequenceSpace.betaDual_bv_eq_cs`.

## References

* Murat Kirişci, *The sequence space bv and some applications*, arXiv:1403.1720 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Backward-difference triangle `Δ` and summation inverse `Δ⁻¹` -/

section BackDiffAndSumTriangle

variable {𝕜 : Type*}

/-- The backward-difference infinite matrix `Δ`, with `Δ_{n,n} = 1`, `Δ_{n,n-1} = -1` (`n ≥ 1`),
and `0` elsewhere. -/
def bvBackDiffMatrix [Zero 𝕜] [One 𝕜] [Neg 𝕜] : ℕ → ℕ → 𝕜 :=
  fun n k ↦ if k = n then 1 else if n = k + 1 then -1 else 0

theorem bvBackDiffMatrix_def [Zero 𝕜] [One 𝕜] [Neg 𝕜] :
    (bvBackDiffMatrix : ℕ → ℕ → 𝕜) = fun n k ↦ if k = n then 1 else if n = k + 1 then -1 else 0 :=
  (rfl)

@[simp, grind =]
theorem bvBackDiffMatrix_diag [Zero 𝕜] [One 𝕜] [Neg 𝕜] (n : ℕ) :
    (bvBackDiffMatrix : ℕ → ℕ → 𝕜) n n = 1 := by
  simp [bvBackDiffMatrix]

@[simp, grind =]
theorem bvBackDiffMatrix_subdiag [Zero 𝕜] [One 𝕜] [Neg 𝕜] (k : ℕ) :
    (bvBackDiffMatrix : ℕ → ℕ → 𝕜) (k + 1) k = -1 := by
  simp [bvBackDiffMatrix]

/-- Above the diagonal (`n < k`), `bvBackDiffMatrix n k = 0`. -/
theorem bvBackDiffMatrix_eq_zero_of_lt [Zero 𝕜] [One 𝕜] [Neg 𝕜] {n k : ℕ} (h : n < k) :
    (bvBackDiffMatrix : ℕ → ℕ → 𝕜) n k = 0 := by
  have h1 : k ≠ n := by omega
  have h2 : n ≠ k + 1 := by omega
  simp [bvBackDiffMatrix, h1, h2]

/-- Strictly below the subdiagonal (`k + 1 < n`), `bvBackDiffMatrix n k = 0`. -/
theorem bvBackDiffMatrix_eq_zero_of_gt [Zero 𝕜] [One 𝕜] [Neg 𝕜] {n k : ℕ} (h : k + 1 < n) :
    (bvBackDiffMatrix : ℕ → ℕ → 𝕜) n k = 0 := by
  have h1 : k ≠ n := by omega
  have h2 : n ≠ k + 1 := by omega
  simp [bvBackDiffMatrix, h1, h2]

/-- Over any ring `𝕜`, `bvBackDiffMatrix n k = (-1)^(n - k)` for `k ≤ n ≤ k + 1` and `0`
otherwise. -/
theorem bvBackDiffMatrix_eq_neg_one_pow [Ring 𝕜] (n k : ℕ) :
    (bvBackDiffMatrix : ℕ → ℕ → 𝕜) n k =
      if k ≤ n ∧ n ≤ k + 1 then (-1 : 𝕜) ^ (n - k) else 0 := by
  by_cases hkn : k = n
  · subst hkn
    simp
  · by_cases hsub : n = k + 1
    · subst hsub
      simp
    · have hfalse : ¬ (k ≤ n ∧ n ≤ k + 1) := by omega
      simp [bvBackDiffMatrix, hkn, hsub, hfalse]

/-- The backward-difference matrix `Δ` is lower-triangular. -/
theorem isLowerTriangularMatrix_bvBackDiffMatrix [Zero 𝕜] [One 𝕜] [Neg 𝕜] :
    IsLowerTriangularMatrix (bvBackDiffMatrix : ℕ → ℕ → 𝕜) :=
  (isLowerTriangularMatrix_def _).2 fun _ _ h ↦ bvBackDiffMatrix_eq_zero_of_lt h

/-- Over any nontrivial ring, the backward-difference matrix `Δ` is a triangle matrix. -/
theorem isTriangleMatrix_bvBackDiffMatrix [Ring 𝕜] [Nontrivial 𝕜] :
    IsTriangleMatrix (bvBackDiffMatrix : ℕ → ℕ → 𝕜) :=
  (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_bvBackDiffMatrix, fun n ↦ by simp⟩

@[simp 1100]
theorem matrixTransform_bvBackDiffMatrix_zero [Ring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (x : ℕ → 𝕜) :
    matrixTransform bvBackDiffMatrix x 0 = x 0 := by
  rw [isLowerTriangularMatrix_bvBackDiffMatrix.matrixTransform_apply]
  simp

@[simp 1100]
theorem matrixTransform_bvBackDiffMatrix_succ [Ring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform bvBackDiffMatrix x (n + 1) = x (n + 1) - x n := by
  rw [isLowerTriangularMatrix_bvBackDiffMatrix.matrixTransform_apply, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have h0 : ∑ k ∈ Finset.range n, bvBackDiffMatrix (n + 1) k * x k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hlt : k + 1 < n + 1 := Nat.add_lt_add_right (Finset.mem_range.1 hk) 1
      rw [bvBackDiffMatrix_eq_zero_of_gt hlt, zero_mul]
  rw [h0, zero_add, bvBackDiffMatrix_subdiag, bvBackDiffMatrix_diag, neg_one_mul, one_mul,
    neg_add_eq_sub]

/-- The summation infinite matrix `Σ = Δ⁻¹`, with `Σ_{n,k} = 1` for `k ≤ n` and `0` for `k > n`. -/
def sumTriangleMatrix [Zero 𝕜] [One 𝕜] : ℕ → ℕ → 𝕜 :=
  fun n k ↦ if k ≤ n then 1 else 0

theorem sumTriangleMatrix_def [Zero 𝕜] [One 𝕜] :
    (sumTriangleMatrix : ℕ → ℕ → 𝕜) = fun n k ↦ if k ≤ n then 1 else 0 := (rfl)

@[simp, grind =]
theorem sumTriangleMatrix_apply [Zero 𝕜] [One 𝕜] (n k : ℕ) :
    (sumTriangleMatrix : ℕ → ℕ → 𝕜) n k = if k ≤ n then 1 else 0 := (rfl)

/-- The summation matrix is lower-triangular. -/
theorem isLowerTriangularMatrix_sumTriangleMatrix [Zero 𝕜] [One 𝕜] :
    IsLowerTriangularMatrix (sumTriangleMatrix : ℕ → ℕ → 𝕜) :=
  (isLowerTriangularMatrix_def _).2 fun n k h ↦ by simp [not_le.2 h]

/-- Over any nontrivial semiring, `sumTriangleMatrix` is a triangle matrix. -/
theorem isTriangleMatrix_sumTriangleMatrix [Semiring 𝕜] [Nontrivial 𝕜] :
    IsTriangleMatrix (sumTriangleMatrix : ℕ → ℕ → 𝕜) :=
  (isTriangleMatrix_def _).2 ⟨isLowerTriangularMatrix_sumTriangleMatrix, fun n ↦ by simp⟩

@[simp 1100]
theorem matrixTransform_sumTriangleMatrix_apply [Semiring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform sumTriangleMatrix x n = ∑ k ∈ Finset.range (n + 1), x k := by
  rw [isLowerTriangularMatrix_sumTriangleMatrix.matrixTransform_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  simp [hkn]

/-- Triangular product `Δ * Σ = I` over any ring. -/
theorem triMatrixMul_bvBackDiffMatrix_sumTriangleMatrix [Ring 𝕜] :
    triMatrixMul (bvBackDiffMatrix : ℕ → ℕ → 𝕜) sumTriangleMatrix = idMatrix := by
  ext n k
  rw [triMatrixMul_apply, idMatrix_apply]
  cases n with
  | zero =>
    rw [Finset.sum_range_one, bvBackDiffMatrix_diag, one_mul, sumTriangleMatrix_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk' : 0 ≠ k := Ne.symm hk
      have hnot : ¬ k ≤ 0 := by omega
      simp [hk', hnot]
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : ∑ j ∈ Finset.range m,
        (bvBackDiffMatrix : ℕ → ℕ → 𝕜) (m + 1) j * sumTriangleMatrix j k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hlt : j + 1 < m + 1 := Nat.add_lt_add_right (Finset.mem_range.1 hj) 1
        rw [bvBackDiffMatrix_eq_zero_of_gt hlt, zero_mul]
    rw [h0, zero_add, bvBackDiffMatrix_subdiag, bvBackDiffMatrix_diag, neg_one_mul, one_mul,
      sumTriangleMatrix_apply, sumTriangleMatrix_apply]
    by_cases hkm : k ≤ m
    · have hkm1 : k ≤ m + 1 := Nat.le_succ_of_le hkm
      have hne : m + 1 ≠ k := by omega
      simp [hkm, hkm1, hne]
    · by_cases heq : m + 1 = k
      · subst heq; simp [hkm]
      · have hnot : ¬ k ≤ m + 1 := by omega
        simp [hkm, heq, hnot]

/-- Triangular product `Σ * Δ = I` over any ring. -/
theorem triMatrixMul_sumTriangleMatrix_bvBackDiffMatrix [Ring 𝕜] :
    triMatrixMul (sumTriangleMatrix : ℕ → ℕ → 𝕜) bvBackDiffMatrix = idMatrix := by
  ext n k
  rw [triMatrixMul_apply, idMatrix_apply]
  have hsum : ∑ j ∈ Finset.range (n + 1), sumTriangleMatrix n j * bvBackDiffMatrix j k =
      ∑ j ∈ Finset.range (n + 1), (bvBackDiffMatrix : ℕ → ℕ → 𝕜) j k :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      simp [hjn]
  rw [hsum]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hlt
    exact bvBackDiffMatrix_eq_zero_of_lt hjk
  · rw [ite_eq_left rfl, Finset.sum_range_succ, bvBackDiffMatrix_diag]
    have h0 : ∑ j ∈ Finset.range n, (bvBackDiffMatrix : ℕ → ℕ → 𝕜) j n = 0 :=
      Finset.sum_eq_zero fun j hj ↦ bvBackDiffMatrix_eq_zero_of_lt (Finset.mem_range.1 hj)
    rw [h0, zero_add]
  · rw [ite_eq_right hgt.ne']
    have hk1 : k + 2 ≤ n + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hk1)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, bvBackDiffMatrix_subdiag,
        bvBackDiffMatrix_diag]
      have h0 : ∑ j ∈ Finset.range k, (bvBackDiffMatrix : ℕ → ℕ → 𝕜) j k = 0 :=
        Finset.sum_eq_zero fun j hj ↦ bvBackDiffMatrix_eq_zero_of_lt (Finset.mem_range.1 hj)
      rw [h0, zero_add, add_neg_cancel]
    · intro j _ hj
      have hkj : k + 1 < j := by simp only [Finset.mem_range, not_lt] at hj; omega
      exact bvBackDiffMatrix_eq_zero_of_gt hkj

/-- Over any division ring, the unique triangular inverse of `bvBackDiffMatrix` is
`sumTriangleMatrix`. -/
theorem triMatrixInv_bvBackDiffMatrix_eq_sumTriangleMatrix [DivisionRing 𝕜] :
    triMatrixInv (bvBackDiffMatrix : ℕ → ℕ → 𝕜) = sumTriangleMatrix := by
  have hΔ : IsTriangleMatrix (bvBackDiffMatrix : ℕ → ℕ → 𝕜) := isTriangleMatrix_bvBackDiffMatrix
  have hInvL : IsLowerTriangularMatrix (triMatrixInv (bvBackDiffMatrix : ℕ → ℕ → 𝕜)) :=
    ((isTriangleMatrix_def _).1 hΔ.triMatrixInv_isTriangleMatrix).1
  calc triMatrixInv (bvBackDiffMatrix : ℕ → ℕ → 𝕜)
      = triMatrixMul (triMatrixInv bvBackDiffMatrix) idMatrix := hInvL.triMatrixMul_id_right.symm
    _ = triMatrixMul (triMatrixInv bvBackDiffMatrix)
          (triMatrixMul bvBackDiffMatrix sumTriangleMatrix) := by
        rw [triMatrixMul_bvBackDiffMatrix_sumTriangleMatrix]
    _ = triMatrixMul (triMatrixMul (triMatrixInv bvBackDiffMatrix) bvBackDiffMatrix)
          sumTriangleMatrix :=
        (triMatrixMul_assoc isLowerTriangularMatrix_bvBackDiffMatrix).symm
    _ = triMatrixMul idMatrix sumTriangleMatrix := by rw [hΔ.triMatrixMul_triMatrixInv_left]
    _ = sumTriangleMatrix := triMatrixMul_id_left _

/-- Applying `bvBackDiffMatrix` after `sumTriangleMatrix` recovers any sequence. -/
@[simp]
theorem matrixTransform_bvBackDiffMatrix_sumTriangleMatrix [Ring 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] (x : ℕ → 𝕜) :
    matrixTransform bvBackDiffMatrix (matrixTransform sumTriangleMatrix x) = x := by
  rw [isLowerTriangularMatrix_bvBackDiffMatrix.matrixTransform_comp
    isLowerTriangularMatrix_sumTriangleMatrix, triMatrixMul_bvBackDiffMatrix_sumTriangleMatrix,
    matrixTransform_idMatrix]

/-- Applying `sumTriangleMatrix` after `bvBackDiffMatrix` recovers any sequence. -/
@[simp]
theorem matrixTransform_sumTriangleMatrix_bvBackDiffMatrix [Ring 𝕜] [TopologicalSpace 𝕜]
    [T2Space 𝕜] (x : ℕ → 𝕜) :
    matrixTransform sumTriangleMatrix (matrixTransform bvBackDiffMatrix x) = x := by
  rw [isLowerTriangularMatrix_sumTriangleMatrix.matrixTransform_comp
    isLowerTriangularMatrix_bvBackDiffMatrix, triMatrixMul_sumTriangleMatrix_bvBackDiffMatrix,
    matrixTransform_idMatrix]

end BackDiffAndSumTriangle

/-! ### Section 2: Bounded-variation sequence predicates and BK-spaces `bv_p`, `bv`, `bv_0` -/

section BVPredicates

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Membership in `bv_p`: scalar sequences whose backward difference `Δ x` belongs to `ℓ^p`. -/
def MemBVpSeq (p : ℝ≥0∞) (x : ℕ → 𝕜) : Prop :=
  Memℓp (matrixTransform bvBackDiffMatrix x) p

theorem memBVpSeq_def (p : ℝ≥0∞) (x : ℕ → 𝕜) :
    MemBVpSeq p x ↔ Memℓp (matrixTransform bvBackDiffMatrix x) p := Iff.rfl

/-- `x ∈ bv_p` if and only if `x` lies in the `bvBackDiffMatrix` domain of `{y | Memℓp y p}`. -/
theorem memBVpSeq_iff_mem_matrixDomain (p : ℝ≥0∞) (x : ℕ → 𝕜) :
    MemBVpSeq p x ↔ x ∈ matrixDomain bvBackDiffMatrix {y : ℕ → 𝕜 | Memℓp y p} := by
  rw [memBVpSeq_def, mem_matrixDomain_iff]
  exact ⟨fun h ↦ ⟨isLowerTriangularMatrix_bvBackDiffMatrix.memCSSeq_mul x, h⟩, fun h ↦ h.2⟩

/-- Membership in `bv`: sequences of bounded variation (`∑' k, ‖x (k + 1) - x k‖ < ∞`). -/
def MemBvSeq (x : ℕ → 𝕜) : Prop :=
  Summable fun k ↦ ‖x (k + 1) - x k‖

theorem memBvSeq_def (x : ℕ → 𝕜) :
    MemBvSeq x ↔ Summable fun k ↦ ‖x (k + 1) - x k‖ := Iff.rfl

/-- `bv` coincides with `bv_1`. -/
theorem memBvSeq_iff_memBVpSeq_one (x : ℕ → 𝕜) :
    MemBvSeq x ↔ MemBVpSeq 1 x := by
  rw [memBvSeq_def, memBVpSeq_def, memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  rw [← summable_nat_add_iff (f := fun n ↦ ‖matrixTransform bvBackDiffMatrix x n‖) 1]
  exact summable_congr fun k ↦ by rw [matrixTransform_bvBackDiffMatrix_succ]

/-- `bv` coincides with the `bvBackDiffMatrix` domain of `ℓ_1`. -/
theorem memBvSeq_iff_mem_matrixDomain_l1 (x : ℕ → 𝕜) :
    MemBvSeq x ↔ x ∈ matrixDomain bvBackDiffMatrix {y : ℕ → 𝕜 | MemL1Seq y} := by
  rw [memBvSeq_iff_memBVpSeq_one, memBVpSeq_iff_mem_matrixDomain]
  have hset : {y : ℕ → 𝕜 | Memℓp y 1} = {y : ℕ → 𝕜 | MemL1Seq y} := by
    ext y
    simp [memL1Seq_def, memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  rw [hset]

/-- The bounded-variation norm `‖x‖_{bv} = ‖x 0‖ + ∑' k, ‖x (k + 1) - x k‖`. -/
noncomputable def bvSeqNorm (x : ℕ → 𝕜) : ℝ :=
  ‖x 0‖ + ∑' k, ‖x (k + 1) - x k‖

theorem bvSeqNorm_def (x : ℕ → 𝕜) :
    bvSeqNorm x = ‖x 0‖ + ∑' k, ‖x (k + 1) - x k‖ := (rfl)

/-- `bvSeqNorm` is always nonnegative. -/
theorem bvSeqNorm_nonneg (x : ℕ → 𝕜) : 0 ≤ bvSeqNorm x :=
  add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- Membership in `bv_0 = bv ∩ c_0`: null sequences of bounded variation. -/
def MemBv0Seq (x : ℕ → 𝕜) : Prop :=
  MemBvSeq x ∧ MemC0Seq x

theorem memBv0Seq_def (x : ℕ → 𝕜) :
    MemBv0Seq x ↔ MemBvSeq x ∧ MemC0Seq x := Iff.rfl

/-- Telescoping convergence: every bounded-variation sequence converges to
`x 0 + ∑' k, (x (k + 1) - x k)`. -/
theorem MemBvSeq.tendsto_atTop {x : ℕ → 𝕜} (hx : MemBvSeq x) :
    Tendsto x atTop (𝓝 (x 0 + ∑' k, (x (k + 1) - x k))) := by
  have hsum : Summable fun k ↦ x (k + 1) - x k := ((memBvSeq_def x).1 hx).of_norm
  have htel : ∀ n : ℕ, x n = x 0 + ∑ k ∈ Finset.range n, (x (k + 1) - x k) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
  exact (tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat).congr fun n ↦ (htel n).symm

/-- Every bounded-variation sequence is convergent (`bv ⊆ c`). -/
theorem MemBvSeq.memConvergentSeq {x : ℕ → 𝕜} (hx : MemBvSeq x) : MemConvergentSeq x :=
  (memConvergentSeq_def x).2 ⟨_, hx.tendsto_atTop⟩

/-- The constant-one sequence belongs to `bv`. -/
theorem memBvSeq_constOneSeq : MemBvSeq (constOneSeq : ℕ → 𝕜) := by
  rw [memBvSeq_def]
  simp

/-- Every absolutely summable sequence belongs to `bv_0` (`ℓ_1 ⊆ bv_0`). -/
theorem MemL1Seq.memBv0Seq {x : ℕ → 𝕜} (hx : MemL1Seq x) : MemBv0Seq x := by
  refine (memBv0Seq_def x).2 ⟨(memBvSeq_def x).2 ?_, hx.memCSSeq.memC0Seq⟩
  have hx' : Summable fun k ↦ ‖x k‖ := (memL1Seq_def x).1 hx
  have hx1 : Summable fun k ↦ ‖x (k + 1)‖ := (summable_nat_add_iff 1).2 hx'
  exact (hx1.add hx').of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ norm_sub_le _ _

end BVPredicates

section BVBKSpaces

/-- The Banach BK-space `bv_p = (ℓ^p)_Δ` of sequences whose backward difference lies in `ℓ^p`. -/
abbrev BVSeq (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) : Type _ :=
  MatrixDomain (bvBackDiffMatrix : ℕ → ℕ → 𝕜) isTriangleMatrix_bvBackDiffMatrix
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))

/-- Canonical linear sequence embedding of `BVSeq 𝕜 p` into `ℕ → 𝕜`. -/
noncomputable def bvToSeqLM (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) : BVSeq 𝕜 p →ₗ[𝕜] (ℕ → 𝕜) :=
  matrixDomainToSeqLM (bvBackDiffMatrix : ℕ → ℕ → 𝕜) isTriangleMatrix_bvBackDiffMatrix
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))

theorem bvToSeqLM_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    bvToSeqLM 𝕜 p =
      matrixDomainToSeqLM (bvBackDiffMatrix : ℕ → ℕ → 𝕜) isTriangleMatrix_bvBackDiffMatrix
        (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) := (rfl)

/-- Coordinate formula for `bvToSeqLM`: `(bvToSeqLM 𝕜 p x) n = ∑ k ∈ range (n + 1), x.toTarget k`.
-/
theorem bvToSeqLM_apply (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (x : BVSeq 𝕜 p) (n : ℕ) :
    bvToSeqLM 𝕜 p x n = ∑ k ∈ Finset.range (n + 1), x.toTarget k := by
  rw [bvToSeqLM_def, matrixDomainToSeqLM_apply, triMatrixInv_bvBackDiffMatrix_eq_sumTriangleMatrix,
    matrixTransform_sumTriangleMatrix_apply]
  simp only [FunLike.coeLinearMap_apply]

@[simp 1100]
theorem matrixTransform_bvBackDiffMatrix_bvToSeqLM (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    (x : BVSeq 𝕜 p) :
    matrixTransform bvBackDiffMatrix (bvToSeqLM 𝕜 p x) = x.toTarget :=
  matrixTransform_matrixDomainToSeqLM (bvBackDiffMatrix : ℕ → ℕ → 𝕜)
    isTriangleMatrix_bvBackDiffMatrix (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) x

/-- `bvToSeqLM 𝕜 p` is injective. -/
theorem bvToSeqLM_injective (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    Function.Injective (bvToSeqLM 𝕜 p) :=
  matrixDomainToSeqLM_injective isTriangleMatrix_bvBackDiffMatrix DFunLike.coe_injective

/-- The sequence range of `BVSeq 𝕜 p` is `{x | MemBVpSeq p x}`. -/
theorem range_bvToSeqLM (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    Set.range (bvToSeqLM 𝕜 p) = {x : ℕ → 𝕜 | MemBVpSeq p x} := by
  rw [bvToSeqLM_def, range_matrixDomainToSeqLM]
  have hrange :
      Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) = {y : ℕ → 𝕜 | Memℓp y p} := by
    ext y
    exact lp.mem_range_coe
  rw [hrange]
  ext x
  exact (memBVpSeq_iff_mem_matrixDomain p x).symm

/-- For `1 ≤ p ≤ ∞`, `BVSeq 𝕜 p` is a Banach BK-space under `bvToSeqLM 𝕜 p`. -/
theorem isBKSpace_bvSeq (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBKSpace (bvToSeqLM 𝕜 p) :=
  isBKSpace_matrixDomain isTriangleMatrix_bvBackDiffMatrix (isBKSpace_lp 𝕜 p)

/-- Canonical linear isometric equivalence `Δ : BVSeq 𝕜 p ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p`. -/
noncomputable def bvSeqLinearIsometryEquiv (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BVSeq 𝕜 p ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  matrixDomainLinearIsometryEquiv (bvBackDiffMatrix : ℕ → ℕ → 𝕜) isTriangleMatrix_bvBackDiffMatrix
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))

@[simp]
theorem bvSeqLinearIsometryEquiv_apply (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : BVSeq 𝕜 p) :
    bvSeqLinearIsometryEquiv 𝕜 p x = x.toTarget := by
  simp [bvSeqLinearIsometryEquiv]

@[simp]
theorem bvSeqLinearIsometryEquiv_symm_apply (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (y : lp (fun _ : ℕ ↦ 𝕜) p) :
    (bvSeqLinearIsometryEquiv 𝕜 p).symm y = ⟨y⟩ := by
  simp [bvSeqLinearIsometryEquiv]

/-- On `bv = BVSeq 𝕜 1`, the norm agrees with `bvSeqNorm`. -/
theorem norm_bvSeq_one_eq_bvSeqNorm {𝕜 : Type*} [RCLike 𝕜] (x : BVSeq 𝕜 1) :
    ‖x‖ = bvSeqNorm (bvToSeqLM 𝕜 1 x) := by
  rw [MatrixDomain.norm_def, ← (lp.hasSum_norm_one x.toTarget).tsum_eq,
    (lp.hasSum_norm_one x.toTarget).summable.tsum_eq_zero_add, bvSeqNorm_def]
  have htarget := matrixTransform_bvBackDiffMatrix_bvToSeqLM 𝕜 1 x
  have h0 : x.toTarget 0 = bvToSeqLM 𝕜 1 x 0 := by
    have := congrFun htarget 0
    simpa using this.symm
  have hsucc : ∀ k : ℕ, x.toTarget (k + 1) = bvToSeqLM 𝕜 1 x (k + 1) - bvToSeqLM 𝕜 1 x k :=
    fun k ↦ by
      have := congrFun htarget (k + 1)
      simpa using this.symm
  simp_rw [h0, hsucc]

/-- The constant-one sequence `e = (1, 1, 1, …)` as an element of `BVSeq 𝕜 1`. -/
noncomputable def bvConstOne (𝕜 : Type*) [RCLike 𝕜] : BVSeq 𝕜 1 :=
  ⟨lp.single (E := fun _ : ℕ ↦ 𝕜) 1 0 1⟩

@[simp]
theorem bvToSeqLM_bvConstOne (𝕜 : Type*) [RCLike 𝕜] :
    bvToSeqLM 𝕜 1 (bvConstOne 𝕜) = constOneSeq := by
  ext n
  rw [bvToSeqLM_apply, constOneSeq_apply, Finset.sum_eq_single 0]
  · simp [bvConstOne, lp.single_apply]
  · intro k _ hk0
    simp [bvConstOne, lp.single_apply, Pi.single_eq_of_ne hk0]
  · intro h0
    exact (h0 (Finset.mem_range.2 (Nat.zero_lt_succ n))).elim

@[simp]
theorem norm_bvConstOne (𝕜 : Type*) [RCLike 𝕜] : ‖bvConstOne 𝕜‖ = 1 := by
  rw [MatrixDomain.norm_def, bvConstOne,
    lp.norm_single (E := fun _ : ℕ ↦ 𝕜) zero_lt_one 0 (1 : 𝕜), norm_one]

/-- The continuous limit functional `x ↦ lim_{n → ∞} x_n = ∑' k, (Δ x)_k` on `BVSeq 𝕜 1`. -/
noncomputable def bvLimCLM (𝕜 : Type*) [RCLike 𝕜] : BVSeq 𝕜 1 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun x := ∑' k, x.toTarget k
      map_add' x y := by
        simp only [MatrixDomain.toTarget_add, FunLike.coe_add, Pi.add_apply]
        exact ((lp.hasSum_norm_one x.toTarget).summable.of_norm).tsum_add
          ((lp.hasSum_norm_one y.toTarget).summable.of_norm)
      map_smul' c x := by
        simp only [MatrixDomain.toTarget_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, tsum_mul_left] }
    1
    fun x ↦ by
      rw [one_mul, MatrixDomain.norm_def, ← (lp.hasSum_norm_one x.toTarget).tsum_eq]
      exact norm_tsum_le_tsum_norm (lp.hasSum_norm_one x.toTarget).summable

theorem bvLimCLM_apply (𝕜 : Type*) [RCLike 𝕜] (x : BVSeq 𝕜 1) :
    bvLimCLM 𝕜 x = ∑' k, x.toTarget k := (rfl)

/-- Every `x : BVSeq 𝕜 1` converges coordinatewise to `bvLimCLM 𝕜 x`. -/
theorem tendsto_bvToSeqLM_bvLimCLM (𝕜 : Type*) [RCLike 𝕜] (x : BVSeq 𝕜 1) :
    Tendsto (bvToSeqLM 𝕜 1 x) atTop (𝓝 (bvLimCLM 𝕜 x)) := by
  have hsum : Summable (x.toTarget : ℕ → 𝕜) :=
    (lp.hasSum_norm_one x.toTarget).summable.of_norm
  have hfn : bvToSeqLM 𝕜 1 x = fun n ↦ ∑ k ∈ Finset.range (n + 1), x.toTarget k :=
    funext (bvToSeqLM_apply 𝕜 1 x)
  rw [hfn, bvLimCLM_apply]
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

@[simp]
theorem bvLimCLM_bvConstOne (𝕜 : Type*) [RCLike 𝕜] : bvLimCLM 𝕜 (bvConstOne 𝕜) = 1 := by
  have h := tendsto_bvToSeqLM_bvLimCLM 𝕜 (bvConstOne 𝕜)
  rw [bvToSeqLM_bvConstOne, constOneSeq_def] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The closed subspace `bv_0 = bv ∩ c_0` of `BVSeq 𝕜 1` consisting of null sequences of bounded
variation. -/
def bv0Submodule (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (BVSeq 𝕜 1) where
  carrier := {x | MemC0Seq (bvToSeqLM 𝕜 1 x)}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, memC0Seq_def, map_add]
    have h := ((memC0Seq_def _).1 hx).add ((memC0Seq_def _).1 hy)
    rw [add_zero] at h
    exact h
  zero_mem' := by
    rw [Set.mem_ofPred_eq, memC0Seq_def, map_zero]
    exact tendsto_const_nhds
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, memC0Seq_def, map_smul]
    have h := ((memC0Seq_def _).1 hx).const_smul c
    rw [smul_zero] at h
    exact h

@[simp]
theorem mem_bv0Submodule_iff {𝕜 : Type*} [RCLike 𝕜] (x : BVSeq 𝕜 1) :
    x ∈ bv0Submodule 𝕜 ↔ MemC0Seq (bvToSeqLM 𝕜 1 x) := Iff.rfl

/-- `x ∈ bv0Submodule 𝕜` if and only if `bvLimCLM 𝕜 x = 0`. -/
theorem mem_bv0Submodule_iff_bvLimCLM_eq_zero {𝕜 : Type*} [RCLike 𝕜] (x : BVSeq 𝕜 1) :
    x ∈ bv0Submodule 𝕜 ↔ bvLimCLM 𝕜 x = 0 := by
  rw [mem_bv0Submodule_iff, memC0Seq_def]
  exact ⟨tendsto_nhds_unique (tendsto_bvToSeqLM_bvLimCLM 𝕜 x), fun h ↦ by
    rw [← h]; exact tendsto_bvToSeqLM_bvLimCLM 𝕜 x⟩

/-- `bv0Submodule 𝕜` is closed in `BVSeq 𝕜 1`. -/
theorem isClosed_bv0Submodule (𝕜 : Type*) [RCLike 𝕜] :
    IsClosed (bv0Submodule 𝕜 : Set (BVSeq 𝕜 1)) := by
  have heq : (bv0Submodule 𝕜 : Set (BVSeq 𝕜 1)) = bvLimCLM 𝕜 ⁻¹' {0} := by
    ext x
    rw [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff,
      mem_bv0Submodule_iff_bvLimCLM_eq_zero]
  rw [heq]
  exact isClosed_singleton.preimage (bvLimCLM 𝕜).continuous

/-- `bv0Submodule 𝕜` is a Banach space (complete normed space). -/
instance instCompleteSpaceBv0Submodule (𝕜 : Type*) [RCLike 𝕜] :
    CompleteSpace (bv0Submodule 𝕜) :=
  (isClosed_bv0Submodule 𝕜).completeSpace_coe

/-- Canonical linear sequence embedding of `bv0Submodule 𝕜` into `ℕ → 𝕜`. -/
noncomputable def bv0ToSeqLM (𝕜 : Type*) [RCLike 𝕜] : bv0Submodule 𝕜 →ₗ[𝕜] (ℕ → 𝕜) :=
  (bvToSeqLM 𝕜 1).comp (bv0Submodule 𝕜).subtype

@[simp]
theorem bv0ToSeqLM_apply (𝕜 : Type*) [RCLike 𝕜] (x : bv0Submodule 𝕜) (n : ℕ) :
    bv0ToSeqLM 𝕜 x n = bvToSeqLM 𝕜 1 x.val n := (rfl)

/-- `bv0ToSeqLM 𝕜` is injective. -/
theorem bv0ToSeqLM_injective (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (bv0ToSeqLM 𝕜) :=
  (bvToSeqLM_injective 𝕜 1).comp Subtype.val_injective

/-- The sequence range of `bv0Submodule 𝕜` is `{x | MemBv0Seq x}`. -/
theorem range_bv0ToSeqLM (𝕜 : Type*) [RCLike 𝕜] :
    Set.range (bv0ToSeqLM 𝕜) = {x : ℕ → 𝕜 | MemBv0Seq x} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, memBv0Seq_def, memBvSeq_iff_memBVpSeq_one]
  constructor
  · rintro ⟨x, rfl⟩
    have hfn : bv0ToSeqLM 𝕜 x = bvToSeqLM 𝕜 1 x.val := rfl
    rw [hfn, ← Set.mem_ofPred_eq (p := MemBVpSeq 1), ← range_bvToSeqLM 𝕜 1]
    exact ⟨⟨x.val, rfl⟩, x.property⟩
  · rintro ⟨hz1, hz0⟩
    have hmem : z ∈ Set.range (bvToSeqLM 𝕜 1) := by
      rw [range_bvToSeqLM 𝕜 1]; exact hz1
    obtain ⟨x, rfl⟩ := hmem
    exact ⟨⟨x, hz0⟩, rfl⟩

/-- `bv0Submodule 𝕜` is a Banach BK-space under `bv0ToSeqLM 𝕜`. -/
theorem isBKSpace_bv0Submodule (𝕜 : Type*) [RCLike 𝕜] : IsBKSpace (bv0ToSeqLM 𝕜) where
  injective := bv0ToSeqLM_injective 𝕜
  continuous_coord k := ((isBKSpace_bvSeq 𝕜 1).continuous_coord k).comp continuous_subtypeVal

/-- **Direct-sum decomposition `bv = bv_0 ⊕ 𝕂 e`**: `bv0Submodule 𝕜` and `𝕜 ∙ bvConstOne 𝕜` are
complementary submodules of `BVSeq 𝕜 1`. -/
theorem isCompl_bv0Submodule_span_bvConstOne (𝕜 : Type*) [RCLike 𝕜] :
    IsCompl (bv0Submodule 𝕜) (Submodule.span 𝕜 {bvConstOne 𝕜}) := by
  refine ⟨disjoint_iff.2 (Submodule.eq_bot_iff _ |>.2 fun x ⟨hx0, hxs⟩ ↦ ?_),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxs
    have h0 : bvLimCLM 𝕜 (c • bvConstOne 𝕜) = 0 :=
      (mem_bv0Submodule_iff_bvLimCLM_eq_zero _).1 hx0
    rw [map_smul, bvLimCLM_bvConstOne, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  · refine Submodule.mem_sup.2 ⟨x - bvLimCLM 𝕜 x • bvConstOne 𝕜, ?_,
      bvLimCLM 𝕜 x • bvConstOne 𝕜, Submodule.mem_span_singleton.2 ⟨bvLimCLM 𝕜 x, rfl⟩,
      sub_add_cancel _ _⟩
    rw [mem_bv0Submodule_iff_bvLimCLM_eq_zero, map_sub, map_smul, bvLimCLM_bvConstOne,
      smul_eq_mul, mul_one, sub_self]

/-- `BVSeq 𝕜 1` is the internal direct sum `bv0Submodule 𝕜 ⊔ Submodule.span 𝕜 {bvConstOne 𝕜}`. -/
theorem bv0Submodule_sup_span_bvConstOne (𝕜 : Type*) [RCLike 𝕜] :
    bv0Submodule 𝕜 ⊔ Submodule.span 𝕜 {bvConstOne 𝕜} = ⊤ :=
  (isCompl_bv0Submodule_span_bvConstOne 𝕜).sup_eq_top

private noncomputable def bv0ForwardDiffCLM (𝕜 : Type*) [RCLike 𝕜] :
    bv0Submodule 𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  LinearMap.mkContinuous
    { toFun x :=
        ⟨fun k ↦ -x.val.toTarget (k + 1), memℓp_gen <| by
          simpa only [ENNReal.toReal_one, Real.rpow_one, norm_neg] using
            (summable_nat_add_iff 1).2 (lp.hasSum_norm_one x.val.toTarget).summable⟩
      map_add' x y := lp.ext <| funext fun k ↦ by
        change -(x + y : bv0Submodule 𝕜).val.toTarget (k + 1) =
          -x.val.toTarget (k + 1) + -y.val.toTarget (k + 1)
        simp only [Submodule.coe_add, MatrixDomain.toTarget_add, FunLike.coe_add, Pi.add_apply]
        ring
      map_smul' c x := lp.ext <| funext fun k ↦ by
        change -(c • x : bv0Submodule 𝕜).val.toTarget (k + 1) = c * -x.val.toTarget (k + 1)
        simp only [Submodule.coe_smul, MatrixDomain.toTarget_smul, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        ring }
    1
    fun x ↦ by
      rw [one_mul, ← (lp.hasSum_norm_one _).tsum_eq]
      have h1 := (lp.hasSum_norm_one x.val.toTarget).tsum_eq
      have h2 := (lp.hasSum_norm_one x.val.toTarget).summable.tsum_eq_zero_add
      have h3 : (∑' k, ‖-x.val.toTarget (k + 1)‖) = ∑' k, ‖x.val.toTarget (k + 1)‖ :=
        tsum_congr fun k ↦ norm_neg _
      change (∑' k, ‖-x.val.toTarget (k + 1)‖) ≤ ‖x.val.toTarget‖
      linarith [norm_nonneg (x.val.toTarget 0)]

private noncomputable def bv0ForwardDiffInvCLM (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] bv0Submodule 𝕜 :=
  let mkTarget : lp (fun _ : ℕ ↦ 𝕜) 1 → lp (fun _ : ℕ ↦ 𝕜) 1 := fun y ↦
    ⟨fun n ↦ match n with
      | 0 => ∑' k, y k
      | k + 1 => -y k,
      memℓp_gen <| by
        rw [← summable_nat_add_iff 1]
        simpa only [ENNReal.toReal_one, Real.rpow_one, norm_neg] using
          (lp.hasSum_norm_one y).summable⟩
  LinearMap.mkContinuous
    { toFun y :=
        ⟨⟨mkTarget y⟩, by
          rw [mem_bv0Submodule_iff_bvLimCLM_eq_zero, bvLimCLM_apply]
          have hsum : Summable (mkTarget y : ℕ → 𝕜) :=
            (lp.hasSum_norm_one (mkTarget y)).summable.of_norm
          rw [hsum.tsum_eq_zero_add]
          change (∑' k, y k) + ∑' k, -y k = 0
          rw [tsum_neg, add_neg_cancel]⟩
      map_add' x y := Subtype.ext <| MatrixDomain.ext <| lp.ext <| funext fun j ↦ by
        simp only [Submodule.coe_add, MatrixDomain.toTarget_add, FunLike.coe_add, Pi.add_apply]
        cases j with
        | zero =>
          change (∑' k, (x + y) k) = (∑' k, x k) + ∑' k, y k
          exact ((lp.hasSum_norm_one x).summable.of_norm).tsum_add
            ((lp.hasSum_norm_one y).summable.of_norm)
        | succ k =>
          change -(x + y) k = -x k + -y k
          simp only [FunLike.coe_add, Pi.add_apply]
          ring
      map_smul' c x := Subtype.ext <| MatrixDomain.ext <| lp.ext <| funext fun j ↦ by
        simp only [RingHom.id_apply, Submodule.coe_smul, MatrixDomain.toTarget_smul,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        cases j with
        | zero =>
          change (∑' k, (c • x) k) = c * ∑' k, x k
          simp [tsum_mul_left]
        | succ k =>
          change -(c • x) k = c * -x k
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring }
    2
    fun y ↦ by
      change ‖mkTarget y‖ ≤ 2 * ‖y‖
      rw [← (lp.hasSum_norm_one (mkTarget y)).tsum_eq,
        (lp.hasSum_norm_one (mkTarget y)).summable.tsum_eq_zero_add,
        ← (lp.hasSum_norm_one y).tsum_eq]
      have h0 : ‖mkTarget y 0‖ ≤ ∑' k, ‖y k‖ :=
        norm_tsum_le_tsum_norm (lp.hasSum_norm_one y).summable
      have h1 : (∑' k, ‖mkTarget y (k + 1)‖) = ∑' k, ‖y k‖ := by
        refine tsum_congr fun k ↦ ?_
        change ‖-y k‖ = ‖y k‖
        exact norm_neg _
      rw [h1]
      linarith

/-- **Forward-difference continuous linear equivalence `bv_0 ≃L[𝕜] ℓ^1`**: maps `x ∈ bv_0` to
`(x_k - x_{k + 1})_{k ∈ ℕ}` with inverse `y ↦ (∑' k, y (n + k))_{n ∈ ℕ}`. -/
noncomputable def bv0ForwardDiffEquiv (𝕜 : Type*) [RCLike 𝕜] :
    bv0Submodule 𝕜 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  ContinuousLinearEquiv.ofContinuousLinearMap (bv0ForwardDiffCLM 𝕜) (bv0ForwardDiffInvCLM 𝕜)
    (ContinuousLinearMap.ext fun y ↦ lp.ext <| funext fun k ↦ by
      change -(-y k) = y k
      exact neg_neg _)
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext <| MatrixDomain.ext <| lp.ext <| funext fun n ↦ by
      cases n with
      | zero =>
        have h0 : bvLimCLM 𝕜 x.val = 0 := (mem_bv0Submodule_iff_bvLimCLM_eq_zero x.val).1 x.property
        have hsum : Summable (x.val.toTarget : ℕ → 𝕜) :=
          (lp.hasSum_norm_one x.val.toTarget).summable.of_norm
        rw [bvLimCLM_apply, hsum.tsum_eq_zero_add] at h0
        change (∑' k, -x.val.toTarget (k + 1)) = x.val.toTarget 0
        rw [tsum_neg]
        exact eq_of_sub_eq_zero (by linear_combination -h0)
      | succ k =>
        change -(-x.val.toTarget (k + 1)) = x.val.toTarget (k + 1)
        exact neg_neg _)

@[simp]
theorem bv0ForwardDiffEquiv_apply (𝕜 : Type*) [RCLike 𝕜] (x : bv0Submodule 𝕜) (k : ℕ) :
    bv0ForwardDiffEquiv 𝕜 x k = bv0ToSeqLM 𝕜 x k - bv0ToSeqLM 𝕜 x (k + 1) := by
  have h := congrFun (matrixTransform_bvBackDiffMatrix_bvToSeqLM 𝕜 1 x.val) (k + 1)
  rw [matrixTransform_bvBackDiffMatrix_succ] at h
  change -x.val.toTarget (k + 1) = bvToSeqLM 𝕜 1 x.val k - bvToSeqLM 𝕜 1 x.val (k + 1)
  rw [← h]
  ring

/-- Coordinate formula for the inverse of `bv0ForwardDiffEquiv`: the `n`-th term is the tail sum
`∑' k, y (n + k)`. -/
theorem bv0ToSeqLM_bv0ForwardDiffEquiv_symm (𝕜 : Type*) [RCLike 𝕜]
    (y : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) :
    bv0ToSeqLM 𝕜 ((bv0ForwardDiffEquiv 𝕜).symm y) n = ∑' k, y (n + k) := by
  have hy : Summable (y : ℕ → 𝕜) := (lp.hasSum_norm_one y).summable.of_norm
  rw [bv0ToSeqLM_apply, bvToSeqLM_apply, Finset.sum_range_succ']
  change (∑ k ∈ Finset.range n, -y k) + ∑' k, y k = ∑' k, y (n + k)
  rw [Finset.sum_neg_distrib, ← hy.sum_add_tsum_nat_add n]
  simp_rw [add_comm _ n]
  ring

/-- The `ℓ^1`-norm of `bv0ForwardDiffEquiv 𝕜 x` equals `∑' k, ‖x_k - x_{k + 1}‖`. -/
theorem norm_bv0ForwardDiffEquiv_eq_tsum {𝕜 : Type*} [RCLike 𝕜] (x : bv0Submodule 𝕜) :
    ‖bv0ForwardDiffEquiv 𝕜 x‖ = ∑' k, ‖bv0ToSeqLM 𝕜 x k - bv0ToSeqLM 𝕜 x (k + 1)‖ := by
  rw [← (lp.hasSum_norm_one (bv0ForwardDiffEquiv 𝕜 x)).tsum_eq]
  exact tsum_congr fun k ↦ by rw [bv0ForwardDiffEquiv_apply]

/-- Lower norm equivalence bound: `‖bv0ForwardDiffEquiv 𝕜 x‖ ≤ ‖(x : BVSeq 𝕜 1)‖`. -/
theorem norm_bv0ForwardDiffEquiv_le {𝕜 : Type*} [RCLike 𝕜] (x : bv0Submodule 𝕜) :
    ‖bv0ForwardDiffEquiv 𝕜 x‖ ≤ ‖(x : BVSeq 𝕜 1)‖ := by
  rw [norm_bv0ForwardDiffEquiv_eq_tsum, norm_bvSeq_one_eq_bvSeqNorm, bvSeqNorm_def]
  have htsum : (∑' k, ‖bv0ToSeqLM 𝕜 x k - bv0ToSeqLM 𝕜 x (k + 1)‖) =
      ∑' k, ‖bvToSeqLM 𝕜 1 x.val (k + 1) - bvToSeqLM 𝕜 1 x.val k‖ :=
    tsum_congr fun k ↦ norm_sub_rev _ _
  linarith [norm_nonneg (bvToSeqLM 𝕜 1 x.val 0)]

/-- Upper norm equivalence bound: `‖(x : BVSeq 𝕜 1)‖ ≤ 2 * ‖bv0ForwardDiffEquiv 𝕜 x‖`. -/
theorem norm_bv0Submodule_le_two_mul_norm_bv0ForwardDiffEquiv {𝕜 : Type*} [RCLike 𝕜]
    (x : bv0Submodule 𝕜) :
    ‖(x : BVSeq 𝕜 1)‖ ≤ 2 * ‖bv0ForwardDiffEquiv 𝕜 x‖ := by
  have h0 : bvLimCLM 𝕜 x.val = 0 := (mem_bv0Submodule_iff_bvLimCLM_eq_zero x.val).1 x.property
  have hsum_norm := (lp.hasSum_norm_one x.val.toTarget).summable
  have hsum : Summable (x.val.toTarget : ℕ → 𝕜) := hsum_norm.of_norm
  rw [bvLimCLM_apply, hsum.tsum_eq_zero_add] at h0
  have ht0 : x.val.toTarget 0 = -∑' k, x.val.toTarget (k + 1) :=
    eq_neg_of_add_eq_zero_left h0
  have hle0 : ‖x.val.toTarget 0‖ ≤ ∑' k, ‖x.val.toTarget (k + 1)‖ := by
    rw [ht0, norm_neg]
    exact norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).2 hsum_norm)
  have hnorm_x : ‖(x : BVSeq 𝕜 1)‖ = ‖x.val.toTarget 0‖ + ∑' k, ‖x.val.toTarget (k + 1)‖ := by
    rw [MatrixDomain.norm_def, ← (lp.hasSum_norm_one x.val.toTarget).tsum_eq,
      hsum_norm.tsum_eq_zero_add]
  have hnorm_f : ‖bv0ForwardDiffEquiv 𝕜 x‖ = ∑' k, ‖x.val.toTarget (k + 1)‖ := by
    rw [← (lp.hasSum_norm_one (bv0ForwardDiffEquiv 𝕜 x)).tsum_eq]
    exact tsum_congr fun k ↦ norm_neg (x.val.toTarget (k + 1))
  linarith

end BVBKSpaces

section ClassicalBVInclusions

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma not_summable_harmonic : ¬ Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) := by
  intro hsum
  have h := (Real.summable_one_div_nat_add_rpow 1 1).1 <| hsum.congr fun n ↦ by
    have hnn : (0 : ℝ) ≤ n + 1 := by positivity
    rw [Real.rpow_one, abs_of_nonneg hnn]
  exact lt_irrefl (1 : ℝ) h

/-- Strict inclusion `ℓ_1 ⊊ bv_0`, witnessed by the harmonic sequence `n ↦ 1 / (n + 1)`. -/
theorem l1_ssubset_bv0 :
    {x : ℕ → 𝕜 | MemL1Seq x} ⊂ {x : ℕ → 𝕜 | MemBv0Seq x} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun _ hx ↦ hx.memBv0Seq, fun heq ↦ ?_⟩
  let w : ℕ → 𝕜 := fun n ↦ ((1 / (n + 1 : ℝ) : ℝ) : 𝕜)
  have hw_c0 : MemC0Seq w := by
    rw [memC0Seq_def]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := (RCLike.continuous_ofReal (K := 𝕜).tendsto 0).comp h0
    rwa [RCLike.ofReal_zero] at h1
  have hw_bv : MemBvSeq w := by
    rw [memBvSeq_def]
    have hnorm : ∀ k : ℕ, ‖w (k + 1) - w k‖ = 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := fun k ↦ by
      have hsub : w (k + 1) - w k = ((1 / (k + 2 : ℝ) - 1 / (k + 1 : ℝ) : ℝ) : 𝕜) := by
        dsimp only [w]
        rw [← RCLike.ofReal_sub]
        congr 1
        push_cast
        ring
      rw [hsub, RCLike.norm_ofReal, abs_sub_comm, abs_of_nonneg]
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      exact sub_nonneg.2 (one_div_le_one_div_of_le hk1 (by linarith))
    simp_rw [hnorm]
    refine summable_of_sum_range_le (c := 1) (fun k ↦ by
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      exact sub_nonneg.2 (one_div_le_one_div_of_le hk1 (by linarith))) fun N ↦ ?_
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) N
    have hfn : (fun k : ℕ ↦ 1 / (k + 1 : ℝ) - 1 / ((k + 1 : ℕ) + 1 : ℝ)) =
        fun k : ℕ ↦ 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
      ext k; push_cast; ring
    rw [← hfn, htel]
    have hpos : (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := by positivity
    norm_num
    linarith
  have hw_mem : w ∈ {x : ℕ → 𝕜 | MemBv0Seq x} := (memBv0Seq_def w).2 ⟨hw_bv, hw_c0⟩
  rw [← heq, Set.mem_ofPred_eq, memL1Seq_def] at hw_mem
  refine not_summable_harmonic (hw_mem.congr fun n ↦ ?_)
  have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
  dsimp only [w]
  rw [RCLike.norm_ofReal, abs_of_nonneg hpos]

/-- Strict inclusion `bv_0 ⊊ bv`, witnessed by `constOneSeq`. -/
theorem bv0_ssubset_bv :
    {x : ℕ → 𝕜 | MemBv0Seq x} ⊂ {x : ℕ → 𝕜 | MemBvSeq x} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun _ hx ↦ ((memBv0Seq_def _).1 hx).1, fun heq ↦ ?_⟩
  have hmem : (constOneSeq : ℕ → 𝕜) ∈ {x : ℕ → 𝕜 | MemBvSeq x} := memBvSeq_constOneSeq
  rw [← heq, Set.mem_ofPred_eq, memBv0Seq_def] at hmem
  exact not_memC0Seq_constOneSeq hmem.2

/-- Strict inclusion `bv ⊊ c`, witnessed by the alternating harmonic sequence
`n ↦ (-1)^n / (n + 1)`. -/
theorem bv_ssubset_c :
    {x : ℕ → 𝕜 | MemBvSeq x} ⊂ {x : ℕ → 𝕜 | MemConvergentSeq x} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun _ hx ↦ hx.memConvergentSeq, fun heq ↦ ?_⟩
  let w : ℕ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * ((1 / (n + 1 : ℝ) : ℝ) : 𝕜)
  have hw_norm : ∀ n : ℕ, ‖w n‖ = 1 / (n + 1 : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
    dsimp only [w]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg hpos]
  have hw_c : MemConvergentSeq w := by
    refine MemC0Seq.memConvergentSeq ((memC0Seq_def w).2 ?_)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hw_norm] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_mem : w ∈ {x : ℕ → 𝕜 | MemConvergentSeq x} := hw_c
  rw [← heq, Set.mem_ofPred_eq, memBvSeq_def] at hw_mem
  refine not_summable_harmonic (hw_mem.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_)
  have hdiff : w (k + 1) - w k =
      (-1 : 𝕜) ^ (k + 1) * ((1 / (k + 2 : ℝ) + 1 / (k + 1 : ℝ) : ℝ) : 𝕜) := by
    simp only [w, pow_succ, mul_neg, mul_one, RCLike.ofReal_add]
    have hcast : (((k + 1 : ℕ) + 1 : ℝ)) = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    ring
  have hpos : (0 : ℝ) ≤ 1 / (k + 2 : ℝ) + 1 / (k + 1 : ℝ) := by positivity
  have hnorm : ‖w (k + 1) - w k‖ = 1 / (k + 2 : ℝ) + 1 / (k + 1 : ℝ) := by
    rw [hdiff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg hpos]
  rw [hnorm]
  have hk2 : (0 : ℝ) ≤ 1 / (k + 2 : ℝ) := by positivity
  linarith

end ClassicalBVInclusions

/-! ### Section 3: Inclusion relations and `ℓ_∞` incomparability for `bv_p` -/

section BVpInclusions

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every `ℓ^p` sequence belongs to `bv_p` (`1 ≤ p ≤ ∞`). -/
theorem memBVpSeq_of_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : ℕ → 𝕜} (hx : Memℓp x p) :
    MemBVpSeq p x := by
  rw [memBVpSeq_def]
  let s : ℕ → 𝕜 := fun n ↦ match n with
    | 0 => 0
    | k + 1 => x k
  have hs : Memℓp s p := by
    rcases eq_or_ne p ∞ with rfl | hp
    · obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hx
      refine memℓp_infty ⟨max C 0, Set.forall_mem_range.2 fun n ↦ ?_⟩
      cases n with
      | zero => simp [s]
      | succ k => exact (hC ⟨k, rfl⟩).trans (le_max_left C 0)
    · have hp0 : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
      rw [memℓp_gen_iff hp0, ← summable_nat_add_iff 1]
      exact (memℓp_gen_iff hp0).1 hx
  have heq : matrixTransform bvBackDiffMatrix x = x - s := by
    ext n
    cases n <;> simp [s]
  rw [heq]
  exact hx.sub hs

/-- Strict inclusion `ℓ^p ⊊ bv_p` for all `1 ≤ p ≤ ∞` (witnessed by `constOneSeq` for `p < ∞`
and `n ↦ (n : 𝕜)` for `p = ∞`). -/
theorem lp_ssubset_bvp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    {x : ℕ → 𝕜 | Memℓp x p} ⊂ {x : ℕ → 𝕜 | MemBVpSeq p x} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun _ hx ↦ memBVpSeq_of_memℓp hx, fun heq ↦ ?_⟩
  rcases eq_or_ne p ∞ with rfl | hp
  · let w : ℕ → 𝕜 := fun n ↦ (n : 𝕜)
    have hw_bv : MemBVpSeq ∞ w := by
      rw [memBVpSeq_def]
      refine memℓp_infty ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
      cases n with
      | zero => simp [w]
      | succ k =>
        have h1 : w (k + 1) - w k = 1 := by simp [w]
        simp [h1]
    have hw_mem : w ∈ {x : ℕ → 𝕜 | MemBVpSeq ∞ x} := hw_bv
    rw [← heq, Set.mem_ofPred_eq, memℓp_infty_iff] at hw_mem
    exact not_memLInftySeq_natCast ((memLInftySeq_def w).2 hw_mem)
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    have he_bv : MemBVpSeq p (constOneSeq : ℕ → 𝕜) := by
      rw [memBVpSeq_def, memℓp_gen_iff hp0, ← summable_nat_add_iff 1]
      have hzero : (fun k : ℕ ↦ ‖matrixTransform bvBackDiffMatrix (constOneSeq : ℕ → 𝕜) (k + 1)‖ ^
          p.toReal) = 0 := by
        ext k
        simp [Real.zero_rpow hp0.ne']
      rw [hzero]
      exact summable_zero
    have he_mem : (constOneSeq : ℕ → 𝕜) ∈ {x : ℕ → 𝕜 | MemBVpSeq p x} := he_bv
    rw [← heq, Set.mem_ofPred_eq, memℓp_gen_iff hp0] at he_mem
    have hconst : (fun n : ℕ ↦ ‖(constOneSeq : ℕ → 𝕜) n‖ ^ p.toReal) = fun _ ↦ (1 : ℝ) := by
      ext n; simp
    rw [hconst] at he_mem
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he_mem.tendsto_atTop_zero)

/-- Strict inclusion `bv_p ⊊ bv_s` for `1 ≤ p < s ≤ ∞`, witnessed by
`sumTriangleMatrix` applied to `k ↦ (k + 1)^{-1 / p}`. -/
theorem bvp_ssubset_bvs {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)] (hps : p < s) :
    {x : ℕ → 𝕜 | MemBVpSeq p x} ⊂ {x : ℕ → 𝕜 | MemBVpSeq s x} := by
  refine Set.ssubset_iff_subset_ne.2
    ⟨fun _ hx ↦ (memBVpSeq_def s _).2 (((memBVpSeq_def p _).1 hx).of_exponent_ge hps.le),
      fun heq ↦ ?_⟩
  have hp_top : p ≠ ∞ := (hps.trans_le le_top).ne
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  let y : ℕ → 𝕜 := fun k ↦ (((k + 1 : ℝ) ^ (-(1 / p.toReal)) : ℝ) : 𝕜)
  let x : ℕ → 𝕜 := matrixTransform sumTriangleMatrix y
  have hy_norm : ∀ k : ℕ, ‖y k‖ = (k + 1 : ℝ) ^ (-(1 / p.toReal)) := fun k ↦ by
    have hnn : 0 ≤ (k + 1 : ℝ) ^ (-(1 / p.toReal)) := Real.rpow_nonneg (by positivity) _
    dsimp only [y]
    rw [RCLike.norm_ofReal, abs_of_nonneg hnn]
  have hx_s : MemBVpSeq s x := by
    rw [memBVpSeq_def, matrixTransform_bvBackDiffMatrix_sumTriangleMatrix]
    rcases eq_or_ne s ∞ with rfl | hs_top
    · refine memℓp_infty ⟨1, Set.forall_mem_range.2 fun k ↦ ?_⟩
      rw [hy_norm]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.2 (by positivity))
    · have hs0 : 0 < s.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne' hs_top
      have hlt_real : p.toReal < s.toReal := (ENNReal.toReal_lt_toReal hp_top hs_top).2 hps
      have hdiv_gt : 1 < s.toReal / p.toReal := (one_lt_div hp0).2 hlt_real
      rw [memℓp_gen_iff hs0]
      refine ((Real.summable_one_div_nat_add_rpow 1 (s.toReal / p.toReal)).2 hdiv_gt).congr
        fun k ↦ ?_
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have hexp : -(1 / p.toReal) * s.toReal = -(s.toReal / p.toReal) := by ring
      rw [abs_of_nonneg hk1.le, hy_norm, ← Real.rpow_mul hk1.le, hexp, Real.rpow_neg hk1.le,
        one_div]
  have hx_mem : x ∈ {z : ℕ → 𝕜 | MemBVpSeq s z} := hx_s
  rw [← heq, Set.mem_ofPred_eq, memBVpSeq_def, matrixTransform_bvBackDiffMatrix_sumTriangleMatrix,
    memℓp_gen_iff hp0] at hx_mem
  refine not_summable_harmonic (hx_mem.congr fun k ↦ ?_)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rw [hy_norm, ← Real.rpow_mul hk1.le, neg_mul, one_div_mul_cancel hp0.ne',
    Real.rpow_neg_one, one_div]

/-- For `1 < p < ∞`, `bv_p` is not contained in `ℓ_∞`, witnessed by harmonic partial sums. -/
theorem not_bvp_subset_lInfty {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ¬ ({x : ℕ → 𝕜 | MemBVpSeq p x} ⊆ {x : ℕ → 𝕜 | MemLInftySeq x}) := by
  intro hsub
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).2 hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp_real
  let y : ℕ → 𝕜 := fun k ↦ ((1 / (k + 1 : ℝ) : ℝ) : 𝕜)
  let x : ℕ → 𝕜 := matrixTransform sumTriangleMatrix y
  have hx_bv : MemBVpSeq p x := by
    rw [memBVpSeq_def, matrixTransform_bvBackDiffMatrix_sumTriangleMatrix, memℓp_gen_iff hp0]
    refine ((Real.summable_one_div_nat_add_rpow 1 p.toReal).2 hp_real).congr fun k ↦ ?_
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hnn : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
    dsimp only [y]
    rw [abs_of_nonneg hk1.le, RCLike.norm_ofReal, abs_of_nonneg hnn, one_div, one_div,
      Real.inv_rpow hk1.le]
  obtain ⟨M, hM⟩ := (memLInftySeq_def x).1 (hsub hx_bv)
  refine not_summable_harmonic (summable_of_sum_range_le (fun _ ↦ by positivity)
    (c := max M 0) fun N ↦ ?_)
  cases N with
  | zero => simp
  | succ n =>
    have hxn : x n = (((∑ k ∈ Finset.range (n + 1), 1 / (k + 1 : ℝ)) : ℝ) : 𝕜) := by
      simp [x, y]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), 1 / (k + 1 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hle : ‖x n‖ ≤ M := hM ⟨n, rfl⟩
    rw [hxn, RCLike.norm_ofReal, abs_of_nonneg hsum_nn] at hle
    exact hle.trans (le_max_left M 0)

/-- For `1 < p < ∞`, `ℓ_∞` is not contained in `bv_p`, witnessed by `n ↦ (-1)^n`. -/
theorem not_lInfty_subset_bvp {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ¬ ({x : ℕ → 𝕜 | MemLInftySeq x} ⊆ {x : ℕ → 𝕜 | MemBVpSeq p x}) := by
  intro hsub
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp.ne
  let w : ℕ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n
  have hw_bdd : MemLInftySeq w :=
    (memLInftySeq_def w).2 ⟨1, Set.forall_mem_range.2 fun n ↦ by simp [w]⟩
  have hw_bv : MemBVpSeq p w := hsub hw_bdd
  rw [memBVpSeq_def, memℓp_gen_iff hp0, ← summable_nat_add_iff 1] at hw_bv
  have hconst : (fun k : ℕ ↦ ‖matrixTransform bvBackDiffMatrix w (k + 1)‖ ^ p.toReal) =
      fun _ ↦ (2 : ℝ) ^ p.toReal := by
    ext k
    have hdiff : w (k + 1) - w k = (-1 : 𝕜) ^ k * (-2 : 𝕜) := by
      simp only [w, pow_succ]
      ring
    rw [matrixTransform_bvBackDiffMatrix_succ, hdiff, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_neg, RCLike.norm_ofNat]
  rw [hconst] at hw_bv
  have hpos : (0 : ℝ) < (2 : ℝ) ^ p.toReal := by positivity
  exact hpos.ne' (tendsto_nhds_unique tendsto_const_nhds hw_bv.tendsto_atTop_zero)

end BVpInclusions

/-! ### Section 4: Schauder basis of `bv_p` (`1 ≤ p < ∞`) and non-separability of `bv_∞` -/

section StepSeqAndBasis

/-- The `k`-th step sequence `b⁽ᵏ⁾ = Δ⁻¹ e⁽ᵏ⁾`, equal to `1` for `n ≥ k` and `0` for `n < k`. -/
def bvStepSeq {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (k : ℕ) : ℕ → 𝕜 :=
  fun n ↦ if k ≤ n then 1 else 0

theorem bvStepSeq_def {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (k : ℕ) :
    (bvStepSeq k : ℕ → 𝕜) = fun n ↦ if k ≤ n then 1 else 0 := (rfl)

@[simp, grind =]
theorem bvStepSeq_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (k n : ℕ) :
    (bvStepSeq k : ℕ → 𝕜) n = if k ≤ n then 1 else 0 := (rfl)

/-- `sumTriangleMatrix` maps the `k`-th unit sequence `unitSeq k` to the `k`-th step sequence
`bvStepSeq k`. -/
theorem matrixTransform_sumTriangleMatrix_unitSeq {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [T2Space 𝕜] (k : ℕ) :
    matrixTransform sumTriangleMatrix (unitSeq k : ℕ → 𝕜) = bvStepSeq k := by
  rw [matrixTransform_unitSeq]
  rfl

/-- For `1 ≤ p < ∞`, the step sequences `b⁽ᵏ⁾ = Δ⁻¹ e⁽ᵏ⁾` form a classical `SchauderBasis`
of `BVSeq 𝕜 p`. -/
noncomputable def bvSchauderBasis (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    SchauderBasis 𝕜 (BVSeq 𝕜 p) :=
  matrixDomainSchauderBasis isTriangleMatrix_bvBackDiffMatrix
    (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
    (lp.unconditionalBasis hp).toSchauderBasis

@[simp]
theorem bvToSeqLM_bvSchauderBasis (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (k : ℕ) :
    bvToSeqLM 𝕜 p (bvSchauderBasis 𝕜 p hp k) = bvStepSeq k := by
  rw [bvToSeqLM_def, bvSchauderBasis, matrixDomainToSeqLM_matrixDomainSchauderBasis,
    triMatrixInv_bvBackDiffMatrix_eq_sumTriangleMatrix]
  have hunit : FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)
      ((lp.unconditionalBasis hp).toSchauderBasis k) = unitSeq k := by
    ext n
    simp [lp.single_apply, Pi.single_apply, unitSeq_apply]
  rw [hunit, matrixTransform_sumTriangleMatrix_unitSeq]

@[simp]
theorem bvSchauderBasis_coord_apply (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (k : ℕ) (x : BVSeq 𝕜 p) :
    (bvSchauderBasis 𝕜 p hp).coord k x =
      matrixTransform bvBackDiffMatrix (bvToSeqLM 𝕜 p x) k := by
  rw [bvSchauderBasis, matrixDomainSchauderBasis_coord_apply,
    matrixTransform_bvBackDiffMatrix_bvToSeqLM]
  simp

/-- Conditional Schauder expansion `x = ∑_{k = 0}^∞ (Δ x)_k • b⁽ᵏ⁾` in `BVSeq 𝕜 p` for
`1 ≤ p < ∞`. -/
theorem hasSum_bvSchauderBasis (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : BVSeq 𝕜 p) :
    HasSum (fun k ↦ (matrixTransform bvBackDiffMatrix (bvToSeqLM 𝕜 p x) k) •
      bvSchauderBasis 𝕜 p hp k) x (SummationFilter.conditional ℕ) := by
  simpa only [← bvSchauderBasis_coord_apply 𝕜 p hp _ x] using
    (bvSchauderBasis 𝕜 p hp).expansion x

end StepSeqAndBasis

section NonSeparabilityAndNoBasis

/-- Over `[RCLike 𝕜]`, any topological module admitting an `IsMetricBasis` is separable. -/
theorem IsMetricBasis.separableSpace {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    {b : ℕ → X} (hb : IsMetricBasis (𝕜 := 𝕜) b) :
    TopologicalSpace.SeparableSpace X := by
  have : TopologicalSpace.SeparableSpace 𝕜 := by
    let φ : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
    have hcont : Continuous φ :=
      (RCLike.continuous_ofReal.comp continuous_fst).add
        ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hrange : Set.range φ = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩
    rw [← TopologicalSpace.isSeparable_univ_iff, ← hrange]
    exact TopologicalSpace.isSeparable_range hcont
  set S : Set X := ⋃ k : ℕ, Set.range (fun c : 𝕜 ↦ c • b k)
  have hS : TopologicalSpace.IsSeparable S :=
    .iUnion fun k ↦ TopologicalSpace.isSeparable_range (continuous_id.smul continuous_const)
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun x _ ↦ ?_
  obtain ⟨a, ha, _⟩ := (isMetricBasis_def b).1 hb x
  refine mem_closure_of_tendsto ha (Eventually.of_forall fun n ↦ ?_)
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.subset_span (Set.mem_iUnion.2 ⟨k, a k, rfl⟩)

/-- `ℓ^∞(ℕ, 𝕜)` is not separable over `[RCLike 𝕜]`. -/
theorem not_separableSpace_lp_infty {𝕜 : Type*} [RCLike 𝕜] :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  classical
  intro hsep
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (lp (fun _ : ℕ ↦ 𝕜) ∞)
  let e : Set ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun f ↦
    ⟨fun n ↦ if n ∈ f then 1 else 0,
      memℓp_infty ⟨1, Set.forall_mem_range.2 fun n ↦ by split_ifs <;> simp⟩⟩
  have hchoose : ∀ f : Set ℕ, ∃ d ∈ D, dist (e f) d < 1 / 2 := fun f ↦ by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (Metric.ball (e f) (1 / 2))
      Metric.isOpen_ball ⟨e f, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨d, hdD, by simpa [Metric.mem_ball, dist_comm] using hdB⟩
  choose d hdD hdd using hchoose
  have hinj : Function.Injective (fun f : Set ℕ ↦ (⟨d f, hdD f⟩ : ↥D)) := by
    intro f g hfg
    by_contra hne
    have hnot : ¬ ∀ n, n ∈ f ↔ n ∈ g := fun hall ↦ hne (Set.ext hall)
    push Not at hnot
    obtain ⟨n, hfn⟩ := hnot
    have hdeq : d f = d g := congrArg Subtype.val hfg
    have hlt : dist (e f) (e g) < 1 := by
      calc dist (e f) (e g)
          ≤ dist (e f) (d f) + dist (d g) (e g) := hdeq ▸ dist_triangle (e f) (d f) (e g)
        _ < 1 / 2 + 1 / 2 := by rw [dist_comm (d g) (e g)]; exact add_lt_add (hdd f) (hdd g)
        _ = 1 := by norm_num
    have hcoord : ‖(e f - e g) n‖ = 1 := by
      change ‖(if n ∈ f then (1 : 𝕜) else 0) - (if n ∈ g then 1 else 0)‖ = 1
      rcases hfn with ⟨hnf, hng⟩ | ⟨hnf, hng⟩ <;> simp [hnf, hng]
    have hge : (1 : ℝ) ≤ dist (e f) (e g) := by
      rw [dist_eq_norm, ← hcoord]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (e f - e g) n
    linarith
  have : Countable ↥D := hD_cnt.to_subtype
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨s, hs⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective s hs

/-- `bv_∞ = BVSeq 𝕜 ∞` is not separable over `[RCLike 𝕜]`. -/
theorem not_separableSpace_bvSeq_infty {𝕜 : Type*} [RCLike 𝕜] :
    ¬ TopologicalSpace.SeparableSpace (BVSeq 𝕜 ∞) := by
  intro hsep
  refine not_separableSpace_lp_infty (𝕜 := 𝕜) ?_
  rw [← TopologicalSpace.isSeparable_univ_iff,
    ← (bvSeqLinearIsometryEquiv 𝕜 ∞).surjective.range_eq]
  exact TopologicalSpace.isSeparable_range (bvSeqLinearIsometryEquiv 𝕜 ∞).continuous

/-- `bv_∞ = BVSeq 𝕜 ∞` admits no metric/topological Schauder basis over `[RCLike 𝕜]`. -/
theorem not_exists_isMetricBasis_bvSeq_infty {𝕜 : Type*} [RCLike 𝕜] :
    ¬ ∃ b : ℕ → BVSeq 𝕜 ∞, IsMetricBasis (𝕜 := 𝕜) b :=
  fun ⟨_, hb⟩ ↦ not_separableSpace_bvSeq_infty hb.separableSpace

/-- `bv_∞ = BVSeq 𝕜 ∞` has no `SchauderBasis` over `[RCLike 𝕜]`. -/
theorem isEmpty_schauderBasis_bvSeq_infty {𝕜 : Type*} [RCLike 𝕜] :
    IsEmpty (SchauderBasis 𝕜 (BVSeq 𝕜 ∞)) :=
  ⟨fun b ↦ not_exists_isMetricBasis_bvSeq_infty ⟨b, SchauderBasis.isMetricBasis b⟩⟩

end NonSeparabilityAndNoBasis

/-! ### Section 5: `β`-duals `cs^β = bv` and `bv^β = cs` -/

section BetaDualsBVAndCS

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Abel summation by parts:
`∑_{k = 0}^n a_k x_k = ∑_{k = 0}^{n - 1} (a_k - a_{k + 1}) S_k(x) + a_n S_n(x)`. -/
private lemma abel_partial_sum_eq (a x : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * x k =
      (∑ k ∈ Finset.range n,
        (a k - a (k + 1)) * (∑ j ∈ Finset.range (k + 1), x j)) +
        a n * (∑ j ∈ Finset.range (n + 1), x j) := by
  let S : ℕ → 𝕜 := fun k ↦ ∑ j ∈ Finset.range (k + 1), x j
  change ∑ k ∈ Finset.range (n + 1), a k * x k =
    (∑ k ∈ Finset.range n, (a k - a (k + 1)) * S k) + a n * S n
  induction n with
  | zero => simp [S]
  | succ m ih =>
    have hSm : S (m + 1) = S m + x (m + 1) := Finset.sum_range_succ x (m + 1)
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m), hSm]
    ring

/-- Every bounded-variation sequence multiplies every conditionally convergent series into a
conditionally convergent series (`bv ⊆ cs^β`). -/
private lemma mem_betaDual_cs_of_memBvSeq {a : ℕ → 𝕜} (ha : MemBvSeq a) :
    a ∈ betaDual {x : ℕ → 𝕜 | MemCSSeq x} := by
  refine mem_betaDual_iff.2 fun x hx ↦ ?_
  let S : ℕ → 𝕜 := fun k ↦ ∑ j ∈ Finset.range (k + 1), x j
  have hS_conv : Tendsto S atTop (𝓝 (seriesLim x)) := hx.tendsto_sum_seriesLim
  obtain ⟨M, hM⟩ := (memLInftySeq_def S).1
    (((memConvergentSeq_def S).2 ⟨seriesLim x, hS_conv⟩).memLInftySeq)
  have hdiff_sum : Summable fun k ↦ ‖(a k - a (k + 1)) * S k‖ := by
    have ha_rev : Summable fun k ↦ ‖a k - a (k + 1)‖ :=
      ((memBvSeq_def a).1 ha).congr fun k ↦ norm_sub_rev _ _
    refine (ha_rev.mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg _)
  obtain ⟨la, hla⟩ := (memConvergentSeq_def a).1 ha.memConvergentSeq
  refine (memCSSeq_def _).2
    ⟨(∑' k, (a k - a (k + 1)) * S k) + la * seriesLim x, ?_⟩
  have hlim := hdiff_sum.of_norm.hasSum.tendsto_sum_nat.add (hla.mul hS_conv)
  exact hlim.congr fun n ↦ (abel_partial_sum_eq a x n).symm

/-- **The `β`-dual of `cs` is `bv`**: `betaDual {x | MemCSSeq x} = {a | MemBvSeq a}`. -/
theorem betaDual_cs_eq_bv :
    betaDual {x : ℕ → 𝕜 | MemCSSeq x} = {a : ℕ → 𝕜 | MemBvSeq a} := by
  ext a
  constructor
  · intro ha
    have ha_l1 : a ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))) := by
      rw [range_coeLinearMap_lp_one 𝕜]
      have hsub_l1_cs : {x : ℕ → 𝕜 | MemL1Seq x} ⊆ {x : ℕ → 𝕜 | MemCSSeq x} :=
        fun _ hx ↦ MemL1Seq.memCSSeq hx
      exact betaDual_antitone hsub_l1_cs ha
    let L := betaDualCLM (isBKSpace_lp_one 𝕜) ha_l1
    have ha_bdd : ∀ n : ℕ, ‖a n‖ ≤ ‖L‖ := fun n ↦ by
      let en : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 n 1
      have hLen : L en = a n := by
        rw [betaDualCLM_apply]
        have hfn : (fun k ↦ a k * FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) en k) =
            fun k ↦ a k * unitSeq n k := by
          ext k; simp [en, lp.single_apply, Pi.single_apply, unitSeq_apply]
        rw [hfn, seriesLim_mul_unitSeq]
      have hle := L.le_opNorm en
      have hnorm : ‖en‖ = 1 := by
        simp [en]
      rwa [hLen, hnorm, mul_one] at hle
    have hdiff_c0 : (fun k ↦ a k - a (k + 1)) ∈
        betaDual (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜))) := by
      refine mem_betaDual_iff.2 ?_
      rintro _ ⟨f, rfl⟩
      rw [FunLike.coeLinearMap_apply]
      have hu0 : Tendsto (f : ℕ → 𝕜) atTop (𝓝 0) := by
        rw [← Nat.cofinite_eq_atTop]
        exact f.tendsto_cofinite
      let x : ℕ → 𝕜 := matrixTransform bvBackDiffMatrix f
      have hSx : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), x j = f n := fun n ↦ by
        rw [← matrixTransform_sumTriangleMatrix_apply,
          matrixTransform_sumTriangleMatrix_bvBackDiffMatrix]
      have hx_cs : MemCSSeq x := (memCSSeq_def x).2 ⟨0, by simp_rw [hSx]; exact hu0⟩
      obtain ⟨s, hs⟩ := (memCSSeq_def _).1 (mem_betaDual_iff.1 ha x hx_cs)
      have hprod0 : Tendsto (fun n ↦ a n * f n) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg0 : Tendsto (fun n ↦ ‖L‖ * ‖f n‖) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1 hu0).const_mul ‖L‖
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_bdd n) (norm_nonneg _))
          hg0
      have hsub : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
          (a k - a (k + 1)) * f k) atTop (𝓝 s) := by
        have hstep := (hs.comp (tendsto_add_atTop_nat 1)).sub
          (hprod0.comp (tendsto_add_atTop_nat 1))
        rw [sub_zero] at hstep
        refine hstep.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        have habel := abel_partial_sum_eq a x (n + 1)
        simp_rw [hSx] at habel
        linear_combination habel
      exact (memCSSeq_def _).2 ⟨s, hsub⟩
    let Λ := betaDualCLM (isBKSpace_c0 𝕜) hdiff_c0
    have hΛ_single : ∀ k : ℕ, Λ (ZeroAtInftyContinuousMap.single k 1) = a k - a (k + 1) :=
      fun k ↦ by
        rw [betaDualCLM_apply]
        have hfn : (fun j ↦ (a j - a (j + 1)) *
            FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜) (ZeroAtInftyContinuousMap.single k 1) j) =
            fun j ↦ (a j - a (j + 1)) * unitSeq k j := by
          ext j; simp [ZeroAtInftyContinuousMap.single_apply, unitSeq_apply]
        rw [hfn, seriesLim_mul_unitSeq]
    have hsum := ZeroAtInftyContinuousMap.summable_norm_apply_single_one Λ
    simp_rw [hΛ_single] at hsum
    exact (memBvSeq_def a).2 (hsum.congr fun k ↦ norm_sub_rev _ _)
  · exact mem_betaDual_cs_of_memBvSeq

/-- **The `β`-dual of `bv` is `cs`**: `betaDual {x | MemBvSeq x} = {a | MemCSSeq a}`. -/
theorem betaDual_bv_eq_cs :
    betaDual {x : ℕ → 𝕜 | MemBvSeq x} = {a : ℕ → 𝕜 | MemCSSeq a} := by
  ext a
  constructor
  · intro ha
    have he := mem_betaDual_iff.1 ha constOneSeq memBvSeq_constOneSeq
    simpa [constOneSeq_apply] using he
  · intro ha
    refine mem_betaDual_iff.2 fun x hx ↦ ?_
    have hsym := mem_betaDual_iff.1 (mem_betaDual_cs_of_memBvSeq hx) a ha
    have hfn : (fun k ↦ x k * a k) = fun k ↦ a k * x k := funext fun k ↦ mul_comm _ _
    rwa [hfn] at hsym

end BetaDualsBVAndCS

end SequenceSpace
