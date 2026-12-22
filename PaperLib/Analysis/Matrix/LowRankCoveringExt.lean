/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.Matrix.SparsityNorm

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Mixed Matrix Norms, Orthonormal-Column Factorizations, and Low-Rank Covering Numbers

This module develops mixed matrix norms, orthonormal-column subspace factorizations, and
Euclidean operator-norm metric-entropy bounds for real matrices:

1. **Mixed matrix norms and norm comparisons**:
   homogeneity, sign invariance, triangle inequality, and Euclidean-column expressions for
   `Matrix.colL2L1Norm` (extending `PaperLib.Analysis.Matrix.SparsityNorm`), together with the
   operator-norm and $\ell_1 \to \ell_2$ bounds `‖A‖ ≤ A.colL2L1Norm` and
   `‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ A.colL2L1Norm * ‖WithLp.toLp 1 x‖`.
2. **Orthonormal-column isometries and subspace factorizations**:
   preservation of Euclidean vector, operator, and $(2,1)$-column norms under left multiplication
   by `Matrix.IsOrthonormalCols`, and existence of an orthonormal column frame `U` factoring every
   matrix whose columns lie in a given $r$-dimensional subspace `V ⊆ EuclideanSpace ℝ k`.
3. **Operator-norm covering bounds**:
   Haar volume-packing covering bounds on `Metric.closedBall (0 : Matrix m n ℝ) R`,
   isometric reduction for column-subspace balls of dimension $r \times |d|$, and the rank-$r$
   operator-norm metric entropy bound
   $\mathcal{N}(\delta, \{W : \mathrm{rank}(W) \le r, \|W\| \le B_w\}) \le
   \lceil (1331 B_w / \delta)^{r(|d| + |k| - r)} \rceil$ via SVD truncation and Cayley-polar
   parameterization.
4. **Exact evaluations and volumetric lower bounds**:
   exact evaluation `Metric.coveringNumber (1 / 2) {Q : Matrix (Fin 1) (Fin 1) ℝ | Qᵀ * Q = 1} = 2`
   and the Haar volumetric lower bound
   `2 ^ k ≤ Metric.coveringNumber (1 / 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)`.

## Main declarations

* `Matrix.colL2L1Norm_eq_sum_norm_toLp`, `Matrix.colL2L1Norm_eq_sum_sqrt`,
  `Matrix.colL2L1Norm_neg`, `Matrix.colL2L1Norm_smul`, `Matrix.colL2L1Norm_add_le`:
  norm algebra and column-Euclidean identities for `Matrix.colL2L1Norm` (re-exporting
  `Matrix.colL2L1Norm` and `Matrix.entryL1Norm` from `PaperLib.Analysis.Matrix.SparsityNorm`).
* `Matrix.norm_toLp2_le_piLp1`, `Matrix.norm_toLp2_mulVec_le_colL2L1Norm_mul_piLp1`,
  `Matrix.l2_opNorm_le_colL2L1Norm`, `Matrix.norm_toLp2_orthonormalCols_mulVec`,
  `Matrix.l2_opNorm_isOrthonormalCols_le_one`, `Matrix.l2_opNorm_orthonormalCols_mul`,
  `Matrix.colL2L1Norm_orthonormalCols_mul`, `Matrix.exists_orthonormalCols_factorization`:
  operator and $(2,1)$-norm bounds and orthonormal-column subspace factorization.
* `Matrix.coveringNumber_l2Op_closedBall_le`, `Matrix.coveringNumber_subspace_l2Op_le`,
  `Matrix.coveringNumber_rank_le_l2Op_le`, `Matrix.log_coveringNumber_rank_le_l2Op_le`,
  `Matrix.log_toNat_coveringNumber_rank_le_l2Op_le`:
  Euclidean operator-norm covering and log-covering number bounds.
* `Matrix.stiefel_one_one_coveringNumber`, `Matrix.closedBall_euclideanSpace_coveringNumber_ge`:
  exact evaluation on $O(1)$ and Euclidean volumetric lower bound.

## References

* Lan V. Truong, *On Generalisation Error Bounds for Transformers*, arXiv:2410.11500 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Matrix

/-! ### 1. Mixed Matrix Norms (`colL2L1Norm`) -/

section MixedNorms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Expression for `Matrix.colL2L1Norm A` as the sum of Euclidean `PiLp 2` column norms. -/
theorem colL2L1Norm_eq_sum_norm_toLp (A : Matrix m n ℝ) :
    A.colL2L1Norm = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ := by
  rw [colL2L1Norm_eq_sum_colL2Norm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colL2Norm_def, rowL2Norm_eq_norm_toLp]
  rfl

/-- Explicit square-root sum formula for `Matrix.colL2L1Norm A`. -/
theorem colL2L1Norm_eq_sum_sqrt (A : Matrix m n ℝ) :
    A.colL2L1Norm = ∑ j : n, Real.sqrt (∑ i : m, A i j ^ 2) := by
  rw [colL2L1Norm_eq_sum_colL2Norm]
  exact Finset.sum_congr rfl fun j _ ↦ A.colL2Norm_eq_sqrt_sum j

/-- Sign invariance of `Matrix.colL2L1Norm`. -/
@[simp]
theorem colL2L1Norm_neg (A : Matrix m n ℝ) : (-A).colL2L1Norm = A.colL2L1Norm := by
  rw [colL2L1Norm_eq_sum_colL2Norm, colL2L1Norm_eq_sum_colL2Norm]
  simp only [colL2Norm_neg]

/-- Positive homogeneity of `Matrix.colL2L1Norm`. -/
@[simp]
theorem colL2L1Norm_smul (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).colL2L1Norm = |c| * A.colL2L1Norm := by
  rw [colL2L1Norm_eq_sum_colL2Norm, colL2L1Norm_eq_sum_colL2Norm, Finset.mul_sum]
  simp only [colL2Norm_smul]

/-- Triangle inequality for `Matrix.colL2L1Norm`. -/
theorem colL2L1Norm_add_le (A B : Matrix m n ℝ) :
    (A + B).colL2L1Norm ≤ A.colL2L1Norm + B.colL2L1Norm := by
  rw [colL2L1Norm_eq_sum_colL2Norm, colL2L1Norm_eq_sum_colL2Norm, colL2L1Norm_eq_sum_colL2Norm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ A.colL2Norm_add_le B j

end MixedNorms

/-! ### 2. Operator Norm Bounds and Orthonormal-Column Factorization -/

section OrthonormalFactorization

/-- Euclidean $\ell_2$ norm is bounded above by the $\ell_1$ norm on finite coordinate vectors. -/
theorem norm_toLp2_le_piLp1 {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 1 x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]
  calc ∑ i : n, |x i| ^ 2
      = ∑ i : n, |x i| * |x i| := Finset.sum_congr rfl fun i _ ↦ sq |x i|
    _ ≤ ∑ i : n, |x i| * (∑ k : n, |x k|) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun k ↦ |x k|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : n, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma norm_toLp2_mulVec_le_sum_abs_mul_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ∑ j : n, |x j| * ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ := by
  have hvec : WithLp.toLp 2 (A *ᵥ x) = ∑ j : n, x j • WithLp.toLp 2 (fun i : m ↦ A i j) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec]
  calc ‖∑ j : n, x j • WithLp.toLp 2 (fun i : m ↦ A i j)‖
      ≤ ∑ j : n, ‖x j • WithLp.toLp 2 (fun i : m ↦ A i j)‖ := norm_sum_le _ _
    _ = ∑ j : n, |x j| * ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ := by
        simp [norm_smul, Real.norm_eq_abs]

/-- Euclidean $\ell_2$ norm of `A *ᵥ x` is bounded by `A.colL2L1Norm * ‖WithLp.toLp 1 x‖`. -/
theorem norm_toLp2_mulVec_le_colL2L1Norm_mul_piLp1 {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ A.colL2L1Norm * ‖WithLp.toLp 1 x‖ := by
  have hx1 : ‖WithLp.toLp 1 x‖ = ∑ k : n, |x k| := by
    rw [PiLp.norm_eq_of_L1]
    simp [Real.norm_eq_abs]
  calc ‖WithLp.toLp 2 (A *ᵥ x)‖
      ≤ ∑ j : n, |x j| * ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ :=
        norm_toLp2_mulVec_le_sum_abs_mul_col A x
    _ ≤ ∑ j : n, ‖WithLp.toLp 1 x‖ * ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [hx1]
        exact Finset.single_le_sum (f := fun k ↦ |x k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
    _ = (∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖) * ‖WithLp.toLp 1 x‖ := by
        rw [← Finset.mul_sum, mul_comm]
    _ = A.colL2L1Norm * ‖WithLp.toLp 1 x‖ := by rw [colL2L1Norm_eq_sum_norm_toLp]

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm `‖A‖` is bounded above by the mixed $(2,1)$ column norm
`A.colL2L1Norm`. -/
theorem l2_opNorm_le_colL2L1Norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ A.colL2L1Norm := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (colL2L1Norm_nonneg A) fun x ↦ ?_
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ A.colL2L1Norm * ‖x‖
  calc ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖
      ≤ ∑ j : n, |x.ofLp j| * ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ :=
        norm_toLp2_mulVec_le_sum_abs_mul_col A x.ofLp
    _ ≤ ∑ j : n, ‖x‖ * ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    _ = (∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]
    _ = A.colL2L1Norm * ‖x‖ := by rw [colL2L1Norm_eq_sum_norm_toLp]

/-- Left multiplication by a matrix with orthonormal columns preserves the Euclidean $\ell_2$
norm of vectors. -/
theorem norm_toLp2_orthonormalCols_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) (x : n → ℝ) :
    ‖WithLp.toLp 2 (U *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hgram : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hdot : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
    calc (U *ᵥ x) ⬝ᵥ (U *ᵥ x)
        = (U *ᵥ x) ᵥ* U ⬝ᵥ x := dotProduct_mulVec (U *ᵥ x) U x
      _ = (Uᵀ *ᵥ (U *ᵥ x)) ⬝ᵥ x := by rw [mulVec_transpose]
      _ = ((Uᵀ * U) *ᵥ x) ⬝ᵥ x := by rw [mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hgram, one_mulVec]
  simpa only [dotProduct, sq] using hdot

open scoped Matrix.Norms.L2Operator in
/-- Every matrix with orthonormal columns has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_isOrthonormalCols_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) : ‖U‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖WithLp.toLp 2 (U *ᵥ x.ofLp)‖ ≤ 1 * ‖x‖
  rw [norm_toLp2_orthonormalCols_mulVec hU x.ofLp, one_mul]

open scoped Matrix.Norms.L2Operator in
/-- Left multiplication by a matrix with orthonormal columns preserves the Euclidean operator
norm. -/
theorem l2_opNorm_orthonormalCols_mul {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols)
    (A : Matrix n p ℝ) : ‖U * A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    change ‖WithLp.toLp 2 ((U * A) *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖
    rw [← mulVec_mulVec, norm_toLp2_orthonormalCols_mulVec hU]
    exact A.l2_opNorm_mulVec x
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (U * A)) fun x ↦ ?_
    change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖U * A‖ * ‖x‖
    rw [← norm_toLp2_orthonormalCols_mulVec hU, mulVec_mulVec]
    exact (U * A).l2_opNorm_mulVec x

/-- Left multiplication by a matrix with orthonormal columns preserves `Matrix.colL2L1Norm`. -/
theorem colL2L1Norm_orthonormalCols_mul {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) (A : Matrix n p ℝ) :
    (U * A).colL2L1Norm = A.colL2L1Norm := by
  rw [colL2L1Norm_eq_sum_norm_toLp, colL2L1Norm_eq_sum_norm_toLp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (fun i : m ↦ (U * A) i j) = U *ᵥ (fun l : n ↦ A l j) := by
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, norm_toLp2_orthonormalCols_mulVec hU]

open scoped Matrix.Norms.L2Operator in
/-- **Orthonormal-column subspace factorization**: for any submodule
`V : Submodule ℝ (EuclideanSpace ℝ k)` of dimension `r`, there exists an orthonormal-column
matrix `U : Matrix k (Fin r) ℝ` such that every `W : Matrix k d ℝ` with columns
in `V` factors as `W = U * (Uᵀ * W)` with `‖Uᵀ * W‖ = ‖W‖` and
`(Uᵀ * W).colL2L1Norm = W.colL2L1Norm`, and conversely `U * A` has all columns in `V` for every
`A : Matrix (Fin r) d ℝ`. -/
theorem exists_orthonormalCols_factorization {k d : Type*} [Fintype k] [Fintype d] [DecidableEq d]
    {r : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ k)) (hr : Module.finrank ℝ V = r) :
    ∃ U : Matrix k (Fin r) ℝ,
      U.IsOrthonormalCols ∧
      (∀ W : Matrix k d ℝ,
        (∀ j : d, WithLp.toLp 2 (fun i : k ↦ W i j) ∈ V) →
          W = U * (Uᵀ * W) ∧ ‖Uᵀ * W‖ = ‖W‖ ∧ (Uᵀ * W).colL2L1Norm = W.colL2L1Norm) ∧
      (∀ A : Matrix (Fin r) d ℝ,
        ∀ j : d, WithLp.toLp 2 (fun i : k ↦ (U * A) i j) ∈ V) := by
  let b : OrthonormalBasis (Fin r) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hr)
  let U : Matrix k (Fin r) ℝ := Matrix.of fun i l ↦ (b l : EuclideanSpace ℝ k).ofLp i
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext l₁ l₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ i : k, Uᵀ l₁ i * U i l₂ = ⟪b l₁, b l₂⟫_ℝ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [U, RCLike.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal l₁ l₂]
  have hcol : ∀ (A : Matrix (Fin r) d ℝ) (j : d),
      WithLp.toLp 2 (fun i : k ↦ (U * A) i j) ∈ V := by
    intro A j
    have heq : WithLp.toLp 2 (fun i : k ↦ (U * A) i j) =
        ∑ l : Fin r, A l j • (b l : EuclideanSpace ℝ k) := by
      ext i
      simp [U, Matrix.mul_apply, mul_comm]
    rw [heq]
    exact V.sum_mem fun l _ ↦ V.smul_mem (A l j) (b l).property
  have hfac : ∀ W : Matrix k d ℝ,
      (∀ j : d, WithLp.toLp 2 (fun i : k ↦ W i j) ∈ V) →
        W = U * (Uᵀ * W) ∧ ‖Uᵀ * W‖ = ‖W‖ ∧ (Uᵀ * W).colL2L1Norm = W.colL2L1Norm := by
    intro W hW
    have hWeq : W = U * (Uᵀ * W) := by
      ext i j
      let w : V := ⟨WithLp.toLp 2 (fun r₀ : k ↦ W r₀ j), hW j⟩
      have hrepr : ∀ l : Fin r, (Uᵀ * W) l j = b.repr w l := by
        intro l
        rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, PiLp.inner_apply,
          Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
        simp [U, w, RCLike.inner_apply, mul_comm]
      have hsum : (∑ l : Fin r, b.repr w l • b l : V) = w := b.sum_repr w
      have hcoe : (∑ l : Fin r, b.repr w l • (b l : EuclideanSpace ℝ k)) =
          WithLp.toLp 2 (fun r₀ : k ↦ W r₀ j) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum
      have hi : (∑ l : Fin r, b.repr w l • (b l : EuclideanSpace ℝ k)).ofLp i = W i j := by
        simpa only [WithLp.ofLp_toLp] using congrFun (congrArg WithLp.ofLp hcoe) i
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hi
      rw [Matrix.mul_apply, ← hi]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hrepr l, mul_comm]
      rfl
    refine ⟨hWeq, ?_, ?_⟩
    · conv_rhs => rw [hWeq]
      exact (l2_opNorm_orthonormalCols_mul hU (Uᵀ * W)).symm
    · conv_rhs => rw [hWeq]
      exact (colL2L1Norm_orthonormalCols_mul hU (Uᵀ * W)).symm
  exact ⟨U, hU, hfac, hcol⟩

end OrthonormalFactorization

/-! ### 3. Operator-Norm Covering Number Bounds -/

section CoveringNumbers

open scoped Matrix.Norms.L2Operator

/-- Haar volume-packing internal covering number bound for closed Euclidean operator-norm balls
in `Matrix m n ℝ`. -/
theorem coveringNumber_l2Op_closedBall_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R : ℝ} (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (Metric.closedBall (0 : Matrix m n ℝ) R) ≤
      (Nat.floor ((2 * R / (ε : ℝ) + 1) ^ (Fintype.card m * Fintype.card n)) : ℕ∞) := by
  have hcov := SoftplusNetwork.coveringNumber_le_of_subset_closedBall
    (E := Matrix m n ℝ) hR Set.Subset.rfl hε
  have hfin : Module.finrank ℝ (Matrix m n ℝ) = Fintype.card m * Fintype.card n := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
  rwa [hfin] at hcov

/-- Internal Euclidean operator-norm covering bound for matrices in `Matrix k d ℝ`
with operator norm at most `Bw` and columns in an `r`-dimensional subspace `V`. -/
theorem coveringNumber_subspace_l2Op_le {k d : Type*} [Fintype k] [Fintype d] [DecidableEq d]
    {r : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ k)) (hr : Module.finrank ℝ V = r)
    {Bw : ℝ} (hBw : 0 ≤ Bw) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε
        {W : Matrix k d ℝ |
          (∀ j : d, WithLp.toLp 2 (fun i : k ↦ W i j) ∈ V) ∧ ‖W‖ ≤ Bw} ≤
      (Nat.floor ((2 * Bw / (ε : ℝ) + 1) ^ (r * Fintype.card d)) : ℕ∞) := by
  obtain ⟨U, hU, hfac, hcol⟩ := exists_orthonormalCols_factorization (d := d) V hr
  let f : Matrix (Fin r) d ℝ → Matrix k d ℝ := fun A ↦ U * A
  let B : Set (Matrix (Fin r) d ℝ) := Metric.closedBall 0 Bw
  let S : Set (Matrix k d ℝ) :=
    {W : Matrix k d ℝ |
      (∀ j : d, WithLp.toLp 2 (fun i : k ↦ W i j) ∈ V) ∧ ‖W‖ ≤ Bw}
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun A₁ A₂ ↦ ?_
    simp only [f, dist_eq_norm, ← Matrix.mul_sub]
    exact l2_opNorm_orthonormalCols_mul hU (A₁ - A₂)
  have hS_eq : S = f '' B := by
    ext W
    constructor
    · rintro ⟨hWV, hWBw⟩
      obtain ⟨hWeq, hWnorm, _⟩ := hfac W hWV
      refine ⟨Uᵀ * W, ?_, hWeq.symm⟩
      rw [Metric.mem_closedBall, dist_zero_right, hWnorm]
      exact hWBw
    · rintro ⟨A, hAB, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hAB
      refine ⟨hcol A, ?_⟩
      rw [l2_opNorm_orthonormalCols_mul hU A]
      exact hAB
  change Metric.coveringNumber ε S ≤ _
  rw [hS_eq, hf_iso.coveringNumber_image]
  simpa [Fintype.card_fin] using coveringNumber_l2Op_closedBall_le (m := Fin r) (n := d) hBw hε

private def embedCols {k r : ℕ} (_ : r ≤ k) : Matrix (Fin k) (Fin r) ℝ :=
  Matrix.of fun i l ↦ if i.val = l.val then 1 else 0

private lemma embedCols_isOrthonormalCols {k r : ℕ} (hrk : r ≤ k) :
    (embedCols hrk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext l₁ l₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlt : l₁.val < k := lt_of_lt_of_le l₁.isLt hrk
  rw [Finset.sum_eq_single ⟨l₁.val, hlt⟩]
  · simp only [embedCols, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, one_mul]
    by_cases h : l₁ = l₂
    · subst h; simp
    · have hne : l₁.val ≠ l₂.val := fun heq ↦ h (Fin.ext heq)
      simp [h, hne]
  · intro i _ hi
    have hne : i.val ≠ l₁.val := fun heq ↦ hi (Fin.ext heq)
    simp [embedCols, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma l2_opNorm_embedCols_le_one {k r : ℕ} (hrk : r ≤ k) : ‖embedCols hrk‖ ≤ 1 :=
  l2_opNorm_isOrthonormalCols_le_one (embedCols_isOrthonormalCols hrk)

private def skewSymmEmbed {k r : ℕ} (hrk : r ≤ k) (X : Matrix (Fin (k - r)) (Fin r) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  let e : Fin r ⊕ Fin (k - r) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))
  (Matrix.fromBlocks 0 (-Xᵀ) X 0).submatrix e.symm e.symm

private lemma skewSymmEmbed_transpose {k r : ℕ} (hrk : r ≤ k)
    (X : Matrix (Fin (k - r)) (Fin r) ℝ) :
    (skewSymmEmbed hrk X)ᵀ = -skewSymmEmbed hrk X := by
  simp only [skewSymmEmbed, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_transpose]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.neg_apply]
  cases _ : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))).symm i <;>
    cases _ : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))).symm j <;>
    simp

private lemma skewSymmEmbed_sub {k r : ℕ} (hrk : r ≤ k)
    (X Y : Matrix (Fin (k - r)) (Fin r) ℝ) :
    skewSymmEmbed hrk X - skewSymmEmbed hrk Y = skewSymmEmbed hrk (X - Y) := by
  ext i j
  simp only [skewSymmEmbed, Matrix.sub_apply, Matrix.submatrix_apply]
  cases _ : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))).symm i <;>
    cases _ : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))).symm j <;>
    simp [sub_eq_add_neg, add_comm]

private lemma l2_opNorm_skewSymmEmbed_le {k r : ℕ} (hrk : r ≤ k)
    (X : Matrix (Fin (k - r)) (Fin r) ℝ) :
    ‖skewSymmEmbed hrk X‖ ≤ ‖X‖ := by
  let e : Fin r ⊕ Fin (k - r) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v ↦ ?_
  let v₁ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun a : Fin r ↦ v.ofLp (e (Sum.inl a)))
  let v₂ : EuclideanSpace ℝ (Fin (k - r)) :=
    WithLp.toLp 2 (fun b : Fin (k - r) ↦ v.ofLp (e (Sum.inr b)))
  have hv_sq : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin k, ‖v.ofLp i‖ ^ 2 =
        ∑ x : Fin r ⊕ Fin (k - r), ‖v.ofLp (e x)‖ ^ 2 :=
      Fintype.sum_equiv e.symm _ _ fun i ↦ by simp
    rw [hsum, Fintype.sum_sum_type]
  let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (skewSymmEmbed hrk X *ᵥ v.ofLp)
  have hw_inl : ∀ a : Fin r, w.ofLp (e (Sum.inl a)) = -(Xᵀ *ᵥ v₂.ofLp) a := by
    intro a
    dsimp only [w]
    rw [WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, skewSymmEmbed]
    have hsum : ∑ j : Fin k,
        (Matrix.fromBlocks 0 (-Xᵀ) X 0).submatrix e.symm e.symm (e (Sum.inl a)) j * v.ofLp j =
        ∑ x : Fin r ⊕ Fin (k - r),
          (Matrix.fromBlocks 0 (-Xᵀ) X 0) (Sum.inl a) x * v.ofLp (e x) := by
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
      simp [e]
    rw [hsum, Fintype.sum_sum_type]
    simp [v₂]
  have hw_inr : ∀ b : Fin (k - r), w.ofLp (e (Sum.inr b)) = (X *ᵥ v₁.ofLp) b := by
    intro b
    dsimp only [w]
    rw [WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, skewSymmEmbed]
    have hsum : ∑ j : Fin k,
        (Matrix.fromBlocks 0 (-Xᵀ) X 0).submatrix e.symm e.symm (e (Sum.inr b)) j * v.ofLp j =
        ∑ x : Fin r ⊕ Fin (k - r),
          (Matrix.fromBlocks 0 (-Xᵀ) X 0) (Sum.inr b) x * v.ofLp (e x) := by
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
      simp [e]
    rw [hsum, Fintype.sum_sum_type]
    simp [v₁]
  have hw_sq : ‖w‖ ^ 2 = ‖WithLp.toLp 2 (Xᵀ *ᵥ v₂.ofLp)‖ ^ 2 +
      ‖WithLp.toLp 2 (X *ᵥ v₁.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin k, ‖w.ofLp i‖ ^ 2 =
        ∑ x : Fin r ⊕ Fin (k - r), ‖w.ofLp (e x)‖ ^ 2 :=
      Fintype.sum_equiv e.symm _ _ fun i ↦ by simp
    rw [hsum, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hw_inl a]
      simp
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hw_inr b]
  have hXT : ‖Xᵀ‖ = ‖X‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose X
  have hn1 : ‖WithLp.toLp 2 (Xᵀ *ᵥ v₂.ofLp)‖ ≤ ‖X‖ * ‖v₂‖ := by
    rw [← hXT]
    exact Xᵀ.l2_opNorm_mulVec v₂
  have hn2 : ‖WithLp.toLp 2 (X *ᵥ v₁.ofLp)‖ ≤ ‖X‖ * ‖v₁‖ := X.l2_opNorm_mulVec v₁
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg X) (norm_nonneg v))).mp ?_
  change ‖w‖ ^ 2 ≤ (‖X‖ * ‖v‖) ^ 2
  rw [hw_sq, mul_pow, hv_sq]
  have hsq1 : ‖WithLp.toLp 2 (Xᵀ *ᵥ v₂.ofLp)‖ ^ 2 ≤ (‖X‖ * ‖v₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn1 2
  have hsq2 : ‖WithLp.toLp 2 (X *ᵥ v₁.ofLp)‖ ^ 2 ≤ (‖X‖ * ‖v₁‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn2 2
  nlinarith

private lemma exists_inv_one_add_of_skew {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : Mᵀ = -M) :
    ∃ N : Matrix (Fin k) (Fin k) ℝ, (1 + M) * N = 1 ∧ N * (1 + M) = 1 ∧ ‖N‖ ≤ 1 := by
  have hinj : Function.Injective (1 + M).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec] at hx
    have hdot_skew : x ⬝ᵥ (M *ᵥ x) = 0 := by
      have h1 : x ⬝ᵥ (M *ᵥ x) = -(x ⬝ᵥ (M *ᵥ x)) := by
        calc x ⬝ᵥ (M *ᵥ x)
            = (Mᵀ *ᵥ x) ⬝ᵥ x := by rw [dotProduct_mulVec, mulVec_transpose]
          _ = (-M *ᵥ x) ⬝ᵥ x := by rw [hM]
          _ = -(M *ᵥ x ⬝ᵥ x) := by rw [Matrix.neg_mulVec, neg_dotProduct]
          _ = -(x ⬝ᵥ (M *ᵥ x)) := by rw [dotProduct_comm]
      linarith
    have hdot : x ⬝ᵥ x = 0 := by
      have h0 : x ⬝ᵥ (x + M *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
      rw [dotProduct_add, hdot_skew, add_zero] at h0
      exact h0
    ext i
    have hsum : ∑ j : Fin k, x j ^ 2 = 0 := by
      simpa only [dotProduct, sq] using hdot
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp hsum i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hsurj : Function.Surjective (1 + M).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofBijective (1 + M).mulVecLin ⟨hinj, hsurj⟩
  let N : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : (1 + M) * N = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    refine LinearMap.ext_iff.mpr fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, N, LinearMap.mulVecLin_toMatrix']
    exact e.apply_symm_apply x
  have hNM : N * (1 + M) = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    refine LinearMap.ext_iff.mpr fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, N, LinearMap.mulVecLin_toMatrix']
    exact e.symm_apply_apply x
  have hNnorm : ‖N‖ ≤ 1 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    let z : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (N *ᵥ y.ofLp)
    have hMz : (1 + M) *ᵥ z.ofLp = y.ofLp := by
      change (1 + M) *ᵥ (N *ᵥ y.ofLp) = y.ofLp
      rw [mulVec_mulVec, hMN, one_mulVec]
    have hdot_skew : z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) = 0 := by
      have h1 : z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) = -(z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) := by
        calc z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)
            = (Mᵀ *ᵥ z.ofLp) ⬝ᵥ z.ofLp := by rw [dotProduct_mulVec, mulVec_transpose]
          _ = (-M *ᵥ z.ofLp) ⬝ᵥ z.ofLp := by rw [hM]
          _ = -(M *ᵥ z.ofLp ⬝ᵥ z.ofLp) := by rw [Matrix.neg_mulVec, neg_dotProduct]
          _ = -(z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) := by rw [dotProduct_comm]
      linarith
    have hnorm_sq : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hy_eq : ‖y‖ ^ 2 = (z.ofLp + M *ᵥ z.ofLp) ⬝ᵥ (z.ofLp + M *ᵥ z.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]
        have heq : y.ofLp = z.ofLp + M *ᵥ z.ofLp := by
          rw [← hMz, Matrix.add_mulVec, Matrix.one_mulVec]
        rw [heq]
        simp only [dotProduct, Real.norm_eq_abs, sq_abs]
        simp only [sq]
      rw [hy_eq, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_comm (M *ᵥ z.ofLp) z.ofLp, hdot_skew, EuclideanSpace.norm_sq_eq]
      have hnonneg : 0 ≤ (M *ᵥ z.ofLp) ⬝ᵥ (M *ᵥ z.ofLp) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hz_eq : ∑ i : Fin k, ‖z.ofLp i‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
        simp only [dotProduct, Real.norm_eq_abs, sq_abs]
        simp only [sq]
      linarith
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  exact ⟨N, hMN, hNM, hNnorm⟩

private def cayleyOfSkew {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : Mᵀ = -M) :
    Matrix (Fin k) (Fin k) ℝ :=
  (1 - M) * (exists_inv_one_add_of_skew hM).choose

private lemma cayleyOfSkew_spec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : Mᵀ = -M) :
    (cayleyOfSkew hM).IsOrthonormalCols ∧ (1 + M) * cayleyOfSkew hM = 1 - M := by
  let N := (exists_inv_one_add_of_skew hM).choose
  have hN := (exists_inv_one_add_of_skew hM).choose_spec
  have hQeq : cayleyOfSkew hM = (1 - M) * N := rfl
  have hcomm : (1 + M) * (1 - M) = (1 - M) * (1 + M) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have hmul : (1 + M) * cayleyOfSkew hM = 1 - M := by
    rw [hQeq, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hN.1, Matrix.mul_one]
  have horth : (cayleyOfSkew hM).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have h1MT : (1 + M)ᵀ = 1 - M := by
      rw [Matrix.transpose_add, Matrix.transpose_one, hM, sub_eq_add_neg]
    have h1mMT : (1 - M)ᵀ = 1 + M := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hM, sub_neg_eq_add]
    have hNT : Nᵀ * (1 - M) = 1 := by
      have ht := congrArg Matrix.transpose hN.1
      rwa [Matrix.transpose_mul, Matrix.transpose_one, h1MT] at ht
    calc (cayleyOfSkew hM)ᵀ * cayleyOfSkew hM
        = (Nᵀ * (1 - M)ᵀ) * ((1 - M) * N) := by simp only [hQeq, Matrix.transpose_mul]
      _ = Nᵀ * ((1 + M) * (1 - M)) * N := by rw [h1mMT]; simp only [Matrix.mul_assoc]
      _ = Nᵀ * ((1 - M) * (1 + M)) * N := by rw [hcomm]
      _ = (Nᵀ * (1 - M)) * ((1 + M) * N) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hNT, hN.1, Matrix.mul_one]
  exact ⟨horth, hmul⟩

private lemma exists_cayley_polar_factorization {k r : ℕ} (hrk : r ≤ k)
    (U : Matrix (Fin k) (Fin r) ℝ) (hU : U.IsOrthonormalCols) :
    ∃ (X : Matrix (Fin (k - r)) (Fin r) ℝ) (G : Matrix (Fin r) (Fin r) ℝ),
      ‖X‖ ≤ 1 ∧ G ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      ∃ (Q : Matrix (Fin k) (Fin k) ℝ),
        Q.IsOrthonormalCols ∧
        (1 + skewSymmEmbed hrk X) * Q = 1 - skewSymmEmbed hrk X ∧
        U = (Q * embedCols hrk) * G := by
  let e : Fin r ⊕ Fin (k - r) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))
  let B : Matrix (Fin r) (Fin r) ℝ := U.submatrix (e ∘ Sum.inl) id
  let C : Matrix (Fin (k - r)) (Fin r) ℝ := U.submatrix (e ∘ Sum.inr) id
  have hBC_gram : Bᵀ * B + Cᵀ * C = 1 := by
    have hUgram : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
    ext l₁ l₂
    have hentry := congrFun (congrFun hUgram l₁) l₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hentry
    have hsum : ∑ i : Fin k, U i l₁ * U i l₂ =
        ∑ x : Fin r ⊕ Fin (k - r), U (e x) l₁ * U (e x) l₂ :=
      Fintype.sum_equiv e.symm _ _ fun i ↦ by simp
    rw [hsum, Fintype.sum_sum_type] at hentry
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, B, C,
      Matrix.submatrix_apply, Function.comp_apply, id_eq] using hentry
  have hC_norm : ‖C‖ ≤ 1 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    change ‖WithLp.toLp 2 (C *ᵥ v.ofLp)‖ ≤ ‖v‖
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hU_norm : ‖WithLp.toLp 2 (U *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_toLp2_orthonormalCols_mulVec hU v.ofLp]
    rw [← hU_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin k, ‖(WithLp.toLp 2 (U *ᵥ v.ofLp)).ofLp i‖ ^ 2 =
        ∑ x : Fin r ⊕ Fin (k - r), ‖(U *ᵥ v.ofLp) (e x)‖ ^ 2 :=
      Fintype.sum_equiv e.symm _ _ fun i ↦ by simp
    rw [hsum, Fintype.sum_sum_type]
    have hCv : ∀ b : Fin (k - r), (C *ᵥ v.ofLp) b = (U *ᵥ v.ofLp) (e (Sum.inr b)) := by
      intro b
      simp [C, Matrix.mulVec, dotProduct]
    have hle : ∑ b : Fin (k - r), ‖(WithLp.toLp 2 (C *ᵥ v.ofLp)).ofLp b‖ ^ 2 ≤
        ∑ b : Fin (k - r), ‖(U *ᵥ v.ofLp) (e (Sum.inr b))‖ ^ 2 := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      simp [hCv b]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r)))
      (fun a _ ↦ sq_nonneg ‖(U *ᵥ v.ofLp) (e (Sum.inl a))‖)]
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD B
  rcases hD with ⟨hDU, hDV, hDs, _, hBeq⟩
  have hDU_gram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hDU
  have hDU_mul : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hDU
  have hDV_gram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hDV
  have hDV_mul : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hDV
  let σ : Fin r → ℝ := D.s ∘ Fin.cast (min_self r).symm
  have hσ_nonneg : ∀ i : Fin r, 0 ≤ σ i := fun i ↦ hDs _
  have hsigma : D.sigmaMatrix = Matrix.diagonal σ := by
    ext i j
    simp only [FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply, σ, Function.comp_apply]
    split_ifs with h1 h2 h2
    · congr 1
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · rfl
  let S : Matrix (Fin r) (Fin r) ℝ := D.U * Matrix.diagonal σ * D.Uᵀ
  let G : Matrix (Fin r) (Fin r) ℝ := D.U * D.Vᵀ
  let invOneAddS : Matrix (Fin r) (Fin r) ℝ :=
    D.U * Matrix.diagonal (fun i ↦ (1 + σ i)⁻¹) * D.Uᵀ
  have hG_orth : G ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    calc G * Gᵀ = (D.U * D.Vᵀ) * (D.V * D.Uᵀ) := by
          simp [G, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = D.U * (D.Vᵀ * D.V) * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDV_gram, Matrix.mul_one, hDU_mul]
  have hG_gram : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hG_orth
  have hG_mul : G * Gᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hG_orth
  have hB_SG : B = S * G := by
    calc B = D.U * Matrix.diagonal σ * D.Vᵀ := by rw [hBeq, FullSVD.eval_def, hsigma]
      _ = D.U * Matrix.diagonal σ * (D.Uᵀ * D.U) * D.Vᵀ := by rw [hDU_gram, Matrix.mul_one]
      _ = S * G := by simp only [S, G, Matrix.mul_assoc]
  have hS_symm : Sᵀ = S := by
    simp [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hinvS_symm : invOneAddSᵀ = invOneAddS := by
    simp [invOneAddS, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hinvS_mul : invOneAddS * (1 + S) = 1 := by
    have h1S : 1 + S = D.U * Matrix.diagonal (fun i ↦ 1 + σ i) * D.Uᵀ := by
      calc 1 + S = D.U * (1 : Matrix (Fin r) (Fin r) ℝ) * D.Uᵀ +
            D.U * Matrix.diagonal σ * D.Uᵀ := by rw [Matrix.mul_one, hDU_mul]
        _ = D.U * (1 + Matrix.diagonal σ) * D.Uᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
        _ = D.U * Matrix.diagonal (fun i ↦ 1 + σ i) * D.Uᵀ := by
            congr 2; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    rw [h1S]
    calc (D.U * Matrix.diagonal (fun i ↦ (1 + σ i)⁻¹) * D.Uᵀ) *
            (D.U * Matrix.diagonal (fun i ↦ 1 + σ i) * D.Uᵀ)
        = D.U * Matrix.diagonal (fun i ↦ (1 + σ i)⁻¹) * (D.Uᵀ * D.U) *
            Matrix.diagonal (fun i ↦ 1 + σ i) * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal (fun i ↦ (1 + σ i)⁻¹) * Matrix.diagonal (fun i ↦ 1 + σ i)) *
            D.Uᵀ := by rw [hDU_gram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * 1 * D.Uᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with h
            · subst h
              exact inv_mul_cancel₀ (by linarith [hσ_nonneg i])
            · rfl
      _ = 1 := by rw [Matrix.mul_one, hDU_mul]
  have hinvS_norm : ‖invOneAddS‖ ≤ 1 := by
    have hDU_norm : ‖D.U‖ ≤ 1 := by
      have horth : D.U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hDU_gram
      exact l2_opNorm_isOrthonormalCols_le_one horth
    have hDUT_norm : ‖D.Uᵀ‖ ≤ 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose D.U).le.trans hDU_norm
    have hdiag_norm : ‖Matrix.diagonal (fun i ↦ (1 + σ i)⁻¹)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [hσ_nonneg i]))]
      exact inv_le_one_of_one_le₀ (by linarith [hσ_nonneg i])
    calc ‖invOneAddS‖
        ≤ ‖D.U * Matrix.diagonal (fun i ↦ (1 + σ i)⁻¹)‖ * ‖D.Uᵀ‖ := l2_opNorm_mul _ _
      _ ≤ (‖D.U‖ * ‖Matrix.diagonal (fun i ↦ (1 + σ i)⁻¹)‖) * ‖D.Uᵀ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by ring
  let Ctilde : Matrix (Fin (k - r)) (Fin r) ℝ := C * Gᵀ
  have hCtilde_norm : ‖Ctilde‖ ≤ 1 := by
    have hGT_norm : ‖Gᵀ‖ ≤ 1 := by
      have horth : Gᵀ.IsOrthonormalCols := by
        rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
        exact hG_mul
      exact l2_opNorm_isOrthonormalCols_le_one horth
    calc ‖Ctilde‖ ≤ ‖C‖ * ‖Gᵀ‖ := l2_opNorm_mul C Gᵀ
      _ ≤ 1 * 1 := mul_le_mul hC_norm hGT_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hSCtilde : S * S + Ctildeᵀ * Ctilde = 1 := by
    have h1 : Bᵀ * B = Gᵀ * (S * S) * G := by
      rw [hB_SG, Matrix.transpose_mul, hS_symm]
      simp only [Matrix.mul_assoc]
    have h2 : Ctildeᵀ * Ctilde = G * (Cᵀ * C) * Gᵀ := by
      simp only [Ctilde, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    calc S * S + Ctildeᵀ * Ctilde
        = (G * Gᵀ) * (S * S) * (G * Gᵀ) + G * (Cᵀ * C) * Gᵀ := by
          rw [hG_mul, Matrix.one_mul, Matrix.mul_one, h2]
      _ = G * (Gᵀ * (S * S) * G + Cᵀ * C) * Gᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = G * (Bᵀ * B + Cᵀ * C) * Gᵀ := by rw [h1]
      _ = 1 := by rw [hBC_gram, Matrix.mul_one, hG_mul]
  let X : Matrix (Fin (k - r)) (Fin r) ℝ := -Ctilde * invOneAddS
  have hX_norm : ‖X‖ ≤ 1 := by
    have hX_eq : X = -(Ctilde * invOneAddS) := by simp [X]
    calc ‖X‖ = ‖-(Ctilde * invOneAddS)‖ := by rw [hX_eq]
      _ = ‖Ctilde * invOneAddS‖ := norm_neg _
      _ ≤ ‖Ctilde‖ * ‖invOneAddS‖ := l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hCtilde_norm hinvS_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let M : Matrix (Fin k) (Fin k) ℝ := skewSymmEmbed hrk X
  let N := (exists_inv_one_add_of_skew (skewSymmEmbed_transpose hrk X)).choose
  have hN := (exists_inv_one_add_of_skew (skewSymmEmbed_transpose hrk X)).choose_spec
  have hMN : (1 + M) * N = 1 := hN.1
  have hNM : N * (1 + M) = 1 := hN.2.1
  let Q : Matrix (Fin k) (Fin k) ℝ := cayleyOfSkew (skewSymmEmbed_transpose hrk X)
  obtain ⟨hQ_orth, hQ_eq⟩ := cayleyOfSkew_spec (skewSymmEmbed_transpose hrk X)
  have hcomm : (1 + M) * (1 - M) = (1 - M) * (1 + M) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  let Utilde : Matrix (Fin k) (Fin r) ℝ := U * Gᵀ
  have hUtilde_inl : ∀ (a : Fin r) (l : Fin r), Utilde (e (Sum.inl a)) l = S a l := by
    intro a l
    have h1 : (Utilde.submatrix (e ∘ Sum.inl) id) a l = (B * Gᵀ) a l := rfl
    have h2 : B * Gᵀ = S := by rw [hB_SG, Matrix.mul_assoc, hG_mul, Matrix.mul_one]
    simpa only [Matrix.submatrix_apply, Function.comp_apply, id_eq, h2] using h1
  have hUtilde_inr : ∀ (b : Fin (k - r)) (l : Fin r), Utilde (e (Sum.inr b)) l = Ctilde b l := by
    intro b l
    rfl
  have he_inl : ∀ a' : Fin r, (e (Sum.inl a')).val = a'.val := fun _ ↦ rfl
  have he_inr : ∀ b' : Fin (k - r), (e (Sum.inr b')).val = r + b'.val := fun _ ↦ rfl
  have hemb_inl : ∀ (a' l : Fin r),
      embedCols hrk (e (Sum.inl a')) l = (1 : Matrix (Fin r) (Fin r) ℝ) a' l := by
    intro a' l
    simp only [embedCols, Matrix.of_apply, he_inl, Matrix.one_apply, Fin.ext_iff]
  have hemb_inr : ∀ (b' : Fin (k - r)) (l : Fin r), embedCols hrk (e (Sum.inr b')) l = 0 := by
    intro b' l
    simp only [embedCols, Matrix.of_apply, he_inr]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hkey : (1 + M) * Utilde = (1 - M) * embedCols hrk := by
    ext i l
    obtain ⟨x, rfl⟩ := e.surjective i
    cases x with
    | inl a =>
      have hlhs : ((1 + M) * Utilde : Matrix (Fin k) (Fin r) ℝ) (e (Sum.inl a)) l =
          (1 : Matrix (Fin r) (Fin r) ℝ) a l := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, hUtilde_inl a l, Matrix.mul_apply]
        have hsum : ∑ j : Fin k, M (e (Sum.inl a)) j * Utilde j l =
            ∑ y : Fin r ⊕ Fin (k - r), M (e (Sum.inl a)) (e y) * Utilde (e y) l :=
          Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
        rw [hsum, Fintype.sum_sum_type]
        have hM_inl : ∀ a' : Fin r, M (e (Sum.inl a)) (e (Sum.inl a')) = 0 := by
          intro a'; simp [M, skewSymmEmbed, e]
        have hM_inr : ∀ b' : Fin (k - r), M (e (Sum.inl a)) (e (Sum.inr b')) = -X b' a := by
          intro b'; simp [M, skewSymmEmbed, e]
        simp only [hM_inl, zero_mul, Finset.sum_const_zero, zero_add, hM_inr, hUtilde_inr]
        have hterm : ∑ b' : Fin (k - r), -X b' a * Ctilde b' l =
            (invOneAddS * (1 - S * S)) a l := by
          have hC2 : Ctildeᵀ * Ctilde = 1 - S * S := eq_sub_of_add_eq' hSCtilde
          rw [← hC2, Matrix.mul_apply]
          have hXeq : ∀ b' : Fin (k - r), -X b' a = (invOneAddS * Ctildeᵀ) a b' := by
            intro b'
            have ht : Xᵀ = -invOneAddS * Ctildeᵀ := by
              simp [X, Matrix.transpose_mul, hinvS_symm]
            have hba : -X b' a = (-Xᵀ) a b' := by simp
            rw [hba, ht]
            simp [Matrix.mul_apply]
          calc ∑ b' : Fin (k - r), -X b' a * Ctilde b' l
              = ∑ b' : Fin (k - r), (invOneAddS * Ctildeᵀ) a b' * Ctilde b' l :=
                Finset.sum_congr rfl fun b' _ ↦ by rw [hXeq b']
            _ = (invOneAddS * Ctildeᵀ * Ctilde) a l := by rw [Matrix.mul_apply]
            _ = (invOneAddS * (Ctildeᵀ * Ctilde)) a l := by rw [Matrix.mul_assoc]
        have hid_S : S + invOneAddS * (1 - S * S) = 1 := by
          have hfac : 1 - S * S = (1 + S) * (1 - S) := by
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
            abel
          rw [hfac, ← Matrix.mul_assoc, hinvS_mul, Matrix.one_mul]
          abel
        rw [hterm, ← Matrix.add_apply, hid_S]
      have hrhs : ((1 - M) * embedCols hrk : Matrix (Fin k) (Fin r) ℝ) (e (Sum.inl a)) l =
          (1 : Matrix (Fin r) (Fin r) ℝ) a l := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
        have hsum : ∑ j : Fin k, M (e (Sum.inl a)) j * embedCols hrk j l =
            ∑ y : Fin r ⊕ Fin (k - r), M (e (Sum.inl a)) (e y) * embedCols hrk (e y) l :=
          Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
        rw [hemb_inl a l, hsum, Fintype.sum_sum_type]
        have hM_inl : ∀ a' : Fin r, M (e (Sum.inl a)) (e (Sum.inl a')) = 0 := by
          intro a'; simp [M, skewSymmEmbed, e]
        simp [hM_inl, hemb_inr]
      exact hlhs.trans hrhs.symm
    | inr b =>
      have hlhs : ((1 + M) * Utilde : Matrix (Fin k) (Fin r) ℝ) (e (Sum.inr b)) l = -X b l := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, hUtilde_inr b l, Matrix.mul_apply]
        have hsum : ∑ j : Fin k, M (e (Sum.inr b)) j * Utilde j l =
            ∑ y : Fin r ⊕ Fin (k - r), M (e (Sum.inr b)) (e y) * Utilde (e y) l :=
          Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
        rw [hsum, Fintype.sum_sum_type]
        have hM_inl : ∀ a' : Fin r, M (e (Sum.inr b)) (e (Sum.inl a')) = X b a' := by
          intro a'; simp [M, skewSymmEmbed, e]
        have hM_inr : ∀ b' : Fin (k - r), M (e (Sum.inr b)) (e (Sum.inr b')) = 0 := by
          intro b'; simp [M, skewSymmEmbed, e]
        simp only [hM_inr, zero_mul, Finset.sum_const_zero, add_zero, hM_inl, hUtilde_inl]
        have heq : Ctilde + X * S = -X := by
          rw [add_comm]
          calc X * S + Ctilde
              = (-Ctilde * invOneAddS) * S + Ctilde * (invOneAddS * (1 + S)) := by
                rw [hinvS_mul, Matrix.mul_one]
            _ = -(Ctilde * invOneAddS * S) + (Ctilde * invOneAddS * S + Ctilde * invOneAddS) := by
                rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_add,
                  Matrix.mul_one, add_comm (Ctilde * invOneAddS)]
                simp only [Matrix.mul_assoc]
            _ = Ctilde * invOneAddS :=
                neg_add_cancel_left (Ctilde * invOneAddS * S) (Ctilde * invOneAddS)
            _ = -X := by simp [X]
        rw [← Matrix.mul_apply, ← Matrix.add_apply, heq]
        rfl
      have hrhs : ((1 - M) * embedCols hrk : Matrix (Fin k) (Fin r) ℝ) (e (Sum.inr b)) l =
          -X b l := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
        have hsum : ∑ j : Fin k, M (e (Sum.inr b)) j * embedCols hrk j l =
            ∑ y : Fin r ⊕ Fin (k - r), M (e (Sum.inr b)) (e y) * embedCols hrk (e y) l :=
          Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
        rw [hemb_inr b l, zero_sub, hsum, Fintype.sum_sum_type]
        have hM_inl : ∀ a' : Fin r, M (e (Sum.inr b)) (e (Sum.inl a')) = X b a' := by
          intro a'; simp [M, skewSymmEmbed, e]
        have hM_inr : ∀ b' : Fin (k - r), M (e (Sum.inr b)) (e (Sum.inr b')) = 0 := by
          intro b'; simp [M, skewSymmEmbed, e]
        simp only [hM_inr, zero_mul, Finset.sum_const_zero, add_zero, hM_inl, hemb_inl]
        rw [← Matrix.mul_apply, Matrix.mul_one]
      exact hlhs.trans hrhs.symm
  have hUtilde_eq : Utilde = Q * embedCols hrk := by
    calc Utilde = (N * (1 + M)) * Utilde := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 + M) * Utilde) := by rw [Matrix.mul_assoc]
      _ = N * ((1 - M) * embedCols hrk) := by rw [hkey]
      _ = (N * (1 - M)) * embedCols hrk := by rw [Matrix.mul_assoc]
      _ = ((1 - M) * N) * embedCols hrk := by
          have hcommN : N * (1 - M) = (1 - M) * N := by
            calc N * (1 - M) = N * (1 - M) * ((1 + M) * N) := by rw [hMN, Matrix.mul_one]
              _ = N * ((1 - M) * (1 + M)) * N := by simp only [Matrix.mul_assoc]
              _ = N * ((1 + M) * (1 - M)) * N := by rw [hcomm]
              _ = (N * (1 + M)) * (1 - M) * N := by simp only [Matrix.mul_assoc]
              _ = (1 - M) * N := by rw [hNM, Matrix.one_mul]
          rw [hcommN]
      _ = Q * embedCols hrk := rfl
  have hU_eq : U = (Q * embedCols hrk) * G := by
    calc U = U * (Gᵀ * G) := by rw [hG_gram, Matrix.mul_one]
      _ = Utilde * G := by rw [← Matrix.mul_assoc]
      _ = (Q * embedCols hrk) * G := by rw [hUtilde_eq]
  exact ⟨X, G, hX_norm, hG_orth, Q, hQ_orth, hQ_eq, hU_eq⟩

private lemma exists_rank_le_factorization {k d r : ℕ} (h1 : 1 ≤ r) (hrd : r ≤ d) (hrk : r ≤ k)
    {Bw : ℝ} (hBw : 0 < Bw) {W : Matrix (Fin k) (Fin d) ℝ}
    (hWrank : W.rank ≤ r) (hWnorm : ‖W‖ ≤ Bw) :
    ∃ (X : Matrix (Fin (k - r)) (Fin r) ℝ) (A : Matrix (Fin r) (Fin d) ℝ)
      (Q : Matrix (Fin k) (Fin k) ℝ),
      ‖X‖ ≤ 1 ∧ ‖A‖ ≤ Bw ∧ Q.IsOrthonormalCols ∧
      (1 + skewSymmEmbed hrk X) * Q = 1 - skewSymmEmbed hrk X ∧
      W = (Q * embedCols hrk) * A := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD W
  have hrmin : r ≤ min k d := le_min hrk hrd
  let U₀ : Matrix (Fin k) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hrmin)
  let V₀ : Matrix (Fin d) (Fin r) ℝ := D.V.submatrix id (Fin.castLE hrmin)
  let s₀ : Fin r → ℝ := fun l ↦ D.s (Fin.castLE hrmin l)
  have hU₀ : U₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hDU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
    have hab := congrFun (congrFun hDU (Fin.castLE hrmin a)) (Fin.castLE hrmin b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hrmin).eq_iff] using hab
  have hV₀ : V₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hDV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
    have hab := congrFun (congrFun hDV (Fin.castLE hrmin a)) (Fin.castLE hrmin b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V₀, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hrmin).eq_iff] using hab
  have hWeq : W = U₀ * (Matrix.diagonal s₀ * V₀ᵀ) := by
    ext i j
    rw [hD.1.2.2.2, CompactSVD.eval_apply, ← Matrix.mul_assoc, Matrix.mul_apply]
    have hsum : ∑ l : Fin (min k d), D.U i l * D.s l * D.V j l =
        ∑ l : Fin r, D.U i (Fin.castLE hrmin l) * D.s (Fin.castLE hrmin l) *
          D.V j (Fin.castLE hrmin l) := by
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun l : Fin (min k d) ↦ l.val < r)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun l _ ↦ Fin.castLE hrmin l)
          (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hrmin h)
          (fun l hl ↦ ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      · intro l _ hl
        have hge : r ≤ l.val := by simpa using hl
        have hnot : ¬ (l.val < W.rank) := by omega
        have hnotpos : ¬ (0 < D.s l) := mt (hD.singularValues_pos_iff_lt_rank l).mp hnot
        have hs0 : D.s l = 0 := le_antisymm (le_of_not_gt hnotpos) (hD.1.2.2.1 l)
        simp [hs0]
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [U₀, V₀, s₀, Matrix.mul_diagonal, Matrix.transpose_apply, mul_assoc]
  have hs₀_norm : ‖Matrix.diagonal s₀‖ ≤ Bw := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hBw.le]
    intro l
    rw [Real.norm_eq_abs, abs_of_nonneg (hD.1.2.2.1 _)]
    have h0 : 0 < min k d := by omega
    have hle0 : D.s (Fin.castLE hrmin l) ≤ D.s (Fin.mk 0 h0) :=
      hD.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have htop : D.s (Fin.mk 0 h0) = ‖W‖ := by
      rw [hD.singularValues_zero_eq_l2_opNorm h0, l2_opNorm_def]
      rfl
    exact hle0.trans (htop ▸ hWnorm)
  have hA₀_norm : ‖Matrix.diagonal s₀ * V₀ᵀ‖ ≤ Bw := by
    have hV₀T_norm : ‖V₀ᵀ‖ ≤ 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose V₀).le.trans (l2_opNorm_isOrthonormalCols_le_one hV₀)
    calc ‖Matrix.diagonal s₀ * V₀ᵀ‖
        ≤ ‖Matrix.diagonal s₀‖ * ‖V₀ᵀ‖ := l2_opNorm_mul _ _
      _ ≤ Bw * 1 := mul_le_mul hs₀_norm hV₀T_norm (norm_nonneg _) hBw.le
      _ = Bw := mul_one Bw
  obtain ⟨X, G, hX_norm, hG_orth, Q, hQ_orth, hQ_eq, hU₀_eq⟩ :=
    exists_cayley_polar_factorization hrk U₀ hU₀
  let A : Matrix (Fin r) (Fin d) ℝ := G * (Matrix.diagonal s₀ * V₀ᵀ)
  have hG_norm : ‖G‖ ≤ 1 := by
    have hG_cols : G.IsOrthonormalCols :=
      Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hG_orth)
    exact l2_opNorm_isOrthonormalCols_le_one hG_cols
  have hA_norm : ‖A‖ ≤ Bw := by
    calc ‖A‖ ≤ ‖G‖ * ‖Matrix.diagonal s₀ * V₀ᵀ‖ := l2_opNorm_mul _ _
      _ ≤ 1 * Bw := mul_le_mul hG_norm hA₀_norm (norm_nonneg _) zero_le_one
      _ = Bw := one_mul Bw
  have hW_final : W = (Q * embedCols hrk) * A := by
    rw [hWeq, hU₀_eq, Matrix.mul_assoc]
  exact ⟨X, A, Q, hX_norm, hA_norm, hQ_orth, hQ_eq, hW_final⟩

private lemma l2_opNorm_cayley_sub_le {k r : ℕ} (hrk : r ≤ k)
    {X₁ X₂ : Matrix (Fin (k - r)) (Fin r) ℝ}
    {Q₁ Q₂ : Matrix (Fin k) (Fin k) ℝ}
    (hQ₁ : (1 + skewSymmEmbed hrk X₁) * Q₁ = 1 - skewSymmEmbed hrk X₁)
    (hQ₂ : (1 + skewSymmEmbed hrk X₂) * Q₂ = 1 - skewSymmEmbed hrk X₂) :
    ‖Q₁ - Q₂‖ ≤ 2 * ‖X₁ - X₂‖ := by
  let M₁ := skewSymmEmbed hrk X₁
  let M₂ := skewSymmEmbed hrk X₂
  obtain ⟨N₁, hM₁N₁, hN₁M₁, hN₁_norm⟩ :=
    exists_inv_one_add_of_skew (skewSymmEmbed_transpose hrk X₁)
  obtain ⟨N₂, hM₂N₂, hN₂M₂, hN₂_norm⟩ :=
    exists_inv_one_add_of_skew (skewSymmEmbed_transpose hrk X₂)
  have hQ_N : ∀ {M Q N : Matrix (Fin k) (Fin k) ℝ},
      (1 + M) * Q = 1 - M → N * (1 + M) = 1 → Q = (2 : ℝ) • N - 1 := by
    intro M Q N hQ hNM
    have h1 : Q = N * (1 - M) := by
      calc Q = (N * (1 + M)) * Q := by rw [hNM, Matrix.one_mul]
        _ = N * ((1 + M) * Q) := by rw [Matrix.mul_assoc]
        _ = N * (1 - M) := by rw [hQ]
    have h2 : N * (1 - M) = (2 : ℝ) • N - 1 := by
      have hid : N * (1 - M) + N * (1 + M) = (2 : ℝ) • N := by
        rw [← Matrix.mul_add]
        have hsum : (1 - M) + (1 + M) = (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
          ext i j; simp; ring
        rw [hsum, Matrix.mul_smul, Matrix.mul_one]
      rw [hNM] at hid
      exact eq_sub_of_add_eq hid
    exact h1.trans h2
  have hQ₁_N₁ : Q₁ = (2 : ℝ) • N₁ - 1 := hQ_N hQ₁ hN₁M₁
  have hQ₂_N₂ : Q₂ = (2 : ℝ) • N₂ - 1 := hQ_N hQ₂ hN₂M₂
  have hN_diff : N₁ - N₂ = N₁ * (M₂ - M₁) * N₂ := by
    calc N₁ - N₂ = N₁ * ((1 + M₂) * N₂) - (N₁ * (1 + M₁)) * N₂ := by
          rw [hM₂N₂, Matrix.mul_one, hN₁M₁, Matrix.one_mul]
      _ = N₁ * ((1 + M₂) - (1 + M₁)) * N₂ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = N₁ * (M₂ - M₁) * N₂ := by
          congr 2; ext i j; simp
  have hQ_diff : Q₁ - Q₂ = (2 : ℝ) • (N₁ * (M₂ - M₁) * N₂) := by
    calc Q₁ - Q₂ = ((2 : ℝ) • N₁ - 1) - ((2 : ℝ) • N₂ - 1) := by rw [hQ₁_N₁, hQ₂_N₂]
      _ = (2 : ℝ) • (N₁ - N₂) := by rw [smul_sub, sub_sub_sub_cancel_right]
      _ = (2 : ℝ) • (N₁ * (M₂ - M₁) * N₂) := by rw [hN_diff]
  calc ‖Q₁ - Q₂‖
      = ‖(2 : ℝ) • (N₁ * (M₂ - M₁) * N₂)‖ := congrArg norm hQ_diff
    _ = 2 * ‖N₁ * (M₂ - M₁) * N₂‖ := by rw [norm_smul, Real.norm_ofNat]
    _ ≤ 2 * (‖N₁ * (M₂ - M₁)‖ * ‖N₂‖) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (by norm_num)
    _ ≤ 2 * ((‖N₁‖ * ‖M₂ - M₁‖) * ‖N₂‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)) (by norm_num)
    _ ≤ 2 * ((1 * ‖M₂ - M₁‖) * 1) := by gcongr
    _ = 2 * ‖M₁ - M₂‖ := by rw [one_mul, mul_one, norm_sub_rev]
    _ = 2 * ‖skewSymmEmbed hrk (X₁ - X₂)‖ := by rw [skewSymmEmbed_sub]
    _ ≤ 2 * ‖X₁ - X₂‖ := mul_le_mul_of_nonneg_left (l2_opNorm_skewSymmEmbed_le hrk _) (by norm_num)

private lemma coveringNumber_rank_le_l2Op_nat_bound {k d r : ℕ} (h1 : 1 ≤ r) (hrd : r ≤ d)
    (hrk : r ≤ k) {Bw δ : ℝ} (hBw : 0 < Bw) (hδ0 : 0 < δ) (hδ : δ ≤ Bw) :
    ∃ N : ℕ,
      Metric.coveringNumber ⟨δ, hδ0.le⟩
          {W : Matrix (Fin k) (Fin d) ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw} ≤ (N : ℕ∞) ∧
        (N : ℝ) ≤ (1331 * Bw / δ) ^ (r * (d + k - r)) := by
  classical
  let S : Set (Matrix (Fin k) (Fin d) ℝ) :=
    {W : Matrix (Fin k) (Fin d) ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw}
  let B_X : Set (Matrix (Fin (k - r)) (Fin r) ℝ) := Metric.closedBall 0 1
  let B_A : Set (Matrix (Fin r) (Fin d) ℝ) := Metric.closedBall 0 Bw
  let ε_X : ℝ≥0 := ⟨δ / (4 * Bw), by positivity⟩
  let ε_A : ℝ≥0 := ⟨δ / 2, by positivity⟩
  let δnn : ℝ≥0 := ⟨δ, hδ0.le⟩
  have hεX : 0 < ε_X := by
    change (0 : ℝ) < δ / (4 * Bw)
    positivity
  have hεA : 0 < ε_A := by
    change (0 : ℝ) < δ / 2
    positivity
  have hcovX : Metric.coveringNumber ε_X B_X ≤
      (Nat.floor ((2 * 1 / (ε_X : ℝ) + 1) ^ ((k - r) * r)) : ℕ∞) := by
    simpa only [Fintype.card_fin] using
      coveringNumber_l2Op_closedBall_le (m := Fin (k - r)) (n := Fin r) zero_le_one hεX
  have hcovA : Metric.coveringNumber ε_A B_A ≤
      (Nat.floor ((2 * Bw / (ε_A : ℝ) + 1) ^ (r * d)) : ℕ∞) := by
    simpa only [Fintype.card_fin] using
      coveringNumber_l2Op_closedBall_le (m := Fin r) (n := Fin d) hBw.le hεA
  have hX_ne_top : Metric.coveringNumber ε_X B_X ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcovX
  have hA_ne_top : Metric.coveringNumber ε_A B_A ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcovA
  obtain ⟨C_X, hCX_sub, _, hCX_cov, hCX_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hX_ne_top
  obtain ⟨C_A, hCA_sub, _, hCA_cov, hCA_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hA_ne_top
  let Qof : Matrix (Fin (k - r)) (Fin r) ℝ → Matrix (Fin k) (Fin k) ℝ := fun X ↦
    cayleyOfSkew (skewSymmEmbed_transpose hrk X)
  have hQof_spec : ∀ X : Matrix (Fin (k - r)) (Fin r) ℝ,
      (Qof X).IsOrthonormalCols ∧ (1 + skewSymmEmbed hrk X) * Qof X = 1 - skewSymmEmbed hrk X :=
    fun X ↦ cayleyOfSkew_spec (skewSymmEmbed_transpose hrk X)
  let Φ : Matrix (Fin (k - r)) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ →
      Matrix (Fin k) (Fin d) ℝ :=
    fun p ↦ (Qof p.1 * embedCols hrk) * p.2
  let C : Set (Matrix (Fin k) (Fin d) ℝ) := Φ '' (C_X ×ˢ C_A)
  have hC_sub : C ⊆ S := by
    rintro _ ⟨⟨X', A'⟩, ⟨hX'C, hA'C⟩, rfl⟩
    have hA'B : ‖A'‖ ≤ Bw := by
      have hmem := hCA_sub hA'C
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    have hQE_orth : (Qof X' * embedCols hrk).IsOrthonormalCols :=
      (hQof_spec X').1.mul (embedCols_isOrthonormalCols hrk)
    refine ⟨?_, ?_⟩
    · calc ((Qof X' * embedCols hrk) * A').rank
          ≤ (Qof X' * embedCols hrk).rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
        _ = r := Fintype.card_fin r
    · rw [l2_opNorm_orthonormalCols_mul hQE_orth A']
      exact hA'B
  have hC_cov : Metric.IsCover δnn S C := by
    intro W hWS
    obtain ⟨X, A, Q, hXB, hAB, hQ_orth, hQ_eq, hW_eq⟩ :=
      exists_rank_le_factorization h1 hrd hrk hBw hWS.1 hWS.2
    have hX_mem : X ∈ B_X := by rwa [Metric.mem_closedBall, dist_zero_right]
    have hA_mem : A ∈ B_A := by rwa [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨X', hX'C, hdX⟩ := hCX_cov hX_mem
    obtain ⟨A', hA'C, hdA⟩ := hCA_cov hA_mem
    have hdistX : ‖X - X'‖ ≤ δ / (4 * Bw) := by
      have h1' : edist X X' ≤ (ε_X : ℝ≥0∞) := hdX
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε_X)] at h1'
      rw [dist_eq_norm] at h1'
      exact h1'
    have hdistA : ‖A - A'‖ ≤ δ / 2 := by
      have h1' : edist A A' ≤ (ε_A : ℝ≥0∞) := hdA
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε_A)] at h1'
      rw [dist_eq_norm] at h1'
      exact h1'
    refine ⟨Φ (X', A'), ⟨(X', A'), ⟨hX'C, hA'C⟩, rfl⟩, ?_⟩
    change edist W (Φ (X', A')) ≤ (δnn : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg δnn)]
    have hQ_diff : ‖Q - Qof X'‖ ≤ 2 * ‖X - X'‖ :=
      l2_opNorm_cayley_sub_le hrk hQ_eq (hQof_spec X').2
    have hQE_norm : ‖Qof X' * embedCols hrk‖ ≤ 1 :=
      l2_opNorm_isOrthonormalCols_le_one ((hQof_spec X').1.mul (embedCols_isOrthonormalCols hrk))
    have hW_diff : W - Φ (X', A') =
        (Q - Qof X') * embedCols hrk * A + (Qof X' * embedCols hrk) * (A - A') := by
      simp only [Φ, hW_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have hnorm_diff : dist W (Φ (X', A')) ≤ δ := by
      rw [dist_eq_norm, hW_diff]
      calc ‖(Q - Qof X') * embedCols hrk * A + (Qof X' * embedCols hrk) * (A - A')‖
          ≤ ‖(Q - Qof X') * embedCols hrk * A‖ + ‖(Qof X' * embedCols hrk) * (A - A')‖ :=
            norm_add_le _ _
        _ ≤ ‖(Q - Qof X') * embedCols hrk‖ * ‖A‖ + ‖Qof X' * embedCols hrk‖ * ‖A - A'‖ :=
            add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
        _ ≤ (‖Q - Qof X'‖ * ‖embedCols hrk‖) * ‖A‖ + ‖Qof X' * embedCols hrk‖ * ‖A - A'‖ :=
            add_le_add_left
              (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)) _
        _ ≤ (2 * ‖X - X'‖ * 1) * Bw + 1 * ‖A - A'‖ := by
            gcongr
            exact l2_opNorm_embedCols_le_one hrk
        _ ≤ (2 * (δ / (4 * Bw)) * 1) * Bw + 1 * (δ / 2) := by gcongr
        _ = δ := by field_simp [hBw.ne']; ring
    exact hnorm_diff
  let N₁ : ℕ := Nat.floor ((2 * 1 / (ε_X : ℝ) + 1) ^ ((k - r) * r))
  let N₂ : ℕ := Nat.floor ((2 * Bw / (ε_A : ℝ) + 1) ^ (r * d))
  refine ⟨N₁ * N₂, ?_, ?_⟩
  · calc Metric.coveringNumber δnn S
        ≤ C.encard := hC_cov.coveringNumber_le_encard hC_sub
      _ ≤ (C_X ×ˢ C_A).encard := Set.encard_image_le Φ (C_X ×ˢ C_A)
      _ = C_X.encard * C_A.encard := Set.encard_prod
      _ = Metric.coveringNumber ε_X B_X * Metric.coveringNumber ε_A B_A := by
          rw [hCX_card, hCA_card]
      _ ≤ (N₁ : ℕ∞) * (N₂ : ℕ∞) := mul_le_mul' hcovX hcovA
      _ = ((N₁ * N₂ : ℕ) : ℕ∞) := by push_cast; rfl
  · have hBwδ : 1 ≤ Bw / δ := (one_le_div hδ0).mpr hδ
    have hbaseX : 2 * 1 / (ε_X : ℝ) + 1 ≤ 1331 * Bw / δ := by
      have heq : 2 * 1 / (ε_X : ℝ) = 8 * Bw / δ := by
        change 2 * 1 / (δ / (4 * Bw)) = 8 * Bw / δ
        field_simp [hBw.ne', hδ0.ne']
        norm_num
      rw [heq]
      calc 8 * Bw / δ + 1
          ≤ 8 * Bw / δ + Bw / δ := add_le_add_right hBwδ _
        _ = 9 * Bw / δ := by ring
        _ ≤ 1331 * Bw / δ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hBw.le) hδ0.le
    have hbaseA : 2 * Bw / (ε_A : ℝ) + 1 ≤ 1331 * Bw / δ := by
      have heq : 2 * Bw / (ε_A : ℝ) = 4 * Bw / δ := by
        change 2 * Bw / (δ / 2) = 4 * Bw / δ
        field_simp [hδ0.ne']
        norm_num
      rw [heq]
      calc 4 * Bw / δ + 1
          ≤ 4 * Bw / δ + Bw / δ := add_le_add_right hBwδ _
        _ = 5 * Bw / δ := by ring
        _ ≤ 1331 * Bw / δ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hBw.le) hδ0.le
    have hN₁ : (N₁ : ℝ) ≤ (1331 * Bw / δ) ^ ((k - r) * r) :=
      (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) hbaseX _)
    have hN₂ : (N₂ : ℝ) ≤ (1331 * Bw / δ) ^ (r * d) :=
      (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ (by positivity) hbaseA _)
    have hexp : (k - r) * r + r * d = r * (d + k - r) := by
      have hsub : (k - r) * r = r * k - r * r := by
        rw [Nat.sub_mul, Nat.mul_comm k r]
      have hsub2 : r * (d + k - r) = r * d + r * k - r * r := by
        rw [Nat.mul_sub, Nat.mul_add]
      have hrr : r * r ≤ r * k := Nat.mul_le_mul_left r hrk
      omega
    calc ((N₁ * N₂ : ℕ) : ℝ)
        = (N₁ : ℝ) * (N₂ : ℝ) := Nat.cast_mul N₁ N₂
      _ ≤ (1331 * Bw / δ) ^ ((k - r) * r) * (1331 * Bw / δ) ^ (r * d) :=
          mul_le_mul hN₁ hN₂ (Nat.cast_nonneg N₂) (by positivity)
      _ = (1331 * Bw / δ) ^ ((k - r) * r + r * d) := (pow_add _ _ _).symm
      _ = (1331 * Bw / δ) ^ (r * (d + k - r)) := by rw [hexp]

private lemma norm_toLp2_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) :
    ‖WithLp.toLp 2 (v ∘ e)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma l2_opNorm_reindex_le {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m₀] [Fintype n₀] [DecidableEq n₀] (em : m ≃ m₀) (en : n ≃ n₀)
    (A : Matrix m n ℝ) : ‖A.reindex em en‖ ≤ ‖A‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  change ‖WithLp.toLp 2 ((A.reindex em en) *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖
  have hmv : (A.reindex em en) *ᵥ x.ofLp = (A *ᵥ (x.ofLp ∘ en)) ∘ em.symm := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact (Fintype.sum_equiv en _ _ fun j ↦ by simp).symm
  rw [hmv, norm_toLp2_comp_equiv em.symm]
  have hx : ‖WithLp.toLp 2 (x.ofLp ∘ en)‖ = ‖x‖ := norm_toLp2_comp_equiv en x.ofLp
  exact (A.l2_opNorm_mulVec (WithLp.toLp 2 (x.ofLp ∘ en))).trans_eq (by rw [hx])

private lemma l2_opNorm_reindex {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m₀] [Fintype n₀] [DecidableEq n₀] (em : m ≃ m₀) (en : n ≃ n₀)
    (A : Matrix m n ℝ) : ‖A.reindex em en‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_reindex_le em en A) ?_
  calc ‖A‖ = ‖(A.reindex em en).reindex em.symm en.symm‖ := by simp
    _ ≤ ‖A.reindex em en‖ := l2_opNorm_reindex_le em.symm en.symm _

private lemma coveringNumber_rank_le_l2Op_eq_fin {k d : Type*} [Fintype k] [Fintype d]
    [DecidableEq d] (r : ℕ) (Bw : ℝ) (δ : ℝ≥0) :
    Metric.coveringNumber δ {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw} =
      Metric.coveringNumber δ
        {W : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card d)) ℝ |
          W.rank ≤ r ∧ ‖W‖ ≤ Bw} := by
  let ek : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  let ed : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  let f : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card d)) ℝ → Matrix k d ℝ :=
    Matrix.reindex ek ed
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun A₁ A₂ ↦ ?_
    simp only [f, dist_eq_norm]
    have hsub : A₁.reindex ek ed - A₂.reindex ek ed = (A₁ - A₂).reindex ek ed := by ext i j; rfl
    rw [hsub, l2_opNorm_reindex]
  have himg : {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw} =
      f '' {W : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card d)) ℝ |
        W.rank ≤ r ∧ ‖W‖ ≤ Bw} := by
    ext W
    simp only [Set.mem_image, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨hrk, hnm⟩
      refine ⟨W.reindex ek.symm ed.symm, ?_, by simp⟩
      rw [Matrix.rank_reindex, l2_opNorm_reindex]
      exact ⟨hrk, hnm⟩
    · rintro ⟨A, ⟨hrk, hnm⟩, rfl⟩
      rw [Matrix.rank_reindex, l2_opNorm_reindex]
      exact ⟨hrk, hnm⟩
  rw [himg, hf_iso.coveringNumber_image]

/-- Operator-norm covering number bound for real matrices in `Matrix k d ℝ` of rank at most $r$
and operator norm at most $B_w$. -/
theorem coveringNumber_rank_le_l2Op_le {k d : Type*} [Fintype k] [Fintype d] [DecidableEq d]
    {r : ℕ} (h1 : 1 ≤ r) (hrd : r ≤ Fintype.card d) (hrk : r ≤ Fintype.card k)
    {Bw δ : ℝ} (hBw : 0 < Bw) (hδ0 : 0 < δ) (hδ : δ ≤ Bw) :
    Metric.coveringNumber ⟨δ, hδ0.le⟩ {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw} ≤
      (Nat.ceil ((1331 * Bw / δ) ^ (r * (Fintype.card d + Fintype.card k - r))) : ℕ∞) := by
  rw [coveringNumber_rank_le_l2Op_eq_fin r Bw (⟨δ, hδ0.le⟩ : ℝ≥0)]
  obtain ⟨N, hcov, hNle⟩ := coveringNumber_rank_le_l2Op_nat_bound h1 hrd hrk hBw hδ0 hδ
  exact hcov.trans (Nat.cast_le.mpr (Nat.cast_le.mp (hNle.trans (Nat.le_ceil _))))

/-- Metric-entropy (log-covering number) bound in `ℕ`-to-`ℝ` form for real matrices in
`Matrix k d ℝ` of rank at most $r$ and operator norm at most $B_w$. -/
theorem log_toNat_coveringNumber_rank_le_l2Op_le {k d : Type*} [Fintype k] [Fintype d]
    [DecidableEq d] {r : ℕ} (h1 : 1 ≤ r) (hrd : r ≤ Fintype.card d) (hrk : r ≤ Fintype.card k)
    {Bw δ : ℝ} (hBw : 0 < Bw) (hδ0 : 0 < δ) (hδ : δ ≤ Bw) :
    Real.log ((Metric.coveringNumber ⟨δ, hδ0.le⟩
        {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw}).toNat : ℝ) ≤
      (r * (Fintype.card d + Fintype.card k - r) : ℝ) * Real.log (1331 * Bw / δ) := by
  rw [coveringNumber_rank_le_l2Op_eq_fin r Bw (⟨δ, hδ0.le⟩ : ℝ≥0)]
  let S : Set (Matrix (Fin (Fintype.card k)) (Fin (Fintype.card d)) ℝ) :=
    {W | W.rank ≤ r ∧ ‖W‖ ≤ Bw}
  obtain ⟨N, hcov, hNle⟩ := coveringNumber_rank_le_l2Op_nat_bound h1 hrd hrk hBw hδ0 hδ
  have h0S : (0 : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card d)) ℝ) ∈ S :=
    ⟨by simp, by rw [norm_zero]; exact hBw.le⟩
  have hcov_pos : 0 < Metric.coveringNumber ⟨δ, hδ0.le⟩ S :=
    Metric.coveringNumber_pos_iff.mpr ⟨0, h0S⟩
  have hcov_ne_top : Metric.coveringNumber ⟨δ, hδ0.le⟩ S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top N) hcov
  have htoNat_pos : 0 < (Metric.coveringNumber ⟨δ, hδ0.le⟩ S).toNat := by
    by_contra h0
    have heq0 : (Metric.coveringNumber ⟨δ, hδ0.le⟩ S).toNat = 0 := by omega
    have hcov0 : Metric.coveringNumber ⟨δ, hδ0.le⟩ S = 0 := by
      rw [← ENat.natCast_toNat hcov_ne_top, heq0, Nat.cast_zero]
    exact hcov_pos.ne' hcov0
  have hreal_le : ((Metric.coveringNumber ⟨δ, hδ0.le⟩ S).toNat : ℝ) ≤
      (1331 * Bw / δ) ^ (r * (Fintype.card d + Fintype.card k - r)) := by
    have hleN : (Metric.coveringNumber ⟨δ, hδ0.le⟩ S).toNat ≤ N := by
      exact_mod_cast (ENat.natCast_toNat hcov_ne_top).symm ▸ hcov
    exact (Nat.cast_le.mpr hleN).trans hNle
  calc Real.log ((Metric.coveringNumber ⟨δ, hδ0.le⟩ S).toNat : ℝ)
      ≤ Real.log ((1331 * Bw / δ) ^ (r * (Fintype.card d + Fintype.card k - r))) :=
        Real.log_le_log (Nat.cast_pos.mpr htoNat_pos) hreal_le
    _ = ((r * (Fintype.card d + Fintype.card k - r) : ℕ) : ℝ) * Real.log (1331 * Bw / δ) :=
        Real.log_pow _ _
    _ = (r * (Fintype.card d + Fintype.card k - r) : ℝ) * Real.log (1331 * Bw / δ) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_add_left hrk), Nat.cast_add]

/-- Metric-entropy (log-covering number) bound in `ENNReal.toReal` form for real matrices in
`Matrix k d ℝ` of rank at most $r$ and operator norm at most $B_w$. -/
theorem log_coveringNumber_rank_le_l2Op_le {k d : Type*} [Fintype k] [Fintype d] [DecidableEq d]
    {r : ℕ} (h1 : 1 ≤ r) (hrd : r ≤ Fintype.card d) (hrk : r ≤ Fintype.card k)
    {Bw δ : ℝ} (hBw : 0 < Bw) (hδ0 : 0 < δ) (hδ : δ ≤ Bw) :
    Real.log (Metric.coveringNumber ⟨δ, hδ0.le⟩
        {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw} : ℝ≥0∞).toReal ≤
      (r * (Fintype.card d + Fintype.card k - r) : ℝ) * Real.log (1331 * Bw / δ) := by
  have heq :
      (Metric.coveringNumber ⟨δ, hδ0.le⟩
        {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw} : ℝ≥0∞).toReal =
      ((Metric.coveringNumber ⟨δ, hδ0.le⟩
        {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw}).toNat : ℝ) := by
    cases h : Metric.coveringNumber ⟨δ, hδ0.le⟩ {W : Matrix k d ℝ | W.rank ≤ r ∧ ‖W‖ ≤ Bw} <;>
      simp
  rw [heq]
  exact log_toNat_coveringNumber_rank_le_l2Op_le h1 hrd hrk hBw hδ0 hδ

end CoveringNumbers

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator in
/-- Exact `(1 / 2)`-covering number of the $1 \times 1$ orthogonal group
`{Q : Matrix (Fin 1) (Fin 1) ℝ | Qᵀ * Q = 1}`. -/
theorem stiefel_one_one_coveringNumber :
    Metric.coveringNumber (1 / 2) {Q : Matrix (Fin 1) (Fin 1) ℝ | Qᵀ * Q = 1} = 2 := by
  let S : Set (Matrix (Fin 1) (Fin 1) ℝ) := {Q : Matrix (Fin 1) (Fin 1) ℝ | Qᵀ * Q = 1}
  have hS_eq : S = ({1, -1} : Set (Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext Q
    simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hQ
      have h00 : (Qᵀ * Q) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
        congrFun (congrFun hQ 0) 0
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
      rcases mul_self_eq_one_iff.mp h00 with h1 | hm1
      · left; ext i j; fin_cases i; fin_cases j; simp [h1]
      · right; ext i j; fin_cases i; fin_cases j; simp [hm1]
    · rintro (rfl | rfl) <;> simp
  have hne : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ -1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00
    norm_num at h00
  have hupper : Metric.coveringNumber (1 / 2) S ≤ 2 := by
    calc Metric.coveringNumber (1 / 2) S
        ≤ S.encard := Metric.coveringNumber_le_encard_self S
      _ = ({1, -1} : Set (Matrix (Fin 1) (Fin 1) ℝ)).encard := by rw [hS_eq]
      _ = 2 := by rw [Set.encard_pair hne]
  have hlower : (2 : ℕ∞) ≤ Metric.coveringNumber (1 / 2) S := by
    by_cases htop : Metric.coveringNumber (1 / 2) S = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨C, _, _, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber htop
      have h1S : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ S := by simp [S]
      have hm1S : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ S := by simp [S]
      obtain ⟨c₁, hc₁, hd₁⟩ := hCcov h1S
      obtain ⟨c₂, hc₂, hd₂⟩ := hCcov hm1S
      have hc_ne : c₁ ≠ c₂ := by
        intro heq
        subst heq
        have hd₁' : dist (1 : Matrix (Fin 1) (Fin 1) ℝ) c₁ ≤ 1 / 2 := by
          have h1' : edist (1 : Matrix (Fin 1) (Fin 1) ℝ) c₁ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hd₁
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at h1'
          simpa using h1'
        have hd₂' : dist (-1 : Matrix (Fin 1) (Fin 1) ℝ) c₁ ≤ 1 / 2 := by
          have h2' : edist (-1 : Matrix (Fin 1) (Fin 1) ℝ) c₁ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hd₂
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at h2'
          simpa using h2'
        have hdist12 : dist (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) = 2 := by
          rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, l2_opNorm_smul_one]
          norm_num
        have htri : dist (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) ≤
            dist 1 c₁ + dist (-1) c₁ := by
          rw [dist_comm (-1) c₁]
          exact dist_triangle 1 c₁ (-1)
        linarith
      calc (2 : ℕ∞) = ({c₁, c₂} : Set (Matrix (Fin 1) (Fin 1) ℝ)).encard :=
            (Set.encard_pair hc_ne).symm
        _ ≤ C.encard :=
            Set.encard_le_encard (Set.insert_subset hc₁ (Set.singleton_subset_iff.mpr hc₂))
        _ = Metric.coveringNumber (1 / 2) S := hCcard
  exact le_antisymm hupper hlower

/-- Volumetric Haar lower bound on the `(1 / 2)`-covering number of the closed unit ball in
`EuclideanSpace ℝ (Fin k)`. -/
theorem closedBall_euclideanSpace_coveringNumber_ge {k : ℕ} (hk : 1 ≤ k) :
    ((2 : ℕ) ^ k : ℕ∞) ≤
      Metric.coveringNumber (1 / 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let B : Set E := Metric.closedBall (0 : E) 1
  by_cases htop : Metric.coveringNumber (1 / 2) B = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨C, _, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber htop
    let S : Finset E := hCfin.toFinset
    have hSC : (S : Set E) = C := hCfin.coe_toFinset
    have hScard : (S.card : ℕ∞) = Metric.coveringNumber (1 / 2) B := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hSC, hCcard]
    let _ : MeasurableSpace E := borel E
    have hborel : BorelSpace E := ⟨rfl⟩
    let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
    have hsub : B ⊆ ⋃ c ∈ S, Metric.closedBall c (1 / 2 : ℝ) := by
      intro x hxB
      obtain ⟨c, hcC, hdc⟩ := hCcov hxB
      refine Set.mem_biUnion (hSC.symm ▸ hcC) ?_
      rw [Metric.mem_closedBall]
      have hdc' : edist x c ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hdc
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at hdc'
      simpa using hdc'
    have hmeas : μ B ≤ ∑ c ∈ S, μ (Metric.closedBall c (1 / 2 : ℝ)) :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le S _)
    have hfinrank : Module.finrank ℝ E = k := finrank_euclideanSpace_fin
    have hB_meas : μ B = ENNReal.ofReal ((1 : ℝ) ^ k) * μ (Metric.ball 0 1) := by
      simpa only [B, hfinrank] using MeasureTheory.Measure.addHaar_closedBall μ (0 : E) zero_le_one
    have hc_meas : ∀ c : E,
        μ (Metric.closedBall c (1 / 2 : ℝ)) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * μ (Metric.ball 0 1) := by
      intro c
      simpa only [hfinrank] using
        MeasureTheory.Measure.addHaar_closedBall μ c (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp_rw [hc_meas] at hmeas
    rw [hB_meas, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas
    have hball_ne0 : μ (Metric.ball (0 : E) 1) ≠ 0 :=
      (Metric.measure_ball_pos μ 0 zero_lt_one).ne'
    have hball_ne_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ :=
      MeasureTheory.measure_ball_lt_top.ne
    have hcancel := (ENNReal.mul_le_mul_iff_left hball_ne0 hball_ne_top).mp hmeas
    rw [one_pow, ENNReal.ofReal_one, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hcard_real : ((2 ^ k : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      have hdiv := (div_le_iff₀ hpow_pos).mpr hcancel
      refine hdiv.trans_eq' ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, one_div_one_div]
    have hcard_nat : 2 ^ k ≤ S.card := Nat.cast_le.mp hcard_real
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hcard_nat' : 2 * 2 ^ (k - 1) ≤ S.card := h2k ▸ hcard_nat
    rw [← hScard]
    exact_mod_cast (h2k.symm ▸ hcard_nat' : 2 ^ k ≤ S.card)

end Witnesses

end Matrix
