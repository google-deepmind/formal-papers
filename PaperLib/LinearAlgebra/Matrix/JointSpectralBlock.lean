module

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.Matrix.JointSpectralConvergence

/-!
# Joint Spectral Radius under Similarity, Block Triangularity, and Euclidean Norms

This module connects the Rota–Strang joint spectral radius `Matrix.jointSpectralRadius` with the
Euclidean (`L²`) operator norm `Matrix.l2OpNorm`, establishes conjugation invariance under
rectangular isometric/invertible similarities and zero-momentum lag augmentation, and proves
the finite block upper-triangular decomposition theorem.

## Main declarations

* Euclidean (`L²`) operator-norm bridge and `L^∞` equivalence:
  `Matrix.l2OpNorm_mulVec_le`, `Matrix.l2OpNorm_le_sqrt_card_mul_linftyOpNorm`,
  `Matrix.linftyOpNorm_le_card_mul_l2OpNorm`, `Matrix.isBounded_iff_bddAbove_l2OpNorm`,
  `Matrix.l2OpNorm_fromBlocks_zero_col`, `Matrix.l2OpNorm_conj_isometry`,
  and block `L^∞` norm estimates `Matrix.linfty_opNorm_fromBlocks_zero_col`,
  `Matrix.linfty_opNorm_fromBlocks_le`, `Matrix.linfty_opNorm_toBlocks₁₁_le`,
  `Matrix.linfty_opNorm_toBlocks₁₂_le`, `Matrix.linfty_opNorm_toBlocks₂₁_le`,
  `Matrix.linfty_opNorm_toBlocks₂₂_le`.
* Word-product `L²` operator-norm supremum:
  `Matrix.jointProductL2OpNormSup`, submultiplicativity, monotonicity,
  Fekete convergence `Matrix.tendsto_jointSpectralRadius_l2OpNorm`,
  `Matrix.l2OpNorm_list_prod_le_jointProductL2OpNormSup`,
  `Matrix.jointSpectralRadius_le_jointProductL2OpNormSup_rpow`, and
  `Matrix.jointSpectralRadius_le_of_l2OpNorm_le`.
* Similarity, isometric conjugation, reindexing, and lag-zero invariance:
  `Matrix.jointSpectralRadius_conj_isometry`, `Matrix.jointSpectralRadius_conj`,
  `Matrix.jointSpectralRadius_conj_orthogonal`, `Matrix.jointSpectralRadius_submatrix_equiv`,
  `Matrix.jointSpectralRadius_lagZero`.
* Block upper-triangular decomposition and witness:
  `Matrix.jointSpectralRadius_fromBlocks_upper`,
  `Matrix.jointSpectralRadius_range_fromBlocks_upper`,
  `Matrix.jointSpectralRadius_of_blockTriangular`,
  `Matrix.jointSpectralRadius_of_blockTriangular_sup'`, and
  `Matrix.exists_blockTriangular_jsr_witness`.

## References

* Donghwan Lee, *Spectral Analysis of Heavy-Ball Q-value Iteration*, arXiv:2607.22627 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix NNReal Pointwise Topology Matrix.Norms.Operator

namespace Matrix

open PaperLib.Matrix (backwardProd)

/-! ### 1. Euclidean (`L²`) operator norm bridge and block norm estimates -/

section L2Bridge

/-- Matrix-vector action bound in Euclidean (`L²`) norm using `Matrix.l2OpNorm`. -/
theorem l2OpNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(WithLp.equiv 2 (m → ℝ)).symm (A *ᵥ x.ofLp)‖ ≤ l2OpNorm A * ‖x‖ := by
  rw [l2OpNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm x

/-- Comparison `l2OpNorm M ≤ √(card m) * ‖M‖` between Euclidean and `L^∞` operator norms. -/
theorem l2OpNorm_le_sqrt_card_mul_linftyOpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    l2OpNorm M ≤ Real.sqrt (Fintype.card m) * ‖M‖ := by
  rw [l2OpNorm_def]
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap M
  refine ContinuousLinearMap.opNorm_le_bound T
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg M)) fun x ↦ ?_
  have hrow : ∀ i : m, ‖(T x).ofLp i‖ ≤ ‖M‖ * ‖x‖ := fun i ↦ by
    have hTxi : (T x).ofLp i = ∑ j : n, M i j * x.ofLp j := by
      simp [T, Matrix.mulVec, dotProduct]
    rw [hTxi, Real.norm_eq_abs]
    have hsum1 : |∑ j : n, M i j * x.ofLp j| ≤ ∑ j : n, |M i j| * ‖x‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _)
    have hMrow : ∑ j : n, |M i j| ≤ ‖M‖ := by
      rw [Matrix.linfty_opNorm_def]
      have hnn : (∑ j : n, |M i j|) = ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [coe_nnNorm, Real.norm_eq_abs]
      rw [hnn, NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖M r j‖₊) (Finset.mem_univ i)
    calc |∑ j : n, M i j * x.ofLp j|
        ≤ ∑ j : n, |M i j| * ‖x‖ := hsum1
      _ = (∑ j : n, |M i j|) * ‖x‖ := by rw [← Finset.sum_mul]
      _ ≤ ‖M‖ * ‖x‖ := mul_le_mul_of_nonneg_right hMrow (norm_nonneg x)
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg M)) (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : m, ‖(T x).ofLp i‖ ^ 2
      ≤ ∑ _i : m, (‖M‖ * ‖x‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mpr (hrow i)
    _ = (Fintype.card m : ℝ) * (‖M‖ * ‖x‖) ^ 2 := by simp
    _ = (Real.sqrt (Fintype.card m) * ‖M‖ * ‖x‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Comparison `‖M‖ ≤ card n * l2OpNorm M` between `L^∞` and Euclidean operator norms. -/
theorem linftyOpNorm_le_card_mul_l2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    ‖M‖ ≤ Fintype.card n * l2OpNorm M := by
  rw [Matrix.linfty_opNorm_def]
  let c : ℝ≥0 := ⟨(Fintype.card n : ℝ) * l2OpNorm M,
    mul_nonneg (Nat.cast_nonneg _) (l2OpNorm_nonneg M)⟩
  change ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (c : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe]
  change ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ Fintype.card n * l2OpNorm M
  rw [NNReal.coe_sum]
  calc ∑ j : n, (‖M i j‖₊ : ℝ)
      ≤ ∑ _j : n, l2OpNorm M := Finset.sum_le_sum fun j _ ↦ by
        simpa [coe_nnNorm] using norm_entry_le_l2OpNorm M i j
    _ = Fintype.card n * l2OpNorm M := by simp

/-- A set of finite real matrices is `Bornology.IsBounded` iff its image under `Matrix.l2OpNorm`
is bounded above. -/
theorem isBounded_iff_bddAbove_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Set (Matrix m n ℝ)) :
    Bornology.IsBounded S ↔ BddAbove (l2OpNorm '' S) := by
  rw [isBounded_iff_bddAbove_linfty_opNorm]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.sqrt (Fintype.card m) * max C 0, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact (l2OpNorm_le_sqrt_card_mul_linftyOpNorm M).trans
      (mul_le_mul_of_nonneg_left ((hC ⟨M, hM, rfl⟩).trans (le_max_left C 0))
        (Real.sqrt_nonneg _))
  · rintro ⟨C, hC⟩
    refine ⟨Fintype.card n * max C 0, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact (linftyOpNorm_le_card_mul_l2OpNorm M).trans
      (mul_le_mul_of_nonneg_left ((hC ⟨M, hM, rfl⟩).trans (le_max_left C 0))
        (Nat.cast_nonneg _))

/-- Block-column Euclidean operator-norm bound:
`l2OpNorm (fromBlocks X 0 Y 0) ≤ l2OpNorm X + l2OpNorm Y`. -/
theorem l2OpNorm_fromBlocks_zero_col {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (X : Matrix m₁ n₁ ℝ) (Y : Matrix m₂ n₁ ℝ) :
    l2OpNorm (fromBlocks X (0 : Matrix m₁ n₂ ℝ) Y (0 : Matrix m₂ n₂ ℝ)) ≤
      l2OpNorm X + l2OpNorm Y := by
  rw [l2OpNorm_def]
  set B := fromBlocks X (0 : Matrix m₁ n₂ ℝ) Y (0 : Matrix m₂ n₂ ℝ)
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m₁ ⊕ m₂) (n := n₁ ⊕ n₂)).trans
    LinearMap.toContinuousLinearMap B
  refine ContinuousLinearMap.opNorm_le_bound T
    (add_nonneg (l2OpNorm_nonneg X) (l2OpNorm_nonneg Y)) fun x ↦ ?_
  let x₁ : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
  have hx₁ : ‖x₁‖ ≤ ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let y₁ : EuclideanSpace ℝ m₁ := (WithLp.equiv 2 (m₁ → ℝ)).symm (X *ᵥ x₁.ofLp)
  let y₂ : EuclideanSpace ℝ m₂ := (WithLp.equiv 2 (m₂ → ℝ)).symm (Y *ᵥ x₁.ofLp)
  have hTx_mul : B *ᵥ x.ofLp = Sum.elim (X *ᵥ x₁.ofLp) (Y *ᵥ x₁.ofLp) := by
    rw [Matrix.fromBlocks_mulVec]; simp [x₁]
  have hTx_sq : ‖T x‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    have hof : (T x).ofLp = B *ᵥ x.ofLp := rfl
    simp [hof, hTx_mul, y₁, y₂]
  have hTx_le : ‖T x‖ ≤ ‖y₁‖ + ‖y₂‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [hTx_sq, add_sq]
    linarith [mul_nonneg (norm_nonneg y₁) (norm_nonneg y₂)]
  have hy₁ : ‖y₁‖ ≤ l2OpNorm X * ‖x‖ :=
    (l2OpNorm_mulVec_le X x₁).trans (mul_le_mul_of_nonneg_left hx₁ (l2OpNorm_nonneg X))
  have hy₂ : ‖y₂‖ ≤ l2OpNorm Y * ‖x‖ :=
    (l2OpNorm_mulVec_le Y x₁).trans (mul_le_mul_of_nonneg_left hx₁ (l2OpNorm_nonneg Y))
  exact hTx_le.trans ((add_le_add hy₁ hy₂).trans_eq (add_mul _ _ _).symm)

/-- Isometric conjugation invariance of `Matrix.l2OpNorm` for rectangular isometries `P`
satisfying `Pᵀ * P = 1` and `P * Pᵀ = 1`. -/
theorem l2OpNorm_conj_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι κ ℝ}
    (h1 : Pᵀ * P = 1) (h2 : P * Pᵀ = 1) (A : Matrix ι ι ℝ) :
    l2OpNorm (Pᵀ * A * P) = l2OpNorm A := by
  have hP_le : l2OpNorm P ≤ 1 := l2OpNorm_le_one_of_conjTranspose_mul_self (by simpa using h1)
  have hPt_le : l2OpNorm Pᵀ ≤ 1 := by simpa [l2OpNorm_transpose] using hP_le
  refine le_antisymm ?_ ?_
  · calc l2OpNorm (Pᵀ * A * P)
        ≤ l2OpNorm (Pᵀ * A) * l2OpNorm P := l2OpNorm_mul_le _ _
      _ ≤ (l2OpNorm Pᵀ * l2OpNorm A) * l2OpNorm P :=
          mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg P)
      _ ≤ (1 * l2OpNorm A) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPt_le (l2OpNorm_nonneg A)) hP_le
            (l2OpNorm_nonneg P) (mul_nonneg zero_le_one (l2OpNorm_nonneg A))
      _ = l2OpNorm A := by ring
  · have hA : A = P * (Pᵀ * A * P) * Pᵀ := by
      calc A = 1 * A * 1 := by simp
        _ = (P * Pᵀ) * A * (P * Pᵀ) := by rw [h2]
        _ = P * (Pᵀ * A * P) * Pᵀ := by simp only [Matrix.mul_assoc]
    calc l2OpNorm A
        = l2OpNorm (P * (Pᵀ * A * P) * Pᵀ) := congrArg l2OpNorm hA
      _ ≤ l2OpNorm (P * (Pᵀ * A * P)) * l2OpNorm Pᵀ := l2OpNorm_mul_le _ _
      _ ≤ (l2OpNorm P * l2OpNorm (Pᵀ * A * P)) * l2OpNorm Pᵀ :=
          mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg Pᵀ)
      _ ≤ (1 * l2OpNorm (Pᵀ * A * P)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hP_le (l2OpNorm_nonneg _)) hPt_le
            (l2OpNorm_nonneg Pᵀ) (mul_nonneg zero_le_one (l2OpNorm_nonneg _))
      _ = l2OpNorm (Pᵀ * A * P) := by ring

/-- Upper-left block `L^∞` operator-norm bound `‖M.toBlocks₁₁‖ ≤ ‖M‖`. -/
theorem linfty_opNorm_toBlocks₁₁_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) :
    ‖M.toBlocks₁₁‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i₁ _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun i : m₁ ⊕ m₂ ↦ ∑ j : n₁ ⊕ n₂, ‖M i j‖₊)
    (Finset.mem_univ (Sum.inl i₁)))
  rw [Fintype.sum_sum_type]
  exact le_self_add

/-- Upper-right block `L^∞` operator-norm bound `‖M.toBlocks₁₂‖ ≤ ‖M‖`. -/
theorem linfty_opNorm_toBlocks₁₂_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) :
    ‖M.toBlocks₁₂‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i₁ _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun i : m₁ ⊕ m₂ ↦ ∑ j : n₁ ⊕ n₂, ‖M i j‖₊)
    (Finset.mem_univ (Sum.inl i₁)))
  rw [Fintype.sum_sum_type]
  exact le_add_self

/-- Lower-left block `L^∞` operator-norm bound `‖M.toBlocks₂₁‖ ≤ ‖M‖`. -/
theorem linfty_opNorm_toBlocks₂₁_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) :
    ‖M.toBlocks₂₁‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i₂ _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun i : m₁ ⊕ m₂ ↦ ∑ j : n₁ ⊕ n₂, ‖M i j‖₊)
    (Finset.mem_univ (Sum.inr i₂)))
  rw [Fintype.sum_sum_type]
  exact le_self_add

/-- Lower-right block `L^∞` operator-norm bound `‖M.toBlocks₂₂‖ ≤ ‖M‖`. -/
theorem linfty_opNorm_toBlocks₂₂_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ) :
    ‖M.toBlocks₂₂‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i₂ _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun i : m₁ ⊕ m₂ ↦ ∑ j : n₁ ⊕ n₂, ‖M i j‖₊)
    (Finset.mem_univ (Sum.inr i₂)))
  rw [Fintype.sum_sum_type]
  exact le_add_self

/-- Exact `L^∞` operator norm of a block-column matrix `fromBlocks A 0 C 0`. -/
theorem linfty_opNorm_fromBlocks_zero_col {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₁ ℝ) :
    ‖fromBlocks A (0 : Matrix m₁ n₂ ℝ) C (0 : Matrix m₂ n₂ ℝ)‖ = max ‖A‖ ‖C‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · simp_rw [← coe_nnNorm]
    rw [← NNReal.coe_max, NNReal.coe_le_coe, Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ ↦ ?_
    rcases i with i₁ | i₂
    · refine le_trans ?_ (le_max_left ‖A‖₊ ‖C‖₊)
      rw [Fintype.sum_sum_type, Matrix.linfty_opNNNorm_def]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, nnNorm_zero,
        Finset.sum_const_zero, add_zero]
      exact Finset.le_sup (f := fun r : m₁ ↦ ∑ j : n₁, ‖A r j‖₊) (Finset.mem_univ i₁)
    · refine le_trans ?_ (le_max_right ‖A‖₊ ‖C‖₊)
      rw [Fintype.sum_sum_type, Matrix.linfty_opNNNorm_def]
      simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, nnNorm_zero,
        Finset.sum_const_zero, add_zero]
      exact Finset.le_sup (f := fun r : m₂ ↦ ∑ j : n₁, ‖C r j‖₊) (Finset.mem_univ i₂)
  · simpa using linfty_opNorm_toBlocks₁₁_le (fromBlocks A (0 : Matrix m₁ n₂ ℝ) C 0)
  · simpa using linfty_opNorm_toBlocks₂₁_le (fromBlocks A (0 : Matrix m₁ n₂ ℝ) C 0)

/-- General block `L^∞` operator-norm upper bound
`‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖)`. -/
theorem linfty_opNorm_fromBlocks_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ) (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  simp_rw [← coe_nnNorm]
  rw [← NNReal.coe_add, ← NNReal.coe_add, ← NNReal.coe_max, NNReal.coe_le_coe,
    Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ ↦ ?_
  rcases i with i₁ | i₂
  · refine le_trans ?_ (le_max_left (‖A‖₊ + ‖B‖₊) (‖C‖₊ + ‖D‖₊))
    rw [Fintype.sum_sum_type]
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.linfty_opNNNorm_def]
    exact add_le_add
      (Finset.le_sup (f := fun r : m₁ ↦ ∑ j : n₁, ‖A r j‖₊) (Finset.mem_univ i₁))
      (Finset.le_sup (f := fun r : m₁ ↦ ∑ j : n₂, ‖B r j‖₊) (Finset.mem_univ i₁))
  · refine le_trans ?_ (le_max_right (‖A‖₊ + ‖B‖₊) (‖C‖₊ + ‖D‖₊))
    rw [Fintype.sum_sum_type]
    simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.linfty_opNNNorm_def]
    exact add_le_add
      (Finset.le_sup (f := fun r : m₂ ↦ ∑ j : n₁, ‖C r j‖₊) (Finset.mem_univ i₂))
      (Finset.le_sup (f := fun r : m₂ ↦ ∑ j : n₂, ‖D r j‖₊) (Finset.mem_univ i₂))

end L2Bridge

/-! ### 2. Word-product `L²` operator-norm supremum and JSR equivalence -/

section L2ProductSup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma list_ofFn_add_l2 {α : Type*} {k l : ℕ} (f : Fin (k + l) → α) :
    List.ofFn f =
      List.ofFn (fun r : Fin k ↦ f (Fin.castAdd l r)) ++
        List.ofFn (fun r : Fin l ↦ f (Fin.natAdd k r)) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simp [hik])]; simp
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    rw [List.getElem_append_right (by simp [hki])]
    simp only [List.getElem_ofFn, List.length_ofFn]
    congr 1; ext; simp [Nat.add_sub_of_le hki]

/-- Supremum of the Euclidean (`L²`) operator norms `l2OpNorm (A₀ * ⋯ * Aₖ₋₁)` over length-`k`
words in `S`, guarded to `0` when `ι` is empty, `S` is empty, or `S` is unbounded. -/
noncomputable def jointProductL2OpNormSup (S : Set (Matrix ι ι ℝ)) (k : ℕ) : ℝ :=
  sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
    ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = l2OpNorm (List.ofFn f).prod}

theorem jointProductL2OpNormSup_def (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductL2OpNormSup S k =
      sSup {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
        ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = l2OpNorm (List.ofFn f).prod} := by
  rfl

private lemma bddAbove_l2OpNorm_word_set {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) (k : ℕ) :
    BddAbove {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = l2OpNorm (List.ofFn f).prod} := by
  obtain ⟨M, hM⟩ := (isBounded_iff_bddAbove_l2OpNorm S).mp hS
  refine ⟨(max M 0) ^ k, ?_⟩
  rintro x ⟨_, _, _, f, hf, rfl⟩
  have hprod : ∀ {m : ℕ} (g : Fin m → Matrix ι ι ℝ), (∀ r, g r ∈ S) →
      l2OpNorm (List.ofFn g).prod ≤ (max M 0) ^ m := fun {m} g hg ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, pow_succ']
      exact (l2OpNorm_mul_le _ _).trans <|
        mul_le_mul ((hM ⟨g 0, hg 0, rfl⟩).trans (le_max_left M 0))
          (ih (fun r ↦ g r.succ) (fun r ↦ hg r.succ)) (l2OpNorm_nonneg _) (by positivity)
  exact hprod f hf

private lemma jointProductL2OpNormSup_eq_zero_of_not {S : Set (Matrix ι ι ℝ)}
    (h : ¬ (Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S)) (k : ℕ) :
    jointProductL2OpNormSup S k = 0 := by
  have hem : {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = l2OpNorm (List.ofFn f).prod} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨hι, hSne, hSb, _⟩ ↦ h ⟨hι, hSne, hSb⟩
  rw [jointProductL2OpNormSup_def, hem, Real.sSup_empty]

/-- Nonnegativity of `Matrix.jointProductL2OpNormSup`. -/
theorem jointProductL2OpNormSup_nonneg (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    0 ≤ jointProductL2OpNormSup S k := by
  rw [jointProductL2OpNormSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, rfl⟩
  exact l2OpNorm_nonneg _

@[simp]
theorem jointProductL2OpNormSup_empty (k : ℕ) :
    jointProductL2OpNormSup (∅ : Set (Matrix ι ι ℝ)) k = 0 :=
  jointProductL2OpNormSup_eq_zero_of_not (by simp) k

/-- On an empty index type, `Matrix.jointProductL2OpNormSup` is guarded to `0`. -/
theorem jointProductL2OpNormSup_of_isEmpty [IsEmpty ι] (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductL2OpNormSup S k = 0 :=
  jointProductL2OpNormSup_eq_zero_of_not (fun ⟨hι, _⟩ ↦ isEmptyElim hι.some) k

/-- For an unbounded set `S`, `Matrix.jointProductL2OpNormSup` is guarded to `0`. -/
theorem jointProductL2OpNormSup_of_not_isBounded {S : Set (Matrix ι ι ℝ)}
    (hS : ¬ Bornology.IsBounded S) (k : ℕ) : jointProductL2OpNormSup S k = 0 :=
  jointProductL2OpNormSup_eq_zero_of_not (fun ⟨_, _, hSb⟩ ↦ hS hSb) k

/-- On a nonempty index type, `jointProductL2OpNormSup S 0 = 1` for nonempty bounded `S`. -/
theorem jointProductL2OpNormSup_zero [Nonempty ι] {S : Set (Matrix ι ι ℝ)}
    (hSne : S.Nonempty) (hS : Bornology.IsBounded S) : jointProductL2OpNormSup S 0 = 1 := by
  have hset : {x : ℝ | Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin 0 → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧ x = l2OpNorm (List.ofFn f).prod} = {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ‹Nonempty ι›, hSne, hS, true_and,
      List.ofFn_zero, List.prod_nil, l2OpNorm_one]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨Fin.elim0, fun r ↦ r.elim0, hx⟩⟩
  rw [jointProductL2OpNormSup_def, hset, csSup_singleton]

/-- Every positive-length word product in a bounded set `S` has Euclidean operator norm at most
`jointProductL2OpNormSup S k`. -/
theorem l2OpNorm_list_prod_le_jointProductL2OpNormSup {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 0 < k) {f : Fin k → Matrix ι ι ℝ}
    (hf : ∀ r, f r ∈ S) :
    l2OpNorm (List.ofFn f).prod ≤ jointProductL2OpNormSup S k := by
  by_cases hι : Nonempty ι
  · have hSne : S.Nonempty := ⟨f ⟨0, hk⟩, hf ⟨0, hk⟩⟩
    rw [jointProductL2OpNormSup_def]
    exact le_csSup (bddAbove_l2OpNorm_word_set hS k) ⟨hι, hSne, hS, f, hf, rfl⟩
  · have hem : IsEmpty ι := not_nonempty_iff.mp hι
    have hz : (List.ofFn f).prod = 0 := Subsingleton.elim _ _
    rw [hz, l2OpNorm_zero]
    exact jointProductL2OpNormSup_nonneg S k

/-- Exact formula `jointProductL2OpNormSup {A} k = l2OpNorm (A ^ k)` on a nonempty index type. -/
theorem jointProductL2OpNormSup_singleton [Nonempty ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    jointProductL2OpNormSup ({A} : Set (Matrix ι ι ℝ)) k = l2OpNorm (A ^ k) := by
  have hS : Bornology.IsBounded ({A} : Set (Matrix ι ι ℝ)) := (Set.finite_singleton A).isBounded
  have hset : {x : ℝ | Nonempty ι ∧ ({A} : Set (Matrix ι ι ℝ)).Nonempty ∧
      Bornology.IsBounded ({A} : Set (Matrix ι ι ℝ)) ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ ({A} : Set (Matrix ι ι ℝ))) ∧
        x = l2OpNorm (List.ofFn f).prod} = {l2OpNorm (A ^ k)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ‹Nonempty ι›, Set.singleton_nonempty,
      hS, true_and]
    refine ⟨?_, fun hx ↦ ⟨fun _ ↦ A, fun _ ↦ rfl, ?_⟩⟩
    · rintro ⟨f, hf, rfl⟩
      have hconst : f = fun _ ↦ A := funext fun r ↦ hf r
      rw [hconst, List.ofFn_const, List.prod_replicate]
    · rw [List.ofFn_const, List.prod_replicate, hx]
  rw [jointProductL2OpNormSup_def, hset, csSup_singleton]

/-- Submultiplicativity of `Matrix.jointProductL2OpNormSup` in word length. -/
theorem jointProductL2OpNormSup_add_le (S : Set (Matrix ι ι ℝ)) (k l : ℕ) :
    jointProductL2OpNormSup S (k + l) ≤
      jointProductL2OpNormSup S k * jointProductL2OpNormSup S l := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have ⟨A, hA⟩ := hSne
    rw [jointProductL2OpNormSup_def]
    refine csSup_le ⟨l2OpNorm (List.ofFn fun _ : Fin (k + l) ↦ A).prod,
      hι, hSne, hS, fun _ ↦ A, fun _ ↦ hA, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    rw [list_ofFn_add_l2, List.prod_append]
    refine (l2OpNorm_mul_le _ _).trans (mul_le_mul ?_ ?_ (l2OpNorm_nonneg _)
      (jointProductL2OpNormSup_nonneg S k))
    · rw [jointProductL2OpNormSup_def]
      exact le_csSup (bddAbove_l2OpNorm_word_set hS k)
        ⟨hι, hSne, hS, fun r ↦ f (Fin.castAdd l r), fun r ↦ hf _, rfl⟩
    · rw [jointProductL2OpNormSup_def]
      exact le_csSup (bddAbove_l2OpNorm_word_set hS l)
        ⟨hι, hSne, hS, fun r ↦ f (Fin.natAdd k r), fun r ↦ hf _, rfl⟩
  · rw [jointProductL2OpNormSup_eq_zero_of_not hcond (k + l),
      jointProductL2OpNormSup_eq_zero_of_not hcond k,
      jointProductL2OpNormSup_eq_zero_of_not hcond l, mul_zero]

/-- `Matrix.jointProductL2OpNormSup S` is submultiplicative on `ℕ`. -/
theorem submultiplicative_jointProductL2OpNormSup (S : Set (Matrix ι ι ℝ)) :
    Submultiplicative (jointProductL2OpNormSup S) :=
  jointProductL2OpNormSup_add_le S

/-- Monotonicity of `Matrix.jointProductL2OpNormSup` with respect to set inclusion. -/
theorem jointProductL2OpNormSup_mono {S T : Set (Matrix ι ι ℝ)} (hST : S ⊆ T)
    (hT : Bornology.IsBounded T) (k : ℕ) :
    jointProductL2OpNormSup S k ≤ jointProductL2OpNormSup T k := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty
  · obtain ⟨hι, hSne⟩ := hcond
    have hS : Bornology.IsBounded S := hT.subset hST
    have hTne : T.Nonempty := hSne.mono hST
    have ⟨A, hA⟩ := hSne
    rw [jointProductL2OpNormSup_def]
    refine csSup_le ⟨l2OpNorm (List.ofFn fun _ : Fin k ↦ A).prod,
      hι, hSne, hS, fun _ ↦ A, fun _ ↦ hA, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    rw [jointProductL2OpNormSup_def]
    exact le_csSup (bddAbove_l2OpNorm_word_set hT k) ⟨hι, hTne, hT, f, fun r ↦ hST (hf r), rfl⟩
  · rw [jointProductL2OpNormSup_eq_zero_of_not (fun ⟨h1, h2, _⟩ ↦ hcond ⟨h1, h2⟩)]
    exact jointProductL2OpNormSup_nonneg T k

/-- Fekete convergence of `jointProductL2OpNormSup S k ^ (k : ℝ)⁻¹` to
`Matrix.jointSpectralRadius S`. -/
theorem tendsto_jointSpectralRadius_l2OpNorm (S : Set (Matrix ι ι ℝ)) :
    Tendsto (fun k : ℕ ↦ jointProductL2OpNormSup S k ^ (k : ℝ)⁻¹)
      atTop (𝓝 (jointSpectralRadius S)) := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (@Fintype.card_pos ι _ hι)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr hcard_pos
    have hcongr : ∀ k : ℕ, jointProductL2OpNormSup S k =
        sSup {x : ℝ | ∃ f : Fin k → Matrix ι ι ℝ,
          (∀ r, f r ∈ S) ∧ x = l2OpNorm (List.ofFn f).prod} := fun k ↦ by
      rw [jointProductL2OpNormSup_def]
      congr 1; ext x; simp [hι, hSne, hS]
    have hlim := tendsto_jointSpectralRadius_of_equiv_norm hSne hS l2OpNorm
      (inv_pos.mpr hcard_pos) hsqrt_pos fun M ↦
        ⟨(inv_mul_le_iff₀ hcard_pos).mpr (linftyOpNorm_le_card_mul_l2OpNorm M),
          l2OpNorm_le_sqrt_card_mul_linftyOpNorm M⟩
    exact hlim.congr fun k ↦ by rw [hcongr k]
  · have hJ0 : jointSpectralRadius S = 0 := by
      rcases not_and_or.mp hcond with hι | hrest
      · have hem : IsEmpty ι := not_nonempty_iff.mp hι
        exact jointSpectralRadius_of_isEmpty S
      · rcases not_and_or.mp hrest with hSne | hSb
        · rw [Set.not_nonempty_iff_eq_empty.mp hSne, jointSpectralRadius_empty]
        · exact jointSpectralRadius_of_not_isBounded hSb
    rw [hJ0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [jointProductL2OpNormSup_eq_zero_of_not hcond k,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))]

/-- For every positive `k`,
`Matrix.jointSpectralRadius S ≤ jointProductL2OpNormSup S k ^ (k : ℝ)⁻¹`. -/
theorem jointSpectralRadius_le_jointProductL2OpNormSup_rpow (S : Set (Matrix ι ι ℝ))
    {k : ℕ} (hk : 0 < k) :
    jointSpectralRadius S ≤ jointProductL2OpNormSup S k ^ (k : ℝ)⁻¹ := by
  have hsub := submultiplicative_jointProductL2OpNormSup S
  have heq : hsub.lim = jointSpectralRadius S :=
    tendsto_nhds_unique (hsub.tendsto_lim (jointProductL2OpNormSup_nonneg S))
      (tendsto_jointSpectralRadius_l2OpNorm S)
  rw [← heq]
  exact hsub.lim_le_rpow (jointProductL2OpNormSup_nonneg S) hk.ne'

/-- Uniform Euclidean operator-norm upper bound on `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_le_of_l2OpNorm_le {S : Set (Matrix ι ι ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ A ∈ S, l2OpNorm A ≤ M) :
    jointSpectralRadius S ≤ M := by
  by_cases hcond : Nonempty ι ∧ S.Nonempty
  · obtain ⟨hι, hSne⟩ := hcond
    have hSb : Bornology.IsBounded S :=
      (isBounded_iff_bddAbove_l2OpNorm S).mpr ⟨M, fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hS A hA⟩
    have h1 : jointProductL2OpNormSup S 1 ≤ M := by
      have ⟨A₀, hA₀⟩ := hSne
      rw [jointProductL2OpNormSup_def]
      refine csSup_le ⟨l2OpNorm (List.ofFn fun _ : Fin 1 ↦ A₀).prod,
        hι, hSne, hSb, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      simpa using hS (f 0) (hf 0)
    exact (jointSpectralRadius_le_jointProductL2OpNormSup_rpow S Nat.one_pos).trans
      (by simpa using h1)
  · have hJ0 : jointSpectralRadius S = 0 := by
      by_cases hι : Nonempty ι
      · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦ hcond ⟨hι, h⟩
        simp [hS0]
      · have hem : IsEmpty ι := not_nonempty_iff.mp hι
        exact jointSpectralRadius_of_isEmpty S
    linarith

end L2ProductSup

/-! ### 3. Similarity, isometric conjugation, reindexing, and lag-zero invariance -/

section ConjugationAndLag

private lemma nonempty_iff_of_mul_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) : Nonempty ι ↔ Nonempty κ := by
  constructor
  · rintro ⟨i⟩; by_contra hκ
    have hem : IsEmpty κ := not_nonempty_iff.mp hκ
    have h01 : (P * Q) i i = (1 : Matrix ι ι ℝ) i i := congrFun (congrFun hPQ i) i
    simp [Matrix.mul_apply] at h01
  · rintro ⟨k⟩; by_contra hι
    have hem : IsEmpty ι := not_nonempty_iff.mp hι
    have h01 : (Q * P) k k = (1 : Matrix κ κ ℝ) k k := congrFun (congrFun hQP k) k
    simp [Matrix.mul_apply] at h01

private lemma list_ofFn_conj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {k : ℕ} (g : Fin k → Matrix ι ι ℝ) :
    (List.ofFn fun r : Fin k ↦ Q * g r * P).prod = Q * (List.ofFn g).prod * P := by
  induction k with
  | zero => simp [hQP]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun r ↦ g r.succ), List.ofFn_succ, List.prod_cons]
    calc (Q * g 0 * P) * (Q * (List.ofFn fun r ↦ g r.succ).prod * P)
        = Q * g 0 * (P * Q) * (List.ofFn fun r ↦ g r.succ).prod * P := by
          simp only [Matrix.mul_assoc]
      _ = Q * (g 0 * (List.ofFn fun r ↦ g r.succ).prod) * P := by
          rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma isBounded_image_conj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : Set (Matrix ι ι ℝ))
    {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ} :
    Bornology.IsBounded S → Bornology.IsBounded ((fun M ↦ Q * M * P) '' S) := by
  intro hS
  rw [isBounded_iff_bddAbove_linfty_opNorm] at hS ⊢
  obtain ⟨C, hC⟩ := hS
  refine ⟨‖Q‖ * max C 0 * ‖P‖, ?_⟩
  rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  have hMle : ‖M‖ ≤ max C 0 := (hC ⟨M, hM, rfl⟩).trans (le_max_left C 0)
  exact (Matrix.linfty_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hMle (norm_nonneg Q)))
    (norm_nonneg P)

private lemma image_conj_cancel {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (S : Set (Matrix ι ι ℝ))
    {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ} (hPQ : P * Q = 1) :
    (fun N ↦ P * N * Q) '' ((fun M ↦ Q * M * P) '' S) = S := by
  ext M
  have hNM : ∀ N : Matrix ι ι ℝ, P * (Q * N * P) * Q = N := fun N ↦ by
    calc P * (Q * N * P) * Q = (P * Q) * N * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  constructor
  · rintro ⟨_, ⟨N, hN, rfl⟩, rfl⟩; simpa [hNM] using hN
  · intro hM; exact ⟨Q * M * P, ⟨M, hM, rfl⟩, hNM M⟩

private lemma jointSpectralRadius_conj_isometry_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : Set (Matrix ι ι ℝ))
    {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    jointSpectralRadius ((fun M ↦ Q * M * P) '' S) ≤ jointSpectralRadius S := by
  let T := (fun M ↦ Q * M * P) '' S
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have hκ : Nonempty κ := (nonempty_iff_of_mul_eq_one hPQ hQP).mp hι
    have hTne : T.Nonempty := hSne.image _
    have hT : Bornology.IsBounded T := isBounded_image_conj S hS
    set C : ℝ := max 1 (‖Q‖ * ‖P‖)
    have hCpos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    have hsup_le : ∀ k : ℕ, 0 < k →
        jointProductOpNormSup T k ≤ C * jointProductOpNormSup S k := fun k hk ↦ by
      obtain ⟨M₀, hM₀⟩ := hSne
      rw [jointProductOpNormSup_def]
      refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ Q * M₀ * P).prod‖,
        hκ, hTne, hT, fun _ ↦ Q * M₀ * P, fun _ ↦ ⟨M₀, hM₀, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      choose g hg hgf using fun r ↦ hf r
      have hf_eq : f = fun r ↦ Q * g r * P := funext fun r ↦ (hgf r).symm
      rw [hf_eq, list_ofFn_conj hPQ hQP g]
      have hnorm : ‖Q * (List.ofFn g).prod * P‖ ≤ (‖Q‖ * ‖P‖) * ‖(List.ofFn g).prod‖ :=
        (Matrix.linfty_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg P)) |>.trans_eq
          (by ring)
      exact hnorm.trans <| mul_le_mul (le_max_right 1 _)
        (norm_list_prod_le_jointProductOpNormSup hS hk hg) (norm_nonneg _) hCpos.le
    have hconst : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_const_rpow hCpos.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat
    have hlimS : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹ * jointProductOpNormSup S k ^ (k : ℝ)⁻¹)
        atTop (𝓝 (jointSpectralRadius S)) := by
      simpa using hconst.mul (tendsto_jointSpectralRadius_opNorm S)
    refine le_of_tendsto_of_tendsto' (tendsto_jointSpectralRadius_opNorm T) hlimS fun k ↦ ?_
    by_cases hk : 0 < k
    · have hr := Real.rpow_le_rpow (jointProductOpNormSup_nonneg T k) (hsup_le k hk)
        (inv_nonneg.mpr (Nat.cast_nonneg k))
      rwa [Real.mul_rpow hCpos.le (jointProductOpNormSup_nonneg S k)] at hr
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  · have hnotT : ¬ (Nonempty κ ∧ T.Nonempty ∧ Bornology.IsBounded T) := by
      rintro ⟨hκ, hTne, hT⟩
      refine hcond ⟨(nonempty_iff_of_mul_eq_one hPQ hQP).mpr hκ, hTne.of_image, ?_⟩
      rw [← image_conj_cancel S hPQ]
      exact isBounded_image_conj T hT
    have hJ0 : jointSpectralRadius T = 0 := by
      rcases not_and_or.mp hnotT with hκ | hrest
      · have hem : IsEmpty κ := not_nonempty_iff.mp hκ; exact jointSpectralRadius_of_isEmpty T
      · rcases not_and_or.mp hrest with hTne | hTb
        · rw [Set.not_nonempty_iff_eq_empty.mp hTne, jointSpectralRadius_empty]
        · exact jointSpectralRadius_of_not_isBounded hTb
    rw [hJ0]; exact jointSpectralRadius_nonneg S

/-- Similarity and rectangular isometric conjugation invariance of `Matrix.jointSpectralRadius`:
whenever `P : Matrix ι κ ℝ` and `Q : Matrix κ ι ℝ` satisfy `P * Q = 1` and `Q * P = 1`,
`jointSpectralRadius ((fun M ↦ Q * M * P) '' S) = jointSpectralRadius S`. -/
theorem jointSpectralRadius_conj_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : Set (Matrix ι ι ℝ))
    {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    jointSpectralRadius ((fun M ↦ Q * M * P) '' S) = jointSpectralRadius S := by
  refine le_antisymm (jointSpectralRadius_conj_isometry_le S hPQ hQP) ?_
  conv_lhs => rw [← image_conj_cancel S hPQ]
  exact jointSpectralRadius_conj_isometry_le _ hQP hPQ

/-- Similarity invariance of `Matrix.jointSpectralRadius` under conjugation by any invertible
square matrix `P`. -/
theorem jointSpectralRadius_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (Matrix ι ι ℝ)) {P : Matrix ι ι ℝ} (hP : IsUnit P) :
    jointSpectralRadius ((fun M ↦ P⁻¹ * M * P) '' S) = jointSpectralRadius S := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  exact jointSpectralRadius_conj_isometry S (Matrix.mul_nonsing_inv P hdet)
    (Matrix.nonsing_inv_mul P hdet)

/-- Orthogonal conjugation invariance of `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (Matrix ι ι ℝ)) {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.orthogonalGroup ι ℝ) :
    jointSpectralRadius ((fun M ↦ Uᵀ * M * U) '' S) = jointSpectralRadius S :=
  jointSpectralRadius_conj_isometry S ((Matrix.mem_orthogonalGroup_iff ι ℝ).mp hU)
    ((Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hU)

/-- Reindexing rows and columns along an equivalence preserves `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius ((fun M : Matrix ι ι ℝ ↦ M.submatrix e e) '' S) =
      jointSpectralRadius S := by
  let P : Matrix ι κ ℝ := (1 : Matrix ι ι ℝ).submatrix id e
  let Q : Matrix κ ι ℝ := (1 : Matrix ι ι ℝ).submatrix e id
  have hPQ : P * Q = 1 := by
    ext i₁ i₂
    simp only [P, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i₂)]
    · by_cases h : i₁ = i₂ <;> simp [h]
    · intro j _ hj
      have hj' : e j ≠ i₂ := fun heq ↦ hj (e.symm_apply_eq.mpr heq.symm).symm
      simp [hj']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hQP : Q * P = 1 := by
    ext j₁ j₂
    simp only [P, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (e j₁)]
    · by_cases h : j₁ = j₂ <;> simp [h]
    · intro i _ hi; simp [hi.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have himg : (fun M : Matrix ι ι ℝ ↦ M.submatrix e e) '' S = (fun M ↦ Q * M * P) '' S := by
    ext N; congr! 2 with M; ext j₁ j₂
    simp [P, Q, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [himg]
  exact jointSpectralRadius_conj_isometry S hPQ hQP

private lemma list_ofFn_lagZero {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (g : Fin (k + 1) → Matrix ι ι ℝ) :
    (List.ofFn fun r : Fin (k + 1) ↦
      fromBlocks (g r) (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ)).prod =
      fromBlocks (List.ofFn g).prod (0 : Matrix ι ι ℝ)
        (List.ofFn fun r : Fin k ↦ g r.succ).prod (0 : Matrix ι ι ℝ) := by
  induction k with
  | zero => simp [List.ofFn_succ]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun r ↦ g r.succ), Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]

/-- Zero-momentum lag augmentation leaves `Matrix.jointSpectralRadius` invariant:
replacing every `M ∈ S` by the block companion matrix `fromBlocks M 0 1 0` preserves
`jointSpectralRadius`. -/
theorem jointSpectralRadius_lagZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius
        ((fun M ↦ fromBlocks M (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ)) '' S) =
      jointSpectralRadius S := by
  let aug : Matrix ι ι ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    fun M ↦ fromBlocks M (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ)
  let S' := aug '' S
  change jointSpectralRadius S' = jointSpectralRadius S
  have hBdd_iff : Bornology.IsBounded S' ↔ Bornology.IsBounded S := by
    rw [isBounded_iff_bddAbove_linfty_opNorm, isBounded_iff_bddAbove_linfty_opNorm]
    constructor
    · rintro ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨M, hM, rfl⟩
      exact (linfty_opNorm_toBlocks₁₁_le (aug M)).trans (hC ⟨aug M, ⟨M, hM, rfl⟩, rfl⟩)
    · rintro ⟨C, hC⟩; refine ⟨max C 1, ?_⟩; rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      dsimp only
      rw [show ‖aug M‖ = max ‖M‖ ‖(1 : Matrix ι ι ℝ)‖ from
        linfty_opNorm_fromBlocks_zero_col M (1 : Matrix ι ι ℝ)]
      have h1 : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
        by_cases hι : Nonempty ι
        · simp
        · have hem : IsEmpty ι := not_nonempty_iff.mp hι
          have h1z : (1 : Matrix ι ι ℝ) = 0 := Subsingleton.elim _ _
          simp [h1z]
      exact max_le ((hC ⟨M, hM, rfl⟩).trans (le_max_left C 1)) (h1.trans (le_max_right C 1))
  by_cases hcond : Nonempty ι ∧ S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hι, hSne, hS⟩ := hcond
    have hι' : Nonempty (ι ⊕ ι) := ⟨Sum.inl hι.some⟩
    have hS'ne : S'.Nonempty := hSne.image aug
    have hS' : Bornology.IsBounded S' := hBdd_iff.mpr hS
    have hlow : ∀ m : ℕ, 1 ≤ m →
        jointProductOpNormSup S (m + 1) ≤ jointProductOpNormSup S' (m + 1) := fun m _ ↦ by
      have ⟨M₀, hM₀⟩ := hSne
      rw [jointProductOpNormSup_def]
      refine csSup_le ⟨‖(List.ofFn fun _ : Fin (m + 1) ↦ M₀).prod‖,
        hι, hSne, hS, fun _ ↦ M₀, fun _ ↦ hM₀, rfl⟩ ?_
      rintro _ ⟨_, _, _, g, hg, rfl⟩
      have hnorm : ‖(List.ofFn g).prod‖ ≤ ‖(List.ofFn fun r ↦ aug (g r)).prod‖ := by
        rw [list_ofFn_lagZero g, linfty_opNorm_fromBlocks_zero_col]; exact le_max_left _ _
      exact hnorm.trans (norm_list_prod_le_jointProductOpNormSup hS' (by omega : 0 < m + 1)
        fun r ↦ ⟨g r, hg r, rfl⟩)
    have hupp : ∀ m : ℕ, 1 ≤ m →
        jointProductOpNormSup S' (m + 1) ≤
          max (jointProductOpNormSup S (m + 1)) (jointProductOpNormSup S m) := fun m hm ↦ by
      have ⟨M₀, hM₀⟩ := hSne
      rw [jointProductOpNormSup_def]
      refine csSup_le ⟨‖(List.ofFn fun _ : Fin (m + 1) ↦ aug M₀).prod‖,
        hι', hS'ne, hS', fun _ ↦ aug M₀, fun _ ↦ ⟨M₀, hM₀, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      choose g hg hgf using fun r ↦ hf r
      have hf_eq : f = fun r ↦ aug (g r) := funext fun r ↦ (hgf r).symm
      rw [hf_eq, list_ofFn_lagZero g, linfty_opNorm_fromBlocks_zero_col]
      exact max_le_max
        (norm_list_prod_le_jointProductOpNormSup hS (by omega : 0 < m + 1) hg)
        (norm_list_prod_le_jointProductOpNormSup hS hm fun r ↦ hg r.succ)
    have hlimS := tendsto_jointSpectralRadius_opNorm S
    have hlimS_shift :
        Tendsto (fun m : ℕ ↦ jointProductOpNormSup S (m + 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹)
          atTop (𝓝 (jointSpectralRadius S)) :=
      hlimS.comp (tendsto_add_atTop_nat 1)
    have hlimS'_shift :
        Tendsto (fun m : ℕ ↦ jointProductOpNormSup S' (m + 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹)
          atTop (𝓝 (jointSpectralRadius S')) :=
      (tendsto_jointSpectralRadius_opNorm S').comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hden : Tendsto (fun m : ℕ ↦ 1 + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero_nat
      have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (1 + (m : ℝ)⁻¹)) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div hden (by norm_num)
      rw [add_zero, div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hm0]
    have hpow_shift : Tendsto (fun m : ℕ ↦ jointProductOpNormSup S m ^ ((m + 1 : ℕ) : ℝ)⁻¹)
        atTop (𝓝 (jointSpectralRadius S)) := by
      have hr := hlimS.rpow hratio (Or.inr zero_lt_one)
      rw [Real.rpow_one] at hr
      refine hr.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_mul (jointProductOpNormSup_nonneg S m)]
      congr 1; push_cast; field_simp [hm0]
    have hmax_lim : Tendsto (fun m : ℕ ↦
        max (jointProductOpNormSup S (m + 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹)
          (jointProductOpNormSup S m ^ ((m + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (jointSpectralRadius S)) := by
      simpa using hlimS_shift.max hpow_shift
    refine tendsto_nhds_unique hlimS'_shift
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimS_shift hmax_lim ?_ ?_)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact Real.rpow_le_rpow (jointProductOpNormSup_nonneg S (m + 1)) (hlow m hm) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h1 : jointProductOpNormSup S' (m + 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹ ≤
          (max (jointProductOpNormSup S (m + 1)) (jointProductOpNormSup S m)) ^
            ((m + 1 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (jointProductOpNormSup_nonneg S' (m + 1)) (hupp m hm) (by positivity)
      rcases le_total (jointProductOpNormSup S (m + 1)) (jointProductOpNormSup S m) with hle | hle
      · exact h1.trans (by rw [max_eq_right hle]; exact le_max_right _ _)
      · exact h1.trans (by rw [max_eq_left hle]; exact le_max_left _ _)
  · have hJ0 : jointSpectralRadius S = 0 := by
      rcases not_and_or.mp hcond with hι | hrest
      · have hem : IsEmpty ι := not_nonempty_iff.mp hι; exact jointSpectralRadius_of_isEmpty S
      · rcases not_and_or.mp hrest with hSne | hSb
        · rw [Set.not_nonempty_iff_eq_empty.mp hSne, jointSpectralRadius_empty]
        · exact jointSpectralRadius_of_not_isBounded hSb
    have hnot' : ¬ (Nonempty (ι ⊕ ι) ∧ S'.Nonempty ∧ Bornology.IsBounded S') := by
      rintro ⟨hι', hS'ne, hS'⟩
      refine hcond ⟨?_, hS'ne.of_image, hBdd_iff.mp hS'⟩
      rcases hι' with ⟨i | i⟩ <;> exact ⟨i⟩
    have hJ'0 : jointSpectralRadius S' = 0 := by
      rcases not_and_or.mp hnot' with hι' | hrest
      · have hem : IsEmpty (ι ⊕ ι) := not_nonempty_iff.mp hι'
        exact jointSpectralRadius_of_isEmpty S'
      · rcases not_and_or.mp hrest with hS'ne | hS'b
        · rw [Set.not_nonempty_iff_eq_empty.mp hS'ne, jointSpectralRadius_empty]
        · exact jointSpectralRadius_of_not_isBounded hS'b
    rw [hJ0, hJ'0]

end ConjugationAndLag

/-! ### 4. Block upper-triangular JSR decomposition and witness -/

section BlockTriangular

private lemma word_norm_le_of_jsr_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) (hSne : S.Nonempty)
    {δ : ℝ} (hδ_gt : jointSpectralRadius S < δ) (hδ_pos : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (h : Fin m → Matrix ι ι ℝ), (∀ r, h r ∈ S) →
      ‖(List.ofFn h).prod‖ ≤ C * δ ^ m := by
  obtain ⟨C₀, _, hbound⟩ :=
    exists_backwardProd_norm_le_pow_of_jointSpectralRadius_lt hS hδ_gt hδ_pos
  refine ⟨max 1 C₀, le_max_left _ _, fun m h hh ↦ ?_⟩
  obtain ⟨A₀, hA₀⟩ := hSne
  let A : ℕ → Matrix ι ι ℝ := fun t ↦ if ht : t < m then h ⟨m - 1 - t, by omega⟩ else A₀
  have hA : ∀ t, A t ∈ S := fun t ↦ by dsimp [A]; split_ifs <;> [exact hh _; exact hA₀]
  have hprod : backwardProd A m 0 = (List.ofFn h).prod := by
    rw [backwardProd_eq_list_ofFn_prod]
    congr 1; refine List.ofFn_inj.mpr (funext fun r ↦ ?_)
    have hr : m - 1 - r.val < m := by omega
    have hidx : (⟨m - 1 - (m - 1 - r.val), by omega⟩ : Fin m) = r := by ext; dsimp; omega
    simp only [A, hr, ↓reduceDIte, hidx]
  rw [← hprod]
  exact (hbound A hA m).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (pow_nonneg hδ_pos.le m))

private lemma list_ofFn_congr_len {α : Type*} {n m : ℕ} (h : n = m)
    (f : Fin n → α) (g : Fin m → α) (hfg : ∀ i : Fin n, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    List.ofFn f = List.ofFn g := by
  subst h; congr 1; exact funext hfg

private lemma list_ofFn_fromBlocks_upper {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {k : ℕ} (g : Fin k → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (hg : ∀ r, (g r).toBlocks₂₁ = 0) :
    (List.ofFn g).prod.toBlocks₂₁ = 0 ∧
      (List.ofFn g).prod.toBlocks₁₁ = (List.ofFn fun r ↦ (g r).toBlocks₁₁).prod ∧
      (List.ofFn g).prod.toBlocks₂₂ = (List.ofFn fun r ↦ (g r).toBlocks₂₂).prod ∧
      (List.ofFn g).prod.toBlocks₁₂ =
        ∑ j : Fin k,
          (List.ofFn fun r : Fin j.val ↦ (g ⟨r.val, lt_trans r.isLt j.isLt⟩).toBlocks₁₁).prod *
            (g j).toBlocks₁₂ *
            (List.ofFn fun r : Fin (k - 1 - j.val) ↦
              (g ⟨j.val + 1 + r.val, by omega⟩).toBlocks₂₂).prod := by
  induction k with
  | zero => simp [List.ofFn_zero, List.prod_nil, ← Matrix.fromBlocks_one]
  | succ k ih =>
    have ih' := ih (fun r ↦ g r.succ) (fun r ↦ hg r.succ)
    set P := (List.ofFn fun r : Fin k ↦ g r.succ).prod
    have hmul : g 0 * P = fromBlocks ((g 0).toBlocks₁₁ * P.toBlocks₁₁)
        ((g 0).toBlocks₁₁ * P.toBlocks₁₂ + (g 0).toBlocks₁₂ * P.toBlocks₂₂)
        0 ((g 0).toBlocks₂₂ * P.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (g 0), ← Matrix.fromBlocks_toBlocks P]
      rw [hg 0, ih'.1, Matrix.fromBlocks_multiply]; simp
    rw [List.ofFn_succ, List.prod_cons]
    change (g 0 * P).toBlocks₂₁ = 0 ∧ _
    rw [hmul]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [ih'.2.1, List.ofFn_succ, List.prod_cons]
    · simp [ih'.2.2.1, List.ofFn_succ, List.prod_cons]
    · rw [Matrix.toBlocks_fromBlocks₁₂, ih'.2.2.1, ih'.2.2.2, Fin.sum_univ_succ]
      conv_lhs => enter [1]; rw [Matrix.mul_sum]
      rw [add_comm]
      congr 1
      · simp only [Fin.val_zero, List.ofFn_zero, List.prod_nil, Matrix.one_mul]
        congr 2
        exact list_ofFn_congr_len (by omega) _ _ fun r ↦ by congr 2; ext; simp; omega
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 2
        · have hpre : (List.ofFn fun r : Fin (j.succ : Fin (k + 1)).val ↦
              (g ⟨r.val, lt_trans r.isLt j.succ.isLt⟩).toBlocks₁₁) =
              (g 0).toBlocks₁₁ :: List.ofFn fun r : Fin j.val ↦
                (g (Fin.succ ⟨r.val, lt_trans r.isLt j.isLt⟩)).toBlocks₁₁ := by
            rw [list_ofFn_congr_len (Fin.val_succ j) _
              (fun r : Fin (j.val + 1) ↦ (g ⟨r.val, lt_trans r.isLt j.succ.isLt⟩).toBlocks₁₁)
              (fun r ↦ rfl), List.ofFn_succ]
            rfl
          rw [hpre, List.prod_cons]
        · exact list_ofFn_congr_len (by rw [Fin.val_succ]; omega) _ _ fun r ↦ by
            congr 2; ext; simp; omega

/-- Block upper-triangular joint spectral radius decomposition for a bounded family of `2 × 2`
block matrices `S ⊆ M_{ι ⊕ κ}(ℝ)` with zero lower-left block `toBlocks₂₁ = 0`. -/
theorem jointSpectralRadius_fromBlocks_upper {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Set (Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)}
    (hS : Bornology.IsBounded S) (hlow : ∀ M ∈ S, M.toBlocks₂₁ = 0) :
    jointSpectralRadius S =
      max (jointSpectralRadius (Matrix.toBlocks₁₁ '' S))
        (jointSpectralRadius (Matrix.toBlocks₂₂ '' S)) := by
  let S₁ := Matrix.toBlocks₁₁ '' S
  let S₂ := Matrix.toBlocks₂₂ '' S
  have hS₁ : Bornology.IsBounded S₁ := by
    rw [isBounded_iff_bddAbove_linfty_opNorm] at hS ⊢
    obtain ⟨C, hC⟩ := hS
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    exact (linfty_opNorm_toBlocks₁₁_le M).trans (hC ⟨M, hM, rfl⟩)
  have hS₂ : Bornology.IsBounded S₂ := by
    rw [isBounded_iff_bddAbove_linfty_opNorm] at hS ⊢
    obtain ⟨C, hC⟩ := hS
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    exact (linfty_opNorm_toBlocks₂₂_le M).trans (hC ⟨M, hM, rfl⟩)
  by_cases hSne : S.Nonempty
  · have hlower₁ : jointSpectralRadius S₁ ≤ jointSpectralRadius S := by
      by_cases hι : Nonempty ι
      · have hS₁ne : S₁.Nonempty := hSne.image _
        refine le_of_tendsto_of_tendsto' (tendsto_jointSpectralRadius_opNorm S₁)
          (tendsto_jointSpectralRadius_opNorm S) fun k ↦ ?_
        by_cases hk : 0 < k
        · refine Real.rpow_le_rpow (jointProductOpNormSup_nonneg S₁ k) ?_ (by positivity)
          have ⟨M₀, hM₀⟩ := hSne
          rw [jointProductOpNormSup_def]
          refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ M₀.toBlocks₁₁).prod‖,
            hι, hS₁ne, hS₁, fun _ ↦ M₀.toBlocks₁₁, fun _ ↦ ⟨M₀, hM₀, rfl⟩, rfl⟩ ?_
          rintro _ ⟨_, _, _, f, hf, rfl⟩
          choose g hg hgf using fun r ↦ hf r
          have hf_eq : f = fun r ↦ (g r).toBlocks₁₁ := funext fun r ↦ (hgf r).symm
          rw [hf_eq, ← (list_ofFn_fromBlocks_upper g fun r ↦ hlow (g r) (hg r)).2.1]
          exact (linfty_opNorm_toBlocks₁₁_le _).trans
            (norm_list_prod_le_jointProductOpNormSup hS hk hg)
        · have hk0 : k = 0 := by omega
          subst hk0; simp
      · have hem : IsEmpty ι := not_nonempty_iff.mp hι
        rw [jointSpectralRadius_of_isEmpty]; exact jointSpectralRadius_nonneg S
    have hlower₂ : jointSpectralRadius S₂ ≤ jointSpectralRadius S := by
      by_cases hκ : Nonempty κ
      · have hS₂ne : S₂.Nonempty := hSne.image _
        refine le_of_tendsto_of_tendsto' (tendsto_jointSpectralRadius_opNorm S₂)
          (tendsto_jointSpectralRadius_opNorm S) fun k ↦ ?_
        by_cases hk : 0 < k
        · refine Real.rpow_le_rpow (jointProductOpNormSup_nonneg S₂ k) ?_ (by positivity)
          have ⟨M₀, hM₀⟩ := hSne
          rw [jointProductOpNormSup_def]
          refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ M₀.toBlocks₂₂).prod‖,
            hκ, hS₂ne, hS₂, fun _ ↦ M₀.toBlocks₂₂, fun _ ↦ ⟨M₀, hM₀, rfl⟩, rfl⟩ ?_
          rintro _ ⟨_, _, _, f, hf, rfl⟩
          choose g hg hgf using fun r ↦ hf r
          have hf_eq : f = fun r ↦ (g r).toBlocks₂₂ := funext fun r ↦ (hgf r).symm
          rw [hf_eq, ← (list_ofFn_fromBlocks_upper g fun r ↦ hlow (g r) (hg r)).2.2.1]
          exact (linfty_opNorm_toBlocks₂₂_le _).trans
            (norm_list_prod_le_jointProductOpNormSup hS hk hg)
        · have hk0 : k = 0 := by omega
          subst hk0; simp
      · have hem : IsEmpty κ := not_nonempty_iff.mp hκ
        rw [jointSpectralRadius_of_isEmpty]; exact jointSpectralRadius_nonneg S
    have hupper :
        jointSpectralRadius S ≤ max (jointSpectralRadius S₁) (jointSpectralRadius S₂) := by
      refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
      have hδpos : 0 < δ := (le_max_of_le_left (jointSpectralRadius_nonneg S₁)).trans_lt hδ
      obtain ⟨C₁, hC₁, hb₁⟩ :=
        word_norm_le_of_jsr_lt hS₁ (hSne.image _) ((le_max_left _ _).trans_lt hδ) hδpos
      obtain ⟨C₂, _, hb₂⟩ :=
        word_norm_le_of_jsr_lt hS₂ (hSne.image _) ((le_max_right _ _).trans_lt hδ) hδpos
      have ⟨M₀, hM₀⟩ := hSne
      obtain ⟨M_max, hM_max⟩ := (isBounded_iff_bddAbove_linfty_opNorm S).mp hS
      let M_E : ℝ := max 0 M_max
      have hME_nn : 0 ≤ M_E := le_max_left 0 M_max
      have hME : ∀ M ∈ S, ‖M.toBlocks₁₂‖ ≤ M_E := fun M hM ↦
        (linfty_opNorm_toBlocks₁₂_le M).trans ((hM_max ⟨M, hM, rfl⟩).trans (le_max_right 0 M_max))
      let C : ℝ := max C₁ C₂
      have hC1 : 1 ≤ C := hC₁.trans (le_max_left C₁ C₂)
      have hC0 : 0 ≤ C := zero_le_one.trans hC1
      let B₀ : ℝ := (C * δ + C ^ 2 * M_E + 1) * δ⁻¹
      have hB₀_pos : 0 < B₀ := by positivity
      have hprod_le : ∀ {k : ℕ} (hk : 0 < k) (g : Fin k → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ),
          (∀ r, g r ∈ S) → ‖(List.ofFn g).prod‖ ≤ (k : ℝ) * B₀ * δ ^ k := fun {k} hk g hg ↦ by
        have hblk := list_ofFn_fromBlocks_upper g fun r ↦ hlow (g r) (hg r)
        set P := (List.ofFn g).prod
        have hδeq : δ ^ k = δ * δ ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        have hP11 : ‖P.toBlocks₁₁‖ ≤ C * δ * δ ^ (k - 1) := by
          rw [hblk.2.1]
          calc ‖(List.ofFn fun r ↦ (g r).toBlocks₁₁).prod‖
              ≤ C₁ * δ ^ k := hb₁ k _ fun r ↦ ⟨g r, hg r, rfl⟩
            _ ≤ C * δ ^ k :=
                mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg hδpos.le k)
            _ = C * δ * δ ^ (k - 1) := by rw [hδeq, mul_assoc]
        have hP22 : ‖P.toBlocks₂₂‖ ≤ C * δ * δ ^ (k - 1) := by
          rw [hblk.2.2.1]
          calc ‖(List.ofFn fun r ↦ (g r).toBlocks₂₂).prod‖
              ≤ C₂ * δ ^ k := hb₂ k _ fun r ↦ ⟨g r, hg r, rfl⟩
            _ ≤ C * δ ^ k :=
                mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hδpos.le k)
            _ = C * δ * δ ^ (k - 1) := by rw [hδeq, mul_assoc]
        have hP12 : ‖P.toBlocks₁₂‖ ≤ (k : ℝ) * (C ^ 2 * M_E * δ ^ (k - 1)) := by
          rw [hblk.2.2.2]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j : Fin k, ‖(List.ofFn fun r : Fin j.val ↦
                  (g ⟨r.val, lt_trans r.isLt j.isLt⟩).toBlocks₁₁).prod * (g j).toBlocks₁₂ *
                  (List.ofFn fun r : Fin (k - 1 - j.val) ↦
                    (g ⟨j.val + 1 + r.val, by omega⟩).toBlocks₂₂).prod‖
              ≤ ∑ j : Fin k, C ^ 2 * M_E * δ ^ (k - 1) := Finset.sum_le_sum fun j _ ↦ by
                have hp : ‖(List.ofFn fun r : Fin j.val ↦
                    (g ⟨r.val, lt_trans r.isLt j.isLt⟩).toBlocks₁₁).prod‖ ≤ C * δ ^ j.val :=
                  (hb₁ j.val _ fun r ↦ ⟨g ⟨r.val, lt_trans r.isLt j.isLt⟩, hg _, rfl⟩).trans
                    (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg hδpos.le j.val))
                have hs : ‖(List.ofFn fun r : Fin (k - 1 - j.val) ↦
                    (g ⟨j.val + 1 + r.val, by omega⟩).toBlocks₂₂).prod‖ ≤
                      C * δ ^ (k - 1 - j.val) :=
                  (hb₂ (k - 1 - j.val) _ fun r ↦
                      ⟨g ⟨j.val + 1 + r.val, by omega⟩, hg _, rfl⟩).trans
                    (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hδpos.le _))
                have hm : ‖(g j).toBlocks₁₂‖ ≤ M_E := hME (g j) (hg j)
                have hmul1 := (Matrix.linfty_opNorm_mul _ _).trans <|
                  mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
                    (mul_le_mul hp hm (norm_nonneg _) (by positivity))) hs
                    (norm_nonneg _) (by positivity)
                have hexp : j.val + (k - 1 - j.val) = k - 1 := by omega
                refine hmul1.trans_eq ?_
                calc C * δ ^ j.val * M_E * (C * δ ^ (k - 1 - j.val))
                    = C ^ 2 * M_E * (δ ^ j.val * δ ^ (k - 1 - j.val)) := by ring
                  _ = C ^ 2 * M_E * δ ^ (j.val + (k - 1 - j.val)) := by rw [← pow_add]
                  _ = C ^ 2 * M_E * δ ^ (k - 1) := by rw [hexp]
            _ = (k : ℝ) * (C ^ 2 * M_E * δ ^ (k - 1)) := by simp
        have hPnorm : ‖P‖ ≤ max (‖P.toBlocks₁₁‖ + ‖P.toBlocks₁₂‖) ‖P.toBlocks₂₂‖ := by
          conv_lhs => rw [← Matrix.fromBlocks_toBlocks P, hblk.1]
          simpa using linfty_opNorm_fromBlocks_le P.toBlocks₁₁ P.toBlocks₁₂ 0 P.toBlocks₂₂
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hB₀_eq :
            (k : ℝ) * B₀ * δ ^ k = (k : ℝ) * (C * δ + C ^ 2 * M_E + 1) * δ ^ (k - 1) := by
          dsimp [B₀]; rw [hδeq]; field_simp [hδpos.ne']
        have hterm1 : ‖P.toBlocks₁₁‖ + ‖P.toBlocks₁₂‖ ≤ (k : ℝ) * B₀ * δ ^ k := by
          rw [hB₀_eq]
          have h1 : C * δ * δ ^ (k - 1) ≤ (k : ℝ) * (C * δ * δ ^ (k - 1)) :=
            le_mul_of_one_le_left
              (mul_nonneg (mul_nonneg hC0 hδpos.le) (pow_nonneg hδpos.le _)) hk1
          have h2 : 0 ≤ (k : ℝ) * δ ^ (k - 1) := by positivity
          linarith [hP11, hP12, h1, h2]
        have hterm2 : ‖P.toBlocks₂₂‖ ≤ (k : ℝ) * B₀ * δ ^ k := by
          rw [hB₀_eq]
          have h1 : C * δ * δ ^ (k - 1) ≤ (k : ℝ) * (C * δ * δ ^ (k - 1)) :=
            le_mul_of_one_le_left
              (mul_nonneg (mul_nonneg hC0 hδpos.le) (pow_nonneg hδpos.le _)) hk1
          have h2 : 0 ≤ (k : ℝ) * (C ^ 2 * M_E + 1) * δ ^ (k - 1) := by positivity
          linarith [hP22, h1, h2]
        exact hPnorm.trans (max_le hterm1 hterm2)
      have hsup_le : ∀ k : ℕ, 0 < k →
          jointProductOpNormSup S k ≤ (k : ℝ) * B₀ * δ ^ k := fun k hk ↦ by
        by_cases hικ : Nonempty (ι ⊕ κ)
        · rw [jointProductOpNormSup_def]
          refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ M₀).prod‖,
            hικ, hSne, hS, fun _ ↦ M₀, fun _ ↦ hM₀, rfl⟩ ?_
          rintro _ ⟨_, _, _, g, hg, rfl⟩; exact hprod_le hk g hg
        · have hem : IsEmpty (ι ⊕ κ) := not_nonempty_iff.mp hικ
          rw [jointProductOpNormSup_of_isEmpty]; positivity
      have hk_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
        (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).congr fun k ↦ by simp [one_div]
      have hB₀_lim : Tendsto (fun k : ℕ ↦ B₀ ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          (Real.continuousAt_const_rpow hB₀_pos.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat
      have hRHS : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (k : ℝ)⁻¹ * B₀ ^ (k : ℝ)⁻¹ * δ)
          atTop (𝓝 (1 * 1 * δ)) := (hk_lim.mul hB₀_lim).mul tendsto_const_nhds
      rw [one_mul, one_mul] at hRHS
      refine le_of_tendsto_of_tendsto (tendsto_jointSpectralRadius_opNorm S) hRHS ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hr := Real.rpow_le_rpow (jointProductOpNormSup_nonneg S k) (hsup_le k hk)
        (inv_nonneg.mpr (Nat.cast_nonneg k))
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hpow_eq : ((k : ℝ) * B₀ * δ ^ k) ^ (k : ℝ)⁻¹ =
          (k : ℝ) ^ (k : ℝ)⁻¹ * B₀ ^ (k : ℝ)⁻¹ * δ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (Nat.cast_nonneg k) hB₀_pos.le]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le, mul_inv_cancel₀ hk0, Real.rpow_one]
      rwa [hpow_eq] at hr
    exact le_antisymm hupper (max_le hlower₁ hlower₂)
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    simp [hS0]

/-- Indexed `fromBlocks` specialization of `Matrix.jointSpectralRadius_fromBlocks_upper`. -/
theorem jointSpectralRadius_range_fromBlocks_upper {α ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (B : α → Matrix ι ι ℝ) (E : α → Matrix ι κ ℝ)
    (D : α → Matrix κ κ ℝ)
    (hBdd : Bornology.IsBounded (Set.range fun a ↦ fromBlocks (B a) (E a) 0 (D a))) :
    jointSpectralRadius (Set.range fun a ↦ fromBlocks (B a) (E a) 0 (D a)) =
      max (jointSpectralRadius (Set.range B)) (jointSpectralRadius (Set.range D)) := by
  have hlow : ∀ M ∈ Set.range (fun a ↦ fromBlocks (B a) (E a) 0 (D a)), M.toBlocks₂₁ = 0 := by
    rintro _ ⟨a, rfl⟩; simp
  have h1 : Matrix.toBlocks₁₁ '' Set.range (fun a ↦ fromBlocks (B a) (E a) 0 (D a)) =
      Set.range B := by ext M; simp
  have h2 : Matrix.toBlocks₂₂ '' Set.range (fun a ↦ fromBlocks (B a) (E a) 0 (D a)) =
      Set.range D := by ext M; simp
  rw [jointSpectralRadius_fromBlocks_upper hBdd hlow, h1, h2]

private lemma isBounded_submatrix_image {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : κ → ι} (hf : Function.Injective f) {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) :
    Bornology.IsBounded ((fun M : Matrix ι ι ℝ ↦ M.submatrix f f) '' S) := by
  rw [isBounded_iff_bddAbove_linfty_opNorm] at hS ⊢
  obtain ⟨C, hC⟩ := hS
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  have hnorm : ‖M.submatrix f f‖ ≤ ‖M‖ := by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (f i)))
    have hsub : ∑ j : κ, ‖M (f i) (f j)‖₊ = ∑ j ∈ Finset.univ.map ⟨f, hf⟩, ‖M (f i) j‖₊ := by
      rw [Finset.sum_map]; rfl
    change ∑ j : κ, ‖M (f i) (f j)‖₊ ≤ ∑ j : ι, ‖M (f i) j‖₊
    rw [hsub]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hnorm.trans ((hC ⟨M, hM, rfl⟩).trans (le_max_left C 0))

private lemma image_submatrix_comp {ι κ γ : Type*} (f : κ → ι) (g : γ → κ)
    (S : Set (Matrix ι ι ℝ)) :
    (fun N : Matrix κ κ ℝ ↦ N.submatrix g g) ''
        ((fun M : Matrix ι ι ℝ ↦ M.submatrix f f) '' S) =
      (fun M : Matrix ι ι ℝ ↦ M.submatrix (f ∘ g) (f ∘ g)) '' S := by
  ext A; constructor
  · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨M, hM, rfl⟩
  · rintro ⟨M, hM, rfl⟩; exact ⟨M.submatrix f f, ⟨M, hM, rfl⟩, rfl⟩

private lemma jointSpectralRadius_submatrix_congr {ι κ₁ κ₂ : Type*}
    (instF₁ : Fintype κ₁) (instD₁ : DecidableEq κ₁)
    (instF₂ : Fintype κ₂) (instD₂ : DecidableEq κ₂)
    {f₁ : κ₁ → ι} {f₂ : κ₂ → ι}
    (e : κ₁ ≃ κ₂) (he : ∀ x, f₂ (e x) = f₁ x) (S : Set (Matrix ι ι ℝ)) :
    @jointSpectralRadius κ₁ instF₁ instD₁
        ((fun M : Matrix ι ι ℝ ↦ M.submatrix f₁ f₁) '' S) =
      @jointSpectralRadius κ₂ instF₂ instD₂
        ((fun M : Matrix ι ι ℝ ↦ M.submatrix f₂ f₂) '' S) := by
  have himg : ((fun M : Matrix ι ι ℝ ↦ M.submatrix f₁ f₁) '' S) =
      ((fun K : Matrix κ₂ κ₂ ℝ ↦ K.submatrix e e) ''
        ((fun M : Matrix ι ι ℝ ↦ M.submatrix f₂ f₂) '' S)) := by
    ext A; constructor
    · rintro ⟨M, hM, rfl⟩; refine ⟨M.submatrix f₂ f₂, ⟨M, hM, rfl⟩, ?_⟩
      ext x y; simp [he]
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; refine ⟨M, hM, ?_⟩
      ext x y; simp [he]
  rw [himg]
  exact @jointSpectralRadius_submatrix_equiv κ₂ κ₁ instF₂ instD₂ instF₁ instD₁ e _

private lemma jointSpectralRadius_blockTriangular_split {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] (b : ι → α) (c₀ : α) (hc₀ : ∀ i : ι, b i ≤ c₀)
    (S : Set (Matrix ι ι ℝ)) (hS : Bornology.IsBounded S) (hbt : ∀ M ∈ S, M.BlockTriangular b) :
    jointSpectralRadius S =
      max
        (jointSpectralRadius
          ((fun M : Matrix ι ι ℝ ↦
            M.submatrix (Subtype.val : {i : ι // b i < c₀} → ι) Subtype.val) '' S))
        (jointSpectralRadius
          ((fun M : Matrix ι ι ℝ ↦
            M.submatrix (Subtype.val : {i : ι // b i = c₀} → ι) Subtype.val) '' S)) := by
  let ι' := {i : ι // b i < c₀}
  let κ' := {i : ι // b i = c₀}
  let e : ι' ⊕ κ' ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦
        if h : b i < c₀ then Sum.inl ⟨i, h⟩
        else Sum.inr ⟨i, le_antisymm (hc₀ i) (not_lt.mp h)⟩
      left_inv := by rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp [hi]
      right_inv := fun i ↦ by by_cases h : b i < c₀ <;> simp [h] }
  let T : Set (Matrix (ι' ⊕ κ') (ι' ⊕ κ') ℝ) :=
    (fun M : Matrix ι ι ℝ ↦ M.submatrix e e) '' S
  have hT_bdd : Bornology.IsBounded T := isBounded_submatrix_image e.injective hS
  have hT_low : ∀ N ∈ T, N.toBlocks₂₁ = 0 := by
    rintro _ ⟨M, hM, rfl⟩; ext ⟨i, hi⟩ ⟨j, hj⟩
    exact hbt M hM (by dsimp [e]; rw [hi]; exact hj)
  have hT1_eq : Matrix.toBlocks₁₁ '' T =
      (fun M : Matrix ι ι ℝ ↦ M.submatrix (Subtype.val : ι' → ι) Subtype.val) '' S := by
    ext N; constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨M, hM, by ext i j; rfl⟩
    · rintro ⟨M, hM, rfl⟩; exact ⟨M.submatrix e e, ⟨M, hM, rfl⟩, by ext i j; rfl⟩
  have hT2_eq : Matrix.toBlocks₂₂ '' T =
      (fun M : Matrix ι ι ℝ ↦ M.submatrix (Subtype.val : κ' → ι) Subtype.val) '' S := by
    ext N; constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨M, hM, by ext i j; rfl⟩
    · rintro ⟨M, hM, rfl⟩; exact ⟨M.submatrix e e, ⟨M, hM, rfl⟩, by ext i j; rfl⟩
  rw [← jointSpectralRadius_submatrix_equiv e S]
  change jointSpectralRadius T = _
  rw [jointSpectralRadius_fromBlocks_upper hT_bdd hT_low, hT1_eq, hT2_eq]

private lemma jointSpectralRadius_of_blockTriangular_aux :
    ∀ (n : ℕ) {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [Fintype α]
      (_hn : Fintype.card α = n) (b : ι → α) (S : Set (Matrix ι ι ℝ)),
      Bornology.IsBounded S → (∀ M ∈ S, M.BlockTriangular b) →
      jointSpectralRadius S =
        ⨆ c : α,
          jointSpectralRadius
            ((fun M : Matrix ι ι ℝ ↦
              M.submatrix (Subtype.val : {i // b i = c} → ι) Subtype.val) '' S)
  | 0, ι, α, _, _, _, _, hn, b, S, _, _ => by
    have hemα : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    have hemι : IsEmpty ι := ⟨fun i ↦ hemα.false (b i)⟩
    rw [jointSpectralRadius_of_isEmpty, Real.iSup_of_isEmpty]
  | n + 1, ι, α, _, _, _, _, hn, b, S, hS, hbt => by
    have hαne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : α, ∀ c : α, c ≤ c₀ :=
      ⟨Finset.univ.max' Finset.univ_nonempty,
        fun c ↦ Finset.le_max' Finset.univ c (Finset.mem_univ c)⟩
    let α' := {c : α // c < c₀}
    let ι' := {i : ι // b i < c₀}
    have hcard_lt : Fintype.card α' = n := by
      have heq : α' ≃ {c : α // ¬ c = c₀} :=
        { toFun := fun ⟨c, hc⟩ ↦ ⟨c, hc.ne⟩
          invFun := fun ⟨c, hc⟩ ↦ ⟨c, lt_of_le_of_ne (hc₀ c) hc⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have h1 : Fintype.card {c : α // c = c₀} = 1 := Fintype.card_unique
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, hn, h1]
      omega
    have hsplit := jointSpectralRadius_blockTriangular_split b c₀ (fun i ↦ hc₀ (b i)) S hS hbt
    let S₁ : Set (Matrix ι' ι' ℝ) :=
      (fun M : Matrix ι ι ℝ ↦ M.submatrix (Subtype.val : ι' → ι) Subtype.val) '' S
    let b' : ι' → α' := fun i ↦ ⟨b i.val, i.property⟩
    have hS₁_bdd : Bornology.IsBounded S₁ := isBounded_submatrix_image Subtype.val_injective hS
    have hS₁_bt : ∀ N ∈ S₁, N.BlockTriangular b' := by
      rintro _ ⟨M, hM, rfl⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij; exact hbt M hM hij
    have hih := jointSpectralRadius_of_blockTriangular_aux n hcard_lt b' S₁ hS₁_bdd hS₁_bt
    let F : α → ℝ := fun c ↦
      jointSpectralRadius
        ((fun M : Matrix ι ι ℝ ↦
          M.submatrix (Subtype.val : {i // b i = c} → ι) Subtype.val) '' S)
    have hih_eq : jointSpectralRadius S₁ = ⨆ c' : α', F c'.val := by
      rw [hih]
      refine congrArg iSup (funext fun c' ↦ ?_)
      let ec : {i : ι' // b' i = c'} ≃ {i : ι // b i = c'.val} :=
        { toFun := fun ⟨⟨i, _⟩, hEq⟩ ↦ ⟨i, congrArg Subtype.val hEq⟩
          invFun := fun ⟨i, hEq⟩ ↦ ⟨⟨i, hEq ▸ c'.property⟩, Subtype.ext hEq⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      dsimp only [S₁, F]
      rw [image_submatrix_comp]
      exact jointSpectralRadius_submatrix_congr _ _ _ _ ec (fun ⟨⟨_, _⟩, _⟩ ↦ rfl) S
    rw [hsplit, hih_eq]
    change max (⨆ c' : α', F c'.val) (F c₀) = ⨆ c : α, F c
    refine le_antisymm ?_ ?_
    · refine max_le ?_ (Finite.le_ciSup F c₀)
      by_cases hα' : Nonempty α'
      · exact ciSup_le fun c' ↦ Finite.le_ciSup F c'.val
      · have hem : IsEmpty α' := not_nonempty_iff.mp hα'
        rw [Real.iSup_of_isEmpty]
        exact (jointSpectralRadius_nonneg _).trans (Finite.le_ciSup F c₀)
    · refine ciSup_le fun c ↦ ?_
      by_cases hc : c < c₀
      · exact (Finite.le_ciSup (fun c' : α' ↦ F c'.val) ⟨c, hc⟩).trans (le_max_left _ _)
      · have heq : c = c₀ := le_antisymm (hc₀ c) (not_lt.mp hc)
        rw [heq]; exact le_max_right _ _

/-- **Finite block upper-triangular JSR decomposition**: for a bounded family `S` of matrices
that are all `Matrix.BlockTriangular b` with respect to a linear order `[LinearOrder α]`,
`jointSpectralRadius S` equals the supremum over `c : α` of the joint spectral radii of the
diagonal blocks `M.submatrix (Subtype.val : {i // b i = c} → ι) Subtype.val`. -/
theorem jointSpectralRadius_of_blockTriangular {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [Finite α] {b : ι → α} {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) (hbt : ∀ M ∈ S, M.BlockTriangular b) :
    jointSpectralRadius S =
      ⨆ c : α,
        jointSpectralRadius
          ((fun M : Matrix ι ι ℝ ↦
            M.submatrix (Subtype.val : {i // b i = c} → ι) Subtype.val) '' S) := by
  let _ : Fintype α := Fintype.ofFinite α
  exact jointSpectralRadius_of_blockTriangular_aux (Fintype.card α) rfl b S hS hbt

/-- `Finset.univ.sup'` form of `Matrix.jointSpectralRadius_of_blockTriangular` when
`[Nonempty α]`. -/
theorem jointSpectralRadius_of_blockTriangular_sup' {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [Fintype α] [Nonempty α] {b : ι → α} {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) (hbt : ∀ M ∈ S, M.BlockTriangular b) :
    jointSpectralRadius S =
      Finset.univ.sup' Finset.univ_nonempty fun c : α ↦
        jointSpectralRadius
          ((fun M : Matrix ι ι ℝ ↦
            M.submatrix (Subtype.val : {i // b i = c} → ι) Subtype.val) '' S) := by
  let F : α → ℝ := fun c ↦
    jointSpectralRadius
      ((fun M : Matrix ι ι ℝ ↦
        M.submatrix (Subtype.val : {i // b i = c} → ι) Subtype.val) '' S)
  change jointSpectralRadius S = Finset.univ.sup' Finset.univ_nonempty F
  rw [jointSpectralRadius_of_blockTriangular hS hbt]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun c ↦ Finset.le_sup' F (Finset.mem_univ c)
  · exact Finset.sup'_le _ _ fun c _ ↦ Finite.le_ciSup F c

/-- Concrete `Fin 2` upper-triangular witness with distinct non-singleton generators and nonzero
off-diagonal coupling: `A₀ = !![1/2, 3; 0, 1/4]` and `A₁ = !![1/3, -5; 0, 2/3]` satisfy
`A₀.BlockTriangular id`, `A₁.BlockTriangular id`, `A₀ ≠ A₁`, and
`jointSpectralRadius {A₀, A₁} = 2 / 3`. -/
theorem exists_blockTriangular_jsr_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 3; 0, 1 / 4]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 3 : ℝ), -5; 0, 2 / 3]
    A₀.BlockTriangular id ∧ A₁.BlockTriangular id ∧ A₀ ≠ A₁ ∧
      jointSpectralRadius ({A₀, A₁} : Set (Matrix (Fin 2) (Fin 2) ℝ)) = 2 / 3 := by
  intro A₀ A₁
  have hbt0 : A₀.BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; rfl
  have hbt1 : A₁.BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; rfl
  have hne : A₀ ≠ A₁ := fun h ↦ by
    have h00 : A₀ 0 0 = A₁ 0 0 := congrFun (congrFun h 0) 0
    norm_num [A₀, A₁] at h00
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) := {A₀, A₁}
  have hS_bdd : Bornology.IsBounded S := (Set.toFinite S).isBounded
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let B₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 3 : ℝ)]]
  let E₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(3 : ℝ)]]
  let E₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-5 : ℝ)]]
  let D₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 4 : ℝ)]]
  let D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 / 3 : ℝ)]]
  have hinl : e (Sum.inl 0) = 0 := by decide
  have hinr : e (Sum.inr 0) = 1 := by decide
  have hM0 : A₀.submatrix e e = fromBlocks B₀ E₀ 0 D₀ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A₀, B₀, E₀, D₀, hinl, hinr]
  have hM1 : A₁.submatrix e e = fromBlocks B₁ E₁ 0 D₁ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A₁, B₁, E₁, D₁, hinl, hinr]
  let T := (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.submatrix e e) '' S
  have hT_bdd : Bornology.IsBounded T := isBounded_submatrix_image e.injective hS_bdd
  have hT_low : ∀ N ∈ T, N.toBlocks₂₁ = 0 := by
    rintro _ ⟨M, (rfl | rfl), rfl⟩
    · change (A₀.submatrix e e).toBlocks₂₁ = 0; rw [hM0]; simp
    · change (A₁.submatrix e e).toBlocks₂₁ = 0; rw [hM1]; simp
  have hT1 : Matrix.toBlocks₁₁ '' T = {B₀, B₁} := by
    ext M; simp only [T, S, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨N, (rfl | rfl), rfl⟩, rfl⟩
      · left; rw [hM0]; simp
      · right; rw [hM1]; simp
    · rintro (rfl | rfl)
      · exact ⟨A₀.submatrix e e, ⟨A₀, Or.inl rfl, rfl⟩, by rw [hM0]; simp⟩
      · exact ⟨A₁.submatrix e e, ⟨A₁, Or.inr rfl, rfl⟩, by rw [hM1]; simp⟩
  have hT2 : Matrix.toBlocks₂₂ '' T = {D₀, D₁} := by
    ext M; simp only [T, S, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨N, (rfl | rfl), rfl⟩, rfl⟩
      · left; rw [hM0]; simp
      · right; rw [hM1]; simp
    · rintro (rfl | rfl)
      · exact ⟨A₀.submatrix e e, ⟨A₀, Or.inl rfl, rfl⟩, by rw [hM0]; simp⟩
      · exact ⟨A₁.submatrix e e, ⟨A₁, Or.inr rfl, rfl⟩, by rw [hM1]; simp⟩
  have hB_le : jointSpectralRadius ({B₀, B₁} : Set (Matrix (Fin 1) (Fin 1) ℝ)) ≤ 1 / 2 :=
    jointSpectralRadius_le_of_norm_le (by norm_num) fun M hM ↦ by
      rcases hM with rfl | rfl <;>
        · rw [Matrix.linfty_opNorm_def, Finset.univ_unique]; norm_num [B₀, B₁]
  have hD_le : jointSpectralRadius ({D₀, D₁} : Set (Matrix (Fin 1) (Fin 1) ℝ)) ≤ 2 / 3 :=
    jointSpectralRadius_le_of_norm_le (by norm_num) fun M hM ↦ by
      rcases hM with rfl | rfl <;>
        · rw [Matrix.linfty_opNorm_def, Finset.univ_unique]; norm_num [D₀, D₁]
  have hD₁_pow : ∀ k : ℕ, ‖D₁ ^ k‖ = (2 / 3 : ℝ) ^ k := fun k ↦ by
    have hpow : D₁ ^ k = Matrix.of ![![(2 / 3 : ℝ) ^ k]] := by
      induction k with
      | zero => ext i j; fin_cases i; fin_cases j; simp
      | succ k ih =>
        rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j
        simp [D₁, Matrix.mul_apply, pow_succ]
    rw [hpow, Matrix.linfty_opNorm_def, Finset.univ_unique]; norm_num
  have hD₁_root : perronRoot D₁ = 2 / 3 := by
    rw [← jointSpectralRadius_singleton]
    refine tendsto_nhds_unique (tendsto_jointSpectralRadius_opNorm {D₁}) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [jointProductOpNormSup_singleton, hD₁_pow k, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  have hD_eq : jointSpectralRadius ({D₀, D₁} : Set (Matrix (Fin 1) (Fin 1) ℝ)) = 2 / 3 :=
    le_antisymm hD_le
      (hD₁_root ▸ perronRoot_le_jointSpectralRadius (Set.toFinite _).isBounded (Or.inr rfl))
  have hJSR : jointSpectralRadius S = 2 / 3 := by
    rw [← jointSpectralRadius_submatrix_equiv e S]
    change jointSpectralRadius T = 2 / 3
    rw [jointSpectralRadius_fromBlocks_upper hT_bdd hT_low, hT1, hT2, hD_eq]
    exact max_eq_right (hB_le.trans (by norm_num))
  exact ⟨hbt0, hbt1, hne, hJSR⟩

end BlockTriangular

end Matrix
