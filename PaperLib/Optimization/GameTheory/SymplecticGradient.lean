/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Symplectic Gradient Preconditioning and Skew Perturbation Bounds

This module develops matrix-algebraic and spectral foundations for symplectic gradient
preconditioning of noncooperative games and monotone affine operators $H = S + A$, where
$S = \frac{1}{2}(H + H^{\top})$ is the symmetric part and $A = \frac{1}{2}(H - H^{\top})$ is the
antisymmetric part:

1. **Symmetric and antisymmetric matrix decompositions**: `GameTheory.symPart` and
   `GameTheory.skewPart` on square real matrices, entrywise and transpose
   characterizations, orthogonal vanishing of skew quadratic forms
   (`GameTheory.dotProduct_skew_mulVec_self_eq_zero`), and quadratic-form reduction to
   the symmetric part (`GameTheory.dotProduct_mulVec_eq_symPart`).
2. **Block-skew matrices and exact $\ell^2$ operator norms**: block-skew matrices
   `GameTheory.blockSkewMatrix` on `p ⊕ q` for coupling blocks `C : Matrix p q ℝ` and
   `GameTheory.blockSkewFin` on `Fin (m + n)` for `C : Matrix (Fin m) (Fin n) ℝ`, skew-symmetry
   (`GameTheory.transpose_blockSkewMatrix`, `GameTheory.transpose_blockSkewFin`),
   and exact operator-norm preservation (`GameTheory.l2_opNorm_blockSkewMatrix`,
   `GameTheory.l2_opNorm_blockSkewFin`).
3. **Invertibility and equilibrium preservation under skew preconditioning**: for any
   antisymmetric preconditioner $K^{\top} = -K$ and step parameter $\tau \in \mathbb{R}$, the
   preconditioning matrix $I - \tau K$ preserves Euclidean inner products along the diagonal
   (`GameTheory.dotProduct_one_sub_smul_skew_mulVec`), has trivial kernel
   (`GameTheory.one_sub_smul_skew_mulVec_eq_zero_iff`), is invertible
   (`GameTheory.isUnit_one_sub_smul_skew`), and preserves linear and affine equilibria
   (`GameTheory.one_sub_smul_skew_mul_mulVec_eq_zero_iff`,
   `GameTheory.one_sub_smul_skew_mulVec_add_eq_zero_iff`).
4. **Skew-preconditioned symmetric-part identity and spectral contraction**: the commutator and
   anticommutator identity `GameTheory.symPart_one_sub_smul_skew_mul`, the Rayleigh
   coercivity lower bound `GameTheory.dotProduct_one_sub_smul_skew_mul_ge` with
   perturbation error $\Delta = K - A$, operator-norm and complex spectral-radius contraction bounds
   (`GameTheory.l2_opNorm_one_sub_smul_skew_precond_lt_one`,
   `GameTheory.l2_opNorm_map_complex_le`,
   `GameTheory.spectralRadius_one_sub_smul_skew_precond_lt_one`), uniform $\delta$-ball
   perturbation corollaries (`GameTheory.mul_lt_two_mul_iff_lt_div`,
   `GameTheory.skewPerturbBound_pos`,
   `GameTheory.skewPerturbBound_pos_of_norm_pos`, `GameTheory.skewPerturbNorm_le`,
   `GameTheory.spectralRadius_one_sub_smul_skew_precond_lt_one_of_norm_sub_le`), and
   Rayleigh lower bounds for positive definite matrices
   (`GameTheory.PosDef.rayleigh_lower_bound`).
5. **Non-commuting `Fin 2` witnesses and sharpness counterexamples**: commuting
   positive-definiteness persistence
   (`GameTheory.posDef_symPart_one_sub_smul_skew_mul_of_commute`), a non-commuting
   $2 \times 2$ witness with inexact skew preconditioning
   (`GameTheory.exists_finTwo_symplecticPrecond_witness`), and a sharpness counterexample
   (`GameTheory.exists_finTwo_symplecticPrecond_nonPosDef_of_large_tau`) showing loss of
   positive definiteness for large $\tau$.

## Main definitions

- `GameTheory.symPart`, `GameTheory.skewPart`: symmetric and antisymmetric
  parts of a real square matrix.
- `GameTheory.blockSkewMatrix`, `GameTheory.blockSkewFin`: block-skew matrices
  on `p ⊕ q` and `Fin (m + n)`.

## Main results

- `GameTheory.symPart_add_skewPart`, `GameTheory.isSymm_symPart`,
  `GameTheory.transpose_symPart`, `GameTheory.transpose_skewPart`,
  `GameTheory.symPart_transpose`, `GameTheory.skewPart_transpose`,
  `GameTheory.symPart_eq_self_iff`, `GameTheory.skewPart_eq_self_iff`,
  `GameTheory.dotProduct_symPart_mulVec`,
  `GameTheory.dotProduct_skew_mulVec_self_eq_zero`,
  `GameTheory.dotProduct_mulVec_eq_symPart`: symmetric/antisymmetric decompositions and
  quadratic-form identities.
- `GameTheory.transpose_blockSkewMatrix`, `GameTheory.transpose_blockSkewFin`,
  `GameTheory.l2_opNorm_blockSkewMatrix`, `GameTheory.l2_opNorm_blockSkewFin`:
  skew-symmetry and exact $\ell^2$ operator norms for block-skew matrices.
- `GameTheory.dotProduct_one_sub_smul_skew_mulVec`,
  `GameTheory.one_sub_smul_skew_mulVec_eq_zero_iff`,
  `GameTheory.isUnit_one_sub_smul_skew`,
  `GameTheory.one_sub_smul_skew_mul_mulVec_eq_zero_iff`,
  `GameTheory.one_sub_smul_skew_mulVec_add_eq_zero_iff`: invertibility and equilibrium
  preservation of skew preconditioners $I - \tau K$.
- `GameTheory.symPart_one_sub_smul_skew_mul`,
  `GameTheory.dotProduct_one_sub_smul_skew_mul_ge`,
  `GameTheory.l2_opNorm_one_sub_smul_skew_precond_lt_one`,
  `GameTheory.l2_opNorm_map_complex_le`,
  `GameTheory.spectralRadius_one_sub_smul_skew_precond_lt_one`,
  `GameTheory.mul_lt_two_mul_iff_lt_div`,
  `GameTheory.skewPerturbBound_pos`,
  `GameTheory.skewPerturbBound_pos_of_norm_pos`,
  `GameTheory.skewPerturbNorm_le`,
  `GameTheory.spectralRadius_one_sub_smul_skew_precond_lt_one_of_norm_sub_le`,
  `GameTheory.PosDef.rayleigh_lower_bound`: skew-preconditioned symmetric-part identity,
  perturbation coercivity, spectral contraction, and Rayleigh lower bounds.
- `GameTheory.posDef_symPart_one_sub_smul_skew_mul_of_commute`,
  `GameTheory.exists_finTwo_symplecticPrecond_witness`,
  `GameTheory.exists_finTwo_symplecticPrecond_nonPosDef_of_large_tau`: commuting persistence,
  non-commuting $2 \times 2$ witness, and large-$\tau$ indefiniteness counterexample.

## References

* D. Balduzzi, S. Racanière, J. Martens, J. Foerster, K. Tuyls, and T. Graepel, *The Mechanics of
  n-Player Differentiable Games*, Proceedings of the 35th International Conference on Machine
  Learning (ICML 2018), PMLR 80, 354--363.
* L. Mescheder, S. Nowozin, and A. Geiger, *The Numerics of GANs*, Advances in Neural Information
  Processing Systems 30 (NeurIPS 2017), 1825--1835.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2012, ISBN 978-0-521-54823-6.
* Katherine Rossella Foglia, Francesco Sergio Pisani, Vittorio Colao, *Limited-Memory LRSGA: An
  Iterative Method for Computing Nash Equilibria in Competitive Optimization Problems*,
  arXiv:2510.26983 (2026) (source licensed under CC BY 4.0).

## Tags

symplectic gradient adjustment, skew preconditioning, noncooperative games, spectral radius,
coercivity, block-skew matrix
-/

public section

open scoped Matrix RealInnerProductSpace

namespace GameTheory

section SymmetricAndSkewParts

variable {d : Type*}

/-- Symmetric part $\frac{1}{2}(M + M^{\top})$ of a real square matrix `M`. -/
@[expose] noncomputable def symPart (M : Matrix d d ℝ) : Matrix d d ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Antisymmetric (skew-symmetric) part $\frac{1}{2}(M - M^{\top})$ of a real square
matrix `M`. -/
@[expose] noncomputable def skewPart (M : Matrix d d ℝ) : Matrix d d ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Definitional equality for `GameTheory.symPart`. -/
theorem symPart_def (M : Matrix d d ℝ) :
    symPart M = (1 / 2 : ℝ) • (M + Mᵀ) :=
  rfl

/-- Definitional equality for `GameTheory.skewPart`. -/
theorem skewPart_def (M : Matrix d d ℝ) :
    skewPart M = (1 / 2 : ℝ) • (M - Mᵀ) :=
  rfl

/-- Entrywise evaluation of `GameTheory.symPart`. -/
@[simp, grind =]
theorem symPart_apply (M : Matrix d d ℝ) (i j : d) :
    symPart M i j = (2⁻¹ : ℝ) * (M i j + M j i) := by
  simp [symPart]

/-- Entrywise evaluation of `GameTheory.skewPart`. -/
@[simp, grind =]
theorem skewPart_apply (M : Matrix d d ℝ) (i j : d) :
    skewPart M i j = (2⁻¹ : ℝ) * (M i j - M j i) := by
  simp [skewPart]

/-- Decomposition of any real square matrix into its symmetric and antisymmetric parts. -/
theorem symPart_add_skewPart (M : Matrix d d ℝ) :
    symPart M + skewPart M = M := by
  ext i j
  simp only [Matrix.add_apply, symPart_apply, skewPart_apply]
  ring

/-- The symmetric part `symPart M` is symmetric. -/
theorem isSymm_symPart (M : Matrix d d ℝ) :
    (symPart M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symPart_apply, add_comm]

/-- Transpose of `symPart M` equals `symPart M`. -/
theorem transpose_symPart (M : Matrix d d ℝ) :
    (symPart M)ᵀ = symPart M :=
  isSymm_symPart M

/-- Transpose of `skewPart M` equals `-skewPart M`. -/
theorem transpose_skewPart (M : Matrix d d ℝ) :
    (skewPart M)ᵀ = -skewPart M := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPart_apply]
  ring

/-- `symPart` is invariant under matrix transposition. -/
theorem symPart_transpose (M : Matrix d d ℝ) :
    symPart Mᵀ = symPart M := by
  ext i j
  simp only [symPart_apply, Matrix.transpose_apply, add_comm]

/-- `skewPart` negates under matrix transposition. -/
theorem skewPart_transpose (M : Matrix d d ℝ) :
    skewPart Mᵀ = -skewPart M := by
  ext i j
  simp only [skewPart_apply, Matrix.transpose_apply, Matrix.neg_apply]
  ring

/-- A real square matrix equals its symmetric part if and only if it is symmetric. -/
theorem symPart_eq_self_iff (M : Matrix d d ℝ) :
    symPart M = M ↔ M.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact isSymm_symPart M
  · ext i j
    simp only [symPart_apply, h.apply i j]
    ring

/-- A real square matrix equals its antisymmetric part if and only if `Mᵀ = -M`. -/
theorem skewPart_eq_self_iff (M : Matrix d d ℝ) :
    skewPart M = M ↔ Mᵀ = -M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact transpose_skewPart M
  · ext i j
    have hij : M j i = -M i j := congr_fun (congr_fun h i) j
    simp only [skewPart_apply, hij]
    ring

/-- Bilinear form identity for `symPart M`:
`u ⬝ᵥ (symPart M *ᵥ v) = (1 / 2 : ℝ) * (u ⬝ᵥ (M *ᵥ v) + v ⬝ᵥ (M *ᵥ u))`. -/
theorem dotProduct_symPart_mulVec [Fintype d] (M : Matrix d d ℝ) (u v : d → ℝ) :
    u ⬝ᵥ (symPart M *ᵥ v) = (1 / 2 : ℝ) * (u ⬝ᵥ (M *ᵥ v) + v ⬝ᵥ (M *ᵥ u)) := by
  have h1 : u ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [symPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, h1]
  rfl

/-- Every antisymmetric real matrix `K` (`Kᵀ = -K`) has identically zero quadratic form:
`v ⬝ᵥ (K *ᵥ v) = 0`. -/
theorem dotProduct_skew_mulVec_self_eq_zero [Fintype d] {K : Matrix d d ℝ}
    (hK : Kᵀ = -K) (v : d → ℝ) :
    v ⬝ᵥ (K *ᵥ v) = 0 := by
  have hneg : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
    calc
      v ⬝ᵥ (K *ᵥ v) = (v ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec v K v
      _ = (Kᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = ((-K) *ᵥ v) ⬝ᵥ v := by rw [hK]
      _ = (-(K *ᵥ v)) ⬝ᵥ v := by rw [Matrix.neg_mulVec]
      _ = -((K *ᵥ v) ⬝ᵥ v) := neg_dotProduct (K *ᵥ v) v
      _ = -(v ⬝ᵥ (K *ᵥ v)) := by rw [dotProduct_comm]
  linarith

/-- Quadratic forms of a real matrix depend only on its symmetric part:
`v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (symPart M *ᵥ v)`. -/
theorem dotProduct_mulVec_eq_symPart [Fintype d] (M : Matrix d d ℝ) (v : d → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (symPart M *ᵥ v) := by
  rw [dotProduct_symPart_mulVec]
  ring

end SymmetricAndSkewParts

section BlockSkewMatrices

open scoped Matrix.Norms.L2Operator

/-- Block-skew real matrix $\begin{pmatrix} 0 & C \\ -C^{\top} & 0 \end{pmatrix}$ on
`Fin m ⊕ Fin n` associated with `C : Matrix (Fin m) (Fin n) ℝ`. -/
@[expose] def blockSkewMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 C (-Cᵀ) 0

/-- Block-skew real matrix indexed by `Fin (m + n)` via `finSumFinEquiv`. -/
@[expose] def blockSkewFin {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (blockSkewMatrix C)

/-- Definitional equality for `GameTheory.blockSkewMatrix`. -/
theorem blockSkewMatrix_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    blockSkewMatrix C = Matrix.fromBlocks 0 C (-Cᵀ) 0 :=
  rfl

/-- Definitional equality for `GameTheory.blockSkewFin`. -/
theorem blockSkewFin_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    blockSkewFin C = Matrix.reindex finSumFinEquiv finSumFinEquiv (blockSkewMatrix C) :=
  rfl

/-- Top-left block entry of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem blockSkewMatrix_apply₁₁ {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    blockSkewMatrix C (Sum.inl i) (Sum.inl j) = 0 :=
  rfl

/-- Top-right block entry of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem blockSkewMatrix_apply₁₂ {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    blockSkewMatrix C (Sum.inl i) (Sum.inr j) = C i j :=
  rfl

/-- Bottom-left block entry of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem blockSkewMatrix_apply₂₁ {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (j : Fin m) :
    blockSkewMatrix C (Sum.inr i) (Sum.inl j) = -C j i :=
  rfl

/-- Bottom-right block entry of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem blockSkewMatrix_apply₂₂ {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    blockSkewMatrix C (Sum.inr i) (Sum.inr j) = 0 :=
  rfl

/-- Top-left subblock of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem toBlocks₁₁_blockSkewMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    (blockSkewMatrix C).toBlocks₁₁ = 0 :=
  rfl

/-- Top-right subblock of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem toBlocks₁₂_blockSkewMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    (blockSkewMatrix C).toBlocks₁₂ = C :=
  rfl

/-- Bottom-left subblock of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem toBlocks₂₁_blockSkewMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    (blockSkewMatrix C).toBlocks₂₁ = -Cᵀ :=
  rfl

/-- Bottom-right subblock of `GameTheory.blockSkewMatrix`. -/
@[simp]
theorem toBlocks₂₂_blockSkewMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    (blockSkewMatrix C).toBlocks₂₂ = 0 :=
  rfl

/-- Entrywise evaluation of `GameTheory.blockSkewFin`. -/
theorem blockSkewFin_apply {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (i j : Fin (m + n)) :
    blockSkewFin C i j = blockSkewMatrix C (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) :=
  rfl

/-- Top-left block entry of `GameTheory.blockSkewFin`. -/
@[simp]
theorem blockSkewFin_castAdd_castAdd {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    blockSkewFin C (Fin.castAdd n i) (Fin.castAdd n j) = 0 := by
  simp [blockSkewFin_apply]

/-- Top-right block entry of `GameTheory.blockSkewFin`. -/
@[simp]
theorem blockSkewFin_castAdd_natAdd {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    blockSkewFin C (Fin.castAdd n i) (Fin.natAdd m j) = C i j := by
  simp [blockSkewFin_apply]

/-- Bottom-left block entry of `GameTheory.blockSkewFin`. -/
@[simp]
theorem blockSkewFin_natAdd_castAdd {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) (j : Fin m) :
    blockSkewFin C (Fin.natAdd m i) (Fin.castAdd n j) = -C j i := by
  simp [blockSkewFin_apply]

/-- Bottom-right block entry of `GameTheory.blockSkewFin`. -/
@[simp]
theorem blockSkewFin_natAdd_natAdd {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    blockSkewFin C (Fin.natAdd m i) (Fin.natAdd m j) = 0 := by
  simp [blockSkewFin_apply]

/-- `blockSkewMatrix C` is antisymmetric: `(blockSkewMatrix C)ᵀ = -blockSkewMatrix C`. -/
theorem transpose_blockSkewMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    (blockSkewMatrix C)ᵀ = -blockSkewMatrix C := by
  simp only [blockSkewMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg, neg_zero]

/-- `blockSkewFin C` is antisymmetric: `(blockSkewFin C)ᵀ = -blockSkewFin C`. -/
theorem transpose_blockSkewFin {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    (blockSkewFin C)ᵀ = -blockSkewFin C := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSkewFin_apply]
  rw [← Matrix.transpose_apply (blockSkewMatrix C), transpose_blockSkewMatrix, Matrix.neg_apply]

private noncomputable def rectCLM {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ p :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := q)).trans LinearMap.toContinuousLinearMap A

private lemma rectCLM_norm_sq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (x : EuclideanSpace ℝ q) :
    ‖rectCLM A x‖ ^ 2 = ∑ i : p, ((A *ᵥ WithLp.ofLp x) i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private lemma rectCLM_apply_norm_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (x : EuclideanSpace ℝ q) :
    ‖rectCLM A x‖ ≤ ‖A‖ * ‖x‖ :=
  (rectCLM A).le_opNorm x

private lemma l2_opNorm_transpose_real {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hconj : Aᵀ = Aᴴ := by
    ext i j
    simp
  rw [hconj, Matrix.l2_opNorm_conjTranspose]

private lemma l2_opNorm_reindex_le {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (e : p ≃ q) (M : Matrix p p ℝ) :
    ‖Matrix.reindex e e M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (rectCLM (Matrix.reindex e e M))
    (norm_nonneg M) fun x ↦ ?_
  let x' : EuclideanSpace ℝ p := WithLp.toLp 2 (fun i ↦ x (e i))
  have hx'_norm : ‖x'‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg x') (norm_nonneg x), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simpa [x'] using Fintype.sum_equiv e (fun i ↦ (x (e i)) ^ 2) (fun j ↦ (x j) ^ 2)
      fun _ ↦ rfl
  have hmul : ∀ j : q, (Matrix.reindex e e M *ᵥ WithLp.ofLp x) j =
      (M *ᵥ WithLp.ofLp x') (e.symm j) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv e (fun i ↦ M (e.symm j) i * x' i)
      (fun k ↦ M (e.symm j) (e.symm k) * x k) fun i ↦ by simp [x']).symm
  have hnorm_eq : ‖rectCLM (Matrix.reindex e e M) x‖ = ‖rectCLM M x'‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rectCLM_norm_sq, rectCLM_norm_sq]
    exact (Fintype.sum_equiv e (fun i ↦ ((M *ᵥ WithLp.ofLp x') i) ^ 2)
      (fun j ↦ ((Matrix.reindex e e M *ᵥ WithLp.ofLp x) j) ^ 2) fun i ↦ by
        rw [hmul (e i), e.symm_apply_apply]).symm
  rw [hnorm_eq, ← hx'_norm]
  exact rectCLM_apply_norm_le M x'

private lemma l2_opNorm_reindex {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (e : p ≃ q) (M : Matrix p p ℝ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e M) ?_
  have hback : Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
    ext i j
    simp
  calc
    ‖M‖ = ‖Matrix.reindex e.symm e.symm (Matrix.reindex e e M)‖ := by rw [hback]
    _ ≤ ‖Matrix.reindex e e M‖ := l2_opNorm_reindex_le e.symm (Matrix.reindex e e M)

/-- Exact $\ell^2$ operator norm of `blockSkewMatrix C`: `‖blockSkewMatrix C‖ = ‖C‖`. -/
theorem l2_opNorm_blockSkewMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    ‖blockSkewMatrix C‖ = ‖C‖ := by
  refine le_antisymm ?_ ?_
  · -- Step 1: upper bound `‖blockSkewMatrix C‖ ≤ ‖C‖` by splitting `z = (x, y)` on `Fin m ⊕ Fin n`.
    refine ContinuousLinearMap.opNorm_le_bound (rectCLM (blockSkewMatrix C))
      (norm_nonneg C) fun z ↦ ?_
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ z (Sum.inl i))
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ z (Sum.inr j))
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    have hmul_inl : ∀ i : Fin m, (blockSkewMatrix C *ᵥ WithLp.ofLp z) (Sum.inl i) =
        (C *ᵥ WithLp.ofLp y) i := by
      intro i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y]
    have hmul_inr : ∀ j : Fin n, (blockSkewMatrix C *ᵥ WithLp.ofLp z) (Sum.inr j) =
        -(Cᵀ *ᵥ WithLp.ofLp x) j := by
      intro j
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x, neg_mul, Finset.sum_neg_distrib]
    have hT_sq : ‖rectCLM (blockSkewMatrix C) z‖ ^ 2 =
        ‖rectCLM C y‖ ^ 2 + ‖rectCLM Cᵀ x‖ ^ 2 := by
      rw [rectCLM_norm_sq, rectCLM_norm_sq, rectCLM_norm_sq, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ by rw [hmul_inl i])
        (Finset.sum_congr rfl fun j _ ↦ by rw [hmul_inr j, neg_sq])
    have hCy : ‖rectCLM C y‖ ^ 2 ≤ (‖C‖ * ‖y‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (rectCLM_apply_norm_le C y)
    have hCTx : ‖rectCLM Cᵀ x‖ ^ 2 ≤ (‖C‖ * ‖x‖) ^ 2 := by
      have h1 : ‖rectCLM Cᵀ x‖ ^ 2 ≤ (‖Cᵀ‖ * ‖x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (rectCLM_apply_norm_le Cᵀ x)
      rwa [l2_opNorm_transpose_real] at h1
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    calc
      ‖rectCLM (blockSkewMatrix C) z‖ ^ 2 = ‖rectCLM C y‖ ^ 2 + ‖rectCLM Cᵀ x‖ ^ 2 := hT_sq
      _ ≤ (‖C‖ * ‖y‖) ^ 2 + (‖C‖ * ‖x‖) ^ 2 := add_le_add hCy hCTx
      _ = (‖C‖ * ‖z‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hz_sq]
        ring
  · -- Step 2: lower bound `‖C‖ ≤ ‖blockSkewMatrix C‖` by embedding `y ↦ (0, y)`.
    refine ContinuousLinearMap.opNorm_le_bound (rectCLM C)
      (norm_nonneg (blockSkewMatrix C)) fun y ↦ ?_
    let z : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 (Sum.elim 0 y)
    have hz_norm : ‖z‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg y), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [z]
    have hmul_inl : ∀ i : Fin m, (blockSkewMatrix C *ᵥ WithLp.ofLp z) (Sum.inl i) =
        (C *ᵥ WithLp.ofLp y) i := by
      intro i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z]
    have hmul_inr : ∀ j : Fin n, (blockSkewMatrix C *ᵥ WithLp.ofLp z) (Sum.inr j) = 0 := by
      intro j
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z]
    have hT_eq : ‖rectCLM C y‖ = ‖rectCLM (blockSkewMatrix C) z‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rectCLM_norm_sq, rectCLM_norm_sq,
        Fintype.sum_sum_type]
      have hzero : (∑ j : Fin n, ((blockSkewMatrix C *ᵥ WithLp.ofLp z) (Sum.inr j)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hmul_inr j]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hmul_inl i]
    rw [hT_eq, ← hz_norm]
    exact rectCLM_apply_norm_le (blockSkewMatrix C) z

/-- Exact $\ell^2$ operator norm of `blockSkewFin C`: `‖blockSkewFin C‖ = ‖C‖`. -/
theorem l2_opNorm_blockSkewFin {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    ‖blockSkewFin C‖ = ‖C‖ :=
  (l2_opNorm_reindex finSumFinEquiv (blockSkewMatrix C)).trans (l2_opNorm_blockSkewMatrix C)

end BlockSkewMatrices

section SkewPreconditioningInvertibility

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For an antisymmetric matrix `K` (`Kᵀ = -K`), the preconditioning matrix `1 - τ • K`
preserves quadratic forms: `v ⬝ᵥ ((1 - τ • K) *ᵥ v) = v ⬝ᵥ v`. -/
theorem dotProduct_one_sub_smul_skew_mulVec {K : Matrix d d ℝ} (hK : Kᵀ = -K)
    (τ : ℝ) (v : d → ℝ) :
    v ⬝ᵥ ((1 - τ • K) *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_skew_mulVec_self_eq_zero hK v, smul_zero, sub_zero]

/-- For an antisymmetric matrix `K` (`Kᵀ = -K`), `1 - τ • K` has trivial kernel:
`(1 - τ • K) *ᵥ v = 0 ↔ v = 0`. -/
theorem one_sub_smul_skew_mulVec_eq_zero_iff {K : Matrix d d ℝ} (hK : Kᵀ = -K)
    (τ : ℝ) (v : d → ℝ) :
    (1 - τ • K) *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hdot : v ⬝ᵥ v = 0 := by
      rw [← dotProduct_one_sub_smul_skew_mulVec hK τ v, hv, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- For any antisymmetric matrix `K` (`Kᵀ = -K`) and scalar `τ : ℝ`, the matrix `1 - τ • K` is
invertible (`IsUnit (1 - τ • K)`). -/
theorem isUnit_one_sub_smul_skew {K : Matrix d d ℝ} (hK : Kᵀ = -K) (τ : ℝ) :
    IsUnit (1 - τ • K) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne ((one_sub_smul_skew_mulVec_eq_zero_iff hK τ v).mp hv_zero)

/-- Left multiplication by `1 - τ • K` (`Kᵀ = -K`) preserves null vectors of any matrix `H`. -/
theorem one_sub_smul_skew_mul_mulVec_eq_zero_iff {K : Matrix d d ℝ} (hK : Kᵀ = -K)
    (τ : ℝ) (H : Matrix d d ℝ) (v : d → ℝ) :
    ((1 - τ • K) * H) *ᵥ v = 0 ↔ H *ᵥ v = 0 := by
  rw [← Matrix.mulVec_mulVec]
  exact one_sub_smul_skew_mulVec_eq_zero_iff hK τ (H *ᵥ v)

/-- Left preconditioning by `1 - τ • K` (`Kᵀ = -K`) preserves solutions of affine equations
`H *ᵥ x + b = 0`. -/
theorem one_sub_smul_skew_mulVec_add_eq_zero_iff {K : Matrix d d ℝ} (hK : Kᵀ = -K)
    (τ : ℝ) (H : Matrix d d ℝ) (b x : d → ℝ) :
    ((1 - τ • K) * H) *ᵥ x + (1 - τ • K) *ᵥ b = 0 ↔ H *ᵥ x + b = 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
  exact one_sub_smul_skew_mulVec_eq_zero_iff hK τ (H *ᵥ x + b)

end SkewPreconditioningInvertibility

section SpectralContraction

open scoped Matrix.Norms.L2Operator ENNReal

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Fundamental skew-preconditioned symmetric-part identity**: for `H = S + A` with `Sᵀ = S`,
`Aᵀ = -A`, `Kᵀ = -K`, and `τ : ℝ`,
`symPart ((1 - τ • K) * H) = S + (τ / 2) • (S * K - K * S) - (τ / 2) • (K * A + A * K)`. -/
theorem symPart_one_sub_smul_skew_mul {H S A K : Matrix d d ℝ}
    (hH : H = S + A) (hS : Sᵀ = S) (hA : Aᵀ = -A) (hK : Kᵀ = -K) (τ : ℝ) :
    symPart ((1 - τ • K) * H) =
      S + (τ / 2) • (S * K - K * S) - (τ / 2) • (K * A + A * K) := by
  subst hH
  have hM : (1 - τ • K) * (S + A) = S + A - τ • (K * S) - τ • (K * A) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul]
    abel
  have hMT : ((1 - τ • K) * (S + A))ᵀ = S - A + τ • (S * K) - τ • (A * K) := by
    rw [hM, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      hS, hA, hK, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_neg]
    abel
  rw [symPart_def, hMT, hM]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma abs_dotProduct_mulVec_le (B : Matrix d d ℝ) (v : d → ℝ) :
    |v ⬝ᵥ (B *ᵥ v)| ≤ ‖B‖ * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ d := WithLp.toLp 2 v
  have hx_sq : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq x]
    simp [dotProduct, x, sq]
  have hinner : v ⬝ᵥ (B *ᵥ v) = inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) B x) :=
    (Matrix.inner_toEuclideanCLM B x x).symm
  have hcs : |inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) B x)| ≤
      ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ :=
    abs_real_inner_le_norm x (Matrix.toEuclideanCLM (𝕜 := ℝ) B x)
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ≤ ‖B‖ * ‖x‖ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm x
  calc
    |v ⬝ᵥ (B *ᵥ v)| = |inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) B x)| := by rw [hinner]
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ := hcs
    _ ≤ ‖x‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = ‖B‖ * (v ⬝ᵥ v) := by
      rw [hx_sq]
      ring

private lemma le_l2_opNorm_of_dotProduct_le [Nonempty d] {S : Matrix d d ℝ} {lamMin : ℝ}
    (hS : ∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)) :
    lamMin ≤ ‖S‖ := by
  let i₀ : d := Classical.arbitrary d
  let v₀ : d → ℝ := Pi.single i₀ 1
  have hv₀_dot : v₀ ⬝ᵥ v₀ = 1 := by
    simp [v₀]
  have h1 : lamMin ≤ v₀ ⬝ᵥ (S *ᵥ v₀) := by
    simpa [hv₀_dot] using hS v₀
  have h2 : v₀ ⬝ᵥ (S *ᵥ v₀) ≤ ‖S‖ := by
    simpa [hv₀_dot] using (abs_le.mp (abs_dotProduct_mulVec_le S v₀)).2
  exact h1.trans h2

/-- **Coercivity lower bound under inexact skew preconditioning**: if `H = S + A` with `Sᵀ = S`,
`Aᵀ = -A`, `Kᵀ = -K`, `Δ = K - A`, `0 ≤ τ`, and `∀ v, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)`, then
for `G = (1 - τ • K) * H` and
`c = lamMin - (τ / 2) * (‖S * A - A * S‖ + ‖S * Δ - Δ * S‖ + ‖Δ * A + A * Δ‖)`, one has
`∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v)`. -/
theorem dotProduct_one_sub_smul_skew_mul_ge {H S A K : Matrix d d ℝ}
    (hH : H = S + A) (hS : Sᵀ = S) (hA : Aᵀ = -A) (hK : Kᵀ = -K)
    {τ lamMin : ℝ} (hτ : 0 ≤ τ)
    (hS_eig : ∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)) :
    let Δ := K - A
    let G := (1 - τ • K) * H
    let c := lamMin - (τ / 2) *
      (‖S * A - A * S‖ + ‖S * Δ - Δ * S‖ + ‖Δ * A + A * Δ‖)
    ∀ v : d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v) := by
  intro Δ G c v
  have hK_eq : K = A + Δ := by
    simp [Δ]
  -- Step 1: decompose `symPart G` into `S`, the dissipative `-τ • (A * A)` term, and cross terms.
  have hsym_id : symPart G = S - τ • (A * A) + (τ / 2) • (S * A - A * S) +
      (τ / 2) • (S * Δ - Δ * S) - (τ / 2) • (Δ * A + A * Δ) := by
    rw [show G = (1 - τ • K) * H from rfl, symPart_one_sub_smul_skew_mul hH hS hA hK τ, hK_eq]
    have hcomm : S * (A + Δ) - (A + Δ) * S = (S * A - A * S) + (S * Δ - Δ * S) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      abel
    have hanti : (A + Δ) * A + A * (A + Δ) = (2 : ℝ) • (A * A) + (Δ * A + A * Δ) := by
      rw [Matrix.add_mul, Matrix.mul_add, two_smul]
      abel
    rw [hcomm, hanti, smul_add, smul_add, smul_smul]
    have hhalf2 : (τ / 2) * 2 = τ := by ring
    rw [hhalf2]
    abel
  -- Step 2: evaluate `v ⬝ᵥ ((A * A) *ᵥ v) = -‖A *ᵥ v‖₂²` and bound cross terms by operator norms.
  have hAA_nonpos : v ⬝ᵥ ((A * A) *ᵥ v) = -((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    calc
      v ⬝ᵥ ((A * A) *ᵥ v) = v ⬝ᵥ (A *ᵥ (A *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = (v ᵥ* A) ⬝ᵥ (A *ᵥ v) := Matrix.dotProduct_mulVec v A (A *ᵥ v)
      _ = (Aᵀ *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = ((-A) *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [hA]
      _ = (-(A *ᵥ v)) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.neg_mulVec]
      _ = -((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := neg_dotProduct (A *ᵥ v) (A *ᵥ v)
  have hAA_term : 0 ≤ τ * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) :=
    mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hB1 : -(‖S * A - A * S‖ * (v ⬝ᵥ v)) ≤ v ⬝ᵥ ((S * A - A * S) *ᵥ v) :=
    (abs_le.mp (abs_dotProduct_mulVec_le (S * A - A * S) v)).1
  have hB2 : -(‖S * Δ - Δ * S‖ * (v ⬝ᵥ v)) ≤ v ⬝ᵥ ((S * Δ - Δ * S) *ᵥ v) :=
    (abs_le.mp (abs_dotProduct_mulVec_le (S * Δ - Δ * S) v)).1
  have hB3 : v ⬝ᵥ ((Δ * A + A * Δ) *ᵥ v) ≤ ‖Δ * A + A * Δ‖ * (v ⬝ᵥ v) :=
    (abs_le.mp (abs_dotProduct_mulVec_le (Δ * A + A * Δ) v)).2
  have htau_half : 0 ≤ τ / 2 := div_nonneg hτ zero_le_two
  have hT1 : -(τ / 2) * (‖S * A - A * S‖ * (v ⬝ᵥ v)) ≤
      (τ / 2) * (v ⬝ᵥ ((S * A - A * S) *ᵥ v)) := by
    nlinarith [htau_half, hB1]
  have hT2 : -(τ / 2) * (‖S * Δ - Δ * S‖ * (v ⬝ᵥ v)) ≤
      (τ / 2) * (v ⬝ᵥ ((S * Δ - Δ * S) *ᵥ v)) := by
    nlinarith [htau_half, hB2]
  have hT3 : -(τ / 2) * (‖Δ * A + A * Δ‖ * (v ⬝ᵥ v)) ≤
      -(τ / 2) * (v ⬝ᵥ ((Δ * A + A * Δ) *ᵥ v)) := by
    nlinarith [htau_half, hB3]
  have hquad : v ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (S *ᵥ v) + τ * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) +
      (τ / 2) * (v ⬝ᵥ ((S * A - A * S) *ᵥ v)) +
      (τ / 2) * (v ⬝ᵥ ((S * Δ - Δ * S) *ᵥ v)) -
      (τ / 2) * (v ⬝ᵥ ((Δ * A + A * Δ) *ᵥ v)) := by
    rw [dotProduct_mulVec_eq_symPart G v, hsym_id]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hAA_nonpos]
    ring
  have hS_v := hS_eig v
  have hc_eq : c * (v ⬝ᵥ v) = lamMin * (v ⬝ᵥ v) -
      (τ / 2) * (‖S * A - A * S‖ * (v ⬝ᵥ v)) -
      (τ / 2) * (‖S * Δ - Δ * S‖ * (v ⬝ᵥ v)) -
      (τ / 2) * (‖Δ * A + A * Δ‖ * (v ⬝ᵥ v)) := by
    simp only [c]
    ring
  linarith

/-- **Euclidean operator-norm contraction for strongly coercive matrices**: if
`∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v)` with `0 < c`, `‖G‖ ≤ M` with `0 < M`, and
`0 < η < 2 * c / M ^ 2`, then `‖1 - η • G‖ < 1`. -/
theorem l2_opNorm_one_sub_smul_skew_precond_lt_one {G : Matrix d d ℝ} {c M η : ℝ}
    (hG_lower : ∀ v : d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v))
    (hG_norm : ‖G‖ ≤ M) (hc : 0 < c) (hM : 0 < M)
    (hη_pos : 0 < η) (hη_lt : η < 2 * c / M ^ 2) :
    ‖1 - η • G‖ < 1 := by
  by_cases hd : IsEmpty d
  · set T := Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) (1 - η • G)
    have hle : ‖T‖ ≤ 0 := ContinuousLinearMap.opNorm_le_bound T le_rfl fun x ↦ by
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    have hT_eq : ‖1 - η • G‖ = ‖T‖ := (Matrix.l2_opNorm_toEuclideanCLM (1 - η • G)).symm
    linarith
  · rw [not_isEmpty_iff] at hd
    -- Step 1: verify `q = 1 - 2 * η * c + η ^ 2 * M ^ 2 ∈ [0, 1)`.
    have hc_le_M : c ≤ M := (le_l2_opNorm_of_dotProduct_le hG_lower).trans hG_norm
    set q : ℝ := 1 - 2 * η * c + η ^ 2 * M ^ 2
    have hq_nonneg : 0 ≤ q := by
      have hM2_c2 : 0 ≤ M ^ 2 - c ^ 2 := by nlinarith
      have hsq1 : 0 ≤ (1 - η * c) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ η ^ 2 * (M ^ 2 - c ^ 2) := mul_nonneg (sq_nonneg η) hM2_c2
      have hid : q = (1 - η * c) ^ 2 + η ^ 2 * (M ^ 2 - c ^ 2) := by
        simp only [q]
        ring
      linarith [hid, hsq1, hsq2]
    have hq_lt_one : q < 1 := by
      have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
      have hηM2 : η * M ^ 2 < 2 * c := (lt_div_iff₀ hM2_pos).mp hη_lt
      have hdiff_pos : 0 < 2 * c - η * M ^ 2 := sub_pos.mpr hηM2
      have hprod_pos : 0 < η * (2 * c - η * M ^ 2) := mul_pos hη_pos hdiff_pos
      have hid : q = 1 - η * (2 * c - η * M ^ 2) := by
        simp only [q]
        ring
      linarith [hid, hprod_pos]
    -- Step 2: bound `‖(1 - η • G) x‖ ≤ Real.sqrt q * ‖x‖` by expanding `‖x - η • G x‖²`.
    set K : ℝ := Real.sqrt q
    have hK_nonneg : 0 ≤ K := Real.sqrt_nonneg q
    have hK_lt_one : K < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hq_lt_one)
    have hK_sq : K ^ 2 = q := Real.sq_sqrt hq_nonneg
    have hop_le : ‖1 - η • G‖ ≤ K := by
      set T := Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) (1 - η • G)
      change ‖T‖ ≤ K
      refine T.opNorm_le_bound hK_nonneg fun x ↦ ?_
      let v : d → ℝ := WithLp.ofLp x
      have hx_sq : v ⬝ᵥ v = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq x]
        simp [dotProduct, v, sq]
      have hGx_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ≤ M * ‖x‖ := by
        have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) G).le_opNorm x
        rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hG_norm (norm_nonneg x))
      have hGx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
        have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg x))).mpr hGx_op
        rw [mul_pow] at h2
        exact h2
      have hcoord : ∀ i : d, ((1 - η • G) *ᵥ v) i = v i - η * (G *ᵥ v) i := by
        intro i
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
      have hT_sq : ‖T x‖ ^ 2 =
          (v ⬝ᵥ v) - 2 * η * (v ⬝ᵥ (G *ᵥ v)) +
            η ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 := by
        have h1 : ‖T x‖ ^ 2 = ∑ i : d, (((1 - η • G) *ᵥ v) i) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          rfl
        have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 = ∑ i : d, ((G *ᵥ v) i) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          rfl
        have h3 : v ⬝ᵥ v = ∑ i : d, v i ^ 2 := by
          simp [dotProduct, sq]
        have h4 : v ⬝ᵥ (G *ᵥ v) = ∑ i : d, v i * (G *ᵥ v) i := rfl
        have hsum_eq : (∑ i : d, (((1 - η • G) *ᵥ v) i) ^ 2) =
            ∑ i : d, (v i ^ 2 - 2 * η * (v i * (G *ᵥ v) i) + η ^ 2 * ((G *ᵥ v) i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcoord i]
          ring
        rw [h1, h2, h3, h4, hsum_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have hlow : -2 * η * (v ⬝ᵥ (G *ᵥ v)) ≤ -2 * η * (c * (v ⬝ᵥ v)) := by
        nlinarith [hG_lower v]
      have hη2_Gx : η ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 ≤ η ^ 2 * (M ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hGx (sq_nonneg η)
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nonneg (norm_nonneg x))).mp ?_
      calc
        ‖T x‖ ^ 2
            = (v ⬝ᵥ v) - 2 * η * (v ⬝ᵥ (G *ᵥ v)) +
                η ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) G x‖ ^ 2 := hT_sq
        _ ≤ (v ⬝ᵥ v) - 2 * η * (c * (v ⬝ᵥ v)) + η ^ 2 * (M ^ 2 * ‖x‖ ^ 2) := by linarith
        _ = q * ‖x‖ ^ 2 := by
          rw [hx_sq]
          simp only [q]
          ring
        _ = (K * ‖x‖) ^ 2 := by
          rw [mul_pow, hK_sq]
    exact hop_le.trans_lt hK_lt_one

/-- Complexification of a real square matrix does not increase its $\ell^2$ operator norm:
`‖B.map Complex.ofReal‖ ≤ ‖B‖`. -/
theorem l2_opNorm_map_complex_le (B : Matrix d d ℝ) :
    ‖B.map Complex.ofReal‖ ≤ ‖B‖ := by
  let Bℂ : Matrix d d ℂ := B.map Complex.ofReal
  set Tℂ := Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) Bℂ
  change ‖Tℂ‖ ≤ ‖B‖
  refine Tℂ.opNorm_le_bound (norm_nonneg B) fun z ↦ ?_
  -- Step 1: split `z = x + i y` into real and imaginary parts and preserve squared norms.
  let x : EuclideanSpace ℝ d := WithLp.toLp 2 (fun j ↦ (z j).re)
  let y : EuclideanSpace ℝ d := WithLp.toLp 2 (fun j ↦ (z j).im)
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [x, y, sq]
  -- Step 2: compute `‖Bℂ z‖² = ‖B x‖² + ‖B y‖²` and apply real operator-norm bounds.
  have hmul_eq : ∀ i : d, (Bℂ *ᵥ WithLp.ofLp z) i =
      (((B *ᵥ WithLp.ofLp x) i : ℝ) : ℂ) +
        (((B *ᵥ WithLp.ofLp y) i : ℝ) : ℂ) * Complex.I := by
    intro i
    apply Complex.ext <;>
      simp [Matrix.mulVec, dotProduct, Bℂ, x, y, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
  have hTℂ_sq : ‖Tℂ z‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Tℂ, Matrix.ofLp_toEuclideanCLM, hmul_eq i, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hBx_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ≤ ‖B‖ * ‖x‖ := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm x
  have hBy_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B y‖ ≤ ‖B‖ * ‖y‖ := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm y
  have hBx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hBx_op
  have hBy : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B y‖ ^ 2 ≤ (‖B‖ * ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hBy_op
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  calc
    ‖Tℂ z‖ ^ 2
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ^ 2 +
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B y‖ ^ 2 := hTℂ_sq
    _ ≤ (‖B‖ * ‖x‖) ^ 2 + (‖B‖ * ‖y‖) ^ 2 := add_le_add hBx hBy
    _ = (‖B‖ * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hz_sq]
      ring

/-- **Complex spectral-radius contraction under inexact skew preconditioning**:
under `H = S + A`, `Sᵀ = S`, `Aᵀ = -A`, `Kᵀ = -K`, `0 < lamMin`,
`∀ v, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)`, `0 < τ`, and
`τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ + ‖(K - A) * A + A * (K - A)‖) < 2 * lamMin`,
there exists `ηBar > 0` (`2 * c / ‖G‖ ^ 2`, or `lamMin` when `G = 0`) such that for all
`0 < η < ηBar`, `spectralRadius ℂ ((1 - η • G).map Complex.ofReal) < 1`. -/
theorem spectralRadius_one_sub_smul_skew_precond_lt_one {H S A K : Matrix d d ℝ}
    (hH : H = S + A) (hS : Sᵀ = S) (hA : Aᵀ = -A) (hK : Kᵀ = -K)
    {τ lamMin : ℝ} (hlam : 0 < lamMin)
    (hS_eig : ∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v))
    (hτ_pos : 0 < τ)
    (hτ_lt : τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ +
      ‖(K - A) * A + A * (K - A)‖) < 2 * lamMin) :
    let G := (1 - τ • K) * H
    ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
      spectralRadius ℂ ((1 - η • G).map Complex.ofReal) < 1 := by
  intro G
  -- Step 1: establish positive coercivity `c > 0` for `G = (1 - τ • K) * H`.
  set Δ : Matrix d d ℝ := K - A
  set c : ℝ := lamMin - (τ / 2) *
    (‖S * A - A * S‖ + ‖S * Δ - Δ * S‖ + ‖Δ * A + A * Δ‖)
  have hc_pos : 0 < c := by
    have hhalf : (τ / 2) * (‖S * A - A * S‖ + ‖S * Δ - Δ * S‖ + ‖Δ * A + A * Δ‖) < lamMin := by
      linarith
    exact sub_pos.mpr hhalf
  have hG_lower : ∀ v : d → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v) :=
    dotProduct_one_sub_smul_skew_mul_ge hH hS hA hK hτ_pos.le hS_eig
  -- Step 2: choose `ηBar` and bound `spectralRadius` via `‖(1 - η • G)ℂ‖ ≤ ‖1 - η • G‖ < 1`.
  refine ⟨if ‖G‖ = 0 then lamMin else 2 * c / ‖G‖ ^ 2, ?_, fun η hη_pos hη_lt ↦ ?_⟩
  · split_ifs with hG0
    · exact hlam
    · have : 0 < ‖G‖ := lt_of_le_of_ne (norm_nonneg G) (Ne.symm hG0)
      positivity
  · by_cases hG0 : ‖G‖ = 0
    · have hempty : IsEmpty d := by
        by_contra hne
        rw [not_isEmpty_iff] at hne
        have hle : c ≤ ‖G‖ := le_l2_opNorm_of_dotProduct_le hG_lower
        linarith
      have hsub : Subsingleton (Matrix d d ℂ) := inferInstance
      rw [spectralRadius_of_subsingleton]
      exact zero_lt_one
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hG0] at hη_lt
      have hG_pos : 0 < ‖G‖ := lt_of_le_of_ne (norm_nonneg G) (Ne.symm hG0)
      have hop_lt : ‖1 - η • G‖ < 1 :=
        l2_opNorm_one_sub_smul_skew_precond_lt_one hG_lower le_rfl hc_pos hG_pos hη_pos hη_lt
      have hC_lt : ‖(1 - η • G).map Complex.ofReal‖ < 1 :=
        (l2_opNorm_map_complex_le (1 - η • G)).trans_lt hop_lt
      have hnn_lt : (‖(1 - η • G).map Complex.ofReal‖₊ : ℝ≥0∞) < 1 := by
        exact_mod_cast hC_lt
      exact (spectralRadius_le_eNorm ℂ ((1 - η • G).map Complex.ofReal)).trans_lt hnn_lt

/-- Equivalence between `τ * denom < 2 * lamMin` and `τ < 2 * lamMin / denom` when `denom ≥ 0`
and `denom ≠ 0`. -/
theorem mul_lt_two_mul_iff_lt_div {τ denom lamMin : ℝ}
    (hnonneg : 0 ≤ denom) (hne : denom ≠ 0) :
    τ * denom < 2 * lamMin ↔ τ < 2 * lamMin / denom :=
  (lt_div_iff₀ (lt_of_le_of_ne hnonneg hne.symm)).symm

/-- Positivity of the uniform `δ`-perturbation denominator
`‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ` when `[Nonempty d]`, `0 < lamMin`,
`∀ v, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)`, and `0 < δ`. -/
theorem skewPerturbBound_pos [Nonempty d] {S A : Matrix d d ℝ} {lamMin δ : ℝ}
    (hlam : 0 < lamMin) (hS_eig : ∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v))
    (hδ : 0 < δ) :
    0 < ‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ := by
  have hS_pos : 0 < ‖S‖ := hlam.trans_le (le_l2_opNorm_of_dotProduct_le hS_eig)
  positivity

/-- Positivity of the uniform `δ`-perturbation denominator when `0 < lamMin` and
`0 < ‖Δ‖ ≤ δ`. -/
theorem skewPerturbBound_pos_of_norm_pos {S A Δ : Matrix d d ℝ} {lamMin δ : ℝ}
    (hlam : 0 < lamMin) (hS_eig : ∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v))
    (hΔ_pos : 0 < ‖Δ‖) (hΔ_le : ‖Δ‖ ≤ δ) :
    0 < ‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ := by
  have hne : Nonempty d := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hΔ0 : Δ = 0 := Subsingleton.elim Δ 0
    simp [hΔ0] at hΔ_pos
  exact skewPerturbBound_pos hlam hS_eig (hΔ_pos.trans_le hΔ_le)

/-- Submultiplicative upper bound on the skew-perturbation norm sum in terms of `‖Δ‖ ≤ δ`:
`‖S * A - A * S‖ + ‖S * Δ - Δ * S‖ + ‖Δ * A + A * Δ‖ ≤ ‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ`. -/
theorem skewPerturbNorm_le {S A Δ : Matrix d d ℝ} {δ : ℝ} (hΔ : ‖Δ‖ ≤ δ) :
    ‖S * A - A * S‖ + ‖S * Δ - Δ * S‖ + ‖Δ * A + A * Δ‖ ≤
      ‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ := by
  have h1 : ‖S * Δ - Δ * S‖ ≤ 2 * ‖S‖ * δ := calc
    ‖S * Δ - Δ * S‖ ≤ ‖S * Δ‖ + ‖Δ * S‖ := norm_sub_le (S * Δ) (Δ * S)
    _ ≤ ‖S‖ * ‖Δ‖ + ‖Δ‖ * ‖S‖ := add_le_add (Matrix.l2_opNorm_mul S Δ) (Matrix.l2_opNorm_mul Δ S)
    _ = 2 * ‖S‖ * ‖Δ‖ := by ring
    _ ≤ 2 * ‖S‖ * δ := by gcongr
  have h2 : ‖Δ * A + A * Δ‖ ≤ 2 * ‖A‖ * δ := calc
    ‖Δ * A + A * Δ‖ ≤ ‖Δ * A‖ + ‖A * Δ‖ := norm_add_le (Δ * A) (A * Δ)
    _ ≤ ‖Δ‖ * ‖A‖ + ‖A‖ * ‖Δ‖ := add_le_add (Matrix.l2_opNorm_mul Δ A) (Matrix.l2_opNorm_mul A Δ)
    _ = 2 * ‖A‖ * ‖Δ‖ := by ring
    _ ≤ 2 * ‖A‖ * δ := by gcongr
  linarith

/-- Uniform `δ`-ball perturbation corollary for `spectralRadius_one_sub_smul_skew_precond_lt_one`:
whenever `[Nonempty d]`, `0 < δ`, `‖K - A‖ ≤ δ`, `0 < τ`, and
`τ < 2 * lamMin / (‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ)`, there exists `ηBar > 0` such that
`spectralRadius ℂ ((1 - η • ((1 - τ • K) * H)).map Complex.ofReal) < 1` for all `0 < η < ηBar`. -/
theorem spectralRadius_one_sub_smul_skew_precond_lt_one_of_norm_sub_le [Nonempty d]
    {H S A K : Matrix d d ℝ} (hH : H = S + A) (hS : Sᵀ = S) (hA : Aᵀ = -A) (hK : Kᵀ = -K)
    {τ lamMin δ : ℝ} (hlam : 0 < lamMin)
    (hS_eig : ∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v))
    (hδ : 0 < δ) (hΔ : ‖K - A‖ ≤ δ) (hτ_pos : 0 < τ)
    (hτ_lt : τ < 2 * lamMin / (‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ)) :
    let G := (1 - τ • K) * H
    ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
      spectralRadius ℂ ((1 - η • G).map Complex.ofReal) < 1 := by
  have hdenom_pos : 0 < ‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ :=
    skewPerturbBound_pos hlam hS_eig hδ
  have hmul_bound : τ * (‖S * A - A * S‖ + 2 * (‖S‖ + ‖A‖) * δ) < 2 * lamMin :=
    (mul_lt_two_mul_iff_lt_div hdenom_pos.le hdenom_pos.ne').mpr hτ_lt
  have hmul_exact : τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ +
      ‖(K - A) * A + A * (K - A)‖) < 2 * lamMin :=
    (mul_le_mul_of_nonneg_left (skewPerturbNorm_le hΔ) hτ_pos.le).trans_lt hmul_bound
  exact spectralRadius_one_sub_smul_skew_precond_lt_one hH hS hA hK hlam hS_eig hτ_pos hmul_exact

/-- **Rayleigh lower bound for positive definite matrices**: for `hS : S.PosDef` with
`[Nonempty d]`, setting `lamMin = Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues` gives
`0 < lamMin`, `∀ v, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)`, and `lamMin ≤ ‖S‖`. -/
theorem PosDef.rayleigh_lower_bound [Nonempty d] {S : Matrix d d ℝ} (hS : S.PosDef) :
    let lamMin := Finset.univ.inf' Finset.univ_nonempty hS.1.eigenvalues
    0 < lamMin ∧ (∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)) ∧ lamMin ≤ ‖S‖ := by
  intro lamMin
  -- Step 1: positivity of the minimum eigenvalue `lamMin`.
  have hlam_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hS.eigenvalues_pos i
  -- Step 2: expand `v` in the orthonormal eigenbasis of `S` to derive the Rayleigh lower bound.
  have hrayleigh : ∀ v : d → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v) := by
    intro v
    let x : EuclideanSpace ℝ d := WithLp.toLp 2 v
    let b := hS.1.eigenvectorBasis
    have hnorm_sq : v ⬝ᵥ v = ∑ i : d, (b.repr x i) ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq (b.repr x), b.repr.norm_map x,
        EuclideanSpace.real_norm_sq_eq x]
      simp [dotProduct, x, sq]
    have hcoord : ∀ i : d, inner ℝ (b i) (Matrix.toEuclideanCLM (𝕜 := ℝ) S x) =
        hS.1.eigenvalues i * b.repr x i := by
      intro i
      rw [Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec]
      have hvec : (b i).ofLp ᵥ* S = S *ᵥ (b i).ofLp := by
        ext j
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, hS.1.isSymm.apply _ j, mul_comm]
      rw [hvec, hS.1.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
      have hbi : (b i).ofLp ⬝ᵥ v = b.repr x i := by
        rw [b.repr_apply_apply x i, EuclideanSpace.inner_eq_star_dotProduct]
        simp [x, dotProduct_comm]
      rw [hbi]
    have hquad : v ⬝ᵥ (S *ᵥ v) = ∑ i : d, hS.1.eigenvalues i * (b.repr x i) ^ 2 := by
      have hinner : v ⬝ᵥ (S *ᵥ v) = inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) S x) :=
        (Matrix.inner_toEuclideanCLM S x x).symm
      rw [hinner]
      conv_lhs =>
        arg 2
        rw [← b.sum_repr x]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, hcoord i]
      ring
    rw [hnorm_sq, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le hS.1.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
  exact ⟨hlam_pos, hrayleigh, le_l2_opNorm_of_dotProduct_le hrayleigh⟩

end SpectralContraction

section FinTwoWitnesses

open scoped Matrix.Norms.L2Operator

private lemma finTwo_posDef_of_diag_pos_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (hp : 0 < M 0 0)
    (hdet : 0 < M 0 0 * M 1 1 - (M 0 1) ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have h10 : M 1 0 = M 0 1 := (hSymm.apply 1 0).symm
  have hid : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - (M 0 1) ^ 2) * (x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  have hprod_pos : 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hx0
        apply hx
        ext i
        fin_cases i <;> assumption
      have hsq : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 :=
        sq_pos_of_ne_zero (by simp [hx1, hp.ne', hx0])
      linarith [mul_nonneg hdet.le (sq_nonneg (x 1))]
    · have hsq1 : 0 < (M 0 0 * M 1 1 - (M 0 1) ^ 2) * (x 1) ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
  exact pos_of_mul_pos_right hprod_pos hp.le

private lemma finTwo_l2_opNorm_le {B : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin 2),
      (B 0 0 * z 0 + B 0 1 * z 1) ^ 2 + (B 1 0 * z 0 + B 1 1 * z 1) ^ 2 ≤
        r ^ 2 * (z 0 ^ 2 + z 1 ^ 2)) :
    ‖B‖ ≤ r := by
  set T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B
  change ‖T‖ ≤ r
  refine T.opNorm_le_bound hr fun z ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg z))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [T, Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two, Matrix.mulVec, dotProduct] using
    hbound z

private def finTwoS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 5]]

private def finTwoA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

private lemma finTwoS_isSymm : finTwoS.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma finTwoS_posDef : finTwoS.PosDef := by
  refine finTwo_posDef_of_diag_pos_det_pos finTwoS_isSymm ?_ ?_ <;> norm_num [finTwoS]

private lemma finTwoA_skew : finTwoAᵀ = -finTwoA := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [finTwoA]

private lemma finTwoS_mul_finTwoA_ne : finTwoS * finTwoA ≠ finTwoA * finTwoS := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [finTwoS, finTwoA, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- When `S` is positive definite, `A` is antisymmetric (`Aᵀ = -A`), and `S` commutes with `A`,
`symPart ((1 - τ • A) * (S + A)) = S - τ • (A * A)` remains positive definite for all `τ ≥ 0`. -/
theorem posDef_symPart_one_sub_smul_skew_mul_of_commute {d : Type*} [Fintype d] [DecidableEq d]
    {S A : Matrix d d ℝ} (hS : S.PosDef) (hA : Aᵀ = -A)
    (hcomm : Commute S A) {τ : ℝ} (hτ : 0 ≤ τ) :
    (symPart ((1 - τ • A) * (S + A))).PosDef := by
  have hcomm_sub : S * A - A * S = 0 := sub_eq_zero.mpr hcomm.eq
  have hsym_eq : symPart ((1 - τ • A) * (S + A)) = S + τ • (Aᵀ * A) := by
    rw [symPart_one_sub_smul_skew_mul rfl hS.1.isSymm hA hA τ, hcomm_sub, smul_zero, add_zero,
      ← two_smul ℝ (A * A), smul_smul, show (τ / 2) * 2 = τ by ring]
    nth_rw 1 [← neg_neg A, ← hA]
    rw [Matrix.neg_mul, smul_neg, sub_neg_eq_add]
  rw [hsym_eq]
  have hATA_psd : (Aᵀ * A).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self A
  exact hS.add_posSemidef (hATA_psd.smul hτ)

/-- Concrete `Fin 2` non-commuting matrix witness for inexact symplectic gradient preconditioning:
there exist `H, S, A, K : Matrix (Fin 2) (Fin 2) ℝ` and `τ, lamMin : ℝ` such that `H = S + A`,
`S.PosDef`, `Aᵀ = -A`, `Kᵀ = -K`, `S * A ≠ A * S`, `K ≠ A`, `0 < lamMin`,
`∀ v, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)`, `0 < τ`,
`τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ + ‖(K - A) * A + A * (K - A)‖) < 2 * lamMin`,
`(symPart ((1 - τ • K) * H)).PosDef`, and `∃ ηBar > 0` with
`spectralRadius ℂ ((1 - η • ((1 - τ • K) * H)).map Complex.ofReal) < 1` for all `0 < η < ηBar`. -/
theorem exists_finTwo_symplecticPrecond_witness :
    ∃ (H S A K : Matrix (Fin 2) (Fin 2) ℝ) (τ lamMin : ℝ),
      H = S + A ∧ S.PosDef ∧ Aᵀ = -A ∧ Kᵀ = -K ∧ S * A ≠ A * S ∧ K ≠ A ∧
      0 < lamMin ∧ (∀ v : Fin 2 → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v)) ∧ 0 < τ ∧
      τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ +
        ‖(K - A) * A + A * (K - A)‖) < 2 * lamMin ∧
      (symPart ((1 - τ • K) * H)).PosDef ∧
      ∃ ηBar > 0, ∀ η : ℝ, 0 < η → η < ηBar →
        spectralRadius ℂ ((1 - η • ((1 - τ • K) * H)).map Complex.ofReal) < 1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := finTwoS
  let A : Matrix (Fin 2) (Fin 2) ℝ := finTwoA
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (9 / 10 : ℝ)], ![-(9 / 10 : ℝ), 0]]
  let H : Matrix (Fin 2) (Fin 2) ℝ := S + A
  let τ : ℝ := 1 / 10
  let lamMin : ℝ := 1
  have hK_skew : Kᵀ = -K := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K]
  have hKA_ne : K ≠ A := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [K, A, finTwoA] at h01
  have hS_eig : ∀ v : Fin 2 → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S *ᵥ v) := by
    intro v
    simp only [lamMin, one_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, finTwoS]
    norm_num
    nlinarith [sq_nonneg (v 1)]
  have hn1 : ‖S * A - A * S‖ ≤ 4 := by
    refine finTwo_l2_opNorm_le (by norm_num) fun z ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, S, A, finTwoS, finTwoA]
    norm_num
    linarith
  have hn2 : ‖S * (K - A) - (K - A) * S‖ ≤ 2 / 5 := by
    refine finTwo_l2_opNorm_le (by norm_num) fun z ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, S, K, A, finTwoS, finTwoA]
    norm_num
    linarith
  have hn3 : ‖(K - A) * A + A * (K - A)‖ ≤ 1 / 5 := by
    refine finTwo_l2_opNorm_le (by norm_num) fun z ↦ ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      K, A, finTwoA]
    norm_num
    linarith
  have hmul_le : τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ +
      ‖(K - A) * A + A * (K - A)‖) ≤ (23 / 50 : ℝ) := by
    have h1 : τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ +
        ‖(K - A) * A + A * (K - A)‖) ≤ (1 / 10) * (4 + 2 / 5 + 1 / 5) := by
      rw [show τ = 1 / 10 from rfl]
      gcongr
    norm_num at h1
    exact h1
  have hτ_lt : τ * (‖S * A - A * S‖ + ‖S * (K - A) - (K - A) * S‖ +
      ‖(K - A) * A + A * (K - A)‖) < 2 * lamMin :=
    lt_of_le_of_lt hmul_le (by norm_num [lamMin])
  have hG_posDef : (symPart ((1 - τ • K) * H)).PosDef := by
    refine finTwo_posDef_of_diag_pos_det_pos (isSymm_symPart _) ?_ ?_ <;>
      norm_num [H, S, A, K, τ, finTwoS, finTwoA, Matrix.mul_apply, Fin.sum_univ_two]
  have hspec := spectralRadius_one_sub_smul_skew_precond_lt_one
    rfl finTwoS_isSymm finTwoA_skew hK_skew one_pos hS_eig (by norm_num : (0 : ℝ) < τ) hτ_lt
  exact ⟨H, S, A, K, τ, lamMin, rfl, finTwoS_posDef, finTwoA_skew, hK_skew,
    finTwoS_mul_finTwoA_ne, hKA_ne, one_pos, hS_eig, by norm_num, hτ_lt, hG_posDef, hspec⟩

/-- **Sharpness counterexample for large `τ`**: for non-commuting
`S = Matrix.of ![![1, 0], ![0, 5]]` (`S.PosDef`) and `A = Matrix.of ![![0, 1], ![-1, 0]]`
(`Aᵀ = -A`), `symPart ((1 - τ • A) * (S + A))` loses positive definiteness for every `τ ≥ 3`. -/
theorem exists_finTwo_symplecticPrecond_nonPosDef_of_large_tau :
    ∃ (S A : Matrix (Fin 2) (Fin 2) ℝ) (τ₀ : ℝ),
      S.PosDef ∧ Aᵀ = -A ∧ S * A ≠ A * S ∧ 0 < τ₀ ∧
      ∀ τ : ℝ, τ₀ ≤ τ → ¬ (symPart ((1 - τ • A) * (S + A))).PosDef := by
  refine ⟨finTwoS, finTwoA, 3, finTwoS_posDef, finTwoA_skew, finTwoS_mul_finTwoA_ne,
    by norm_num, fun τ hτ hPos ↦ ?_⟩
  let v : Fin 2 → ℝ := ![2, 1]
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [v] at h0
  have hquad_pos := hPos.dotProduct_mulVec_pos hv_ne
  have hquad_val : star v ⬝ᵥ (symPart ((1 - τ • finTwoA) * (finTwoS + finTwoA)) *ᵥ v) =
      9 - 3 * τ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, symPart_apply,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, finTwoS, finTwoA, v]
    norm_num
    ring
  linarith

end FinTwoWitnesses

end GameTheory

end
