module

public import PaperLib.Computability.CommunicationComplexity.ApproximateRank
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sylvester Hadamard Matrices, Trace-Norm Approximate Rank Bounds, and Alon's Rank Lower Bound

This module develops explicit Sylvester Hadamard matrices, trace-norm and Frobenius approximate
rank lower bounds, the symmetric trace-rank inequality, the entrywise-power rank bound over
arbitrary fields, and Alon's perturbed-identity logarithmic rank lower bound:
1. **Sylvester Hadamard matrices** (`Matrix.sylvesterMatrix`): inductively constructed via
   Kronecker powers of the $2 \times 2$ Walsh--Hadamard matrix, with $\pm 1$ entries, symmetry,
   the `Matrix.IsHadamard` property, orthogonality $H_j H_j^{\top} = 2^j I_{2^j}$, and full rank.
2. **Trace-norm / Frobenius approximate rank bounds**: the spectral-Frobenius pairing bound
   `Matrix.sq_sum_mul_le_sq_opNorm_mul_rank_mul_sum_sq` (bridged directly through
   `Matrix.nuclearNorm` and Hölder trace duality), the Hadamard spectral-norm evaluation, and the
   sharp Alon--Lee--Shraibman--Vempala Hadamard approximate rank lower bound
   `Matrix.one_sub_sq_mul_card_le_rank_of_isHadamard` (together with its `Matrix.approxRank`
   formulation).
3. **Symmetric trace-rank bound**: the general trace-Frobenius bound
   `Matrix.sq_trace_le_rank_mul_trace_mul_transpose`, its symmetric specialization
   `Matrix.sq_trace_le_rank_mul_trace_mul_self`, and the unit-diagonal off-diagonal-bounded
   corollaries.
4. **Entrywise (Hadamard) powers and rank bound**: `Matrix.entrywisePow` over any monoid, its
   algebraic API, and `Matrix.rank_entrywisePow_le_choose` over any field $K$:
   $\mathrm{rank}(M^{\circ t}) \le \binom{\mathrm{rank}(M) + t - 1}{t}$.
5. **Alon's perturbed-identity rank lower bound**: the explicit constants `Matrix.alonBeta` and
   `Matrix.alonConst` and the logarithmic lower bound `Matrix.alon_perturbed_identity_rank_gt_card`
   (and `Matrix.alon_perturbed_identity_rank_gt` on `Fin n`), plus concrete nontrivial witnesses.

## Main declarations

- `Matrix.sylvesterMatrix`, `Matrix.sylvesterMatrix_entry_eq_one_or_neg_one`,
  `Matrix.sylvesterMatrix_sq_entry`, `Matrix.isSymm_sylvesterMatrix`,
  `Matrix.isHadamard_sylvesterMatrix`, `Matrix.sylvesterMatrix_mul_transpose`,
  `Matrix.rank_sylvesterMatrix`: inductive Sylvester Hadamard matrices of order $2^j$.
- `Matrix.l2_opNorm_sq_le_of_norm_toEuclideanLin_sq_le`,
  `Matrix.l2_opNorm_sq_le_card_of_isHadamard`, `Matrix.l2_opNorm_sq_eq_card_of_isHadamard`,
  `Matrix.sq_sum_mul_le_sq_opNorm_mul_rank_mul_sum_sq`,
  `Matrix.one_sub_sq_mul_card_le_rank_of_isHadamard`,
  `Matrix.one_sub_sq_mul_card_le_approxRank_of_isHadamard`: trace-norm/Frobenius approximate rank
  inequality and the Alon--Lee--Shraibman--Vempala Hadamard approximate rank lower bound.
- `Matrix.sq_trace_le_rank_mul_trace_mul_transpose`,
  `Matrix.sq_trace_le_rank_mul_trace_mul_self`, `Matrix.card_le_rank_mul_one_add_offDiag_sq`,
  `Matrix.half_card_lt_rank_of_isSymm_diag_one`: symmetric trace-rank inequalities.
- `Matrix.entrywisePow`, `Matrix.rank_entrywisePow_le_choose`: entrywise Hadamard powers and
  their binomial rank upper bound over any field.
- `Matrix.alonBeta`, `Matrix.alonConst`, `Matrix.alonBeta_pos`, `Matrix.alonConst_pos`,
  `Matrix.alon_perturbed_identity_rank_gt_card`, `Matrix.alon_perturbed_identity_rank_gt`:
  Alon's perturbed-identity rank lower bound.
- `Matrix.exists_sylvesterMatrix_approxRank_witness`,
  `Matrix.exists_entrywisePow_rank_increase_witness`,
  `Matrix.exists_alon_perturbed_identity_witness`: concrete nontrivial witnesses.
-/

@[expose] public section

namespace Matrix

open scoped Matrix Kronecker

/-! ### 1. Sylvester Hadamard Matrices -/

section SylvesterHadamard

/-- The $2 \times 2$ Walsh--Hadamard generator matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$ over $\mathbb{R}$. -/
private def sylvesterStep : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k ↦ if i = 1 ∧ k = 1 then (-1 : ℝ) else 1

private lemma isHadamard_sylvesterStep : sylvesterStep.IsHadamard := by
  refine ⟨fun i k ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    fin_cases i <;> fin_cases k <;> simp [sylvesterStep]
  · ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [sylvesterStep, Function.swap, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [sylvesterStep, Function.swap, Matrix.mul_apply, Fin.sum_univ_two]

/-- The **Sylvester Hadamard matrix** $H_j \in M_{2^j \times 2^j}(\mathbb{R})$ of order $2^j$,
defined inductively by $H_0 = (1)$ and $H_{j+1} = H_j \otimes \begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$ reindexed along `finProdFinEquiv`. -/
def sylvesterMatrix : (j : ℕ) → Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | j + 1 =>
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (sylvesterMatrix j ⊗ₖ Matrix.of fun (i k : Fin 2) ↦ if i = 1 ∧ k = 1 then (-1 : ℝ) else 1)

/-- Base case of `Matrix.sylvesterMatrix`: the $1 \times 1$ matrix with entry $1$. -/
@[simp, grind =]
theorem sylvesterMatrix_zero :
    sylvesterMatrix 0 = Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ) :=
  rfl

/-- Inductive step of `Matrix.sylvesterMatrix` as a reindexed Kronecker product with
$\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
theorem sylvesterMatrix_succ (j : ℕ) :
    sylvesterMatrix (j + 1) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (sylvesterMatrix j ⊗ₖ
          Matrix.of fun (i k : Fin 2) ↦ if i = 1 ∧ k = 1 then (-1 : ℝ) else 1) :=
  rfl

/-- Entry evaluation of `Matrix.sylvesterMatrix 0`. -/
@[simp, grind =]
theorem sylvesterMatrix_zero_apply (i k : Fin 1) : sylvesterMatrix 0 i k = 1 :=
  rfl

/-- Entrywise expansion of `Matrix.sylvesterMatrix (j + 1)`. -/
theorem sylvesterMatrix_succ_apply (j : ℕ) (i k : Fin (2 ^ (j + 1))) :
    sylvesterMatrix (j + 1) i k =
      sylvesterMatrix j (finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).1
        (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).1 *
      if (finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).2 = 1 ∧
          (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).2 = 1
      then (-1 : ℝ) else 1 :=
  rfl

/-- Entry evaluation of `Matrix.sylvesterMatrix 1` as the $2 \times 2$ Walsh--Hadamard matrix. -/
theorem sylvesterMatrix_one_apply (i k : Fin 2) :
    sylvesterMatrix 1 i k = if i = 1 ∧ k = 1 then (-1 : ℝ) else 1 := by
  have hsymm : ∀ a : Fin 2, (@finProdFinEquiv (2 ^ 0) 2).symm a = (0, a) := by
    intro a
    refine (@finProdFinEquiv (2 ^ 0) 2).symm_apply_eq.mpr ?_
    fin_cases a <;> rfl
  have hi : ((@finProdFinEquiv (2 ^ 0) 2).symm i).2 = i := congrArg Prod.snd (hsymm i)
  have hk : ((@finProdFinEquiv (2 ^ 0) 2).symm k).2 = k := congrArg Prod.snd (hsymm k)
  rw [sylvesterMatrix_succ_apply 0 i k, sylvesterMatrix_zero_apply, one_mul, hi, hk]

/-- Every entry of `Matrix.sylvesterMatrix j` is $1$ or $-1$. -/
theorem sylvesterMatrix_entry_eq_one_or_neg_one (j : ℕ) (i k : Fin (2 ^ j)) :
    sylvesterMatrix j i k = 1 ∨ sylvesterMatrix j i k = -1 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
      rw [sylvesterMatrix_succ_apply]
      rcases ih (finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).1
        (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).1 with h | h
      · split_ifs <;> simp [h]
      · split_ifs <;> simp [h]

/-- Every entry of `Matrix.sylvesterMatrix j` squares to $1$. -/
@[simp]
theorem sylvesterMatrix_sq_entry (j : ℕ) (i k : Fin (2 ^ j)) :
    (sylvesterMatrix j i k) ^ 2 = 1 := by
  rcases sylvesterMatrix_entry_eq_one_or_neg_one j i k with h | h <;> simp [h]

/-- Every Sylvester Hadamard matrix is symmetric. -/
theorem isSymm_sylvesterMatrix (j : ℕ) : (sylvesterMatrix j).IsSymm := by
  induction j with
  | zero =>
      ext i k
      rfl
  | succ j ih =>
      ext i k
      rw [Matrix.transpose_apply, sylvesterMatrix_succ_apply, sylvesterMatrix_succ_apply]
      have h1 : sylvesterMatrix j (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).1
          (finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).1 =
          sylvesterMatrix j (finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).1
            (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).1 := by
        simpa [Matrix.transpose_apply] using
          congrFun (congrFun ih (finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).1)
            (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).1
      rw [h1]
      congr 1
      by_cases h : (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).2 = 1 ∧
          (finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).2 = 1
      · simp [h]
      · have h' : ¬((finProdFinEquiv.symm (i : Fin (2 ^ j * 2))).2 = 1 ∧
            (finProdFinEquiv.symm (k : Fin (2 ^ j * 2))).2 = 1) := by
          tauto
        simp [h, h']

/-- Every Sylvester matrix `Matrix.sylvesterMatrix j` is a real Hadamard matrix. -/
theorem isHadamard_sylvesterMatrix (j : ℕ) : (sylvesterMatrix j).IsHadamard := by
  induction j with
  | zero =>
      refine ⟨fun _ _ ↦ by simp, ?_, ?_⟩
      · ext i k
        fin_cases i
        fin_cases k
        simp [Matrix.mul_apply]
      · ext i k
        fin_cases i
        fin_cases k
        simp [Matrix.mul_apply]
  | succ j ih =>
      rw [sylvesterMatrix_succ]
      exact (ih.kronecker isHadamard_sylvesterStep).reindex finProdFinEquiv finProdFinEquiv

/-- Row-orthogonality identity for Sylvester Hadamard matrices:
$H_j H_j^{\top} = 2^j I_{2^j}$. -/
theorem sylvesterMatrix_mul_transpose (j : ℕ) :
    sylvesterMatrix j * (sylvesterMatrix j)ᵀ =
      ((2 ^ j : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ) := by
  have h := (isHadamard_sylvesterMatrix j).mul_conjTranspose
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using h

/-- Square identity for Sylvester Hadamard matrices: $H_j^2 = 2^j I_{2^j}$. -/
theorem sylvesterMatrix_mul_self (j : ℕ) :
    sylvesterMatrix j * sylvesterMatrix j =
      ((2 ^ j : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ) := by
  simpa only [(isSymm_sylvesterMatrix j).eq] using sylvesterMatrix_mul_transpose j

/-- Every Sylvester Hadamard matrix of order $2^j$ has full rank $2^j$. -/
theorem rank_sylvesterMatrix (j : ℕ) : (sylvesterMatrix j).rank = 2 ^ j := by
  have hdet : (sylvesterMatrix j).det ≠ 0 :=
    (isHadamard_sylvesterMatrix j).det_ne_zero (by simp)
  simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet

end SylvesterHadamard

/-! ### 2. Trace-Norm / Frobenius Approximate Rank Bounds and Hadamard Approximate Rank -/

section TraceNormApproxRank

open scoped Matrix.Norms.L2Operator

/-- If `‖C.toEuclideanLin x‖ ^ 2 ≤ M * ‖x‖ ^ 2` for every Euclidean vector `x` (with `0 ≤ M`),
then the squared $\ell_2$ operator norm of `C` is at most `M`. -/
theorem l2_opNorm_sq_le_of_norm_toEuclideanLin_sq_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {C : Matrix m n ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hC : ∀ x : EuclideanSpace ℝ n, ‖C.toEuclideanLin x‖ ^ 2 ≤ M * ‖x‖ ^ 2) :
    ‖C‖ ^ 2 ≤ M := by
  have hle : ‖C‖ ≤ √M := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg x))
    rw [mul_pow, Real.sq_sqrt hM]
    exact hC x
  calc ‖C‖ ^ 2 ≤ (√M) ^ 2 := pow_le_pow_left₀ (norm_nonneg C) hle 2
    _ = M := Real.sq_sqrt hM

/-- The squared Euclidean operator norm of a real Hadamard matrix $H$ of order $n$ is at most
$|n|$. -/
theorem l2_opNorm_sq_le_card_of_isHadamard
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    ‖H‖ ^ 2 ≤ (Fintype.card n : ℝ) := by
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hH.conjTranspose_mul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) Matrix.l2_opNorm_one_le

/-- For a nonempty index type `n`, a real Hadamard matrix $H$ has squared Euclidean operator norm
equal to $|n|$. -/
theorem l2_opNorm_sq_eq_card_of_isHadamard
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    ‖H‖ ^ 2 = (Fintype.card n : ℝ) := by
  have hone : ‖(1 : Matrix n n ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hH.conjTranspose_mul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), hone, mul_one]

/-- **Trace-norm / Frobenius approximate rank bound**: for any finite real matrices
$W, C \in M_{m \times n}(\mathbb{R})$,
$$
  \Bigl(\sum_{i, j} W_{i j} C_{i j}\Bigr)^2
  \le \|C\|_2^2 \cdot \mathrm{rank}(W) \cdot \sum_{i, j} W_{i j}^2,
$$
where $\|C\|_2$ is the Euclidean operator norm (`Matrix.Norms.L2Operator`) of
`Matrix.toEuclideanLin C`. -/
theorem sq_sum_mul_le_sq_opNorm_mul_rank_mul_sum_sq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W C : Matrix m n ℝ) :
    (∑ i : m, ∑ j : n, W i j * C i j) ^ 2 ≤
      ‖C‖ ^ 2 * (W.rank : ℝ) * (∑ i : m, ∑ j : n, (W i j) ^ 2) := by
  have hpair : ∑ i : m, ∑ j : n, W i j * C i j = (Cᵀ * W).trace := by
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul C W, Matrix.frobeniusBilin_symm,
      Matrix.frobeniusBilin_apply]
  have h1 : |(Cᵀ * W).trace| ≤ ‖C‖ * Matrix.nuclearNorm W :=
    Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm C W
  have h2 : Matrix.nuclearNorm W ≤ √(W.rank : ℝ) *
      (@Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm W) := by
    open scoped Matrix.Norms.Frobenius in
    exact Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius W
  have h3 : (@Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm W) ^ 2 =
      ∑ i : m, ∑ j : n, (W i j) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq W, Matrix.frobeniusBilin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (W i j)).symm
  have hchain : |(Cᵀ * W).trace| ≤ ‖C‖ * (√(W.rank : ℝ) *
      (@Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm W)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg C))
  rw [hpair, ← sq_abs]
  calc |(Cᵀ * W).trace| ^ 2
      ≤ (‖C‖ * (√(W.rank : ℝ) *
          (@Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm W))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hchain 2
    _ = ‖C‖ ^ 2 * (√(W.rank : ℝ)) ^ 2 *
          (@Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm W) ^ 2 := by ring
    _ = ‖C‖ ^ 2 * (W.rank : ℝ) * (∑ i : m, ∑ j : n, (W i j) ^ 2) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), h3]

/-- **Alon--Lee--Shraibman--Vempala Hadamard approximate rank lower bound**: if
$H \in M_{n \times n}(\mathbb{R})$ is a Hadamard matrix, $\alpha < 1$, and
$W \in M_{n \times n}(\mathbb{R})$ satisfies $|W_{i j} - H_{i j}| \le \alpha$ for all $i, j$
(which forces $\alpha \ge 0$ whenever $n$ is nonempty), then
$(1 - \alpha^2)\,|n| \le \mathrm{rank}(W)$. -/
theorem one_sub_sq_mul_card_le_rank_of_isHadamard
    {n : Type*} [Fintype n] [DecidableEq n] {H W : Matrix n n ℝ} {α : ℝ}
    (hH : H.IsHadamard) (hα₁ : α < 1)
    (hW : ∀ i j, |W i j - H i j| ≤ α) :
    (1 - α ^ 2) * (Fintype.card n : ℝ) ≤ (W.rank : ℝ) := by
  by_cases hcard : Fintype.card n = 0
  · simp [hcard]
  have hNpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  set N : ℝ := (Fintype.card n : ℝ)
  have hHsq : ∀ i j : n, (H i j) ^ 2 = 1 := fun i j ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;> simp [h]
  have hHabs : ∀ i j : n, |H i j| = 1 := fun i j ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j) with h | h <;> simp [h]
  set E : Matrix n n ℝ := W - H
  set S : ℝ := ∑ i : n, ∑ j : n, H i j * E i j
  set s : ℝ := S / N ^ 2
  have hE : ∀ i j : n, |E i j| ≤ α := fun i j ↦ hW i j
  have hSabs : |S| ≤ N ^ 2 * α := by
    calc |S| ≤ ∑ i : n, |∑ j : n, H i j * E i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : n, ∑ j : n, |H i j * E i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : n, ∑ _j : n, α := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, hHabs i j, one_mul]
        exact hE i j
      _ = N ^ 2 * α := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
        ring
  have hsabs : |s| ≤ α := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hNpos), div_le_iff₀ (sq_pos_of_pos hNpos)]
    linarith
  have hpair : ∑ i : n, ∑ j : n, W i j * H i j = N ^ 2 * (1 + s) := by
    have hterm : ∀ i j : n, W i j * H i j = 1 + H i j * E i j := fun i j ↦ by
      have hsq := hHsq i j
      have hWE : W i j = H i j + E i j := by simp [E]
      rw [hWE]
      nlinarith
    simp_rw [hterm, Finset.sum_add_distrib]
    have hones : (∑ _i : n, ∑ _j : n, (1 : ℝ)) = N ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N]
      ring
    rw [hones]
    have hS : S = N ^ 2 * s := by
      dsimp only [s]
      field_simp [hNpos.ne']
    linarith
  have hfrob : ∑ i : n, ∑ j : n, (W i j) ^ 2 ≤ N ^ 2 * (1 + 2 * s + α ^ 2) := by
    have hterm : ∀ i j : n, (W i j) ^ 2 ≤ 1 + 2 * (H i j * E i j) + α ^ 2 := fun i j ↦ by
      have hWE : W i j = H i j + E i j := by simp [E]
      have hEsq : (E i j) ^ 2 ≤ α ^ 2 := by
        rw [← sq_abs (E i j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2
      rw [hWE, add_sq, hHsq i j]
      linarith
    calc ∑ i : n, ∑ j : n, (W i j) ^ 2
        ≤ ∑ i : n, ∑ j : n, (1 + 2 * (H i j * E i j) + α ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = N ^ 2 + 2 * S + N ^ 2 * α ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N, S]
          ring
      _ = N ^ 2 * (1 + 2 * s + α ^ 2) := by
          have hS : S = N ^ 2 * s := by
            dsimp only [s]
            field_simp [hNpos.ne']
          rw [hS]
          ring
  have hmain := sq_sum_mul_le_sq_opNorm_mul_rank_mul_sum_sq W H
  have hHop : ‖H‖ ^ 2 ≤ N := l2_opNorm_sq_le_card_of_isHadamard hH
  have hbound : (N ^ 2 * (1 + s)) ^ 2 ≤ N * (W.rank : ℝ) * (N ^ 2 * (1 + 2 * s + α ^ 2)) := by
    rw [← hpair]
    refine hmain.trans ?_
    have hsum_nonneg : 0 ≤ ∑ i : n, ∑ j : n, (W i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ‖H‖ ^ 2 * (W.rank : ℝ) * (∑ i : n, ∑ j : n, (W i j) ^ 2)
        ≤ N * (W.rank : ℝ) * (∑ i : n, ∑ j : n, (W i j) ^ 2) := by gcongr
      _ ≤ N * (W.rank : ℝ) * (N ^ 2 * (1 + 2 * s + α ^ 2)) := by gcongr
  have hN3pos : (0 : ℝ) < N ^ 3 := pow_pos hNpos 3
  have hdiv : N * (1 + s) ^ 2 ≤ (W.rank : ℝ) * (1 + 2 * s + α ^ 2) := by
    have hrew : N ^ 3 * (N * (1 + s) ^ 2) ≤ N ^ 3 * ((W.rank : ℝ) * (1 + 2 * s + α ^ 2)) := by
      linarith [show (N ^ 2 * (1 + s)) ^ 2 = N ^ 3 * (N * (1 + s) ^ 2) by ring,
        show N * (W.rank : ℝ) * (N ^ 2 * (1 + 2 * s + α ^ 2)) =
          N ^ 3 * ((W.rank : ℝ) * (1 + 2 * s + α ^ 2)) by ring]
    exact le_of_mul_le_mul_left hrew hN3pos
  have hdenom_pos : 0 < 1 + 2 * s + α ^ 2 := by
    have hlow : -α ≤ s := (abs_le.mp hsabs).1
    nlinarith [sq_pos_of_pos (sub_pos.mpr hα₁)]
  have hquad : (1 - α ^ 2) * (1 + 2 * s + α ^ 2) ≤ (1 + s) ^ 2 := by
    nlinarith [sq_nonneg (s + α ^ 2)]
  have hprod : ((1 - α ^ 2) * N) * (1 + 2 * s + α ^ 2) ≤ (W.rank : ℝ) * (1 + 2 * s + α ^ 2) := by
    calc ((1 - α ^ 2) * N) * (1 + 2 * s + α ^ 2)
        = N * ((1 - α ^ 2) * (1 + 2 * s + α ^ 2)) := by ring
      _ ≤ N * (1 + s) ^ 2 := mul_le_mul_of_nonneg_left hquad hNpos.le
      _ ≤ (W.rank : ℝ) * (1 + 2 * s + α ^ 2) := hdiv
  exact le_of_mul_le_mul_right hprod hdenom_pos

/-- Approximate-rank formulation of the Alon--Lee--Shraibman--Vempala bound: every real Hadamard
matrix $H \in M_{n \times n}(\mathbb{R})$ satisfies
$(1 - \alpha^2)\,|n| \le \mathrm{rk}_\alpha(H)$ for all $0 \le \alpha < 1$. -/
theorem one_sub_sq_mul_card_le_approxRank_of_isHadamard
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ} {α : ℝ}
    (hH : H.IsHadamard) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (1 - α ^ 2) * (Fintype.card n : ℝ) ≤ (H.approxRank α : ℝ) := by
  obtain ⟨W, hWH, hrank⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq hα₀ H
  rw [← hrank]
  exact one_sub_sq_mul_card_le_rank_of_isHadamard hH hα₁
    ((Matrix.linfNorm_le_iff hα₀ (W - H)).mp hWH)

end TraceNormApproxRank

/-! ### 3. Symmetric Trace-Rank Bound -/

section TraceRankBound

/-- General trace-Frobenius rank inequality: for every square real matrix $A$,
$(\mathrm{tr}\,A)^2 \le \mathrm{rank}(A) \cdot \mathrm{tr}(A A^{\top})$. -/
theorem sq_trace_le_rank_mul_trace_mul_transpose
    {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (A.trace) ^ 2 ≤ (A.rank : ℝ) * (A * Aᵀ).trace := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hmain := sq_sum_mul_le_sq_opNorm_mul_rank_mul_sum_sq A (1 : Matrix n n ℝ)
  have htr : ∑ i : n, ∑ j : n, A i j * (1 : Matrix n n ℝ) i j = A.trace := by
    simp [Matrix.trace, Matrix.one_apply]
  have hsq : ∑ i : n, ∑ j : n, (A i j) ^ 2 = (A * Aᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hone : ‖(1 : Matrix n n ℝ)‖ ^ 2 ≤ 1 := by
    calc ‖(1 : Matrix n n ℝ)‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) Matrix.l2_opNorm_one_le 2
      _ = 1 := one_pow 2
  rw [htr, hsq] at hmain
  have hnonneg : 0 ≤ (A.rank : ℝ) * (A * Aᵀ).trace := by
    rw [← hsq]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc (A.trace) ^ 2
      ≤ ‖(1 : Matrix n n ℝ)‖ ^ 2 * (A.rank : ℝ) * (A * Aᵀ).trace := hmain
    _ = ‖(1 : Matrix n n ℝ)‖ ^ 2 * ((A.rank : ℝ) * (A * Aᵀ).trace) := by ring
    _ ≤ 1 * ((A.rank : ℝ) * (A * Aᵀ).trace) := mul_le_mul_of_nonneg_right hone hnonneg
    _ = (A.rank : ℝ) * (A * Aᵀ).trace := one_mul _

/-- **Symmetric trace-rank bound**: for every real symmetric matrix
$A \in M_{n \times n}(\mathbb{R})$,
$(\mathrm{tr}\,A)^2 \le \mathrm{rank}(A) \cdot \mathrm{tr}(A^2)$. -/
theorem sq_trace_le_rank_mul_trace_mul_self
    {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.trace) ^ 2 ≤ (A.rank : ℝ) * (A * A).trace := by
  simpa only [hA.eq] using sq_trace_le_rank_mul_trace_mul_transpose A

/-- Unit-diagonal trace-rank bound: if $A \in M_{n \times n}(\mathbb{R})$ is symmetric with unit
diagonal and off-diagonal entries bounded in modulus by $\theta$, then
$|n| \le \mathrm{rank}(A)\,\bigl(1 + (|n| - 1)\theta^2\bigr)$. -/
theorem card_le_rank_mul_one_add_offDiag_sq
    {n : Type*} [Fintype n] {A : Matrix n n ℝ} {θ : ℝ}
    (hA : A.IsSymm) (hdiag : ∀ i, A i i = 1) (hoff : ∀ i j, i ≠ j → |A i j| ≤ θ) :
    (Fintype.card n : ℝ) ≤ (A.rank : ℝ) * (1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2) := by
  classical
  by_cases hcard : Fintype.card n = 0
  · have hrank0 : A.rank = 0 := Nat.eq_zero_of_le_zero (hcard ▸ A.rank_le_card_width)
    simp [hcard, hrank0]
  have hNpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have htr : A.trace = (Fintype.card n : ℝ) := by
    simp [Matrix.trace, hdiag]
  have hAA : (A * A).trace ≤ (Fintype.card n : ℝ) * (1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2) := by
    have hdiag_sum : (A * A).trace = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : A j i = A i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hA.eq i) j
      rw [hsym, sq]
    rw [hdiag_sum]
    have hrow : ∀ i : n, ∑ j : n, (A i j) ^ 2 ≤ 1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, one_pow]
      have hoff_sum : ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2 ≤
          ∑ _j ∈ Finset.univ.erase i, θ ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [← sq_abs (A i j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hoff i j hne) 2
      have hcard_erase : ((Finset.univ.erase i).card : ℝ) = (Fintype.card n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub (Nat.pos_of_ne_zero hcard), Nat.cast_one]
      calc 1 + ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2
          ≤ 1 + ∑ _j ∈ Finset.univ.erase i, θ ^ 2 := add_le_add_right hoff_sum 1
        _ = 1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    calc ∑ i : n, ∑ j : n, (A i j) ^ 2
        ≤ ∑ _i : n, (1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (Fintype.card n : ℝ) * (1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmain := sq_trace_le_rank_mul_trace_mul_self hA
  rw [htr] at hmain
  have hprod : (Fintype.card n : ℝ) * (Fintype.card n : ℝ) ≤
      (Fintype.card n : ℝ) * ((A.rank : ℝ) * (1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2)) := by
    calc (Fintype.card n : ℝ) * (Fintype.card n : ℝ)
        = (Fintype.card n : ℝ) ^ 2 := (sq _).symm
      _ ≤ (A.rank : ℝ) * (A * A).trace := hmain
      _ ≤ (A.rank : ℝ) * ((Fintype.card n : ℝ) * (1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2)) :=
          mul_le_mul_of_nonneg_left hAA (Nat.cast_nonneg _)
      _ = (Fintype.card n : ℝ) * ((A.rank : ℝ) * (1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2)) := by
          ring
  exact le_of_mul_le_mul_left hprod hNpos

/-- Strict half-order rank lower bound: if $A \in M_{n \times n}(\mathbb{R})$ (with `n` nonempty)
is symmetric with unit diagonal and off-diagonal entries satisfying $|A_{i j}| \le \theta$ where
$\theta^2 \le 1 / |n|$, then $|n| / 2 < \mathrm{rank}(A)$. -/
theorem half_card_lt_rank_of_isSymm_diag_one
    {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ} {θ : ℝ}
    (hA : A.IsSymm) (hdiag : ∀ i, A i i = 1) (hoff : ∀ i j, i ≠ j → |A i j| ≤ θ)
    (hθ : θ ^ 2 ≤ 1 / (Fintype.card n : ℝ)) :
    (Fintype.card n : ℝ) / 2 < (A.rank : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hle := card_le_rank_mul_one_add_offDiag_sq hA hdiag hoff
  have hfactor : 1 + ((Fintype.card n : ℝ) - 1) * θ ^ 2 < 2 := by
    have h1 : ((Fintype.card n : ℝ) - 1) * θ ^ 2 ≤
        ((Fintype.card n : ℝ) - 1) * (1 / (Fintype.card n : ℝ)) :=
      mul_le_mul_of_nonneg_left hθ (sub_nonneg.mpr hNge1)
    have h2 : ((Fintype.card n : ℝ) - 1) * (1 / (Fintype.card n : ℝ)) =
        1 - 1 / (Fintype.card n : ℝ) := by
      field_simp [hNpos.ne']
    have hinv_pos : (0 : ℝ) < 1 / (Fintype.card n : ℝ) := one_div_pos.mpr hNpos
    linarith
  have hrank_pos : (0 : ℝ) < (A.rank : ℝ) := by
    by_contra h
    have h0 : (A.rank : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hle
    linarith
  have hlt : (Fintype.card n : ℝ) < (A.rank : ℝ) * 2 :=
    hle.trans_lt (mul_lt_mul_of_pos_left hfactor hrank_pos)
  linarith

end TraceRankBound

/-! ### 4. Entrywise (Hadamard) Power and Rank Bound -/

section EntrywisePow

/-- The entrywise (Hadamard) $t$-th power $M^{\circ t}$ of a matrix $M \in M_{m \times n}(R)$,
with entries $(M^{\circ t})_{i j} = (M_{i j})^t$. -/
def entrywisePow {m n R : Type*} [Monoid R] (M : Matrix m n R) (t : ℕ) : Matrix m n R :=
  Matrix.of fun i j ↦ (M i j) ^ t

/-- Definitional expansion of `Matrix.entrywisePow`. -/
theorem entrywisePow_def {m n R : Type*} [Monoid R] (M : Matrix m n R) (t : ℕ) :
    M.entrywisePow t = Matrix.of fun i j ↦ (M i j) ^ t :=
  rfl

/-- Entrywise evaluation of `Matrix.entrywisePow`. -/
@[simp, grind =]
theorem entrywisePow_apply {m n R : Type*} [Monoid R] (M : Matrix m n R) (t : ℕ) (i : m) (j : n) :
    M.entrywisePow t i j = (M i j) ^ t :=
  rfl

/-- The zeroth entrywise power of any matrix is the all-ones matrix. -/
@[simp, grind =]
theorem entrywisePow_zero {m n R : Type*} [Monoid R] (M : Matrix m n R) :
    M.entrywisePow 0 = Matrix.of fun _ _ ↦ (1 : R) := by
  ext i j
  simp

/-- The first entrywise power of any matrix is the matrix itself. -/
@[simp, grind =]
theorem entrywisePow_one {m n R : Type*} [Monoid R] (M : Matrix m n R) :
    M.entrywisePow 1 = M := by
  ext i j
  simp

/-- Transposition commutes with `Matrix.entrywisePow`. -/
@[simp, grind =]
theorem entrywisePow_transpose {m n R : Type*} [Monoid R] (M : Matrix m n R) (t : ℕ) :
    Mᵀ.entrywisePow t = (M.entrywisePow t)ᵀ := by
  ext i j
  rfl

/-- Entrywise powers preserve matrix symmetry. -/
theorem IsSymm.entrywisePow {n R : Type*} [Monoid R] {M : Matrix n n R}
    (hM : M.IsSymm) (t : ℕ) : (M.entrywisePow t).IsSymm := by
  rw [Matrix.IsSymm, ← entrywisePow_transpose, hM.eq]

/-- Reindexing via `Matrix.submatrix` commutes with `Matrix.entrywisePow`. -/
@[simp, grind =]
theorem entrywisePow_submatrix {m n m' n' R : Type*} [Monoid R]
    (M : Matrix m n R) (f : m' → m) (g : n' → n) (t : ℕ) :
    (M.submatrix f g).entrywisePow t = (M.entrywisePow t).submatrix f g := by
  ext i j
  rfl

/-- Scalar homogeneity of `Matrix.entrywisePow` over a commutative monoid. -/
@[simp, grind =]
theorem entrywisePow_smul {m n R : Type*} [CommMonoid R] (c : R) (M : Matrix m n R) (t : ℕ) :
    (c • M).entrywisePow t = c ^ t • M.entrywisePow t := by
  ext i j
  simp [mul_pow]

/-- Iterated entrywise powers multiply exponents: $(M^{\circ a})^{\circ b} = M^{\circ (a b)}$. -/
theorem entrywisePow_mul_exp {m n R : Type*} [Monoid R] (M : Matrix m n R) (a b : ℕ) :
    (M.entrywisePow a).entrywisePow b = M.entrywisePow (a * b) := by
  ext i j
  simp [pow_mul]

/-- **Entrywise (Hadamard) power rank bound**: over any field $K$, for any matrix
$M \in M_{m \times n}(K)$ (with `n` finite) and every $t \in \mathbb{N}$,
$$
  \mathrm{rank}(M^{\circ t}) \le \binom{\mathrm{rank}(M) + t - 1}{t}.
$$ -/
theorem rank_entrywisePow_le_choose {K m n : Type*} [Field K] [Finite n]
    (M : Matrix m n K) (t : ℕ) :
    (M.entrywisePow t).rank ≤ (M.rank + t - 1).choose t := by
  classical
  obtain ⟨L, R, hM⟩ := M.exists_eq_mul_fin_rank
  let r := M.rank
  let toSym : (Fin t → Fin r) → Sym (Fin r) t := fun g ↦
    ⟨(Finset.univ : Finset (Fin t)).val.map g, by simp⟩
  let fiberCard (s : Sym (Fin r) t) : K :=
    ((Finset.univ.filter fun g : Fin t → Fin r ↦ toSym g = s).card : K)
  let L' : Matrix m (Sym (Fin r) t) K := Matrix.of fun i s ↦
    fiberCard s * (s.val.map fun l ↦ L i l).prod
  let R' : Matrix (Sym (Fin r) t) n K := Matrix.of fun s j ↦
    (s.val.map fun l ↦ R l j).prod
  have hfac : M.entrywisePow t = L' * R' := by
    ext i j
    rw [entrywisePow_apply, hM, Matrix.mul_apply, Matrix.mul_apply]
    have hpow : (∑ l : Fin r, L i l * R l j) ^ t =
        ∑ g : Fin t → Fin r, ∏ a : Fin t, (L i (g a) * R (g a) j) := by
      simpa only [Fintype.piFinset_univ] using
        Finset.sum_pow' (Finset.univ : Finset (Fin r)) (fun l ↦ L i l * R l j) t
    rw [hpow]
    have hsplit : ∀ g : Fin t → Fin r,
        ∏ a : Fin t, (L i (g a) * R (g a) j) =
          ((toSym g).val.map fun l ↦ L i l).prod * ((toSym g).val.map fun l ↦ R l j).prod := by
      intro g
      rw [Finset.prod_mul_distrib]
      congr 1
      · change ((Finset.univ : Finset (Fin t)).val.map fun a ↦ L i (g a)).prod = _
        simp [toSym, Function.comp_def]
      · change ((Finset.univ : Finset (Fin t)).val.map fun a ↦ R (g a) j).prod = _
        simp [toSym, Function.comp_def]
    simp_rw [hsplit]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Sym (Fin r) t)))
      (g := toSym) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin t → Fin r ↦ toSym g = s),
        ((toSym g).val.map fun l ↦ L i l).prod * ((toSym g).val.map fun l ↦ R l j).prod =
          (s.val.map fun l ↦ L i l).prod * (s.val.map fun l ↦ R l j).prod := by
      intro g hg
      rw [(Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    simp only [L', R', Matrix.of_apply, fiberCard, mul_assoc]
  rw [hfac]
  calc (L' * R').rank ≤ L'.rank := Matrix.rank_mul_le_left L' R'
    _ ≤ Fintype.card (Sym (Fin r) t) := L'.rank_le_card_width
    _ = (r + t - 1).choose t := by rw [Sym.card_sym_eq_choose, Fintype.card_fin]

end EntrywisePow

/-! ### 5. Alon's Perturbed-Identity Rank Lower Bound -/

section AlonPerturbedIdentity

/-- Auxiliary parameter $\beta(\varepsilon)$ in Alon's perturbed-identity rank lower bound:
for $\lambda = \ln(1/\varepsilon)$, $\beta(\varepsilon) = 1$ if $\lambda \ge \ln(2e)$ and
$\beta(\varepsilon) = \lambda / \bigl(2 \ln(2e / \lambda)\bigr)$ otherwise. -/
noncomputable def alonBeta (ε : ℝ) : ℝ :=
  if Real.log (2 * Real.exp 1) ≤ Real.log (1 / ε) then 1
  else Real.log (1 / ε) / (2 * Real.log (2 * Real.exp 1 / Real.log (1 / ε)))

/-- Definitional expansion of `Matrix.alonBeta`. -/
theorem alonBeta_def (ε : ℝ) :
    alonBeta ε =
      if Real.log (2 * Real.exp 1) ≤ Real.log (1 / ε) then 1
      else Real.log (1 / ε) / (2 * Real.log (2 * Real.exp 1 / Real.log (1 / ε))) :=
  rfl

/-- Explicit logarithmic coefficient $c(\varepsilon) = \beta(\varepsilon) / (2 \ln(1/\varepsilon))$
in Alon's perturbed-identity rank lower bound. -/
noncomputable def alonConst (ε : ℝ) : ℝ :=
  alonBeta ε / (2 * Real.log (1 / ε))

/-- Definitional expansion of `Matrix.alonConst`. -/
theorem alonConst_def (ε : ℝ) :
    alonConst ε = alonBeta ε / (2 * Real.log (1 / ε)) :=
  rfl

/-- In the small-perturbation regime $\ln(2e) \le \ln(1/\varepsilon)$, `alonBeta ε = 1`. -/
theorem alonBeta_eq_one_of_le {ε : ℝ} (h : Real.log (2 * Real.exp 1) ≤ Real.log (1 / ε)) :
    alonBeta ε = 1 := by
  simp only [alonBeta_def, h, ↓reduceIte]

/-- In the large-perturbation regime $\ln(1/\varepsilon) < \ln(2e)$, `alonBeta ε` equals
$\ln(1/\varepsilon) / \bigl(2 \ln(2e / \ln(1/\varepsilon))\bigr)$. -/
theorem alonBeta_eq_of_lt {ε : ℝ} (h : Real.log (1 / ε) < Real.log (2 * Real.exp 1)) :
    alonBeta ε = Real.log (1 / ε) / (2 * Real.log (2 * Real.exp 1 / Real.log (1 / ε))) := by
  simp only [alonBeta_def, not_le.mpr h, ↓reduceIte]

private lemma log_two_mul_exp_one_lt_two : Real.log (2 * Real.exp 1) < 2 := by
  have hexp : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog2 : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp
      _ = 1 := Real.log_exp 1
  rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  linarith

private lemma one_lt_log_two_mul_exp_div {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < Real.log (2 * Real.exp 1)) :
    1 < Real.log (2 * Real.exp 1 / lam) := by
  have hlam2 : lam < 2 := hlam.trans log_two_mul_exp_one_lt_two
  have hexp_lt : Real.exp 1 < 2 * Real.exp 1 / lam := by
    rw [lt_div_iff₀ hlam0]
    nlinarith [Real.exp_pos 1]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (2 * Real.exp 1 / lam) := Real.log_lt_log (Real.exp_pos 1) hexp_lt

/-- For every $0 < \varepsilon < 1$, `Matrix.alonBeta ε` is strictly positive. -/
theorem alonBeta_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < alonBeta ε := by
  have hlam0 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).mpr hε₁)
  by_cases h : Real.log (2 * Real.exp 1) ≤ Real.log (1 / ε)
  · rw [alonBeta_eq_one_of_le h]
    exact zero_lt_one
  · rw [alonBeta_eq_of_lt (not_le.mp h)]
    have hΛ : 1 < Real.log (2 * Real.exp 1 / Real.log (1 / ε)) :=
      one_lt_log_two_mul_exp_div hlam0 (not_le.mp h)
    positivity

/-- For every $0 < \varepsilon < 1$, `Matrix.alonBeta ε ≤ 1`. -/
theorem alonBeta_le_one {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : alonBeta ε ≤ 1 := by
  have hlam0 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).mpr hε₁)
  by_cases h : Real.log (2 * Real.exp 1) ≤ Real.log (1 / ε)
  · rw [alonBeta_eq_one_of_le h]
  · have hlt : Real.log (1 / ε) < Real.log (2 * Real.exp 1) := not_le.mp h
    rw [alonBeta_eq_of_lt hlt]
    have hΛ : 1 < Real.log (2 * Real.exp 1 / Real.log (1 / ε)) :=
      one_lt_log_two_mul_exp_div hlam0 hlt
    have hlam2 : Real.log (1 / ε) < 2 := hlt.trans log_two_mul_exp_one_lt_two
    rw [div_le_one (by positivity)]
    linarith

/-- Key logarithmic inequality for `Matrix.alonBeta`: for $0 < \varepsilon < 1$,
$\beta(\varepsilon) \ln(2e / \beta(\varepsilon)) \le \ln(1 / \varepsilon)$. -/
theorem alonBeta_mul_log_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    alonBeta ε * Real.log (2 * Real.exp 1 / alonBeta ε) ≤ Real.log (1 / ε) := by
  set lam : ℝ := Real.log (1 / ε)
  have hlam0 : 0 < lam := Real.log_pos ((one_lt_div hε₀).mpr hε₁)
  by_cases h : Real.log (2 * Real.exp 1) ≤ lam
  · rw [alonBeta_eq_one_of_le h, one_mul, div_one]
    exact h
  · have hlt : lam < Real.log (2 * Real.exp 1) := not_le.mp h
    set Λ : ℝ := Real.log (2 * Real.exp 1 / lam)
    have hΛ : 1 < Λ := one_lt_log_two_mul_exp_div hlam0 hlt
    have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
    have hβ : alonBeta ε = lam / (2 * Λ) := alonBeta_eq_of_lt hlt
    have hratio : 2 * Real.exp 1 / alonBeta ε = (2 * Real.exp 1 / lam) * (2 * Λ) := by
      rw [hβ]
      field_simp [hlam0.ne', hΛpos.ne']
    have hlog_ratio : Real.log (2 * Real.exp 1 / alonBeta ε) = Λ + Real.log (2 * Λ) := by
      rw [hratio, Real.log_mul (by positivity) (by positivity)]
    have hlog2Λ : Real.log (2 * Λ) ≤ Λ := by
      rw [Real.log_mul (by norm_num) hΛpos.ne']
      have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log Λ ≤ Λ - 1 := Real.log_le_sub_one_of_pos hΛpos
      linarith
    rw [hlog_ratio, hβ]
    calc (lam / (2 * Λ)) * (Λ + Real.log (2 * Λ))
        ≤ (lam / (2 * Λ)) * (Λ + Λ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = lam := by field_simp [hΛpos.ne']; ring

/-- For every $0 < \varepsilon < 1$, `Matrix.alonConst ε` is strictly positive. -/
theorem alonConst_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < alonConst ε := by
  have hlam0 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).mpr hε₁)
  have hβ0 : 0 < alonBeta ε := alonBeta_pos hε₀ hε₁
  rw [alonConst_def]
  positivity

/-- Explicit simplified formula for `Matrix.alonConst` in the regime $1/(2e) < \varepsilon < 1$:
$c(\varepsilon) = 1 / \bigl(4 \ln(2e / \ln(1 / \varepsilon))\bigr)$. -/
theorem alonConst_eq_of_gt_inv_two_exp {ε : ℝ}
    (hε₀ : 1 / (2 * Real.exp 1) < ε) (hε₁ : ε < 1) :
    alonConst ε = 1 / (4 * Real.log (2 * Real.exp 1 / Real.log (1 / ε))) := by
  have hεpos : 0 < ε := lt_trans (by positivity) hε₀
  have hlam0 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hεpos).mpr hε₁)
  have hinv_lt : 1 / ε < 2 * Real.exp 1 := by
    rw [div_lt_iff₀ hεpos]
    have hmul := (div_lt_iff₀ (show (0 : ℝ) < 2 * Real.exp 1 by positivity)).mp hε₀
    linarith
  have hlt : Real.log (1 / ε) < Real.log (2 * Real.exp 1) :=
    Real.log_lt_log (one_div_pos.mpr hεpos) hinv_lt
  have hΛ : 0 < Real.log (2 * Real.exp 1 / Real.log (1 / ε)) :=
    zero_lt_one.trans (one_lt_log_two_mul_exp_div hlam0 hlt)
  rw [alonConst_def, alonBeta_eq_of_lt hlt]
  field_simp [hlam0.ne', hΛ.ne']
  ring

private lemma choose_le_exp_mul_div_pow (N k : ℕ) (hk : 0 < k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    Nat.choose_le_pow_div k N
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hrew : (N : ℝ) ^ k / (k.factorial : ℝ) =
      ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]
    field_simp [hkpos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  calc (N.choose k : ℝ)
      ≤ ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := hrew ▸ h1
    _ ≤ ((N : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]
        congr 1
        ring

private lemma mul_log_exp_div_mono {a x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hya : y ≤ a) :
    x * Real.log (a * Real.exp 1 / x) ≤ y * Real.log (a * Real.exp 1 / y) := by
  have hy : 0 < y := hx.trans_le hxy
  have ha : 0 < a := hy.trans_le hya
  have hlogx : Real.log (a * Real.exp 1 / x) =
      1 + Real.log (a / y) + Real.log (y / x) := by
    have heq : a * Real.exp 1 / x = Real.exp 1 * (a / y) * (y / x) := by
      field_simp [hx.ne', hy.ne']
    rw [heq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hlogy : Real.log (a * Real.exp 1 / y) = 1 + Real.log (a / y) := by
    have heq : a * Real.exp 1 / y = Real.exp 1 * (a / y) := by
      field_simp [hy.ne']
    rw [heq, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have h1 : 0 ≤ Real.log (a / y) := Real.log_nonneg ((one_le_div hy).mpr hya)
  have h2 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h3 : x * Real.log (y / x) ≤ y - x := by
    calc x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h2 hx.le
      _ = y - x := by field_simp [hx.ne']
  rw [hlogx, hlogy]
  nlinarith

/-- **Alon's perturbed-identity rank lower bound (general finite index type)**:
let $M \in M_{\iota \times \iota}(\mathbb{R})$ be symmetric with $M_{i i} = 1$ and
$|M_{i j}| \le \varepsilon$ for $i \neq j$, where $0 < \varepsilon < 1$ and
$4 / \varepsilon^2 \le |\iota|$. Then
$1 + c(\varepsilon)\,\ln |\iota| < \mathrm{rank}(M)$. -/
theorem alon_perturbed_identity_rank_gt_card
    {ι : Type*} [Fintype ι] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hn : (4 : ℝ) / ε ^ 2 ≤ (Fintype.card ι : ℝ))
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hdiag : ∀ i, M i i = 1)
    (hoff : ∀ i j, i ≠ j → |M i j| ≤ ε) :
    1 + alonConst ε * Real.log (Fintype.card ι : ℝ) < (M.rank : ℝ) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hεsq_lt : ε ^ 2 < 1 := by nlinarith
  have hNgt4 : (4 : ℝ) < N := by
    have h4lt : (4 : ℝ) < 4 / ε ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hε₀)]
      nlinarith
    exact h4lt.trans_le hn
  have hNpos : (0 : ℝ) < N := by linarith
  have hNgt1 : (1 : ℝ) < N := by linarith
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hNpos)
  set lam : ℝ := Real.log (1 / ε)
  have hlam0 : 0 < lam := Real.log_pos ((one_lt_div hε₀).mpr hε₁)
  set β : ℝ := alonBeta ε
  have hβ0 : 0 < β := alonBeta_pos hε₀ hε₁
  have hβ1 : β ≤ 1 := alonBeta_le_one hε₀ hε₁
  have hlogN_pos : 0 < Real.log N := Real.log_pos hNgt1
  set t : ℕ := Nat.ceil (Real.log N / (2 * lam))
  have ht_ge : Real.log N / (2 * lam) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_pos : 0 < t := Nat.ceil_pos.mpr (div_pos hlogN_pos (by positivity))
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have ht_lt : (t : ℝ) < Real.log N / (2 * lam) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogN_pos.le (by positivity))
  have hεpow : (ε ^ t) ^ 2 ≤ 1 / N := by
    have hlogε : Real.log ε = -lam := by
      simp only [lam, one_div, Real.log_inv, neg_neg]
    have h2t : Real.log N ≤ 2 * (t : ℝ) * lam := by
      have := (div_le_iff₀ (show (0 : ℝ) < 2 * lam by positivity)).mp ht_ge
      linarith
    have hexp_eq : (ε ^ t) ^ 2 = Real.exp (-(2 * (t : ℝ) * lam)) := by
      rw [← pow_mul, ← Real.exp_log hε₀, ← Real.exp_natCast_mul, hlogε]
      congr 1
      push_cast
      ring
    rw [hexp_eq, show (1 : ℝ) / N = Real.exp (-Real.log N) by
      rw [Real.exp_neg, Real.exp_log hNpos, one_div]]
    exact Real.exp_le_exp.mpr (by linarith)
  have hA_rank : N / 2 < ((M.entrywisePow t).rank : ℝ) :=
    half_card_lt_rank_of_isSymm_diag_one (hM.entrywisePow t)
      (fun i ↦ by simp [hdiag i])
      (fun i j hij ↦ by
        rw [entrywisePow_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hoff i j hij) t)
      hεpow
  have hchoose_gt : N / 2 < (((M.rank + t - 1).choose t : ℕ) : ℝ) :=
    hA_rank.trans_le (Nat.cast_le.mpr (rank_entrywisePow_le_choose M t))
  have hr_ge2 : 2 ≤ M.rank := by
    by_contra hlt
    have hr_le1 : M.rank ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le1 with h0 | h1
    · have hch0 : (M.rank + t - 1).choose t = 0 := by
        rw [h0, zero_add]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, Nat.cast_zero] at hchoose_gt
      linarith
    · have hch1 : (M.rank + t - 1).choose t = 1 := by
        rw [h1, show 1 + t - 1 = t by omega, Nat.choose_self]
      rw [hch1, Nat.cast_one] at hchoose_gt
      linarith
  set m : ℕ := M.rank - 1
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hchoose_eq : (M.rank + t - 1).choose t = (m + t).choose m := by
    have hidx : M.rank + t - 1 = m + t := by omega
    rw [hidx, add_comm m t, Nat.choose_symm_add]
  have hm_gt : β * (t : ℝ) < (m : ℝ) := by
    by_contra hle
    have hm_le : (m : ℝ) ≤ β * (t : ℝ) := not_lt.mp hle
    have hm_le_t : (m : ℝ) ≤ (t : ℝ) :=
      hm_le.trans (mul_le_of_le_one_left ht_rpos.le hβ1)
    have hch_bound : (((m + t).choose m : ℕ) : ℝ) ≤
        (2 * Real.exp 1 * (t : ℝ) / (m : ℝ)) ^ m := by
      calc (((m + t).choose m : ℕ) : ℝ)
          ≤ (Real.exp 1 * ((m + t : ℕ) : ℝ) / (m : ℝ)) ^ m :=
            choose_le_exp_mul_div_pow (m + t) m hm_pos
        _ ≤ (2 * Real.exp 1 * (t : ℝ) / (m : ℝ)) ^ m := by
            refine pow_le_pow_left₀ (by positivity) ?_ m
            rw [Nat.cast_add]
            have : Real.exp 1 * ((m : ℝ) + (t : ℝ)) ≤ 2 * Real.exp 1 * (t : ℝ) := by
              nlinarith [Real.exp_pos 1]
            exact div_le_div_of_nonneg_right this hm_rpos.le
    have hN2_lt : N / 2 < (2 * Real.exp 1 * (t : ℝ) / (m : ℝ)) ^ m := by
      rw [hchoose_eq] at hchoose_gt
      exact hchoose_gt.trans_le hch_bound
    have hlog_lt : Real.log (N / 2) < (m : ℝ) * Real.log (2 * Real.exp 1 * (t : ℝ) / (m : ℝ)) := by
      have h1 := Real.log_lt_log (by positivity) hN2_lt
      rwa [Real.log_pow] at h1
    have hmono : (m : ℝ) * Real.log (2 * Real.exp 1 * (t : ℝ) / (m : ℝ)) ≤
        (β * (t : ℝ)) * Real.log (2 * Real.exp 1 / β) := by
      have h := mul_log_exp_div_mono (a := 2 * (t : ℝ)) hm_rpos hm_le (by nlinarith)
      have hL : 2 * (t : ℝ) * Real.exp 1 / (m : ℝ) = 2 * Real.exp 1 * (t : ℝ) / (m : ℝ) := by ring
      have hR : 2 * (t : ℝ) * Real.exp 1 / (β * (t : ℝ)) = 2 * Real.exp 1 / β := by
        field_simp [ht_rpos.ne', hβ0.ne']
      rwa [hL, hR] at h
    have hlam_t : (β * (t : ℝ)) * Real.log (2 * Real.exp 1 / β) ≤ lam * (t : ℝ) := by
      have hβlog := alonBeta_mul_log_le hε₀ hε₁
      calc (β * (t : ℝ)) * Real.log (2 * Real.exp 1 / β)
          = (β * Real.log (2 * Real.exp 1 / β)) * (t : ℝ) := by ring
        _ ≤ lam * (t : ℝ) := mul_le_mul_of_nonneg_right hβlog ht_rpos.le
    have hlam_t_lt : lam * (t : ℝ) < Real.log N / 2 + lam := by
      have hmul := mul_lt_mul_of_pos_left ht_lt hlam0
      have hsimp : lam * (Real.log N / (2 * lam) + 1) = Real.log N / 2 + lam := by
        field_simp [hlam0.ne']
      linarith
    have hlog_final : Real.log N < Real.log (4 / ε ^ 2) := by
      have h1 : Real.log (N / 2) < Real.log N / 2 + lam :=
        hlog_lt.trans_le (hmono.trans hlam_t) |>.trans hlam_t_lt
      rw [Real.log_div hNpos.ne' (by norm_num)] at h1
      have hlog4 : Real.log (4 / ε ^ 2) = 2 * Real.log 2 + 2 * lam := by
        have heq : (4 : ℝ) / ε ^ 2 = (2 : ℝ) ^ 2 * (1 / ε) ^ 2 := by
          field_simp [hε₀.ne']
          norm_num
        rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
        norm_num [lam]
      linarith
    have hN_lt : N < 4 / ε ^ 2 :=
      (Real.log_lt_log_iff hNpos (by positivity)).mp hlog_final
    linarith
  have hm_cast : (m : ℝ) = (M.rank : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hconst_le : alonConst ε * Real.log N ≤ β * (t : ℝ) := by
    rw [alonConst_def]
    calc β / (2 * lam) * Real.log N = β * (Real.log N / (2 * lam)) := by ring
      _ ≤ β * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge hβ0.le
  linarith

/-- **Alon's perturbed-identity rank lower bound on `Fin n`**:
if $0 < \varepsilon < 1$, $4 / \varepsilon^2 \le n$, and $M \in M_{n \times n}(\mathbb{R})$ is
symmetric with unit diagonal and off-diagonal entries $|M_{i j}| \le \varepsilon$, then
$1 + c(\varepsilon)\,\ln n < \mathrm{rank}(M)$. -/
theorem alon_perturbed_identity_rank_gt
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {n : ℕ} (hn : (4 : ℝ) / ε ^ 2 ≤ (n : ℝ))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hdiag : ∀ i, M i i = 1)
    (hoff : ∀ i j, i ≠ j → |M i j| ≤ ε) :
    1 + alonConst ε * Real.log (n : ℝ) < (M.rank : ℝ) := by
  simpa only [Fintype.card_fin] using
    alon_perturbed_identity_rank_gt_card hε₀ hε₁ (by simpa only [Fintype.card_fin] using hn)
      hM hdiag hoff

end AlonPerturbedIdentity

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial Sylvester Hadamard witness on `Fin 4`: $H_2 \in M_{4 \times 4}(\mathbb{R})$ is
symmetric and Hadamard of rank $4$, and its $(1/2)$-approximate rank satisfies
$3 \le \mathrm{rk}_{1/2}(H_2)$. -/
theorem exists_sylvesterMatrix_approxRank_witness :
    (sylvesterMatrix 2).IsSymm ∧ (sylvesterMatrix 2).IsHadamard ∧
      (sylvesterMatrix 2).rank = 4 ∧ 3 ≤ (sylvesterMatrix 2).approxRank (1 / 2) := by
  refine ⟨isSymm_sylvesterMatrix 2, isHadamard_sylvesterMatrix 2,
    by simpa using rank_sylvesterMatrix 2, ?_⟩
  have h := one_sub_sq_mul_card_le_approxRank_of_isHadamard
    (isHadamard_sylvesterMatrix 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  norm_num [Fintype.card_fin] at h
  exact h

/-- Sharpness witness for `Matrix.rank_entrywisePow_le_choose` on $3 \times 3$ real matrices:
the matrix $M_{i j} = i + j$ has $\mathrm{rank}(M) = 2$, while its entrywise square
$M^{\circ 2}$ attains the upper bound $\mathrm{rank}(M^{\circ 2}) = 3 = \binom{2 + 2 - 1}{2}$. -/
theorem exists_entrywisePow_rank_increase_witness :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M.rank = 2 ∧ (M.entrywisePow 2).rank = 3 ∧
        (M.entrywisePow 2).rank = (M.rank + 2 - 1).choose 2 := by
  let x : Fin 3 → ℝ := fun i ↦ (i.val : ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ x i + x j
  have hM_le2 : M.rank ≤ 2 := by
    have hdecomp : M = Matrix.vecMulVec x (fun _ ↦ 1) + Matrix.vecMulVec (fun _ ↦ 1) x := by
      ext i j
      simp [M, Matrix.vecMulVec_apply]
    rw [hdecomp]
    exact (Matrix.rank_add_le _ _).trans
      (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _))
  have hM_ge2 : 2 ≤ M.rank := by
    let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by omega)
    have hsub : (M.submatrix e e).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [M, x, e]
    exact (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := M) (p := 2)).mpr ⟨e, e, hsub⟩
  have hM_rank : M.rank = 2 := le_antisymm hM_le2 hM_ge2
  have hM2_det : (M.entrywisePow 2).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [M, x]
  have hM2_rank : (M.entrywisePow 2).rank = 3 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hM2_det
  refine ⟨M, hM_rank, hM2_rank, ?_⟩
  rw [hM_rank, hM2_rank]
  decide

/-- Nontrivial witness for `Matrix.alon_perturbed_identity_rank_gt` on `Fin 16` with
$\varepsilon = 1/2$: the non-diagonal symmetric matrix with diagonal $1$ and off-diagonal $1/4$
satisfies all hypotheses and the strict logarithmic rank lower bound. -/
theorem exists_alon_perturbed_identity_witness :
    ∃ M : Matrix (Fin 16) (Fin 16) ℝ,
      M.IsSymm ∧ (∀ i, M i i = 1) ∧ (∀ i j, i ≠ j → M i j ≠ 0 ∧ |M i j| ≤ (1 / 2 : ℝ)) ∧
        1 + alonConst (1 / 2) * Real.log (16 : ℝ) < (M.rank : ℝ) := by
  let M : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 4
  have hsym : M.IsSymm := by
    ext i j
    simp [M, eq_comm]
  have hdiag : ∀ i : Fin 16, M i i = 1 := fun i ↦ by simp [M]
  have hoff : ∀ i j : Fin 16, i ≠ j → M i j ≠ 0 ∧ |M i j| ≤ (1 / 2 : ℝ) := fun i j hij ↦ by
    simp [M, hij]
    norm_num
  refine ⟨M, hsym, hdiag, hoff, ?_⟩
  exact alon_perturbed_identity_rank_gt (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (4 : ℝ) / (1 / 2) ^ 2 ≤ (16 : ℝ))
    hsym hdiag fun i j hij ↦ (hoff i j hij).2

end Witnesses

end Matrix
