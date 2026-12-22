/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SymmetricScaling
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Positive Stochastic Matrices, Peripheral Perron–Frobenius Simplicity, and Spectral-Gap Powers

This module develops the theory of unistochastic matrices, multipartite Kronecker preservation of
doubly stochastic and strictly positive matrices, peripheral Perron–Frobenius simplicity for
strictly positive row-stochastic and doubly stochastic matrices over `ℂ`, and quantitative
exponential power convergence via rank-one bi-orthogonal spectral deflation in the `L²` operator
`C*`-norm on `Matrix N N ℂ`, all under standard Lean axioms.

## Main definitions

* `Matrix.unistochastic`: the real matrix of squared entrywise moduli `‖U i j‖ ^ 2` associated with
  a complex matrix `U : Matrix m n ℂ`.

## Main results

* `Matrix.isDoublyStochastic_unistochastic`: `unistochastic U` is doubly stochastic whenever `U` is
  unitary.
* `Matrix.unistochastic_kronecker`, `Matrix.unistochastic_piKronecker`,
  `Matrix.IsDoublyStochastic.kronecker`, `Matrix.IsDoublyStochastic.piKronecker`,
  `Matrix.kronecker_pos`, `Matrix.piKronecker_pos`, `Matrix.piKronecker_mem_unitaryGroup`:
  compatibility of `unistochastic`, double stochasticity, strict positivity, and unitarity with
  binary and multipartite Kronecker products.
* `Matrix.norm_le_one_of_rowStochastic_mulVec_eq_smul`,
  `Matrix.eq_one_and_const_of_pos_rowStochastic_mulVec`,
  `Matrix.IsDoublyStochastic.eq_one_and_const_of_pos_mulVec`,
  `Matrix.IsDoublyStochastic.eq_one_and_const_of_pos_conjTranspose_mulVec`,
  `Matrix.IsDoublyStochastic.eq_one_and_const_of_pos_vecMul`: peripheral Perron–Frobenius
  simplicity for strictly positive row-stochastic and doubly stochastic matrices.
* `Matrix.peripheral_mulVec_of_conjTranspose`, `Matrix.pow_eq_smul_vecMulVec_star_add_pow_sub`,
  `Matrix.spectralRadius_sub_smul_vecMulVec_star_lt`, `Matrix.exists_pow_sub_vecMulVec_norm_le`,
  `Matrix.IsDoublyStochastic.exists_pow_sub_uniform_norm_le`: rank-one bi-orthogonal spectral
  deflation and quantitative exponential convergence of matrix powers.

## References

* O. Perron, *Zur Theorie der Matrices*, Math. Ann. 64 (1907), 248–263,
  `doi:10.1007/bf01449896`.
* A. Horn, *Doubly Stochastic Matrices and the Diagonal of a Rotation Matrix*, Amer. J. Math. 76
  (1954), 620–630, `doi:10.2307/2372705`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics 9, SIAM, Philadelphia, 1994, `doi:10.1137/1.9781611971262`.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, New York, 1997,
  `doi:10.1007/978-1-4612-0653-8`, ISBN `978-0-387-94846-1`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
* Alessandro Foligno, Bruno Bertini, *Entanglement of Disjoint Intervals in Dual-Unitary
  Circuits: Exact Results*, arXiv:2408.16750 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter
open scoped ComplexOrder ENNReal Kronecker Matrix.Norms.L2Operator NNReal Topology

namespace Matrix

/-! ### 1. Unistochastic matrices and multipartite Kronecker preservation -/
section Unistochastic

/-- The real matrix of squared entrywise moduli `‖U i j‖ ^ 2` associated with a complex matrix
`U : Matrix m n ℂ`; when `U` is unitary, `unistochastic U` is doubly stochastic. -/
def unistochastic {m n : Type*} (U : Matrix m n ℂ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ‖U i j‖ ^ 2

/-- Definitional expansion of `Matrix.unistochastic`. -/
theorem unistochastic_def {m n : Type*} (U : Matrix m n ℂ) :
    unistochastic U = Matrix.of fun i j ↦ ‖U i j‖ ^ 2 := by rfl

/-- Entrywise formula for `Matrix.unistochastic`. -/
@[simp, grind =] theorem unistochastic_apply {m n : Type*} (U : Matrix m n ℂ) (i : m) (j : n) :
    unistochastic U i j = ‖U i j‖ ^ 2 := by rfl

/-- Every entry of `unistochastic U` is nonnegative. -/
theorem unistochastic_nonneg {m n : Type*} (U : Matrix m n ℂ) (i : m) (j : n) :
    0 ≤ unistochastic U i j := by rw [unistochastic_apply]; exact sq_nonneg ‖U i j‖

/-- An entry of `unistochastic U` is strictly positive if and only if the corresponding entry of
`U` is nonzero. -/
theorem unistochastic_pos_iff {m n : Type*} (U : Matrix m n ℂ) (i : m) (j : n) :
    0 < unistochastic U i j ↔ U i j ≠ 0 := by
  rw [unistochastic_apply, sq_pos_iff, norm_ne_zero_iff]

/-- `unistochastic` maps the conjugate transpose to the transpose. -/
@[simp] theorem unistochastic_conjTranspose {m n : Type*} (U : Matrix m n ℂ) :
    unistochastic Uᴴ = (unistochastic U)ᵀ := by ext j i; simp [unistochastic_apply]

/-- `unistochastic` commutes with matrix transposition. -/
@[simp] theorem unistochastic_transpose {m n : Type*} (U : Matrix m n ℂ) :
    unistochastic Uᵀ = (unistochastic U)ᵀ := by ext j i; simp [unistochastic_apply]

/-- `unistochastic` fixes the identity matrix. -/
@[simp] theorem unistochastic_one {n : Type*} [DecidableEq n] :
    unistochastic (1 : Matrix n n ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [unistochastic_apply, Matrix.one_apply, h]

/-- For every unitary matrix `U ∈ Matrix.unitaryGroup n ℂ`, `unistochastic U` is doubly
stochastic. -/
theorem isDoublyStochastic_unistochastic {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    (unistochastic U).IsDoublyStochastic := by
  obtain ⟨hstarU, hUstar⟩ := Unitary.mem_iff.mp hU
  rw [isDoublyStochastic_iff]
  refine ⟨unistochastic_nonneg U, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hrow := congrArg Complex.re (congrFun₂ hUstar i i)
    have hterm : ∀ k : n, (U i k * star (U i k)).re = unistochastic U i k := fun k ↦ by
      rw [unistochastic_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      hterm, Matrix.one_apply_eq, Complex.one_re] at hrow
    exact hrow
  · have hcol := congrArg Complex.re (congrFun₂ hstarU j j)
    have hterm : ∀ k : n, (star (U k j) * U k j).re = unistochastic U k j := fun k ↦ by
      rw [unistochastic_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      hterm, Matrix.one_apply_eq, Complex.one_re] at hcol
    exact hcol

/-- Taking entrywise squared moduli commutes with binary Kronecker products. -/
theorem unistochastic_kronecker {m₁ n₁ m₂ n₂ : Type*}
    (U : Matrix m₁ n₁ ℂ) (V : Matrix m₂ n₂ ℂ) :
    unistochastic (U ⊗ₖ V) = unistochastic U ⊗ₖ unistochastic V := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [unistochastic_apply, kroneckerMap_apply, mul_pow]

/-- Taking entrywise squared moduli commutes with multipartite `piKronecker` products. -/
theorem unistochastic_piKronecker {ι : Type*} {α : ι → Type*} [Fintype ι]
    (U : ∀ i, Matrix (α i) (α i) ℂ) :
    unistochastic (piKronecker U) = piKronecker fun i ↦ unistochastic (U i) := by
  ext σ τ; simp [unistochastic_apply, piKronecker_apply, norm_prod, Finset.prod_pow]

/-- The binary Kronecker product of two doubly stochastic matrices is doubly stochastic. -/
theorem IsDoublyStochastic.kronecker {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : P.IsDoublyStochastic) (hQ : Q.IsDoublyStochastic) :
    (P ⊗ₖ Q).IsDoublyStochastic := by
  rw [isDoublyStochastic_iff]
  refine ⟨fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ mul_nonneg (hP.nonneg i₁ j₁) (hQ.nonneg i₂ j₂),
    fun ⟨i₁, i₂⟩ ↦ ?_, fun ⟨j₁, j₂⟩ ↦ ?_⟩
  · simp only [kroneckerMap_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
      hP.rowSum_eq_one, hQ.rowSum_eq_one, mul_one]
  · simp only [kroneckerMap_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
      hQ.colSum_eq_one, mul_one, hP.colSum_eq_one]

/-- The multipartite `piKronecker` product of doubly stochastic site matrices is doubly
stochastic. -/
theorem IsDoublyStochastic.piKronecker {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] {P : ∀ i, Matrix (α i) (α i) ℝ} (hP : ∀ i, (P i).IsDoublyStochastic) :
    (Matrix.piKronecker P).IsDoublyStochastic := by
  rw [isDoublyStochastic_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ; rw [piKronecker_apply]
    exact Finset.prod_nonneg fun i _ ↦ (hP i).nonneg (σ i) (τ i)
  · intro σ; simp only [piKronecker_apply, ← Fintype.prod_sum fun i b ↦ P i (σ i) b]
    exact Finset.prod_eq_one fun i _ ↦ (hP i).rowSum_eq_one (σ i)
  · intro τ; simp only [piKronecker_apply, ← Fintype.prod_sum fun i a ↦ P i a (τ i)]
    exact Finset.prod_eq_one fun i _ ↦ (hP i).colSum_eq_one (τ i)

/-- The binary Kronecker product of entrywise strictly positive real matrices is entrywise
strictly positive. -/
theorem kronecker_pos {m₁ n₁ m₂ n₂ : Type*} {P : Matrix m₁ n₁ ℝ} {Q : Matrix m₂ n₂ ℝ}
    (hP : ∀ i j, 0 < P i j) (hQ : ∀ i j, 0 < Q i j) (p : m₁ × m₂) (q : n₁ × n₂) :
    0 < (P ⊗ₖ Q) p q := by rw [kroneckerMap_apply]; exact mul_pos (hP p.1 q.1) (hQ p.2 q.2)

/-- The multipartite `piKronecker` product of entrywise strictly positive real site matrices is
entrywise strictly positive. -/
theorem piKronecker_pos {ι : Type*} {α : ι → Type*} [Fintype ι]
    {P : ∀ i, Matrix (α i) (α i) ℝ} (hP : ∀ i a b, 0 < P i a b) (σ τ : ∀ i, α i) :
    0 < piKronecker P σ τ := by rw [piKronecker_apply]; exact Finset.prod_pos fun i _ ↦ hP i _ _

/-- The multipartite `piKronecker` product of unitary site matrices is unitary. -/
theorem piKronecker_mem_unitaryGroup {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {U : ∀ i, Matrix (α i) (α i) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (α i) ℂ) :
    piKronecker U ∈ Matrix.unitaryGroup (∀ i, α i) ℂ := by
  rw [Unitary.mem_iff]; constructor
  · rw [star_eq_conjTranspose, piKronecker_conjTranspose, piKronecker_mul]
    convert piKronecker_one (α := α) (R := ℂ) with i; exact (Unitary.mem_iff.mp (hU i)).1
  · rw [star_eq_conjTranspose, piKronecker_conjTranspose, piKronecker_mul]
    convert piKronecker_one (α := α) (R := ℂ) with i; exact (Unitary.mem_iff.mp (hU i)).2

end Unistochastic

/-! ### 2. Peripheral Perron–Frobenius simplicity for strictly positive stochastic matrices -/
section PeripheralStochastic

/-- Every complex eigenvalue of a row-stochastic real matrix has modulus at most `1`. -/
theorem norm_le_one_of_rowStochastic_mulVec_eq_smul {n : Type*} [Fintype n] {W : Matrix n n ℝ}
    (hnonneg : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j = 1) {μ : ℂ} {x : n → ℂ}
    (hx : x ≠ 0) (heig : W.map Complex.ofReal *ᵥ x = μ • x) : ‖μ‖ ≤ 1 := by
  obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
  have hne : Nonempty n := ⟨k⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : n ↦ ‖x i‖) Finset.univ_nonempty
  set m := ‖x i₀‖
  have hm_pos : 0 < m := (norm_pos_iff.mpr hxk).trans_le (hi₀ k (Finset.mem_univ k))
  have hi₀_eq : ∑ j, (W i₀ j : ℂ) * x j = μ * x i₀ := by
    simpa [mulVec, dotProduct] using congrFun heig i₀
  have hchain : ‖μ‖ * m ≤ m := by
    calc ‖μ‖ * m = ‖∑ j, (W i₀ j : ℂ) * x j‖ := by rw [← norm_mul, hi₀_eq]
      _ ≤ ∑ j, ‖(W i₀ j : ℂ) * x j‖ := norm_sum_le _ _
      _ = ∑ j, W i₀ j * ‖x j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg i₀ j)]
      _ ≤ ∑ j, W i₀ j * m := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hnonneg i₀ j)
      _ = m := by rw [← Finset.sum_mul, hrow i₀, one_mul]
  exact le_of_mul_le_mul_right (hchain.trans_eq (one_mul m).symm) hm_pos

/-- **Peripheral Perron–Frobenius simplicity for strictly positive row-stochastic matrices**: if
`W : Matrix n n ℝ` on a finite nonempty index type `n` has strictly positive entries and unit row
sums, then any nonzero right eigenvector `x : n → ℂ` for an eigenvalue `μ : ℂ` with `1 ≤ ‖μ‖`
satisfies `μ = 1` and `x` is a nonzero constant vector. -/
theorem eq_one_and_const_of_pos_rowStochastic_mulVec {n : Type*} [Fintype n] [Nonempty n]
    {W : Matrix n n ℝ} (hpos : ∀ i j, 0 < W i j) (hrow : ∀ i, ∑ j, W i j = 1)
    {μ : ℂ} {x : n → ℂ} (hx : x ≠ 0) (heig : W.map Complex.ofReal *ᵥ x = μ • x)
    (hμ : 1 ≤ ‖μ‖) : μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = Function.const n c := by
  -- Step 1: Establish `‖μ‖ = 1` and show every coordinate of `x` has maximal modulus `m`.
  have hnonneg : ∀ i j, 0 ≤ W i j := fun i j ↦ (hpos i j).le
  obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : n ↦ ‖x i‖) Finset.univ_nonempty
  set m := ‖x i₀‖
  have hm_pos : 0 < m := (norm_pos_iff.mpr hxk).trans_le (hi₀ k (Finset.mem_univ k))
  have hxi₀ : x i₀ ≠ 0 := norm_ne_zero_iff.mp hm_pos.ne'
  have hi₀_eq : ∑ j, (W i₀ j : ℂ) * x j = μ * x i₀ := by
    simpa [mulVec, dotProduct] using congrFun heig i₀
  have hμ_norm : ‖μ‖ = 1 :=
    le_antisymm (norm_le_one_of_rowStochastic_mulVec_eq_smul hnonneg hrow hx heig) hμ
  have hm_le_sum : m ≤ ∑ j, W i₀ j * ‖x j‖ := by
    calc m = ‖∑ j, (W i₀ j : ℂ) * x j‖ := by rw [← one_mul m, ← hμ_norm, ← norm_mul, hi₀_eq]
      _ ≤ ∑ j, ‖(W i₀ j : ℂ) * x j‖ := norm_sum_le _ _
      _ = ∑ j, W i₀ j * ‖x j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg i₀ j)]
  have hsum_m : ∑ j, W i₀ j * m = m := by rw [← Finset.sum_mul, hrow i₀, one_mul]
  have hsum_le : ∑ j, W i₀ j * ‖x j‖ ≤ ∑ j, W i₀ j * m := Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hnonneg i₀ j)
  have hdiff_zero : ∑ j, W i₀ j * (m - ‖x j‖) = 0 := by
    have : ∑ j, W i₀ j * (m - ‖x j‖) = ∑ j, W i₀ j * m - ∑ j, W i₀ j * ‖x j‖ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ mul_sub (W i₀ j) m ‖x j‖
    linarith
  have hnorm_eq : ∀ j : n, ‖x j‖ = m := fun j ↦ by
    have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      mul_nonneg (hnonneg i₀ l) (sub_nonneg.mpr (hi₀ l (Finset.mem_univ l)))).mp hdiff_zero j
      (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj_zero with hW0 | hsub0
    · exact absurd hW0 (hpos i₀ j).ne'
    · linarith
  -- Step 2: Normalize `w j = star μ * ((x i₀)⁻¹ * x j)` on the unit circle and force `w j = 1`.
  let w : n → ℂ := fun j ↦ star μ * ((x i₀)⁻¹ * x j)
  have hw_norm : ∀ j : n, ‖w j‖ = 1 := fun j ↦ by
    simp only [w, norm_mul, norm_star, norm_inv, hμ_norm, one_mul, hnorm_eq j]
    exact inv_mul_cancel₀ hm_pos.ne'
  have hsum_w : ∑ j, (W i₀ j : ℂ) * w j = 1 := by
    calc ∑ j, (W i₀ j : ℂ) * w j
        = star μ * ((x i₀)⁻¹ * ∑ j, (W i₀ j : ℂ) * x j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
      _ = star μ * μ := by rw [hi₀_eq, mul_comm μ (x i₀), inv_mul_cancel_left₀ hxi₀]
      _ = 1 := by rw [Complex.star_def, RCLike.conj_mul, hμ_norm]; norm_num
  have hsum_re : ∑ j, W i₀ j * (1 - (w j).re) = 0 := by
    have hre1 : ∑ j, W i₀ j * (w j).re = 1 := by
      simpa [Complex.re_sum] using congrArg Complex.re hsum_w
    have hexp : ∑ j, W i₀ j * (1 - (w j).re) = ∑ j, W i₀ j - ∑ j, W i₀ j * (w j).re := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hrow i₀]
  have hw_eq_one : ∀ j : n, w j = 1 := fun j ↦ by
    have hre_le : ∀ l : n, (w l).re ≤ 1 := fun l ↦ (Complex.re_le_norm (w l)).trans_eq (hw_norm l)
    have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      mul_nonneg (hnonneg i₀ l) (sub_nonneg.mpr (hre_le l))).mp hsum_re j (Finset.mem_univ j)
    have hre_j : (w j).re = 1 := by
      rcases mul_eq_zero.mp hj_zero with hW0 | hsub0
      · exact absurd hW0 (hpos i₀ j).ne'
      · linarith
    have hnsq : Complex.normSq (w j) = 1 := by rw [Complex.normSq_eq_norm_sq, hw_norm j, one_pow]
    rw [Complex.normSq_apply, hre_j] at hnsq
    exact Complex.ext hre_j (mul_self_eq_zero.mp (by linarith : (w j).im * (w j).im = 0))
  -- Step 3: Evaluate at `j = i₀` to conclude `μ = 1` and `x = Function.const n (x i₀)`.
  have hμ_eq_one : μ = 1 := by
    have hwi₀ : w i₀ = star μ := by simp [w, inv_mul_cancel₀ hxi₀]
    simpa using congrArg star (hwi₀.symm.trans (hw_eq_one i₀))
  refine ⟨hμ_eq_one, x i₀, hxi₀, funext fun j ↦ ?_⟩
  have hwj := hw_eq_one j
  simp only [w, hμ_eq_one, star_one, one_mul] at hwj
  rw [← mul_inv_cancel_left₀ hxi₀ (x j), hwj, mul_one, Function.const_apply]

/-- Right-eigenvector peripheral simplicity for strictly positive doubly stochastic matrices. -/
theorem IsDoublyStochastic.eq_one_and_const_of_pos_mulVec {n : Type*} [Fintype n] [Nonempty n]
    {W : Matrix n n ℝ} (hW : W.IsDoublyStochastic) (hpos : ∀ i j, 0 < W i j)
    {μ : ℂ} {x : n → ℂ} (hx : x ≠ 0) (heig : W.map Complex.ofReal *ᵥ x = μ • x)
    (hμ : 1 ≤ ‖μ‖) : μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = Function.const n c :=
  eq_one_and_const_of_pos_rowStochastic_mulVec hpos hW.rowSum_eq_one hx heig hμ

private lemma conjTranspose_map_ofReal {m n : Type*} (W : Matrix m n ℝ) :
    (W.map Complex.ofReal)ᴴ = Wᵀ.map Complex.ofReal := by ext j i; simp

/-- Conjugate-transpose peripheral simplicity for strictly positive doubly stochastic matrices:
any nonzero `x : n → ℂ` with `(W.map Complex.ofReal)ᴴ *ᵥ x = μ • x` and `1 ≤ ‖μ‖` satisfies
`μ = 1` and `x = Function.const n c` for some `c ≠ 0`. -/
theorem IsDoublyStochastic.eq_one_and_const_of_pos_conjTranspose_mulVec {n : Type*} [Fintype n]
    [Nonempty n] {W : Matrix n n ℝ} (hW : W.IsDoublyStochastic) (hpos : ∀ i j, 0 < W i j)
    {μ : ℂ} {x : n → ℂ} (hx : x ≠ 0) (heig : (W.map Complex.ofReal)ᴴ *ᵥ x = μ • x)
    (hμ : 1 ≤ ‖μ‖) : μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = Function.const n c := by
  rw [conjTranspose_map_ofReal] at heig
  exact hW.transpose.eq_one_and_const_of_pos_mulVec (fun i j ↦ hpos j i) hx heig hμ

/-- Left-eigenvector (`vecMul`) peripheral simplicity for strictly positive doubly stochastic
matrices. -/
theorem IsDoublyStochastic.eq_one_and_const_of_pos_vecMul {n : Type*} [Fintype n] [Nonempty n]
    {W : Matrix n n ℝ} (hW : W.IsDoublyStochastic) (hpos : ∀ i j, 0 < W i j)
    {μ : ℂ} {x : n → ℂ} (hx : x ≠ 0) (heig : x ᵥ* W.map Complex.ofReal = μ • x)
    (hμ : 1 ≤ ‖μ‖) : μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = Function.const n c := by
  have heigT : Wᵀ.map Complex.ofReal *ᵥ x = μ • x := by
    ext i; simpa [mulVec, vecMul, dotProduct, mul_comm] using congrFun heig i
  exact hW.transpose.eq_one_and_const_of_pos_mulVec (fun i j ↦ hpos j i) hx heigT hμ

end PeripheralStochastic

/-! ### 3. Rank-one bi-orthogonal deflation and spectral-gap power convergence -/
section SpectralGap

/-- Action of the Hermitian rank-one matrix `vecMulVec u (star u)` on a vector `x : N → ℂ`. -/
@[simp] theorem vecMulVec_star_mulVec {N : Type*} [Fintype N] (u x : N → ℂ) :
    vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
  ext i; simp [vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

/-- `vecMulVec u (star u)` is Hermitian (`ᴴ`-invariant). -/
theorem vecMulVec_star_conjTranspose {N : Type*} (u : N → ℂ) :
    (vecMulVec u (star u))ᴴ = vecMulVec u (star u) := by
  ext i j; simp [vecMulVec_apply, mul_comm]

/-- When `star u ⬝ᵥ u = 1`, `vecMulVec u (star u)` is idempotent under matrix multiplication. -/
theorem vecMulVec_star_mul_self {N : Type*} [Fintype N] {u : N → ℂ} (hu : star u ⬝ᵥ u = 1) :
    vecMulVec u (star u) * vecMulVec u (star u) = vecMulVec u (star u) := by
  rw [vecMulVec_mul_vecMulVec, hu, one_smul]

/-- When `star u ⬝ᵥ u = 1`, `(vecMulVec u (star u)) ^ 2 = vecMulVec u (star u)`. -/
theorem vecMulVec_star_pow_two {N : Type*} [Fintype N] [DecidableEq N] {u : N → ℂ}
    (hu : star u ⬝ᵥ u = 1) : vecMulVec u (star u) ^ 2 = vecMulVec u (star u) := by
  rw [sq, vecMulVec_star_mul_self hu]

/-- Peripheral simplicity transfers from the conjugate transpose `Mᴴ` to `M` via determinant
conjugation and equality of right and left `r`-eigenspace dimensions (`rank Aᴴ = rank A`). -/
theorem peripheral_mulVec_of_conjTranspose {N : Type*} [Fintype N] {M : Matrix N N ℂ}
    {r : ℝ} (hr : 0 ≤ r) {u₀ : N → ℂ} (hR : M *ᵥ u₀ = (r : ℂ) • u₀)
    (hperiphH : ∀ (μ : ℂ) (w : N → ℂ), w ≠ 0 → Mᴴ *ᵥ w = star μ • w → r ≤ ‖μ‖ →
      μ = (r : ℂ) ∧ ∃ c : ℂ, w = c • u₀)
    {μ : ℂ} {v : N → ℂ} (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) (hμ : r ≤ ‖μ‖) :
    μ = (r : ℂ) ∧ ∃ c : ℂ, v = c • u₀ := by
  classical
  -- Step 1: Force `μ = r` by passing from `(M - μ • 1).det = 0` to `(Mᴴ - star μ • 1).det = 0`.
  have hdet0 : (M - μ • 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v, hv, by rw [sub_mulVec, hMv, smul_mulVec, one_mulVec, sub_self]⟩
  have hdetH0 : (Mᴴ - star μ • 1).det = 0 := by
    have hconj : (M - μ • 1)ᴴ = Mᴴ - star μ • 1 := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    rw [← hconj, det_conjTranspose, hdet0, star_zero]
  obtain ⟨w₀, hw₀, hMw₀_sub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetH0
  have hMHw₀ : Mᴴ *ᵥ w₀ = star μ • w₀ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMw₀_sub; exact hMw₀_sub
  have hμ_eq : μ = (r : ℂ) := (hperiphH μ w₀ hw₀ hMHw₀ hμ).1
  refine ⟨hμ_eq, ?_⟩
  -- Step 2: Equate `ker (M - r • 1)` with `span ℂ {u₀}` via `rank Aᴴ = rank A` and rank-nullity.
  set A : Matrix N N ℂ := M - (r : ℂ) • 1
  have hAH : Aᴴ = Mᴴ - (r : ℂ) • 1 := by simp [A, conjTranspose_sub, conjTranspose_smul]
  have hkerH_le : LinearMap.ker Aᴴ.mulVecLin ≤ Submodule.span ℂ {u₀} := by
    intro w hw
    rw [LinearMap.mem_ker, mulVecLin_apply, hAH, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_zero] at hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hr_norm : r ≤ ‖(r : ℂ)‖ := by simp [Real.norm_of_nonneg hr]
      have hw' : Mᴴ *ᵥ w = star (r : ℂ) • w := by simpa using hw
      obtain ⟨c, rfl⟩ := (hperiphH (r : ℂ) w hw0 hw' hr_norm).2
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have hspan_le : Submodule.span ℂ {u₀} ≤ LinearMap.ker A.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, mulVecLin_apply]
    dsimp only [A]; rw [sub_mulVec, hR, smul_mulVec, one_mulVec, sub_self]
  have hfinrank_eq :
      Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
        Module.finrank ℂ (LinearMap.ker Aᴴ.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker Aᴴ.mulVecLin
    have hrank : Module.finrank ℂ (LinearMap.range Aᴴ.mulVecLin) =
        Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
        Matrix.rank_conjTranspose]
    omega
  have hker_eq : Submodule.span ℂ {u₀} = LinearMap.ker A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hspan_le
      (by rw [hfinrank_eq]; exact Submodule.finrank_mono hkerH_le)
  have hv_mem : v ∈ Submodule.span ℂ {u₀} := by
    rw [hker_eq, LinearMap.mem_ker, mulVecLin_apply]
    dsimp only [A]; rw [sub_mulVec, hMv, hμ_eq, smul_mulVec, one_mulVec, sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  exact ⟨c, hc.symm⟩

/-- Left annihilation `P₀ * (M - r • P₀) = 0` for `P₀ = vecMulVec u₀ (star u₀)` when
`star u₀ ⬝ᵥ u₀ = 1` and `Mᴴ *ᵥ u₀ = (r : ℂ) • u₀`. -/
theorem vecMulVec_star_mul_sub_smul_eq_zero {N : Type*} [Fintype N] {M : Matrix N N ℂ}
    {r : ℝ} {u₀ : N → ℂ} (hu₀ : star u₀ ⬝ᵥ u₀ = 1) (hL : Mᴴ *ᵥ u₀ = (r : ℂ) • u₀) :
    vecMulVec u₀ (star u₀) * (M - (r : ℂ) • vecMulVec u₀ (star u₀)) = 0 := by
  set P₀ := vecMulVec u₀ (star u₀)
  have hP₀M_H : (P₀ * M)ᴴ = (r : ℂ) • P₀ := by
    rw [conjTranspose_mul, vecMulVec_star_conjTranspose, mul_vecMulVec, hL, smul_vecMulVec]
  have hP₀M : P₀ * M = (r : ℂ) • P₀ := by
    simpa [P₀, conjTranspose_smul, vecMulVec_star_conjTranspose] using
      congrArg conjTranspose hP₀M_H
  rw [mul_sub, hP₀M, mul_smul_comm, vecMulVec_star_mul_self hu₀, sub_self]

/-- Right annihilation `(M - r • P₀) * P₀ = 0` for `P₀ = vecMulVec u₀ (star u₀)` when
`star u₀ ⬝ᵥ u₀ = 1` and `M *ᵥ u₀ = (r : ℂ) • u₀`. -/
theorem sub_smul_vecMulVec_star_mul_eq_zero {N : Type*} [Fintype N] {M : Matrix N N ℂ}
    {r : ℝ} {u₀ : N → ℂ} (hu₀ : star u₀ ⬝ᵥ u₀ = 1) (hR : M *ᵥ u₀ = (r : ℂ) • u₀) :
    (M - (r : ℂ) • vecMulVec u₀ (star u₀)) * vecMulVec u₀ (star u₀) = 0 := by
  rw [sub_mul, mul_vecMulVec, hR, smul_vecMulVec, smul_mul_assoc,
    vecMulVec_star_mul_self hu₀, sub_self]

/-- Bi-orthogonal rank-one power decomposition: for `P₀ = vecMulVec u₀ (star u₀)` and
`R = M - (r : ℂ) • P₀`, `M ^ x = (r : ℂ) ^ x • P₀ + R ^ x` for every `x ≥ 1`. -/
theorem pow_eq_smul_vecMulVec_star_add_pow_sub {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℂ} {r : ℝ} {u₀ : N → ℂ} (hu₀ : star u₀ ⬝ᵥ u₀ = 1)
    (hR : M *ᵥ u₀ = (r : ℂ) • u₀) (hL : Mᴴ *ᵥ u₀ = (r : ℂ) • u₀) {x : ℕ} (hx : 1 ≤ x) :
    M ^ x = (r : ℂ) ^ x • vecMulVec u₀ (star u₀) +
      (M - (r : ℂ) • vecMulVec u₀ (star u₀)) ^ x := by
  set P₀ := vecMulVec u₀ (star u₀)
  set R := M - (r : ℂ) • P₀
  have hP₀2 : P₀ * P₀ = P₀ := vecMulVec_star_mul_self hu₀
  have hP₀R : P₀ * R = 0 := vecMulVec_star_mul_sub_smul_eq_zero hu₀ hL
  have hRP₀ : R * P₀ = 0 := sub_smul_vecMulVec_star_mul_eq_zero hu₀ hR
  have hM : M = (r : ℂ) • P₀ + R := by simp [R]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx; clear hx
  induction k with
  | zero => simp [hM]
  | succ k ih =>
    have hRkP₀ : R ^ (1 + k) * P₀ = 0 := by
      rw [Nat.add_comm 1 k, pow_succ, Matrix.mul_assoc, hRP₀, Matrix.mul_zero]
    rw [← Nat.add_assoc, pow_succ, ih, hM, add_mul, mul_add, mul_add, smul_mul_smul_comm,
      hP₀2, smul_mul_assoc, hP₀R, smul_zero, add_zero, mul_smul_comm, hRkP₀, smul_zero,
      zero_add, ← pow_succ, ← pow_succ]

/-- Every eigenvalue `μ ∈ spectrum ℂ (M - (r : ℂ) • vecMulVec u₀ (star u₀))` of the deflated
remainder has modulus strictly less than `r`. -/
theorem norm_lt_of_mem_spectrum_sub_smul_vecMulVec_star {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℂ} {r : ℝ} (hr : 0 < r) {u₀ : N → ℂ} (hu₀ : star u₀ ⬝ᵥ u₀ = 1)
    (hL : Mᴴ *ᵥ u₀ = (r : ℂ) • u₀)
    (hperiph : ∀ (μ : ℂ) (v : N → ℂ), v ≠ 0 → M *ᵥ v = μ • v → r ≤ ‖μ‖ →
      μ = (r : ℂ) ∧ ∃ c : ℂ, v = c • u₀)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M - (r : ℂ) • vecMulVec u₀ (star u₀))) : ‖μ‖ < r := by
  set P₀ := vecMulVec u₀ (star u₀)
  set R := M - (r : ℂ) • P₀
  by_cases hμ0 : μ = 0
  · simpa [hμ0] using hr
  · obtain ⟨v, hv, hRv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hP₀R : P₀ * R = 0 := vecMulVec_star_mul_sub_smul_eq_zero hu₀ hL
    have hP₀v : P₀ *ᵥ v = 0 := by
      have hmul : P₀ *ᵥ (R *ᵥ v) = 0 := by rw [mulVec_mulVec, hP₀R, zero_mulVec]
      rw [hRv, mulVec_smul, smul_eq_zero] at hmul; exact hmul.resolve_left hμ0
    have hMv : M *ᵥ v = μ • v := by
      have hM : M = (r : ℂ) • P₀ + R := by simp [R]
      rw [hM, add_mulVec, smul_mulVec, hP₀v, smul_zero, zero_add, hRv]
    by_contra! hle
    obtain ⟨_, c, rfl⟩ := hperiph μ v hv hMv hle
    dsimp only [P₀] at hP₀v
    rw [mulVec_smul, vecMulVec_star_mulVec, hu₀, one_smul] at hP₀v; exact hv hP₀v

/-- The complex spectral radius of the deflated remainder `M - (r : ℂ) • vecMulVec u₀ (star u₀)`
is strictly less than `ENNReal.ofReal r`. -/
theorem spectralRadius_sub_smul_vecMulVec_star_lt {N : Type*} [Fintype N]
    {M : Matrix N N ℂ} {r : ℝ} (hr : 0 < r) {u₀ : N → ℂ} (hu₀ : star u₀ ⬝ᵥ u₀ = 1)
    (hL : Mᴴ *ᵥ u₀ = (r : ℂ) • u₀)
    (hperiph : ∀ (μ : ℂ) (v : N → ℂ), v ≠ 0 → M *ᵥ v = μ • v → r ≤ ‖μ‖ →
      μ = (r : ℂ) ∧ ∃ c : ℂ, v = c • u₀) :
    spectralRadius ℂ (M - (r : ℂ) • vecMulVec u₀ (star u₀)) < ENNReal.ofReal r := by
  classical
  have : Nonempty N := by by_contra! h; simp [dotProduct] at hu₀
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
  refine spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ ?_
  rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
  exact norm_lt_of_mem_spectrum_sub_smul_vecMulVec_star hr hu₀ hL hperiph hμ

/-- **Rank-one bi-orthogonal spectral-gap power convergence**: if `M : Matrix N N ℂ` has a unit
vector `u₀` (`star u₀ ⬝ᵥ u₀ = 1`) satisfying `M *ᵥ u₀ = r • u₀` and `Mᴴ *ᵥ u₀ = r • u₀` (`r > 0`)
and no other peripheral eigenvalues or linearly independent eigenvectors on `{μ | r ≤ ‖μ‖}`, then
there exist `0 ≤ μ₂ < r` and `C > 0` such that
`‖M ^ x - (r : ℂ) ^ x • vecMulVec u₀ (star u₀)‖ ≤ C * μ₂ ^ x` in the `L²` operator `C*`-norm for
all `x : ℕ`, and `((r : ℂ)⁻¹ • M) ^ x` converges to `vecMulVec u₀ (star u₀)` as `x → ∞`. -/
theorem exists_pow_sub_vecMulVec_norm_le {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℂ} {r : ℝ} (hr : 0 < r) {u₀ : N → ℂ} (hu₀ : star u₀ ⬝ᵥ u₀ = 1)
    (hR : M *ᵥ u₀ = (r : ℂ) • u₀) (hL : Mᴴ *ᵥ u₀ = (r : ℂ) • u₀)
    (hperiph : ∀ (μ : ℂ) (v : N → ℂ), v ≠ 0 → M *ᵥ v = μ • v → r ≤ ‖μ‖ →
      μ = (r : ℂ) ∧ ∃ c : ℂ, v = c • u₀) :
    (∃ μ₂ : ℝ, 0 ≤ μ₂ ∧ μ₂ < r ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℕ, ‖M ^ x - (r : ℂ) ^ x • vecMulVec u₀ (star u₀)‖ ≤ C * μ₂ ^ x) ∧
    Tendsto (fun x : ℕ ↦ (((r : ℂ)⁻¹ • M) ^ x)) atTop (𝓝 (vecMulVec u₀ (star u₀))) := by
  -- Step 1: Bound the deflated remainder powers via Gelfand's spectral radius formula.
  set P₀ := vecMulVec u₀ (star u₀)
  set R := M - (r : ℂ) • P₀
  have hsrad : spectralRadius ℂ R < ENNReal.ofReal r :=
    spectralRadius_sub_smul_vecMulVec_star_lt hr hu₀ hL hperiph
  rw [spectrum.spectralRadius_eq_gelfandRadius R] at hsrad
  have hg_nn : 0 ≤ gelfandRadius R := gelfandRadius_nonneg R
  have hg_lt : gelfandRadius R < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hsrad
  set μ₂ : ℝ := (gelfandRadius R + r) / 2 with hμ₂_def
  have hμ₂_pos : 0 < μ₂ := by linarith
  have hμ₂_lt : μ₂ < r := by linarith
  obtain ⟨C₀, hC₀_pos, hR_pow⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt R (by linarith : gelfandRadius R < μ₂)
  set C : ℝ := max C₀ ‖(1 : Matrix N N ℂ) - P₀‖
  have hC_pos : 0 < C := hC₀_pos.trans_le (le_max_left _ _)
  have hbound : ∀ x : ℕ, ‖M ^ x - (r : ℂ) ^ x • P₀‖ ≤ C * μ₂ ^ x := by
    rintro (_ | k)
    · simp only [pow_zero, one_smul, mul_one]; exact le_max_right C₀ _
    · rw [pow_eq_smul_vecMulVec_star_add_pow_sub hu₀ hR hL (Nat.succ_pos k), add_sub_cancel_left]
      exact (hR_pow (k + 1)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hμ₂_pos.le _))
  -- Step 2: Deduce convergence of `((r : ℂ)⁻¹ • M) ^ x` to `P₀` by squeezing with `C * (μ₂ / r)^x`.
  refine ⟨⟨μ₂, hμ₂_pos.le, hμ₂_lt, C, hC_pos, hbound⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun x : ℕ ↦ C * (μ₂ / r) ^ x) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hμ₂_pos.le hr.le) ((div_lt_one hr).mpr hμ₂_lt)).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  refine Filter.eventually_atTop.mpr ⟨1, fun x _ ↦ ?_⟩
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsmul_sub :
      (((r : ℂ)⁻¹ • M) ^ x) - P₀ = ((r : ℂ)⁻¹ ^ x) • (M ^ x - (r : ℂ) ^ x • P₀) := by
    rw [smul_pow, smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hrC_ne, one_pow, one_smul]
  rw [hsmul_sub, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc r⁻¹ ^ x * ‖M ^ x - (r : ℂ) ^ x • P₀‖
      ≤ r⁻¹ ^ x * (C * μ₂ ^ x) :=
        mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg (inv_nonneg.mpr hr.le) x)
    _ = C * (μ₂ / r) ^ x := by rw [div_eq_mul_inv, mul_pow]; ring

private lemma map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (x : ℕ) : (W.map Complex.ofReal) ^ x = (W ^ x).map Complex.ofReal := by
  induction x with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ x ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

/-- Quantitative exponential convergence of powers of a strictly positive doubly stochastic matrix
`W : Matrix n n ℝ` to the uniform averaging matrix `(Fintype.card n)⁻¹ • J` in the `L²` operator
`C*`-norm (after complexification) and in the matrix topology. -/
theorem IsDoublyStochastic.exists_pow_sub_uniform_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {W : Matrix n n ℝ} (hW : W.IsDoublyStochastic) (hpos : ∀ i j, 0 < W i j) :
    (∃ μ₂ : ℝ, 0 ≤ μ₂ ∧ μ₂ < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℕ,
        ‖(W.map Complex.ofReal) ^ x - Matrix.of (fun _ _ ↦ (Fintype.card n : ℂ)⁻¹)‖ ≤
          C * μ₂ ^ x) ∧
    Tendsto (fun x : ℕ ↦ W ^ x) atTop (𝓝 (Matrix.of fun _ _ ↦ (Fintype.card n : ℝ)⁻¹)) := by
  -- Step 1: Set up the normalized constant eigenvector `u₀` and verify bi-orthogonal simplicity.
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.mpr hcard_pos
  let r₀ : ℝ := (Real.sqrt (Fintype.card n))⁻¹
  let c₀ : ℂ := (r₀ : ℂ)
  let u₀ : n → ℂ := Function.const n c₀
  have hc₀_ne : c₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hsqrt_pos.ne')
  have hr₀_sq : r₀ * r₀ = (Fintype.card n : ℝ)⁻¹ := by
    dsimp only [r₀]; rw [← mul_inv, Real.mul_self_sqrt hcard_pos.le]
  have hP₀_eq : vecMulVec u₀ (star u₀) = Matrix.of fun _ _ : n ↦ (Fintype.card n : ℂ)⁻¹ := by
    ext i j
    simp only [vecMulVec_apply, Pi.star_apply, u₀, c₀, Function.const_apply, of_apply,
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, hr₀_sq, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hu₀ : star u₀ ⬝ᵥ u₀ = 1 := by
    have hcardC_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    calc star u₀ ⬝ᵥ u₀ = ∑ _i : n, star c₀ * c₀ := rfl
      _ = ∑ _i : n, (Fintype.card n : ℂ)⁻¹ := Finset.sum_congr rfl fun i _ ↦ by
          simpa [vecMulVec_apply, u₀, mul_comm] using congrFun₂ hP₀_eq i i
      _ = 1 := by simp [hcardC_ne]
  have hR : W.map Complex.ofReal *ᵥ u₀ = ((1 : ℝ) : ℂ) • u₀ := by
    ext i
    simp only [mulVec, dotProduct, map_apply, u₀, Function.const_apply, ← Finset.sum_mul,
      ← Complex.ofReal_sum, hW.rowSum_eq_one i, Complex.ofReal_one, one_mul, Pi.smul_apply,
      smul_eq_mul]
  have hL : (W.map Complex.ofReal)ᴴ *ᵥ u₀ = ((1 : ℝ) : ℂ) • u₀ := by
    rw [conjTranspose_map_ofReal]; ext j
    simp only [mulVec, dotProduct, map_apply, transpose_apply, u₀, Function.const_apply,
      ← Finset.sum_mul, ← Complex.ofReal_sum, hW.colSum_eq_one j, Complex.ofReal_one, one_mul,
      Pi.smul_apply, smul_eq_mul]
  have hperiph : ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → W.map Complex.ofReal *ᵥ v = μ • v →
      1 ≤ ‖μ‖ → μ = ((1 : ℝ) : ℂ) ∧ ∃ c : ℂ, v = c • u₀ := by
    intro μ v hv hWv hμ
    obtain ⟨rfl, d, _, rfl⟩ := hW.eq_one_and_const_of_pos_mulVec hpos hv hWv hμ
    exact ⟨by simp, d * c₀⁻¹, funext fun i ↦ by simp [u₀, mul_assoc, inv_mul_cancel₀ hc₀_ne]⟩
  -- Step 2: Apply rank-one spectral-gap convergence and project back to real matrix entries.
  obtain ⟨hgap, hlimC⟩ := exists_pow_sub_vecMulVec_norm_le zero_lt_one hu₀ hR hL hperiph
  rw [hP₀_eq] at hgap hlimC
  simp only [Complex.ofReal_one, one_pow, one_smul, inv_one] at hgap hlimC
  refine ⟨hgap, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  have hijC : Tendsto (fun x : ℕ ↦ (((W.map Complex.ofReal) ^ x) i j).re) atTop
      (𝓝 (((Matrix.of fun _ _ : n ↦ (Fintype.card n : ℂ)⁻¹) i j).re)) := by
    refine (Complex.continuous_re.tendsto _).comp ?_
    exact (continuous_apply j).tendsto _ |>.comp ((continuous_apply i).tendsto _ |>.comp hlimC)
  have htarget : (((Matrix.of fun _ _ : n ↦ (Fintype.card n : ℂ)⁻¹) i j).re) =
      (Fintype.card n : ℝ)⁻¹ := by
    rw [of_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  simpa [map_ofReal_pow, htarget] using hijC

end SpectralGap

/-! ### 4. Concrete `Fin 2` positive and boundary sharpness witnesses -/
section Witnesses

/-- Non-vacuity witness on `Fin 2`: the strictly positive doubly stochastic matrix
`![![3/4, 1/4], ![1/4, 3/4]]` satisfies quantitative exponential convergence of powers to the
uniform matrix `![![1/2, 1/2], ![1/2, 1/2]]`. -/
theorem posDoublyStochasticFinTwo_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    W.IsDoublyStochastic ∧ (∀ i j, 0 < W i j) ∧
      (∃ μ₂ : ℝ, 0 ≤ μ₂ ∧ μ₂ < 1 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ x : ℕ,
          ‖(W.map Complex.ofReal) ^ x - Matrix.of (fun _ _ ↦ (2 : ℂ)⁻¹)‖ ≤ C * μ₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦ W ^ x) atTop (𝓝 (Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹)) := by
  intro W
  have hpos : ∀ i j : Fin 2, 0 < W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hW : W.IsDoublyStochastic := by
    refine ⟨fun i j ↦ (hpos i j).le, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [W, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [W, Fin.sum_univ_two]
  obtain ⟨hgap, hlim⟩ := hW.exists_pow_sub_uniform_norm_le hpos
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hgap hlim
  exact ⟨hW, hpos, hgap, hlim⟩

/-- Boundary sharpness witness on `Fin 2`: the permutation swap matrix `![![0, 1], ![1, 0]]` is
doubly stochastic (with zero diagonal entries), admits `-1` as a second peripheral eigenvalue on
the unit circle, and its powers fail to converge as `x → ∞`. -/
theorem swapDoublyStochasticFinTwo_not_convergent :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    S.IsDoublyStochastic ∧
      (-1 : ℂ) ∈ spectrum ℂ (S.map Complex.ofReal) ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ, Tendsto (fun x : ℕ ↦ S ^ x) atTop (𝓝 L) := by
  intro S
  have hS : S.IsDoublyStochastic := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [S]
    · fin_cases i <;> simp [S, Fin.sum_univ_two]
    · fin_cases j <;> simp [S, Fin.sum_univ_two]
  have hspec : (-1 : ℂ) ∈ spectrum ℂ (S.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, -1], fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
    ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_two]
  have hS2 : S ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, S, Matrix.mul_apply, Fin.sum_univ_two]
  have heven : ∀ k : ℕ, S ^ (2 * k) = 1 := fun k ↦ by rw [pow_mul, hS2, one_pow]
  have hodd : ∀ k : ℕ, S ^ (2 * k + 1) = S := fun k ↦ by rw [pow_succ, heven k, Matrix.one_mul]
  refine ⟨hS, hspec, ?_⟩
  rintro ⟨L, hL⟩
  have h00 : Tendsto (fun x : ℕ ↦ (S ^ x) 0 0) atTop (𝓝 (L 0 0)) :=
    (continuous_apply (0 : Fin 2)).tendsto _ |>.comp
      ((continuous_apply (0 : Fin 2)).tendsto _ |>.comp hL)
  have hev_lim : Tendsto (fun k : ℕ ↦ (S ^ (2 * k)) 0 0) atTop (𝓝 (L 0 0)) :=
    h00.comp (tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hod_lim : Tendsto (fun k : ℕ ↦ (S ^ (2 * k + 1)) 0 0) atTop (𝓝 (L 0 0)) :=
    h00.comp (tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  simp only [heven, Matrix.one_apply_eq] at hev_lim
  have hod0 : ∀ k : ℕ, (S ^ (2 * k + 1)) 0 0 = 0 := fun k ↦ by simp [hodd k, S]
  simp only [hod0] at hod_lim
  linarith [tendsto_nhds_unique hev_lim tendsto_const_nhds,
    tendsto_nhds_unique hod_lim tendsto_const_nhds]

end Witnesses

end Matrix
