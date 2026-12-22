module

public import PaperLib.Probability.RandomMatrix.QuadraticForm
public import PaperLib.Probability.SpikedSampleCovariance.MartingaleRosenthal
public import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius

/-!
# High-Order Moments of Random Quadratic Forms (Bai–Silverstein Lemma 2.7)

This module proves the dyadic even-order quadratic-form concentration inequality (Bai–Silverstein,
Lemma 2.7) for independent centered standardized bounded random variables `X₁, …, X_d`:
for every `k : ℕ`, setting `p = 2 ^ (k + 1)`,
`E [‖Xᴴ A X - tr A‖ ^ p]` is bounded by
`C_k * M₄ ^ (p / 2) * (‖A‖_F ^ p + B ^ (2p - 4) * ‖A‖_op ^ (p - 2) * ‖A‖_F ^ 2)`.

## Main declarations

* `Matrix.frobeniusSq`, `Matrix.frobeniusSqC`, `Matrix.blockMatrix`: Frobenius norm-squared and
  off-diagonal block restriction helpers compatible with `Matrix.Norms.L2Operator`.
* `ProbabilityTheory.quadMomentConst`: explicit positive constant for moment order `2 ^ (k + 1)`.
* `ProbabilityTheory.integral_quadForm_sub_trace_pow_two_pow_le`: real quadratic form
  `2 ^ (k + 1)`-th moment bound on a general probability space.
* `ProbabilityTheory.integral_norm_quadForm_sub_trace_pow_two_pow_le_complex`: complex matrix
  extension for real independent standardized bounded vectors `X`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Frobenius norm-squared and block-restriction operator-norm estimates -/

namespace Matrix

section FrobeniusAndBlock

open scoped Matrix.Norms.L2Operator

/-- Squared Frobenius norm of a real `d × d` matrix, avoiding norm-instance conflicts with
`Matrix.Norms.L2Operator`. -/
def frobeniusSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2

theorem frobeniusSq_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusSq A = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := rfl

@[simp] theorem frobeniusSq_zero {d : ℕ} :
    frobeniusSq (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [frobeniusSq]

theorem frobeniusSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius norm of a complex `d × d` matrix, avoiding norm-instance conflicts with
`Matrix.Norms.L2Operator`. -/
def frobeniusSqC {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

theorem frobeniusSqC_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusSqC A = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := rfl

@[simp] theorem frobeniusSqC_zero {d : ℕ} :
    frobeniusSqC (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [frobeniusSqC]

theorem frobeniusSqC_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ frobeniusSqC A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusSqC_eq_re_add_im {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusSqC A = frobeniusSq (A.map Complex.re) + frobeniusSq (A.map Complex.im) := by
  simp only [frobeniusSqC_def, frobeniusSq_def, Matrix.map_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem frobeniusSq_map_re_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusSq (A.map Complex.re) ≤ frobeniusSqC A := by
  rw [frobeniusSqC_eq_re_add_im]
  linarith [frobeniusSq_nonneg (A.map Complex.im)]

theorem frobeniusSq_map_im_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusSq (A.map Complex.im) ≤ frobeniusSqC A := by
  rw [frobeniusSqC_eq_re_add_im]
  linarith [frobeniusSq_nonneg (A.map Complex.re)]

/-- The squared Euclidean operator norm of a real matrix is bounded by its squared Frobenius
norm. -/
theorem l2_opNorm_sq_le_frobeniusSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 ≤ frobeniusSq A := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hbound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Real.sqrt (frobeniusSq A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ frobeniusSq A * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobeniusSq_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi :
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i = ∑ j : Fin d, A i j * x.ofLp j := rfl
      rw [hi, Real.norm_eq_abs, sq_abs]
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    have hsq' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤
        (Real.sqrt (frobeniusSq A) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (frobeniusSq_nonneg A)]; exact hsq
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x),
      mul_nonneg (Real.sqrt_nonneg (frobeniusSq A)) (norm_nonneg x)]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2
      ≤ (Real.sqrt (frobeniusSq A)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = frobeniusSq A := Real.sq_sqrt (frobeniusSq_nonneg A)

private lemma abs_apply_le_l2_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ ‖A‖ := by
  simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j

/-- Each squared row norm of a real matrix is at most the squared `ℓ²` operator norm. -/
theorem sum_row_sq_le_l2_opNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ∑ j : Fin d, (A i j) ^ 2 ≤ ‖A‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin d) := PiLp.single 2 i 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let v : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (Aᵀ *ᵥ e.ofLp)
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin d, (A i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : v.ofLp j = A i j := by
      simp [v, e, Matrix.mulVec_single]
    rw [hj, Real.norm_eq_abs, sq_abs]
  have hle : ‖v‖ ≤ ‖Aᵀ‖ * ‖e‖ := Aᵀ.l2_opNorm_mulVec e
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    simp
  rw [hAT, he, mul_one] at hle
  rw [← hv_sq]
  exact pow_le_pow_left₀ (norm_nonneg v) hle 2

private theorem l2_opNorm_map_part_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (part : ℂ → ℝ)
    (hpart_add : ∀ a b, part (a + b) = part a + part b)
    (hpart_mul : ∀ (z : ℂ) (r : ℝ), part (z * (r : ℂ)) = part z * r)
    (hpart_zero : part 0 = 0)
    (hpart_le : ∀ z : ℂ, |part z| ≤ ‖z‖) :
    ‖A.map part‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let xc : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
  have hxc_norm : ‖xc‖ = ‖x‖ := by
    have hsq : ‖xc‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [xc, Complex.norm_real]
    nlinarith [norm_nonneg xc, norm_nonneg x]
  have hpart_sum : ∀ (s : Finset (Fin d)) (g : Fin d → ℂ),
      part (∑ j ∈ s, g j) = ∑ j ∈ s, part (g j) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [hpart_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hpart_add, ih]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A.map part) x‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (A *ᵥ xc.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) (A.map part) x).ofLp i =
        part (((EuclideanSpace.equiv (Fin d) ℂ).symm (A *ᵥ xc.ofLp)).ofLp i) := by
      change ∑ j : Fin d, part (A i j) * x.ofLp j =
        part (∑ j : Fin d, A i j * (x.ofLp j : ℂ))
      rw [hpart_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hpart_mul (A i j) (x.ofLp j)).symm
    rw [hi, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpart_le _) 2
  have hop := A.l2_opNorm_mulVec xc
  rw [hxc_norm] at hop
  have hsq2 :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A.map part) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hop 2)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (A.map part) x),
    mul_nonneg (norm_nonneg A) (norm_nonneg x)]

/-- Taking entrywise real parts does not increase the `ℓ²` operator norm. -/
theorem l2_opNorm_map_re_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.map Complex.re‖ ≤ ‖A‖ :=
  l2_opNorm_map_part_le A Complex.re Complex.add_re (fun z r ↦ by simp) Complex.zero_re
    Complex.abs_re_le_norm

/-- Taking entrywise imaginary parts does not increase the `ℓ²` operator norm. -/
theorem l2_opNorm_map_im_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.map Complex.im‖ ≤ ‖A‖ :=
  l2_opNorm_map_part_le A Complex.im Complex.add_im (fun z r ↦ by simp) Complex.zero_im
    Complex.abs_im_le_norm

/-- Off-diagonal block restriction `P_S A P_{Sᶜ}` keeping entries `(i, j)` with `i ∈ S` and
`j ∉ S`. -/
def blockMatrix {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ if i ∈ S ∧ j ∉ S then A i j else 0

theorem blockMatrix_def {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    blockMatrix S A = fun i j ↦ if i ∈ S ∧ j ∉ S then A i j else 0 := rfl

@[simp] theorem blockMatrix_apply {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    blockMatrix S A i j = if i ∈ S ∧ j ∉ S then A i j else 0 := rfl

theorem frobeniusSq_blockMatrix_le {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusSq (blockMatrix S A) ≤ frobeniusSq A := by
  simp only [frobeniusSq_def, blockMatrix_apply]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (A i j)

theorem l2_opNorm_blockMatrix_le {d : ℕ} (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖blockMatrix S A‖ ≤ ‖A‖ := by
  let d1 : Fin d → ℝ := fun i ↦ if i ∈ S then 1 else 0
  let d2 : Fin d → ℝ := fun j ↦ if j ∉ S then 1 else 0
  have hfac : blockMatrix S A = Matrix.diagonal d1 * A * Matrix.diagonal d2 := by
    ext i j
    simp only [blockMatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, d1, d2]
    split_ifs <;> simp_all
  have hd1 : ‖(Matrix.diagonal d1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; dsimp only [d1]; split_ifs <;> simp
  have hd2 : ‖(Matrix.diagonal d2 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; dsimp only [d2]; split_ifs <;> simp
  rw [hfac]
  calc ‖Matrix.diagonal d1 * A * Matrix.diagonal d2‖
      ≤ ‖Matrix.diagonal d1 * A‖ * ‖Matrix.diagonal d2‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.diagonal d1‖ * ‖A‖) * ‖Matrix.diagonal d2‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _)) hd2 (norm_nonneg _)
          (by positivity)
    _ = ‖A‖ := by ring

theorem trace_transpose_mul_blockMatrix_le {d : ℕ} (S : Finset (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ((blockMatrix S A)ᵀ * blockMatrix S A).trace ≤ frobeniusSq A := by
  have htr : ((blockMatrix S A)ᵀ * blockMatrix S A).trace = frobeniusSq (blockMatrix S A) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      frobeniusSq_def, ← sq]
    exact Finset.sum_comm
  rw [htr]
  exact frobeniusSq_blockMatrix_le S A

theorem l2_opNorm_transpose_mul_blockMatrix_le {d : ℕ} (S : Finset (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖(blockMatrix S A)ᵀ * blockMatrix S A‖ ≤ ‖A‖ ^ 2 := by
  have hT : ‖(blockMatrix S A)ᵀ‖ = ‖blockMatrix S A‖ := by
    simp
  calc ‖(blockMatrix S A)ᵀ * blockMatrix S A‖
      ≤ ‖(blockMatrix S A)ᵀ‖ * ‖blockMatrix S A‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖blockMatrix S A‖ ^ 2 := by rw [hT, sq]
    _ ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_blockMatrix_le S A) 2

theorem frobeniusSq_transpose_mul_blockMatrix_le {d : ℕ} (S : Finset (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusSq ((blockMatrix S A)ᵀ * blockMatrix S A) ≤ ‖A‖ ^ 2 * frobeniusSq A := by
  set B := blockMatrix S A
  have hT : ‖Bᵀ‖ = ‖B‖ := by
    simp
  have hcol (j : Fin d) :
      ∑ i : Fin d, ((Bᵀ * B) i j) ^ 2 ≤ ‖B‖ ^ 2 * ∑ k : Fin d, (B k j) ^ 2 := by
    let col : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ B k j)
    let v : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (Bᵀ *ᵥ col.ofLp)
    have hcol_sq : ‖col‖ ^ 2 = ∑ k : Fin d, (B k j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [col, Real.norm_eq_abs, sq_abs]
    have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin d, ((Bᵀ * B) i j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : v.ofLp i = (Bᵀ * B) i j := by
        simp [v, col, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hi, Real.norm_eq_abs, sq_abs]
    have hle := Bᵀ.l2_opNorm_mulVec col
    rw [hT] at hle
    calc ∑ i : Fin d, ((Bᵀ * B) i j) ^ 2 = ‖v‖ ^ 2 := hv_sq.symm
      _ ≤ (‖B‖ * ‖col‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hle 2
      _ = ‖B‖ ^ 2 * ∑ k : Fin d, (B k j) ^ 2 := by rw [mul_pow, hcol_sq]
  calc frobeniusSq (Bᵀ * B)
      = ∑ j : Fin d, ∑ i : Fin d, ((Bᵀ * B) i j) ^ 2 := by
        rw [frobeniusSq_def, Finset.sum_comm]
    _ ≤ ∑ j : Fin d, (‖B‖ ^ 2 * ∑ k : Fin d, (B k j) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖B‖ ^ 2 * frobeniusSq B := by
        rw [← Finset.mul_sum, frobeniusSq_def, Finset.sum_comm]
    _ ≤ ‖A‖ ^ 2 * frobeniusSq A :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_blockMatrix_le S A) 2)
          (frobeniusSq_blockMatrix_le S A) (frobeniusSq_nonneg B) (sq_nonneg _)

end FrobeniusAndBlock

end Matrix

/-! ### Finite subset decoupling and dyadic Bai–Silverstein Lemma 2.7 -/

namespace ProbabilityTheory

section QuadraticMoment

open scoped Matrix.Norms.L2Operator

/-- Explicit positive constant for moment order `2 ^ (k + 1)` in Bai–Silverstein Lemma 2.7. -/
def quadMomentConst : ℕ → ℝ
  | 0 => 2
  | k + 1 =>
    let p := 2 ^ (k + 1)
    (2 : ℝ) ^ (2 * p - 1) * (rosenthalEvenConst p +
      (4 : ℝ) ^ (2 * p) * rosenthalEvenConst p *
        ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p))

@[simp] theorem quadMomentConst_zero : quadMomentConst 0 = 2 := rfl

theorem quadMomentConst_succ (k : ℕ) :
    let p := 2 ^ (k + 1)
    quadMomentConst (k + 1) =
      (2 : ℝ) ^ (2 * p - 1) * (rosenthalEvenConst p +
        (4 : ℝ) ^ (2 * p) * rosenthalEvenConst p *
          ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p)) := rfl

theorem quadMomentConst_pos : ∀ k : ℕ, 0 < quadMomentConst k
  | 0 => by simp
  | k + 1 => by
    rw [quadMomentConst_succ]
    have h1 := quadMomentConst_pos k
    have h2 := rosenthalEvenConst_pos (2 ^ (k + 1))
    positivity

private theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ}
    (hk : 1 ≤ k) :
    (a + b) ^ k ≤ (2 : ℝ) ^ (k - 1) * (a ^ k + b ^ k) := by
  have hconv := (convexOn_pow k).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hrew : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hrew, div_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
  have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) = (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hdiv : (2 : ℝ) ^ k * ((a + b) ^ k / (2 : ℝ) ^ k) = (a + b) ^ k := by field_simp
  calc (a + b) ^ k = (2 : ℝ) ^ k * ((a + b) ^ k / (2 : ℝ) ^ k) := hdiv.symm
    _ ≤ (2 : ℝ) ^ k * ((1 / 2 : ℝ) * a ^ k + (1 / 2 : ℝ) * b ^ k) := hmul
    _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ)) * (a ^ k + b ^ k) := by ring
    _ = (2 : ℝ) ^ (k - 1) * (a ^ k + b ^ k) := by rw [h2]

/-- **Finite subset decoupling identity**: any zero-diagonal double sum over `Fin d × Fin d`
equals `4 * 2^(-d)` times the sum over all subsets `S ⊆ Fin d` of the `(S, Sᶜ)` cross-sum. -/
theorem sum_offDiag_eq_decoupled {d : ℕ} (f : Fin d → Fin d → ℝ) (hf : ∀ i, f i i = 0) :
    ∑ i : Fin d, ∑ j : Fin d, f i j =
      (4 : ℝ) * ((2 : ℝ) ^ d)⁻¹ *
        ∑ S : Finset (Fin d), ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
  have hswap : ∑ S : Finset (Fin d), ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j =
      ∑ i : Fin d, ∑ j : Fin d,
        (((Finset.univ.filter fun S : Finset (Fin d) ↦ i ∈ S ∧ j ∉ S).card : ℝ) *
          f i j) := by
    have hrew (S : Finset (Fin d)) :
        ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j =
          ∑ i : Fin d, ∑ j : Fin d, if i ∈ S ∧ j ∉ S then f i j else 0 := by
      symm
      calc ∑ i : Fin d, ∑ j : Fin d, (if i ∈ S ∧ j ∉ S then f i j else 0)
          = ∑ i : Fin d, if i ∈ S then ∑ j ∈ Sᶜ, f i j else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ S
            · simp only [hi, true_and, ↓reduceIte]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
            · simp [hi]
        _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hf i]
  · have hd2 : 2 ≤ d := by
      have hlt : 1 < Fintype.card (Fin d) := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
      rw [Fintype.card_fin] at hlt
      omega
    have hcard :
        (Finset.univ.filter fun S : Finset (Fin d) ↦ i ∈ S ∧ j ∉ S).card = 2 ^ (d - 2) := by
      let U : Finset (Fin d) := (Finset.univ.erase i).erase j
      have hU_card : U.card = d - 2 := by
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hbij : (Finset.univ.filter fun S : Finset (Fin d) ↦ i ∈ S ∧ j ∉ S).card =
          U.powerset.card := by
        refine Finset.card_bij (fun S _ ↦ S.erase i) (fun S hS ↦ ?_)
          (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun T hT ↦ ?_)
        · rw [Finset.mem_filter] at hS
          rw [Finset.mem_powerset]
          intro x hx
          simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
          rw [Finset.mem_erase] at hx
          exact ⟨fun hxj ↦ hS.2.2 (hxj ▸ hx.2), hx.1⟩
        · rw [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq]
        · rw [Finset.mem_powerset] at hT
          refine ⟨insert i T, Finset.mem_filter.2
            ⟨Finset.mem_univ _, Finset.mem_insert_self i T, ?_⟩, ?_⟩
          · intro hj
            rcases Finset.mem_insert.1 hj with rfl | hjT
            · exact hij rfl
            · have := hT hjT
              simp [U] at this
          · refine Finset.erase_insert fun hiT ↦ ?_
            have := hT hiT
            simp [U] at this
      rw [hbij, Finset.card_powerset, hU_card]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    have h1 : (4 : ℝ) * ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (d - 2) = 1 := by
      have hd_eq : (2 : ℝ) ^ d = 4 * (2 : ℝ) ^ (d - 2) := by
        conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
        ring
      rw [hd_eq]
      have hne : (2 : ℝ) ^ (d - 2) ≠ 0 := by positivity
      field_simp [hne]
    rw [h1, one_mul]

private lemma integral_eval_pi {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin d) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ x : Fin d → ℝ, g (x i) ∂Measure.pi ν = ∫ u : ℝ, g u ∂(ν i) := by
  rw [← (measurePreserving_eval ν i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]

private lemma integrable_coord_pow_pi {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {B : ℝ} (hB : ∀ i, ∀ᵐ u ∂(ν i), |u| ≤ B)
    (i : Fin d) (r : ℕ) :
    Integrable (fun x : Fin d → ℝ ↦ (x i) ^ r) (Measure.pi ν) := by
  have hB_nn : 0 ≤ B := by
    obtain ⟨u, hu⟩ := (hB i).exists
    exact (abs_nonneg u).trans hu
  have hae : ∀ᵐ x ∂Measure.pi ν, |x i| ≤ B :=
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hB i)
  refine Integrable.of_bound ((measurable_pi_apply i).pow_const r).aestronglyMeasurable
    (B ^ r) (hae.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx r

private lemma integrable_quadForm_pow_pi {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {B : ℝ} (hB : ∀ i, ∀ᵐ u ∂(ν i), |u| ≤ B)
    (hB1 : 1 ≤ B) (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (r : ℕ) :
    Integrable (fun x : Fin d → ℝ ↦ (x ⬝ᵥ (A *ᵥ x) - c) ^ r) (Measure.pi ν) := by
  have hae : ∀ᵐ x ∂Measure.pi ν, ∀ i, |x i| ≤ B :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hB i)
  have hmeas : Measurable (fun x : Fin d → ℝ ↦ (x ⬝ᵥ (A *ᵥ x) - c) ^ r) := by
    have hq : Measurable (fun x : Fin d → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul
        (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
    exact (hq.sub measurable_const).pow_const r
  let K : ℝ := (∑ i : Fin d, ∑ j : Fin d, |A i j|) * B ^ 2 + |c|
  refine Integrable.of_bound hmeas.aestronglyMeasurable (K ^ r) (hae.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
  have hq_le : |x ⬝ᵥ (A *ᵥ x)| ≤ (∑ i : Fin d, ∑ j : Fin d, |A i j|) * B ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have h1 : |x i| * (|A i j| * |x j|) = |A i j| * (|x i| * |x j|) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |x i| * |x j| ≤ B * B := mul_le_mul (hx i) (hx j) (abs_nonneg _) (by positivity)
      _ = B ^ 2 := by ring
  exact (abs_sub _ _).trans (add_le_add hq_le le_rfl)

private lemma integral_pow_two_mul_le_of_ae_bdd {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B M4 : ℝ} (hB : ∀ᵐ u ∂ν, |u| ≤ B) (hB1 : 1 ≤ B)
    (hm4 : ∫ u, u ^ 4 ∂ν ≤ M4) {p : ℕ} (hp : 2 ≤ p) :
    ∫ u, u ^ (2 * p) ∂ν ≤ B ^ (2 * p - 4) * M4 := by
  have hint (r : ℕ) : Integrable (fun u : ℝ ↦ u ^ r) ν :=
    Integrable.of_bound (measurable_id.pow_const r).aestronglyMeasurable (B ^ r)
      (hB.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hu r)
  have hle : (fun u : ℝ ↦ u ^ (2 * p)) ≤ᵐ[ν] fun u ↦ B ^ (2 * p - 4) * u ^ 4 :=
    hB.mono fun u hu ↦ by
      dsimp only
      have hexp : u ^ (2 * p) = u ^ (2 * p - 4) * u ^ 4 := by
        rw [← pow_add]; congr 1; omega
      have hpow : u ^ (2 * p - 4) ≤ B ^ (2 * p - 4) := by
        have hev : Even (2 * p - 4) := ⟨p - 2, by omega⟩
        rw [← hev.pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu _
      rw [hexp]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
  calc ∫ u, u ^ (2 * p) ∂ν
      ≤ ∫ u, B ^ (2 * p - 4) * u ^ 4 ∂ν :=
        integral_mono_ae (hint _) ((hint 4).const_mul _) hle
    _ = B ^ (2 * p - 4) * ∫ u, u ^ 4 ∂ν := integral_const_mul _ _
    _ ≤ B ^ (2 * p - 4) * M4 := mul_le_mul_of_nonneg_left hm4 (by positivity)

private lemma integral_sq_sub_one_pow_le_of_ae_bdd {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B M4 : ℝ} (hB : ∀ᵐ u ∂ν, |u| ≤ B) (hB1 : 1 ≤ B) (hvar : ∫ u, u ^ 2 ∂ν = 1)
    (hm4 : ∫ u, u ^ 4 ∂ν ≤ M4) {p : ℕ} (hp : 1 ≤ p) :
    ∫ u, (u ^ 2 - 1) ^ (2 * p) ∂ν ≤ B ^ (4 * p - 4) * M4 := by
  have hint_pow (r : ℕ) : Integrable (fun u : ℝ ↦ u ^ r) ν :=
    Integrable.of_bound (measurable_id.pow_const r).aestronglyMeasurable (B ^ r)
      (hB.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hu r)
  have habs_sq (u : ℝ) (hu : |u| ≤ B) : |u ^ 2 - 1| ≤ B ^ 2 := by
    have hu2 : u ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hB2 : 1 ≤ B ^ 2 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg u]
  have hint_sq (r : ℕ) : Integrable (fun u : ℝ ↦ (u ^ 2 - 1) ^ r) ν :=
    Integrable.of_bound (((measurable_id.pow_const 2).sub measurable_const).pow_const
      r).aestronglyMeasurable ((B ^ 2) ^ r) (hB.mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (habs_sq u hu) r)
  have h2_le : ∫ u, (u ^ 2 - 1) ^ 2 ∂ν ≤ M4 := by
    have hexp : (fun u : ℝ ↦ (u ^ 2 - 1) ^ 2) = fun u ↦ (u ^ 4 - 2 * u ^ 2) + 1 := by
      funext u; ring
    have h1 := integral_add (μ := ν) (f := fun u : ℝ ↦ u ^ 4 - 2 * u ^ 2)
      (g := fun _ ↦ (1 : ℝ)) ((hint_pow 4).sub ((hint_pow 2).const_mul 2)) (integrable_const 1)
    have h2 := integral_sub (μ := ν) (f := fun u : ℝ ↦ u ^ 4) (g := fun u : ℝ ↦ 2 * u ^ 2)
      (hint_pow 4) ((hint_pow 2).const_mul 2)
    rw [hexp, h1, h2, integral_const_mul, hvar]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hle : (fun u : ℝ ↦ (u ^ 2 - 1) ^ (2 * p)) ≤ᵐ[ν]
      fun u ↦ B ^ (4 * p - 4) * (u ^ 2 - 1) ^ 2 :=
    hB.mono fun u hu ↦ by
      dsimp only
      have hexp : (u ^ 2 - 1) ^ (2 * p) = (u ^ 2 - 1) ^ (2 * p - 2) * (u ^ 2 - 1) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hpow : (u ^ 2 - 1) ^ (2 * p - 2) ≤ B ^ (4 * p - 4) := by
        have hev : Even (2 * p - 2) := ⟨p - 1, by omega⟩
        rw [← hev.pow_abs]
        calc |u ^ 2 - 1| ^ (2 * p - 2)
            ≤ (B ^ 2) ^ (2 * p - 2) := pow_le_pow_left₀ (abs_nonneg _) (habs_sq u hu) _
          _ = B ^ (4 * p - 4) := by rw [← pow_mul]; congr 1; omega
      rw [hexp]
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  calc ∫ u, (u ^ 2 - 1) ^ (2 * p) ∂ν
      ≤ ∫ u, B ^ (4 * p - 4) * (u ^ 2 - 1) ^ 2 ∂ν :=
        integral_mono_ae (hint_sq _) ((hint_sq 2).const_mul _) hle
    _ = B ^ (4 * p - 4) * ∫ u, (u ^ 2 - 1) ^ 2 ∂ν := integral_const_mul _ _
    _ ≤ B ^ (4 * p - 4) * M4 := mul_le_mul_of_nonneg_left h2_le (by positivity)

private lemma integral_quadForm_sub_trace_sq_le_pi {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {B M4 : ℝ}
    (hmean : ∀ i, ∫ u, u ∂(ν i) = 0) (hvar : ∀ i, ∫ u, u ^ 2 ∂(ν i) = 1)
    (hm4 : ∀ i, ∫ u, u ^ 4 ∂(ν i) ≤ M4) (hB : ∀ i, ∀ᵐ u ∂(ν i), |u| ≤ B)
    (hM4 : 1 ≤ M4) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ 2 ∂Measure.pi ν ≤
      2 * M4 * Matrix.frobeniusSq A := by
  let X : Fin d → (Fin d → ℝ) → ℂ := fun i x ↦ (x i : ℂ)
  let Ac : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofReal
  have hindep : iIndepFun X (Measure.pi ν) :=
    (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ Complex.ofReal)
      (fun _ ↦ Complex.measurable_ofReal)
  have hmem (i : Fin d) : MemLp (X i) 4 (Measure.pi ν) := by
    have hae : ∀ᵐ x ∂Measure.pi ν, |x i| ≤ B :=
      (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hB i)
    refine MemLp.of_bound
      (Complex.measurable_ofReal.comp (measurable_pi_apply i)).aestronglyMeasurable B
      (hae.mono fun x hx ↦ by simpa [X, Complex.norm_real] using hx)
  have hmean_c (i : Fin d) : ∫ x, X i x ∂Measure.pi ν = 0 := by
    dsimp only [X]
    rw [integral_complex_ofReal, integral_eval_pi ν i (fun u ↦ u) measurable_id,
      hmean i, Complex.ofReal_zero]
  have hvar_c (i : Fin d) : ∫ x, ‖X i x‖ ^ 2 ∂Measure.pi ν = 1 := by
    dsimp only [X]
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_eval_pi ν i (fun u ↦ u ^ 2) (measurable_id.pow_const 2), hvar i]
  have hm4_c (i : Fin d) : ∫ x, ‖X i x‖ ^ 4 ∂Measure.pi ν ≤ M4 := by
    dsimp only [X]
    have h4 (x : Fin d → ℝ) : ‖(x i : ℂ)‖ ^ 4 = (x i) ^ 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        show |x i| ^ 4 = (|x i| ^ 2) ^ 2 by ring, sq_abs]; ring
    simp_rw [h4]
    rw [integral_eval_pi ν i (fun u ↦ u ^ 4) (measurable_id.pow_const 4)]
    exact hm4 i
  have hbase := open scoped Matrix.Norms.Frobenius in
    integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_frobenius hindep hmem hmean_c hvar_c
      hm4_c (by positivity : 0 ≤ M4) Ac
  have hfrob : open scoped Matrix.Norms.Frobenius in ‖Ac‖ ^ 2 = Matrix.frobeniusSq A := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobeniusSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Ac, Complex.normSq_ofReal, sq]
  have hcast (x : Fin d → ℝ) :
      (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ 2 =
        ‖star (fun i ↦ X i x) ⬝ᵥ (Ac *ᵥ fun i ↦ X i x) -
          (1 : ℂ) * Ac.trace‖ ^ 2 := by
    have hq : ((x ⬝ᵥ (A *ᵥ x) - A.trace : ℝ) : ℂ) =
        star (fun i ↦ X i x) ⬝ᵥ (Ac *ᵥ fun i ↦ X i x) - (1 : ℂ) * Ac.trace := by
      simp only [X, Ac, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Pi.star_apply,
        Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal, one_mul]
      push_cast; rfl
    rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, hq]
  simp_rw [hcast]
  rw [hfrob] at hbase
  exact hbase

/-- **Bai–Silverstein Lemma 2.7 on `Measure.pi ν`** for dyadic even orders `p = 2 ^ (k + 1)`. -/
theorem integral_quadForm_sub_trace_pow_two_pow_le_pi {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {B M4 : ℝ}
    (hmean : ∀ i, ∫ u, u ∂(ν i) = 0) (hvar : ∀ i, ∫ u, u ^ 2 ∂(ν i) = 1)
    (hm4 : ∀ i, ∫ u, u ^ 4 ∂(ν i) ≤ M4) (hB : ∀ i, ∀ᵐ u ∂(ν i), |u| ≤ B)
    (hB1 : 1 ≤ B) (hM4 : 1 ≤ M4) :
    ∀ (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ),
      let p := 2 ^ (k + 1)
      ∫ x, (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ p ∂Measure.pi ν ≤
        quadMomentConst k * M4 ^ (2 ^ k) *
          (Matrix.frobeniusSq A ^ (2 ^ k) +
            B ^ (2 * p - 4) * ‖A‖ ^ (p - 2) * Matrix.frobeniusSq A)
  | 0, A => by
    have hbase := integral_quadForm_sub_trace_sq_le_pi ν hmean hvar hm4 hB hM4 A
    have hnn : 0 ≤ Matrix.frobeniusSq A := Matrix.frobeniusSq_nonneg A
    change ∫ x, (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ 2 ∂Measure.pi ν ≤
      quadMomentConst 0 * M4 ^ 1 *
        (Matrix.frobeniusSq A ^ 1 + B ^ 0 * ‖A‖ ^ 0 * Matrix.frobeniusSq A)
    simp only [quadMomentConst_zero, pow_zero, pow_one, one_mul]
    nlinarith [hM4]
  | k + 1, A => by
    let p := 2 ^ (k + 1)
    have hp2 : 2 ≤ p := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hp_eq : 2 ^ (k + 2) = 2 * p := by rw [pow_succ]; ring
    have h2p_sub4 : 2 * (2 * p) - 4 = 4 * p - 4 := by omega
    have hM4_p : M4 ≤ M4 ^ p := by
      calc M4 = M4 ^ 1 := (pow_one M4).symm
        _ ≤ M4 ^ p := pow_le_pow_right₀ hM4 (by omega)
    have hM4_sq_p : M4 ^ 2 ≤ M4 ^ p := pow_le_pow_right₀ hM4 hp2
    have hM4_half_p : M4 ^ (2 ^ k) ≤ M4 ^ p := by
      have hle : 2 ^ k ≤ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact pow_le_pow_right₀ hM4 hle
    have hM4_one_p : (1 : ℝ) ≤ M4 ^ p := one_le_pow₀ hM4
    let E : ℝ := Matrix.frobeniusSq A ^ p + B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) *
      Matrix.frobeniusSq A
    have hF_nn : 0 ≤ Matrix.frobeniusSq A := Matrix.frobeniusSq_nonneg A
    have hE_nn : 0 ≤ E := by positivity
    let D : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i : Fin d, A i i * ((x i) ^ 2 - 1)
    let O : (Fin d → ℝ) → ℝ := fun x ↦
      ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j * x i * x j
    have hsplit (x : Fin d → ℝ) : x ⬝ᵥ (A *ᵥ x) - A.trace = D x + O x := by
      simp only [D, O, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : ∑ j ∈ Finset.univ.erase i, x i * (A i j * x j) =
          ∑ j : Fin d, if i = j then 0 else A i j * x i * x j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
        simp only [hne, ↓reduceIte]; ring
      rw [h1]; ring
    have hD_bound : ∫ x, (D x) ^ (2 * p) ∂Measure.pi ν ≤
        rosenthalEvenConst p * M4 ^ p * E := by
      let Z : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ A i i * ((x i) ^ 2 - 1)
      have hZ_indep : iIndepFun Z (Measure.pi ν) :=
        (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun i u ↦ A i i * (u ^ 2 - 1))
          (fun _ ↦ measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const))
      have hZ_int (i : Fin d) (r : ℕ) : Integrable (fun x ↦ (Z i x) ^ r) (Measure.pi ν) := by
        have hae : ∀ᵐ x ∂Measure.pi ν, |x i| ≤ B :=
          (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hB i)
        have hm : Measurable (fun x : Fin d → ℝ ↦ (Z i x) ^ r) :=
          (measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub
            measurable_const)).pow_const r
        refine Integrable.of_bound hm.aestronglyMeasurable ((|A i i| * (B ^ 2 + 1)) ^ r)
          (hae.mono fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hu2 : (x i) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one]; linarith)
      have hZ_zero (i : Fin d) : ∫ x, Z i x ∂Measure.pi ν = 0 := by
        dsimp only [Z]
        have hmeas_sq : Measurable (fun u : ℝ ↦ u ^ 2) := measurable_id.pow_const 2
        rw [integral_const_mul,
          integral_eval_pi ν i (fun u ↦ u ^ 2 - 1) (hmeas_sq.sub measurable_const),
          integral_sub (Integrable.of_bound hmeas_sq.aestronglyMeasurable
            (B ^ 2) ((hB i).mono fun u hu ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hu 2)) (integrable_const 1),
          hvar i]
        simp
      have hros := integral_sum_pow_two_mul_le hZ_indep (by omega : 1 ≤ p) Finset.univ
        (fun i _ ↦ by simpa only [pow_one] using hZ_int i 1) (fun i _ ↦ hZ_int i (2 * p))
        (fun i _ ↦ hZ_zero i)
      have hterm1 : (∑ i : Fin d, ∫ x, (Z i x) ^ 2 ∂Measure.pi ν) ^ p ≤
          M4 ^ p * Matrix.frobeniusSq A ^ p := by
        have hsum :
            ∑ i : Fin d, ∫ x, (Z i x) ^ 2 ∂Measure.pi ν ≤ M4 * Matrix.frobeniusSq A := by
          have h1 (i : Fin d) : ∫ x, (Z i x) ^ 2 ∂Measure.pi ν ≤ (A i i) ^ 2 * M4 := by
            have hpow : (fun x : Fin d → ℝ ↦ (Z i x) ^ 2) =
                fun x ↦ (A i i) ^ 2 * ((x i) ^ 2 - 1) ^ 2 := by
              funext x; dsimp only [Z]; ring
            rw [hpow, integral_const_mul,
              integral_eval_pi ν i (fun u ↦ (u ^ 2 - 1) ^ 2)
                (((measurable_id.pow_const 2).sub measurable_const).pow_const 2)]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            simpa using integral_sq_sub_one_pow_le_of_ae_bdd (hB i) hB1 (hvar i) (hm4 i)
              (p := 1) le_rfl
          calc ∑ i : Fin d, ∫ x, (Z i x) ^ 2 ∂Measure.pi ν
              ≤ ∑ i : Fin d, (A i i) ^ 2 * M4 := Finset.sum_le_sum fun i _ ↦ h1 i
            _ = M4 * ∑ i : Fin d, (A i i) ^ 2 := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ M4 * Matrix.frobeniusSq A := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [Matrix.frobeniusSq_def]
                exact Finset.sum_le_sum fun i _ ↦
                  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        calc (∑ i : Fin d, ∫ x, (Z i x) ^ 2 ∂Measure.pi ν) ^ p
            ≤ (M4 * Matrix.frobeniusSq A) ^ p :=
              pow_le_pow_left₀
                (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum p
          _ = M4 ^ p * Matrix.frobeniusSq A ^ p := mul_pow _ _ _
      have hterm2 : ∑ i : Fin d, ∫ x, (Z i x) ^ (2 * p) ∂Measure.pi ν ≤
          M4 ^ p * (B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A) := by
        have h1 (i : Fin d) : ∫ x, (Z i x) ^ (2 * p) ∂Measure.pi ν ≤
            (A i i) ^ 2 * (‖A‖ ^ (2 * p - 2) * (B ^ (4 * p - 4) * M4)) := by
          have hpow : (fun x : Fin d → ℝ ↦ (Z i x) ^ (2 * p)) =
              fun x ↦ (A i i) ^ (2 * p) * ((x i) ^ 2 - 1) ^ (2 * p) := by
            funext x; dsimp only [Z]; rw [mul_pow]
          rw [hpow, integral_const_mul,
            integral_eval_pi ν i (fun u ↦ (u ^ 2 - 1) ^ (2 * p))
              (((measurable_id.pow_const 2).sub measurable_const).pow_const (2 * p))]
          have hA_pow : (A i i) ^ (2 * p) ≤ (A i i) ^ 2 * ‖A‖ ^ (2 * p - 2) := by
            have he : (A i i) ^ (2 * p) = (A i i) ^ 2 * (A i i) ^ (2 * p - 2) := by
              rw [← pow_add]; congr 1; omega
            rw [he]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hev : Even (2 * p - 2) := ⟨p - 1, by omega⟩
            rw [← hev.pow_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Matrix.abs_apply_le_l2_opNorm A i i) _
          have hint_le := integral_sq_sub_one_pow_le_of_ae_bdd (hB i) hB1 (hvar i) (hm4 i)
            (p := p) (by omega)
          calc (A i i) ^ (2 * p) * ∫ u, (u ^ 2 - 1) ^ (2 * p) ∂(ν i)
              ≤ ((A i i) ^ 2 * ‖A‖ ^ (2 * p - 2)) * (B ^ (4 * p - 4) * M4) :=
                mul_le_mul hA_pow hint_le
                  (integral_nonneg fun u ↦ (even_two_mul p).pow_nonneg _) (by positivity)
            _ = (A i i) ^ 2 * (‖A‖ ^ (2 * p - 2) * (B ^ (4 * p - 4) * M4)) := by ring
        calc ∑ i : Fin d, ∫ x, (Z i x) ^ (2 * p) ∂Measure.pi ν
            ≤ ∑ i : Fin d, (A i i) ^ 2 * (‖A‖ ^ (2 * p - 2) * (B ^ (4 * p - 4) * M4)) :=
              Finset.sum_le_sum fun i _ ↦ h1 i
          _ = M4 * (B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) * ∑ i : Fin d, (A i i) ^ 2) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ M4 ^ p * (B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A) := by
              refine mul_le_mul hM4_p ?_ (by positivity) (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Matrix.frobeniusSq_def]
              exact Finset.sum_le_sum fun i _ ↦
                Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      calc ∫ x, (D x) ^ (2 * p) ∂Measure.pi ν
          ≤ rosenthalEvenConst p *
              ((∑ i : Fin d, ∫ x, (Z i x) ^ 2 ∂Measure.pi ν) ^ p +
                ∑ i : Fin d, ∫ x, (Z i x) ^ (2 * p) ∂Measure.pi ν) := hros
        _ ≤ rosenthalEvenConst p * (M4 ^ p * Matrix.frobeniusSq A ^ p +
              M4 ^ p * (B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (rosenthalEvenConst_nonneg p)
        _ = rosenthalEvenConst p * M4 ^ p * E := by dsimp only [E]; ring
    let OS (S : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
      ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j * x i * x j
    have hOS_eq_quad (S : Finset (Fin d)) (x : Fin d → ℝ) :
        OS S x = x ⬝ᵥ (Matrix.blockMatrix S A *ᵥ x) := by
      symm
      simp only [OS, dotProduct, Matrix.mulVec, Matrix.blockMatrix_apply, Finset.mul_sum]
      calc ∑ i : Fin d, ∑ j : Fin d, x i * ((if i ∈ S ∧ j ∉ S then A i j else 0) * x j)
          = ∑ i : Fin d, if i ∈ S then ∑ j ∈ Sᶜ, A i j * x i * x j else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ S
            · simp only [hi, true_and, ↓reduceIte]
              trans ∑ j : Fin d, if j ∉ S then A i j * x i * x j else 0
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hj : j ∉ S <;> simp [hj]; ring
              · rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
            · simp [hi]
        _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j * x i * x j := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    have hOS_bound (S : Finset (Fin d)) :
        ∫ x, (OS S x) ^ (2 * p) ∂Measure.pi ν ≤
          rosenthalEvenConst p *
            ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p) *
            M4 ^ p * E := by
      let c (i : Fin d) (v : Fin d → ℝ) : ℝ := ∑ j ∈ Sᶜ, A i j * v j
      have hOS_splice (u v : Fin d → ℝ) :
          OS S (subsetSplice S u v) = ∑ i ∈ S, c i v * u i := by
        simp only [OS, c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ∉ S := Finset.mem_compl.1 hj
        simp only [subsetSplice_apply, hi, hj', ↓reduceIte]
        ring
      have hint_OS : Integrable (fun x ↦ (OS S x) ^ (2 * p)) (Measure.pi ν) := by
        have h := integrable_quadForm_pow_pi ν hB hB1 (Matrix.blockMatrix S A) 0 (2 * p)
        simpa only [sub_zero, hOS_eq_quad] using h
      have hmeas_OS : Measurable (fun x : Fin d → ℝ ↦ (OS S x) ^ (2 * p)) :=
        (Finset.measurable_sum S fun i _ ↦ Finset.measurable_sum Sᶜ fun j _ ↦
          (measurable_const.mul (measurable_pi_apply i)).mul (measurable_pi_apply j)).pow_const _
      have hprod_eq : ∫ x, (OS S x) ^ (2 * p) ∂Measure.pi ν =
          ∫ v, (∫ u, (∑ i ∈ S, c i v * u i) ^ (2 * p) ∂Measure.pi ν)
            ∂Measure.pi ν := by
        have hmp := measurePreserving_subsetSplice ν S
        have hint_prod : Integrable (fun uv : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (OS S (subsetSplice S uv.1 uv.2)) ^ (2 * p))
            ((Measure.pi ν).prod (Measure.pi ν)) :=
          hmp.integrable_comp_of_integrable hint_OS
        have hmap_eq : ∫ x, (OS S x) ^ (2 * p) ∂Measure.pi ν =
            ∫ uv : (Fin d → ℝ) × (Fin d → ℝ),
              (OS S (subsetSplice S uv.1 uv.2)) ^ (2 * p)
              ∂((Measure.pi ν).prod (Measure.pi ν)) := by
          conv_lhs => rw [← hmp.map_eq]
          rw [integral_map hmp.measurable.aemeasurable hmeas_OS.aestronglyMeasurable]
        rw [hmap_eq, integral_prod_symm _ hint_prod]
        exact integral_congr_ae (.of_forall fun v ↦
          integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [hOS_splice]))
      let MS : Matrix (Fin d) (Fin d) ℝ := (Matrix.blockMatrix S A)ᵀ * Matrix.blockMatrix S A
      have hquad_MS (v : Fin d → ℝ) : ∑ i ∈ S, (c i v) ^ 2 = v ⬝ᵥ (MS *ᵥ v) := by
        have hrow (i : Fin d) :
            (∑ j : Fin d, Matrix.blockMatrix S A i j * v j) = if i ∈ S then c i v else 0 := by
          split_ifs with hi
          · dsimp only [c]
            trans ∑ j : Fin d, if j ∉ S then A i j * v j else 0
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j ∉ S <;> simp [Matrix.blockMatrix_apply, hi, hj]
            · rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : ¬ (i ∈ S ∧ j ∉ S) := fun h ↦ hi h.1
            simp [Matrix.blockMatrix_apply, hnot]
        have hMS : v ⬝ᵥ (MS *ᵥ v) =
            ∑ i : Fin d, (∑ j : Fin d, Matrix.blockMatrix S A i j * v j) ^ 2 := by
          simp only [MS, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq,
            Finset.mul_sum, Finset.sum_mul]
          trans ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
              (Matrix.blockMatrix S A i k * v k) * (Matrix.blockMatrix S A i j * v j)
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [hMS]
        simp_rw [hrow]
        symm
        calc ∑ x : Fin d, (if x ∈ S then c x v else 0) ^ 2
            = ∑ x : Fin d, if x ∈ S then (c x v) ^ 2 else 0 :=
              Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
          _ = ∑ i ∈ S, (c i v) ^ 2 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      have hinner (v : Fin d → ℝ) :
          ∫ u, (∑ i ∈ S, c i v * u i) ^ (2 * p) ∂Measure.pi ν ≤
            rosenthalEvenConst p *
              ((v ⬝ᵥ (MS *ᵥ v)) ^ p +
                B ^ (2 * p - 4) * M4 * ∑ i ∈ S, (c i v) ^ (2 * p)) := by
        let U : Fin d → (Fin d → ℝ) → ℝ := fun i u ↦ c i v * u i
        have hU_indep : iIndepFun U (Measure.pi ν) :=
          (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun i t ↦ c i v * t)
            (fun _ ↦ measurable_const.mul measurable_id)
        have hU_int (i : Fin d) (r : ℕ) : Integrable (fun u ↦ (U i u) ^ r) (Measure.pi ν) := by
          have hpow :
              (fun u : Fin d → ℝ ↦ (U i u) ^ r) = fun u ↦ (c i v) ^ r * (u i) ^ r := by
            funext u; dsimp only [U]; rw [mul_pow]
          rw [hpow]
          exact (integrable_coord_pow_pi ν hB i r).const_mul _
        have hU_zero (i : Fin d) : ∫ u, U i u ∂Measure.pi ν = 0 := by
          dsimp only [U]
          rw [integral_const_mul, integral_eval_pi ν i (fun t ↦ t) measurable_id,
            hmean i, mul_zero]
        have hros := integral_sum_pow_two_mul_le hU_indep (by omega : 1 ≤ p) S
          (fun i _ ↦ by simpa only [pow_one] using hU_int i 1)
          (fun i _ ↦ hU_int i (2 * p)) (fun i _ ↦ hU_zero i)
        have hsq_eq : ∑ i ∈ S, ∫ u, (U i u) ^ 2 ∂Measure.pi ν = v ⬝ᵥ (MS *ᵥ v) := by
          rw [← hquad_MS v]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpow :
              (fun u : Fin d → ℝ ↦ (U i u) ^ 2) = fun u ↦ (c i v) ^ 2 * (u i) ^ 2 := by
            funext u; dsimp only [U]; ring
          rw [hpow, integral_const_mul,
            integral_eval_pi ν i (fun t ↦ t ^ 2) (measurable_id.pow_const 2), hvar i, mul_one]
        have h2p_le : ∑ i ∈ S, ∫ u, (U i u) ^ (2 * p) ∂Measure.pi ν ≤
            B ^ (2 * p - 4) * M4 * ∑ i ∈ S, (c i v) ^ (2 * p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hpow : (fun u : Fin d → ℝ ↦ (U i u) ^ (2 * p)) =
              fun u ↦ (c i v) ^ (2 * p) * (u i) ^ (2 * p) := by
            funext u; dsimp only [U]; rw [mul_pow]
          rw [hpow, integral_const_mul,
            integral_eval_pi ν i (fun t ↦ t ^ (2 * p)) (measurable_id.pow_const (2 * p)),
            mul_comm]
          exact mul_le_mul_of_nonneg_right
            (integral_pow_two_mul_le_of_ae_bdd (hB i) hB1 (hm4 i) hp2)
            ((even_two_mul p).pow_nonneg _)
        rw [hsq_eq] at hros
        exact hros.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2p_le)
          (rosenthalEvenConst_nonneg p))
      have hpart1 : ∫ v, (v ⬝ᵥ (MS *ᵥ v)) ^ p ∂Measure.pi ν ≤
          (2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) * M4 ^ p * E := by
        have hih := integral_quadForm_sub_trace_pow_two_pow_le_pi ν hmean hvar hm4 hB hB1 hM4 k MS
        have htr_nn : 0 ≤ MS.trace := by
          have : MS.trace = Matrix.frobeniusSq (Matrix.blockMatrix S A) := by
            simp only [MS, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.frobeniusSq_def, ← sq]
            exact Finset.sum_comm
          rw [this]; exact Matrix.frobeniusSq_nonneg _
        have hpt (v : Fin d → ℝ) :
            (v ⬝ᵥ (MS *ᵥ v)) ^ p ≤
              (2 : ℝ) ^ (p - 1) * ((v ⬝ᵥ (MS *ᵥ v) - MS.trace) ^ p + MS.trace ^ p) := by
          have hv_nn : 0 ≤ v ⬝ᵥ (MS *ᵥ v) := by
            rw [← hquad_MS v]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hev : Even p := ⟨2 ^ k, by dsimp only [p]; rw [pow_succ]; ring⟩
          calc (v ⬝ᵥ (MS *ᵥ v)) ^ p
              = |(v ⬝ᵥ (MS *ᵥ v) - MS.trace) + MS.trace| ^ p := by
                rw [sub_add_cancel, abs_of_nonneg hv_nn]
            _ ≤ (|v ⬝ᵥ (MS *ᵥ v) - MS.trace| + MS.trace) ^ p :=
                pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_add_le _ _).trans (by rw [abs_of_nonneg htr_nn])) p
            _ ≤ (2 : ℝ) ^ (p - 1) * (|v ⬝ᵥ (MS *ᵥ v) - MS.trace| ^ p + MS.trace ^ p) :=
                add_pow_le_two_pow (abs_nonneg _) htr_nn (by omega)
            _ = (2 : ℝ) ^ (p - 1) * ((v ⬝ᵥ (MS *ᵥ v) - MS.trace) ^ p + MS.trace ^ p) := by
                rw [hev.pow_abs]
        have hint_lhs : Integrable (fun v ↦ (v ⬝ᵥ (MS *ᵥ v)) ^ p) (Measure.pi ν) := by
          simpa only [sub_zero] using integrable_quadForm_pow_pi ν hB hB1 MS 0 p
        have hint_sub :
            Integrable (fun v ↦ (v ⬝ᵥ (MS *ᵥ v) - MS.trace) ^ p) (Measure.pi ν) :=
          integrable_quadForm_pow_pi ν hB hB1 MS MS.trace p
        have hih_le : ∫ v, (v ⬝ᵥ (MS *ᵥ v) - MS.trace) ^ p ∂Measure.pi ν ≤
            quadMomentConst k * M4 ^ p * E := by
          have hMS_F : Matrix.frobeniusSq MS ≤ ‖A‖ ^ 2 * Matrix.frobeniusSq A :=
            Matrix.frobeniusSq_transpose_mul_blockMatrix_le S A
          have hMS_op : ‖MS‖ ≤ ‖A‖ ^ 2 :=
            Matrix.l2_opNorm_transpose_mul_blockMatrix_le S A
          have hMS_F_nn : 0 ≤ Matrix.frobeniusSq MS := Matrix.frobeniusSq_nonneg MS
          have hsub1 : Matrix.frobeniusSq MS ^ (2 ^ k) ≤ Matrix.frobeniusSq A ^ p := by
            calc Matrix.frobeniusSq MS ^ (2 ^ k)
                ≤ (‖A‖ ^ 2 * Matrix.frobeniusSq A) ^ (2 ^ k) :=
                  pow_le_pow_left₀ hMS_F_nn hMS_F _
              _ ≤ (Matrix.frobeniusSq A * Matrix.frobeniusSq A) ^ (2 ^ k) :=
                  pow_le_pow_left₀ (by positivity)
                    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_sq_le_frobeniusSq A) hF_nn) _
              _ = Matrix.frobeniusSq A ^ p := by
                  rw [← sq, ← pow_mul]; congr 1; dsimp only [p]; rw [pow_succ]; ring
          have hsub2 : B ^ (2 * p - 4) * ‖MS‖ ^ (p - 2) * Matrix.frobeniusSq MS ≤
              B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A := by
            have hBpow : B ^ (2 * p - 4) ≤ B ^ (4 * p - 4) :=
              pow_le_pow_right₀ hB1 (by omega)
            have hApow : ‖MS‖ ^ (p - 2) * Matrix.frobeniusSq MS ≤
                ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A := by
              calc ‖MS‖ ^ (p - 2) * Matrix.frobeniusSq MS
                  ≤ (‖A‖ ^ 2) ^ (p - 2) * (‖A‖ ^ 2 * Matrix.frobeniusSq A) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hMS_op _) hMS_F
                      hMS_F_nn (by positivity)
                _ = (‖A‖ ^ (2 * (p - 2)) * ‖A‖ ^ 2) * Matrix.frobeniusSq A := by
                    rw [← pow_mul]; ring
                _ = ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A := by
                    rw [← pow_add]; congr 2; omega
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul hBpow hApow (mul_nonneg (by positivity) hMS_F_nn) (by positivity)
          have hMS_rhs_nn : 0 ≤ Matrix.frobeniusSq MS ^ (2 ^ k) +
              B ^ (2 * p - 4) * ‖MS‖ ^ (p - 2) * Matrix.frobeniusSq MS :=
            add_nonneg (pow_nonneg hMS_F_nn _) (mul_nonneg (by positivity) hMS_F_nn)
          have hqM4_nn : 0 ≤ quadMomentConst k * M4 ^ p :=
            mul_nonneg (quadMomentConst_pos k).le (by positivity)
          calc ∫ v, (v ⬝ᵥ (MS *ᵥ v) - MS.trace) ^ p ∂Measure.pi ν
              ≤ quadMomentConst k * M4 ^ (2 ^ k) *
                  (Matrix.frobeniusSq MS ^ (2 ^ k) +
                    B ^ (2 * p - 4) * ‖MS‖ ^ (p - 2) * Matrix.frobeniusSq MS) := hih
            _ ≤ quadMomentConst k * M4 ^ p * E :=
                mul_le_mul (mul_le_mul_of_nonneg_left hM4_half_p (quadMomentConst_pos k).le)
                  (add_le_add hsub1 hsub2) hMS_rhs_nn hqM4_nn
        have htr_le : MS.trace ^ p ≤ M4 ^ p * E := by
          have h1 : MS.trace ^ p ≤ Matrix.frobeniusSq A ^ p :=
            pow_le_pow_left₀ htr_nn (Matrix.trace_transpose_mul_blockMatrix_le S A) p
          have h2 : Matrix.frobeniusSq A ^ p ≤ E := by
            dsimp only [E]; linarith [show 0 ≤ B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) *
              Matrix.frobeniusSq A by positivity]
          calc MS.trace ^ p ≤ 1 * E := by linarith
            _ ≤ M4 ^ p * E := mul_le_mul_of_nonneg_right hM4_one_p hE_nn
        calc ∫ v, (v ⬝ᵥ (MS *ᵥ v)) ^ p ∂Measure.pi ν
            ≤ ∫ v, (2 : ℝ) ^ (p - 1) *
                ((v ⬝ᵥ (MS *ᵥ v) - MS.trace) ^ p + MS.trace ^ p) ∂Measure.pi ν :=
              integral_mono hint_lhs ((hint_sub.add (integrable_const _)).const_mul _) hpt
          _ = (2 : ℝ) ^ (p - 1) *
                (∫ v, (v ⬝ᵥ (MS *ᵥ v) - MS.trace) ^ p ∂Measure.pi ν + MS.trace ^ p) := by
              rw [integral_const_mul, integral_add hint_sub (integrable_const _)]
              simp
          _ ≤ (2 : ℝ) ^ (p - 1) * (quadMomentConst k * M4 ^ p * E + M4 ^ p * E) :=
              mul_le_mul_of_nonneg_left (add_le_add hih_le htr_le) (by positivity)
          _ = (2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) * M4 ^ p * E := by ring
      have hint_ci (i : Fin d) : Integrable (fun v ↦ (c i v) ^ (2 * p)) (Measure.pi ν) := by
        have hae : ∀ᵐ v ∂Measure.pi ν, ∀ j, |v j| ≤ B :=
          ae_all_iff.2 fun j ↦ (measurePreserving_eval ν j).quasiMeasurePreserving.ae (hB j)
        have hm : Measurable (fun v : Fin d → ℝ ↦ (c i v) ^ (2 * p)) :=
          (Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul (measurable_pi_apply j)).pow_const _
        refine Integrable.of_bound hm.aestronglyMeasurable
          (((∑ j ∈ Sᶜ, |A i j|) * B) ^ (2 * p)) (hae.mono fun v hv ↦ ?_)
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
        dsimp only [c]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      have hpart2 : B ^ (2 * p - 4) * M4 *
          ∑ i ∈ S, ∫ v, (c i v) ^ (2 * p) ∂Measure.pi ν ≤
          2 * rosenthalEvenConst p * M4 ^ p * E := by
        have hci_le (i : Fin d) : ∫ v, (c i v) ^ (2 * p) ∂Measure.pi ν ≤
            rosenthalEvenConst p * (1 + B ^ (2 * p - 4) * M4) * ‖A‖ ^ (2 * p - 2) *
              ∑ j ∈ Sᶜ, (A i j) ^ 2 := by
          let W : Fin d → (Fin d → ℝ) → ℝ := fun j v ↦ A i j * v j
          have hW_indep : iIndepFun W (Measure.pi ν) :=
            (iIndepFun_pi (fun _ ↦ aemeasurable_id)).comp (fun j t ↦ A i j * t)
              (fun _ ↦ measurable_const.mul measurable_id)
          have hW_int (j : Fin d) (r : ℕ) :
              Integrable (fun v ↦ (W j v) ^ r) (Measure.pi ν) := by
            have hpow :
                (fun v : Fin d → ℝ ↦ (W j v) ^ r) = fun v ↦ (A i j) ^ r * (v j) ^ r := by
              funext v; dsimp only [W]; rw [mul_pow]
            rw [hpow]
            exact (integrable_coord_pow_pi ν hB j r).const_mul _
          have hW_zero (j : Fin d) : ∫ v, W j v ∂Measure.pi ν = 0 := by
            dsimp only [W]
            rw [integral_const_mul, integral_eval_pi ν j (fun t ↦ t) measurable_id,
              hmean j, mul_zero]
          have hros := integral_sum_pow_two_mul_le hW_indep (by omega : 1 ≤ p) Sᶜ
            (fun j _ ↦ by simpa only [pow_one] using hW_int j 1)
            (fun j _ ↦ hW_int j (2 * p)) (fun j _ ↦ hW_zero j)
          have hrow_le : ∑ j ∈ Sᶜ, (A i j) ^ 2 ≤ ‖A‖ ^ 2 :=
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
              (Matrix.sum_row_sq_le_l2_opNorm_sq A i)
          have hw1 : (∑ j ∈ Sᶜ, ∫ v, (W j v) ^ 2 ∂Measure.pi ν) ^ p ≤
              ‖A‖ ^ (2 * p - 2) * ∑ j ∈ Sᶜ, (A i j) ^ 2 := by
            have hsum_eq : ∑ j ∈ Sᶜ, ∫ v, (W j v) ^ 2 ∂Measure.pi ν =
                ∑ j ∈ Sᶜ, (A i j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hpow :
                  (fun v : Fin d → ℝ ↦ (W j v) ^ 2) = fun v ↦ (A i j) ^ 2 * (v j) ^ 2 := by
                funext v; dsimp only [W]; ring
              rw [hpow, integral_const_mul,
                integral_eval_pi ν j (fun t ↦ t ^ 2) (measurable_id.pow_const 2),
                hvar j, mul_one]
            rw [hsum_eq]
            have hexp : (∑ j ∈ Sᶜ, (A i j) ^ 2) ^ p =
                (∑ j ∈ Sᶜ, (A i j) ^ 2) ^ (p - 1) * ∑ j ∈ Sᶜ, (A i j) ^ 2 := by
              conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
            rw [hexp]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            calc (∑ j ∈ Sᶜ, (A i j) ^ 2) ^ (p - 1)
                ≤ (‖A‖ ^ 2) ^ (p - 1) :=
                  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hrow_le _
              _ = ‖A‖ ^ (2 * p - 2) := by rw [← pow_mul]; congr 1; omega
          have hw2 : ∑ j ∈ Sᶜ, ∫ v, (W j v) ^ (2 * p) ∂Measure.pi ν ≤
              B ^ (2 * p - 4) * M4 * ‖A‖ ^ (2 * p - 2) * ∑ j ∈ Sᶜ, (A i j) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hpow : (fun v : Fin d → ℝ ↦ (W j v) ^ (2 * p)) =
                fun v ↦ (A i j) ^ (2 * p) * (v j) ^ (2 * p) := by
              funext v; dsimp only [W]; rw [mul_pow]
            rw [hpow, integral_const_mul,
              integral_eval_pi ν j (fun t ↦ t ^ (2 * p)) (measurable_id.pow_const (2 * p))]
            have hA_pow : (A i j) ^ (2 * p) ≤ ‖A‖ ^ (2 * p - 2) * (A i j) ^ 2 := by
              have he : (A i j) ^ (2 * p) = (A i j) ^ (2 * p - 2) * (A i j) ^ 2 := by
                rw [← pow_add]; congr 1; omega
              rw [he]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hev : Even (2 * p - 2) := ⟨p - 1, by omega⟩
              rw [← hev.pow_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (Matrix.abs_apply_le_l2_opNorm A i j) _
            calc (A i j) ^ (2 * p) * ∫ t, t ^ (2 * p) ∂(ν j)
                ≤ (‖A‖ ^ (2 * p - 2) * (A i j) ^ 2) * (B ^ (2 * p - 4) * M4) :=
                  mul_le_mul hA_pow (integral_pow_two_mul_le_of_ae_bdd (hB j) hB1 (hm4 j) hp2)
                    (integral_nonneg fun t ↦ (even_two_mul p).pow_nonneg t) (by positivity)
              _ = B ^ (2 * p - 4) * M4 * ‖A‖ ^ (2 * p - 2) * (A i j) ^ 2 := by ring
          calc ∫ v, (c i v) ^ (2 * p) ∂Measure.pi ν
              ≤ rosenthalEvenConst p *
                  ((∑ j ∈ Sᶜ, ∫ v, (W j v) ^ 2 ∂Measure.pi ν) ^ p +
                    ∑ j ∈ Sᶜ, ∫ v, (W j v) ^ (2 * p) ∂Measure.pi ν) := hros
            _ ≤ rosenthalEvenConst p *
                  (‖A‖ ^ (2 * p - 2) * ∑ j ∈ Sᶜ, (A i j) ^ 2 +
                    B ^ (2 * p - 4) * M4 * ‖A‖ ^ (2 * p - 2) * ∑ j ∈ Sᶜ, (A i j) ^ 2) :=
                mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) (rosenthalEvenConst_nonneg p)
            _ = rosenthalEvenConst p * (1 + B ^ (2 * p - 4) * M4) * ‖A‖ ^ (2 * p - 2) *
                  ∑ j ∈ Sᶜ, (A i j) ^ 2 := by ring
        have hsum_A : ∑ i ∈ S, ∑ j ∈ Sᶜ, (A i j) ^ 2 ≤ Matrix.frobeniusSq A := by
          rw [Matrix.frobeniusSq_def]
          exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
        have hcoeff : B ^ (2 * p - 4) * M4 * (1 + B ^ (2 * p - 4) * M4) ≤
            2 * M4 ^ p * B ^ (4 * p - 4) := by
          have hb1 : B ^ (2 * p - 4) ≤ B ^ (4 * p - 4) := pow_le_pow_right₀ hB1 (by omega)
          have hb2 : B ^ (2 * p - 4) * B ^ (2 * p - 4) ≤ B ^ (4 * p - 4) := by
            rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
          have h1 : B ^ (2 * p - 4) * M4 ≤ M4 ^ p * B ^ (4 * p - 4) := by
            rw [mul_comm (M4 ^ p)]
            exact mul_le_mul hb1 hM4_p (by positivity) (by positivity)
          have h2 : B ^ (2 * p - 4) * M4 * (B ^ (2 * p - 4) * M4) ≤
              M4 ^ p * B ^ (4 * p - 4) := by
            calc B ^ (2 * p - 4) * M4 * (B ^ (2 * p - 4) * M4)
                = (B ^ (2 * p - 4) * B ^ (2 * p - 4)) * M4 ^ 2 := by ring
              _ ≤ B ^ (4 * p - 4) * M4 ^ p :=
                  mul_le_mul hb2 hM4_sq_p (by positivity) (by positivity)
              _ = M4 ^ p * B ^ (4 * p - 4) := by ring
          nlinarith
        have hE_ge : B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A ≤ E := by
          dsimp only [E]; linarith [show 0 ≤ Matrix.frobeniusSq A ^ p by positivity]
        have hros_nn : 0 ≤ rosenthalEvenConst p := rosenthalEvenConst_nonneg p
        calc B ^ (2 * p - 4) * M4 * ∑ i ∈ S, ∫ v, (c i v) ^ (2 * p) ∂Measure.pi ν
            ≤ B ^ (2 * p - 4) * M4 * ∑ i ∈ S, (rosenthalEvenConst p *
                (1 + B ^ (2 * p - 4) * M4) * ‖A‖ ^ (2 * p - 2) *
                ∑ j ∈ Sᶜ, (A i j) ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hci_le i) (by positivity)
          _ = rosenthalEvenConst p * (B ^ (2 * p - 4) * M4 * (1 + B ^ (2 * p - 4) * M4)) *
                (‖A‖ ^ (2 * p - 2) * ∑ i ∈ S, ∑ j ∈ Sᶜ, (A i j) ^ 2) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ rosenthalEvenConst p * (2 * M4 ^ p * B ^ (4 * p - 4)) *
                (‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcoeff hros_nn)
                (mul_le_mul_of_nonneg_left hsum_A (by positivity)) (by positivity)
                (mul_nonneg hros_nn (by positivity))
          _ = 2 * rosenthalEvenConst p * M4 ^ p *
                (B ^ (4 * p - 4) * ‖A‖ ^ (2 * p - 2) * Matrix.frobeniusSq A) := by ring
          _ ≤ 2 * rosenthalEvenConst p * M4 ^ p * E :=
              mul_le_mul_of_nonneg_left hE_ge
                (mul_nonneg (mul_nonneg (by norm_num) hros_nn) (by positivity))
      have hint_inner :
          Integrable (fun v ↦ ∫ u, (∑ i ∈ S, c i v * u i) ^ (2 * p) ∂Measure.pi ν)
            (Measure.pi ν) := by
        have hmp := measurePreserving_subsetSplice ν S
        have hint_prod : Integrable (fun uv : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (OS S (subsetSplice S uv.1 uv.2)) ^ (2 * p))
            ((Measure.pi ν).prod (Measure.pi ν)) :=
          hmp.integrable_comp_of_integrable hint_OS
        exact (hint_prod.swap.integral_prod_left).congr (.of_forall fun v ↦
          integral_congr_ae (.of_forall fun u ↦ by
            dsimp only [Function.comp_apply, Prod.swap_prod_mk]
            rw [hOS_splice]))
      have hint_MS : Integrable (fun v ↦ (v ⬝ᵥ (MS *ᵥ v)) ^ p) (Measure.pi ν) := by
        simpa only [sub_zero] using integrable_quadForm_pow_pi ν hB hB1 MS 0 p
      have hint_rhs : Integrable (fun v ↦ rosenthalEvenConst p * ((v ⬝ᵥ (MS *ᵥ v)) ^ p +
          B ^ (2 * p - 4) * M4 * ∑ i ∈ S, (c i v) ^ (2 * p))) (Measure.pi ν) :=
        (hint_MS.add ((integrable_finsetSum S fun i _ ↦ hint_ci i).const_mul _)).const_mul _
      calc ∫ x, (OS S x) ^ (2 * p) ∂Measure.pi ν
          = ∫ v, (∫ u, (∑ i ∈ S, c i v * u i) ^ (2 * p) ∂Measure.pi ν)
              ∂Measure.pi ν := hprod_eq
        _ ≤ ∫ v, rosenthalEvenConst p * ((v ⬝ᵥ (MS *ᵥ v)) ^ p +
              B ^ (2 * p - 4) * M4 * ∑ i ∈ S, (c i v) ^ (2 * p)) ∂Measure.pi ν :=
            integral_mono hint_inner hint_rhs hinner
        _ = rosenthalEvenConst p * (∫ v, (v ⬝ᵥ (MS *ᵥ v)) ^ p ∂Measure.pi ν +
              B ^ (2 * p - 4) * M4 * ∑ i ∈ S, ∫ v, (c i v) ^ (2 * p) ∂Measure.pi ν) := by
            rw [integral_const_mul,
              integral_add hint_MS ((integrable_finsetSum S fun i _ ↦ hint_ci i).const_mul _),
              integral_const_mul, integral_finsetSum S fun i _ ↦ hint_ci i]
        _ ≤ rosenthalEvenConst p *
              ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) * M4 ^ p * E +
                2 * rosenthalEvenConst p * M4 ^ p * E) :=
            mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (rosenthalEvenConst_nonneg p)
        _ = rosenthalEvenConst p *
              ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p) *
              M4 ^ p * E := by ring
    have hO_bound : ∫ x, (O x) ^ (2 * p) ∂Measure.pi ν ≤
        (4 : ℝ) ^ (2 * p) * rosenthalEvenConst p *
          ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p) *
          M4 ^ p * E := by
      have hO_dec (x : Fin d → ℝ) :
          O x = (4 : ℝ) * (((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), OS S x) := by
        have h := sum_offDiag_eq_decoupled (fun i j ↦ if i = j then 0 else A i j * x i * x j)
          (fun i ↦ by simp)
        have hS (S : Finset (Fin d)) :
            ∑ i ∈ S, ∑ j ∈ Sᶜ, (if i = j then 0 else A i j * x i * x j) = OS S x := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i ≠ j := fun hij ↦ (Finset.mem_compl.1 hj) (by rwa [← hij])
          simp only [hne, ↓reduceIte]
        simp_rw [hS] at h
        rw [show O x = _ from h]; ring
      have hO_pt (x : Fin d → ℝ) :
          (O x) ^ (2 * p) ≤
            (4 : ℝ) ^ (2 * p) *
              (((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), (OS S x) ^ (2 * p)) := by
        rw [hO_dec x, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcard : (Finset.univ : Finset (Finset (Fin d))).card = 2 ^ d := by
          simp [Fintype.card_fin]
        have hconv := (convexOn_pow (2 * p)).map_sum_le (t := Finset.univ)
          (w := fun _ : Finset (Fin d) ↦ ((2 : ℝ) ^ d)⁻¹) (p := fun S ↦ |OS S x|)
          (fun _ _ ↦ by positivity) (by simp [hcard]) (fun _ _ ↦ abs_nonneg _)
        simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
        have habs : |((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), OS S x| ≤
            ((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), |OS S x| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        calc (((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), OS S x) ^ (2 * p)
            = |((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), OS S x| ^ (2 * p) :=
              ((even_two_mul p).pow_abs _).symm
          _ ≤ (((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), |OS S x|) ^ (2 * p) :=
              pow_le_pow_left₀ (abs_nonneg _) habs _
          _ ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), |OS S x| ^ (2 * p) := hconv
          _ = ((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), (OS S x) ^ (2 * p) := by
              congr 1; exact Finset.sum_congr rfl fun S _ ↦ (even_two_mul p).pow_abs _
      have hint_O : Integrable (fun x ↦ (O x) ^ (2 * p)) (Measure.pi ν) := by
        let A₀ : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ if i = j then 0 else A i j
        have hO_q (x : Fin d → ℝ) : O x = x ⬝ᵥ (A₀ *ᵥ x) := by
          simp only [O, A₀, dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        simpa only [sub_zero, hO_q] using integrable_quadForm_pow_pi ν hB hB1 A₀ 0 (2 * p)
      have hint_OS (S : Finset (Fin d)) :
          Integrable (fun x ↦ (OS S x) ^ (2 * p)) (Measure.pi ν) := by
        simpa only [sub_zero, hOS_eq_quad] using
          integrable_quadForm_pow_pi ν hB hB1 (Matrix.blockMatrix S A) 0 (2 * p)
      have hcard : (Finset.univ : Finset (Finset (Fin d))).card = 2 ^ d := by
        simp [Fintype.card_fin]
      calc ∫ x, (O x) ^ (2 * p) ∂Measure.pi ν
          ≤ ∫ x, (4 : ℝ) ^ (2 * p) *
              (((2 : ℝ) ^ d)⁻¹ * ∑ S : Finset (Fin d), (OS S x) ^ (2 * p))
              ∂Measure.pi ν :=
            integral_mono hint_O
              (((integrable_finsetSum _ fun S _ ↦ hint_OS S).const_mul _).const_mul _) hO_pt
        _ = (4 : ℝ) ^ (2 * p) *
              (((2 : ℝ) ^ d)⁻¹ *
                ∑ S : Finset (Fin d), ∫ x, (OS S x) ^ (2 * p) ∂Measure.pi ν) := by
            rw [integral_const_mul, integral_const_mul,
              integral_finsetSum _ fun S _ ↦ hint_OS S]
        _ ≤ (4 : ℝ) ^ (2 * p) * (((2 : ℝ) ^ d)⁻¹ * ∑ _S : Finset (Fin d),
              (rosenthalEvenConst p *
                ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p) *
                M4 ^ p * E)) := by
            gcongr with S; exact hOS_bound S
        _ = (4 : ℝ) ^ (2 * p) * rosenthalEvenConst p *
              ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p) *
              M4 ^ p * E := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              ← mul_assoc (((2 : ℝ) ^ d)⁻¹), inv_mul_cancel₀ (by positivity), one_mul]
            ring
    have hint_D : Integrable (fun x ↦ (D x) ^ (2 * p)) (Measure.pi ν) := by
      let Ad : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i ↦ A i i)
      have hD_q (x : Fin d → ℝ) : D x = x ⬝ᵥ (Ad *ᵥ x) - Ad.trace := by
        simp only [D, Ad, dotProduct, Matrix.mulVec_diagonal, Matrix.trace, Matrix.diag_apply,
          Matrix.diagonal_apply_eq, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simpa only [hD_q] using integrable_quadForm_pow_pi ν hB hB1 Ad Ad.trace (2 * p)
    have hint_O : Integrable (fun x ↦ (O x) ^ (2 * p)) (Measure.pi ν) := by
      let A₀ : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ if i = j then 0 else A i j
      have hO_q (x : Fin d → ℝ) : O x = x ⬝ᵥ (A₀ *ᵥ x) := by
        simp only [O, A₀, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      simpa only [sub_zero, hO_q] using integrable_quadForm_pow_pi ν hB hB1 A₀ 0 (2 * p)
    have hpt (x : Fin d → ℝ) :
        (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ (2 * p) ≤
          (2 : ℝ) ^ (2 * p - 1) * ((D x) ^ (2 * p) + (O x) ^ (2 * p)) := by
      rw [hsplit x]
      calc (D x + O x) ^ (2 * p) = |D x + O x| ^ (2 * p) := ((even_two_mul p).pow_abs _).symm
        _ ≤ (|D x| + |O x|) ^ (2 * p) := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _
        _ ≤ (2 : ℝ) ^ (2 * p - 1) * (|D x| ^ (2 * p) + |O x| ^ (2 * p)) :=
            add_pow_le_two_pow (abs_nonneg _) (abs_nonneg _) (by omega)
        _ = (2 : ℝ) ^ (2 * p - 1) * ((D x) ^ (2 * p) + (O x) ^ (2 * p)) := by
            rw [(even_two_mul p).pow_abs, (even_two_mul p).pow_abs]
    dsimp only
    rw [hp_eq, h2p_sub4]
    calc ∫ x, (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ (2 * p) ∂Measure.pi ν
        ≤ ∫ x, (2 : ℝ) ^ (2 * p - 1) * ((D x) ^ (2 * p) + (O x) ^ (2 * p)) ∂Measure.pi ν :=
          integral_mono (integrable_quadForm_pow_pi ν hB hB1 A A.trace (2 * p))
            ((hint_D.add hint_O).const_mul _) hpt
      _ = (2 : ℝ) ^ (2 * p - 1) *
            (∫ x, (D x) ^ (2 * p) ∂Measure.pi ν +
              ∫ x, (O x) ^ (2 * p) ∂Measure.pi ν) := by
          rw [integral_const_mul, integral_add hint_D hint_O]
      _ ≤ (2 : ℝ) ^ (2 * p - 1) * (rosenthalEvenConst p * M4 ^ p * E +
            (4 : ℝ) ^ (2 * p) * rosenthalEvenConst p *
              ((2 : ℝ) ^ (p - 1) * (1 + quadMomentConst k) + 2 * rosenthalEvenConst p) *
              M4 ^ p * E) :=
          mul_le_mul_of_nonneg_left (add_le_add hD_bound hO_bound) (by positivity)
      _ = quadMomentConst (k + 1) * M4 ^ p * E := by
          rw [quadMomentConst_succ]; ring

/-- **Bai–Silverstein Lemma 2.7 for real quadratic forms** on an arbitrary probability space
`(Ω, P)` with mutually independent standardized bounded coordinates `X : Fin d → Ω → ℝ`. -/
theorem integral_quadForm_sub_trace_pow_two_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ} {B M4 : ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1)
    (hm4 : ∀ i, ∫ ω, (X i ω) ^ 4 ∂P ≤ M4) (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B)
    (hB1 : 1 ≤ B) (hM4 : 1 ≤ M4) (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    let p := 2 ^ (k + 1)
    ∫ ω, ((fun i ↦ X i ω) ⬝ᵥ (A *ᵥ fun i ↦ X i ω) - A.trace) ^ p ∂P ≤
      quadMomentConst k * M4 ^ (2 ^ k) *
        (Matrix.frobeniusSq A ^ (2 ^ k) +
          B ^ (2 * p - 4) * ‖A‖ ^ (p - 2) * Matrix.frobeniusSq A) := by
  intro p
  let ν : Fin d → Measure ℝ := fun i ↦ P.map (X i)
  have hX_tup : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.2 hX_meas
  have hmap : P.map (fun ω i ↦ X i ω) = Measure.pi ν := hX_indep.map_fun_eq_pi_map hX_meas
  have hν_mean (i : Fin d) : ∫ u, u ∂(ν i) = 0 := by
    dsimp only [ν]
    rw [integral_map (hX_meas i) (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable]
    exact hmean i
  have hν_var (i : Fin d) : ∫ u, u ^ 2 ∂(ν i) = 1 := by
    dsimp only [ν]
    rw [integral_map (hX_meas i) (f := fun u : ℝ ↦ u ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable]
    exact hvar i
  have hν_m4 (i : Fin d) : ∫ u, u ^ 4 ∂(ν i) ≤ M4 := by
    dsimp only [ν]
    rw [integral_map (hX_meas i) (f := fun u : ℝ ↦ u ^ 4)
      (measurable_id.pow_const 4).aestronglyMeasurable]
    exact hm4 i
  have hν_B (i : Fin d) : ∀ᵐ u ∂(ν i), |u| ≤ B := by
    rw [ae_map_iff (hX_meas i) (measurableSet_le continuous_abs.measurable measurable_const)]
    exact hB i
  have hmeas_q : Measurable (fun x : Fin d → ℝ ↦ (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ p) := by
    have hq : Measurable (fun x : Fin d → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul
        (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
    exact (hq.sub measurable_const).pow_const p
  have hLHS :
      ∫ ω, ((fun i ↦ X i ω) ⬝ᵥ (A *ᵥ fun i ↦ X i ω) - A.trace) ^ p ∂P =
        ∫ x, (x ⬝ᵥ (A *ᵥ x) - A.trace) ^ p ∂Measure.pi ν := by
    rw [← hmap, integral_map hX_tup hmeas_q.aestronglyMeasurable]
  rw [hLHS]
  exact integral_quadForm_sub_trace_pow_two_pow_le_pi ν hν_mean hν_var hν_m4 hν_B hB1 hM4 k A

/-- **Bai–Silverstein Lemma 2.7 for complex matrices `A : Matrix (Fin d) (Fin d) ℂ`** and real
independent standardized bounded random vectors `X : Fin d → Ω → ℝ`. -/
theorem integral_norm_quadForm_sub_trace_pow_two_pow_le_complex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ} {B M4 : ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1)
    (hm4 : ∀ i, ∫ ω, (X i ω) ^ 4 ∂P ≤ M4) (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B)
    (hB1 : 1 ≤ B) (hM4 : 1 ≤ M4) (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    let p := 2 ^ (k + 1)
    ∫ ω, ‖star (fun i ↦ (X i ω : ℂ)) ⬝ᵥ
          (A *ᵥ fun i ↦ (X i ω : ℂ)) - A.trace‖ ^ p ∂P ≤
      (2 : ℝ) ^ (2 ^ k) * quadMomentConst k * M4 ^ (2 ^ k) *
        (Matrix.frobeniusSqC A ^ (2 ^ k) +
          B ^ (2 * p - 4) * ‖A‖ ^ (p - 2) * Matrix.frobeniusSqC A) := by
  intro p
  let q : ℕ := 2 ^ k
  have hp_eq : p = 2 * q := by dsimp only [p, q]; rw [pow_succ]; ring
  have hq1 : 1 ≤ q := Nat.one_le_pow k 2 (by norm_num)
  let Are : Matrix (Fin d) (Fin d) ℝ := A.map Complex.re
  let Aim : Matrix (Fin d) (Fin d) ℝ := A.map Complex.im
  let W : Ω → ℂ := fun ω ↦
    star (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (X i ω : ℂ)) - A.trace
  have hre (ω : Ω) :
      (W ω).re = (fun i ↦ X i ω) ⬝ᵥ (Are *ᵥ fun i ↦ X i ω) - Are.trace := by
    simp only [W, Are, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Pi.star_apply,
      Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal, Complex.sub_re, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  have him (ω : Ω) :
      (W ω).im = (fun i ↦ X i ω) ⬝ᵥ (Aim *ᵥ fun i ↦ X i ω) - Aim.trace := by
    simp only [W, Aim, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Pi.star_apply,
      Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal, Complex.sub_im, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, zero_add, add_zero]
  have hpt (ω : Ω) :
      ‖W ω‖ ^ p ≤ (2 : ℝ) ^ (q - 1) * (((W ω).re) ^ p + ((W ω).im) ^ p) := by
    have hsq : ‖W ω‖ ^ 2 = (W ω).re ^ 2 + (W ω).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    calc ‖W ω‖ ^ p = (‖W ω‖ ^ 2) ^ q := by rw [hp_eq, pow_mul]
      _ = ((W ω).re ^ 2 + (W ω).im ^ 2) ^ q := by rw [hsq]
      _ ≤ (2 : ℝ) ^ (q - 1) * (((W ω).re ^ 2) ^ q + ((W ω).im ^ 2) ^ q) :=
          add_pow_le_two_pow (sq_nonneg _) (sq_nonneg _) hq1
      _ = (2 : ℝ) ^ (q - 1) * (((W ω).re) ^ p + ((W ω).im) ^ p) := by
          simp_rw [← pow_mul, ← hp_eq]
  have hX_tup : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.2 hX_meas
  have hmap : P.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ P.map (X i)) :=
    hX_indep.map_fun_eq_pi_map hX_meas
  have hν_B (i : Fin d) : ∀ᵐ u ∂(P.map (X i)), |u| ≤ B := by
    rw [ae_map_iff (hX_meas i) (measurableSet_le continuous_abs.measurable measurable_const)]
    exact hB i
  have hint_real (M : Matrix (Fin d) (Fin d) ℝ) :
      Integrable (fun ω ↦ ((fun i ↦ X i ω) ⬝ᵥ (M *ᵥ fun i ↦ X i ω) - M.trace) ^ p)
        P := by
    have hm : Measurable (fun x : Fin d → ℝ ↦ (x ⬝ᵥ (M *ᵥ x) - M.trace) ^ p) := by
      have hq : Measurable (fun x : Fin d → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul
          (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
      exact (hq.sub measurable_const).pow_const p
    have hint_pi := integrable_quadForm_pow_pi (fun i ↦ P.map (X i)) hν_B hB1 M M.trace p
    rw [← hmap] at hint_pi
    exact (integrable_map_measure hm.aestronglyMeasurable hX_tup).1 hint_pi
  have hint_re : Integrable (fun ω ↦ ((W ω).re) ^ p) P := by
    simpa only [← hre] using hint_real Are
  have hint_im : Integrable (fun ω ↦ ((W ω).im) ^ p) P := by
    simpa only [← him] using hint_real Aim
  have hint_W : Integrable (fun ω ↦ ‖W ω‖ ^ p) P := by
    have hmW : AEMeasurable W P := by
      have hm_c : Measurable (fun x : Fin d → ℝ ↦
          star (fun i ↦ (x i : ℂ)) ⬝ᵥ (A *ᵥ fun i ↦ (x i : ℂ)) - A.trace) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
        refine (Finset.measurable_sum _ fun i _ ↦ ?_).sub measurable_const
        exact (Complex.measurable_ofReal.comp (measurable_pi_apply i)).mul
          (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
            (Complex.measurable_ofReal.comp (measurable_pi_apply j)))
      exact hm_c.comp_aemeasurable hX_tup
    refine ((hint_re.add hint_im).const_mul ((2 : ℝ) ^ (q - 1))).mono'
      (hmW.norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
    exact hpt ω
  have hre_bound := integral_quadForm_sub_trace_pow_two_pow_le hX_meas hX_indep hmean hvar hm4 hB
    hB1 hM4 k Are
  have him_bound := integral_quadForm_sub_trace_pow_two_pow_le hX_meas hX_indep hmean hvar hm4 hB
    hB1 hM4 k Aim
  let E_c : ℝ :=
    Matrix.frobeniusSqC A ^ q + B ^ (2 * p - 4) * ‖A‖ ^ (p - 2) * Matrix.frobeniusSqC A
  have hre_le : ∫ ω, ((W ω).re) ^ p ∂P ≤ quadMomentConst k * M4 ^ q * E_c := by
    simp_rw [hre]
    refine hre_bound.trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (Matrix.frobeniusSq_nonneg _) (Matrix.frobeniusSq_map_re_le A) q)
      (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_map_re_le A) _) (by positivity))
        (Matrix.frobeniusSq_map_re_le A) (Matrix.frobeniusSq_nonneg _) (by positivity)))
      (mul_nonneg (quadMomentConst_pos k).le (by positivity)))
  have him_le : ∫ ω, ((W ω).im) ^ p ∂P ≤ quadMomentConst k * M4 ^ q * E_c := by
    simp_rw [him]
    refine him_bound.trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (Matrix.frobeniusSq_nonneg _) (Matrix.frobeniusSq_map_im_le A) q)
      (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_map_im_le A) _) (by positivity))
        (Matrix.frobeniusSq_map_im_le A) (Matrix.frobeniusSq_nonneg _) (by positivity)))
      (mul_nonneg (quadMomentConst_pos k).le (by positivity)))
  have h2q : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
  calc ∫ ω, ‖W ω‖ ^ p ∂P
      ≤ ∫ ω, (2 : ℝ) ^ (q - 1) * (((W ω).re) ^ p + ((W ω).im) ^ p) ∂P :=
        integral_mono hint_W ((hint_re.add hint_im).const_mul _) hpt
    _ = (2 : ℝ) ^ (q - 1) * (∫ ω, ((W ω).re) ^ p ∂P + ∫ ω, ((W ω).im) ^ p ∂P) := by
        rw [integral_const_mul, integral_add hint_re hint_im]
    _ ≤ (2 : ℝ) ^ (q - 1) * (2 * (quadMomentConst k * M4 ^ q * E_c)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((2 : ℝ) ^ (q - 1) * 2) * quadMomentConst k * M4 ^ q * E_c := by ring
    _ = (2 : ℝ) ^ q * quadMomentConst k * M4 ^ q * E_c := by rw [h2q]

end QuadraticMoment

end ProbabilityTheory
