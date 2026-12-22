module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.RandomMatrix.SparseMatrixDiscrepancy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Spectral Norm Concentration for Sparse Symmetric Bernoulli Random Matrices

Non-asymptotic operator-norm concentration for sparse symmetric random matrices with independent
upper-triangular Bernoulli entries `A i j ~ Ber(P i j)` satisfying `P i j ≤ d / n` and
`c₀ * Real.log n ≤ d`, proved via the Kahn--Szemerédi / Lei--Rinaldo net-discretization and
sparse-discrepancy argument under standard Lean axioms.

## Main declarations

* `Matrix.leiRinaldoC₀`, `Matrix.leiRinaldoC₀_def`, `Matrix.leiRinaldoC₀_nonneg`,
  `Matrix.leiRinaldoC₀_pos`, `Matrix.leiRinaldoC₁`, `Matrix.leiRinaldoC₁_def`,
  `Matrix.leiRinaldoC₁_nonneg`, `Matrix.leiRinaldoC₁_pos`, `Matrix.exp_two_le_leiRinaldoC₁`,
  `Matrix.one_le_leiRinaldoC₁`, `Matrix.leiRinaldoCL`, `Matrix.leiRinaldoCL_def`,
  `Matrix.leiRinaldoCL_nonneg`, `Matrix.leiRinaldoCL_pos`, `Matrix.three_le_leiRinaldoCL`,
  `Matrix.leiRinaldoConst`, `Matrix.leiRinaldoConst_def`, `Matrix.leiRinaldoConst_nonneg`,
  `Matrix.leiRinaldoConst_pos`: explicit universal constants in the Lei--Rinaldo sparse spectral
  norm bound.
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_mul_le_exp_bennettRate`: multiplicative Chernoff
  upper-tail bound formulated from an upper bound `M` on the sum of means.
* `Matrix.iIndepFun_row_of_symm`, `Matrix.halfWeight`, `Matrix.halfWeight_def`,
  `Matrix.halfWeight_nonneg`, `Matrix.halfWeight_le_one`, `Matrix.halfWeight_mem_Icc`,
  `Matrix.halfWeight_empty_left`, `Matrix.halfWeight_empty_right`,
  `Matrix.sum_submatrix_eq_two_mul_sum_halfWeight`, `Matrix.lightWeight`,
  `Matrix.lightWeight_def`, `Matrix.lightWeight_zero`, `Matrix.abs_lightWeight_le`,
  `Matrix.sum_lightPairs_eq_sum_lightWeight`, `Matrix.sum_sq_lightWeight_le`: symmetric
  upper-triangle independence and quadratic/bipartite weight decompositions.
* `Matrix.measureReal_not_hasBoundedRowSum_le`, `Matrix.measureReal_not_hasEdgeDiscrepancy_le`,
  `Matrix.measureReal_exists_net_lightPairs_gt_le`: probabilistic row-sum, bipartite edge
  discrepancy, and light-pairs net bounds.
* `Matrix.measureReal_spectralNorm_sub_gt_of_bernoulli`, `Matrix.measureReal_spectralNorm_sub_le`,
  `Matrix.measureReal_spectralNorm_sub_expected_gt_le`,
  `Matrix.measureReal_spectralNorm_sub_expected_le`: main spectral norm concentration bounds for
  sparse symmetric Bernoulli random matrices.
* `Matrix.exists_nontrivial_sparseBernoulliNorm_witness`: concrete non-vacuity witness on a
  `Fin 2` Bernoulli upper-triangle product space.

## References

* Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So, *Optimal Non-Convex Exact Recovery in
  Stochastic Block Model via Projected Power Method*, arXiv:2106.05644 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval

/-! ### 1. Explicit Lei--Rinaldo Constants -/

namespace Matrix

section ExplicitConstants

/-- Bipartite edge-discrepancy parameter `leiRinaldoC₀ r = 2 * r + 8`. -/
def leiRinaldoC₀ (r : ℝ) : ℝ := 2 * r + 8

/-- Definitional expansion of `Matrix.leiRinaldoC₀`. -/
theorem leiRinaldoC₀_def (r : ℝ) : leiRinaldoC₀ r = 2 * r + 8 := by rfl

/-- Nonnegativity of `Matrix.leiRinaldoC₀` for `0 ≤ r`. -/
theorem leiRinaldoC₀_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ leiRinaldoC₀ r := by
  rw [leiRinaldoC₀_def]; linarith

/-- Positivity of `Matrix.leiRinaldoC₀` for `0 ≤ r`. -/
theorem leiRinaldoC₀_pos {r : ℝ} (hr : 0 ≤ r) : 0 < leiRinaldoC₀ r := by
  rw [leiRinaldoC₀_def]; linarith

/-- Row-sum parameter `leiRinaldoC₁ c₀ r = exp 2 + (r + 3) / c₀`. -/
def leiRinaldoC₁ (c₀ r : ℝ) : ℝ := Real.exp 2 + (r + 3) / c₀

/-- Definitional expansion of `Matrix.leiRinaldoC₁`. -/
theorem leiRinaldoC₁_def (c₀ r : ℝ) : leiRinaldoC₁ c₀ r = Real.exp 2 + (r + 3) / c₀ := by rfl

/-- Nonnegativity of `Matrix.leiRinaldoC₁` for `0 < c₀` and `0 ≤ r`. -/
theorem leiRinaldoC₁_nonneg {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 ≤ r) :
    0 ≤ leiRinaldoC₁ c₀ r := by
  rw [leiRinaldoC₁_def]; exact add_nonneg (Real.exp_pos 2).le (div_nonneg (by linarith) hc₀.le)

/-- Positivity of `Matrix.leiRinaldoC₁` for `0 < c₀` and `0 ≤ r`. -/
theorem leiRinaldoC₁_pos {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 ≤ r) :
    0 < leiRinaldoC₁ c₀ r := by
  rw [leiRinaldoC₁_def]
  exact add_pos (Real.exp_pos 2) (div_pos (by linarith) hc₀)

/-- Lower bound `exp 2 ≤ leiRinaldoC₁ c₀ r` for `0 < c₀` and `0 ≤ r`. -/
theorem exp_two_le_leiRinaldoC₁ {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 ≤ r) :
    Real.exp 2 ≤ leiRinaldoC₁ c₀ r := by
  rw [leiRinaldoC₁_def]; exact le_add_of_nonneg_right (div_nonneg (by linarith) hc₀.le)

/-- Lower bound `1 ≤ leiRinaldoC₁ c₀ r` for `0 < c₀` and `0 ≤ r`. -/
theorem one_le_leiRinaldoC₁ {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 ≤ r) :
    1 ≤ leiRinaldoC₁ c₀ r :=
  (Real.one_le_exp (by norm_num)).trans (exp_two_le_leiRinaldoC₁ hc₀ hr)

/-- Light-pairs net parameter `leiRinaldoCL r = 4 * (log 9 + r + 4) + 4`. -/
def leiRinaldoCL (r : ℝ) : ℝ := 4 * (Real.log 9 + r + 4) + 4

/-- Definitional expansion of `Matrix.leiRinaldoCL`. -/
theorem leiRinaldoCL_def (r : ℝ) : leiRinaldoCL r = 4 * (Real.log 9 + r + 4) + 4 := by rfl

/-- Nonnegativity of `Matrix.leiRinaldoCL` for `0 ≤ r`. -/
theorem leiRinaldoCL_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ leiRinaldoCL r := by
  rw [leiRinaldoCL_def]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9)]

/-- Positivity of `Matrix.leiRinaldoCL` for `0 ≤ r`. -/
theorem leiRinaldoCL_pos {r : ℝ} (hr : 0 ≤ r) : 0 < leiRinaldoCL r := by
  rw [leiRinaldoCL_def]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9)]

/-- Lower bound `3 ≤ leiRinaldoCL r` for `0 ≤ r`. -/
theorem three_le_leiRinaldoCL {r : ℝ} (hr : 0 ≤ r) : 3 ≤ leiRinaldoCL r := by
  rw [leiRinaldoCL_def]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9)]

/-- Overall spectral-norm constant
`2 * (1 + leiRinaldoCL r + heavyPairsConst (leiRinaldoC₁ c₀ r) (leiRinaldoC₀ r))`. -/
def leiRinaldoConst (c₀ r : ℝ) : ℝ :=
  2 * (1 + leiRinaldoCL r + heavyPairsConst (leiRinaldoC₁ c₀ r) (leiRinaldoC₀ r))

/-- Definitional expansion of `Matrix.leiRinaldoConst`. -/
theorem leiRinaldoConst_def (c₀ r : ℝ) :
    leiRinaldoConst c₀ r =
      2 * (1 + leiRinaldoCL r + heavyPairsConst (leiRinaldoC₁ c₀ r) (leiRinaldoC₀ r)) := by rfl

/-- Nonnegativity of `Matrix.leiRinaldoConst` for `0 < c₀` and `0 ≤ r`. -/
theorem leiRinaldoConst_nonneg {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 ≤ r) :
    0 ≤ leiRinaldoConst c₀ r := by
  rw [leiRinaldoConst_def]
  have hCL := leiRinaldoCL_nonneg hr
  have hH := heavyPairsConst_nonneg (leiRinaldoC₁_nonneg hc₀ hr) (leiRinaldoC₀_nonneg hr)
  linarith

/-- Positivity of `Matrix.leiRinaldoConst` for `0 < c₀` and `0 ≤ r`. -/
theorem leiRinaldoConst_pos {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 ≤ r) :
    0 < leiRinaldoConst c₀ r := by
  rw [leiRinaldoConst_def]
  have hCL := leiRinaldoCL_pos hr
  have hH := heavyPairsConst_pos (leiRinaldoC₁_nonneg hc₀ hr) (leiRinaldoC₀_nonneg hr)
  linarith

private lemma rowSum_exp_bound {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 ≤ r)
    (hd : c₀ * Real.log n ≤ d) :
    (n : ℝ) * Real.exp (-d * bennettRate (leiRinaldoC₁ c₀ r - 1)) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2_le_n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  let u : ℝ := leiRinaldoC₁ c₀ r - 1
  have hexp : Real.exp 2 ≤ 1 + u := by
    simpa [u, add_sub_cancel] using exp_two_le_leiRinaldoC₁ hc₀ hr
  have hu_pos : 0 < 1 + u := (Real.exp_pos 2).trans_le hexp
  have hlog_c1 : 2 ≤ Real.log (1 + u) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hexp
  have hrate : (r + 3) / c₀ ≤ bennettRate u := by
    have h1 : u ≤ bennettRate u := by rw [bennettRate_def]; nlinarith
    have h2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hu_ge : (r + 3) / c₀ ≤ u := by dsimp [u]; rw [leiRinaldoC₁_def]; linarith
    exact hu_ge.trans h1
  have hmul_ge : (r + 3) * Real.log n ≤ d * bennettRate u := by
    calc (r + 3) * Real.log n
        = (c₀ * Real.log n) * ((r + 3) / c₀) := by field_simp [hc₀.ne']
      _ ≤ d * ((r + 3) / c₀) := mul_le_mul_of_nonneg_right hd (div_nonneg (by linarith) hc₀.le)
      _ ≤ d * bennettRate u :=
          mul_le_mul_of_nonneg_left hrate ((mul_pos hc₀ hlog_pos).trans_le hd).le
  have hexp_le : Real.exp (-d * bennettRate u) ≤ (n : ℝ) ^ (-(r + 3)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr
      (by linarith [show Real.log n * -(r + 3) = -((r + 3) * Real.log n) by ring])
  have hrpow : (n : ℝ) * (n : ℝ) ^ (-(r + 3)) = (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-r) := by
    rw [← Real.rpow_one_add' hn_pos.le (by linarith), ← Real.rpow_add hn_pos]
    congr 1; ring
  have hinv_sq : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast,
      show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h2_le_n 2)
  calc (n : ℝ) * Real.exp (-d * bennettRate u)
      ≤ (n : ℝ) * (n : ℝ) ^ (-(r + 3)) := mul_le_mul_of_nonneg_left hexp_le hn_pos.le
    _ = (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-r) := hrpow
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_right hinv_sq (Real.rpow_nonneg hn_pos.le _)

private lemma lightNet_exp_bound {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    let L := leiRinaldoCL r
    2 * (9 : ℝ) ^ n * Real.exp (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3)) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := by
  intro L
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2_le_n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL3 : 3 ≤ L := three_le_leiRinaldoCL hr
  have hL_pos : 0 < L := by linarith
  have hquad_ge : L / 4 ≤ L ^ 2 / (4 + 4 * L / 3) := by
    calc L / 4 = L ^ 2 / (4 * L) := by field_simp [hL_pos.ne']
      _ ≤ L ^ 2 / (4 + 4 * L / 3) :=
          div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)
  have hL4_eq : L / 4 = Real.log 9 + r + 5 := by dsimp [L]; rw [leiRinaldoCL_def]; ring
  have hlog_le_n : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hexp_arg : (n : ℝ) * Real.log 9 + (r * Real.log n + 8) ≤
      (n : ℝ) * L ^ 2 / (4 + 4 * L / 3) := by
    have hmul1 : (n : ℝ) * (Real.log 9 + r + 5) ≤ (n : ℝ) * (L ^ 2 / (4 + 4 * L / 3)) := by
      rw [← hL4_eq]; exact mul_le_mul_of_nonneg_left hquad_ge hn_pos.le
    have hmul2 : r * Real.log n ≤ (n : ℝ) * r := by
      rw [mul_comm (n : ℝ) r]; exact mul_le_mul_of_nonneg_left hlog_le_n hr
    rw [show (n : ℝ) * L ^ 2 / (4 + 4 * L / 3) = (n : ℝ) * (L ^ 2 / (4 + 4 * L / 3)) by ring]
    linarith [show (n : ℝ) * (Real.log 9 + r + 5) =
      (n : ℝ) * Real.log 9 + (n : ℝ) * r + 5 * n by ring]
  have h9_eq : (9 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 9) := by
    rw [exp_natCast_mul, Real.exp_log (by norm_num)]
  have hexp_neg8 : 2 * Real.exp (-8) ≤ 1 / 4 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he8 : (256 : ℝ) ≤ Real.exp 8 := by
      calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 8
        _ = Real.exp 8 := by rw [← exp_natCast_mul]; norm_num
    rw [Real.exp_neg]
    linarith [inv_anti₀ (by positivity : (0 : ℝ) < 256) he8]
  calc 2 * (9 : ℝ) ^ n * Real.exp (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3))
      = 2 * Real.exp ((n : ℝ) * Real.log 9 + (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3))) := by
        rw [h9_eq, mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-(8 : ℝ) + -r * Real.log n) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        linarith [show -(n : ℝ) * L ^ 2 / (4 + 4 * L / 3) =
          -((n : ℝ) * L ^ 2 / (4 + 4 * L / 3)) by ring]
    _ = (2 * Real.exp (-8)) * (n : ℝ) ^ (-r) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hn_pos,
          show -r * Real.log n = Real.log n * -r by ring]; ring
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_right hexp_neg8 (Real.rpow_nonneg hn_pos.le _)

private lemma bennettRate_sub_one_ge_mul_log_div {k : ℝ} (hk : 0 < k) :
    k * Real.log (k / (2 * Real.exp 1)) ≤ bennettRate (k - 1) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiv : Real.log (k / (2 * Real.exp 1)) = Real.log k - (Real.log 2 + 1) := by
    rw [Real.log_div hk.ne' (by positivity), Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
      Real.log_exp]
  rw [bennettRate_def, hdiv, show (1 + (k - 1)) = k by ring]
  nlinarith

private lemma edgeDisc_exp_bound {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ∑ t ∈ Finset.Icc 1 n, (Real.exp 1 * n / t) ^ (2 * t) *
        Real.exp (-(r + 4) * t * Real.log (Real.exp 1 * n / t)) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2_le_n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let term : ℕ → ℝ := fun t ↦ (Real.exp 1 * n / t) ^ (2 * t) *
    Real.exp (-(r + 4) * t * Real.log (Real.exp 1 * n / t))
  have hterm : ∀ t ∈ Finset.Icc 1 n,
      term t ≤ Real.exp (-(r + 2)) * (n : ℝ) ^ (-(r + 2)) := fun t ht ↦ by
    have ht1_r : (1 : ℝ) ≤ t := by exact_mod_cast (Finset.mem_Icc.mp ht).1
    have htn_r : (t : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp ht).2
    have ht_pos : (0 : ℝ) < t := by linarith
    have harg_pos : 0 < Real.exp 1 * n / t := by positivity
    have hpow : (Real.exp 1 * n / t) ^ (2 * t) =
        Real.exp (2 * t * Real.log (Real.exp 1 * n / t)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos harg_pos]; congr 1; push_cast; ring
    have hcomb : term t = Real.exp (-(r + 2) * (t * Real.log (Real.exp 1 * n / t))) := by
      dsimp [term]; rw [hpow, ← Real.exp_add]; congr 1; ring
    have hlog_ge : 1 + Real.log n ≤ t * Real.log (Real.exp 1 * n / t) := by
      rw [Real.log_div (by positivity) ht_pos.ne', Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne',
        Real.log_exp]
      nlinarith [Real.log_le_log ht_pos htn_r, Real.log_le_sub_one_of_pos ht_pos]
    have hrhs_eq : Real.exp (-(r + 2) * (1 + Real.log n)) =
        Real.exp (-(r + 2)) * (n : ℝ) ^ (-(r + 2)) := by
      rw [mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hn_pos]; congr 1; congr 1; ring
    rw [hcomb, ← hrhs_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog_ge (by linarith))
  have hsum_le : ∑ t ∈ Finset.Icc 1 n, term t ≤
      (n : ℝ) * (Real.exp (-(r + 2)) * (n : ℝ) ^ (-(r + 2))) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp)
  have hexp_neg2 : Real.exp (-(r + 2)) ≤ 1 / 4 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 2
        _ = Real.exp 2 := by rw [← exp_natCast_mul]; norm_num
    have hle2 : Real.exp (-(r + 2)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    refine hle2.trans ?_
    rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) he2
  have hrpow : (n : ℝ) * (n : ℝ) ^ (-(r + 2)) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-r) := by
    rw [← Real.rpow_one_add' hn_pos.le (by linarith), ← Real.rpow_add hn_pos]
    congr 1; ring
  have hinv_n : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_one, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h2_le_n
  calc ∑ t ∈ Finset.Icc 1 n, term t
      ≤ Real.exp (-(r + 2)) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-r)) := by
        simpa only [← hrpow, mul_left_comm, mul_assoc] using hsum_le
    _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-r)) :=
        mul_le_mul hexp_neg2 (mul_le_mul_of_nonneg_right hinv_n (Real.rpow_nonneg hn_pos.le _))
          (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := by
        linarith [Real.rpow_nonneg hn_pos.le (-r)]

end ExplicitConstants

end Matrix

/-! ### 2. Upper-Bound-Mean Multiplicative Chernoff Tail -/

namespace ProbabilityTheory.iIndepFun

/-- **Upper-bound-mean multiplicative Chernoff tail**: if `(X i)` is mutually independent on
`(Ω, μ)` with `X i ω ∈ [0, 1]` a.e. for `i ∈ s`, `∑ i ∈ s, μ[X i] ≤ M`, and `1 ≤ C₁`,
then `μ.real {ω | C₁ * M ≤ ∑ i ∈ s, X i ω} ≤ exp (-M * bennettRate (C₁ - 1))`. -/
theorem measureReal_sum_ge_mul_le_exp_bennettRate {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {M C₁ : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hM_ge : ∑ i ∈ s, μ[X i] ≤ M) (hC₁ : 1 ≤ C₁) :
    μ.real {ω | C₁ * M ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-M * bennettRate (C₁ - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hC₁_pos : 0 < C₁ := by linarith
  set m : ℝ := ∑ i ∈ s, μ[X i]
  set t : ℝ := Real.log C₁
  have ht : 0 ≤ t := Real.log_nonneg hC₁
  have hexp_t : Real.exp t = C₁ := Real.exp_log hC₁_pos
  have hexp_t_sub_nn : 0 ≤ Real.exp t - 1 := by linarith
  calc
    μ.real {ω | C₁ * M ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * (C₁ * M)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf (C₁ * M) ht
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 t)
    _ ≤ Real.exp (-t * (C₁ * M)) * Real.exp (m * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left
          (h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 t) (Real.exp_pos _).le
    _ ≤ Real.exp (-t * (C₁ * M)) * Real.exp (M * (C₁ - 1)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_right hM_ge hexp_t_sub_nn).trans_eq (by rw [hexp_t])
    _ = Real.exp (-M * bennettRate (C₁ - 1)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]
        rw [bennettRate_def, show 1 + (C₁ - 1) = C₁ by ring]; ring

end ProbabilityTheory.iIndepFun

/-! ### 3. Symmetric Upper-Triangle Independence and Weight Decompositions -/

namespace Matrix

section SymmetricUpperTriangle

private def symUpperPair {n : ℕ} (i j : Fin n) : {u : Fin n × Fin n // u.1 ≤ u.2} :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), (lt_of_not_ge h).le⟩

private lemma symUpperPair_comm {n : ℕ} (i j : Fin n) :
    symUpperPair i j = symUpperPair j i := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [symUpperPair, hlt.le, not_le.mpr hlt]
  · rfl
  · simp [symUpperPair, hgt.le, not_le.mpr hgt]

private lemma symUpperPair_injective {n : ℕ} (i : Fin n) :
    Function.Injective (symUpperPair i) := by
  intro j₁ j₂ h
  by_cases h1 : i ≤ j₁ <;> by_cases h2 : i ≤ j₂ <;>
    simp only [symUpperPair, h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq,
      true_and, and_true] at h
  · exact h
  · exact absurd (h.1 ▸ le_rfl : i ≤ j₂) h2
  · exact absurd (h.1 ▸ le_rfl : i ≤ j₁) h1
  · exact h

/-- Along any fixed row `i : Fin n`, the entries `j ↦ A · i j` are mutually independent when `A`
is symmetric and its upper-triangular entries are mutually independent. -/
theorem iIndepFun_row_of_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hSymm : ∀ ω, (A ω).IsSymm)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (i : Fin n) :
    ProbabilityTheory.iIndepFun (fun j ω ↦ A ω i j) μ := by
  have hpre := hIndep.precomp (symUpperPair_injective i)
  have heq : (fun (j : Fin n) (ω : Ω) ↦ A ω (symUpperPair i j).val.1 (symUpperPair i j).val.2) =
      fun j ω ↦ A ω i j := by
    ext j ω
    by_cases h : i ≤ j
    · simp [symUpperPair, h]
    · simp only [symUpperPair, h, ↓reduceDIte]
      exact (hSymm ω).apply i j
  exact heq ▸ hpre

/-- Halved upper-triangle weight `halfWeight S T u ∈ {0, 1/2, 1}` representing the bipartite
indicator of `S × T` summed over `{u : Fin n × Fin n // u.1 ≤ u.2}`. -/
def halfWeight {n : ℕ} (S T : Finset (Fin n)) (u : {u : Fin n × Fin n // u.1 ≤ u.2}) : ℝ :=
  if u.val.1 = u.val.2 then
    (if u.val.1 ∈ S ∧ u.val.2 ∈ T then (1 / 2 : ℝ) else 0)
  else
    (if u.val.1 ∈ S ∧ u.val.2 ∈ T then (1 / 2 : ℝ) else 0) +
      (if u.val.2 ∈ S ∧ u.val.1 ∈ T then (1 / 2 : ℝ) else 0)

/-- Definitional expansion of `Matrix.halfWeight`. -/
theorem halfWeight_def {n : ℕ} (S T : Finset (Fin n))
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) :
    halfWeight S T u =
      if u.val.1 = u.val.2 then
        (if u.val.1 ∈ S ∧ u.val.2 ∈ T then (1 / 2 : ℝ) else 0)
      else
        (if u.val.1 ∈ S ∧ u.val.2 ∈ T then (1 / 2 : ℝ) else 0) +
          (if u.val.2 ∈ S ∧ u.val.1 ∈ T then (1 / 2 : ℝ) else 0) := by rfl

/-- Nonnegativity of `Matrix.halfWeight`. -/
theorem halfWeight_nonneg {n : ℕ} (S T : Finset (Fin n))
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) : 0 ≤ halfWeight S T u := by
  rw [halfWeight_def]; split_ifs <;> norm_num

/-- Upper bound `halfWeight S T u ≤ 1`. -/
theorem halfWeight_le_one {n : ℕ} (S T : Finset (Fin n))
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) : halfWeight S T u ≤ 1 := by
  rw [halfWeight_def]; split_ifs <;> norm_num

/-- Unit-interval membership `halfWeight S T u ∈ Set.Icc 0 1`. -/
theorem halfWeight_mem_Icc {n : ℕ} (S T : Finset (Fin n))
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) : halfWeight S T u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨halfWeight_nonneg S T u, halfWeight_le_one S T u⟩

/-- Vanishing of `Matrix.halfWeight` when the left vertex set is empty. -/
@[simp]
theorem halfWeight_empty_left {n : ℕ} (T : Finset (Fin n))
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) : halfWeight ∅ T u = 0 := by
  rw [halfWeight_def]; split_ifs <;> simp_all

/-- Vanishing of `Matrix.halfWeight` when the right vertex set is empty. -/
@[simp]
theorem halfWeight_empty_right {n : ℕ} (S : Finset (Fin n))
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) : halfWeight S ∅ u = 0 := by
  rw [halfWeight_def]; split_ifs <;> simp_all

private lemma sum_upperTri_split {n : ℕ} (f : {u : Fin n × Fin n // u.1 ≤ u.2} → ℝ) :
    ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, f u =
      ∑ i : Fin n, f ⟨(i, i), le_rfl⟩ +
        ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f ⟨p.val, p.property.le⟩ := by
  classical
  let e : (Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}) ≃ {u : Fin n × Fin n // u.1 ≤ u.2} :=
    { toFun := Sum.elim (fun i ↦ ⟨(i, i), le_rfl⟩) (fun p ↦ ⟨p.val, p.property.le⟩)
      invFun := fun u ↦ if h : u.val.1 = u.val.2 then Sum.inl u.val.1 else
        Sum.inr ⟨u.val, lt_of_le_of_ne u.property h⟩
      left_inv := by
        rintro (i | ⟨⟨a, b⟩, hab⟩)
        · simp
        · simp [hab.ne]
      right_inv := by
        rintro ⟨⟨a, b⟩, hab⟩; by_cases h : a = b
        · subst h; simp
        · simp [h] }
  rw [← Fintype.sum_equiv e _ f fun _ ↦ rfl, Fintype.sum_sum_type]; rfl

private lemma sum_prod_split {n : ℕ} (g : Fin n × Fin n → ℝ) :
    ∑ p : Fin n × Fin n, g p =
      ∑ i : Fin n, g (i, i) +
        ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (g p.val + g p.val.swap) := by
  classical
  let e : (Fin n ⊕ ({p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2})) ≃
      Fin n × Fin n :=
    { toFun := Sum.elim (fun i ↦ (i, i)) (Sum.elim (fun p ↦ p.val) (fun p ↦ p.val.swap))
      invFun := fun p ↦ if h1 : p.1 = p.2 then Sum.inl p.1 else
        if h2 : p.1 < p.2 then Sum.inr (Sum.inl ⟨p, h2⟩) else
          Sum.inr (Sum.inr ⟨p.swap, lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)⟩)
      left_inv := by
        rintro (i | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩))
        · simp
        · simp [hab.ne, hab]
        · simp [hab.ne', not_lt.mpr hab.le]
      right_inv := by
        rintro ⟨a, b⟩; by_cases h1 : a = b
        · subst h1; simp
        · by_cases h2 : a < b <;> simp [h1, h2] }
  rw [← Fintype.sum_equiv e _ g fun _ ↦ rfl, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  simp [e]

/-- Symmetric bipartite sum decomposition over the upper triangle
`{u : Fin n × Fin n // u.1 ≤ u.2}`: for any symmetric matrix `M : Matrix (Fin n) (Fin n) ℝ` and
subsets `S, T ⊆ Fin n`, `∑ i ∈ S, ∑ j ∈ T, M i j = 2 * ∑ u, halfWeight S T u * M u.1.1 u.1.2`. -/
theorem sum_submatrix_eq_two_mul_sum_halfWeight {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (S T : Finset (Fin n)) :
    ∑ i ∈ S, ∑ j ∈ T, M i j =
      2 * ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, halfWeight S T u * M u.val.1 u.val.2 := by
  classical
  have hLHS : ∑ i ∈ S, ∑ j ∈ T, M i j =
      ∑ p : Fin n × Fin n, if p.1 ∈ S ∧ p.2 ∈ T then M p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    have houter : ∑ i ∈ S, ∑ j ∈ T, M i j =
        ∑ i : Fin n, if i ∈ S then ∑ j ∈ T, M i j else 0 := by
      simp [Finset.sum_ite_mem]
    rw [houter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, true_and]
      simp [Finset.sum_ite_mem]
    · simp [hi]
  rw [hLHS, sum_prod_split, sum_upperTri_split, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [halfWeight_def]
    simp only [↓reduceIte]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
    have hne : a ≠ b := hab.ne
    have hsym : M b a = M a b := hM.apply a b
    rw [halfWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    change (if a ∈ S ∧ b ∈ T then M a b else 0) + (if b ∈ S ∧ a ∈ T then M b a else 0) =
      2 * (((if a ∈ S ∧ b ∈ T then 1 / 2 else 0) + (if b ∈ S ∧ a ∈ T then 1 / 2 else 0)) * M a b)
    rw [hsym]
    split_ifs <;> ring

/-- Upper-triangle coefficient `lightWeight y d u` for the light-pairs quadratic form on
`Finset.univ \ heavyPairs y d`. -/
def lightWeight {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) : ℝ :=
  if u.val ∈ heavyPairs y d then 0
  else if u.val.1 = u.val.2 then y.ofLp u.val.1 * y.ofLp u.val.2
  else 2 * y.ofLp u.val.1 * y.ofLp u.val.2

/-- Definitional expansion of `Matrix.lightWeight`. -/
theorem lightWeight_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (u : {u : Fin n × Fin n // u.1 ≤ u.2}) :
    lightWeight y d u =
      if u.val ∈ heavyPairs y d then 0
      else if u.val.1 = u.val.2 then y.ofLp u.val.1 * y.ofLp u.val.2
      else 2 * y.ofLp u.val.1 * y.ofLp u.val.2 := by rfl

/-- Vanishing of `Matrix.lightWeight` at the zero vector. -/
@[simp]
theorem lightWeight_zero {n : ℕ} (d : ℝ) (u : {u : Fin n × Fin n // u.1 ≤ u.2}) :
    lightWeight (0 : EuclideanSpace ℝ (Fin n)) d u = 0 := by
  rw [lightWeight_def]; split_ifs <;> simp

/-- Upper bound on each light-pair weight `|lightWeight y d u| ≤ 2 * √d / n` for `0 < n` and
`0 ≤ d`. -/
theorem abs_lightWeight_le {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) {d : ℝ}
    (hd : 0 ≤ d) (u : {u : Fin n × Fin n // u.1 ≤ u.2}) :
    |lightWeight y d u| ≤ 2 * Real.sqrt d / n := by
  have hsqd_nn : 0 ≤ Real.sqrt d := Real.sqrt_zero ▸ Real.sqrt_le_sqrt hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lightWeight_def]; split_ifs with h1 h2
  · rw [abs_zero]; exact div_nonneg (mul_nonneg zero_le_two hsqd_nn) hn_pos.le
  · have hnot : |y.ofLp u.val.1| * |y.ofLp u.val.2| ≤ Real.sqrt d / n := by
      simpa [mem_heavyPairs_iff] using h1
    rw [abs_mul]
    exact hnot.trans (div_le_div_of_nonneg_right (by linarith [hsqd_nn]) hn_pos.le)
  · have hnot : |y.ofLp u.val.1| * |y.ofLp u.val.2| ≤ Real.sqrt d / n := by
      simpa [mem_heavyPairs_iff] using h1
    rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
    linarith [show 2 * (Real.sqrt d / n) = 2 * Real.sqrt d / n by ring]

/-- Upper-triangle representation of the light-pairs quadratic form for a symmetric matrix `M`. -/
theorem sum_lightPairs_eq_sum_lightWeight {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (y : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    ∑ p ∈ Finset.univ \ heavyPairs y d, M p.1 p.2 * y.ofLp p.1 * y.ofLp p.2 =
      ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, lightWeight y d u * M u.val.1 u.val.2 := by
  classical
  have hLHS : ∑ p ∈ Finset.univ \ heavyPairs y d, M p.1 p.2 * y.ofLp p.1 * y.ofLp p.2 =
      ∑ p : Fin n × Fin n,
        if p ∈ heavyPairs y d then 0 else M p.1 p.2 * y.ofLp p.1 * y.ofLp p.2 := by
    have hpart := Finset.sum_sdiff (s₁ := heavyPairs y d) (s₂ := Finset.univ)
      (f := fun p : Fin n × Fin n ↦
        if p ∈ heavyPairs y d then (0 : ℝ) else M p.1 p.2 * y.ofLp p.1 * y.ofLp p.2)
      (Finset.subset_univ _)
    have h0 : ∑ p ∈ heavyPairs y d,
        (if p ∈ heavyPairs y d then (0 : ℝ) else M p.1 p.2 * y.ofLp p.1 * y.ofLp p.2) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [hp]
    have h1 : ∑ p ∈ Finset.univ \ heavyPairs y d,
        (if p ∈ heavyPairs y d then (0 : ℝ) else M p.1 p.2 * y.ofLp p.1 * y.ofLp p.2) =
        ∑ p ∈ Finset.univ \ heavyPairs y d, M p.1 p.2 * y.ofLp p.1 * y.ofLp p.2 :=
      Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_sdiff.mp hp).2]
    linarith
  rw [hLHS, sum_prod_split, sum_upperTri_split]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lightWeight_def]
    simp only [↓reduceIte]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
    have hne : a ≠ b := hab.ne
    have hsym : M b a = M a b := hM.apply a b
    have hswap : (b, a) ∈ heavyPairs y d ↔ (a, b) ∈ heavyPairs y d := by
      simp [mem_heavyPairs_iff, mul_comm]
    rw [lightWeight_def]
    change (if (a, b) ∈ heavyPairs y d then 0 else M a b * y.ofLp a * y.ofLp b) +
        (if (b, a) ∈ heavyPairs y d then 0 else M b a * y.ofLp b * y.ofLp a) =
      (if (a, b) ∈ heavyPairs y d then 0
        else if a = b then y.ofLp a * y.ofLp b else 2 * y.ofLp a * y.ofLp b) * M a b
    rw [ite_eq_right_iff.mpr fun h : a = b ↦ absurd h hne, hsym]
    by_cases hp : (a, b) ∈ heavyPairs y d
    · have hp' : (b, a) ∈ heavyPairs y d := hswap.mpr hp
      simp [hp, hp']
    · have hp' : (b, a) ∉ heavyPairs y d := fun h ↦ hp (hswap.mp h)
      simp only [hp, hp', ↓reduceIte]; ring

/-- Sum-of-squares bound `∑_{i ≤ j} lightWeight y d (i, j) ^ 2 ≤ 2` when `‖y‖ ≤ 1`. -/
theorem sum_sq_lightWeight_le {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1)
    (d : ℝ) :
    ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, lightWeight y d u ^ 2 ≤ 2 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ y.ofLp i ^ 2 * y.ofLp j ^ 2
  have hM : M.IsSymm := by ext i j; simp [M, mul_comm]
  have hterm : ∀ u : {u : Fin n × Fin n // u.1 ≤ u.2},
      lightWeight y d u ^ 2 ≤
          2 * (2 * halfWeight Finset.univ Finset.univ u * M u.val.1 u.val.2) := by
    intro u; rw [lightWeight_def, halfWeight_def]
    have hMnn : 0 ≤ M u.val.1 u.val.2 := by dsimp [M]; positivity
    by_cases h1 : u.val ∈ heavyPairs y d
    · simp only [h1, ↓reduceIte, Finset.mem_univ, and_self]
      split_ifs <;> linarith
    · by_cases h2 : u.val.1 = u.val.2
      · simp only [h1, h2, ↓reduceIte, Finset.mem_univ, and_self, M, Matrix.of_apply]
        linarith [show (y.ofLp u.val.2 * y.ofLp u.val.2) ^ 2 =
            y.ofLp u.val.2 ^ 2 * y.ofLp u.val.2 ^ 2
            by ring,
          show 0 ≤ y.ofLp u.val.2 ^ 2 * y.ofLp u.val.2 ^ 2 by positivity]
      · simp only [h1, h2, ↓reduceIte, Finset.mem_univ, and_self, M, Matrix.of_apply]
        linarith [show (2 * y.ofLp u.val.1 * y.ofLp u.val.2) ^ 2 =
          2 * (2 * ((1 / 2 : ℝ) + 1 / 2) * (y.ofLp u.val.1 ^ 2 * y.ofLp u.val.2 ^ 2)) by ring]
  have hsum_M : ∑ i : Fin n, ∑ j : Fin n, M i j ≤ 1 := by
    have hy_sq : ∑ i : Fin n, y.ofLp i ^ 2 ≤ 1 := by
      have : ∑ i : Fin n, y.ofLp i ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      exact this ▸ (sq_le_one_iff₀ (norm_nonneg y)).mpr hy
    have hnn : 0 ≤ ∑ i : Fin n, y.ofLp i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ i : Fin n, ∑ j : Fin n, M i j
        = (∑ i : Fin n, y.ofLp i ^ 2) * (∑ j : Fin n, y.ofLp j ^ 2) := by
          simp only [M, Matrix.of_apply, Finset.sum_mul_sum]
      _ ≤ 1 * 1 := mul_le_mul hy_sq hy_sq hnn (by norm_num)
      _ = 1 := by norm_num
  calc ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, lightWeight y d u ^ 2
      ≤ ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2},
          2 * (2 * halfWeight Finset.univ Finset.univ u * M u.val.1 u.val.2) :=
        Finset.sum_le_sum fun u _ ↦ hterm u
    _ = 2 * (2 * ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2},
          halfWeight Finset.univ Finset.univ u * M u.val.1 u.val.2) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 2 * ∑ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j ∈ (Finset.univ : Finset (Fin n)), M i j := by
        rw [← sum_submatrix_eq_two_mul_sum_halfWeight hM Finset.univ Finset.univ]
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hsum_M (by norm_num)
    _ = 2 := by norm_num

end SymmetricUpperTriangle

/-! ### 4. Probabilistic Row-Sum, Edge-Discrepancy, and Light-Pairs Bounds -/

section BernoulliConcentration

private lemma ae_mem_Icc_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) μ) :
    ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hX.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

private lemma isSymm_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hSymm : ∀ ω, (A ω).IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ) :
    P.IsSymm := by
  ext i j
  have hi : ∫ ω, A ω i j ∂μ = P i j :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw i j)
  have hj : ∫ ω, A ω j i ∂μ = P j i :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw j i)
  have heq : (fun ω ↦ A ω j i) = (fun ω ↦ A ω i j) := funext fun ω ↦ (hSymm ω).apply i j
  change P j i = P i j
  rw [← hj, heq, hi]

private lemma integral_sub_sq_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) μ) :
    ∫ ω, (X ω - (p : ℝ)) ^ 2 ∂μ = (p : ℝ) * (1 - p) := by
  have hmean := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hX
  have hvar := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hX
  rw [variance_eq_integral hX.aemeasurable, hmean] at hvar
  exact hvar

/-- **Row-sum concentration**: with `C₁ = leiRinaldoC₁ c₀ r`, the probability that any row of `A`
has sum exceeding `C₁ * d` is at most `(1 / 4) * n ^ (-r)`. -/
theorem measureReal_not_hasBoundedRowSum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hd : c₀ * Real.log n ≤ d) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1) (hPd : ∀ i j, P i j ≤ d / n)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ) :
    μ.real {ω | ¬ HasBoundedRowSum (A ω) d (leiRinaldoC₁ c₀ r)} ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hd_pos : 0 < d := (mul_pos hc₀ hlog_pos).trans_le hd
  have hsub : {ω | ¬ HasBoundedRowSum (A ω) d (leiRinaldoC₁ c₀ r)} ⊆
      ⋃ i : Fin n, {ω | leiRinaldoC₁ c₀ r * d ≤ ∑ j : Fin n, A ω i j} := by
    intro ω hω
    simp only [hasBoundedRowSum_iff, not_forall, not_le] at hω
    obtain ⟨i, hi⟩ := hω
    exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
  have hrow : ∀ i : Fin n,
      μ.real {ω | leiRinaldoC₁ c₀ r * d ≤ ∑ j : Fin n, A ω i j} ≤
        Real.exp (-d * bennettRate (leiRinaldoC₁ c₀ r - 1)) := fun i ↦ by
    have hmean_sum : ∑ j ∈ (Finset.univ : Finset (Fin n)), μ[fun ω ↦ A ω i j] ≤ d := by
      calc ∑ j : Fin n, μ[fun ω ↦ A ω i j]
          = ∑ j : Fin n, P i j := Finset.sum_congr rfl fun j _ ↦
            TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw i j)
        _ ≤ ∑ _j : Fin n, (d / n) := Finset.sum_le_sum fun j _ ↦ hPd i j
        _ = d := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
    exact (iIndepFun_row_of_symm hSymm hIndep i).measureReal_sum_ge_mul_le_exp_bennettRate
      (fun j _ ↦ (hLaw i j).aemeasurable)
      (fun j _ ↦ ae_mem_Icc_of_hasLaw_bernoulli (hLaw i j))
      hmean_sum (one_le_leiRinaldoC₁ hc₀ hr.le)
  calc μ.real {ω | ¬ HasBoundedRowSum (A ω) d (leiRinaldoC₁ c₀ r)}
      ≤ μ.real (⋃ i : Fin n, {ω | leiRinaldoC₁ c₀ r * d ≤ ∑ j : Fin n, A ω i j}) :=
        measureReal_mono hsub
    _ ≤ ∑ i : Fin n, μ.real {ω | leiRinaldoC₁ c₀ r * d ≤ ∑ j : Fin n, A ω i j} := by
        simpa using measureReal_biUnion_finset_le (Finset.univ : Finset (Fin n))
          fun i ↦ {ω | leiRinaldoC₁ c₀ r * d ≤ ∑ j : Fin n, A ω i j}
    _ ≤ ∑ _i : Fin n, Real.exp (-d * bennettRate (leiRinaldoC₁ c₀ r - 1)) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) * Real.exp (-d * bennettRate (leiRinaldoC₁ c₀ r - 1)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := rowSum_exp_bound hn hc₀ hr.le hd

private lemma measureReal_not_edgeDiscrepancy_pair_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {r d : ℝ} (hd : 0 < d)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hSymm : ∀ ω, (A ω).IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1)
    (hPd : ∀ i j, P i j ≤ d / n)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ)
    {S T : Finset (Fin n)} (hS : 1 ≤ S.card) (hST : S.card ≤ T.card) :
    μ.real {ω |
      ¬ ((∑ i ∈ S, ∑ j ∈ T, A ω i j) ≤ 2 * Real.exp 2 * ((d / n) * S.card * T.card) ∨
        (∑ i ∈ S, ∑ j ∈ T, A ω i j) *
          Real.log ((∑ i ∈ S, ∑ j ∈ T, A ω i j) /
            (2 * Real.exp 1 * ((d / n) * S.card * T.card))) ≤
          leiRinaldoC₀ r * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card))} ≤
      Real.exp (-(r + 4) * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card)) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hT_pos : (0 : ℝ) < T.card := by exact_mod_cast (hS.trans hST)
  let μ₀ : ℝ := (d / n) * S.card * T.card
  have hμ₀_pos : 0 < μ₀ := by positivity
  let M' : ℝ := μ₀ / 2
  have hM'_pos : 0 < M' := half_pos hμ₀_pos
  let R : ℝ := leiRinaldoC₀ r * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card)
  let f : ℝ → ℝ := fun k ↦ k * μ₀ * Real.log (k / (2 * Real.exp 1))
  let a : ℝ := 2 * Real.exp 2
  have ha_pos : 0 < a := by positivity
  have ha_ge1 : 1 ≤ a := by dsimp [a]; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog_ge1 : ∀ {k : ℝ}, a ≤ k → 1 ≤ Real.log (k / (2 * Real.exp 1)) := fun {k} hk ↦ by
    have hmul : Real.exp 1 * (2 * Real.exp 1) ≤ k := by
      calc Real.exp 1 * (2 * Real.exp 1) = 2 * (Real.exp 1 * Real.exp 1) := by ring
        _ = 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        _ ≤ k := hk
    have hdiv : Real.exp 1 ≤ k / (2 * Real.exp 1) := (le_div_iff₀ (by positivity)).mpr hmul
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (k / (2 * Real.exp 1)) := Real.log_le_log (Real.exp_pos 1) hdiv
  have hmono_f : ∀ {k₁ k₂ : ℝ}, a ≤ k₁ → k₁ < k₂ → f k₁ < f k₂ := fun {k₁ k₂} hk₁ h12 ↦ by
    have hk₁_pos : 0 < k₁ := ha_pos.trans_le hk₁
    have hlog1 : 0 < Real.log (k₁ / (2 * Real.exp 1)) := lt_of_lt_of_le zero_lt_one (hlog_ge1 hk₁)
    have hlog12 : Real.log (k₁ / (2 * Real.exp 1)) < Real.log (k₂ / (2 * Real.exp 1)) :=
      Real.log_lt_log (div_pos hk₁_pos (by positivity))
        (div_lt_div_of_pos_right h12 (by positivity))
    exact mul_lt_mul (mul_lt_mul_of_pos_right h12 hμ₀_pos) hlog12.le hlog1
      (mul_nonneg (hk₁_pos.trans h12).le hμ₀_pos.le)
  have hk₀_exists : ∃ k₀ : ℝ, a ≤ k₀ ∧ R ≤ f k₀ ∧ (∀ k : ℝ, a < k → R < f k → k₀ ≤ k) := by
    by_cases hfa : R < f a
    · exact ⟨a, le_rfl, hfa.le, fun _ hk _ ↦ hk.le⟩
    · let b : ℝ := max a (R / μ₀)
      have hab : a ≤ b := le_max_left _ _
      have hfb : R ≤ f b := by
        have hbm : R ≤ b * μ₀ := (div_le_iff₀ hμ₀_pos).mp (le_max_right _ _)
        calc R = R * 1 := (mul_one R).symm
          _ ≤ (b * μ₀) * Real.log (b / (2 * Real.exp 1)) :=
              mul_le_mul hbm (hlog_ge1 hab) (by norm_num) (by positivity)
      have hcont : ContinuousOn f (Set.Icc a b) :=
        (continuous_id.mul continuous_const).continuousOn.mul
          (ContinuousOn.log (continuous_id.div_const _).continuousOn fun k hk ↦
            by have : 0 < k := ha_pos.trans_le hk.1; positivity)
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := intermediate_value_Icc hab hcont ⟨le_of_not_gt hfa, hfb⟩
      refine ⟨k₀, hk₀_mem.1, hk₀_eq.ge, fun k hk_gt hfk ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact absurd (hmono_f hk_gt.le hlt) (not_lt.mpr (hk₀_eq ▸ hfk).le)
  obtain ⟨k₀, hk₀_ge, hfk₀_ge, hk₀_imp⟩ := hk₀_exists
  let W : {u : Fin n × Fin n // u.1 ≤ u.2} → Ω → ℝ :=
    fun u ω ↦ halfWeight S T u * A ω u.val.1 u.val.2
  have hW_indep : iIndepFun W μ :=
    hIndep.comp (fun u x ↦ halfWeight S T u * x) fun _ ↦ measurable_const.mul measurable_id
  have hW_meas : ∀ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}),
      AEMeasurable (W u) μ := fun u _ ↦ (hLaw u.val.1 u.val.2).aemeasurable.const_mul _
  have hW_01 : ∀ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}),
      ∀ᵐ ω ∂μ, W u ω ∈ Set.Icc (0 : ℝ) 1 := fun u _ ↦ by
    filter_upwards [ae_mem_Icc_of_hasLaw_bernoulli (hLaw u.val.1 u.val.2)] with ω hω
    have hw := halfWeight_mem_Icc S T u
    exact ⟨mul_nonneg hw.1 hω.1, (mul_le_mul hw.2 hω.2 hω.1 zero_le_one).trans_eq (mul_one 1)⟩
  have hPsymm : P.IsSymm := isSymm_of_hasLaw_bernoulli hSymm hP01 hLaw
  have hW_mean : ∑ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}), μ[W u] ≤ M' := by
    have hsum_eq : ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, μ[W u] =
        (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ T, P i j := by
      have h1 : ∀ u : {u : Fin n × Fin n // u.1 ≤ u.2},
          μ[W u] = halfWeight S T u * P u.val.1 u.val.2 := fun u ↦ by
        change ∫ ω, halfWeight S T u * A ω u.val.1 u.val.2 ∂μ = _
        rw [integral_const_mul, TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
          (hLaw u.val.1 u.val.2)]
      simp_rw [h1]; rw [sum_submatrix_eq_two_mul_sum_halfWeight hPsymm S T]; ring
    have hPsum : ∑ i ∈ S, ∑ j ∈ T, P i j ≤ μ₀ := by
      calc ∑ i ∈ S, ∑ j ∈ T, P i j
          ≤ ∑ _i ∈ S, ∑ _j ∈ T, (d / n) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hPd i j
        _ = μ₀ := by simp only [Finset.sum_const, nsmul_eq_mul]; dsimp [μ₀]; ring
    rw [hsum_eq]; dsimp [M']; linarith
  have hsub_ev : {ω |
      ¬ ((∑ i ∈ S, ∑ j ∈ T, A ω i j) ≤ 2 * Real.exp 2 * ((d / n) * S.card * T.card) ∨
        (∑ i ∈ S, ∑ j ∈ T, A ω i j) *
          Real.log ((∑ i ∈ S, ∑ j ∈ T, A ω i j) /
            (2 * Real.exp 1 * ((d / n) * S.card * T.card))) ≤
          leiRinaldoC₀ r * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card))} ⊆
      {ω | k₀ * M' ≤ ∑ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}), W u ω} := by
    intro ω hω; push Not at hω; rcases hω with ⟨hgt1, hgt2⟩
    have he_eq : ∑ i ∈ S, ∑ j ∈ T, A ω i j = 2 * ∑ u, W u ω :=
      sum_submatrix_eq_two_mul_sum_halfWeight (hSymm ω) S T
    let k : ℝ := (∑ i ∈ S, ∑ j ∈ T, A ω i j) / μ₀
    have hk_gt : a < k := (lt_div_iff₀ hμ₀_pos).mpr hgt1
    have hfk_gt : R < f k := by
      have harg : k / (2 * Real.exp 1) = (∑ i ∈ S, ∑ j ∈ T, A ω i j) / (2 * Real.exp 1 * μ₀) := by
        dsimp [k]; ring
      have hk_mul : k * μ₀ = ∑ i ∈ S, ∑ j ∈ T, A ω i j := div_mul_cancel₀ _ hμ₀_pos.ne'
      dsimp [f, R]; rw [harg, hk_mul]; exact hgt2
    have he_ge : k₀ * μ₀ ≤ ∑ i ∈ S, ∑ j ∈ T, A ω i j :=
      (le_div_iff₀ hμ₀_pos).mp (hk₀_imp k hk_gt hfk_gt)
    rw [Set.mem_ofPred_eq]; dsimp [M']; linarith [he_eq]
  have hcher := hW_indep.measureReal_sum_ge_mul_le_exp_bennettRate hW_meas hW_01 hW_mean
    (ha_ge1.trans hk₀_ge)
  have hexp_bound : -M' * bennettRate (k₀ - 1) ≤
      -(r + 4) * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card) := by
    have hrate := bennettRate_sub_one_ge_mul_log_div (ha_pos.trans_le hk₀_ge)
    have h1 : (1 / 2 : ℝ) * R ≤ M' * bennettRate (k₀ - 1) := by
      calc (1 / 2 : ℝ) * R ≤ (1 / 2 : ℝ) * f k₀ := by linarith
        _ = M' * (k₀ * Real.log (k₀ / (2 * Real.exp 1))) := by dsimp [f, M']; ring
        _ ≤ M' * bennettRate (k₀ - 1) := mul_le_mul_of_nonneg_left hrate hM'_pos.le
    have hR_half : (1 / 2 : ℝ) * R =
        (r + 4) * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card) := by
      dsimp [R]; rw [leiRinaldoC₀_def]; ring
    linarith
  exact (measureReal_mono hsub_ev).trans (hcher.trans (Real.exp_le_exp.mpr hexp_bound))

/-- **Bipartite edge-discrepancy concentration**: with `C₀ = leiRinaldoC₀ r`, the probability that
`A` fails the Kahn--Szemerédi bipartite edge-discrepancy predicate is at most
`(1 / 4) * n ^ (-r)`. -/
theorem measureReal_not_hasEdgeDiscrepancy_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hd : c₀ * Real.log n ≤ d) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1) (hPd : ∀ i j, P i j ≤ d / n)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ) :
    μ.real {ω | ¬ HasEdgeDiscrepancy (A ω) d (leiRinaldoC₀ r)} ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := by
  classical
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hd_pos : 0 < d :=
    (mul_pos hc₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))).trans_le hd
  let badPair : Finset (Fin n) × Finset (Fin n) → Set Ω := fun ST ↦ {ω |
    ¬ ((∑ i ∈ ST.1, ∑ j ∈ ST.2, A ω i j) ≤ 2 * Real.exp 2 * ((d / n) * ST.1.card * ST.2.card) ∨
      (∑ i ∈ ST.1, ∑ j ∈ ST.2, A ω i j) *
        Real.log ((∑ i ∈ ST.1, ∑ j ∈ ST.2, A ω i j) /
          (2 * Real.exp 1 * ((d / n) * ST.1.card * ST.2.card))) ≤
        leiRinaldoC₀ r * (ST.2.card : ℝ) * Real.log (Real.exp 1 * n / ST.2.card))}
  let setsT : ℕ → Finset (Finset (Fin n)) := fun t ↦ (Finset.univ : Finset (Fin n)).powersetCard t
  let setsS : ℕ → Finset (Finset (Fin n)) := fun t ↦
    (Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ 1 ≤ S.card ∧ S.card ≤ t
  have hcov : {ω | ¬ HasEdgeDiscrepancy (A ω) d (leiRinaldoC₀ r)} ⊆
      ⋃ t ∈ Finset.Icc 1 n, ⋃ ST ∈ (setsS t ×ˢ setsT t), badPair ST := by
    intro ω hω
    simp only [hasEdgeDiscrepancy_iff, not_forall] at hω
    rcases hω with ⟨S, T, hS, hST, hfail⟩
    have hT1 : 1 ≤ T.card := hS.trans hST
    have hTn : T.card ≤ n := (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
    refine Set.mem_iUnion.mpr ⟨T.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hT1, hTn⟩, ?_⟩⟩
    exact Set.mem_iUnion.mpr ⟨(S, T), Set.mem_iUnion.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS, hST⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩, hfail⟩⟩
  have hfiber : ∀ t ∈ Finset.Icc 1 n,
      μ.real (⋃ ST ∈ (setsS t ×ˢ setsT t), badPair ST) ≤
        (Real.exp 1 * n / t) ^ (2 * t) *
          Real.exp (-(r + 4) * (t : ℝ) * Real.log (Real.exp 1 * n / t)) := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
    have hpair_le : ∀ ST ∈ setsS t ×ˢ setsT t,
        μ.real (badPair ST) ≤
          Real.exp (-(r + 4) * (t : ℝ) * Real.log (Real.exp 1 * n / t)) := fun ⟨S, T⟩ hST ↦ by
      have hS_mem := (Finset.mem_filter.mp (Finset.mem_product.mp hST).1).2
      have hT_mem := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hST).2).2
      have hle := measureReal_not_edgeDiscrepancy_pair_le hn (r := r) hd_pos hSymm hP01 hPd hIndep
        hLaw hS_mem.1 (hT_mem.symm ▸ hS_mem.2)
      exact hle.trans_eq (by rw [hT_mem])
    have hcardS : ((setsS t).card : ℝ) ≤ (Real.exp 1 * n / t) ^ t := by
      have hsubS : setsS t ⊆
          (Finset.range (t + 1)).biUnion fun s ↦ (Finset.univ : Finset (Fin n)).powersetCard s :=
        fun S hS ↦ Finset.mem_biUnion.mpr ⟨S.card,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2.2),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      have hcard_nat : (setsS t).card ≤ ∑ s ∈ Finset.range (t + 1), n.choose s := by
        calc (setsS t).card
            ≤ ((Finset.range (t + 1)).biUnion fun s ↦
                (Finset.univ : Finset (Fin n)).powersetCard s).card := Finset.card_le_card hsubS
          _ ≤ ∑ s ∈ Finset.range (t + 1),
                ((Finset.univ : Finset (Fin n)).powersetCard s).card := Finset.card_biUnion_le
          _ = ∑ s ∈ Finset.range (t + 1), n.choose s := by simp [Finset.card_powersetCard]
      exact (by exact_mod_cast hcard_nat :
          ((setsS t).card : ℝ) ≤ ∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ)).trans
        (sum_choose_le_exp_mul_div_pow ht1 htn)
    have hcardT : ((setsT t).card : ℝ) ≤ (Real.exp 1 * n / t) ^ t := by
      have hchoose : n.choose t ≤ ∑ s ∈ Finset.range (t + 1), n.choose s :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self t))
      rw [show (setsT t).card = n.choose t by simp [setsT, Finset.card_powersetCard]]
      exact (by exact_mod_cast hchoose :
          (n.choose t : ℝ) ≤ ∑ s ∈ Finset.range (t + 1), (n.choose s : ℝ)).trans
        (sum_choose_le_exp_mul_div_pow ht1 htn)
    have hcard_prod : ((setsS t ×ˢ setsT t).card : ℝ) ≤ (Real.exp 1 * n / t) ^ (2 * t) := by
      rw [Finset.card_product, Nat.cast_mul, show 2 * t = t + t by omega, pow_add]
      exact mul_le_mul hcardS hcardT (Nat.cast_nonneg _) (by positivity)
    calc μ.real (⋃ ST ∈ (setsS t ×ˢ setsT t), badPair ST)
        ≤ ∑ ST ∈ setsS t ×ˢ setsT t, μ.real (badPair ST) := measureReal_biUnion_finset_le _ _
      _ ≤ ((setsS t ×ˢ setsT t).card : ℝ) *
            Real.exp (-(r + 4) * (t : ℝ) * Real.log (Real.exp 1 * n / t)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpair_le
      _ ≤ (Real.exp 1 * n / t) ^ (2 * t) *
            Real.exp (-(r + 4) * (t : ℝ) * Real.log (Real.exp 1 * n / t)) :=
          mul_le_mul_of_nonneg_right hcard_prod (Real.exp_pos _).le
  calc μ.real {ω | ¬ HasEdgeDiscrepancy (A ω) d (leiRinaldoC₀ r)}
      ≤ μ.real (⋃ t ∈ Finset.Icc 1 n, ⋃ ST ∈ (setsS t ×ˢ setsT t), badPair ST) :=
        measureReal_mono hcov (measure_ne_top μ _)
    _ ≤ ∑ t ∈ Finset.Icc 1 n, μ.real (⋃ ST ∈ (setsS t ×ˢ setsT t), badPair ST) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Finset.Icc 1 n, (Real.exp 1 * n / t) ^ (2 * t) *
          Real.exp (-(r + 4) * (t : ℝ) * Real.log (Real.exp 1 * n / t)) :=
        Finset.sum_le_sum hfiber
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := edgeDisc_exp_bound hn hr.le

private lemma measureReal_lightPairs_single_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hSymm : ∀ ω, (A ω).IsSymm)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1)
    (hPd : ∀ i j, P i j ≤ d / n)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    let L := leiRinaldoCL r
    μ.real {ω | L * Real.sqrt d <
      |∑ p ∈ Finset.univ \ heavyPairs y d, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2|} ≤
      2 * Real.exp (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3)) := by
  intro L
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hPsymm : P.IsSymm := isSymm_of_hasLaw_bernoulli hSymm hP01 hLaw
  let W : {u : Fin n × Fin n // u.1 ≤ u.2} → Ω → ℝ :=
    fun u ω ↦ lightWeight y d u * (A ω u.val.1 u.val.2 - P u.val.1 u.val.2)
  have hW_indep : iIndepFun W μ :=
    hIndep.comp (fun u x ↦ lightWeight y d u * (x - P u.val.1 u.val.2))
      fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)
  have hW_meas : ∀ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}),
      AEMeasurable (W u) μ := fun u _ ↦
    ((hLaw u.val.1 u.val.2).aemeasurable.sub_const _).const_mul (lightWeight y d u)
  have hW_mean : ∀ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}),
      μ[W u] = 0 := fun u _ ↦ by
    change ∫ ω, lightWeight y d u * (A ω u.val.1 u.val.2 - P u.val.1 u.val.2) ∂μ = 0
    have hInt : Integrable (fun ω ↦ A ω u.val.1 u.val.2) μ :=
      Integrable.of_mem_Icc 0 1 (hLaw u.val.1 u.val.2).aemeasurable
        (ae_mem_Icc_of_hasLaw_bernoulli (hLaw u.val.1 u.val.2))
    have hmean_u : ∫ ω, A ω u.val.1 u.val.2 ∂μ = P u.val.1 u.val.2 :=
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw u.val.1 u.val.2)
    rw [integral_const_mul, integral_sub hInt (integrable_const _), hmean_u,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  let b : ℝ := 2 * Real.sqrt d / n
  have hb_pos : 0 < b := by positivity
  have hW_bdd : ∀ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}),
      ∀ᵐ ω ∂μ, |W u ω| ≤ b := fun u _ ↦ by
    filter_upwards [ae_mem_Icc_of_hasLaw_bernoulli (hLaw u.val.1 u.val.2)] with ω hω
    have hdiff : |A ω u.val.1 u.val.2 - P u.val.1 u.val.2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hω.1, (hP01 u.val.1 u.val.2).2],
        by linarith [hω.2, (hP01 u.val.1 u.val.2).1]⟩
    rw [abs_mul]
    exact (mul_le_mul (abs_lightWeight_le (by omega : 0 < n) y hd.le u) hdiff
      (abs_nonneg _) hb_pos.le).trans_eq (mul_one b)
  let v : ℝ := ∑ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}), ∫ ω, W u ω ^ 2 ∂μ
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ 2 * (d / n) := by
    have hterm : ∀ u : {u : Fin n × Fin n // u.1 ≤ u.2},
        ∫ ω, W u ω ^ 2 ∂μ ≤ lightWeight y d u ^ 2 * (d / n) := fun u ↦ by
      have hsq_eq : (fun ω ↦ W u ω ^ 2) =
          fun ω ↦ lightWeight y d u ^ 2 * (A ω u.val.1 u.val.2 - P u.val.1 u.val.2) ^ 2 := by
        ext ω; dsimp [W]; ring
      have hvar_u : ∫ ω, (A ω u.val.1 u.val.2 - P u.val.1 u.val.2) ^ 2 ∂μ =
          P u.val.1 u.val.2 * (1 - P u.val.1 u.val.2) :=
        integral_sub_sq_of_hasLaw_bernoulli (hLaw u.val.1 u.val.2)
      rw [hsq_eq, integral_const_mul, hvar_u]
      have hp01 := hP01 u.val.1 u.val.2
      exact mul_le_mul_of_nonneg_left (by nlinarith [hp01.1, hp01.2, hPd u.val.1 u.val.2])
          (sq_nonneg _)
    calc v ≤ ∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, lightWeight y d u ^ 2 * (d / n) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ = (∑ u : {u : Fin n × Fin n // u.1 ≤ u.2}, lightWeight y d u ^ 2) * (d / n) := by
          rw [Finset.sum_mul]
      _ ≤ 2 * (d / n) := mul_le_mul_of_nonneg_right (sum_sq_lightWeight_le hy d) (by positivity)
  let eps : ℝ := L * Real.sqrt d
  have heps_pos : 0 < eps := mul_pos (leiRinaldoCL_pos hr.le) (Real.sqrt_pos.mpr hd)
  have hsub_sum :
      {ω | eps <
        |∑ p ∈ Finset.univ \ heavyPairs y d, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2|} ⊆
      {ω | eps ≤ |∑ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}), W u ω|} := by
    intro ω hω
    have heq : ∑ p ∈ Finset.univ \ heavyPairs y d,
          (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2 = ∑ u, W u ω :=
      sum_lightPairs_eq_sum_lightWeight ((hSymm ω).sub hPsymm) y d
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact heq ▸ hω.le
  refine (measureReal_mono hsub_sum).trans ?_
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hL2 : ∀ u ∈ (Finset.univ : Finset {u : Fin n × Fin n // u.1 ≤ u.2}),
        MemLp (W u) 2 μ := fun u hu ↦
      MemLp.of_bound (hW_meas u hu).aestronglyMeasurable b (by simpa using hW_bdd u hu)
    have hzero_up := hW_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm
      heps_pos
    have hneg_indep : iIndepFun (fun u ω ↦ -W u ω) μ :=
      hW_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have hzero_low := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun u hu ↦ (hL2 u hu).neg) (by simpa [neg_sq] using hv0.symm) heps_pos
    simp only [Finset.sum_neg_distrib] at hzero_low
    have hzero : μ.real {ω | eps ≤ |∑ u, W u ω|} = 0 :=
      le_antisymm ((TauCeti.measureReal_le_abs_le_add).trans (by linarith)) measureReal_nonneg
    rw [hzero]; positivity
  · have hben := hW_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hW_meas hW_mean
      hW_bdd hb_pos hv_pos heps_pos.le
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos heps_pos.le
    have hexp_alg : -eps ^ 2 / (2 * (v + b * eps / 3)) ≤ -(n : ℝ) * L ^ 2 / (4 + 4 * L / 3) := by
      have hden_pos : 0 < 2 * (v + b * eps / 3) := by positivity
      have hbeps : b * eps = (2 * d / n) * L := by
        calc b * eps = (2 * L / n) * (Real.sqrt d * Real.sqrt d) := by dsimp [b, eps]; ring
          _ = (2 * L / n) * d := by rw [Real.mul_self_sqrt hd.le]
          _ = (2 * d / n) * L := by ring
      have heps_sq : eps ^ 2 = L ^ 2 * d := by dsimp [eps]; rw [mul_pow, Real.sq_sqrt hd.le]
      have hden_le : 2 * (v + b * eps / 3) ≤ (d / n) * (4 + 4 * L / 3) := by
        have hstep : 2 * (2 * (d / n) + ((2 * d / n) * L) / 3) = (d / n) * (4 + 4 * L / 3) := by
          ring
        linarith
      have hratio : (n : ℝ) * L ^ 2 / (4 + 4 * L / 3) ≤ eps ^ 2 / (2 * (v + b * eps / 3)) := by
        rw [show (n : ℝ) * L ^ 2 / (4 + 4 * L / 3) = eps ^ 2 / ((d / n) * (4 + 4 * L / 3))
          from by rw [heps_sq]; field_simp [hd.ne', hn_pos.ne']]
        exact div_le_div_of_nonneg_left (sq_nonneg eps) hden_pos hden_le
      linarith [
        show -eps ^ 2 / (2 * (v + b * eps / 3)) = -(eps ^ 2 / (2 * (v + b * eps / 3))) by ring,
        show -(n : ℝ) * L ^ 2 / (4 + 4 * L / 3) = -((n : ℝ) * L ^ 2 / (4 + 4 * L / 3)) by ring]
    exact hben.trans
      (mul_le_mul_of_nonneg_left (hbern.trans (Real.exp_le_exp.mpr hexp_alg)) (by norm_num))

/-- **Light-pairs net concentration**: for any finite subset `N` of the Euclidean unit ball with
`N.card ≤ 9 ^ n`, the probability that the light-pairs quadratic form of `A - P` exceeds
`leiRinaldoCL r * √d` at some `y ∈ N` is at most `(1 / 4) * n ^ (-r)`. -/
theorem measureReal_exists_net_lightPairs_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hd : c₀ * Real.log n ≤ d) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1) (hPd : ∀ i j, P i j ≤ d / n)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ)
    {N : Finset (EuclideanSpace ℝ (Fin n))} (hN_ball : ∀ y ∈ N, ‖y‖ ≤ 1)
    (hN_card : (N.card : ℝ) ≤ 9 ^ n) :
    μ.real {ω | ∃ y ∈ N, leiRinaldoCL r * Real.sqrt d <
      |∑ p ∈ Finset.univ \ heavyPairs y d, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2|} ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hd_pos : 0 < d :=
    (mul_pos hc₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))).trans_le hd
  let L : ℝ := leiRinaldoCL r
  let Q : EuclideanSpace ℝ (Fin n) → Ω → ℝ := fun y ω ↦
    |∑ p ∈ Finset.univ \ heavyPairs y d, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2|
  have hcov : {ω | ∃ y ∈ N, L * Real.sqrt d < Q y ω} = ⋃ y ∈ N, {ω | L * Real.sqrt d < Q y ω} := by
    ext ω; simp
  change μ.real {ω | ∃ y ∈ N, L * Real.sqrt d < Q y ω} ≤ _
  rw [hcov]
  calc μ.real (⋃ y ∈ N, {ω | L * Real.sqrt d < Q y ω})
      ≤ ∑ y ∈ N, μ.real {ω | L * Real.sqrt d < Q y ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ N, 2 * Real.exp (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3)) := Finset.sum_le_sum fun y hy ↦
        measureReal_lightPairs_single_le hn hr hd_pos hSymm hP01 hPd hIndep hLaw (hN_ball y hy)
    _ = (N.card : ℝ) * (2 * Real.exp (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 : ℝ) ^ n * (2 * Real.exp (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3))) :=
        mul_le_mul_of_nonneg_right hN_card (by positivity)
    _ = 2 * (9 : ℝ) ^ n * Real.exp (-(n : ℝ) * L ^ 2 / (4 + 4 * L / 3)) := by ring
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-r) := lightNet_exp_bound hn hr.le

end BernoulliConcentration

/-! ### 5. Main Spectral Norm Concentration Theorems -/

section MainTheorems

private lemma continuous_spectralNorm_sub {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ spectralNorm (M - P)) := by
  have hbound : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      spectralNorm M ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := fun M ↦ by
    refine (spectralNorm_le_iff (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun x ↦ ?_
    have hx_le : ∀ i : Fin n,
        |(M.toEuclideanLin x).ofLp i| ≤ (∑ j : Fin n, |M i j|) * ‖x‖ := fun i ↦ by
      change |∑ j : Fin n, M i j * x.ofLp j| ≤ _
      calc |∑ j : Fin n, M i j * x.ofLp j|
          ≤ ∑ j : Fin n, |M i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, |M i j| * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _)
        _ = (∑ j : Fin n, |M i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    have hsum_sq : ‖M.toEuclideanLin x‖ ^ 2 ≤ ((∑ i : Fin n, ∑ j : Fin n, |M i j|) * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(M.toEuclideanLin x).ofLp i‖ ^ 2
          ≤ ∑ i : Fin n, ((∑ j : Fin n, |M i j|) * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx_le i) 2
        _ = (∑ i : Fin n, (∑ j : Fin n, |M i j|) ^ 2) * ‖x‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.sum_mul]
        _ ≤ (∑ i : Fin n, ∑ j : Fin n, |M i j|) ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (sq_nonneg _)
        _ = ((∑ i : Fin n, ∑ j : Fin n, |M i j|) * ‖x‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsum_sq (by positivity)
  rw [continuous_iff_continuousAt]
  intro M₀
  change Filter.Tendsto (fun M : Matrix (Fin n) (Fin n) ℝ ↦ spectralNorm (M - P))
    (nhds M₀) (nhds (spectralNorm (M₀ - P)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_sum : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ∑ i : Fin n, ∑ j : Fin n, |M i j - M₀ i j|) := by
    have hsum_cont : ∀ (s : Finset (Fin n))
        (f : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ),
        (∀ k ∈ s, Continuous (f k)) → Continuous (fun M ↦ ∑ k ∈ s, f k M) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        have : (fun M ↦ ∑ k ∈ insert a s, f k M) = fun M ↦ f a M + ∑ k ∈ s, f k M := by
          ext M; exact Finset.sum_insert ha
        rw [this]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    exact hsum_cont Finset.univ (fun i M ↦ ∑ j : Fin n, |M i j - M₀ i j|) fun i _ ↦
      hsum_cont Finset.univ (fun j M ↦ |M i j - M₀ i j|) fun j _ ↦ by
        have hij : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact (hij.sub continuous_const).abs
  have h0 : (∑ i : Fin n, ∑ j : Fin n, |M₀ i j - M₀ i j|) = 0 := by simp
  filter_upwards [hcont_sum.continuousAt.eventually (Metric.ball_mem_nhds _ hε)] with M hM
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hM
  rw [Real.dist_eq]
  have h1 : spectralNorm (M - P) ≤ spectralNorm (M₀ - P) + spectralNorm (M - M₀) := by
    rw [show M - P = (M₀ - P) + (M - M₀) by abel]; exact spectralNorm_add_le _ _
  have h2 : spectralNorm (M₀ - P) ≤ spectralNorm (M - P) + spectralNorm (M - M₀) := by
    rw [show M₀ - P = (M - P) - (M - M₀) by abel]; exact spectralNorm_sub_le _ _
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans_lt ((hbound (M - M₀)).trans_lt hM)

/-- **Lei--Rinaldo sparse Bernoulli spectral-norm concentration (upper tail)**: for a symmetric
random matrix `A` on `Fin n` (`2 ≤ n`) with mutually independent upper-triangular entries
`A ω i j ~ Ber(P i j)` satisfying `P i j ≤ d / n` and `c₀ * log n ≤ d` (`0 < c₀`, `0 < r`),
`μ.real {ω | leiRinaldoConst c₀ r * √d < spectralNorm (A ω - P)} ≤ n ^ (-r)`. -/
theorem measureReal_spectralNorm_sub_gt_of_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hd : c₀ * Real.log n ≤ d) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1) (hPd : ∀ i j, P i j ≤ d / n)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ) :
    μ.real {ω | leiRinaldoConst c₀ r * Real.sqrt d < spectralNorm (A ω - P)} ≤
      (n : ℝ) ^ (-r) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : 0 < d :=
    (mul_pos hc₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))).trans_le hd
  have hPsymm : P.IsSymm := isSymm_of_hasLaw_bernoulli hSymm hP01 hLaw
  obtain ⟨N, hN_ball, hN_cov, hN_card⟩ :=
    ProbabilityTheory.exists_net_closedBall_euclidean n zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
  have hN_card' : (N.card : ℝ) ≤ 9 ^ n := by
    have h9 : (1 + 2 * (1 : ℝ) / (1 / 4 : ℝ)) = 9 := by norm_num
    rwa [h9] at hN_card
  let C₁ := leiRinaldoC₁ c₀ r
  let C₀ := leiRinaldoC₀ r
  let CL := leiRinaldoCL r
  let Enn : Set Ω := {ω | ¬ ∀ i j : Fin n, 0 ≤ A ω i j}
  let Erow : Set Ω := {ω | ¬ HasBoundedRowSum (A ω) d C₁}
  let Eedge : Set Ω := {ω | ¬ HasEdgeDiscrepancy (A ω) d C₀}
  let Elight : Set Ω := {ω | ∃ y ∈ N, CL * Real.sqrt d <
    |∑ p ∈ Finset.univ \ heavyPairs y d, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2|}
  have hEnn_zero : μ.real Enn = 0 := by
    have hae : ∀ᵐ ω ∂μ, ∀ i j : Fin n, 0 ≤ A ω i j := by
      have hae_prod : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          ∀ᵐ ω ∂μ, 0 ≤ A ω p.1 p.2 := fun p _ ↦
        (ae_mem_Icc_of_hasLaw_bernoulli (hLaw p.1 p.2)).mono fun _ hω ↦ hω.1
      filter_upwards [(Filter.eventually_all_finset _).mpr hae_prod] with ω hω i j
      exact hω (i, j) (Finset.mem_univ _)
    rw [measureReal_eq_zero_iff]; exact ae_iff.1 hae
  have hErow := measureReal_not_hasBoundedRowSum_le hn hc₀ hr hd hSymm hP01 hPd hIndep hLaw
  have hEedge := measureReal_not_hasEdgeDiscrepancy_le hn hc₀ hr hd hSymm hP01 hPd hIndep hLaw
  have hElight := measureReal_exists_net_lightPairs_gt_le hn hc₀ hr hd hSymm hP01 hPd hIndep hLaw
    hN_ball hN_card'
  have hsub : {ω | leiRinaldoConst c₀ r * Real.sqrt d < spectralNorm (A ω - P)} ⊆
      Enn ∪ (Erow ∪ (Eedge ∪ Elight)) := by
    intro ω hω; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnn, hrow, hdisc, hlight⟩
    simp only [Enn, Erow, Eedge, Elight, Set.mem_ofPred_eq, not_not, not_exists]
      at hnn hrow hdisc hlight
    have hsparse : HasSparseDiscrepancy (A ω) d C₁ C₀ :=
      (hasSparseDiscrepancy_iff (A ω) d C₁ C₀).mpr
        ⟨hSymm ω, hnn, hd_pos, leiRinaldoC₁_pos hc₀ hr.le, leiRinaldoC₀_pos hr.le, hrow, hdisc⟩
    have hB : ∀ y ∈ N, |star y.ofLp ⬝ᵥ ((A ω - P) *ᵥ y.ofLp)| ≤
        (1 + CL + heavyPairsConst C₁ C₀) * Real.sqrt d := fun y hy ↦ by
      have hquad : star y.ofLp ⬝ᵥ ((A ω - P) *ᵥ y.ofLp) =
          ∑ p ∈ heavyPairs y d, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2 +
            ∑ p ∈ Finset.univ \ heavyPairs y d,
              (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2 := by
        have hsum_all : star y.ofLp ⬝ᵥ ((A ω - P) *ᵥ y.ofLp) =
            ∑ p : Fin n × Fin n, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply,
            Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_all, ← Finset.sum_sdiff (Finset.subset_univ (heavyPairs y d)), add_comm]
      have hheavy := abs_heavyPairsQuadForm_le_of_hasSparseDiscrepancy hsparse
        (fun i j ↦ ⟨(hP01 i j).1, hPd i j⟩) (hN_ball y hy)
      have hlight_y : |∑ p ∈ Finset.univ \ heavyPairs y d,
          (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2| ≤ CL * Real.sqrt d :=
        le_of_not_gt fun hgt ↦ hlight y ⟨hy, hgt⟩
      calc |star y.ofLp ⬝ᵥ ((A ω - P) *ᵥ y.ofLp)|
          ≤ |∑ p ∈ heavyPairs y d, (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2| +
              |∑ p ∈ Finset.univ \ heavyPairs y d,
                (A ω p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2| := by
            rw [hquad]; exact abs_add_le _ _
        _ ≤ heavyPairsConst C₁ C₀ * Real.sqrt d + CL * Real.sqrt d :=
            add_le_add hheavy hlight_y
        _ ≤ (1 + CL + heavyPairsConst C₁ C₀) * Real.sqrt d := by
            linarith [Real.sqrt_nonneg d]
    have hnorm := spectralNorm_le_two_mul_sup_net_of_isSymm ((hSymm ω).sub hPsymm) hN_ball hN_cov hB
    rw [leiRinaldoConst_def] at hω
    change 2 * (1 + CL + heavyPairsConst C₁ C₀) * Real.sqrt d < spectralNorm (A ω - P) at hω
    linarith
  have hnr_nn : 0 ≤ (n : ℝ) ^ (-r) := Real.rpow_nonneg hn_pos.le _
  calc μ.real {ω | leiRinaldoConst c₀ r * Real.sqrt d < spectralNorm (A ω - P)}
      ≤ μ.real (Enn ∪ (Erow ∪ (Eedge ∪ Elight))) := measureReal_mono hsub
    _ ≤ μ.real Enn + (μ.real Erow + (μ.real Eedge + μ.real Elight)) :=
        (measureReal_union_le _ _).trans
          (add_le_add le_rfl ((measureReal_union_le _ _).trans
            (add_le_add le_rfl (measureReal_union_le _ _))))
    _ ≤ 0 + ((1 / 4 : ℝ) * (n : ℝ) ^ (-r) +
          ((1 / 4 : ℝ) * (n : ℝ) ^ (-r) + (1 / 4 : ℝ) * (n : ℝ) ^ (-r))) := by
        rw [hEnn_zero]; exact add_le_add le_rfl (add_le_add hErow (add_le_add hEedge hElight))
    _ ≤ (n : ℝ) ^ (-r) := by linarith

/-- **Lei--Rinaldo sparse Bernoulli spectral-norm concentration (high-probability event)**:
with probability at least `1 - n ^ (-r)`, `spectralNorm (A ω - P) ≤ leiRinaldoConst c₀ r * √d`. -/
theorem measureReal_spectralNorm_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hd : c₀ * Real.log n ≤ d) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1) (hPd : ∀ i j, P i j ≤ d / n)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ) :
    1 - (n : ℝ) ^ (-r) ≤
      μ.real {ω | spectralNorm (A ω - P) ≤ leiRinaldoConst c₀ r * Real.sqrt d} := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hA_meas : AEMeasurable A μ :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (hLaw i j).aemeasurable
  have hnull : NullMeasurableSet
      {ω | spectralNorm (A ω - P) ≤ leiRinaldoConst c₀ r * Real.sqrt d} μ :=
    nullMeasurableSet_le ((continuous_spectralNorm_sub P).measurable.comp_aemeasurable hA_meas)
      aemeasurable_const
  have hcompl :
      {ω | spectralNorm (A ω - P) ≤ leiRinaldoConst c₀ r * Real.sqrt d}ᶜ =
        {ω | leiRinaldoConst c₀ r * Real.sqrt d < spectralNorm (A ω - P)} := by ext ω; simp
  have hgt := measureReal_spectralNorm_sub_gt_of_bernoulli hn hc₀ hr hd hSymm hP01 hPd hIndep hLaw
  rw [← hcompl, probReal_compl_eq_one_sub₀ hnull] at hgt
  linarith

private lemma expected_bernoulli_data {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hBer : ∀ i j, ∃ p : unitInterval, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ) :
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ μ[fun ω ↦ A ω i j]
    ∃ hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1,
      ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ := by
  intro P
  have hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
    obtain ⟨p, hp⟩ := hBer i j
    have heq : P i j = (p : ℝ) := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hp
    rw [heq]; exact p.property
  refine ⟨hP01, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hBer i j
  have heq : p = ⟨P i j, hP01 i j⟩ :=
    Subtype.ext (TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hp).symm
  exact heq ▸ hp

/-- **Lei--Rinaldo sparse Bernoulli spectral-norm concentration around `𝔼[A]` (upper tail)**:
formulated directly with the entrywise expectation matrix
`Matrix.of fun i j ↦ μ[fun ω ↦ A ω i j]`. -/
theorem measureReal_spectralNorm_sub_expected_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hd : c₀ * Real.log n ≤ d) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hBer : ∀ i j, ∃ p : unitInterval, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ)
    (hMean : ∀ i j, μ[fun ω ↦ A ω i j] ≤ d / n) :
    μ.real {ω | leiRinaldoConst c₀ r * Real.sqrt d <
      spectralNorm (A ω - Matrix.of fun i j ↦ μ[fun ω ↦ A ω i j])} ≤ (n : ℝ) ^ (-r) := by
  obtain ⟨hP01, hLaw⟩ := expected_bernoulli_data hBer
  exact measureReal_spectralNorm_sub_gt_of_bernoulli hn hc₀ hr hd hSymm hP01 hMean hIndep hLaw

/-- **Lei--Rinaldo sparse Bernoulli spectral-norm concentration around `𝔼[A]`
(high-probability event)**: with probability at least `1 - n ^ (-r)`,
`spectralNorm (A ω - Matrix.of fun i j ↦ μ[fun ω ↦ A ω i j]) ≤ leiRinaldoConst c₀ r * √d`. -/
theorem measureReal_spectralNorm_sub_expected_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) {c₀ r d : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    (hd : c₀ * Real.log n ≤ d) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ ω, (A ω).IsSymm)
    (hIndep : iIndepFun
      (fun (u : {u : Fin n × Fin n // u.1 ≤ u.2}) ω ↦ A ω u.val.1 u.val.2) μ)
    (hBer : ∀ i j, ∃ p : unitInterval, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, p) μ)
    (hMean : ∀ i j, μ[fun ω ↦ A ω i j] ≤ d / n) :
    1 - (n : ℝ) ^ (-r) ≤
      μ.real {ω | spectralNorm (A ω - Matrix.of fun i j ↦ μ[fun ω ↦ A ω i j]) ≤
        leiRinaldoConst c₀ r * Real.sqrt d} := by
  obtain ⟨hP01, hLaw⟩ := expected_bernoulli_data hBer
  exact measureReal_spectralNorm_sub_le hn hc₀ hr hd hSymm hP01 hMean hIndep hLaw

end MainTheorems

/-! ### 6. Concrete `Fin 2` Bernoulli Product Witness -/

section NonVacuityWitness

/-- **Concrete `Fin 2` non-vacuity witness**: on the Bernoulli upper-triangle product space
`Ω = {u : Fin 2 × Fin 2 // u.1 ≤ u.2} → ℕ` with success probability `p = 1 / 4`, parameters
`c₀ = 1`, `r = 1`, `d = Real.log 2`, and `P = Matrix.of fun _ _ ↦ 1 / 4`, all hypotheses of
`Matrix.measureReal_spectralNorm_sub_gt_of_bernoulli` and `Matrix.measureReal_spectralNorm_sub_le`
are simultaneously satisfied, yielding a positive-probability event (`≥ 1 / 2`) on a nontrivial
matrix space. -/
theorem exists_nontrivial_sparseBernoulliNorm_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (A : Ω → Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
        (∀ ω, (A ω).IsSymm) ∧
        (∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ i j, P i j ≤ Real.log 2 / 2) ∧
        0 < leiRinaldoConst 1 1 * Real.sqrt (Real.log 2) ∧
        μ.real {ω | leiRinaldoConst 1 1 * Real.sqrt (Real.log 2) < spectralNorm (A ω - P)} ≤
          1 / 2 ∧
        1 / 2 ≤
          μ.real {ω | spectralNorm (A ω - P) ≤
            leiRinaldoConst 1 1 * Real.sqrt (Real.log 2)} := by
  let ι := {u : Fin 2 × Fin 2 // u.1 ≤ u.2}
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let μ : Measure (ι → ℕ) := Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)
  let A : (ι → ℕ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ (ω (symUpperPair i j) : ℝ)
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  have hSymm : ∀ ω, (A ω).IsSymm := fun ω ↦ by ext i j; simp [A, symUpperPair_comm]
  have hP01 : ∀ i j, P i j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by
    simp only [P, Matrix.of_apply, Set.mem_Icc]; constructor <;> norm_num
  have hPd : ∀ i j, P i j ≤ Real.log 2 / 2 := fun _ _ ↦ by
    have hexp1 : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        rw [← sq_lt_sq₀ (Real.exp_pos _).le (by norm_num), ← exp_natCast_mul]
        norm_num; exact hexp1
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_half
    simp only [P, Matrix.of_apply]; linarith
  have hIndep_nat : iIndepFun (fun (u : ι) (ω : ι → ℕ) ↦ ω u) μ :=
    iIndepFun_eval_pi_bernoulliMeasure ι p
  have hIndep : iIndepFun (fun (u : ι) (ω : ι → ℕ) ↦ A ω u.val.1 u.val.2) μ := by
    have hcomp := hIndep_nat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
    have heq : (fun u ω ↦ A ω u.val.1 u.val.2) = fun u ω ↦ (ω u : ℝ) := by
      ext u ω; have hu : u.val.1 ≤ u.val.2 := u.property; simp [A, symUpperPair, hu]
    exact heq ▸ hcomp
  have hLaw : ∀ i j, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, ⟨P i j, hP01 i j⟩) μ := fun i j ↦ by
    have hp_eq : p = ⟨P i j, hP01 i j⟩ := Subtype.ext rfl
    have hbase := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : ι ↦ p)
      (symUpperPair i j)
    have h1 : HasLaw (fun ω : ι → ℕ ↦ A ω i j) Ber((1 : ℝ), 0, p) μ := hbase
    exact hp_eq ▸ h1
  have hgt := measureReal_spectralNorm_sub_gt_of_bernoulli (n := 2) le_rfl (c₀ := 1) (r := 1)
    (d := Real.log 2) zero_lt_one zero_lt_one (by simp) hSymm hP01 hPd hIndep hLaw
  have hle := measureReal_spectralNorm_sub_le (n := 2) le_rfl (c₀ := 1) (r := 1)
    (d := Real.log 2) zero_lt_one zero_lt_one (by simp) hSymm hP01 hPd hIndep hLaw
  have hrpow : ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num [Real.rpow_neg_one]
  rw [hrpow] at hgt hle
  have hpos_rad : 0 < leiRinaldoConst 1 1 * Real.sqrt (Real.log 2) :=
    mul_pos (leiRinaldoConst_pos zero_lt_one zero_le_one)
      (Real.sqrt_pos.mpr (Real.log_pos (by norm_num)))
  have hnon : Nontrivial (ι → ℕ) :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ absurd (congrFun h ⟨(0, 0), le_rfl⟩) (by norm_num)⟩⟩
  exact ⟨ι → ℕ, inferInstance, μ, A, P, hnon, inferInstance, hSymm, hP01, hPd, hpos_rad, hgt,
    by linarith⟩

end NonVacuityWitness

end Matrix
