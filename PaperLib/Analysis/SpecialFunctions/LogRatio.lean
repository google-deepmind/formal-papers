module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shifted Logarithmic Ratio Function and Second-Derivative Weight

This module develops the analytic theory of the shifted logarithmic ratio function
$\Phi(z) = \log(1 + 2z) / \log(1 + z)$ (`Real.logRatio`) and its second-derivative weight
$H(z) = (1 + 2z)^2 \Phi''(z)$ (`Real.logRatioWeight`) on $(0, \infty)$.

## Main declarations

* `Real.logRatio`, `Real.logRatio_def`: definition and unfolding identity for
  $\Phi(z) = \log(1 + 2z) / \log(1 + z)$.
* `Real.one_lt_logRatio`, `Real.logRatio_lt_two`, `Real.logRatio_pos`: strict two-sided bounds
  $1 < \Phi(z) < 2$ and positivity on $(0, \infty)$.
* `Real.contDiffOn_logRatio`, `Real.differentiableOn_logRatio`, `Real.continuousOn_logRatio`:
  $C^\infty$ smoothness, differentiability, and continuity of `Real.logRatio` on $(0, \infty)$.
* `Real.hasDerivAt_logRatio`, `Real.deriv_logRatio_eq`, `Real.hasDerivAt_deriv_logRatio`,
  `Real.deriv_deriv_logRatio_eq`, `Real.iteratedDeriv_two_logRatio_eq`: exact first and second
  derivatives of `Real.logRatio` on $(0, \infty)$.
* `Real.logRatioWeight`, `Real.logRatioWeight_def`, `Real.logRatioWeight_eq`,
  `Real.logRatioWeight_eq_iteratedDeriv`, `Real.hasDerivAt_logRatioWeight`,
  `Real.deriv_logRatioWeight_eq`: definition, closed-form numerator formula, iterated-derivative
  form, and explicit derivative of $H(z) = (1 + 2z)^2 \Phi''(z)$ on $(0, \infty)$.
* `Real.logRatioWeight_deriv_neg`, `Real.strictAntiOn_logRatioWeight`,
  `Real.antitoneOn_logRatioWeight`: strict negativity of $H'$ and strict antitonicity of
  `Real.logRatioWeight` on $(0, \infty)$.
* `Real.tendsto_logRatio_nhdsGT_zero`, `Real.tendsto_logRatio_atTop`,
  `Real.tendsto_deriv_logRatio_nhdsGT_zero`, `Real.tendsto_deriv_logRatio_atTop`,
  `Real.tendsto_logRatioWeight_nhdsGT_zero`, `Real.tendsto_logRatioWeight_atTop`: boundary
  limits of $\Phi$, $\Phi'$, and $H$ as $z \to 0^+$ and $z \to +\infty$.
* `Real.logRatioWeight_pos`, `Real.logRatioWeight_lt_three`, `Real.deriv_logRatio_neg`,
  `Real.neg_one_lt_deriv_logRatio`, `Real.strictAntiOn_logRatio`,
  `Real.strictMonoOn_deriv_logRatio`: global bounds $0 < H(z) < 3$, $-1 < \Phi'(z) < 0$, and
  strict monotonicity of $\Phi$ and $\Phi'$ on $(0, \infty)$.
* `Real.logRatio_one_gt_one`, `Real.logRatioWeight_one_pos`,
  `Real.logRatioWeight_neg_one_half_eq_zero`: non-tautology and domain-sharpness witnesses.

## References

* Haiyan Wang, Melinda Wang, *Necessary and Sufficient Conditions for Existence of a Unique
  Solution to Gamma Moment Closure for the Stochastic Ricker Equation*, arXiv:2601.20523 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definition and elementary two-sided bounds -/

/-- The shifted logarithmic ratio $\Phi(z) = \log(1 + 2z) / \log(1 + z)$. -/
noncomputable def logRatio (z : ℝ) : ℝ :=
  log (1 + 2 * z) / log (1 + z)

/-- Definitional unfolding of `Real.logRatio`. -/
theorem logRatio_def (z : ℝ) : logRatio z = log (1 + 2 * z) / log (1 + z) :=
  rfl

private lemma one_add_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < 1 + z := by linarith

private lemma one_add_two_mul_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < 1 + 2 * z := by linarith

private lemma log_one_add_pos {z : ℝ} (hz : 0 < z) : 0 < log (1 + z) :=
  log_pos (by linarith)

private lemma log_one_add_two_mul_pos {z : ℝ} (hz : 0 < z) : 0 < log (1 + 2 * z) :=
  log_pos (by linarith)

/-- Strict lower bound `1 < logRatio z` for `z > 0`. -/
theorem one_lt_logRatio {z : ℝ} (hz : 0 < z) : 1 < logRatio z := by
  rw [logRatio_def, one_lt_div (log_one_add_pos hz)]
  exact log_lt_log (one_add_pos_of_pos hz) (by linarith)

/-- Strict upper bound `logRatio z < 2` for `z > 0`. -/
theorem logRatio_lt_two {z : ℝ} (hz : 0 < z) : logRatio z < 2 := by
  rw [logRatio_def, div_lt_iff₀ (log_one_add_pos hz)]
  have hsq : 1 + 2 * z < (1 + z) ^ 2 := by nlinarith [sq_pos_of_pos hz]
  calc
    log (1 + 2 * z) < log ((1 + z) ^ 2) := log_lt_log (one_add_two_mul_pos_of_pos hz) hsq
    _ = 2 * log (1 + z) := by rw [log_pow]; norm_num

/-- Strict positivity `0 < logRatio z` for `z > 0`. -/
theorem logRatio_pos {z : ℝ} (hz : 0 < z) : 0 < logRatio z :=
  zero_lt_one.trans (one_lt_logRatio hz)

/-! ### Smoothness, explicit first and second derivatives, and weight $H$ -/

private noncomputable def logRatioDerivNum (z : ℝ) : ℝ :=
  2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z)

private noncomputable def logRatioDerivExpr (z : ℝ) : ℝ :=
  logRatioDerivNum z / ((1 + z) * (1 + 2 * z) * log (1 + z) ^ 2)

private noncomputable def logRatioSecondDerivNum (z : ℝ) : ℝ :=
  (1 + 2 * z) ^ 2 * (log (1 + z) + 2) * log (1 + 2 * z) -
    4 * (1 + z) * ((1 + z) * log (1 + z) + (1 + 2 * z)) * log (1 + z)

private noncomputable def logRatioWeightDerivNum (z : ℝ) : ℝ :=
  2 * (1 + 2 * z) ^ 2 * log (1 + 2 * z) *
      (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2) -
    2 * (1 + z) * (1 + 2 * z) * log (1 + z) *
      (6 * (1 + 2 * z) + (1 + 4 * z) * log (1 + z))

private lemma hasDerivAt_log_one_add {z : ℝ} (hz : -1 < z) :
    HasDerivAt (fun x ↦ log (1 + x)) (1 / (1 + z)) z := by
  have ha : 1 + z ≠ 0 := by linarith
  simpa using ((hasDerivAt_id' z).const_add 1).log ha

private lemma hasDerivAt_log_one_add_two_mul {z : ℝ} (hz : -1 / 2 < z) :
    HasDerivAt (fun x ↦ log (1 + 2 * x)) (2 / (1 + 2 * z)) z := by
  have hb : 1 + 2 * z ≠ 0 := by linarith
  have hd : HasDerivAt (fun x ↦ 1 + 2 * x) 2 z := by
    simpa using ((hasDerivAt_id' z).const_mul 2).const_add 1
  exact hd.log hb

/-- On `(0, ∞)`, `Real.logRatio` is smooth ($C^\infty$). -/
theorem contDiffOn_logRatio : ContDiffOn ℝ ⊤ logRatio (Ioi 0) := by
  have h1 : ContDiffOn ℝ ⊤ (fun z : ℝ ↦ log (1 + 2 * z)) (Ioi 0) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.log
      fun z hz ↦ (one_add_two_mul_pos_of_pos (mem_Ioi.mp hz)).ne'
  have h2 : ContDiffOn ℝ ⊤ (fun z : ℝ ↦ log (1 + z)) (Ioi 0) :=
    (contDiff_const.add contDiff_id).contDiffOn.log
      fun z hz ↦ (one_add_pos_of_pos (mem_Ioi.mp hz)).ne'
  exact h1.div h2 fun z hz ↦ (log_one_add_pos (mem_Ioi.mp hz)).ne'

/-- On `(0, ∞)`, `Real.logRatio` is differentiable. -/
theorem differentiableOn_logRatio : DifferentiableOn ℝ logRatio (Ioi 0) :=
  contDiffOn_logRatio.differentiableOn (by simp)

/-- On `(0, ∞)`, `Real.logRatio` is continuous. -/
theorem continuousOn_logRatio : ContinuousOn logRatio (Ioi 0) :=
  contDiffOn_logRatio.continuousOn

/-- Explicit first derivative of `Real.logRatio` for `0 < z`. -/
theorem hasDerivAt_logRatio {z : ℝ} (hz : 0 < z) :
    HasDerivAt logRatio
      ((2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z)) /
        ((1 + z) * (1 + 2 * z) * log (1 + z) ^ 2)) z := by
  have ha : 1 + z ≠ 0 := (one_add_pos_of_pos hz).ne'
  have hb : 1 + 2 * z ≠ 0 := (one_add_two_mul_pos_of_pos hz).ne'
  have hg : log (1 + z) ≠ 0 := (log_one_add_pos hz).ne'
  have hd1 := hasDerivAt_log_one_add_two_mul (by linarith : -1 / 2 < z)
  have hd2 := hasDerivAt_log_one_add (by linarith : -1 < z)
  change HasDerivAt (fun x ↦ log (1 + 2 * x) / log (1 + x)) _ z
  convert hd1.div hd2 hg using 1
  field_simp [ha, hb, hg]

/-- Explicit `deriv` formula for `Real.logRatio` on `(0, ∞)`. -/
theorem deriv_logRatio_eq {z : ℝ} (hz : 0 < z) :
    deriv logRatio z =
      (2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z)) /
        ((1 + z) * (1 + 2 * z) * log (1 + z) ^ 2) :=
  (hasDerivAt_logRatio hz).deriv

private lemma deriv_logRatio_eventuallyEq {z : ℝ} (hz : 0 < z) :
    deriv logRatio =ᶠ[𝓝 z] logRatioDerivExpr := by
  filter_upwards [eventually_gt_nhds hz] with x hx
  exact deriv_logRatio_eq hx

/-- Explicit second derivative of `Real.logRatio` for `0 < z`. -/
theorem hasDerivAt_deriv_logRatio {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv logRatio)
      (((1 + 2 * z) ^ 2 * (log (1 + z) + 2) * log (1 + 2 * z) -
          4 * (1 + z) * ((1 + z) * log (1 + z) + (1 + 2 * z)) * log (1 + z)) /
        ((1 + z) ^ 2 * (1 + 2 * z) ^ 2 * log (1 + z) ^ 3)) z := by
  have ha : 1 + z ≠ 0 := (one_add_pos_of_pos hz).ne'
  have hb : 1 + 2 * z ≠ 0 := (one_add_two_mul_pos_of_pos hz).ne'
  have hg : log (1 + z) ≠ 0 := (log_one_add_pos hz).ne'
  have hdg : HasDerivAt (fun x ↦ log (1 + x)) (1 / (1 + z)) z :=
    hasDerivAt_log_one_add (by linarith : -1 < z)
  have hdh : HasDerivAt (fun x ↦ log (1 + 2 * x)) (2 / (1 + 2 * z)) z :=
    hasDerivAt_log_one_add_two_mul (by linarith : -1 / 2 < z)
  have hda : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z := by simpa using (hasDerivAt_id' z).const_add 1
  have hdb : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 z := by
    simpa using ((hasDerivAt_id' z).const_mul 2).const_add 1
  have hnum : HasDerivAt logRatioDerivNum
      (2 * (1 * log (1 + z) + (1 + z) * (1 / (1 + z))) -
        (2 * log (1 + 2 * z) + (1 + 2 * z) * (2 / (1 + 2 * z)))) z := by
    have ht1 : HasDerivAt (fun x ↦ 2 * (1 + x) * log (1 + x))
        (2 * (1 * log (1 + z) + (1 + z) * (1 / (1 + z)))) z := by
      have h1 : HasDerivAt (fun x ↦ 2 * (1 + x)) (2 * 1) z := hda.const_mul 2
      convert h1.mul hdg using 1
      ring
    have ht2 : HasDerivAt (fun x ↦ (1 + 2 * x) * log (1 + 2 * x))
        (2 * log (1 + 2 * z) + (1 + 2 * z) * (2 / (1 + 2 * z))) z :=
      hdb.mul hdh
    exact ht1.sub ht2
  have hden : HasDerivAt (fun x ↦ (1 + x) * (1 + 2 * x) * log (1 + x) ^ 2)
      ((1 * (1 + 2 * z) + (1 + z) * 2) * log (1 + z) ^ 2 +
        (1 + z) * (1 + 2 * z) * (2 * log (1 + z) ^ 1 * (1 / (1 + z)))) z := by
    exact (hda.mul hdb).mul (hdg.fun_pow 2)
  have hden_ne : (1 + z) * (1 + 2 * z) * log (1 + z) ^ 2 ≠ 0 := by positivity
  have hq : HasDerivAt logRatioDerivExpr _ z := hnum.div hden hden_ne
  refine (hq.congr_of_eventuallyEq (deriv_logRatio_eventuallyEq hz)).congr_deriv ?_
  dsimp only [logRatioDerivNum]
  field_simp [ha, hb, hg]
  ring

/-- Explicit formula for `deriv (deriv Real.logRatio) z` on `(0, ∞)`. -/
theorem deriv_deriv_logRatio_eq {z : ℝ} (hz : 0 < z) :
    deriv (deriv logRatio) z =
      ((1 + 2 * z) ^ 2 * (log (1 + z) + 2) * log (1 + 2 * z) -
          4 * (1 + z) * ((1 + z) * log (1 + z) + (1 + 2 * z)) * log (1 + z)) /
        ((1 + z) ^ 2 * (1 + 2 * z) ^ 2 * log (1 + z) ^ 3) :=
  (hasDerivAt_deriv_logRatio hz).deriv

/-- Identification `iteratedDeriv 2 Real.logRatio z = deriv (deriv Real.logRatio) z`. -/
theorem iteratedDeriv_two_logRatio_eq (z : ℝ) :
    iteratedDeriv 2 logRatio z = deriv (deriv logRatio) z := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- The second-derivative weight $H(z) = (1 + 2z)^2 \Phi''(z)$. -/
noncomputable def logRatioWeight (z : ℝ) : ℝ :=
  (1 + 2 * z) ^ 2 * deriv (deriv logRatio) z

/-- Definitional unfolding of `Real.logRatioWeight`. -/
theorem logRatioWeight_def (z : ℝ) :
    logRatioWeight z = (1 + 2 * z) ^ 2 * deriv (deriv logRatio) z :=
  rfl

/-- Iterated-derivative identity
`logRatioWeight z = (1 + 2 * z) ^ 2 * iteratedDeriv 2 logRatio z`. -/
theorem logRatioWeight_eq_iteratedDeriv (z : ℝ) :
    logRatioWeight z = (1 + 2 * z) ^ 2 * iteratedDeriv 2 logRatio z := by
  rw [logRatioWeight_def, iteratedDeriv_two_logRatio_eq]

/-- Explicit closed form of `Real.logRatioWeight` for `0 < z`. -/
theorem logRatioWeight_eq {z : ℝ} (hz : 0 < z) :
    logRatioWeight z =
      ((1 + 2 * z) ^ 2 * (log (1 + z) + 2) * log (1 + 2 * z) -
          4 * (1 + z) * ((1 + z) * log (1 + z) + (1 + 2 * z)) * log (1 + z)) /
        ((1 + z) ^ 2 * log (1 + z) ^ 3) := by
  have ha : 1 + z ≠ 0 := (one_add_pos_of_pos hz).ne'
  have hb : 1 + 2 * z ≠ 0 := (one_add_two_mul_pos_of_pos hz).ne'
  have hg : log (1 + z) ≠ 0 := (log_one_add_pos hz).ne'
  rw [logRatioWeight_def, deriv_deriv_logRatio_eq hz]
  field_simp [ha, hb, hg]

private lemma logRatioWeight_eventuallyEq {z : ℝ} (hz : 0 < z) :
    logRatioWeight =ᶠ[𝓝 z]
      fun x ↦ logRatioSecondDerivNum x / ((1 + x) ^ 2 * log (1 + x) ^ 3) := by
  filter_upwards [eventually_gt_nhds hz] with x hx
  exact logRatioWeight_eq hx

/-- Explicit first derivative of `Real.logRatioWeight` for `0 < z`. -/
theorem hasDerivAt_logRatioWeight {z : ℝ} (hz : 0 < z) :
    HasDerivAt logRatioWeight
      (-(2 * (1 + 2 * z) ^ 2 * log (1 + 2 * z) *
            (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2) -
          2 * (1 + z) * (1 + 2 * z) * log (1 + z) *
            (6 * (1 + 2 * z) + (1 + 4 * z) * log (1 + z))) /
        ((1 + z) ^ 3 * (1 + 2 * z) * log (1 + z) ^ 4)) z := by
  have ha : 1 + z ≠ 0 := (one_add_pos_of_pos hz).ne'
  have hb : 1 + 2 * z ≠ 0 := (one_add_two_mul_pos_of_pos hz).ne'
  have hg : log (1 + z) ≠ 0 := (log_one_add_pos hz).ne'
  have hdg : HasDerivAt (fun x ↦ log (1 + x)) (1 / (1 + z)) z :=
    hasDerivAt_log_one_add (by linarith : -1 < z)
  have hdh : HasDerivAt (fun x ↦ log (1 + 2 * x)) (2 / (1 + 2 * z)) z :=
    hasDerivAt_log_one_add_two_mul (by linarith : -1 / 2 < z)
  have hda : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z := by simpa using (hasDerivAt_id' z).const_add 1
  have hdb : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 z := by
    simpa using ((hasDerivAt_id' z).const_mul 2).const_add 1
  have hdb2 : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x) ^ 2) (2 * (1 + 2 * z) ^ 1 * 2) z :=
    hdb.fun_pow 2
  have hd_g2 : HasDerivAt (fun x ↦ log (1 + x) + 2) (1 / (1 + z)) z := by
    simpa using hdg.add_const 2
  have hd_term1 : HasDerivAt (fun x ↦ (1 + 2 * x) ^ 2 * (log (1 + x) + 2) * log (1 + 2 * x))
      ((2 * (1 + 2 * z) ^ 1 * 2 * (log (1 + z) + 2) +
          (1 + 2 * z) ^ 2 * (1 / (1 + z))) * log (1 + 2 * z) +
        (1 + 2 * z) ^ 2 * (log (1 + z) + 2) * (2 / (1 + 2 * z))) z :=
    (hdb2.mul hd_g2).mul hdh
  have hd_ag : HasDerivAt (fun x ↦ (1 + x) * log (1 + x) + (1 + 2 * x))
      (1 * log (1 + z) + (1 + z) * (1 / (1 + z)) + 2) z :=
    (hda.mul hdg).add hdb
  have hd_term2 : HasDerivAt
      (fun x ↦ 4 * (1 + x) * ((1 + x) * log (1 + x) + (1 + 2 * x)) * log (1 + x))
      ((4 * 1 * ((1 + z) * log (1 + z) + (1 + 2 * z)) +
          4 * (1 + z) * (1 * log (1 + z) + (1 + z) * (1 / (1 + z)) + 2)) * log (1 + z) +
        4 * (1 + z) * ((1 + z) * log (1 + z) + (1 + 2 * z)) * (1 / (1 + z))) z := by
    have h4a : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x)) (4 * 1) z := hda.const_mul 4
    exact (h4a.mul hd_ag).mul hdg
  have hnum : HasDerivAt logRatioSecondDerivNum _ z := hd_term1.sub hd_term2
  have hden : HasDerivAt (fun x ↦ (1 + x) ^ 2 * log (1 + x) ^ 3)
      (2 * (1 + z) ^ 1 * 1 * log (1 + z) ^ 3 +
        (1 + z) ^ 2 * (3 * log (1 + z) ^ 2 * (1 / (1 + z)))) z := by
    exact (hda.fun_pow 2).mul (hdg.fun_pow 3)
  have hden_ne : (1 + z) ^ 2 * log (1 + z) ^ 3 ≠ 0 := by positivity
  have hq := hnum.div hden hden_ne
  refine (hq.congr_of_eventuallyEq (logRatioWeight_eventuallyEq hz)).congr_deriv ?_
  dsimp only [logRatioSecondDerivNum]
  field_simp [ha, hb, hg]
  ring

/-- Explicit `deriv` formula for `Real.logRatioWeight` on `(0, ∞)`. -/
theorem deriv_logRatioWeight_eq {z : ℝ} (hz : 0 < z) :
    deriv logRatioWeight z =
      -(2 * (1 + 2 * z) ^ 2 * log (1 + 2 * z) *
            (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2) -
          2 * (1 + z) * (1 + 2 * z) * log (1 + z) *
            (6 * (1 + 2 * z) + (1 + 4 * z) * log (1 + z))) /
        ((1 + z) ^ 3 * (1 + 2 * z) * log (1 + z) ^ 4) :=
  (hasDerivAt_logRatioWeight hz).deriv

/-! ### Strict positivity of $Q$ and strict antitonicity of $H$ on $(0, \infty)$ -/

private lemma quadratic_exp_sub_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ exp t - (1 + t + t ^ 2 / 2) := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ ∑ i ∈ Finset.range 3, t ^ i / (Nat.factorial i : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith [sum_le_exp_of_nonneg ht 3]

private lemma log_one_add_add_sq_div_two_le {z : ℝ} (hz : 0 ≤ z) :
    log (1 + z) + log (1 + z) ^ 2 / 2 ≤ z := by
  set g : ℝ := log (1 + z)
  have hg_nonneg : 0 ≤ g := log_nonneg (by linarith)
  have hexp : 1 + g + g ^ 2 / 2 ≤ exp g := by
    linarith [quadratic_exp_sub_nonneg hg_nonneg]
  rw [exp_log (by linarith)] at hexp
  linarith

private lemma logFactorA_pos {z : ℝ} (hz : 0 ≤ z) :
    0 < (1 + 2 * z) * (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2) := by
  set g : ℝ := log (1 + z)
  have hg_nonneg : 0 ≤ g := log_nonneg (by linarith)
  have hquad : g + g ^ 2 / 2 ≤ z := log_one_add_add_sq_div_two_le hz
  have h2zg : 0 ≤ 2 * z * g := by positivity
  have h3 : 0 < 3 * (1 + 2 * z) + (2 * z - 1) * g - g ^ 2 := by nlinarith [sq_nonneg g]
  have hb : 0 < 1 + 2 * z := by linarith
  exact mul_pos hb h3

private noncomputable def auxFactorA (z : ℝ) : ℝ :=
  (1 + 2 * z) * (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2)

private noncomputable def auxFactorB (z : ℝ) : ℝ :=
  (1 + z) * log (1 + z) * (6 * (1 + 2 * z) + (1 + 4 * z) * log (1 + z))

private noncomputable def auxWitnessW (z : ℝ) : ℝ :=
  log (1 + 2 * z) - auxFactorB z / auxFactorA z

private lemma auxFactorA_deriv {z : ℝ} (hz : -1 < z) :
    HasDerivAt auxFactorA
      (2 * (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2) +
        (1 + 2 * z) *
          (6 + (2 * log (1 + z) + (2 * z - 1) * (1 / (1 + z))) -
            2 * log (1 + z) ^ 1 * (1 / (1 + z)))) z := by
  have hdg : HasDerivAt (fun x ↦ log (1 + x)) (1 / (1 + z)) z := hasDerivAt_log_one_add hz
  have hdb : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 z := by
    simpa using ((hasDerivAt_id' z).const_mul 2).const_add 1
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 z := by
    simpa using ((hasDerivAt_id' z).const_mul 2).sub_const 1
  have hd_g2 : HasDerivAt (fun x ↦ log (1 + x) ^ 2) (2 * log (1 + z) ^ 1 * (1 / (1 + z))) z :=
    hdg.fun_pow 2
  have hd_inner : HasDerivAt
      (fun x ↦ 3 * (1 + 2 * x) + (2 * x - 1) * log (1 + x) - log (1 + x) ^ 2)
      (6 + (2 * log (1 + z) + (2 * z - 1) * (1 / (1 + z))) -
        2 * log (1 + z) ^ 1 * (1 / (1 + z))) z := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 * (1 + 2 * x)) 6 z := by
      convert hdb.const_mul 3 using 1
      ring
    exact (h1.add (hd_lin.mul hdg)).sub hd_g2
  exact hdb.mul hd_inner

private lemma auxFactorB_deriv {z : ℝ} (hz : -1 < z) :
    HasDerivAt auxFactorB
      ((1 * log (1 + z) + (1 + z) * (1 / (1 + z))) *
          (6 * (1 + 2 * z) + (1 + 4 * z) * log (1 + z)) +
        (1 + z) * log (1 + z) *
          (12 + (4 * log (1 + z) + (1 + 4 * z) * (1 / (1 + z))))) z := by
  have hdg : HasDerivAt (fun x ↦ log (1 + x)) (1 / (1 + z)) z := hasDerivAt_log_one_add hz
  have hda : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z := by simpa using (hasDerivAt_id' z).const_add 1
  have hd_6b : HasDerivAt (fun x : ℝ ↦ 6 * (1 + 2 * x)) 12 z := by
    convert (((hasDerivAt_id' z).const_mul 2).const_add 1).const_mul 6 using 1
    ring
  have hd_4z : HasDerivAt (fun x : ℝ ↦ 1 + 4 * x) 4 z := by
    simpa using ((hasDerivAt_id' z).const_mul 4).const_add 1
  exact (hda.mul hdg).mul (hd_6b.add (hd_4z.mul hdg))

private lemma auxWitnessW_deriv_pos {z : ℝ} (hz : 0 < z) : 0 < deriv auxWitnessW z := by
  have ha_pos : 0 < 1 + z := one_add_pos_of_pos hz
  have hb_pos : 0 < 1 + 2 * z := one_add_two_mul_pos_of_pos hz
  have hg_pos : 0 < log (1 + z) := log_one_add_pos hz
  have hA_pos : 0 < auxFactorA z := logFactorA_pos hz.le
  have hdA := auxFactorA_deriv (by linarith : -1 < z)
  have hdB := auxFactorB_deriv (by linarith : -1 < z)
  have hdh : HasDerivAt (fun x ↦ log (1 + 2 * x)) (2 / (1 + 2 * z)) z :=
    hasDerivAt_log_one_add_two_mul (by linarith : -1 / 2 < z)
  have hdW : HasDerivAt auxWitnessW _ z := hdh.sub (hdB.div hdA hA_pos.ne')
  have hnum_step :
      deriv auxWitnessW z =
        (2 * (1 + z) * auxFactorA z ^ 2 - (1 + 2 * z) *
          (((1 + z) * log (1 + z) + (1 + z)) * (6 * (1 + 2 * z) + (1 + 4 * z) * log (1 + z)) *
              auxFactorA z +
            (1 + z) * log (1 + z) * (12 * (1 + z) + 4 * (1 + z) * log (1 + z) + (1 + 4 * z)) *
              auxFactorA z -
            auxFactorB z *
              (2 * (1 + z) * (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2) +
                (1 + 2 * z) * (6 * (1 + z) + 2 * (1 + z) * log (1 + z) +
                  (2 * z - 1) - 2 * log (1 + z))))) /
          ((1 + z) * (1 + 2 * z) * auxFactorA z ^ 2) := by
    rw [hdW.deriv]
    field_simp [ha_pos.ne', hb_pos.ne', hA_pos.ne']
    ring
  have hpoly :
      2 * (1 + z) * auxFactorA z ^ 2 - (1 + 2 * z) *
        (((1 + z) * log (1 + z) + (1 + z)) * (6 * (1 + 2 * z) + (1 + 4 * z) * log (1 + z)) *
            auxFactorA z +
          (1 + z) * log (1 + z) * (12 * (1 + z) + 4 * (1 + z) * log (1 + z) + (1 + 4 * z)) *
            auxFactorA z -
          auxFactorB z *
            (2 * (1 + z) * (3 * (1 + 2 * z) + (2 * z - 1) * log (1 + z) - log (1 + z) ^ 2) +
              (1 + 2 * z) * (6 * (1 + z) + 2 * (1 + z) * log (1 + z) +
                (2 * z - 1) - 2 * log (1 + z)))) =
        log (1 + z) ^ 3 * (15 + 85 * z + 178 * z ^ 2 + 164 * z ^ 3 + 56 * z ^ 4) +
          log (1 + z) ^ 4 * (5 + 27 * z + 54 * z ^ 2 + 48 * z ^ 3 + 16 * z ^ 4) := by
    dsimp only [auxFactorA, auxFactorB]
    ring
  rw [hnum_step, hpoly]
  have hnum_pos :
      0 < log (1 + z) ^ 3 * (15 + 85 * z + 178 * z ^ 2 + 164 * z ^ 3 + 56 * z ^ 4) +
        log (1 + z) ^ 4 * (5 + 27 * z + 54 * z ^ 2 + 48 * z ^ 3 + 16 * z ^ 4) := by
    positivity
  have hden_pos : 0 < (1 + z) * (1 + 2 * z) * auxFactorA z ^ 2 := by positivity
  exact div_pos hnum_pos hden_pos

private lemma auxWitnessW_continuousOn : ContinuousOn auxWitnessW (Ici 0) := by
  have hc1 : ContinuousOn (fun z : ℝ ↦ log (1 + 2 * z)) (Ici 0) := fun z hz ↦
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.log
      (by linarith [mem_Ici.mp hz] : 1 + 2 * z ≠ 0)).continuousWithinAt
  have hcg : ContinuousOn (fun z : ℝ ↦ log (1 + z)) (Ici 0) := fun z hz ↦
    ((continuous_const.add continuous_id).continuousAt.log
      (by linarith [mem_Ici.mp hz] : 1 + z ≠ 0)).continuousWithinAt
  have hcA : ContinuousOn auxFactorA (Ici 0) := by
    unfold auxFactorA
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.mul
      (((continuous_const.mul (continuous_const.add
        (continuous_const.mul continuous_id))).continuousOn.add
        (((continuous_const.mul continuous_id).sub continuous_const).continuousOn.mul hcg)).sub
        (hcg.pow 2))
  have hcB : ContinuousOn auxFactorB (Ici 0) := by
    unfold auxFactorB
    exact ((continuous_const.add continuous_id).continuousOn.mul hcg).mul
      ((continuous_const.mul (continuous_const.add
        (continuous_const.mul continuous_id))).continuousOn.add
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.mul hcg))
  exact hc1.sub (hcB.div hcA fun z hz ↦ (logFactorA_pos (mem_Ici.mp hz)).ne')

private lemma auxWitnessW_pos {z : ℝ} (hz : 0 < z) : 0 < auxWitnessW z := by
  have hmono : StrictMonoOn auxWitnessW (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) auxWitnessW_continuousOn fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    exact auxWitnessW_deriv_pos hx
  have h0 : auxWitnessW 0 = 0 := by simp [auxWitnessW, auxFactorA, auxFactorB]
  rw [← h0]
  exact hmono (mem_Ici.mpr le_rfl) hz.le hz

private lemma logRatioWeightDerivNum_pos {z : ℝ} (hz : 0 < z) : 0 < logRatioWeightDerivNum z := by
  have hA_pos : 0 < auxFactorA z := logFactorA_pos hz.le
  have hb_pos : 0 < 1 + 2 * z := one_add_two_mul_pos_of_pos hz
  have hW_pos : 0 < auxWitnessW z := auxWitnessW_pos hz
  have hAhB : 0 < auxFactorA z * log (1 + 2 * z) - auxFactorB z := by
    have hmul := mul_pos hA_pos hW_pos
    rw [auxWitnessW, mul_sub, mul_div_cancel₀ _ hA_pos.ne'] at hmul
    exact hmul
  have hQ_eq : logRatioWeightDerivNum z =
      2 * (1 + 2 * z) * (auxFactorA z * log (1 + 2 * z) - auxFactorB z) := by
    dsimp only [logRatioWeightDerivNum, auxFactorA, auxFactorB]
    ring
  rw [hQ_eq]
  exact mul_pos (mul_pos zero_lt_two hb_pos) hAhB

/-- On `(0, ∞)`, `deriv Real.logRatioWeight` is strictly negative. -/
theorem logRatioWeight_deriv_neg {z : ℝ} (hz : 0 < z) : deriv logRatioWeight z < 0 := by
  rw [deriv_logRatioWeight_eq hz]
  change -logRatioWeightDerivNum z / ((1 + z) ^ 3 * (1 + 2 * z) * log (1 + z) ^ 4) < 0
  have hQ : 0 < logRatioWeightDerivNum z := logRatioWeightDerivNum_pos hz
  have ha_pos : 0 < 1 + z := one_add_pos_of_pos hz
  have hb_pos : 0 < 1 + 2 * z := one_add_two_mul_pos_of_pos hz
  have hg_pos : 0 < log (1 + z) := log_one_add_pos hz
  have hden : 0 < (1 + z) ^ 3 * (1 + 2 * z) * log (1 + z) ^ 4 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hQ) hden

/-- On `(0, ∞)`, `Real.logRatioWeight` is strictly antitone. -/
theorem strictAntiOn_logRatioWeight : StrictAntiOn logRatioWeight (Ioi 0) := by
  have hcont : ContinuousOn logRatioWeight (Ioi 0) := fun z hz ↦
    (hasDerivAt_logRatioWeight (mem_Ioi.mp hz)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun z hz ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hz
  exact logRatioWeight_deriv_neg hz

/-- On `(0, ∞)`, `Real.logRatioWeight` is antitone. -/
theorem antitoneOn_logRatioWeight : AntitoneOn logRatioWeight (Ioi 0) :=
  strictAntiOn_logRatioWeight.antitoneOn

/-! ### Elementary logarithm Taylor remainders and boundary limits at `0⁺` and `+∞` -/

private lemma log_one_add_ge_sub_sq {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ log (1 + u) := by
  let f : ℝ → ℝ := fun t ↦ log (1 + t) - (t - t ^ 2 / 2)
  have hcont : ContinuousOn f (Ici 0) := fun t ht ↦
    (((continuous_const.add continuous_id).continuousAt.log
      (by linarith [mem_Ici.mp ht] : 1 + t ≠ 0)).sub
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ x - x ^ 2 / 2) t)).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt f (1 / (1 + t) - (1 - t)) t := by
      have hd_poly : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t := by
        convert (hasDerivAt_id' t).sub (((hasDerivAt_pow 2 t)).div_const 2) using 1
        ring
      exact (hasDerivAt_log_one_add (by linarith)).sub hd_poly
    rw [hd.deriv, show 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) by
      field_simp [(by linarith : 1 + t ≠ 0)]; ring]
    positivity
  have hdiff : DifferentiableOn ℝ f (interior (Ici (0 : ℝ))) := fun t ht ↦ by
    rw [interior_Ici, mem_Ioi] at ht
    have hd_poly : DifferentiableAt ℝ (fun x : ℝ ↦ x - x ^ 2 / 2) t := by fun_prop
    exact
      ((hasDerivAt_log_one_add (by linarith)).differentiableAt.sub hd_poly).differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv
  have h0 : f 0 ≤ f u := hmono (mem_Ici.mpr le_rfl) hu hu
  dsimp [f] at h0
  linarith [log_one]

private lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - log (1 + t)
  have hcont : ContinuousOn f (Ici 0) := fun t ht ↦
    ((by fun_prop : ContinuousAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) t).sub
      ((continuous_const.add continuous_id).continuousAt.log
        (by linarith [mem_Ici.mp ht] : 1 + t ≠ 0))).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt f (1 - t + t ^ 2 - 1 / (1 + t)) t := by
      have hd_poly : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
        convert ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3) using 1
        ring
      exact hd_poly.sub (hasDerivAt_log_one_add (by linarith))
    rw [hd.deriv, show 1 - t + t ^ 2 - 1 / (1 + t) = t ^ 3 / (1 + t) by
      field_simp [(by linarith : 1 + t ≠ 0)]; ring]
    positivity
  have hdiff : DifferentiableOn ℝ f (interior (Ici (0 : ℝ))) := fun t ht ↦ by
    rw [interior_Ici, mem_Ioi] at ht
    have hd_poly : DifferentiableAt ℝ (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) t := by fun_prop
    exact
      (hd_poly.sub (hasDerivAt_log_one_add (by linarith)).differentiableAt).differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv
  have h0 : f 0 ≤ f u := hmono (mem_Ici.mpr le_rfl) hu hu
  dsimp [f] at h0
  linarith [log_one]

private lemma log_one_add_ge_quartic {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ log (1 + u) := by
  let f : ℝ → ℝ := fun t ↦ log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  have hcont : ContinuousOn f (Ici 0) := fun t ht ↦
    (((continuous_const.add continuous_id).continuousAt.log
      (by linarith [mem_Ici.mp ht] : 1 + t ≠ 0)).sub
      (by fun_prop :
        ContinuousAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) t)).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt f (1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3)) t := by
      have hd_poly : HasDerivAt
          (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) (1 - t + t ^ 2 - t ^ 3) t := by
        convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4) using 1
        ring
      exact (hasDerivAt_log_one_add (by linarith)).sub hd_poly
    rw [hd.deriv, show 1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3) = t ^ 4 / (1 + t) by
      field_simp [(by linarith : 1 + t ≠ 0)]; ring]
    positivity
  have hdiff : DifferentiableOn ℝ f (interior (Ici (0 : ℝ))) := fun t ht ↦ by
    rw [interior_Ici, mem_Ioi] at ht
    have hd_poly :
        DifferentiableAt ℝ (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) t := by
      fun_prop
    exact
      ((hasDerivAt_log_one_add (by linarith)).differentiableAt.sub hd_poly).differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv
  have h0 : f 0 ≤ f u := hmono (mem_Ici.mpr le_rfl) hu hu
  dsimp [f] at h0
  linarith [log_one]

private lemma tendsto_log_one_add_div_nhdsGT_zero :
    Tendsto (fun z : ℝ ↦ log (1 + z) / z) (𝓝[>] 0) (𝓝 1) := by
  have hlo : Tendsto (fun z : ℝ ↦ 1 - z / 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).div_const 2)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mem_Ioi] at hz
    have hge := log_one_add_ge_sub_sq hz.le
    rw [le_div_iff₀ hz]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mem_Ioi] at hz
    have hle := log_le_sub_one_of_pos (one_add_pos_of_pos hz)
    rw [div_le_one hz]
    linarith

/-- Right-hand limit `logRatio z → 2` as `z → 0⁺`. -/
theorem tendsto_logRatio_nhdsGT_zero : Tendsto logRatio (𝓝[>] 0) (𝓝 2) := by
  have h2 : Tendsto (fun z : ℝ ↦ log (1 + 2 * z) / (2 * z)) (𝓝[>] 0) (𝓝 1) := by
    have hmul_tend : Tendsto (fun z : ℝ ↦ 2 * z) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul 2).mono_left
        nhdsWithin_le_nhds
    have hmul_mem : ∀ᶠ z : ℝ in 𝓝[>] 0, 2 * z ∈ Ioi (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_pos zero_lt_two hz
    have hmul : Tendsto (fun z : ℝ ↦ 2 * z) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hmul_tend, hmul_mem⟩
    exact tendsto_log_one_add_div_nhdsGT_zero.comp hmul
  have hratio : Tendsto (fun z : ℝ ↦ 2 * (log (1 + 2 * z) / (2 * z)) / (log (1 + z) / z))
      (𝓝[>] 0) (𝓝 2) := by
    convert (h2.const_mul 2).div tendsto_log_one_add_div_nhdsGT_zero one_ne_zero using 1
    norm_num
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mem_Ioi] at hz
  rw [logRatio_def]
  field_simp [hz.ne', (log_one_add_pos hz).ne']

/-- Limit at `+∞`: `logRatio z → 1` as `z → +∞`. -/
theorem tendsto_logRatio_atTop : Tendsto logRatio atTop (𝓝 1) := by
  have hquot : Tendsto (fun z : ℝ ↦ (1 + 2 * z) / (1 + z)) atTop (𝓝 2) := by
    have hsub : Tendsto (fun z : ℝ ↦ 2 - 1 / (1 + z)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id))
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    field_simp [(one_add_pos_of_pos hz).ne']
    ring
  have hdiff : Tendsto (fun z : ℝ ↦ log ((1 + 2 * z) / (1 + z))) atTop (𝓝 (log 2)) :=
    (continuousAt_log two_ne_zero).tendsto.comp hquot
  have hlog : Tendsto (fun z : ℝ ↦ log (1 + z)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hsmall : Tendsto (fun z : ℝ ↦ log ((1 + 2 * z) / (1 + z)) / log (1 + z)) atTop (𝓝 0) :=
    hdiff.div_atTop hlog
  have hlim : Tendsto (fun z : ℝ ↦ 1 + log ((1 + 2 * z) / (1 + z)) / log (1 + z)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hsmall
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have ha := one_add_pos_of_pos hz
  have hb := one_add_two_mul_pos_of_pos hz
  have hg := log_one_add_pos hz
  rw [logRatio_def, log_div hb.ne' ha.ne']
  field_simp [hg.ne']
  ring

/-- Right-hand limit `deriv Real.logRatio z → -1` as `z → 0⁺`. -/
theorem tendsto_deriv_logRatio_nhdsGT_zero :
    Tendsto (deriv logRatio) (𝓝[>] 0) (𝓝 (-1)) := by
  have hnum_lim : Tendsto
      (fun z : ℝ ↦ (2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z)) / z ^ 2)
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hlin : Tendsto (fun z : ℝ ↦ 13 * z) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul 13).mono_left
        nhdsWithin_le_nhds
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hlin)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with z hz
    have hz0 : 0 < z := hz.1
    have hz1 : z ≤ 1 := hz.2
    have hge1 := log_one_add_ge_sub_sq hz0.le
    have hle1 := log_one_add_le_cubic hz0.le
    have hge2 := log_one_add_ge_sub_sq (by linarith : 0 ≤ 2 * z)
    have hle2 := log_one_add_le_cubic (by linarith : 0 ≤ 2 * z)
    set e1 := log (1 + z) - (z - z ^ 2 / 2)
    set e2 := log (1 + 2 * z) - (2 * z - 2 * z ^ 2)
    have he1_lo : 0 ≤ e1 := by dsimp [e1]; linarith
    have he1_hi : e1 ≤ z ^ 3 / 3 := by dsimp [e1]; linarith
    have he2_lo : 0 ≤ e2 := by dsimp [e2]; linarith
    have he2_hi : e2 ≤ 8 * z ^ 3 / 3 := by dsimp [e2]; linarith
    have hid : 2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z) + z ^ 2 =
        3 * z ^ 3 + 2 * (1 + z) * e1 - (1 + 2 * z) * e2 := by
      dsimp [e1, e2]; ring
    have habs : |2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z) + z ^ 2| ≤
        13 * z ^ 3 := by
      rw [hid]
      have ht1 : |3 * z ^ 3| ≤ 3 * z ^ 3 := by rw [abs_of_nonneg (by positivity)]
      have ht2 : |2 * (1 + z) * e1| ≤ 4 / 3 * z ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : 2 * (1 + z) ≤ 4 := by linarith
        exact (mul_le_mul h1 he1_hi he1_lo (by positivity)).trans_eq (by ring)
      have ht3 : |(1 + 2 * z) * e2| ≤ 8 * z ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : 1 + 2 * z ≤ 3 := by linarith
        exact (mul_le_mul h1 he2_hi he2_lo (by positivity)).trans_eq (by ring)
      have htri : |3 * z ^ 3 + 2 * (1 + z) * e1 - (1 + 2 * z) * e2| ≤
          |3 * z ^ 3| + |2 * (1 + z) * e1| + |(1 + 2 * z) * e2| := by
        calc
          |3 * z ^ 3 + 2 * (1 + z) * e1 - (1 + 2 * z) * e2|
              ≤ |3 * z ^ 3 + 2 * (1 + z) * e1| + |(1 + 2 * z) * e2| := abs_sub _ _
          _ ≤ |3 * z ^ 3| + |2 * (1 + z) * e1| + |(1 + 2 * z) * e2| := by
              gcongr; exact abs_add_le _ _
      linarith
    rw [Real.norm_eq_abs, show
      (2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z)) / z ^ 2 - (-1) =
        (2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z) + z ^ 2) / z ^ 2 by
      field_simp [hz0.ne']; ring, abs_div, abs_of_pos (sq_pos_of_pos hz0),
      div_le_iff₀ (sq_pos_of_pos hz0)]
    calc
      |2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z) + z ^ 2| ≤ 13 * z ^ 3 := habs
      _ = 13 * z * z ^ 2 := by ring
  have hden_lim : Tendsto
      (fun z : ℝ ↦ (1 + z) * (1 + 2 * z) * (log (1 + z) / z) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have ha : Tendsto (fun z : ℝ ↦ 1 + z) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun z : ℝ ↦ 1 + 2 * z) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul 2)).mono_left nhdsWithin_le_nhds
    simpa using (ha.mul hb).mul (tendsto_log_one_add_div_nhdsGT_zero.pow 2)
  have hquot : Tendsto
      (fun z : ℝ ↦
        ((2 * (1 + z) * log (1 + z) - (1 + 2 * z) * log (1 + 2 * z)) / z ^ 2) /
          ((1 + z) * (1 + 2 * z) * (log (1 + z) / z) ^ 2))
      (𝓝[>] 0) (𝓝 (-1 / 1)) :=
    hnum_lim.div hden_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [mem_Ioi] at hz
  rw [deriv_logRatio_eq hz]
  field_simp [hz.ne', (one_add_pos_of_pos hz).ne', (one_add_two_mul_pos_of_pos hz).ne',
    (log_one_add_pos hz).ne']

/-- Limit at `+∞`: `deriv Real.logRatio z → 0` as `z → +∞`. -/
theorem tendsto_deriv_logRatio_atTop : Tendsto (deriv logRatio) atTop (𝓝 0) := by
  have hlog : Tendsto (fun z : ℝ ↦ log (1 + z)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hb_atTop : Tendsto (fun z : ℝ ↦ 1 + 2 * z) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop zero_lt_two)
  have ha_atTop : Tendsto (fun z : ℝ ↦ 1 + z) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have h1 : Tendsto (fun z : ℝ ↦ 2 / ((1 + 2 * z) * log (1 + z))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hb_atTop.atTop_mul_atTop₀ hlog)
  have h2 : Tendsto (fun z : ℝ ↦ 2 / ((1 + z) * log (1 + z))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ha_atTop.atTop_mul_atTop₀ hlog)
  have hsum : Tendsto
      (fun z : ℝ ↦ 2 / ((1 + 2 * z) * log (1 + z)) + 2 / ((1 + z) * log (1 + z)))
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have ha := one_add_pos_of_pos hz
  have hb := one_add_two_mul_pos_of_pos hz
  have hg := log_one_add_pos hz
  have hlr : logRatio z < 2 := logRatio_lt_two hz
  rw [logRatio_def] at hlr
  have hrewrite : deriv logRatio z =
      2 / ((1 + 2 * z) * log (1 + z)) -
        (log (1 + 2 * z) / log (1 + z)) / ((1 + z) * log (1 + z)) := by
    rw [deriv_logRatio_eq hz]
    field_simp [ha.ne', hb.ne', hg.ne']
  rw [Real.norm_eq_abs, hrewrite]
  have hterm1 : 0 ≤ 2 / ((1 + 2 * z) * log (1 + z)) := by positivity
  have hterm2_pos : 0 ≤ (log (1 + 2 * z) / log (1 + z)) / ((1 + z) * log (1 + z)) := by
    have hh := log_one_add_two_mul_pos hz
    positivity
  have hterm2_le : (log (1 + 2 * z) / log (1 + z)) / ((1 + z) * log (1 + z)) ≤
      2 / ((1 + z) * log (1 + z)) := by
    gcongr
  calc
    |2 / ((1 + 2 * z) * log (1 + z)) -
        (log (1 + 2 * z) / log (1 + z)) / ((1 + z) * log (1 + z))|
        ≤ |2 / ((1 + 2 * z) * log (1 + z))| +
          |(log (1 + 2 * z) / log (1 + z)) / ((1 + z) * log (1 + z))| := abs_sub _ _
    _ = 2 / ((1 + 2 * z) * log (1 + z)) +
          (log (1 + 2 * z) / log (1 + z)) / ((1 + z) * log (1 + z)) := by
        rw [abs_of_nonneg hterm1, abs_of_nonneg hterm2_pos]
    _ ≤ 2 / ((1 + 2 * z) * log (1 + z)) + 2 / ((1 + z) * log (1 + z)) := by gcongr

private lemma logRatio_p0_poly (z : ℝ) :
    (1 + 2 * z) ^ 2 * ((z - z ^ 2 / 2 + z ^ 3 / 3) + 2) * (2 * z - 2 * z ^ 2 + 8 / 3 * z ^ 3) -
      4 * (1 + z) * ((1 + z) * (z - z ^ 2 / 2 + z ^ 3 / 3) + (1 + 2 * z)) *
        (z - z ^ 2 / 2 + z ^ 3 / 3) -
      3 * (1 + z) ^ 2 * (z - z ^ 2 / 2 + z ^ 3 / 3) ^ 3 =
      z ^ 4 * (9 / 2 + 83 / 4 * z + 443 / 72 * z ^ 2 - 17 / 4 * z ^ 3 +
        251 / 72 * z ^ 4 - 31 / 36 * z ^ 5 + 5 / 18 * z ^ 6 - 1 / 9 * z ^ 7) := by
  ring

private lemma logRatioSecondDerivNum_id (z g h g0 h0 : ℝ) :
    ((1 + 2 * z) ^ 2 * (g + 2) * h - 4 * (1 + z) * ((1 + z) * g + (1 + 2 * z)) * g -
        3 * (1 + z) ^ 2 * g ^ 3) =
      ((1 + 2 * z) ^ 2 * (g0 + 2) * h0 - 4 * (1 + z) * ((1 + z) * g0 + (1 + 2 * z)) * g0 -
          3 * (1 + z) ^ 2 * g0 ^ 3) -
        (1 + 2 * z) ^ 2 * (g + 2) * (h0 - h) -
        (g0 - g) * ((1 + 2 * z) ^ 2 * h0 - 4 * (1 + z) ^ 2 * (g + g0) -
          4 * (1 + z) * (1 + 2 * z) - 3 * (1 + z) ^ 2 * (g ^ 2 + g * g0 + g0 ^ 2)) := by
  ring

private lemma logRatioSecondDerivNum_sub_bound {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    |logRatioSecondDerivNum z - 3 * (1 + z) ^ 2 * log (1 + z) ^ 3| ≤ 1168 * z ^ 4 := by
  set g : ℝ := log (1 + z)
  set h : ℝ := log (1 + 2 * z)
  set g0 : ℝ := z - z ^ 2 / 2 + z ^ 3 / 3
  set h0 : ℝ := 2 * z - 2 * z ^ 2 + 8 / 3 * z ^ 3
  have hg_nonneg : 0 ≤ g := (log_one_add_pos hz0).le
  have hg_le : g ≤ z := by linarith [log_le_sub_one_of_pos (one_add_pos_of_pos hz0)]
  have hg_le_one : g ≤ 1 := hg_le.trans hz1
  have hz_sq_le : z ^ 2 ≤ z := by nlinarith only [hz0, hz1]
  have hz_cube_nonneg : 0 ≤ z ^ 3 := pow_nonneg hz0.le 3
  have hz_cube_le_sq : z ^ 3 ≤ z ^ 2 := by nlinarith only [hz0, hz1]
  have hz_cube_le : z ^ 3 ≤ 1 := pow_le_one₀ hz0.le hz1
  have hg0_nonneg : 0 ≤ g0 := by dsimp [g0]; linarith
  have hg0_le : g0 ≤ 1 := by dsimp [g0]; linarith
  have hh0_nonneg : 0 ≤ h0 := by dsimp [h0]; linarith
  have hh0_le : h0 ≤ 3 := by dsimp [h0]; linarith
  have hr1_lo : 0 ≤ g0 - g := by
    have := log_one_add_le_cubic hz0.le
    dsimp [g, g0] at *; linarith
  have hr1_hi : g0 - g ≤ z ^ 4 / 4 := by
    have := log_one_add_ge_quartic hz0.le
    dsimp [g, g0] at *; linarith
  have hr2_lo : 0 ≤ h0 - h := by
    have hle := log_one_add_le_cubic (by linarith : 0 ≤ 2 * z)
    dsimp [h, h0]; linarith
  have hr2_hi : h0 - h ≤ 4 * z ^ 4 := by
    have hge := log_one_add_ge_quartic (by linarith : 0 ≤ 2 * z)
    dsimp [h, h0]; linarith
  have hP0_abs :
      |(1 + 2 * z) ^ 2 * (g0 + 2) * h0 - 4 * (1 + z) * ((1 + z) * g0 + (1 + 2 * z)) * g0 -
        3 * (1 + z) ^ 2 * g0 ^ 3| ≤ 41 * z ^ 4 := by
    change |(1 + 2 * z) ^ 2 * ((z - z ^ 2 / 2 + z ^ 3 / 3) + 2) *
          (2 * z - 2 * z ^ 2 + 8 / 3 * z ^ 3) -
        4 * (1 + z) * ((1 + z) * (z - z ^ 2 / 2 + z ^ 3 / 3) + (1 + 2 * z)) *
          (z - z ^ 2 / 2 + z ^ 3 / 3) -
        3 * (1 + z) ^ 2 * (z - z ^ 2 / 2 + z ^ 3 / 3) ^ 3| ≤ 41 * z ^ 4
    rw [logRatio_p0_poly z, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 4)]
    have hpow_nonneg : ∀ k : ℕ, 0 ≤ z ^ k := fun k ↦ pow_nonneg hz0.le k
    have hpow_le : ∀ k : ℕ, z ^ k ≤ 1 := fun k ↦ pow_le_one₀ hz0.le hz1
    have hhi : 9 / 2 + 83 / 4 * z + 443 / 72 * z ^ 2 - 17 / 4 * z ^ 3 +
        251 / 72 * z ^ 4 - 31 / 36 * z ^ 5 + 5 / 18 * z ^ 6 - 1 / 9 * z ^ 7 ≤ 41 := by
      have hp2 := hpow_le 2
      have hp3 := hpow_nonneg 3
      have hp4 := hpow_le 4
      have hp5 := hpow_nonneg 5
      have hp6 := hpow_le 6
      have hp7 := hpow_nonneg 7
      linarith
    have hlo : -41 ≤ 9 / 2 + 83 / 4 * z + 443 / 72 * z ^ 2 - 17 / 4 * z ^ 3 +
        251 / 72 * z ^ 4 - 31 / 36 * z ^ 5 + 5 / 18 * z ^ 6 - 1 / 9 * z ^ 7 := by
      have hp2 := hpow_nonneg 2
      have hp3 := hpow_le 3
      have hp4 := hpow_nonneg 4
      have hp5 := hpow_le 5
      have hp6 := hpow_nonneg 6
      have hp7 := hpow_le 7
      linarith
    have hq_le := abs_le.mpr ⟨hlo, hhi⟩
    calc
      z ^ 4 * |9 / 2 + 83 / 4 * z + 443 / 72 * z ^ 2 - 17 / 4 * z ^ 3 +
          251 / 72 * z ^ 4 - 31 / 36 * z ^ 5 + 5 / 18 * z ^ 6 - 1 / 9 * z ^ 7|
          ≤ z ^ 4 * 41 := mul_le_mul_of_nonneg_left hq_le (hpow_nonneg 4)
      _ = 41 * z ^ 4 := by ring
  have ha2_hi : (1 + z) ^ 2 ≤ 4 := by
    have : 1 + z ≤ 2 := by linarith
    exact (pow_le_pow_left₀ (by linarith) this 2).trans_eq (by norm_num)
  have hb2_hi : (1 + 2 * z) ^ 2 ≤ 9 := by
    have : 1 + 2 * z ≤ 3 := by linarith
    exact (pow_le_pow_left₀ (by linarith) this 2).trans_eq (by norm_num)
  have ht2 : |(1 + 2 * z) ^ 2 * (g + 2) * (h0 - h)| ≤ 108 * z ^ 4 := by
    have h1 : (1 + 2 * z) ^ 2 * (g + 2) ≤ 27 :=
      (mul_le_mul hb2_hi (by linarith : g + 2 ≤ 3) (by positivity) (by positivity)).trans_eq
        (by norm_num)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul h1 hr2_hi hr2_lo (by positivity)).trans_eq (by ring)
  have hcoef :
      |(1 + 2 * z) ^ 2 * h0 - 4 * (1 + z) ^ 2 * (g + g0) -
        4 * (1 + z) * (1 + 2 * z) - 3 * (1 + z) ^ 2 * (g ^ 2 + g * g0 + g0 ^ 2)| ≤ 120 := by
    have hc1_nonneg : 0 ≤ (1 + 2 * z) ^ 2 * h0 := by positivity
    have hc1_hi : (1 + 2 * z) ^ 2 * h0 ≤ 27 :=
      (mul_le_mul hb2_hi hh0_le hh0_nonneg (by positivity)).trans_eq (by norm_num)
    have hc2_nonneg : 0 ≤ 4 * (1 + z) ^ 2 * (g + g0) := by positivity
    have hc2_hi : 4 * (1 + z) ^ 2 * (g + g0) ≤ 32 :=
      (mul_le_mul (by linarith : 4 * (1 + z) ^ 2 ≤ 16) (by linarith : g + g0 ≤ 2)
        (by positivity) (by positivity)).trans_eq (by norm_num)
    have hc3_nonneg : 0 ≤ 4 * (1 + z) * (1 + 2 * z) := by positivity
    have hc3_hi : 4 * (1 + z) * (1 + 2 * z) ≤ 24 :=
      (mul_le_mul (by linarith : 4 * (1 + z) ≤ 8) (by linarith : 1 + 2 * z ≤ 3)
        (by positivity) (by positivity)).trans_eq (by norm_num)
    have hc4_nonneg : 0 ≤ 3 * (1 + z) ^ 2 * (g ^ 2 + g * g0 + g0 ^ 2) := by positivity
    have hc4_hi : 3 * (1 + z) ^ 2 * (g ^ 2 + g * g0 + g0 ^ 2) ≤ 36 := by
      have hg_sq : g ^ 2 ≤ 1 := pow_le_one₀ hg_nonneg hg_le_one
      have hg0_sq : g0 ^ 2 ≤ 1 := pow_le_one₀ hg0_nonneg hg0_le
      have hgg0 : g * g0 ≤ 1 := (mul_le_mul_of_nonneg_left hg0_le hg_nonneg).trans (by linarith)
      exact (mul_le_mul (by linarith : 3 * (1 + z) ^ 2 ≤ 12)
        (by linarith : g ^ 2 + g * g0 + g0 ^ 2 ≤ 3) (by positivity) (by positivity)).trans_eq
        (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht3 :
      |(g0 - g) * ((1 + 2 * z) ^ 2 * h0 - 4 * (1 + z) ^ 2 * (g + g0) -
        4 * (1 + z) * (1 + 2 * z) - 3 * (1 + z) ^ 2 * (g ^ 2 + g * g0 + g0 ^ 2))| ≤
        30 * z ^ 4 := by
    rw [abs_mul, abs_of_nonneg hr1_lo]
    exact (mul_le_mul hr1_hi hcoef (abs_nonneg _) (by positivity)).trans_eq (by ring)
  change |logRatioSecondDerivNum z - 3 * (1 + z) ^ 2 * g ^ 3| ≤ 1168 * z ^ 4
  rw [show logRatioSecondDerivNum z - 3 * (1 + z) ^ 2 * g ^ 3 =
    (1 + 2 * z) ^ 2 * (g + 2) * h - 4 * (1 + z) * ((1 + z) * g + (1 + 2 * z)) * g -
      3 * (1 + z) ^ 2 * g ^ 3 from rfl]
  rw [logRatioSecondDerivNum_id z g h g0 h0]
  set T1 := (1 + 2 * z) ^ 2 * (g0 + 2) * h0 -
    4 * (1 + z) * ((1 + z) * g0 + (1 + 2 * z)) * g0 - 3 * (1 + z) ^ 2 * g0 ^ 3
  set T2 := (1 + 2 * z) ^ 2 * (g + 2) * (h0 - h)
  set T3 := (g0 - g) * ((1 + 2 * z) ^ 2 * h0 - 4 * (1 + z) ^ 2 * (g + g0) -
    4 * (1 + z) * (1 + 2 * z) - 3 * (1 + z) ^ 2 * (g ^ 2 + g * g0 + g0 ^ 2))
  calc
    |T1 - T2 - T3| ≤ |T1 - T2| + |T3| := abs_sub _ _
    _ ≤ |T1| + |T2| + |T3| := by gcongr; exact abs_sub _ _
    _ ≤ 41 * z ^ 4 + 108 * z ^ 4 + 30 * z ^ 4 := by gcongr
    _ ≤ 1168 * z ^ 4 := by linarith [pow_nonneg hz0.le 4]

/-- Right-hand limit `Real.logRatioWeight z → 3` as `z → 0⁺`. -/
theorem tendsto_logRatioWeight_nhdsGT_zero :
    Tendsto logRatioWeight (𝓝[>] 0) (𝓝 3) := by
  have hlin : Tendsto (fun z : ℝ ↦ 9344 * z) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul 9344).mono_left
      nhdsWithin_le_nhds
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hlin)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with z hz
  have hz0 : 0 < z := hz.1
  have hz1 : z ≤ 1 := hz.2
  have hg_ge : z / 2 ≤ log (1 + z) := by
    have hge := log_one_add_ge_sub_sq hz0.le
    have hsq : z ^ 2 ≤ z := by nlinarith only [hz0, hz1]
    linarith
  have hden_ge : z ^ 3 / 8 ≤ (1 + z) ^ 2 * log (1 + z) ^ 3 := by
    have h1 : 1 ≤ (1 + z) ^ 2 := by
      have : 1 ≤ 1 + z := by linarith
      simpa using pow_le_pow_left₀ zero_le_one this 2
    have h2 : (z / 2) ^ 3 ≤ log (1 + z) ^ 3 := pow_le_pow_left₀ (by positivity) hg_ge 3
    calc
      z ^ 3 / 8 = 1 * (z / 2) ^ 3 := by ring
      _ ≤ (1 + z) ^ 2 * log (1 + z) ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hden_pos : 0 < (1 + z) ^ 2 * log (1 + z) ^ 3 := by
    have := log_one_add_pos hz0; positivity
  rw [Real.norm_eq_abs, logRatioWeight_eq hz0]
  have hsub :
      ((1 + 2 * z) ^ 2 * (log (1 + z) + 2) * log (1 + 2 * z) -
          4 * (1 + z) * ((1 + z) * log (1 + z) + (1 + 2 * z)) * log (1 + z)) /
        ((1 + z) ^ 2 * log (1 + z) ^ 3) - 3 =
        (logRatioSecondDerivNum z - 3 * (1 + z) ^ 2 * log (1 + z) ^ 3) /
          ((1 + z) ^ 2 * log (1 + z) ^ 3) := by
    dsimp only [logRatioSecondDerivNum]
    field_simp [(one_add_pos_of_pos hz0).ne', (log_one_add_pos hz0).ne']
  rw [hsub, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc
    |logRatioSecondDerivNum z - 3 * (1 + z) ^ 2 * log (1 + z) ^ 3| ≤ 1168 * z ^ 4 :=
      logRatioSecondDerivNum_sub_bound hz0 hz1
    _ = 9344 * z * (z ^ 3 / 8) := by ring
    _ ≤ 9344 * z * ((1 + z) ^ 2 * log (1 + z) ^ 3) := by gcongr

/-- Limit at `+∞`: `Real.logRatioWeight z → 0` as `z → +∞`. -/
theorem tendsto_logRatioWeight_atTop : Tendsto logRatioWeight atTop (𝓝 0) := by
  have hlog : Tendsto (fun z : ℝ ↦ log (1 + z)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hb_div_a : Tendsto (fun z : ℝ ↦ (1 + 2 * z) / (1 + z)) atTop (𝓝 2) := by
    have hsub : Tendsto (fun z : ℝ ↦ 2 - 1 / (1 + z)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id))
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    field_simp [(one_add_pos_of_pos hz).ne']
    ring
  have h1 : Tendsto
      (fun z : ℝ ↦ ((1 + 2 * z) / (1 + z)) ^ 2 * (1 + 2 / log (1 + z)) *
        logRatio z * (1 / log (1 + z))) atTop (𝓝 (2 ^ 2 * 1 * 1 * 0)) := by
    have hg_inv : Tendsto (fun z : ℝ ↦ 1 / log (1 + z)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have h2g : Tendsto (fun z : ℝ ↦ 1 + 2 / log (1 + z)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
    exact (((hb_div_a.pow 2).mul h2g).mul tendsto_logRatio_atTop).mul hg_inv
  have h2 : Tendsto (fun z : ℝ ↦ 4 / log (1 + z)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h3 : Tendsto (fun z : ℝ ↦ 4 * ((1 + 2 * z) / (1 + z)) * (1 / log (1 + z) ^ 2))
      atTop (𝓝 (4 * 2 * 0)) := by
    have hg2_inv : Tendsto (fun z : ℝ ↦ 1 / log (1 + z) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hlog.atTop_mul_atTop₀ hlog |> fun h ↦
        by simpa [sq] using h)
    exact (hb_div_a.const_mul 4).mul hg2_inv
  have hcomb := (h1.sub h2).sub h3
  norm_num at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have ha := one_add_pos_of_pos hz
  have hg := log_one_add_pos hz
  rw [logRatioWeight_eq hz, logRatio_def]
  field_simp [ha.ne', hg.ne']
  ring

/-! ### Global bounds and strict monotonicity corollaries -/

/-- Strict positivity `0 < Real.logRatioWeight z` for all `z > 0`. -/
theorem logRatioWeight_pos {z : ℝ} (hz : 0 < z) : 0 < logRatioWeight z := by
  have hle : 0 ≤ logRatioWeight (z + 1) := by
    refine le_of_tendsto tendsto_logRatioWeight_atTop ?_
    filter_upwards [eventually_ge_atTop (z + 1)] with y hy
    exact antitoneOn_logRatioWeight (show 0 < z + 1 by linarith) (show 0 < y by linarith) hy
  have hlt : logRatioWeight (z + 1) < logRatioWeight z :=
    strictAntiOn_logRatioWeight hz (show 0 < z + 1 by linarith) (by linarith)
  exact hle.trans_lt hlt

/-- Strict upper bound `Real.logRatioWeight z < 3` for all `z > 0`. -/
theorem logRatioWeight_lt_three {z : ℝ} (hz : 0 < z) : logRatioWeight z < 3 := by
  have hz2 : 0 < z / 2 := half_pos hz
  have hle : logRatioWeight (z / 2) ≤ 3 := by
    refine ge_of_tendsto tendsto_logRatioWeight_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hz2] with y hy
    exact antitoneOn_logRatioWeight hy.1 hz2 hy.2.le
  have hlt : logRatioWeight z < logRatioWeight (z / 2) :=
    strictAntiOn_logRatioWeight hz2 hz (half_lt_self hz)
  exact hlt.trans_le hle

/-- On `(0, ∞)`, `deriv Real.logRatio` is strictly monotone (hence `logRatio` is strictly
convex). -/
theorem strictMonoOn_deriv_logRatio : StrictMonoOn (deriv logRatio) (Ioi 0) := by
  have hcont : ContinuousOn (deriv logRatio) (Ioi 0) := fun x hx ↦
    (hasDerivAt_deriv_logRatio (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun x hx ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hx
  have hW := logRatioWeight_pos hx
  rw [logRatioWeight_def] at hW
  exact pos_of_mul_pos_right hW (sq_nonneg _)

/-- Strict negativity `deriv Real.logRatio z < 0` for all `z > 0`. -/
theorem deriv_logRatio_neg {z : ℝ} (hz : 0 < z) : deriv logRatio z < 0 := by
  have hle : deriv logRatio (z + 1) ≤ 0 := by
    refine ge_of_tendsto tendsto_deriv_logRatio_atTop ?_
    filter_upwards [eventually_ge_atTop (z + 1)] with y hy
    exact strictMonoOn_deriv_logRatio.monotoneOn (show 0 < z + 1 by linarith)
      (show 0 < y by linarith) hy
  have hlt : deriv logRatio z < deriv logRatio (z + 1) :=
    strictMonoOn_deriv_logRatio hz (show 0 < z + 1 by linarith) (by linarith)
  exact hlt.trans_le hle

/-- Strict lower bound `-1 < deriv Real.logRatio z` for all `z > 0`. -/
theorem neg_one_lt_deriv_logRatio {z : ℝ} (hz : 0 < z) : -1 < deriv logRatio z := by
  have hz2 : 0 < z / 2 := half_pos hz
  have hle : -1 ≤ deriv logRatio (z / 2) := by
    refine le_of_tendsto tendsto_deriv_logRatio_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hz2] with y hy
    exact strictMonoOn_deriv_logRatio.monotoneOn hy.1 hz2 hy.2.le
  have hlt : deriv logRatio (z / 2) < deriv logRatio z :=
    strictMonoOn_deriv_logRatio hz2 hz (half_lt_self hz)
  exact hle.trans_lt hlt

/-- On `(0, ∞)`, `Real.logRatio` is strictly antitone. -/
theorem strictAntiOn_logRatio : StrictAntiOn logRatio (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_logRatio fun z hz ↦ by
    rw [interior_Ioi, mem_Ioi] at hz
    exact deriv_logRatio_neg hz

/-! ### Non-tautology and domain-sharpness witnesses -/

/-- Non-tautology evaluation witness: `1 < logRatio 1`. -/
theorem logRatio_one_gt_one : 1 < logRatio 1 :=
  one_lt_logRatio zero_lt_one

/-- Non-tautology evaluation witness: `0 < logRatioWeight 1`. -/
theorem logRatioWeight_one_pos : 0 < logRatioWeight 1 :=
  logRatioWeight_pos zero_lt_one

/-- Domain-sharpness witness: at `z = -1 / 2`, `1 + 2 * z = 0`, so `logRatioWeight (-1 / 2) = 0`,
showing that `0 < logRatioWeight z` fails outside `(0, ∞)`. -/
theorem logRatioWeight_neg_one_half_eq_zero : logRatioWeight (-1 / 2) = 0 := by
  rw [logRatioWeight_def]
  norm_num

end Real
