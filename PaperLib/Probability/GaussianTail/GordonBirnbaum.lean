module

public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gordon–Birnbaum and Rational-Exponential Gaussian Tail Lower Bounds

This module extends `PaperLib.Probability.GaussianTail.MillsRatio` with explicit
rational-exponential lower bounds for the standard Gaussian upper tail
$Q(x) = 1 - \Phi(x)$ and Mills' ratio $R(x) = Q(x) / \phi(x)$:

1. **Gordon–Birnbaum tail lower bound**: $\frac{x}{x^2 + 1}\,\phi(x) < Q(x)$ on $\mathbb{R}$.
2. **Rational and normalized Mills-ratio lower bounds for $x \ge 2$**:
   $\sqrt{2\pi} / (4x) < 3 / (4x) < R(x)$.
3. **Rational-exponential Gaussian tail lower bound for $x \ge 2$ and threshold sharpness**:
   $1 / (4x e^{x^2 / 2}) < Q(x) = 1 - \Phi(x)$ for all $x \ge 2$, together with an active witness
   at $x = 2$ and a strict reversal at $x = 1 / 10 > 0$ showing that the threshold $x \ge 2$
   cannot be relaxed to $x > 0$.

## Main declarations

- `ProbabilityTheory.div_add_one_mul_gaussianPDFReal_lt_gaussianQ`,
  `ProbabilityTheory.three_div_four_mul_lt_millsRatio`,
  `ProbabilityTheory.sqrt_two_pi_div_four_mul_lt_millsRatio`,
  `ProbabilityTheory.one_div_four_mul_exp_lt_gaussianQ`,
  `ProbabilityTheory.one_div_four_mul_exp_le_gaussianQ`,
  `ProbabilityTheory.one_div_four_mul_exp_lt_one_sub_cdf_gaussianReal`,
  `ProbabilityTheory.one_div_four_mul_exp_le_one_sub_cdf_gaussianReal`,
  `ProbabilityTheory.one_div_eight_mul_exp_two_lt_gaussianQ_two`,
  `ProbabilityTheory.gaussianQ_one_tenth_lt_one_div_four_mul_exp`,
  `ProbabilityTheory.not_one_div_four_mul_exp_le_gaussianQ_one_tenth`: Gordon–Birnbaum tail lower
  bound, rational-exponential lower bounds for $x \ge 2$, active witness at $x = 2$, and
  threshold-sharpness counterexample at $x = 1 / 10 > 0$.

## References

* Christoph Aistleitner, Lorenz Frühwirth, Joscha Prochno, *Diophantine conditions in the law of
  the iterated logarithm for lacunary systems*, arXiv:2310.20257 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Gordon–Birnbaum rational lower bound for the Gaussian tail**: for every $x \in \mathbb{R}$,
$\frac{x}{x^2 + 1}\,\phi(x) < Q(x)$ (strictly positive on $(0, \infty)$). -/
theorem div_add_one_mul_gaussianPDFReal_lt_gaussianQ (x : ℝ) :
    x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x < gaussianQ x := by
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  exact mul_lt_mul_of_pos_right (div_add_one_lt_millsRatio x)
    (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- **Rational lower bound $3 / (4x) < R(x)$ for Mills' ratio**: for every $x \ge 2$,
$3 / (4x) < R(x)$. -/
theorem three_div_four_mul_lt_millsRatio {x : ℝ} (hx : 2 ≤ x) :
    3 / (4 * x) < millsRatio x := by
  have hx_pos : 0 < x := by linarith
  have hrat : 3 / (4 * x) ≤ x / (x ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x - 2)]
  exact hrat.trans_lt (div_add_one_lt_millsRatio x)

/-- **Normalized Mills' ratio lower bound**: for every $x \ge 2$,
$\sqrt{2\pi} / (4x) < R(x)$. -/
theorem sqrt_two_pi_div_four_mul_lt_millsRatio {x : ℝ} (hx : 2 ≤ x) :
    Real.sqrt (2 * Real.pi) / (4 * x) < millsRatio x := by
  have h4x : 0 < 4 * x := by linarith
  have hsp : Real.sqrt (2 * Real.pi) < 3 := Real.sqrt_two_pi_lt.trans (by norm_num)
  exact (div_lt_div_of_pos_right hsp h4x).trans (three_div_four_mul_lt_millsRatio hx)

/-- **Strict rational-exponential lower bound for the Gaussian tail**: for every $x \ge 2$,
$1 / (4x e^{x^2 / 2}) < Q(x)$. -/
theorem one_div_four_mul_exp_lt_gaussianQ {x : ℝ} (hx : 2 ≤ x) :
    1 / (4 * x * Real.exp (x ^ 2 / 2)) < gaussianQ x := by
  have hx_pos : 0 < x := by linarith
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hexp_cancel : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hident :
      1 / (4 * x * Real.exp (x ^ 2 / 2)) =
        Real.sqrt (2 * Real.pi) / (4 * x) * gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    field_simp [hx_pos.ne', hsp_pos.ne', hexp_pos.ne']
    exact hexp_cancel.symm
  rw [hident, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  exact mul_lt_mul_of_pos_right (sqrt_two_pi_div_four_mul_lt_millsRatio hx)
    (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- **Rational-exponential lower bound for the Gaussian tail**: for every $x \ge 2$,
$1 / (4x e^{x^2 / 2}) \le Q(x)$. -/
theorem one_div_four_mul_exp_le_gaussianQ {x : ℝ} (hx : 2 ≤ x) :
    1 / (4 * x * Real.exp (x ^ 2 / 2)) ≤ gaussianQ x :=
  (one_div_four_mul_exp_lt_gaussianQ hx).le

/-- **Strict rational-exponential lower bound for $1 - \Phi(x)$**: for every $x \ge 2$,
$1 / (4x e^{x^2 / 2}) < 1 - \Phi(x)$, where $\Phi$ is the cumulative distribution function
of the standard Gaussian law `gaussianReal 0 1`. -/
theorem one_div_four_mul_exp_lt_one_sub_cdf_gaussianReal {x : ℝ} (hx : 2 ≤ x) :
    1 / (4 * x * Real.exp (x ^ 2 / 2)) < 1 - cdf (gaussianReal 0 1) x := by
  rw [← gaussianQ_eq_one_sub_cdf]
  exact one_div_four_mul_exp_lt_gaussianQ hx

/-- **Rational-exponential lower bound for $1 - \Phi(x)$**: for every $x \ge 2$,
$1 / (4x e^{x^2 / 2}) \le 1 - \Phi(x)$, where $\Phi$ is the cumulative distribution function of the
standard Gaussian law `gaussianReal 0 1`. -/
theorem one_div_four_mul_exp_le_one_sub_cdf_gaussianReal {x : ℝ} (hx : 2 ≤ x) :
    1 / (4 * x * Real.exp (x ^ 2 / 2)) ≤ 1 - cdf (gaussianReal 0 1) x :=
  (one_div_four_mul_exp_lt_one_sub_cdf_gaussianReal hx).le

/-- Active witness at the threshold $x = 2$: $1 / (8 e^2) < Q(2)$. -/
theorem one_div_eight_mul_exp_two_lt_gaussianQ_two :
    1 / (8 * Real.exp 2) < gaussianQ 2 := by
  simpa [(by norm_num : (4 : ℝ) * 2 = 8), (by norm_num : (2 : ℝ) ^ 2 / 2 = 2)] using
    one_div_four_mul_exp_lt_gaussianQ (le_refl (2 : ℝ))

/-- Strict reversal of the rational-exponential lower bound on $(0, 2)$ at $x = 1 / 10 > 0$:
$Q(1 / 10) < 1 / \bigl(4 \cdot (1 / 10) \cdot e^{(1 / 10)^2 / 2}\bigr)$. -/
theorem gaussianQ_one_tenth_lt_one_div_four_mul_exp :
    gaussianQ (1 / 10) < 1 / (4 * (1 / 10) * Real.exp ((1 / 10 : ℝ) ^ 2 / 2)) := by
  have hq_lt_one : gaussianQ (1 / 10) < 1 := gaussianQ_lt_one (1 / 10)
  have hexp_lt : Real.exp ((1 / 10 : ℝ) ^ 2 / 2) < 2 := by
    have hle := Real.exp_bound (x := (1 / 10 : ℝ) ^ 2 / 2) (by norm_num) (n := 1) one_pos
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.succ_eq_add_one] at hle
    have hub := (abs_le.mp hle).2
    norm_num at hub
    linarith
  have hden_pos : 0 < 4 * (1 / 10 : ℝ) * Real.exp ((1 / 10 : ℝ) ^ 2 / 2) := by positivity
  have hden_lt_one : 4 * (1 / 10 : ℝ) * Real.exp ((1 / 10 : ℝ) ^ 2 / 2) < 1 := by linarith
  have hone_lt_rhs : 1 < 1 / (4 * (1 / 10 : ℝ) * Real.exp ((1 / 10 : ℝ) ^ 2 / 2)) :=
    (one_lt_div hden_pos).mpr hden_lt_one
  exact hq_lt_one.trans hone_lt_rhs

/-- Threshold sharpness on $(0, \infty)$: at $x = 1 / 10 > 0$, the lower bound
$1 / (4x e^{x^2 / 2}) \le Q(x)$ fails, showing that $2 \le x$ cannot be relaxed to $0 < x$. -/
theorem not_one_div_four_mul_exp_le_gaussianQ_one_tenth :
    ¬ 1 / (4 * (1 / 10) * Real.exp ((1 / 10 : ℝ) ^ 2 / 2)) ≤ gaussianQ (1 / 10) :=
  not_le.mpr gaussianQ_one_tenth_lt_one_div_four_mul_exp

end ProbabilityTheory
