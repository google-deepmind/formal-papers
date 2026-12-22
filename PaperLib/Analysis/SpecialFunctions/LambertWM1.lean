module

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

/-!
# Lower Real Branch of the Lambert $W$ Function

This module exposes the lower real branch `Real.lambertWM1` ($W_{-1}$) of the Lambert $W$ function
as an alias of `Real.lambertWNeg`, the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto
$[-e^{-1}, 0)$, and provides its characterizing functional equations, special values, strict sign
and branch bounds, strict antitonicity, order equivalences, continuity, divergence to $-\infty$ at
$0^-$, strict differentiability and derivative formulas on $(-e^{-1}, 0)$, exponential and
logarithmic identities, logarithmic upper bounds, closed-form lower-branch solutions of
$a x + b \ln x = c$, first- and two-term asymptotic expansions as $x \to 0^-$, and strict branch
separation from the principal branch `Real.lambertW` ($W_0$).

## Main declarations

* `Real.lambertWM1`, `Real.lambertWM1_def`: lower real branch $W_{-1}$ defined as
  `Real.lambertWNeg`.
* `Real.lambertWM1_le_neg_one`, `Real.lambertWM1_mul_exp`, `Real.lambertWM1_mul_exp_self`,
  `Real.lambertWM1_eq_iff`: branch range, right and left inverse laws, and uniqueness.
* `Real.lambertWM1_neg_exp_neg_one`, `Real.lambertWM1_neg_exp_neg_one_eq_lambertW`,
  `Real.lambertWM1_neg_two_mul_exp_neg_two`, `Real.lambertWM1_lt_neg_one`,
  `Real.one_add_lambertWM1_neg`, `Real.one_add_lambertWM1_ne_zero`, `Real.lambertWM1_neg`,
  `Real.lambertWM1_ne_zero`: special values and strict sign/branch bounds.
* `Real.strictAntiOn_lambertWM1`, `Real.antitoneOn_lambertWM1`, `Real.lambertWM1_le_iff`,
  `Real.le_lambertWM1_iff`, `Real.lambertWM1_lt_iff`, `Real.lt_lambertWM1_iff`,
  `Real.continuousOn_lambertWM1`, `Real.continuousAt_lambertWM1`,
  `Real.tendsto_lambertWM1_nhdsWithin_zero`: strict antitonicity, order equivalences, continuity,
  and divergence to $-\infty$ as $x \to 0^-$.
* `Real.hasStrictDerivAt_lambertWM1`, `Real.hasStrictDerivAt_lambertWM1_exp`,
  `Real.hasDerivAt_lambertWM1`, `Real.differentiableAt_lambertWM1`,
  `Real.differentiableOn_lambertWM1`, `Real.deriv_lambertWM1`,
  `Real.deriv_lambertWM1_eq_exp_div`, `Real.deriv_lambertWM1_neg`: strict differentiability,
  derivative formulas, and derivative negativity on $(-e^{-1}, 0)$.
* `Real.exp_lambertWM1`, `Real.lambertWM1_add_log_neg_eq_log_neg`,
  `Real.lambertWM1_le_log_neg_sub_log_neg_log_neg`, `Real.lambertWM1_le_log_neg`,
  `Real.lambertWM1_lt_log_neg`, `Real.lambertWM1_exp_mul_eq_iff`,
  `Real.eq_lambertWM1_of_add_log`: exponential/logarithmic identities, logarithmic upper bounds,
  and lower-branch log-linear root characterizations.
* `Real.tendsto_lambertWM1_div_log_neg`,
  `Real.tendsto_lambertWM1_sub_log_neg_add_log_neg_log_neg`, `Real.lambertWM1_lt_lambertW`,
  `Real.lambertWM1_neg_two_mul_exp_neg_two_lt_lambertW`: first- and two-term asymptotics at $0^-$
  and strict branch separation from `Real.lambertW`.

## References

* Steven R. Pauly, *Loss Functions for Inventory Control*, arXiv:2502.05212 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definition, inverse laws, special values, and sign bounds -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, factored onto the
canonical lower branch `Real.lambertWNeg`. -/
@[expose] def lambertWM1 (x : ℝ) : ℝ :=
  lambertWNeg x

/-- Definitional unfolding of `Real.lambertWM1`. -/
theorem lambertWM1_def (x : ℝ) :
    lambertWM1 x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x :=
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWM1_le_neg_one {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≤ -1 :=
  lambertWNeg_le_neg_one hx hx0

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWM1_mul_exp {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x * exp (lambertWM1 x) = x :=
  lambertWNeg_mul_exp hx hx0

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWM1_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWM1 (w * exp w) = w :=
  lambertWNeg_mul_exp_self hw

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWM1_eq_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    lambertWM1 x = w ↔ w * exp w = x :=
  lambertWNeg_eq_iff hx hx0 hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWM1_neg_exp_neg_one : lambertWM1 (-exp (-1)) = -1 :=
  lambertWNeg_neg_exp_neg_one

/-- Coincidence of the lower and principal branches at the branch point $-e^{-1}$:
$W_{-1}(-e^{-1}) = W_0(-e^{-1})$. -/
theorem lambertWM1_neg_exp_neg_one_eq_lambertW :
    lambertWM1 (-exp (-1)) = lambertW (-exp (-1)) := by
  rw [lambertWM1_neg_exp_neg_one, lambertW_neg_exp_neg_one]

/-- Benchmark value of the lower Lambert $W$ branch at $-2 e^{-2}$: $W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWM1_neg_two_mul_exp_neg_two : lambertWM1 (-2 * exp (-2)) = -2 :=
  lambertWNeg_neg_two_mul_exp_neg_two

/-- For every $x \in (-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWM1_lt_neg_one {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    lambertWM1 x < -1 :=
  lambertWNeg_lt_neg_one hx hx0

/-- For every $x \in (-e^{-1}, 0)$, $1 + W_{-1}(x) < 0$. -/
theorem one_add_lambertWM1_neg {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    1 + lambertWM1 x < 0 :=
  lambertWNeg_add_one_lt_zero hx hx0

/-- For every $x \in (-e^{-1}, 0)$, $1 + W_{-1}(x) \ne 0$. -/
theorem one_add_lambertWM1_ne_zero {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    1 + lambertWM1 x ≠ 0 :=
  lambertWNeg_add_one_ne_zero hx hx0

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) < 0$. -/
theorem lambertWM1_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x < 0 :=
  lambertWNeg_neg hx hx0

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) \ne 0$. -/
theorem lambertWM1_ne_zero {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≠ 0 :=
  lambertWNeg_ne_zero hx hx0

/-! ### Strict antitonicity, order equivalences, continuity, and limit at `0⁻` -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem strictAntiOn_lambertWM1 : StrictAntiOn lambertWM1 (Ico (-exp (-1)) 0) :=
  lambertWNeg_strictAntiOn

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem antitoneOn_lambertWM1 : AntitoneOn lambertWM1 (Ico (-exp (-1)) 0) :=
  lambertWNeg_antiOn

/-- Order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) \le w$ if and only if $w e^w \le x$. -/
theorem lambertWM1_le_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    lambertWM1 x ≤ w ↔ w * exp w ≤ x :=
  lambertWNeg_le_iff hx hx0 hw

/-- Order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$w \le W_{-1}(x)$ if and only if $x \le w e^w$. -/
theorem le_lambertWM1_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    w ≤ lambertWM1 x ↔ x ≤ w * exp w :=
  le_lambertWNeg_iff hx hx0 hw

/-- Strict order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) < w$ if and only if $w e^w < x$. -/
theorem lambertWM1_lt_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    lambertWM1 x < w ↔ w * exp w < x :=
  lambertWNeg_lt_iff hx hx0 hw

/-- Strict order characterization on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$w < W_{-1}(x)$ if and only if $x < w e^w$. -/
theorem lt_lambertWM1_iff {x w : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) (hw : w ≤ -1) :
    w < lambertWM1 x ↔ x < w * exp w :=
  lt_lambertWNeg_iff hx hx0 hw

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWM1 : ContinuousOn lambertWM1 (Ico (-exp (-1)) 0) :=
  continuousOn_lambertWNeg

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    ContinuousAt lambertWM1 x :=
  continuousAt_lambertWNeg hx hx0

/-- The lower Lambert $W$ branch diverges to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWM1_nhdsWithin_zero : Tendsto lambertWM1 (𝓝[<] 0) atBot :=
  tendsto_lambertWNeg_nhdsLT_zero

/-! ### Strict differentiability and derivative formulas on `(-exp (-1), 0)` -/

/-- Strict differentiability of the lower Lambert $W$ branch in exponential form on
$(-e^{-1}, 0)$: $W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWM1_exp {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    HasStrictDerivAt lambertWM1 (exp (-lambertWM1 x) / (1 + lambertWM1 x)) x :=
  hasStrictDerivAt_lambertWNeg_exp hx hx0

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasStrictDerivAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    HasStrictDerivAt lambertWM1 (lambertWM1 x / (x * (1 + lambertWM1 x))) x :=
  hasStrictDerivAt_lambertWNeg_div hx hx0

/-- Differentiability of the lower Lambert $W$ branch at $x \in (-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    HasDerivAt lambertWM1 (lambertWM1 x / (x * (1 + lambertWM1 x))) x :=
  hasDerivAt_lambertWNeg_div hx hx0

/-- The lower Lambert $W$ branch is differentiable at every $x \in (-e^{-1}, 0)$. -/
theorem differentiableAt_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    DifferentiableAt ℝ lambertWM1 x :=
  (hasDerivAt_lambertWM1 hx hx0).differentiableAt

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWM1 : DifferentiableOn ℝ lambertWM1 (Ioo (-exp (-1)) 0) :=
  differentiableOn_lambertWNeg

/-- Derivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem deriv_lambertWM1 {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    deriv lambertWM1 x = lambertWM1 x / (x * (1 + lambertWM1 x)) :=
  deriv_lambertWNeg_eq_div hx hx0

/-- Exponential formula for the derivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem deriv_lambertWM1_eq_exp_div {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    deriv lambertWM1 x = exp (-lambertWM1 x) / (1 + lambertWM1 x) :=
  deriv_lambertWNeg_eq_exp_div hx hx0

/-- The derivative of the lower Lambert $W$ branch is strictly negative on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWM1_neg {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    deriv lambertWM1 x < 0 :=
  deriv_lambertWNeg_neg hx hx0

/-! ### Exponential/logarithmic identities, bounds, and log-linear roots -/

/-- Exponential identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWM1 {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    exp (lambertWM1 x) = x / lambertWM1 x :=
  exp_lambertWNeg hx hx0

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) + \ln(-W_{-1}(x)) = \ln(-x)$. -/
theorem lambertWM1_add_log_neg_eq_log_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x + log (-lambertWM1 x) = log (-x) :=
  lambertWNeg_add_log_neg_eq_log hx hx0

/-- Two-term logarithmic upper bound for $x \in [-e^{-1}, 0)$:
$W_{-1}(x) \le \ln(-x) - \ln(-\ln(-x))$. -/
theorem lambertWM1_le_log_neg_sub_log_neg_log_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≤ log (-x) - log (-log (-x)) :=
  lambertWNeg_le_log_neg_sub_log_neg_log hx hx0

/-- Elementary logarithmic upper bound $W_{-1}(x) \le \ln(-x)$ for all $x \in [-e^{-1}, 0)$. -/
theorem lambertWM1_le_log_neg {x : ℝ} (hx : -exp (-1) ≤ x) (hx0 : x < 0) :
    lambertWM1 x ≤ log (-x) :=
  lambertWNeg_le_log_neg hx hx0

/-- Strict logarithmic upper bound $W_{-1}(x) < \ln(-x)$ for all $x \in (-e^{-1}, 0)$. -/
theorem lambertWM1_lt_log_neg {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    lambertWM1 x < log (-x) :=
  lambertWNeg_lt_log_neg hx hx0

/-- Exact characterization of lower-branch roots of $a x + b \ln x = c$ ($a < 0 < b$) on
$[-b / a, \infty)$: when $(a / b) e^{c / b} \ge -e^{-1}$,
$a x + b \ln x = c \iff x = \frac{b}{a} W_{-1}(\frac{a}{b} e^{c / b})$. -/
theorem lambertWM1_exp_mul_eq_iff {a b c x : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : -exp (-1) ≤ (a / b) * exp (c / b)) (hx : -b / a ≤ x) :
    a * x + b * log x = c ↔ x = (b / a) * lambertWM1 ((a / b) * exp (c / b)) :=
  lambertWNeg_exp_mul_eq_iff ha hb hc hx

/-- Forward direction of `Real.lambertWM1_exp_mul_eq_iff`: any root $x \ge -b / a$ of
$a x + b \ln x = c$ ($a < 0 < b$) satisfies $x = \frac{b}{a} W_{-1}(\frac{a}{b} e^{c / b})$. -/
theorem eq_lambertWM1_of_add_log {a b c x : ℝ} (ha : a < 0) (hb : 0 < b) (hx : -b / a ≤ x)
    (h : a * x + b * log x = c) :
    x = (b / a) * lambertWM1 ((a / b) * exp (c / b)) :=
  eq_lambertWNeg_of_add_log ha hb hx h

/-! ### Asymptotics near `0⁻` and strict branch separation from `Real.lambertW` -/

/-- First-order asymptotic as $x \to 0^-$: $W_{-1}(x) / \ln(-x) \to 1$. -/
theorem tendsto_lambertWM1_div_log_neg :
    Tendsto (fun x : ℝ ↦ lambertWM1 x / log (-x)) (𝓝[<] 0) (𝓝 1) :=
  tendsto_lambertWNeg_div_log_neg_nhdsLT_zero

/-- Two-term asymptotic expansion as $x \to 0^-$:
$W_{-1}(x) - (\ln(-x) - \ln(-\ln(-x))) \to 0$. -/
theorem tendsto_lambertWM1_sub_log_neg_add_log_neg_log_neg :
    Tendsto (fun x : ℝ ↦ lambertWM1 x - (log (-x) - log (-log (-x)))) (𝓝[<] 0) (𝓝 0) :=
  tendsto_lambertWNeg_sub_log_add_log_log

/-- Strict branch separation on $(-e^{-1}, 0)$: $W_{-1}(x) < W_0(x)$ for every
$x \in (-e^{-1}, 0)$. -/
theorem lambertWM1_lt_lambertW {x : ℝ} (hx : -exp (-1) < x) (hx0 : x < 0) :
    lambertWM1 x < lambertW x :=
  lambertWNeg_lt_lambertW hx hx0

/-- Concrete branch-separation benchmark at $x = -2 e^{-2} \in (-e^{-1}, 0)$:
$W_{-1}(-2 e^{-2}) < W_0(-2 e^{-2})$. -/
theorem lambertWM1_neg_two_mul_exp_neg_two_lt_lambertW :
    lambertWM1 (-2 * exp (-2)) < lambertW (-2 * exp (-2)) := by
  have hgt : -exp (-1) < -2 * exp (-2) := by
    have h2 : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp one_ne_zero]
    have hexp : exp (-1) = exp 1 * exp (-2) := by rw [← exp_add]; ring_nf
    rw [hexp]
    nlinarith [exp_pos (-2)]
  exact lambertWM1_lt_lambertW hgt (mul_neg_of_neg_of_pos (by norm_num) (exp_pos (-2)))

end Real

end
