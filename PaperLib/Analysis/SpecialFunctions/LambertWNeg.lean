module

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

/-!
# Lower Real Branch of the Lambert $W$ Function

This module exposes the lower real branch `Real.LambertWNeg.lambertWNeg` ($W_{-1}$) of the
Lambert $W$ function as an alias of `Real.lambertWNeg`, the inverse of $w \mapsto w e^w$ on
$(-\infty, -1]$ onto $[-e^{-1}, 0)$, and provides its characterizing functional equations, special
values, branch separation from the principal branch `Real.lambertW` ($W_0$), strict antitonicity,
order equivalences, continuity, divergence to $-\infty$ as $x \to 0^-$, strict differentiability
and derivative formula on $(-e^{-1}, 0)$, logarithmic identity, explicit two-sided bounds, and the
Corless--Gonnet--Hare--Jeffrey--Knuth two-term asymptotic expansion as $z \to 0^-$.

## Main declarations

* `Real.LambertWNeg.lambertWNeg`, `Real.LambertWNeg.lambertWNeg_def`: lower real branch $W_{-1}$
  defined as `Real.lambertWNeg`.
* `Real.LambertWNeg.lambertWNeg_le_neg_one`, `Real.LambertWNeg.lambertWNeg_mul_exp`,
  `Real.LambertWNeg.exp_lambertWNeg`, `Real.LambertWNeg.lambertWNeg_mul_exp_self`,
  `Real.LambertWNeg.lambertWNeg_eq_iff`: branch range, left and right inverse laws, exponential
  form, and uniqueness.
* `Real.LambertWNeg.lambertWNeg_neg_exp_neg_one`,
  `Real.LambertWNeg.lambertWNeg_neg_two_mul_exp_neg_two`,
  `Real.LambertWNeg.lambertWNeg_lt_neg_one`,
  `Real.LambertWNeg.lambertWNeg_ne_lambertW_of_mem_Ioo`: special values, interior range bound, and
  branch separation from $W_0$ on $(-e^{-1}, 0)$.
* `Real.LambertWNeg.lambertWNeg_strictAntiOn`, `Real.LambertWNeg.lambertWNeg_antiOn`,
  `Real.LambertWNeg.lambertWNeg_le_iff`, `Real.LambertWNeg.le_lambertWNeg_iff`,
  `Real.LambertWNeg.continuousOn_lambertWNeg`, `Real.LambertWNeg.continuousAt_lambertWNeg`,
  `Real.LambertWNeg.tendsto_lambertWNeg_nhdsLT_zero`: strict antitonicity, order equivalences,
  continuity, and divergence to $-\infty$ as $x \to 0^-$.
* `Real.LambertWNeg.hasStrictDerivAt_lambertWNeg`, `Real.LambertWNeg.hasDerivAt_lambertWNeg`,
  `Real.LambertWNeg.differentiableOn_lambertWNeg`, `Real.LambertWNeg.deriv_lambertWNeg`:
  differentiability and derivative formula on $(-e^{-1}, 0)$.
* `Real.LambertWNeg.lambertWNeg_add_log_neg`,
  `Real.LambertWNeg.lambertWNeg_lt_log_neg_sub_log_neg_log`,
  `Real.LambertWNeg.log_neg_sub_log_neg_log_sub_le_lambertWNeg`,
  `Real.LambertWNeg.isBigO_lambertWNeg_sub_log_add_log_log`,
  `Real.LambertWNeg.tendsto_lambertWNeg_sub_log_add_log_log`: logarithmic identity, explicit
  two-sided bounds, and two-term asymptotic expansion as $z \to 0^-$.

## References

* Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, *Asymptotic behavior of the number of
  distinct values in a sample from the geometric stick-breaking process*, arXiv:2101.07607
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Real Set
open scoped Asymptotics Topology

namespace Real
namespace LambertWNeg

/-! ### Definition, inverse laws, and special values -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, factored onto the
canonical lower branch `Real.lambertWNeg`. -/
@[expose] def lambertWNeg (x : ℝ) : ℝ :=
  Real.lambertWNeg x

/-- Definitional unfolding of `Real.LambertWNeg.lambertWNeg`. -/
theorem lambertWNeg_def (x : ℝ) :
    lambertWNeg x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x :=
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWNeg_le_neg_one {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWNeg x ≤ -1 :=
  Real.lambertWNeg_le_neg_one hx.1 hx.2

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWNeg_mul_exp {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWNeg x * exp (lambertWNeg x) = x :=
  Real.lambertWNeg_mul_exp hx.1 hx.2

/-- Exponential representation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWNeg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    exp (lambertWNeg x) = x / lambertWNeg x :=
  Real.exp_lambertWNeg hx.1 hx.2

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWNeg_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWNeg (w * exp w) = w :=
  Real.lambertWNeg_mul_exp_self hw

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWNeg_eq_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWNeg x = w ↔ w * exp w = x :=
  Real.lambertWNeg_eq_iff hx.1 hx.2 hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWNeg_neg_exp_neg_one : lambertWNeg (-exp (-1)) = -1 :=
  Real.lambertWNeg_neg_exp_neg_one

/-- Concrete evaluation of the lower Lambert $W$ branch: $W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWNeg_neg_two_mul_exp_neg_two : lambertWNeg (-2 * exp (-2)) = -2 :=
  Real.lambertWNeg_neg_two_mul_exp_neg_two

/-! ### Monotonicity, order equivalences, continuity, and divergence -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_strictAntiOn : StrictAntiOn lambertWNeg (Ico (-exp (-1)) 0) :=
  Real.lambertWNeg_strictAntiOn

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_antiOn : AntitoneOn lambertWNeg (Ico (-exp (-1)) 0) :=
  Real.lambertWNeg_antiOn

/-- On the open interval $(-e^{-1}, 0)$, the lower Lambert $W$ branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWNeg_lt_neg_one {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) : lambertWNeg x < -1 :=
  Real.lambertWNeg_lt_neg_one hx.1 hx.2

/-- Branch separation on $(-e^{-1}, 0)$: the lower branch $W_{-1}(z)$ is strictly separated from
the principal branch $W_0(z)$, since $W_{-1}(z) < -1 < W_0(z)$. -/
theorem lambertWNeg_ne_lambertW_of_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (-exp (-1)) 0) :
    lambertWNeg z ≠ lambertW z :=
  (Real.lambertWNeg_lt_lambertW hz.1 hz.2).ne

/-- Order characterization of the lower Lambert $W$ branch: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) \le w$ if and only if $w e^w \le x$. -/
theorem lambertWNeg_le_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWNeg x ≤ w ↔ w * exp w ≤ x :=
  Real.lambertWNeg_le_iff hx.1 hx.2 hw

/-- Dual order characterization of the lower Lambert $W$ branch: for $x \in [-e^{-1}, 0)$ and
$w \le -1$, $w \le W_{-1}(x)$ if and only if $x \le w e^w$. -/
theorem le_lambertWNeg_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w ≤ lambertWNeg x ↔ x ≤ w * exp w :=
  Real.le_lambertWNeg_iff hx.1 hx.2 hw

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWNeg : ContinuousOn lambertWNeg (Ico (-exp (-1)) 0) :=
  Real.continuousOn_lambertWNeg

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ContinuousAt lambertWNeg x :=
  Real.continuousAt_lambertWNeg hx.1 hx.2

/-- Divergence at zero from the left: $W_{-1}(x) \to -\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWNeg_nhdsLT_zero : Tendsto lambertWNeg (𝓝[<] (0 : ℝ)) atBot :=
  Real.tendsto_lambertWNeg_nhdsLT_zero

/-! ### Differentiability and derivative formula -/

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasStrictDerivAt_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasStrictDerivAt lambertWNeg (lambertWNeg x / (x * (1 + lambertWNeg x))) x :=
  Real.hasStrictDerivAt_lambertWNeg_div hx.1 hx.2

/-- Differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWNeg (lambertWNeg x / (x * (1 + lambertWNeg x))) x :=
  Real.hasDerivAt_lambertWNeg_div hx.1 hx.2

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWNeg : DifferentiableOn ℝ lambertWNeg (Ioo (-exp (-1)) 0) :=
  Real.differentiableOn_lambertWNeg

/-- Derivative formula for the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem deriv_lambertWNeg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWNeg x = lambertWNeg x / (x * (1 + lambertWNeg x)) :=
  Real.deriv_lambertWNeg_eq_div hx.1 hx.2

/-! ### Logarithmic identity, explicit two-sided bounds, and asymptotics as `z → 0⁻` -/

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $z \in (-e^{-1}, 0)$,
$W_{-1}(z) + \ln(-W_{-1}(z)) = \ln(-z)$. -/
theorem lambertWNeg_add_log_neg {z : ℝ} (hz : z ∈ Ioo (-exp (-1)) 0) :
    lambertWNeg z + log (-lambertWNeg z) = log (-z) :=
  Real.lambertWNeg_add_log_neg_eq_log hz.1.le hz.2

/-- Strict upper bound for the lower Lambert $W$ branch: for every $z \in (-e^{-1}, 0)$,
$W_{-1}(z) < \ln(-z) - \ln(-\ln(-z))$. -/
theorem lambertWNeg_lt_log_neg_sub_log_neg_log {z : ℝ} (hz : z ∈ Ioo (-exp (-1)) 0) :
    lambertWNeg z < log (-z) - log (-log (-z)) :=
  Real.lambertWNeg_lt_log_neg_sub_log_neg_log hz.1 hz.2

/-- Explicit lower bound for the lower Lambert $W$ branch: for every $z \in (-e^{-2}, 0)$,
$\ln(-z) - \ln(-\ln(-z)) - 2 \ln(-\ln(-z)) / (-\ln(-z)) \le W_{-1}(z)$. -/
theorem log_neg_sub_log_neg_log_sub_le_lambertWNeg {z : ℝ} (hz : z ∈ Ioo (-exp (-2)) 0) :
    log (-z) - log (-log (-z)) - 2 * log (-log (-z)) / (-log (-z)) ≤ lambertWNeg z :=
  Real.log_neg_sub_log_neg_log_sub_le_lambertWNeg hz.1 hz.2

/-- Two-term asymptotic error estimate of Corless--Gonnet--Hare--Jeffrey--Knuth as $z \to 0^-$:
$W_{-1}(z) - (\ln(-z) - \ln(-\ln(-z))) = O(\ln(-\ln(-z)) / \ln(-z))$. -/
theorem isBigO_lambertWNeg_sub_log_add_log_log :
    (fun z : ℝ ↦ lambertWNeg z - (log (-z) - log (-log (-z)))) =O[𝓝[<] (0 : ℝ)]
      (fun z : ℝ ↦ log (-log (-z)) / log (-z)) :=
  Real.isBigO_lambertWNeg_sub_log_add_log_log

/-- Two-term asymptotic expansion as $z \to 0^-$:
$W_{-1}(z) - (\ln(-z) - \ln(-\ln(-z))) \to 0$ as $z \to 0^-$. -/
theorem tendsto_lambertWNeg_sub_log_add_log_log :
    Tendsto (fun z : ℝ ↦ lambertWNeg z - (log (-z) - log (-log (-z)))) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
  Real.tendsto_lambertWNeg_sub_log_add_log_log

end LambertWNeg
end Real
