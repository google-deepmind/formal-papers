module

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

/-!
# Lower Real Branch of the Lambert $W$ Function

This module exposes the lower real branch `Real.lambertWLower` ($W_{-1}$) of the Lambert $W$
function as an alias of `Real.lambertWNeg`, the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$
onto $[-e^{-1}, 0)$, and provides its characterizing functional equations, branch-point evaluation
$W_{-1}(-e^{-1}) = -1$, strict antitonicity and order equivalences, continuity on $[-e^{-1}, 0)$,
blow-up to $-\infty$ and two-term asymptotic expansion as $x \to 0^-$, strict differentiability and
derivative formulas on $(-e^{-1}, 0)$, exponential and logarithmic identities with sharp
linear-in-$\ln(-x)$ bounds, log-exponential root characterizations for quantile inversion on
$[1, \infty) \times (0, e^{-1}]$, and strict branch separation $W_{-1}(x) < -1 < W_0(x)$ on
$(-e^{-1}, 0)$.

## Main declarations

* `Real.lambertWLower`, `Real.lambertWLower_def`: lower branch $W_{-1}$ defined as
  `Real.lambertWNeg`.
* `Real.lambertWLower_le_neg_one`, `Real.lambertWLower_mul_exp`,
  `Real.lambertWLower_mul_exp_self`, `Real.lambertWLower_eq_iff`,
  `Real.lambertWLower_neg_exp_neg_one`: branch range, left and right inverse laws, uniqueness,
  and branch-point evaluation $W_{-1}(-e^{-1}) = -1$.
* `Real.lambertWLower_strictAntiOn`, `Real.lambertWLower_antiOn`, `Real.lambertWLower_lt_neg_one`,
  `Real.lambertWLower_le_iff`, `Real.le_lambertWLower_iff`, `Real.lambertWLower_lt_iff`,
  `Real.lt_lambertWLower_iff`: strict antitonicity and order characterizations.
* `Real.continuousOn_lambertWLower`, `Real.continuousAt_lambertWLower`,
  `Real.tendsto_lambertWLower_nhdsLT_zero`, `Real.tendsto_lambertWLower_div_log_neg_nhdsLT_zero`,
  `Real.tendsto_lambertWLower_sub_log_neg_add_log_nhdsLT_zero`: continuity on $[-e^{-1}, 0)$,
  divergence to $-\infty$, and first- and two-term asymptotics as $x \to 0^-$.
* `Real.hasStrictDerivAt_lambertWLower`, `Real.hasDerivAt_lambertWLower`,
  `Real.hasDerivAt_lambertWLower_of_ne_zero`, `Real.differentiableOn_lambertWLower`,
  `Real.deriv_lambertWLower`, `Real.deriv_lambertWLower_neg`: differentiability and derivative
  formulas on $(-e^{-1}, 0)$.
* `Real.exp_lambertWLower`, `Real.lambertWLower_add_log_neg_eq_log`,
  `Real.lambertWLower_le_log_neg`, `Real.lambertWLower_ge_mul_log_neg`,
  `Real.two_mul_log_neg_le_lambertWLower`: exponential/logarithmic identities and two-sided
  logarithmic enclosures on $[-e^{-1}, 0)$.
* `Real.neg_mul_exp_neg_eq_iff`, `Real.neg_mul_exp_neg_lt_iff`,
  `Real.neg_mul_exp_neg_le_iff`, `Real.lt_neg_mul_exp_neg_iff`,
  `Real.le_neg_mul_exp_neg_iff`: quantile inversion characterizations for $t e^{-t} = c$ on
  $[1, \infty) \times (0, e^{-1}]$.
* `Real.lambertWLower_le_lambertW`, `Real.lambertWLower_lt_lambertW`,
  `Real.exists_two_mul_exp_eq`, `Real.lambertWLower_neg_two_mul_exp_neg_two`: branch separation
  $W_{-1}(x) < -1 < W_0(x)$ and two-root witnesses for $w e^w = x$ on $(-e^{-1}, 0)$.

## References

* Rameesa Jan, T. R. Jan, Peer Bilal Ahmad, *Exponentiated Inverse Power Lindley Distribution
  and its Applications*, arXiv:1808.07410 (2018) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definition and basic properties -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, factored onto the
canonical lower branch `Real.lambertWNeg`. -/
@[expose] def lambertWLower (x : ℝ) : ℝ :=
  lambertWNeg x

/-- Definitional unfolding of `Real.lambertWLower`. -/
theorem lambertWLower_def (x : ℝ) :
    lambertWLower x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x :=
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWLower_le_neg_one {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ -1 :=
  lambertWNeg_le_neg_one hx.1 hx.2

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWLower_mul_exp {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x * exp (lambertWLower x) = x :=
  lambertWNeg_mul_exp hx.1 hx.2

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWLower_mul_exp_self {w : ℝ} (hw : w ≤ -1) :
    lambertWLower (w * exp w) = w :=
  lambertWNeg_mul_exp_self hw

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWLower_eq_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x = w ↔ w * exp w = x :=
  lambertWNeg_eq_iff hx.1 hx.2 hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWLower_neg_exp_neg_one : lambertWLower (-exp (-1)) = -1 :=
  lambertWNeg_neg_exp_neg_one

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < 0$. -/
theorem lambertWLower_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWLower x < 0 :=
  lambertWNeg_neg hx.1 hx.2

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \ne 0$. -/
theorem lambertWLower_ne_zero {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWLower x ≠ 0 :=
  lambertWNeg_ne_zero hx.1 hx.2

/-- For $x \in [-e^{-1}, 0)$, $W_{-1}(x) = -1$ if and only if $x = -e^{-1}$. -/
theorem lambertWLower_eq_neg_one_iff {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x = -1 ↔ x = -exp (-1) :=
  lambertWNeg_eq_neg_one_iff hx.1 hx.2

/-! ### Antitonicity, order equivalences, continuity, and asymptotics at `0⁻` -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWLower_strictAntiOn : StrictAntiOn lambertWLower (Ico (-exp (-1)) 0) :=
  lambertWNeg_strictAntiOn

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWLower_antiOn : AntitoneOn lambertWLower (Ico (-exp (-1)) 0) :=
  lambertWNeg_antiOn

/-- For every $x \in (-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < -1$. -/
theorem lambertWLower_lt_neg_one {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    lambertWLower x < -1 :=
  lambertWNeg_lt_neg_one hx.1 hx.2

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) \le w$ if and only
if $w e^w \le x$. -/
theorem lambertWLower_le_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x ≤ w ↔ w * exp w ≤ x :=
  lambertWNeg_le_iff hx.1 hx.2 hw

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w \le W_{-1}(x)$ if and only
if $x \le w e^w$. -/
theorem le_lambertWLower_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w ≤ lambertWLower x ↔ x ≤ w * exp w :=
  le_lambertWNeg_iff hx.1 hx.2 hw

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) < w$ if and
only if $w e^w < x$. -/
theorem lambertWLower_lt_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x < w ↔ w * exp w < x :=
  lambertWNeg_lt_iff hx.1 hx.2 hw

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w < W_{-1}(x)$ if and
only if $x < w e^w$. -/
theorem lt_lambertWLower_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w < lambertWLower x ↔ x < w * exp w :=
  lt_lambertWNeg_iff hx.1 hx.2 hw

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWLower : ContinuousOn lambertWLower (Ico (-exp (-1)) 0) :=
  continuousOn_lambertWNeg

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ContinuousAt lambertWLower x :=
  continuousAt_lambertWNeg hx.1 hx.2

/-- The lower Lambert $W$ branch tends to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWLower_nhdsLT_zero : Tendsto lambertWLower (𝓝[<] 0) atBot :=
  tendsto_lambertWNeg_nhdsLT_zero

/-! ### Differentiability, derivatives, and exponential/logarithmic identities -/

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasStrictDerivAt lambertWLower (exp (-lambertWLower x) / (1 + lambertWLower x)) x :=
  hasStrictDerivAt_lambertWNeg_exp hx.1 hx.2

/-- Differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasDerivAt_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWLower (exp (-lambertWLower x) / (1 + lambertWLower x)) x :=
  hasDerivAt_lambertWNeg_exp hx.1 hx.2

/-- Alternative derivative formula on $(-e^{-1}, 0)$ (where $x \ne 0$):
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWLower_of_ne_zero {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWLower (lambertWLower x / (x * (1 + lambertWLower x))) x :=
  hasDerivAt_lambertWNeg_div hx.1 hx.2

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWLower : DifferentiableOn ℝ lambertWLower (Ioo (-exp (-1)) 0) :=
  differentiableOn_lambertWNeg

/-- Derivative of the lower Lambert $W$ branch for $x \in (-e^{-1}, 0)$. -/
theorem deriv_lambertWLower {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWLower x = exp (-lambertWLower x) / (1 + lambertWLower x) :=
  deriv_lambertWNeg_eq_exp_div hx.1 hx.2

/-- Strict negativity of the derivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWLower_neg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWLower x < 0 :=
  deriv_lambertWNeg_neg hx.1 hx.2

/-- For every $x \in [-e^{-1}, 0)$, $e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWLower {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    exp (lambertWLower x) = x / lambertWLower x :=
  exp_lambertWNeg hx.1 hx.2

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) + \ln(-W_{-1}(x)) = \ln(-x)$. -/
theorem lambertWLower_add_log_neg_eq_log {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x + log (-lambertWLower x) = log (-x) :=
  lambertWNeg_add_log_neg_eq_log hx.1 hx.2

/-- Logarithmic upper bound $W_{-1}(x) \le \ln(-x)$ for all $x \in [-e^{-1}, 0)$. -/
theorem lambertWLower_le_log_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ log (-x) :=
  lambertWNeg_le_log_neg hx.1 hx.2

/-- Sharp linear-in-$\ln(-x)$ lower bound: for all $x \in [-e^{-1}, 0)$,
$\frac{e}{e - 1} \ln(-x) \le W_{-1}(x)$. -/
theorem lambertWLower_ge_mul_log_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    (exp 1 / (exp 1 - 1)) * log (-x) ≤ lambertWLower x :=
  lambertWNeg_ge_mul_log_neg hx.1 hx.2

/-- Elementary linear-in-$\ln(-x)$ lower bound: for all $x \in [-e^{-1}, 0)$,
$2 \ln(-x) \le W_{-1}(x)$. -/
theorem two_mul_log_neg_le_lambertWLower {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    2 * log (-x) ≤ lambertWLower x :=
  two_mul_log_neg_le_lambertWNeg hx.1 hx.2

/-- First-order asymptotic as $x \to 0^-$: $W_{-1}(x) / \ln(-x) \to 1$. -/
theorem tendsto_lambertWLower_div_log_neg_nhdsLT_zero :
    Tendsto (fun x : ℝ ↦ lambertWLower x / log (-x)) (𝓝[<] 0) (𝓝 1) :=
  tendsto_lambertWNeg_div_log_neg_nhdsLT_zero

/-- Two-term asymptotic expansion as $x \to 0^-$:
$W_{-1}(x) - (\ln(-x) - \ln(-\ln(-x))) \to 0$. -/
theorem tendsto_lambertWLower_sub_log_neg_add_log_nhdsLT_zero :
    Tendsto (fun x : ℝ ↦ lambertWLower x - (log (-x) - log (-log (-x)))) (𝓝[<] 0) (𝓝 0) :=
  tendsto_lambertWNeg_sub_log_add_log_log

/-! ### Log-exponential quantile inversion and branch separation -/

private lemma neg_mem_Ico_of_mem_Ioc {c : ℝ} (hc : c ∈ Ioc 0 (exp (-1))) :
    -c ∈ Ico (-exp (-1)) 0 :=
  ⟨neg_le_neg hc.2, neg_lt_zero.mpr hc.1⟩

/-- Exact log-exponential root characterization for quantile inversion: for $t \ge 1$ and
$c \in (0, e^{-1}]$, $t e^{-t} = c$ if and only if $t = -W_{-1}(-c)$. -/
theorem neg_mul_exp_neg_eq_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    t * exp (-t) = c ↔ t = -lambertWLower (-c) := by
  have heq : t * exp (-t) = c ↔ (-t) * exp (-t) = -c := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hneg : t = -lambertWLower (-c) ↔ lambertWLower (-c) = -t :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, hneg, lambertWLower_eq_iff (neg_mem_Ico_of_mem_Ioc hc) (by linarith)]

/-- Strict log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$t e^{-t} < c$ if and only if $-W_{-1}(-c) < t$. -/
theorem neg_mul_exp_neg_lt_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    t * exp (-t) < c ↔ -lambertWLower (-c) < t := by
  have hlt : t * exp (-t) < c ↔ -c < (-t) * exp (-t) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hneg : -lambertWLower (-c) < t ↔ -t < lambertWLower (-c) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlt, hneg, lt_lambertWLower_iff (neg_mem_Ico_of_mem_Ioc hc) (by linarith)]

/-- Log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$t e^{-t} \le c$ if and only if $-W_{-1}(-c) \le t$. -/
theorem neg_mul_exp_neg_le_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    t * exp (-t) ≤ c ↔ -lambertWLower (-c) ≤ t := by
  have hle : t * exp (-t) ≤ c ↔ -c ≤ (-t) * exp (-t) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hneg : -lambertWLower (-c) ≤ t ↔ -t ≤ lambertWLower (-c) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hle, hneg, le_lambertWLower_iff (neg_mem_Ico_of_mem_Ioc hc) (by linarith)]

/-- Strict log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$c < t e^{-t}$ if and only if $t < -W_{-1}(-c)$. -/
theorem lt_neg_mul_exp_neg_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    c < t * exp (-t) ↔ t < -lambertWLower (-c) := by
  simpa only [not_le] using not_congr (neg_mul_exp_neg_le_iff ht hc)

/-- Log-exponential quantile comparison: for $t \ge 1$ and $c \in (0, e^{-1}]$,
$c \le t e^{-t}$ if and only if $t \le -W_{-1}(-c)$. -/
theorem le_neg_mul_exp_neg_iff {t c : ℝ} (ht : 1 ≤ t) (hc : c ∈ Ioc 0 (exp (-1))) :
    c ≤ t * exp (-t) ↔ t ≤ -lambertWLower (-c) := by
  simpa only [not_lt] using not_congr (neg_mul_exp_neg_lt_iff ht hc)

/-- Branch ordering on $[-e^{-1}, 0)$: $W_{-1}(x) \le W_0(x)$. -/
theorem lambertWLower_le_lambertW {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ lambertW x :=
  lambertWNeg_le_lambertW hx.1 hx.2

/-- Strict branch separation on $(-e^{-1}, 0)$: $W_{-1}(x) < W_0(x)$. -/
theorem lambertWLower_lt_lambertW {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    lambertWLower x < lambertW x :=
  lambertWNeg_lt_lambertW hx.1 hx.2

/-- Two-root witness for $w e^w = x$ on $(-e^{-1}, 0)$: for every $x \in (-e^{-1}, 0)$, there
exist $w_1 < -1 < w_2$ such that $w_1 e^{w_1} = x$ and $w_2 e^{w_2} = x$. -/
theorem exists_two_mul_exp_eq {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ∃ w₁ w₂ : ℝ, w₁ < -1 ∧ -1 < w₂ ∧ w₁ * exp w₁ = x ∧ w₂ * exp w₂ = x :=
  ⟨lambertWNeg x, lambertW x, lambertWNeg_lt_neg_one hx.1 hx.2, lambertW_neg_one_lt hx.1,
    lambertWNeg_mul_exp hx.1.le hx.2, lambertW_mul_exp hx.1.le⟩

/-- Concrete branch-separation witness at $x = -2 e^{-2} \in (-e^{-1}, 0)$:
$W_{-1}(-2 e^{-2}) = -2 < -1 < W_0(-2 e^{-2})$. -/
theorem lambertWLower_neg_two_mul_exp_neg_two :
    lambertWLower (-2 * exp (-2)) = -2 ∧ -1 < lambertW (-2 * exp (-2)) := by
  have hlt : -exp (-1) < -2 * exp (-2) := by
    have h2 : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp one_ne_zero]
    have hexp : exp (-1) = exp 1 * exp (-2) := by rw [← exp_add]; ring_nf
    rw [hexp]
    nlinarith [exp_pos (-2)]
  exact ⟨lambertWNeg_neg_two_mul_exp_neg_two, lambertW_neg_one_lt hlt⟩

end Real
