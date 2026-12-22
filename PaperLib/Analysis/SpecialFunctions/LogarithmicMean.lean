module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Logarithmic Mean and Divided-Difference Exponential Kernel

This module develops the real divided-difference exponential kernel
`Real.expDivSubOne` ($\phi(x) = (e^x - 1) / x$ for $x \ne 0$, $\phi(0) = 1$) and the classical
logarithmic mean `Real.logMean` ($\theta(r, s) = (r - s) / (\log r - \log s)$ for $r \ne s$,
$\theta(r, r) = r$).

Expressing $\theta(r, s) = r \, \phi(\log(s / r))$ on $(0, \infty)^2$ eliminates the apparent
diagonal singularity along $r = s$ and yields $C^\infty$ regularity, explicit partial and Fréchet
derivatives, strict monotonicity, joint superadditivity and concavity of $\theta$, Hessian
nonpositivity, joint convexity of the discrete Benamou–Brenier kinetic energy
$(r, s, m) \mapsto m^2 / \theta(r, s)$ on $(0, \infty)^2 \times \mathbb{R}$, and boundary decay
limits as one variable approaches $0^+$ or $+\infty$.

## Main declarations

* `Real.expDivSubOne`, `Real.expDivSubOne_def`, `Real.expDivSubOne_zero`,
  `Real.expDivSubOne_of_ne`, `Real.hasSum_expDivSubOne`, `Real.analyticAt_expDivSubOne`,
  `Real.analyticOnNhd_expDivSubOne`, `Real.contDiff_expDivSubOne`,
  `Real.expDivSubOne_eq_integral`, `Real.expDivSubOne_pos`, `Real.expDivSubOne_neg`,
  `Real.hasDerivAt_expDivSubOne`, `Real.deriv_expDivSubOne`, `Real.deriv_expDivSubOne_zero`,
  `Real.deriv_expDivSubOne_pos`, `Real.deriv_expDivSubOne_lt_expDivSubOne`,
  `Real.strictMono_expDivSubOne`: the entire kernel $\phi(x) = (e^x - 1) / x$, its power series,
  global real-analyticity and $C^\infty$ smoothness, integral form, derivative bounds, and strict
  monotonicity.
* `Real.logMean`, `Real.logMean_def`, `Real.logMean_self`, `Real.logMean_of_ne`,
  `Real.logMean_comm`, `Real.logMean_eq_mul_expDivSubOne`, `Real.logMean_eq_integral`,
  `Real.logMean_mul_left`: the logarithmic mean $\theta(r, s)$, its reduction to
  `Real.expDivSubOne`, integral representation $\int_0^1 r^{1-t} s^t \, dt$, and positive
  $1$-homogeneity.
* `Real.logMean_pos`, `Real.min_le_logMean`, `Real.logMean_le_max`, `Real.sqrt_mul_le_logMean`,
  `Real.sqrt_mul_lt_logMean`, `Real.logMean_le_arithMean`, `Real.logMean_lt_arithMean`: positivity
  and sharp geometric–logarithmic–arithmetic mean inequalities on $(0, \infty)^2$.
* `Real.contDiffAt_logMean`, `Real.contDiffOn_logMean`, `Real.continuousOn_logMean`,
  `Real.hasDerivAt_logMean_left`, `Real.deriv_logMean_left`, `Real.hasDerivAt_logMean_right`,
  `Real.deriv_logMean_right`, `Real.deriv_logMean_left_pos`, `Real.deriv_logMean_right_pos`,
  `Real.deriv_logMean_left_self`, `Real.deriv_logMean_right_self`,
  `Real.mul_deriv_logMean_left_add_mul_deriv_logMean_right`, `Real.strictMonoOn_logMean_left`,
  `Real.strictMonoOn_logMean_right`, `Real.fderiv_logMean_apply`: $C^\infty$ smoothness on
  $(0, \infty)^2$, partial and Fréchet derivatives, positivity, Euler's homogeneity identity, and
  coordinatewise strict monotonicity.
* `Real.logMean_add_ge_add_logMean`, `Real.concaveOn_logMean`, `Real.logMean_le_add_fderiv`,
  `Real.fderiv_fderiv_logMean_apply_self_nonpos`, `Real.convexOn_sq_div_logMean`: joint
  superadditivity, joint concavity, second-derivative quadratic form nonpositivity, and joint
  convexity of $(r, s, m) \mapsto m^2 / \theta(r, s)$.
* `Real.logMean_div_add`, `Real.tendsto_logMean_right_nhdsGT_zero`,
  `Real.tendsto_logMean_left_nhdsGT_zero`, `Real.tendsto_logMean_one_div_one_add_nhdsGT_zero`,
  `Real.tendsto_logMean_one_div_one_add_atTop`: scale-invariant ratio identity and boundary decay
  limits.
* `Real.logMean_one_exp`, `Real.sqrt_lt_logMean_one_exp_lt_arithMean`,
  `Real.logMean_neg_one_neg_exp_neg`: concrete evaluation and sharpness witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Divided-difference exponential kernel `expDivSubOne` -/

/-- The entire divided-difference exponential kernel, defined as `(exp x - 1) / x` for `x ≠ 0`
and `1` at `0`. -/
@[pp_nodot]
noncomputable def expDivSubOne (x : ℝ) : ℝ :=
  if x = 0 then 1 else (exp x - 1) / x

/-- Definitional unfolding of `Real.expDivSubOne`. -/
theorem expDivSubOne_def (x : ℝ) :
    expDivSubOne x = if x = 0 then 1 else (exp x - 1) / x := rfl

@[simp, grind =]
theorem expDivSubOne_zero : expDivSubOne 0 = 1 := by
  simp [expDivSubOne]

/-- Away from `0`, `expDivSubOne x` equals `(exp x - 1) / x`. -/
theorem expDivSubOne_of_ne {x : ℝ} (hx : x ≠ 0) : expDivSubOne x = (exp x - 1) / x := by
  simp [expDivSubOne, hx]

@[simp, grind =]
theorem mul_expDivSubOne (x : ℝ) : x * expDivSubOne x = exp x - 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [expDivSubOne_of_ne hx, mul_div_cancel₀ _ hx]

@[simp, grind =]
theorem expDivSubOne_mul (x : ℝ) : expDivSubOne x * x = exp x - 1 := by
  rw [mul_comm, mul_expDivSubOne]

private lemma expDivSubOne_eq_dslope : expDivSubOne = dslope exp 0 := by
  ext x
  by_cases hx : x = 0
  · simp [hx, dslope_same]
  · simp [expDivSubOne_of_ne hx, dslope_of_ne _ hx, slope, div_eq_inv_mul]

/-- Global power series expansion `expDivSubOne x = ∑' n, x ^ n / (n + 1)!` on `ℝ`. -/
theorem hasSum_expDivSubOne (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / ((n + 1).factorial : ℝ)) (expDivSubOne x) := by
  by_cases hx : x = 0
  · subst hx
    rw [expDivSubOne_zero]
    convert hasSum_single (α := ℝ) 0 fun n hn ↦ ?_ using 1
    · simp
    · simp [zero_pow hn]
  · have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (exp x) := by
      rw [exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have hshift : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1).factorial : ℝ)) (exp x - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr hexp
    rw [expDivSubOne_of_ne hx]
    convert hshift.div_const x using 1
    ext n
    rw [pow_succ, mul_div_right_comm, mul_div_cancel_right₀ _ hx]

/-- Summability of the power series of `Real.expDivSubOne` at every `x : ℝ`. -/
theorem summable_expDivSubOne (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ n / ((n + 1).factorial : ℝ)) :=
  (hasSum_expDivSubOne x).summable

/-- Series evaluation `(∑' n : ℕ, x ^ n / (n + 1)!) = expDivSubOne x`. -/
theorem tsum_expDivSubOne (x : ℝ) :
    (∑' n : ℕ, x ^ n / ((n + 1).factorial : ℝ)) = expDivSubOne x :=
  (hasSum_expDivSubOne x).tsum_eq

/-- `Real.expDivSubOne` is real-analytic at every point `x : ℝ`. -/
@[fun_prop]
theorem analyticAt_expDivSubOne (x : ℝ) : AnalyticAt ℝ expDivSubOne x := by
  rw [expDivSubOne_eq_dslope]
  exact analyticAt_rexp.dslope 0

/-- `Real.expDivSubOne` is real-analytic on open neighborhoods of every subset `s ⊆ ℝ`. -/
@[fun_prop]
theorem analyticOnNhd_expDivSubOne {s : Set ℝ} : AnalyticOnNhd ℝ expDivSubOne s :=
  fun x _ ↦ analyticAt_expDivSubOne x

private lemma contDiff_expDivSubOne_general {n : WithTop ℕ∞} : ContDiff ℝ n expDivSubOne :=
  ((analyticOnNhd_expDivSubOne (s := Set.univ)).contDiff).of_le le_top

/-- `Real.expDivSubOne` is globally $C^\infty$ smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_expDivSubOne : ContDiff ℝ (⊤ : ℕ∞) expDivSubOne :=
  contDiff_expDivSubOne_general

/-- `Real.expDivSubOne` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_expDivSubOne : Continuous expDivSubOne :=
  contDiff_expDivSubOne.continuous

/-- `Real.expDivSubOne` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_expDivSubOne : Differentiable ℝ expDivSubOne :=
  fun x ↦ (analyticAt_expDivSubOne x).differentiableAt

/-- Integral representation `expDivSubOne x = ∫ t in 0..1, exp (t * x)` for all `x : ℝ`. -/
theorem expDivSubOne_eq_integral (x : ℝ) :
    expDivSubOne x = ∫ t in (0 : ℝ)..1, exp (t * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ exp (u * x) / x) (exp (t * x)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ u * x) x t := by
        simpa using (hasDerivAt_id' t).mul_const x
      have h2 : HasDerivAt (fun u : ℝ ↦ exp (u * x)) (exp (t * x) * x) t := h1.exp
      simpa [mul_div_cancel_right₀ _ hx] using h2.div_const x
    have hint : IntervalIntegrable (fun t : ℝ ↦ exp (t * x)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ exp (t * x)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, expDivSubOne_of_ne hx]
    simp [sub_div]

/-- Strict positivity `0 < expDivSubOne x` for every `x : ℝ`. -/
theorem expDivSubOne_pos (x : ℝ) : 0 < expDivSubOne x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [expDivSubOne_of_ne hx.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr hx)) hx
  · simp
  · rw [expDivSubOne_of_ne hx.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hx)) hx

/-- Nonnegativity `0 ≤ expDivSubOne x` for every `x : ℝ`. -/
theorem expDivSubOne_nonneg (x : ℝ) : 0 ≤ expDivSubOne x :=
  (expDivSubOne_pos x).le

/-- Nonvanishing `expDivSubOne x ≠ 0` for every `x : ℝ`. -/
theorem expDivSubOne_ne_zero (x : ℝ) : expDivSubOne x ≠ 0 :=
  (expDivSubOne_pos x).ne'

/-- Reflection identity `expDivSubOne (-x) = exp (-x) * expDivSubOne x`. -/
theorem expDivSubOne_neg (x : ℝ) : expDivSubOne (-x) = exp (-x) * expDivSubOne x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [expDivSubOne_of_ne (neg_ne_zero.mpr hx), expDivSubOne_of_ne hx, exp_neg]
    have hexp : exp x ≠ 0 := (exp_pos x).ne'
    field_simp
    ring

/-- Differential identity `x * deriv expDivSubOne x + expDivSubOne x = exp x` valid for all `x`. -/
theorem mul_deriv_expDivSubOne_add_expDivSubOne (x : ℝ) :
    x * deriv expDivSubOne x + expDivSubOne x = exp x := by
  have hd : HasDerivAt (fun t ↦ t * expDivSubOne t)
      (1 * expDivSubOne x + x * deriv expDivSubOne x) x :=
    (hasDerivAt_id' x).mul (differentiable_expDivSubOne x).hasDerivAt
  have heq : (fun t ↦ t * expDivSubOne t) = fun t ↦ exp t - 1 := by
    ext t
    exact mul_expDivSubOne t
  rw [heq] at hd
  have hexp : HasDerivAt (fun t ↦ exp t - 1) (exp x) x :=
    (hasDerivAt_exp x).sub_const 1
  linarith [hd.unique hexp]

/-- Away from `0`, `deriv expDivSubOne x = ((x - 1) * exp x + 1) / x ^ 2`. -/
theorem deriv_expDivSubOne_of_ne {x : ℝ} (hx : x ≠ 0) :
    deriv expDivSubOne x = ((x - 1) * exp x + 1) / x ^ 2 := by
  have h := mul_deriv_expDivSubOne_add_expDivSubOne x
  have h1 : x * deriv expDivSubOne x = exp x - (exp x - 1) / x := by
    rw [← expDivSubOne_of_ne hx]
    linarith
  calc
    deriv expDivSubOne x = (x * deriv expDivSubOne x) / x := by field_simp
    _ = (exp x - (exp x - 1) / x) / x := by rw [h1]
    _ = ((x - 1) * exp x + 1) / x ^ 2 := by field_simp; ring

/-- Origin derivative `deriv expDivSubOne 0 = 1 / 2`. -/
@[simp, grind =]
theorem deriv_expDivSubOne_zero : deriv expDivSubOne 0 = 1 / 2 := by
  have hd_fun : Differentiable ℝ (deriv expDivSubOne) :=
    (contDiff_expDivSubOne_general (n := 2)).differentiable_deriv_two
  have hd1 : HasDerivAt (fun t ↦ t * deriv expDivSubOne t + expDivSubOne t)
      ((1 * deriv expDivSubOne 0 + 0 * deriv (deriv expDivSubOne) 0) +
        deriv expDivSubOne 0) 0 :=
    ((hasDerivAt_id' 0).mul (hd_fun 0).hasDerivAt).add
      (differentiable_expDivSubOne 0).hasDerivAt
  have heq : (fun t ↦ t * deriv expDivSubOne t + expDivSubOne t) = exp := by
    ext t
    exact mul_deriv_expDivSubOne_add_expDivSubOne t
  rw [heq] at hd1
  have h := hd1.unique (hasDerivAt_exp 0)
  rw [exp_zero] at h
  linarith

/-- Integral formula `deriv expDivSubOne x = ∫ t in 0..1, t * exp (t * x)` for all `x : ℝ`. -/
theorem deriv_expDivSubOne (x : ℝ) :
    deriv expDivSubOne x = ∫ t in (0 : ℝ)..1, t * exp (t * x) := by
  by_cases hx : x = 0
  · subst hx
    rw [deriv_expDivSubOne_zero]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (t * exp (t * 0)) t := by
      intro t _
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1
      simp
    have hint : IntervalIntegrable (fun t : ℝ ↦ t * exp (t * 0)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * exp (t * 0)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  · rw [deriv_expDivSubOne_of_ne hx]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ ((u * x - 1) * exp (u * x)) / x ^ 2) (t * exp (t * x)) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ ↦ u * x) x t := by
        simpa using (hasDerivAt_id' t).mul_const x
      have h1 : HasDerivAt (fun u : ℝ ↦ u * x - 1) x t := hlin.sub_const 1
      have h2 : HasDerivAt (fun u : ℝ ↦ exp (u * x)) (exp (t * x) * x) t := hlin.exp
      convert (h1.mul h2).div_const (x ^ 2) using 1
      field_simp
      ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ t * exp (t * x)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * exp (t * x)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
    ring

/-- `Real.expDivSubOne` has derivative `∫ t in 0..1, t * exp (t * x)` at every `x : ℝ`. -/
theorem hasDerivAt_expDivSubOne (x : ℝ) :
    HasDerivAt expDivSubOne (∫ t in (0 : ℝ)..1, t * exp (t * x)) x := by
  rw [← deriv_expDivSubOne x]
  exact (differentiable_expDivSubOne x).hasDerivAt

/-- Strict positivity `0 < deriv expDivSubOne x` for every `x : ℝ`. -/
theorem deriv_expDivSubOne_pos (x : ℝ) : 0 < deriv expDivSubOne x := by
  by_cases hx : x = 0
  · rw [hx, deriv_expDivSubOne_zero]
    norm_num
  · rw [deriv_expDivSubOne_of_ne hx]
    have hlt : -x + 1 < exp (-x) := add_one_lt_exp (neg_ne_zero.mpr hx)
    have hmul : (-x + 1) * exp x < 1 := by
      calc
        (-x + 1) * exp x < exp (-x) * exp x := mul_lt_mul_of_pos_right hlt (exp_pos x)
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    exact div_pos (by linarith) (sq_pos_of_ne_zero hx)

/-- Strict upper bound `deriv expDivSubOne x < expDivSubOne x` for every `x : ℝ`. -/
theorem deriv_expDivSubOne_lt_expDivSubOne (x : ℝ) :
    deriv expDivSubOne x < expDivSubOne x := by
  by_cases hx : x = 0
  · rw [hx, deriv_expDivSubOne_zero, expDivSubOne_zero]
    norm_num
  · have hdiff : expDivSubOne x - deriv expDivSubOne x = (exp x - x - 1) / x ^ 2 := by
      rw [expDivSubOne_of_ne hx, deriv_expDivSubOne_of_ne hx]
      field_simp
      ring
    have hpos : 0 < expDivSubOne x - deriv expDivSubOne x := by
      rw [hdiff]
      exact div_pos (by linarith [add_one_lt_exp hx]) (sq_pos_of_ne_zero hx)
    linarith

/-- `Real.expDivSubOne` is strictly increasing on all of `ℝ`. -/
theorem strictMono_expDivSubOne : StrictMono expDivSubOne :=
  strictMono_of_deriv_pos deriv_expDivSubOne_pos

/-- `Real.expDivSubOne` is monotone on `ℝ`. -/
theorem monotone_expDivSubOne : Monotone expDivSubOne :=
  strictMono_expDivSubOne.monotone

@[simp, grind =]
theorem expDivSubOne_eq_one_iff {x : ℝ} : expDivSubOne x = 1 ↔ x = 0 := by
  rw [← expDivSubOne_zero]
  exact strictMono_expDivSubOne.injective.eq_iff

/-! ### Classical logarithmic mean `logMean`: algebraic API, integral form, and homogeneity -/

/-- The classical logarithmic mean of two real numbers, defined as `(r - s) / (log r - log s)`
for `r ≠ s` and `r` on the diagonal `r = s`. -/
@[pp_nodot]
noncomputable def logMean (r s : ℝ) : ℝ :=
  if r = s then r else (r - s) / (log r - log s)

/-- Definitional unfolding of `Real.logMean`. -/
theorem logMean_def (r s : ℝ) :
    logMean r s = if r = s then r else (r - s) / (log r - log s) := rfl

@[simp, grind =]
theorem logMean_self (r : ℝ) : logMean r r = r := by
  simp [logMean]

/-- Off the diagonal `r ≠ s`, `logMean r s = (r - s) / (log r - log s)`. -/
theorem logMean_of_ne {r s : ℝ} (h : r ≠ s) :
    logMean r s = (r - s) / (log r - log s) := by
  simp [logMean, h]

/-- Symmetry of the logarithmic mean: `logMean r s = logMean s r`. -/
theorem logMean_comm (r s : ℝ) : logMean r s = logMean s r := by
  by_cases h : r = s
  · subst h; rfl
  · rw [logMean_of_ne h, logMean_of_ne (Ne.symm h), ← neg_sub s r, ← neg_sub (log s) (log r),
      neg_div_neg_eq]

/-- Off-diagonal evaluation `logMean 1 s = (s - 1) / log s` for `s ≠ 1`. -/
theorem logMean_one_right {s : ℝ} (hs : s ≠ 1) : logMean 1 s = (s - 1) / log s := by
  rw [logMean_comm, logMean_of_ne hs, log_one, sub_zero]

/-- Off-diagonal evaluation `logMean r 1 = (r - 1) / log r` for `r ≠ 1`. -/
theorem logMean_one_left {r : ℝ} (hr : r ≠ 1) : logMean r 1 = (r - 1) / log r := by
  rw [logMean_of_ne hr, log_one, sub_zero]

/-- Exact clearing-denominators identity `(log r - log s) * logMean r s = r - s` on `(0, ∞)^2`. -/
theorem sub_log_mul_logMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (log r - log s) * logMean r s = r - s := by
  by_cases h : r = s
  · simp [h]
  · have hlog : log r - log s ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ h (log_injOn_pos hr hs heq)
    rw [logMean_of_ne h, mul_div_cancel₀ _ hlog]

/-- Reduction of `Real.logMean` to `Real.expDivSubOne` on `(0, ∞)^2`:
`logMean r s = r * expDivSubOne (log (s / r))`. -/
theorem logMean_eq_mul_expDivSubOne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    logMean r s = r * expDivSubOne (log (s / r)) := by
  by_cases h : r = s
  · subst h
    simp [div_self hr.ne']
  · have hsr_pos : 0 < s / r := div_pos hs hr
    have hsr_ne : s / r ≠ 1 := by
      intro h1
      exact h ((div_eq_one_iff_eq hr.ne').mp h1).symm
    have hlog_ne : log (s / r) ≠ 0 := log_ne_zero_of_pos_of_ne_one hsr_pos hsr_ne
    rw [logMean_of_ne h, expDivSubOne_of_ne hlog_ne, exp_log hsr_pos, log_div hs.ne' hr.ne']
    have hr_ne : r ≠ 0 := hr.ne'
    have hsub : log s - log r = -(log r - log s) := by ring
    rw [hsub, div_neg, mul_neg]
    field_simp
    ring

/-- Symmetric reduction `logMean r s = s * expDivSubOne (log (r / s))` on `(0, ∞)^2`. -/
theorem logMean_eq_right_mul_expDivSubOne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    logMean r s = s * expDivSubOne (log (r / s)) := by
  rw [logMean_comm, logMean_eq_mul_expDivSubOne hs hr]

/-- Integral representation `logMean r s = ∫ t in 0..1, r ^ (1 - t) * s ^ t` for `0 < r` and
`0 < s`. -/
theorem logMean_eq_integral {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    logMean r s = ∫ t in (0 : ℝ)..1, r ^ (1 - t) * s ^ t := by
  rw [logMean_eq_mul_expDivSubOne hr hs, expDivSubOne_eq_integral,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hr_exp : r = exp (log r) := (exp_log hr).symm
  calc
    r * exp (t * log (s / r))
      = exp (log r) * exp (t * (log s - log r)) := by
          rw [log_div hs.ne' hr.ne']
          congr 1
    _ = exp (log r + t * (log s - log r)) := (exp_add _ _).symm
    _ = exp (log r * (1 - t) + log s * t) := by congr 1; ring
    _ = exp (log r * (1 - t)) * exp (log s * t) := exp_add _ _
    _ = r ^ (1 - t) * s ^ t := by rw [← rpow_def_of_pos hr, ← rpow_def_of_pos hs]

/-- Positive $1$-homogeneity on the left: `logMean (c * r) (c * s) = c * logMean r s` for
`0 < c`, `0 < r`, and `0 < s`. -/
theorem logMean_mul_left {c r s : ℝ} (hc : 0 < c) (hr : 0 < r) (hs : 0 < s) :
    logMean (c * r) (c * s) = c * logMean r s := by
  rw [logMean_eq_mul_expDivSubOne (mul_pos hc hr) (mul_pos hc hs),
    logMean_eq_mul_expDivSubOne hr hs, mul_div_mul_left s r hc.ne', mul_assoc]

/-- Positive $1$-homogeneity on the right: `logMean (r * c) (s * c) = logMean r s * c` for
`0 < r`, `0 < s`, and `0 < c`. -/
theorem logMean_mul_right {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    logMean (r * c) (s * c) = logMean r s * c := by
  rw [mul_comm r c, mul_comm s c, mul_comm (logMean r s) c]
  exact logMean_mul_left hc hr hs

/-! ### Positivity and GM–LM–AM mean inequalities -/

/-- Strict positivity `0 < logMean r s` for `0 < r` and `0 < s`. -/
theorem logMean_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < logMean r s := by
  rw [logMean_eq_mul_expDivSubOne hr hs]
  exact mul_pos hr (expDivSubOne_pos _)

/-- Nonnegativity `0 ≤ logMean r s` for `0 < r` and `0 < s`. -/
theorem logMean_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 ≤ logMean r s :=
  (logMean_pos hr hs).le

/-- Nonvanishing `logMean r s ≠ 0` for `0 < r` and `0 < s`. -/
theorem logMean_ne_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : logMean r s ≠ 0 :=
  (logMean_pos hr hs).ne'

/-- Lower comparison `min r s ≤ logMean r s` for `0 < r` and `0 < s`. -/
theorem min_le_logMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : min r s ≤ logMean r s := by
  wlog hrs : r ≤ s generalizing r s
  · rw [min_comm, logMean_comm]
    exact this hs hr (le_of_not_ge hrs)
  rw [min_eq_left hrs, logMean_eq_mul_expDivSubOne hr hs]
  have hlog : 0 ≤ log (s / r) := log_nonneg ((one_le_div hr).mpr hrs)
  have hphi : 1 ≤ expDivSubOne (log (s / r)) := by
    simpa using monotone_expDivSubOne hlog
  exact le_mul_of_one_le_right hr.le hphi

/-- Upper comparison `logMean r s ≤ max r s` for `0 < r` and `0 < s`. -/
theorem logMean_le_max {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : logMean r s ≤ max r s := by
  wlog hrs : r ≤ s generalizing r s
  · rw [max_comm, logMean_comm]
    exact this hs hr (le_of_not_ge hrs)
  rw [max_eq_right hrs, logMean_eq_right_mul_expDivSubOne hr hs]
  have hlog : log (r / s) ≤ 0 := log_nonpos (div_nonneg hr.le hs.le) ((div_le_one hs).mpr hrs)
  have hphi : expDivSubOne (log (r / s)) ≤ 1 := by
    simpa using monotone_expDivSubOne hlog
  exact mul_le_of_le_one_right hs.le hphi

private lemma self_lt_sinh_of_pos {u : ℝ} (hu : 0 < u) : u < sinh u := by
  let g : ℝ → ℝ := fun t ↦ sinh t - t
  have hcont : ContinuousOn g (Set.Ici 0) := by fun_prop
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    have hd : HasDerivAt g (cosh t - 1) t := (hasDerivAt_sinh t).sub (hasDerivAt_id' t)
    rw [hd.deriv]
    exact sub_pos.mpr (one_lt_cosh.mpr ht.ne')
  have hmono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hderiv
  have h0 : g 0 < g u := hmono self_mem_Ici (le_of_lt hu) hu
  simpa [g] using h0

private lemma sinh_lt_mul_cosh_of_pos {u : ℝ} (hu : 0 < u) : sinh u < u * cosh u := by
  let g : ℝ → ℝ := fun t ↦ t * cosh t - sinh t
  have hcont : ContinuousOn g (Set.Ici 0) := by fun_prop
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g t := by
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hd : HasDerivAt g (t * sinh t) t := by
      convert ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
      ring
    rw [hd.deriv]
    exact mul_pos ht (sinh_pos_iff.mpr ht)
  have hmono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hderiv
  have h0 : g 0 < g u := hmono self_mem_Ici (le_of_lt hu) hu
  simpa [g] using h0

private lemma logMean_eq_mul_exp_mul_sinh_div {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hlt : r < s) :
    logMean r s = r * exp (log (s / r) / 2) * (sinh (log (s / r) / 2) / (log (s / r) / 2)) := by
  set u : ℝ := log (s / r) / 2
  have hu_ne : u ≠ 0 := (half_pos (log_pos ((one_lt_div hr).mpr hlt))).ne'
  have hs_eq : s = r * exp (2 * u) := by
    have h2u : 2 * u = log (s / r) := by ring
    rw [h2u, exp_log (div_pos hs hr), mul_div_cancel₀ _ hr.ne']
  rw [logMean_of_ne hlt.ne, ← neg_sub s r, ← neg_sub (log s) (log r), neg_div_neg_eq,
    ← log_div hs.ne' hr.ne']
  have hlog_eq : log (s / r) = 2 * u := by ring
  rw [hlog_eq, hs_eq, sinh_eq, exp_neg, two_mul, exp_add]
  have hexp_pos : exp u ≠ 0 := (exp_pos u).ne'
  field_simp
  ring

/-- Strict geometric–logarithmic mean inequality `√(r * s) < logMean r s` for `0 < r`, `0 < s`,
and `r ≠ s`. -/
theorem sqrt_mul_lt_logMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    √(r * s) < logMean r s := by
  wlog hlt : r < s generalizing r s
  · rw [mul_comm, logMean_comm]
    exact this hs hr hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  set u : ℝ := log (s / r) / 2
  have hu : 0 < u := half_pos (log_pos ((one_lt_div hr).mpr hlt))
  have hs_eq : s = r * exp (2 * u) := by
    have h2u : 2 * u = log (s / r) := by ring
    rw [h2u, exp_log (div_pos hs hr), mul_div_cancel₀ _ hr.ne']
  have hsqrt : √(r * s) = r * exp u := by
    have hsq : r * s = (r * exp u) ^ 2 := by
      rw [hs_eq, mul_pow, ← exp_natCast_mul, Nat.cast_ofNat]
      ring
    rw [hsq, sqrt_sq (mul_pos hr (exp_pos u)).le]
  rw [hsqrt, logMean_eq_mul_exp_mul_sinh_div hr hs hlt]
  exact lt_mul_of_one_lt_right (mul_pos hr (exp_pos u))
    ((one_lt_div hu).mpr (self_lt_sinh_of_pos hu))

/-- Geometric–logarithmic mean inequality `√(r * s) ≤ logMean r s` for `0 < r` and `0 < s`. -/
theorem sqrt_mul_le_logMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    √(r * s) ≤ logMean r s := by
  rcases eq_or_ne r s with rfl | hne
  · rw [logMean_self, ← sq, sqrt_sq hr.le]
  · exact (sqrt_mul_lt_logMean hr hs hne).le

/-- Strict logarithmic–arithmetic mean inequality `logMean r s < (r + s) / 2` for `0 < r`,
`0 < s`, and `r ≠ s`. -/
theorem logMean_lt_arithMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    logMean r s < (r + s) / 2 := by
  wlog hlt : r < s generalizing r s
  · rw [add_comm, logMean_comm]
    exact this hs hr hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  set u : ℝ := log (s / r) / 2
  have hu : 0 < u := half_pos (log_pos ((one_lt_div hr).mpr hlt))
  have hs_eq : s = r * exp (2 * u) := by
    have h2u : 2 * u = log (s / r) := by ring
    rw [h2u, exp_log (div_pos hs hr), mul_div_cancel₀ _ hr.ne']
  have ham : (r + s) / 2 = r * exp u * cosh u := by
    rw [hs_eq, cosh_eq, exp_neg, two_mul, exp_add]
    have hexp_pos : exp u ≠ 0 := (exp_pos u).ne'
    field_simp
    ring
  rw [logMean_eq_mul_exp_mul_sinh_div hr hs hlt, ham]
  have hcosh : sinh u / u < cosh u :=
    (div_lt_iff₀ hu).mpr (by linarith [sinh_lt_mul_cosh_of_pos hu])
  exact mul_lt_mul_of_pos_left hcosh (mul_pos hr (exp_pos u))

/-- Logarithmic–arithmetic mean inequality `logMean r s ≤ (r + s) / 2` for `0 < r` and `0 < s`. -/
theorem logMean_le_arithMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    logMean r s ≤ (r + s) / 2 := by
  rcases eq_or_ne r s with rfl | hne
  · simp
  · exact (logMean_lt_arithMean hr hs hne).le

/-! ### $C^\infty$ smoothness, partial derivatives, Euler's identity, and strict monotonicity -/

private lemma contDiffAt_logMean_general {n : WithTop ℕ∞} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ logMean p.1 p.2) (r, s) := by
  have heq : (fun p : ℝ × ℝ ↦ logMean p.1 p.2) =ᶠ[𝓝 (r, s)]
      fun p : ℝ × ℝ ↦ p.1 * expDivSubOne (log p.2 - log p.1) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hr, hs⟩] with p hp
    rw [logMean_eq_mul_expDivSubOne hp.1 hp.2, log_div hp.2.ne' hp.1.ne']
  have hlog : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ log p.2 - log p.1) (r, s) :=
    ((contDiffAt_log.mpr hs.ne').comp (r, s) contDiffAt_snd).sub
      ((contDiffAt_log.mpr hr.ne').comp (r, s) contDiffAt_fst)
  have hsmooth : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ p.1 * expDivSubOne (log p.2 - log p.1)) (r, s) :=
    contDiffAt_fst.mul (contDiff_expDivSubOne_general.contDiffAt.comp (r, s) hlog)
  exact hsmooth.congr_of_eventuallyEq heq

/-- `Real.logMean` is $C^\infty$ smooth at every point `(r, s)` with `0 < r` and `0 < s`. -/
theorem contDiffAt_logMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ logMean p.1 p.2) (r, s) :=
  contDiffAt_logMean_general hr hs

/-- `Real.logMean` is $C^\infty$ smooth on the positive quadrant `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_logMean :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ logMean p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  fun _ hp ↦ (contDiffAt_logMean hp.1 hp.2).contDiffWithinAt

/-- `Real.logMean` is continuous on the positive quadrant `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_logMean :
    ContinuousOn (fun p : ℝ × ℝ ↦ logMean p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_logMean.continuousOn

/-- Joint differentiability of `Real.logMean` at every `(r, s)` with `0 < r` and `0 < s`. -/
theorem differentiableAt_logMean {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ logMean p.1 p.2) (r, s) :=
  (contDiffAt_logMean hr hs).differentiableAt (by simp)

/-- Partial `HasDerivAt` of `Real.logMean` in its first variable for `0 < r` and `0 < s`. -/
theorem hasDerivAt_logMean_left {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    HasDerivAt (fun x ↦ logMean x s)
      (expDivSubOne (log (s / r)) - deriv expDivSubOne (log (s / r))) r := by
  have heq : (fun x ↦ logMean x s) =ᶠ[𝓝 r]
      fun x ↦ x * expDivSubOne (log s - log x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [logMean_eq_mul_expDivSubOne hx hs, log_div hs.ne' hx.ne']
  have hlog : HasDerivAt (fun x ↦ log s - log x) (-r⁻¹) r :=
    (hasDerivAt_log hr.ne').const_sub (log s)
  have hphi : HasDerivAt (fun x ↦ expDivSubOne (log s - log x))
      (deriv expDivSubOne (log s - log r) * (-r⁻¹)) r :=
    (differentiable_expDivSubOne _).hasDerivAt.comp r hlog
  have hmul : HasDerivAt (fun x ↦ x * expDivSubOne (log s - log x))
      (expDivSubOne (log (s / r)) - deriv expDivSubOne (log (s / r))) r := by
    convert (hasDerivAt_id' r).mul hphi using 1
    rw [log_div hs.ne' hr.ne']
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring
  exact hmul.congr_of_eventuallyEq heq

/-- Partial derivative of `Real.logMean` in its first variable for `0 < r` and `0 < s`. -/
theorem deriv_logMean_left {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    deriv (fun x ↦ logMean x s) r =
      expDivSubOne (log (s / r)) - deriv expDivSubOne (log (s / r)) :=
  (hasDerivAt_logMean_left hr hs).deriv

/-- Partial `HasDerivAt` of `Real.logMean` in its second variable for `0 < r` and `0 < s`. -/
theorem hasDerivAt_logMean_right {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    HasDerivAt (fun y ↦ logMean r y) ((r / s) * deriv expDivSubOne (log (s / r))) s := by
  have heq : (fun y ↦ logMean r y) =ᶠ[𝓝 s]
      fun y ↦ r * expDivSubOne (log y - log r) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [logMean_eq_mul_expDivSubOne hr hy, log_div hy.ne' hr.ne']
  have hlog : HasDerivAt (fun y ↦ log y - log r) s⁻¹ s :=
    (hasDerivAt_log hs.ne').sub_const (log r)
  have hphi : HasDerivAt (fun y ↦ expDivSubOne (log y - log r))
      (deriv expDivSubOne (log s - log r) * s⁻¹) s :=
    (differentiable_expDivSubOne _).hasDerivAt.comp s hlog
  have hmul : HasDerivAt (fun y ↦ r * expDivSubOne (log y - log r))
      ((r / s) * deriv expDivSubOne (log (s / r))) s := by
    convert hphi.const_mul r using 1
    rw [log_div hs.ne' hr.ne']
    ring
  exact hmul.congr_of_eventuallyEq heq

/-- Partial derivative of `Real.logMean` in its second variable for `0 < r` and `0 < s`. -/
theorem deriv_logMean_right {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    deriv (fun y ↦ logMean r y) s = (r / s) * deriv expDivSubOne (log (s / r)) :=
  (hasDerivAt_logMean_right hr hs).deriv

/-- Strict positivity of the first partial derivative of `Real.logMean` on `(0, ∞)^2`. -/
theorem deriv_logMean_left_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < deriv (fun x ↦ logMean x s) r := by
  rw [deriv_logMean_left hr hs]
  exact sub_pos.mpr (deriv_expDivSubOne_lt_expDivSubOne _)

/-- Strict positivity of the second partial derivative of `Real.logMean` on `(0, ∞)^2`. -/
theorem deriv_logMean_right_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < deriv (fun y ↦ logMean r y) s := by
  rw [deriv_logMean_right hr hs]
  exact mul_pos (div_pos hr hs) (deriv_expDivSubOne_pos _)

/-- Diagonal value `deriv (fun x ↦ logMean x r) r = 1 / 2` for `0 < r`. -/
theorem deriv_logMean_left_self {r : ℝ} (hr : 0 < r) :
    deriv (fun x ↦ logMean x r) r = 1 / 2 := by
  rw [deriv_logMean_left hr hr, div_self hr.ne', log_one, expDivSubOne_zero,
    deriv_expDivSubOne_zero]
  norm_num

/-- Diagonal value `deriv (fun y ↦ logMean r y) r = 1 / 2` for `0 < r`. -/
theorem deriv_logMean_right_self {r : ℝ} (hr : 0 < r) :
    deriv (fun y ↦ logMean r y) r = 1 / 2 := by
  rw [deriv_logMean_right hr hr, div_self hr.ne', log_one, one_mul, deriv_expDivSubOne_zero]

/-- Euler's $1$-homogeneity identity for `Real.logMean`:
`r * ∂₁θ(r, s) + s * ∂₂θ(r, s) = θ(r, s)` for `0 < r` and `0 < s`. -/
theorem mul_deriv_logMean_left_add_mul_deriv_logMean_right {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r * deriv (fun x ↦ logMean x s) r + s * deriv (fun y ↦ logMean r y) s = logMean r s := by
  rw [deriv_logMean_left hr hs, deriv_logMean_right hr hs, logMean_eq_mul_expDivSubOne hr hs]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- `Real.logMean` is strictly increasing in its first variable on `(0, ∞)` for fixed `0 < s`. -/
theorem strictMonoOn_logMean_left {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (fun x ↦ logMean x s) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_logMean_left hx hs).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  exact deriv_logMean_left_pos hx hs

/-- `Real.logMean` is strictly increasing in its second variable on `(0, ∞)` for fixed `0 < r`. -/
theorem strictMonoOn_logMean_right {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun y ↦ logMean r y) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  dsimp only
  rw [logMean_comm r y₁, logMean_comm r y₂]
  exact strictMonoOn_logMean_left hr hy₁ hy₂ hlt

/-- `Real.logMean` is monotone in its first variable on `(0, ∞)` for fixed `0 < s`. -/
theorem monotoneOn_logMean_left {s : ℝ} (hs : 0 < s) :
    MonotoneOn (fun x ↦ logMean x s) (Set.Ioi 0) :=
  (strictMonoOn_logMean_left hs).monotoneOn

/-- `Real.logMean` is monotone in its second variable on `(0, ∞)` for fixed `0 < r`. -/
theorem monotoneOn_logMean_right {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun y ↦ logMean r y) (Set.Ioi 0) :=
  (strictMonoOn_logMean_right hr).monotoneOn

/-- Explicit directional evaluation of the Fréchet derivative of `Real.logMean` at `(r, s)` for
`0 < r` and `0 < s`. -/
theorem fderiv_logMean_apply {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ logMean q.1 q.2) (r, s) v =
      deriv (fun x ↦ logMean x s) r * v.1 + deriv (fun y ↦ logMean r y) s * v.2 := by
  have hf := (differentiableAt_logMean hr hs).hasFDerivAt
  have h1 : HasDerivAt (fun x : ℝ ↦ logMean x s)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ logMean q.1 q.2) (r, s) (1, 0)) r := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt r hf ((hasDerivAt_id' r).prodMk (hasDerivAt_const r s))
  have h2 : HasDerivAt (fun y : ℝ ↦ logMean r y)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ logMean q.1 q.2) (r, s) (0, 1)) s := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt s hf ((hasDerivAt_const s r).prodMk (hasDerivAt_id' s))
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← h1.deriv, ← h2.deriv, mul_comm v.1, mul_comm v.2]

/-! ### Superadditivity, joint concavity, Hessian nonpositivity, and kinetic energy convexity -/

/-- Joint superadditivity of `Real.logMean` on `(0, ∞)^2`:
`logMean r₁ s₁ + logMean r₂ s₂ ≤ logMean (r₁ + r₂) (s₁ + s₂)`. -/
theorem logMean_add_ge_add_logMean {r₁ s₁ r₂ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hs₁ : 0 < s₁) (hr₂ : 0 < r₂) (hs₂ : 0 < s₂) :
    logMean r₁ s₁ + logMean r₂ s₂ ≤ logMean (r₁ + r₂) (s₁ + s₂) := by
  have hr : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hs : 0 < s₁ + s₂ := add_pos hs₁ hs₂
  have hint (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      IntervalIntegrable (fun t : ℝ ↦ a ^ (1 - t) * b ^ t) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    have heq : (fun t : ℝ ↦ a ^ (1 - t) * b ^ t) =
        fun t : ℝ ↦ exp (log a * (1 - t)) * exp (log b * t) := by
      ext t
      rw [rpow_def_of_pos ha, rpow_def_of_pos hb]
    rw [heq]
    fun_prop
  rw [logMean_eq_integral hr₁ hs₁, logMean_eq_integral hr₂ hs₂, logMean_eq_integral hr hs,
    ← intervalIntegral.integral_add (hint r₁ s₁ hr₁ hs₁) (hint r₂ s₂ hr₂ hs₂)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hint r₁ s₁ hr₁ hs₁).add (hint r₂ s₂ hr₂ hs₂)) (hint (r₁ + r₂) (s₁ + s₂) hr hs) ?_
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsum_t : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hy₁ : (r₁ / (r₁ + r₂)) ^ (1 - t) * (s₁ / (s₁ + s₂)) ^ t ≤
      (1 - t) * (r₁ / (r₁ + r₂)) + t * (s₁ / (s₁ + s₂)) :=
    geom_mean_le_arith_mean2_weighted ht1 ht0 (div_nonneg hr₁.le hr.le) (div_nonneg hs₁.le hs.le)
      hsum_t
  have hy₂ : (r₂ / (r₁ + r₂)) ^ (1 - t) * (s₂ / (s₁ + s₂)) ^ t ≤
      (1 - t) * (r₂ / (r₁ + r₂)) + t * (s₂ / (s₁ + s₂)) :=
    geom_mean_le_arith_mean2_weighted ht1 ht0 (div_nonneg hr₂.le hr.le) (div_nonneg hs₂.le hs.le)
      hsum_t
  have hsum_le :
      (r₁ / (r₁ + r₂)) ^ (1 - t) * (s₁ / (s₁ + s₂)) ^ t +
        (r₂ / (r₁ + r₂)) ^ (1 - t) * (s₂ / (s₁ + s₂)) ^ t ≤ 1 := by
    calc
      (r₁ / (r₁ + r₂)) ^ (1 - t) * (s₁ / (s₁ + s₂)) ^ t +
          (r₂ / (r₁ + r₂)) ^ (1 - t) * (s₂ / (s₁ + s₂)) ^ t
        ≤ ((1 - t) * (r₁ / (r₁ + r₂)) + t * (s₁ / (s₁ + s₂))) +
            ((1 - t) * (r₂ / (r₁ + r₂)) + t * (s₂ / (s₁ + s₂))) := add_le_add hy₁ hy₂
      _ = (1 - t) * ((r₁ + r₂) / (r₁ + r₂)) + t * ((s₁ + s₂) / (s₁ + s₂)) := by ring
      _ = 1 := by rw [div_self hr.ne', div_self hs.ne']; ring
  have hdenom_pos : 0 < (r₁ + r₂) ^ (1 - t) * (s₁ + s₂) ^ t :=
    mul_pos (rpow_pos_of_pos hr _) (rpow_pos_of_pos hs _)
  have hmul := mul_le_mul_of_nonneg_right hsum_le hdenom_pos.le
  rw [one_mul, add_mul] at hmul
  have hterm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      ((a / (r₁ + r₂)) ^ (1 - t) * (b / (s₁ + s₂)) ^ t) *
        ((r₁ + r₂) ^ (1 - t) * (s₁ + s₂) ^ t) = a ^ (1 - t) * b ^ t := by
    rw [div_rpow ha.le hr.le, div_rpow hb.le hs.le]
    have hrp : (r₁ + r₂) ^ (1 - t) ≠ 0 := (rpow_pos_of_pos hr _).ne'
    have hsp : (s₁ + s₂) ^ t ≠ 0 := (rpow_pos_of_pos hs _).ne'
    field_simp
  rwa [hterm r₁ s₁ hr₁ hs₁, hterm r₂ s₂ hr₂ hs₂] at hmul

/-- Joint concavity of `Real.logMean` on `(0, ∞) × (0, ∞)`. -/
theorem concaveOn_logMean :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (fun p ↦ logMean p.1 p.2) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
  intro p hp q hq a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      rw [← logMean_mul_left ha_pos hp.1 hp.2, ← logMean_mul_left hb_pos hq.1 hq.2]
      exact logMean_add_ge_add_logMean (mul_pos ha_pos hp.1) (mul_pos ha_pos hp.2)
        (mul_pos hb_pos hq.1) (mul_pos hb_pos hq.2)

/-- First-order supporting-hyperplane bound from concavity of `Real.logMean` on `(0, ∞)^2`. -/
theorem logMean_le_add_fderiv {r₁ s₁ r₂ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hs₁ : 0 < s₁) (hr₂ : 0 < r₂) (hs₂ : 0 < s₂) :
    logMean r₂ s₂ ≤ logMean r₁ s₁ +
      fderiv ℝ (fun q : ℝ × ℝ ↦ logMean q.1 q.2) (r₁, s₁) (r₂ - r₁, s₂ - s₁) := by
  let F : ℝ × ℝ → ℝ := fun q ↦ logMean q.1 q.2
  let line : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • (r₁, s₁) + t • (r₂, s₂)
  let g : ℝ → ℝ := fun t ↦ F (line t)
  have hp₁ : ((r₁, s₁) : ℝ × ℝ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨hr₁, hs₁⟩
  have hp₂ : ((r₂, s₂) : ℝ × ℝ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨hr₂, hs₂⟩
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, line t ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun t ht ↦ ((convex_Ioi 0).prod (convex_Ioi 0)) hp₁ hp₂
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have ha1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by linarith
    have haff : line (a * t₁ + b * t₂) = a • line t₁ + b • line t₂ := by
      ext <;> simp [line, ha1] <;> ring
    simpa only [g, smul_eq_mul, haff] using
      concaveOn_logMean.2 (hmem t₁ ht₁) (hmem t₂ ht₂) ha hb hab
  have hcoord (u₁ u₂ : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - t) * u₁ + t * u₂) (u₂ - u₁) 0 := by
    convert (((hasDerivAt_id' 0).const_sub 1).mul_const u₁).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const u₂) using 1
    ring
  have hf0 : HasFDerivAt F (fderiv ℝ F (r₁, s₁)) (line 0) := by
    simpa [line] using (differentiableAt_logMean hr₁ hs₁).hasFDerivAt
  have hd0 : HasDerivAt g (fderiv ℝ F (r₁, s₁) (r₂ - r₁, s₂ - s₁)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hf0 ((hcoord r₁ r₂).prodMk (hcoord s₁ s₂))
  have hslope := hg_conc.slope_le_deriv (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hd0.differentiableAt
  rw [hd0.deriv, slope_def_field] at hslope
  have hg0 : g 0 = logMean r₁ s₁ := by simp [g, line, F]
  have hg1 : g 1 = logMean r₂ s₂ := by simp [g, line, F]
  rw [hg0, hg1, sub_zero, div_one] at hslope
  linarith

/-- Nonpositivity of the Hessian quadratic form of `Real.logMean` at every `(r, s) ∈ (0, ∞)^2`
and direction `v : ℝ × ℝ`. -/
theorem fderiv_fderiv_logMean_apply_self_nonpos {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun p ↦ fderiv ℝ (fun q ↦ logMean q.1 q.2) p) (r, s) v v ≤ 0 := by
  let F : ℝ × ℝ → ℝ := fun q ↦ logMean q.1 q.2
  let ray : ℝ → ℝ × ℝ := fun t ↦ (r, s) + t • v
  let I : Set ℝ := ray ⁻¹' (Set.Ioi 0 ×ˢ Set.Ioi 0)
  have hI_open : IsOpen I := (isOpen_Ioi.prod isOpen_Ioi).preimage (by fun_prop)
  have h0_mem : (0 : ℝ) ∈ I := by simp [I, ray, hr, hs]
  have hray_aff (t₁ t₂ a b : ℝ) (hab : a + b = 1) :
      ray (a * t₁ + b * t₂) = a • ray t₁ + b • ray t₂ := by
    have hcoord (x dx : ℝ) : x + (a * t₁ + b * t₂) * dx = a * (x + t₁ * dx) + b * (x + t₂ * dx) :=
      calc x + (a * t₁ + b * t₂) * dx = (a + b) * x + (a * t₁ + b * t₂) * dx := by rw [hab, one_mul]
        _ = a * (x + t₁ * dx) + b * (x + t₂ * dx) := by ring
    ext <;> simp only [ray, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, hcoord]
  have hI_conv : Convex ℝ I := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    change ray (a * t₁ + b * t₂) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0
    rw [hray_aff t₁ t₂ a b hab]
    exact ((convex_Ioi 0).prod (convex_Ioi 0)) ht₁ ht₂ ha hb hab
  let g : ℝ → ℝ := fun t ↦ F (ray t)
  have hg_conc : ConcaveOn ℝ I g := ⟨hI_conv, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    simpa only [g, smul_eq_mul, hray_aff t₁ t₂ a b hab] using
      concaveOn_logMean.2 ht₁ ht₂ ha hb hab⟩
  have hray_deriv (t : ℝ) : HasDerivAt ray v t := by
    simpa [ray] using ((hasDerivAt_id' t).smul_const v).const_add (r, s)
  have hg_deriv : ∀ t ∈ I, HasDerivAt g (fderiv ℝ F (ray t) v) t := by
    intro t ht
    exact HasFDerivAt.comp_hasDerivAt t (differentiableAt_logMean ht.1 ht.2).hasFDerivAt
      (hray_deriv t)
  have hanti : AntitoneOn (deriv g) I :=
    hg_conc.antitoneOn_deriv fun t ht ↦ (hg_deriv t ht).differentiableAt
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (r, s)) (ray 0) := by
    simpa [ray] using (((contDiffAt_logMean_general (n := 2) hr hs).fderiv_right (m := 1)
      (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hd2_clm : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (ray t))
      (fderiv ℝ (fderiv ℝ F) (r, s) v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hdf (hray_deriv 0)
  have hd2 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ F) (r, s) v v) 0 :=
    (HasFDerivAt.comp_hasDerivAt 0 (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt
      hd2_clm).congr_of_eventuallyEq
      (by filter_upwards [hI_open.mem_nhds h0_mem] with t ht; exact (hg_deriv t ht).deriv)
  have htend : Tendsto (slope (deriv g) 0) (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ F) (r, s) v v)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  refine le_of_tendsto htend ?_
  filter_upwards [nhdsWithin_le_nhds (hI_open.mem_nhds h0_mem), self_mem_nhdsWithin] with t htI ht0
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti h0_mem htI (le_of_lt ht0)))
    (le_of_lt ht0)

/-- Joint convexity of the discrete kinetic energy `(r, s, m) ↦ m ^ 2 / logMean r s` on
`((0, ∞) × (0, ∞)) × ℝ`. -/
theorem convexOn_sq_div_logMean :
    ConvexOn ℝ ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ×ˢ Set.univ)
      (fun q : (ℝ × ℝ) × ℝ ↦ q.2 ^ 2 / logMean q.1.1 q.1.2) := by
  refine ⟨((convex_Ioi 0).prod (convex_Ioi 0)).prod convex_univ, ?_⟩
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  set θ₁ : ℝ := logMean q₁.1.1 q₁.1.2
  set θ₂ : ℝ := logMean q₂.1.1 q₂.1.2
  have hθ₁ : 0 < θ₁ := logMean_pos hq₁.1.1 hq₁.1.2
  have hθ₂ : 0 < θ₂ := logMean_pos hq₂.1.1 hq₂.1.2
  have hθ_comb : 0 < a * θ₁ + b * θ₂ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hθ₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hθ₁) (mul_nonneg hb hθ₂.le)
  have hconc : a * θ₁ + b * θ₂ ≤ logMean (a * q₁.1.1 + b * q₂.1.1) (a * q₁.1.2 + b * q₂.1.2) :=
    concaveOn_logMean.2 hq₁.1 hq₂.1 ha hb hab
  have hstep1 : (a * q₁.2 + b * q₂.2) ^ 2 /
      logMean (a * q₁.1.1 + b * q₂.1.1) (a * q₁.1.2 + b * q₂.1.2) ≤
      (a * q₁.2 + b * q₂.2) ^ 2 / (a * θ₁ + b * θ₂) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hθ_comb hconc
  have hstep2 : (a * q₁.2 + b * q₂.2) ^ 2 / (a * θ₁ + b * θ₂) ≤
      a * (q₁.2 ^ 2 / θ₁) + b * (q₂.2 ^ 2 / θ₂) := by
    rw [div_le_iff₀ hθ_comb]
    have hident : (a * (q₁.2 ^ 2 / θ₁) + b * (q₂.2 ^ 2 / θ₂)) * (a * θ₁ + b * θ₂) -
        (a * q₁.2 + b * q₂.2) ^ 2 =
        a * b * (θ₂ * q₁.2 - θ₁ * q₂.2) ^ 2 / (θ₁ * θ₂) := by
      have h1 : θ₁ ≠ 0 := hθ₁.ne'
      have h2 : θ₂ ≠ 0 := hθ₂.ne'
      field_simp
      ring
    have hnonneg : 0 ≤ a * b * (θ₂ * q₁.2 - θ₁ * q₂.2) ^ 2 / (θ₁ * θ₂) :=
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hθ₁ hθ₂).le
    linarith
  simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using
    hstep1.trans hstep2

/-! ### Boundary decay limits and symmetric ratio identity -/

/-- Scale-invariant ratio identity `logMean r s / (r + s) = logMean 1 (s / r) / (1 + s / r)` for
`0 < r` and `0 < s`. -/
theorem logMean_div_add {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    logMean r s / (r + s) = logMean 1 (s / r) / (1 + s / r) := by
  have h1 : logMean r s = r * logMean 1 (s / r) := by
    have hmul := logMean_mul_left hr zero_lt_one (div_pos hs hr)
    rwa [mul_one, mul_div_cancel₀ _ hr.ne'] at hmul
  have h2 : r + s = r * (1 + s / r) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
  rw [h1, h2, mul_div_mul_left _ _ hr.ne']

/-- Right boundary decay `lim_{s → 0⁺} logMean r s = 0` for every fixed `0 < r`. -/
theorem tendsto_logMean_right_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s ↦ logMean r s) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun s ↦ (r - s) / (log r - log s)) =ᶠ[𝓝[>] (0 : ℝ)] fun s ↦ logMean r s := by
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact (logMean_of_ne hs.2.ne').symm
  have hnum : Tendsto (fun s : ℝ ↦ r - s) (𝓝[>] 0) (𝓝 r) := by
    have hcont : Continuous fun s : ℝ ↦ r - s := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun s : ℝ ↦ log r - log s) (𝓝[>] 0) atTop := by
    have hneg : Tendsto (fun s : ℝ ↦ -log s) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (log r) hneg
  exact (hnum.div_atTop hden).congr' heq

/-- Left boundary decay `lim_{r → 0⁺} logMean r s = 0` for every fixed `0 < s`. -/
theorem tendsto_logMean_left_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r ↦ logMean r s) (𝓝[>] 0) (𝓝 0) := by
  simpa only [logMean_comm] using tendsto_logMean_right_nhdsGT_zero hs

/-- Normalized boundary decay `lim_{u → 0⁺} logMean 1 u / (1 + u) = 0`. -/
theorem tendsto_logMean_one_div_one_add_nhdsGT_zero :
    Tendsto (fun u ↦ logMean 1 u / (1 + u)) (𝓝[>] 0) (𝓝 0) := by
  have hden : Tendsto (fun u : ℝ ↦ 1 + u) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun u : ℝ ↦ 1 + u := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  convert (tendsto_logMean_right_nhdsGT_zero zero_lt_one).div hden one_ne_zero using 2
  simp

/-- Normalized boundary decay at infinity `lim_{u → +∞} logMean 1 u / (1 + u) = 0`. -/
theorem tendsto_logMean_one_div_one_add_atTop :
    Tendsto (fun u ↦ logMean 1 u / (1 + u)) atTop (𝓝 0) := by
  have hinv : Tendsto Inv.inv atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      eventually_gt_atTop (0 : ℝ) |>.mono fun _ hu ↦ inv_pos.mpr hu⟩
  have hcomp : Tendsto (fun u : ℝ ↦ logMean 1 u⁻¹ / (1 + u⁻¹)) atTop (𝓝 0) :=
    tendsto_logMean_one_div_one_add_nhdsGT_zero.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [← one_div, ← logMean_div_add hu zero_lt_one, logMean_comm, add_comm]

/-! ### Concrete and boundary-sharpness witnesses -/

/-- Concrete evaluation `logMean 1 (exp 1) = exp 1 - 1`. -/
theorem logMean_one_exp : logMean 1 (exp 1) = exp 1 - 1 := by
  have hne : (1 : ℝ) ≠ exp 1 := (one_lt_exp_iff.mpr zero_lt_one).ne
  rw [logMean_of_ne hne, log_one, log_exp]
  ring

/-- Concrete strict separation witness `√(exp 1) < logMean 1 (exp 1) < (1 + exp 1) / 2`. -/
theorem sqrt_lt_logMean_one_exp_lt_arithMean :
    √(exp 1) < logMean 1 (exp 1) ∧ logMean 1 (exp 1) < (1 + exp 1) / 2 := by
  have hne : (1 : ℝ) ≠ exp 1 := (one_lt_exp_iff.mpr zero_lt_one).ne
  exact ⟨by simpa using sqrt_mul_lt_logMean zero_lt_one (exp_pos 1) hne,
    logMean_lt_arithMean zero_lt_one (exp_pos 1) hne⟩

/-- Sharpness witness for the positivity hypothesis `0 < r, s` in `Real.logMean_pos`: on the
negative quadrant, `logMean (-1) (-exp 1) < 0`. -/
theorem logMean_neg_one_neg_exp_neg : logMean (-1) (-exp 1) < 0 := by
  have hgt : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hne : (-1 : ℝ) ≠ -exp 1 := by linarith
  rw [logMean_of_ne hne, log_neg_eq_log, log_neg_eq_log, log_one, log_exp]
  exact div_neg_of_pos_of_neg (by linarith) (by norm_num)

end Real
