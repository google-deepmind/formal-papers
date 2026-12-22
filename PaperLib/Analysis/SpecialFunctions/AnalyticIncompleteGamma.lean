module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytic Continuation of the Lower Incomplete Gamma Function

This module develops the power-series analytic continuation `Real.analyticLowerGamma` of the real
lower incomplete Gamma function $\gamma(s, x)$ across all real shape parameters $s \in \mathbb{R}$
avoiding the nonpositive integers ($s + k \neq 0$ for all $k \in \mathbb{N}$) and positive upper
limits $x > 0$, following Olver et al., *NIST Digital Library of Mathematical Functions*, §§8.2,
8.7, and 8.8.

Whereas the truncated Euler integral $\int_0^x t^{s - 1} \mathrm{e}^{-t}\,\mathrm{d}t$ (and hence
`TauCeti.lowerIncompleteGamma`) converges at the origin only for $s > 0$ and is clamped to $0$ for
$s \le 0$, expanding $\mathrm{e}^{-t} = \sum_{k = 0}^\infty (-t)^k / k!$ and integrating termwise
produces the meromorphic series
\[
  \gamma(s, x) = x^s \sum_{k = 0}^\infty \frac{(-x)^k}{k!\,(s + k)},
\]
whose dimensionless factor `Real.analyticLowerGammaSeries` converges unconditionally for all
$s, x \in \mathbb{R}$ and satisfies the stepwise recurrence, agreement with
`TauCeti.lowerIncompleteGamma` for $s > 0$, and Euler's complement identity
$\gamma(s, x) + \Gamma(s, x) = \Gamma(s)$ for all $s \notin -\mathbb{N}$ and $x > 0$.

## Main declarations

* `Real.analyticLowerGammaSeries`, `Real.analyticLowerGamma`: power-series factor
  $\sum_{k = 0}^\infty (-x)^k / (k!\,(s + k))$ and meromorphic lower incomplete Gamma function
  $x^s \sum_{k = 0}^\infty (-x)^k / (k!\,(s + k))$ (clamped to $0$ on $x \le 0$), with `_def`,
  origin/clamping `@[simp]` lemmas, `Real.summable_analyticLowerGammaSeries_term`,
  `Real.hasSum_analyticLowerGammaSeries`, and `Real.hasSum_analyticLowerGamma`.
* `Real.analyticLowerGammaSeries_add_one`, `Real.analyticLowerGamma_add_one`: stepwise shape
  recurrences $x\,\Sigma(s + 1, x) = s\,\Sigma(s, x) - \mathrm{e}^{-x}$ and
  $\gamma(s + 1, x) = s\,\gamma(s, x) - x^s \mathrm{e}^{-x}$ for $s \notin -\mathbb{N}$ (*DLMF*
  8.8.1).
* `Real.analyticLowerGamma_eq_lowerIncompleteGamma`, `Real.integrableOn_rpow_mul_exp_neg_mul_Ioc`,
  `Real.integral_Ioc_rpow_mul_exp_neg_mul`: agreement with `TauCeti.lowerIncompleteGamma` for
  $s > 0$ and $x \ge 0$ (*DLMF* 8.7.1) and scaled finite-interval Laplace integral evaluation.
* `Real.analyticLowerGamma_add_upperIncompleteGamma`,
  `Real.upperIncompleteGamma_eq_gamma_sub_analyticLowerGamma`,
  `Real.analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma`,
  `Real.analyticLowerGamma_lt_gamma`: Euler's complement identity
  $\gamma(s, x) + \Gamma(s, x) = \Gamma(s)$ and strict upper bound $\gamma(s, x) < \Gamma(s)$ for
  all $s \notin -\mathbb{N}$ and $x > 0$ (*DLMF* 8.2.3, 8.7.3).
* `Real.hasDerivAt_analyticLowerGamma`, `Real.deriv_analyticLowerGamma`,
  `Real.continuousOn_analyticLowerGamma_Ioi`, `Real.strictMonoOn_analyticLowerGamma_Ioi`,
  `Real.tendsto_analyticLowerGamma_atTop`: derivative $x^{s - 1} \mathrm{e}^{-x}$ (*DLMF* 8.8.9),
  continuity, strict monotonicity on $(0, \infty)$, and limit $\Gamma(s)$ at $+\infty$ for
  $s \notin -\mathbb{N}$.
* `Real.analyticLowerGamma_one`, `Real.analyticLowerGamma_one_of_nonneg`,
  `Real.analyticLowerGamma_neg_half_add_upper_of_pos`,
  `Real.analyticLowerGamma_neg_half_add_upper`, `Real.analyticLowerGamma_neg_half_lt_zero`,
  `Real.analyticLowerGamma_neg_half_one_lt_zero`,
  `Real.analyticLowerGamma_neg_half_one_ne_lowerIncompleteGamma`: exponential specialization at
  $s = 1$ and negative-shape evaluations at $s = -1 / 2$.

## References

* Gaetano Agazzotti, Jean-Philippe Aguilar, *Fast and explicit European option pricing under
  tempered stable processes*, arXiv:2510.01211 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Power-series definition, unconditional summability, and clamping -/

/-- The meromorphic power-series factor
`∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k))` of the lower incomplete Gamma function
(*NIST DLMF* 8.7.1). Converges unconditionally in `ℝ` for all `s, x : ℝ`, and is analytic in `x`
whenever `∀ k : ℕ, s + k ≠ 0`. -/
def analyticLowerGammaSeries (s x : ℝ) : ℝ :=
  ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k))

/-- Unfolding lemma for `Real.analyticLowerGammaSeries`. -/
theorem analyticLowerGammaSeries_def (s x : ℝ) :
    analyticLowerGammaSeries s x = ∑' k : ℕ, (-x) ^ k / ((k.factorial : ℝ) * (s + k)) := by rfl

/-- At `x = 0`, all `k ≥ 1` summands of `Real.analyticLowerGammaSeries` vanish, leaving `1 / s`. -/
@[simp, grind =]
theorem analyticLowerGammaSeries_zero_right (s : ℝ) :
    analyticLowerGammaSeries s 0 = 1 / s := by
  rw [analyticLowerGammaSeries_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- For `s ≠ 0`, `s * analyticLowerGammaSeries s 0 = 1`. -/
theorem mul_analyticLowerGammaSeries_zero_right {s : ℝ} (hs : s ≠ 0) :
    s * analyticLowerGammaSeries s 0 = 1 := by
  rw [analyticLowerGammaSeries_zero_right, mul_one_div_cancel hs]

/-- Unconditional summability of the power-series terms of `Real.analyticLowerGammaSeries` for
arbitrary `s, x : ℝ`. -/
theorem summable_analyticLowerGammaSeries_term (s x : ℝ) :
    Summable (fun k : ℕ ↦ (-x) ^ k / ((k.factorial : ℝ) * (s + k))) := by
  let N : ℕ := Nat.ceil (|s| + 1)
  rw [← summable_nat_add_iff N]
  have hexp : Summable (fun k : ℕ ↦ |x| ^ (k + N) / ((k + N).factorial : ℝ)) :=
    (summable_nat_add_iff N).2 (Real.summable_pow_div_factorial |x|)
  refine hexp.of_norm_bounded fun k ↦ ?_
  have hN : |s| + 1 ≤ (N : ℝ) := Nat.le_ceil (|s| + 1)
  have hm : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
  have hs_neg : -s ≤ |s| := neg_le_abs s
  have hsk : 1 ≤ s + ((k + N : ℕ) : ℝ) := by linarith
  have hfac : (0 : ℝ) < ((k + N).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + N))
  have hden_pos : (0 : ℝ) < ((k + N).factorial : ℝ) * (s + (k + N : ℕ)) :=
    mul_pos hfac (by linarith)
  have hden_ge : ((k + N).factorial : ℝ) ≤ ((k + N).factorial : ℝ) * (s + (k + N : ℕ)) :=
    le_mul_of_one_le_right hfac.le hsk
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) (k + N)) hfac hden_ge

/-- Convergent `HasSum` representation of `Real.analyticLowerGammaSeries s x`. -/
theorem hasSum_analyticLowerGammaSeries (s x : ℝ) :
    HasSum (fun k : ℕ ↦ (-x) ^ k / ((k.factorial : ℝ) * (s + k)))
      (analyticLowerGammaSeries s x) :=
  (summable_analyticLowerGammaSeries_term s x).hasSum

/-- Analytic continuation of the real lower incomplete Gamma function (*NIST DLMF* 8.7.1),
defined by `x ^ s * analyticLowerGammaSeries s x` for `0 < x` and clamped to `0` for `x ≤ 0`.
Agrees with `TauCeti.lowerIncompleteGamma s x` for `0 < s` and `0 ≤ x`, and extends the complement
identity `γ(s, x) + Γ(s, x) = Γ(s)` to all `s : ℝ` with `∀ k : ℕ, s + k ≠ 0` when `0 < x`. -/
def analyticLowerGamma (s x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x ^ s * analyticLowerGammaSeries s x

/-- Unfolding lemma for `Real.analyticLowerGamma`. -/
theorem analyticLowerGamma_def (s x : ℝ) :
    analyticLowerGamma s x = if x ≤ 0 then 0 else x ^ s * analyticLowerGammaSeries s x := by rfl

/-- For `x ≤ 0`, `Real.analyticLowerGamma s x = 0` by clamping. -/
@[simp, grind =]
theorem analyticLowerGamma_of_nonpos_right {s x : ℝ} (hx : x ≤ 0) :
    analyticLowerGamma s x = 0 := by
  rw [analyticLowerGamma_def, ite_eq_left hx]

/-- At `x = 0`, `Real.analyticLowerGamma s 0 = 0`. -/
@[grind =]
theorem analyticLowerGamma_zero_right (s : ℝ) : analyticLowerGamma s 0 = 0 :=
  analyticLowerGamma_of_nonpos_right le_rfl

/-- For `0 < x`, `Real.analyticLowerGamma s x = x ^ s * analyticLowerGammaSeries s x`. -/
theorem analyticLowerGamma_of_pos_right (s : ℝ) {x : ℝ} (hx : 0 < x) :
    analyticLowerGamma s x = x ^ s * analyticLowerGammaSeries s x := by
  rw [analyticLowerGamma_def, ite_eq_right (not_le.mpr hx)]

/-- Power-series `HasSum` expansion of `Real.analyticLowerGamma s x` for `0 < x` (*DLMF* 8.7.1). -/
theorem hasSum_analyticLowerGamma (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ x ^ s * ((-x) ^ k / ((k.factorial : ℝ) * (s + k))))
      (analyticLowerGamma s x) := by
  rw [analyticLowerGamma_of_pos_right s hx]
  exact (hasSum_analyticLowerGammaSeries s x).mul_left (x ^ s)

/-! ### Stepwise recurrence across `s ∉ -ℕ` -/

private lemma hasSum_exp_pow_div_factorial (y : ℝ) :
    HasSum (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp y

private lemma series_step_term_eq {s : ℝ} (x : ℝ) {k : ℕ} (hsk : s + (k + 1 : ℕ) ≠ 0) :
    s * ((-x) ^ (k + 1) / (((k + 1).factorial : ℝ) * (s + (k + 1 : ℕ)))) -
      (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) =
      x * ((-x) ^ k / ((k.factorial : ℝ) * (s + 1 + k))) := by
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac_succ : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hshift : s + 1 + (k : ℝ) = s + ((k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hfac_succ, hshift, pow_succ (-x) k]
  field_simp [hfac_ne, hk1_ne, hsk]
  push_cast
  ring

/-- Stepwise recurrence for the power-series factor `Real.analyticLowerGammaSeries`: for every
`s : ℝ` with `∀ k : ℕ, s + k ≠ 0` and every `x : ℝ`,
`x * analyticLowerGammaSeries (s + 1) x = s * analyticLowerGammaSeries s x - exp (-x)`. -/
theorem analyticLowerGammaSeries_add_one {s : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) (x : ℝ) :
    x * analyticLowerGammaSeries (s + 1) x =
      s * analyticLowerGammaSeries s x - Real.exp (-x) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  let d : ℕ → ℝ := fun m ↦
    s * ((-x) ^ m / ((m.factorial : ℝ) * (s + m))) - (-x) ^ m / (m.factorial : ℝ)
  have hd : HasSum d (s * analyticLowerGammaSeries s x - Real.exp (-x)) :=
    ((hasSum_analyticLowerGammaSeries s x).mul_left s).sub (hasSum_exp_pow_div_factorial (-x))
  have hd0 : d 0 = 0 := by
    dsimp only [d]
    simp [mul_inv_cancel₀ hs0]
  have hd_shift := (hasSum_nat_add_iff' 1).mpr hd
  simp only [Finset.range_one, Finset.sum_singleton, hd0, sub_zero] at hd_shift
  have hd_succ : (fun k : ℕ ↦ d (k + 1)) =
      fun k : ℕ ↦ x * ((-x) ^ k / ((k.factorial : ℝ) * (s + 1 + k))) := by
    ext k
    exact series_step_term_eq x (hs (k + 1))
  rw [hd_succ] at hd_shift
  exact ((hasSum_analyticLowerGammaSeries (s + 1) x).mul_left x).unique hd_shift

/-- Stepwise recurrence for `Real.analyticLowerGamma` (*NIST DLMF* 8.8.1): for every `s : ℝ`
avoiding the nonpositive integers (`∀ k : ℕ, s + k ≠ 0`) and every `0 < x`,
`analyticLowerGamma (s + 1) x = s * analyticLowerGamma s x - x ^ s * exp (-x)`. -/
theorem analyticLowerGamma_add_one {s x : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) (hx : 0 < x) :
    analyticLowerGamma (s + 1) x = s * analyticLowerGamma s x - x ^ s * Real.exp (-x) := by
  rw [analyticLowerGamma_of_pos_right (s + 1) hx, analyticLowerGamma_of_pos_right s hx,
    rpow_add hx s 1, rpow_one, mul_assoc, analyticLowerGammaSeries_add_one hs x]
  ring

/-! ### Agreement with `TauCeti.lowerIncompleteGamma` and scaled finite Laplace integrals -/

private lemma integral_Ioc_rpow_mul_pow_div_factorial {s x : ℝ} (hs : 0 < s) (hx : 0 < x)
    (k : ℕ) :
    (∫ t in Ioc 0 x, t ^ (s - 1) * ((-t) ^ k / (k.factorial : ℝ))) =
      x ^ s * ((-x) ^ k / ((k.factorial : ℝ) * (s + k))) := by
  have hsk_pos : 0 < s + (k : ℝ) := by positivity
  have hcongr :
      (∫ t in Ioc 0 x, t ^ (s - 1) * ((-t) ^ k / (k.factorial : ℝ))) =
        ∫ t in Ioc 0 x, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (s + k - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hneg : (-t) ^ k = (-1 : ℝ) ^ k * t ^ k := by rw [← mul_pow, neg_one_mul]
    rw [hneg, ← rpow_natCast t k, mul_div_assoc', mul_left_comm, ← rpow_add ht_pos]
    have hexp : s - 1 + (k : ℝ) = s + k - 1 := by ring
    rw [hexp]
    ring
  rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hx.le,
    integral_rpow (Or.inl (by linarith : -1 < s + (k : ℝ) - 1))]
  have hsub : s + (k : ℝ) - 1 + 1 = s + k := by ring
  rw [hsub, zero_rpow hsk_pos.ne', sub_zero, rpow_add hx s k, rpow_natCast]
  have hnegx : (-1 : ℝ) ^ k * x ^ k = (-x) ^ k := by rw [← mul_pow, neg_one_mul]
  rw [div_mul_div_comm, ← mul_assoc, mul_right_comm ((-1 : ℝ) ^ k) (x ^ s) (x ^ k),
    hnegx, mul_comm ((-x) ^ k) (x ^ s), mul_div_assoc]

/-- For `0 < s` and `0 ≤ x`, the power-series analytic continuation `Real.analyticLowerGamma s x`
agrees with the truncated Euler integral `TauCeti.lowerIncompleteGamma s x` (*NIST DLMF* 8.7.1). -/
theorem analyticLowerGamma_eq_lowerIncompleteGamma {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    analyticLowerGamma s x = TauCeti.lowerIncompleteGamma s x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [analyticLowerGamma_zero_right,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right s le_rfl]
  · let μ : Measure ℝ := volume.restrict (Ioc 0 x)
    let f : ℕ → ℝ → ℝ := fun k t ↦ t ^ (s - 1) * ((-t) ^ k / (k.factorial : ℝ))
    let bound : ℕ → ℝ → ℝ := fun k t ↦ t ^ (s - 1) * (x ^ k / (k.factorial : ℝ))
    have hcont_rpow : ContinuousOn (fun t : ℝ ↦ t ^ (s - 1)) (Ioc 0 x) := fun t ht ↦
      (continuousAt_rpow_const t (s - 1) (Or.inl ht.1.ne')).continuousWithinAt
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (f k) μ := fun k ↦ by
      refine (hcont_rpow.mul ?_).aestronglyMeasurable measurableSet_Ioc
      exact (((continuous_neg.pow k).div_const (k.factorial : ℝ))).continuousOn
    have hle : ∀ k : ℕ, ∀ᵐ t ∂μ, ‖f k t‖ ≤ bound k t := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_nonneg : 0 ≤ t := ht.1.le
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg ht_nonneg _), abs_div,
        abs_pow, abs_neg, abs_of_nonneg ht_nonneg, abs_of_pos hfac_pos]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht_nonneg ht.2 k) hfac_pos.le)
        (rpow_nonneg ht_nonneg _)
    have hsum_bound : ∀ᵐ t ∂μ, Summable (fun k : ℕ ↦ bound k t) :=
      Eventually.of_forall fun t ↦
        (Real.summable_pow_div_factorial x).mul_left (t ^ (s - 1))
    have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1)) (Ioc 0 x) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).1
    have hint_bound : Integrable (fun t : ℝ ↦ ∑' k : ℕ, bound k t) μ := by
      have heq : (fun t : ℝ ↦ ∑' k : ℕ, bound k t) =
          fun t : ℝ ↦ Real.exp x * t ^ (s - 1) := by
        ext t
        dsimp only [bound]
        rw [tsum_mul_left, (hasSum_exp_pow_div_factorial x).tsum_eq, mul_comm]
      rw [heq]
      exact hint_rpow.const_mul (Real.exp x)
    have hsum_f : ∀ᵐ t ∂μ, HasSum (fun k : ℕ ↦ f k t) (t ^ (s - 1) * Real.exp (-t)) :=
      Eventually.of_forall fun t ↦
        (hasSum_exp_pow_div_factorial (-t)).mul_left (t ^ (s - 1))
    have hint_sum :=
      hasSum_integral_of_dominated_convergence bound hmeas hle hsum_bound hint_bound hsum_f
    have hterm : (fun k : ℕ ↦ ∫ t, f k t ∂μ) =
        fun k : ℕ ↦ x ^ s * ((-x) ^ k / ((k.factorial : ℝ) * (s + k))) := by
      ext k
      exact integral_Ioc_rpow_mul_pow_div_factorial hs hx_pos k
    rw [hterm] at hint_sum
    have hlow : TauCeti.lowerIncompleteGamma s x = ∫ t, t ^ (s - 1) * Real.exp (-t) ∂μ := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le,
        intervalIntegral.integral_of_le hx_pos.le]
    rw [hlow]
    exact (hasSum_analyticLowerGamma s hx_pos).unique hint_sum

/-- For `0 < s`, `0 < lam`, and arbitrary `b : ℝ`, `t ^ (s - 1) * exp (-(lam * t))` is integrable
on `Set.Ioc 0 b`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioc {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(lam * t))) (Ioc 0 b) :=
  (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs hlam le_rfl).mono_set Ioc_subset_Ioi_self

/-- Scaled finite-interval Laplace integral in terms of `Real.analyticLowerGamma`
(*Gradshteyn–Ryzhik* 3.381.1): for `0 < s`, `0 < lam`, and `0 ≤ b`, the integral of
`t ^ (s - 1) * exp (-(lam * t))` on `Set.Ioc 0 b` equals
`lam ^ (-s) * analyticLowerGamma s (lam * b)`. -/
theorem integral_Ioc_rpow_mul_exp_neg_mul {s lam b : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    (hb : 0 ≤ b) :
    (∫ t in Ioc 0 b, t ^ (s - 1) * Real.exp (-(lam * t))) =
      lam ^ (-s) * analyticLowerGamma s (lam * b) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(lam * t))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hs hlam le_rfl
  have hsplit :
      (∫ t in Ioc 0 b, t ^ (s - 1) * Real.exp (-(lam * t))) +
        (∫ t in Ioi b, t ^ (s - 1) * Real.exp (-(lam * t))) =
        ∫ t in Ioi 0, t ^ (s - 1) * Real.exp (-(lam * t)) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hb)),
      Ioc_union_Ioi_eq_Ioi hb]
  rw [integral_Ioi_rpow_mul_exp_neg_mul s hlam hb,
    integral_Ioi_zero_rpow_mul_exp_neg_mul hs hlam] at hsplit
  have hcomp : analyticLowerGamma s (lam * b) + upperIncompleteGamma s (lam * b) = Gamma s := by
    rw [analyticLowerGamma_eq_lowerIncompleteGamma hs (mul_nonneg hlam.le hb)]
    exact lowerIncompleteGamma_add_upperIncompleteGamma hs (lam * b)
  rw [← hcomp, mul_add] at hsplit
  linarith

/-! ### Euler complement identity across all `s ∉ -ℕ` -/

private lemma analyticLowerGamma_add_upper_of_add_nat_pos (n : ℕ) {s x : ℝ}
    (hs : ∀ k : ℕ, s + k ≠ 0) (hpos : 0 < s + n) (hx : 0 < x) :
    analyticLowerGamma s x + upperIncompleteGamma s x = Gamma s := by
  induction n generalizing s with
  | zero =>
    have hs_pos : 0 < s := by simpa using hpos
    rw [analyticLowerGamma_eq_lowerIncompleteGamma hs_pos hx.le]
    exact lowerIncompleteGamma_add_upperIncompleteGamma hs_pos x
  | succ n ih =>
    have hs0 : s ≠ 0 := by simpa using hs 0
    have hs1 : ∀ k : ℕ, s + 1 + k ≠ 0 := fun k ↦ by
      have hk := hs (k + 1)
      rwa [Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm] at hk
    have hpos1 : 0 < s + 1 + n := by
      rwa [Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm] at hpos
    have hstep := ih hs1 hpos1
    rw [analyticLowerGamma_add_one hs hx, upperIncompleteGamma_add_one_of_pos_right s hx,
      Real.Gamma_add_one hs0] at hstep
    have hmul : s * (analyticLowerGamma s x + upperIncompleteGamma s x) = s * Gamma s := by
      linarith
    exact mul_left_cancel₀ hs0 hmul

/-- Meromorphic Euler complement identity (*NIST DLMF* 8.2.3, 8.7.3): for every `s : ℝ` avoiding
the nonpositive integers (`∀ k : ℕ, s + k ≠ 0`) and every `0 < x`,
`analyticLowerGamma s x + upperIncompleteGamma s x = Real.Gamma s`. -/
theorem analyticLowerGamma_add_upperIncompleteGamma {s x : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0)
    (hx : 0 < x) :
    analyticLowerGamma s x + upperIncompleteGamma s x = Gamma s := by
  let n : ℕ := Nat.ceil (-s) + 1
  have hle : -s ≤ (Nat.ceil (-s) : ℝ) := Nat.le_ceil (-s)
  have hpos : 0 < s + (n : ℝ) := by
    dsimp only [n]
    push_cast
    linarith
  exact analyticLowerGamma_add_upper_of_add_nat_pos n hs hpos hx

/-- Series decomposition of the upper incomplete Gamma function (*NIST DLMF* 8.7.3): for every
`s : ℝ` with `∀ k : ℕ, s + k ≠ 0` and every `0 < x`,
`upperIncompleteGamma s x = Real.Gamma s - analyticLowerGamma s x`. -/
theorem upperIncompleteGamma_eq_gamma_sub_analyticLowerGamma {s x : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0)
    (hx : 0 < x) :
    upperIncompleteGamma s x = Gamma s - analyticLowerGamma s x :=
  eq_sub_of_add_eq' (analyticLowerGamma_add_upperIncompleteGamma hs hx)

/-- Complement expression for `Real.analyticLowerGamma` across `s ∉ -ℕ` and `0 < x`:
`analyticLowerGamma s x = Real.Gamma s - upperIncompleteGamma s x`. -/
theorem analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma {s x : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0)
    (hx : 0 < x) :
    analyticLowerGamma s x = Gamma s - upperIncompleteGamma s x :=
  eq_sub_of_add_eq (analyticLowerGamma_add_upperIncompleteGamma hs hx)

/-- Strict upper bound `analyticLowerGamma s x < Real.Gamma s` for all `s ∉ -ℕ` and `0 < x`. -/
theorem analyticLowerGamma_lt_gamma {s x : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) (hx : 0 < x) :
    analyticLowerGamma s x < Gamma s := by
  have hpos : 0 < upperIncompleteGamma s x := upperIncompleteGamma_pos_of_pos_right hx
  linarith [analyticLowerGamma_add_upperIncompleteGamma hs hx]

/-! ### Derivatives, regularity, strict monotonicity, and tail limit on `(0, ∞)` -/

/-- Derivative of `Real.analyticLowerGamma s` on `(0, ∞)` (*NIST DLMF* 8.8.9): for every `s : ℝ`
with `∀ k : ℕ, s + k ≠ 0` and every `0 < x`,
`HasDerivAt (analyticLowerGamma s) (x ^ (s - 1) * exp (-x)) x`. -/
theorem hasDerivAt_analyticLowerGamma {s x : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) (hx : 0 < x) :
    HasDerivAt (analyticLowerGamma s) (x ^ (s - 1) * Real.exp (-x)) x := by
  have heq : analyticLowerGamma s =ᶠ[𝓝 x] fun y : ℝ ↦ Gamma s - upperIncompleteGamma s y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma hs hy
  have hd : HasDerivAt (fun y : ℝ ↦ Gamma s - upperIncompleteGamma s y)
      (x ^ (s - 1) * Real.exp (-x)) x := by
    simpa only [neg_neg] using (hasDerivAt_upperIncompleteGamma s hx).const_sub (Gamma s)
  exact hd.congr_of_eventuallyEq heq

/-- Pointwise `deriv` formula for `Real.analyticLowerGamma s` on `(0, ∞)`: for `∀ k : ℕ, s + k ≠ 0`
and `0 < x`, `deriv (analyticLowerGamma s) x = x ^ (s - 1) * exp (-x)`. -/
theorem deriv_analyticLowerGamma {s x : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) (hx : 0 < x) :
    deriv (analyticLowerGamma s) x = x ^ (s - 1) * Real.exp (-x) :=
  (hasDerivAt_analyticLowerGamma hs hx).deriv

/-- For every `s : ℝ` with `∀ k : ℕ, s + k ≠ 0`, `analyticLowerGamma s` is continuous on
`(0, ∞)`. -/
theorem continuousOn_analyticLowerGamma_Ioi {s : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) :
    ContinuousOn (analyticLowerGamma s) (Ioi 0) := fun _ hx ↦
  (hasDerivAt_analyticLowerGamma hs hx).continuousAt.continuousWithinAt

/-- For every `s : ℝ` with `∀ k : ℕ, s + k ≠ 0`, `analyticLowerGamma s` is strictly increasing on
`(0, ∞)` (even at negative non-integer shape parameters). -/
theorem strictMonoOn_analyticLowerGamma_Ioi {s : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) :
    StrictMonoOn (analyticLowerGamma s) (Ioi 0) := by
  intro a ha b hb hab
  rw [analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma hs ha,
    analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma hs hb]
  exact sub_lt_sub_left (strictAntiOn_upperIncompleteGamma_Ioi s ha hb hab) (Gamma s)

/-- As `x → +∞`, `analyticLowerGamma s x → Real.Gamma s` for every `s ∉ -ℕ`. -/
theorem tendsto_analyticLowerGamma_atTop {s : ℝ} (hs : ∀ k : ℕ, s + k ≠ 0) :
    Tendsto (analyticLowerGamma s) atTop (𝓝 (Gamma s)) := by
  have heq : analyticLowerGamma s =ᶠ[atTop] fun x : ℝ ↦ Gamma s - upperIncompleteGamma s x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact analyticLowerGamma_eq_gamma_sub_upperIncompleteGamma hs hx
  have ht : Tendsto (fun x : ℝ ↦ Gamma s - upperIncompleteGamma s x) atTop (𝓝 (Gamma s)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_upperIncompleteGamma_atTop s)
  exact ht.congr' heq.symm

/-! ### Special values and negative-shape evaluations -/

/-- At shape `s = 1` and `0 ≤ x`, `analyticLowerGamma 1 x = 1 - exp (-x)`. -/
theorem analyticLowerGamma_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    analyticLowerGamma 1 x = 1 - Real.exp (-x) := by
  rw [analyticLowerGamma_eq_lowerIncompleteGamma zero_lt_one hx,
    TauCeti.lowerIncompleteGamma_one hx]

/-- At shape `s = 1` and `0 < x`, `analyticLowerGamma 1 x = 1 - exp (-x)`. -/
theorem analyticLowerGamma_one {x : ℝ} (hx : 0 < x) :
    analyticLowerGamma 1 x = 1 - Real.exp (-x) :=
  analyticLowerGamma_one_of_nonneg hx.le

private lemma neg_half_add_nat_ne_zero (k : ℕ) : (-1 / 2 : ℝ) + (k : ℝ) ≠ 0 := by
  intro h
  have h2 : ((2 * k : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hk : 2 * k = 1 := Nat.cast_injective h2
  omega

/-- Negative-shape complement identity at `s = -1 / 2` and `0 < x`:
`analyticLowerGamma (-1 / 2) x + upperIncompleteGamma (-1 / 2) x = -2 * √π`. -/
theorem analyticLowerGamma_neg_half_add_upper_of_pos {x : ℝ} (hx : 0 < x) :
    analyticLowerGamma (-1 / 2) x + upperIncompleteGamma (-1 / 2) x =
      -2 * Real.sqrt Real.pi := by
  rw [analyticLowerGamma_add_upperIncompleteGamma neg_half_add_nat_ne_zero hx]
  have hrec := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hhalf, Real.Gamma_one_half_eq] at hrec
  linarith

/-- Negative-shape complement identity at `s = -1 / 2` and `x = 1`:
`analyticLowerGamma (-1 / 2) 1 + upperIncompleteGamma (-1 / 2) 1 = -2 * √π`. -/
theorem analyticLowerGamma_neg_half_add_upper :
    analyticLowerGamma (-1 / 2) 1 + upperIncompleteGamma (-1 / 2) 1 = -2 * Real.sqrt Real.pi :=
  analyticLowerGamma_neg_half_add_upper_of_pos zero_lt_one

/-- At the negative half-integer shape `s = -1 / 2` and `0 < x`, `analyticLowerGamma (-1 / 2) x`
is strictly negative. -/
theorem analyticLowerGamma_neg_half_lt_zero {x : ℝ} (hx : 0 < x) :
    analyticLowerGamma (-1 / 2) x < 0 := by
  have hup : 0 < upperIncompleteGamma (-1 / 2) x :=
    upperIncompleteGamma_pos_of_pos_right hx
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  linarith [analyticLowerGamma_neg_half_add_upper_of_pos hx]

/-- At the negative half-integer shape `s = -1 / 2` and `x = 1`, `analyticLowerGamma (-1 / 2) 1`
is strictly negative. -/
theorem analyticLowerGamma_neg_half_one_lt_zero :
    analyticLowerGamma (-1 / 2) 1 < 0 :=
  analyticLowerGamma_neg_half_lt_zero zero_lt_one

/-- At `(s, x) = (-1 / 2, 1)`, `Real.analyticLowerGamma` differs from the
positive-shape-clamped `TauCeti.lowerIncompleteGamma`. -/
theorem analyticLowerGamma_neg_half_one_ne_lowerIncompleteGamma :
    analyticLowerGamma (-1 / 2) 1 ≠ TauCeti.lowerIncompleteGamma (-1 / 2) 1 := by
  rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_left (by norm_num : (-1 / 2 : ℝ) ≤ 0) 1]
  exact analyticLowerGamma_neg_half_one_lt_zero.ne

end Real

end

end
