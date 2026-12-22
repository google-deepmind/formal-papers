module

public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Positivity

/-!
# Power-Law Descent Recurrences, Stochastic Threshold Complexity, and Bounded Indicator Expectations

Deterministic power-law, linear, and superlinear scalar descent recurrences, bounded indicator
expectation bounds, and conditional-expectation high-probability threshold complexity bounds
(generalized Richtárik–Takáč theory) for first-order and stochastic optimization:

1. **Deterministic recurrences**: inverse-power convexity jump
   $u^{-\zeta} + \zeta (u - v) u^{-(1 + \zeta)} \le v^{-\zeta}$, anchored and universal sublinear
   rates for $\gamma \Delta_k^{1 + \zeta} \le \Delta_k - \Delta_{k + 1}$ ($\zeta > 0$) and their
   quadratic ($\zeta = 1$) specializations, linear rates ($\zeta = 0$) with automatic contraction
   $\gamma \le 1$, and superlinear-regime one-step bounds for $\gamma u^p \le u - v$.
2. **Bounded indicator expectations**: upper bound
   $\int_S X\,\mathrm{d}\mu \le \int X\,\mathrm{d}\mu$
   and lower bounds $\int X\,\mathrm{d}\mu - C_0 \min(\delta, 1) \le \int_S X\,\mathrm{d}\mu$,
   $\int X\,\mathrm{d}\mu - C_0 \delta \le \int_S X\,\mathrm{d}\mu$, and
   $\int X\,\mathrm{d}\mu - C_0 \sqrt{\delta} \le \int_S X\,\mathrm{d}\mu$ when
   $0 \le X \le C_0$ a.e. and $\mu(S) \ge 1 - \delta$.
3. **Conditional threshold complexity (generalized Richtárik–Takáč)**: upper-threshold truncation
   `Optimization.truncAbove`, one-step power-law and geometric/exponential contraction of
   $\theta_k = \mathbb{E}[\mathrm{truncAbove}_\varepsilon(\Delta_k)]$, and two-phase
   high-probability bounds $\mathbb{P}(\Delta_k < \varepsilon) \ge 1 - \rho$ and
   $\mathbb{P}(\Delta_k \le \varepsilon) \ge 1 - \rho$ with $\varepsilon \le D_0$, unit-scale
   ($\gamma = 1$), and quadratic ($\zeta = 1$) specializations.
4. **Witnesses and sharpness counterexample**: nontrivial stochastic witness on `Bool` with a
   strictly increasing filtration, and a Markovian counterexample on `Fin 50` showing that
   unconditional expectation descent does not imply the high-probability threshold bound.

## Main declarations

- **Deterministic recurrences**: `Optimization.inv_rpow_add_mul_le_inv_rpow`,
  `Optimization.inv_rpow_add_mul_le_inv_rpow_of_sub_ge`,
  `Optimization.inv_rpow_add_le_inv_rpow_of_power_descent`,
  `Optimization.power_descent_le_anchored`, `Optimization.power_descent_le_universal`,
  `Optimization.quad_descent_le_anchored`, `Optimization.quad_descent_le_universal`,
  `Optimization.le_one_of_linear_descent`, `Optimization.linear_descent_le_pow`,
  `Optimization.linear_descent_le_exp`, `Optimization.superlinear_step_add_rpow_le`,
  `Optimization.superlinear_step_le_div`.
- **Bounded indicator expectations**: `Optimization.integral_indicator_le_integral_of_nonneg`,
  `Optimization.integral_sub_mul_min_le_integral_indicator`,
  `Optimization.integral_sub_mul_le_integral_indicator`,
  `Optimization.integral_sub_mul_sqrt_le_integral_indicator`.
- **Truncation and stochastic complexity**: `Optimization.truncAbove`,
  `Optimization.truncAbove_def`, `Optimization.truncAbove_of_le`, `Optimization.truncAbove_of_lt`,
  `Optimization.truncAbove_eq_zero_iff`, `Optimization.truncAbove_nonneg`,
  `Optimization.truncAbove_nonneg_of_nonneg`, `Optimization.truncAbove_le_self`,
  `Optimization.truncAbove_eq_indicator`, `Optimization.integral_truncAbove_power_descent_step`,
  `Optimization.integral_truncAbove_linear_descent_step`,
  `Optimization.integral_truncAbove_exp_descent_step`,
  `Optimization.prob_lt_ge_of_condExp_power_descent`,
  `Optimization.prob_le_ge_of_condExp_power_descent`,
  `Optimization.prob_lt_ge_of_condExp_power_descent_of_le`,
  `Optimization.prob_le_ge_of_condExp_power_descent_of_le`,
  `Optimization.prob_le_ge_of_condExp_power_descent_unit`,
  `Optimization.prob_le_ge_of_condExp_quad_descent`,
  `Optimization.prob_le_ge_of_condExp_quad_descent_of_le`.
- **Witnesses**: `Optimization.exists_condExp_power_descent_witness`,
  `Optimization.exists_unconditional_power_descent_counterexample`.

## References

* Philip Trautmann, Daniel Walter, *A fast Primal-Dual-Active-Jump method for minimization in
  $\operatorname{BV}((0,T);\mathbb{R}^d)$*, arXiv:2106.00633 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Optimization

open MeasureTheory Filter

/-! ### Deterministic power-law, linear, and superlinear descent recurrences -/

/-- One-step inverse-power convexity inequality: for `ζ > 0`, `u > 0`, and `v > 0`,
`u ^ (-ζ) + ζ * (u - v) * u ^ (-(1 + ζ)) ≤ v ^ (-ζ)`. -/
theorem inv_rpow_add_mul_le_inv_rpow {ζ u v : ℝ} (hζ : 0 < ζ) (hu : 0 < u) (hv : 0 < v) :
    u ^ (-ζ) + ζ * (u - v) * u ^ (-(1 + ζ)) ≤ v ^ (-ζ) := by
  have hx : 0 < v / u := div_pos hv hu
  have hlog : 1 - v / u ≤ -Real.log (v / u) := by linarith [Real.log_le_sub_one_of_pos hx]
  have hmul : ζ * (1 - v / u) ≤ Real.log ((v / u) ^ (-ζ)) := by rw [Real.log_rpow hx]; nlinarith
  have hexp : 1 + ζ * (1 - v / u) ≤ (v / u) ^ (-ζ) := by
    calc 1 + ζ * (1 - v / u) ≤ 1 + Real.log ((v / u) ^ (-ζ)) := by linarith
      _ ≤ Real.exp (Real.log ((v / u) ^ (-ζ))) := by
          linarith [Real.add_one_le_exp (Real.log ((v / u) ^ (-ζ)))]
      _ = (v / u) ^ (-ζ) := Real.exp_log (Real.rpow_pos_of_pos hx (-ζ))
  have hu_pow_pos : 0 < u ^ (-ζ) := Real.rpow_pos_of_pos hu (-ζ)
  have hscaled := mul_le_mul_of_nonneg_left hexp hu_pow_pos.le
  have hlhs : u ^ (-ζ) * (1 + ζ * (1 - v / u)) = u ^ (-ζ) + ζ * (u - v) * u ^ (-(1 + ζ)) := by
    have hsplit : u ^ (-(1 + ζ)) = u ^ (-ζ) / u := by
      rw [show -(1 + ζ) = -ζ - 1 by ring, Real.rpow_sub hu, Real.rpow_one]
    rw [hsplit]; field_simp [hu.ne']
  have hrhs : u ^ (-ζ) * (v / u) ^ (-ζ) = v ^ (-ζ) := by
    rw [Real.div_rpow hv.le hu.le (-ζ)]; field_simp [hu_pow_pos.ne']
  linarith

/-- One-step inverse-power jump from power-law descent: if `ζ > 0`, `γ ≥ 0`, `u ≥ 0`, `v > 0`, and
`γ * u ^ (1 + ζ) ≤ u - v`, then `u ^ (-ζ) + ζ * γ ≤ v ^ (-ζ)`. -/
theorem inv_rpow_add_mul_le_inv_rpow_of_sub_ge {ζ γ u v : ℝ} (hζ : 0 < ζ) (hγ : 0 ≤ γ)
    (hu : 0 ≤ u) (hv : 0 < v) (hstep : γ * u ^ (1 + ζ) ≤ u - v) :
    u ^ (-ζ) + ζ * γ ≤ v ^ (-ζ) := by
  have hu_pos : 0 < u := by linarith [mul_nonneg hγ (Real.rpow_nonneg hu (1 + ζ))]
  have hbase := inv_rpow_add_mul_le_inv_rpow hζ hu_pos hv
  have hpow_pos : 0 < u ^ (-(1 + ζ)) := Real.rpow_pos_of_pos hu_pos (-(1 + ζ))
  have hcancel : u ^ (1 + ζ) * u ^ (-(1 + ζ)) = 1 := by
    rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
  have hmul : ζ * γ ≤ ζ * (u - v) * u ^ (-(1 + ζ)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hζ.le) hpow_pos.le
    calc ζ * γ = ζ * γ * (u ^ (1 + ζ) * u ^ (-(1 + ζ))) := by rw [hcancel, mul_one]
      _ = ζ * (γ * u ^ (1 + ζ)) * u ^ (-(1 + ζ)) := by ring
      _ ≤ ζ * (u - v) * u ^ (-(1 + ζ)) := h1
  linarith

private lemma antitone_of_power_descent {ζ γ : ℝ} (hγ : 0 ≤ γ) {k₀ : ℕ} {Δ : ℕ → ℝ}
    (hΔ : ∀ k ≥ k₀, 0 ≤ Δ k) (hstep : ∀ k ≥ k₀, γ * (Δ k) ^ (1 + ζ) ≤ Δ k - Δ (k + 1)) :
    ∀ {m n : ℕ}, k₀ ≤ m → m ≤ n → Δ n ≤ Δ m := by
  intro m n hm hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hge : k₀ ≤ m + d := by omega
    have hnonneg : 0 ≤ γ * (Δ (m + d)) ^ (1 + ζ) := mul_nonneg hγ (Real.rpow_nonneg (hΔ _ hge) _)
    exact (show Δ (m + d + 1) ≤ Δ (m + d) by linarith [hstep (m + d) hge]).trans
      (ih (Nat.le_add_right m d))

/-- Telescoping inverse-power lower bound for a power-law descent recurrence: if `ζ > 0`, `γ ≥ 0`,
`Δ j ≥ 0` and `γ * (Δ j) ^ (1 + ζ) ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, and `Δ k > 0` for `k ≥ k₀`,
then `(Δ k₀) ^ (-ζ) + ζ * γ * (k - k₀ : ℕ) ≤ (Δ k) ^ (-ζ)`. -/
theorem inv_rpow_add_le_inv_rpow_of_power_descent {ζ γ : ℝ} (hζ : 0 < ζ) (hγ : 0 ≤ γ) {k₀ k : ℕ}
    {Δ : ℕ → ℝ} (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j)
    (hstep : ∀ j ≥ k₀, γ * (Δ j) ^ (1 + ζ) ≤ Δ j - Δ (j + 1)) (hk : k₀ ≤ k) (hpos : 0 < Δ k) :
    (Δ k₀) ^ (-ζ) + ζ * γ * (k - k₀ : ℕ) ≤ (Δ k) ^ (-ζ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih =>
    have hge : k₀ ≤ k₀ + n := Nat.le_add_right k₀ n
    have hpos_n := hpos.trans_le (antitone_of_power_descent hγ hΔ hstep hge (Nat.le_succ _))
    have hih := ih hge hpos_n
    have hj := inv_rpow_add_mul_le_inv_rpow_of_sub_ge hζ hγ (hΔ _ hge) hpos (hstep (k₀ + n) hge)
    push_cast; linarith

/-- Anchored sublinear rate for a power-law descent recurrence: if `ζ > 0`, `γ ≥ 0`, `Δ j ≥ 0`,
and `γ * (Δ j) ^ (1 + ζ) ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, then for every `k ≥ k₀`,
`Δ k ≤ Δ k₀ / (1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ)) ^ (1 / ζ)`. -/
theorem power_descent_le_anchored {ζ γ : ℝ} (hζ : 0 < ζ) (hγ : 0 ≤ γ) {k₀ k : ℕ} {Δ : ℕ → ℝ}
    (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j) (hstep : ∀ j ≥ k₀, γ * (Δ j) ^ (1 + ζ) ≤ Δ j - Δ (j + 1))
    (hk : k₀ ≤ k) :
    Δ k ≤ Δ k₀ / (1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ)) ^ (1 / ζ) := by
  have hΔ0 : 0 ≤ Δ k₀ := hΔ k₀ le_rfl
  have hden_base_pos : 0 < 1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ) := by
    linarith [show 0 ≤ ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ) by positivity]
  have hden_pos : 0 < (1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ)) ^ (1 / ζ) :=
    Real.rpow_pos_of_pos hden_base_pos _
  rcases eq_or_lt_of_le (hΔ k hk) with hzero | hpos
  · rw [← hzero]; exact div_nonneg hΔ0 hden_pos.le
  · have hpos0 : 0 < Δ k₀ := hpos.trans_le (antitone_of_power_descent hγ hΔ hstep le_rfl hk)
    have htele := inv_rpow_add_le_inv_rpow_of_power_descent hζ hγ hΔ hstep hk hpos
    have h0_pos : 0 < (Δ k₀) ^ ζ := Real.rpow_pos_of_pos hpos0 ζ
    have hmul := mul_le_mul_of_nonneg_left htele h0_pos.le
    have hcancel : (Δ k₀) ^ ζ * (Δ k₀) ^ (-ζ) = 1 := by
      rw [← Real.rpow_add hpos0, add_neg_cancel, Real.rpow_zero]
    have hratio : (Δ k₀) ^ ζ * (Δ k) ^ (-ζ) = (Δ k₀ / Δ k) ^ ζ := by
      rw [Real.div_rpow hpos0.le hpos.le ζ, Real.rpow_neg hpos.le, div_eq_mul_inv]
    have hle_pow : 1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ) ≤ (Δ k₀ / Δ k) ^ ζ := by
      have hlhs : (Δ k₀) ^ ζ * ((Δ k₀) ^ (-ζ) + ζ * γ * (k - k₀ : ℕ)) =
          1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ) := by
        calc (Δ k₀) ^ ζ * ((Δ k₀) ^ (-ζ) + ζ * γ * (k - k₀ : ℕ))
            = (Δ k₀) ^ ζ * (Δ k₀) ^ (-ζ) + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ) := by ring
          _ = 1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ) := by rw [hcancel]
      linarith
    have hpow_inv : (1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ)) ^ (1 / ζ) ≤ Δ k₀ / Δ k := by
      calc (1 + ζ * γ * (Δ k₀) ^ ζ * (k - k₀ : ℕ)) ^ (1 / ζ)
          ≤ ((Δ k₀ / Δ k) ^ ζ) ^ (1 / ζ) :=
            Real.rpow_le_rpow hden_base_pos.le hle_pow (by positivity)
        _ = Δ k₀ / Δ k := by
            rw [← Real.rpow_mul (div_pos hpos0 hpos).le, mul_one_div_cancel hζ.ne', Real.rpow_one]
    rw [le_div_iff₀ hden_pos]; rw [le_div_iff₀ hpos] at hpow_inv; linarith

/-- Universal initial-gap-free rate for a power-law descent recurrence: if `ζ > 0`, `γ > 0`,
`Δ j ≥ 0`, and `γ * (Δ j) ^ (1 + ζ) ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, then for every `k > k₀`,
`Δ k ≤ 1 / (ζ * γ * (k - k₀ : ℕ)) ^ (1 / ζ)`. -/
theorem power_descent_le_universal {ζ γ : ℝ} (hζ : 0 < ζ) (hγ : 0 < γ) {k₀ k : ℕ} {Δ : ℕ → ℝ}
    (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j) (hstep : ∀ j ≥ k₀, γ * (Δ j) ^ (1 + ζ) ≤ Δ j - Δ (j + 1))
    (hk : k₀ < k) : Δ k ≤ 1 / (ζ * γ * (k - k₀ : ℕ)) ^ (1 / ζ) := by
  have hsub_pos : (0 : ℝ) < (k - k₀ : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hbase_pos : 0 < ζ * γ * (k - k₀ : ℕ) := by positivity
  have hden_pos : 0 < (ζ * γ * (k - k₀ : ℕ)) ^ (1 / ζ) := Real.rpow_pos_of_pos hbase_pos _
  rcases eq_or_lt_of_le (hΔ k hk.le) with hzero | hpos
  · rw [← hzero]; positivity
  · have hpos0 : 0 < Δ k₀ := hpos.trans_le (antitone_of_power_descent hγ.le hΔ hstep le_rfl hk.le)
    have htele := inv_rpow_add_le_inv_rpow_of_power_descent hζ hγ.le hΔ hstep hk.le hpos
    have h0_pos : 0 < (Δ k₀) ^ (-ζ) := Real.rpow_pos_of_pos hpos0 (-ζ)
    have hle_pow : ζ * γ * (k - k₀ : ℕ) ≤ (1 / Δ k) ^ ζ := by
      have hrhs : (Δ k) ^ (-ζ) = (1 / Δ k) ^ ζ := by
        rw [Real.rpow_neg hpos.le, one_div, Real.inv_rpow hpos.le]
      linarith
    have hpow_inv : (ζ * γ * (k - k₀ : ℕ)) ^ (1 / ζ) ≤ 1 / Δ k := by
      calc (ζ * γ * (k - k₀ : ℕ)) ^ (1 / ζ)
          ≤ ((1 / Δ k) ^ ζ) ^ (1 / ζ) := Real.rpow_le_rpow hbase_pos.le hle_pow (by positivity)
        _ = 1 / Δ k := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hζ.ne', Real.rpow_one]
    rw [le_div_iff₀ hden_pos]; rw [le_div_iff₀ hpos] at hpow_inv; linarith

/-- Anchored quadratic descent specialization (`ζ = 1`): if `γ ≥ 0`, `Δ j ≥ 0`, and
`γ * (Δ j) ^ 2 ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, then for every `k ≥ k₀`,
`Δ k ≤ Δ k₀ / (1 + γ * Δ k₀ * (k - k₀ : ℕ))`. -/
theorem quad_descent_le_anchored {γ : ℝ} (hγ : 0 ≤ γ) {k₀ k : ℕ} {Δ : ℕ → ℝ}
    (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j) (hstep : ∀ j ≥ k₀, γ * (Δ j) ^ 2 ≤ Δ j - Δ (j + 1)) (hk : k₀ ≤ k) :
    Δ k ≤ Δ k₀ / (1 + γ * Δ k₀ * (k - k₀ : ℕ)) := by
  have hstep' : ∀ j ≥ k₀, γ * (Δ j) ^ ((1 : ℝ) + 1) ≤ Δ j - Δ (j + 1) := fun j hj ↦ by
    rw [show (Δ j) ^ ((1 : ℝ) + 1) = (Δ j) ^ 2 by norm_num]; exact hstep j hj
  simpa using power_descent_le_anchored (ζ := 1) one_pos hγ hΔ hstep' hk

/-- Universal quadratic descent specialization (`ζ = 1`): if `γ > 0`, `Δ j ≥ 0`, and
`γ * (Δ j) ^ 2 ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, then for every `k > k₀`,
`Δ k ≤ 1 / (γ * (k - k₀ : ℕ))`. -/
theorem quad_descent_le_universal {γ : ℝ} (hγ : 0 < γ) {k₀ k : ℕ} {Δ : ℕ → ℝ}
    (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j) (hstep : ∀ j ≥ k₀, γ * (Δ j) ^ 2 ≤ Δ j - Δ (j + 1)) (hk : k₀ < k) :
    Δ k ≤ 1 / (γ * (k - k₀ : ℕ)) := by
  have hstep' : ∀ j ≥ k₀, γ * (Δ j) ^ ((1 : ℝ) + 1) ≤ Δ j - Δ (j + 1) := fun j hj ↦ by
    rw [show (Δ j) ^ ((1 : ℝ) + 1) = (Δ j) ^ 2 by norm_num]; exact hstep j hj
  simpa using power_descent_le_universal (ζ := 1) one_pos hγ hΔ hstep' hk

/-- Automatic contraction bound for a linear descent recurrence: if `Δ j ≥ 0` and
`γ * Δ j ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, and `Δ k₀ > 0`, then `γ ≤ 1`. -/
theorem le_one_of_linear_descent {γ : ℝ} {k₀ : ℕ} {Δ : ℕ → ℝ} (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j)
    (hstep : ∀ j ≥ k₀, γ * Δ j ≤ Δ j - Δ (j + 1)) (hpos : 0 < Δ k₀) : γ ≤ 1 := by
  nlinarith [hstep k₀ le_rfl, hΔ (k₀ + 1) (Nat.le_succ k₀)]

private lemma zero_of_linear_descent_zero {γ : ℝ} {k₀ : ℕ} {Δ : ℕ → ℝ} (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j)
    (hstep : ∀ j ≥ k₀, γ * Δ j ≤ Δ j - Δ (j + 1)) (hzero : Δ k₀ = 0) :
    ∀ k ≥ k₀, Δ k = 0 := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    have hge : k₀ ≤ k₀ + n := Nat.le_add_right k₀ n
    have h1 := hstep (k₀ + n) hge
    have h2 := hΔ (k₀ + n + 1) (by omega)
    rw [ih hge] at h1; rw [← add_assoc]; linarith

/-- Geometric rate for a linear descent recurrence (`ζ = 0`): if `Δ j ≥ 0` and
`γ * Δ j ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, then for all `k ≥ k₀`,
`Δ k ≤ (1 - γ) ^ (k - k₀) * Δ k₀`. -/
theorem linear_descent_le_pow {γ : ℝ} {k₀ k : ℕ} {Δ : ℕ → ℝ} (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j)
    (hstep : ∀ j ≥ k₀, γ * Δ j ≤ Δ j - Δ (j + 1)) (hk : k₀ ≤ k) :
    Δ k ≤ (1 - γ) ^ (k - k₀) * Δ k₀ := by
  rcases eq_or_lt_of_le (hΔ k₀ le_rfl) with hzero | hpos
  · rw [zero_of_linear_descent_zero hΔ hstep hzero.symm k hk, ← hzero, mul_zero]
  · have hγ1 : γ ≤ 1 := le_one_of_linear_descent hΔ hstep hpos
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]
    induction n with
    | zero => simp
    | succ n ih =>
      have hge : k₀ ≤ k₀ + n := Nat.le_add_right k₀ n
      have hrec : Δ (k₀ + n + 1) ≤ (1 - γ) * Δ (k₀ + n) := by linarith [hstep (k₀ + n) hge]
      rw [← add_assoc]
      calc Δ (k₀ + n + 1) ≤ (1 - γ) * Δ (k₀ + n) := hrec
        _ ≤ (1 - γ) * ((1 - γ) ^ n * Δ k₀) := mul_le_mul_of_nonneg_left (ih hge) (by linarith)
        _ = (1 - γ) ^ (n + 1) * Δ k₀ := by ring

/-- Exponential rate for a linear descent recurrence (`ζ = 0`): if `Δ j ≥ 0` and
`γ * Δ j ≤ Δ j - Δ (j + 1)` for all `j ≥ k₀`, then for all `k ≥ k₀`,
`Δ k ≤ Real.exp (-γ * (k - k₀ : ℕ)) * Δ k₀`. -/
theorem linear_descent_le_exp {γ : ℝ} {k₀ k : ℕ} {Δ : ℕ → ℝ} (hΔ : ∀ j ≥ k₀, 0 ≤ Δ j)
    (hstep : ∀ j ≥ k₀, γ * Δ j ≤ Δ j - Δ (j + 1)) (hk : k₀ ≤ k) :
    Δ k ≤ Real.exp (-γ * (k - k₀ : ℕ)) * Δ k₀ := by
  rcases eq_or_lt_of_le (hΔ k₀ le_rfl) with hzero | hpos
  · rw [zero_of_linear_descent_zero hΔ hstep hzero.symm k hk, ← hzero, mul_zero]
  · have hγ1 : γ ≤ 1 := le_one_of_linear_descent hΔ hstep hpos
    have hpow := linear_descent_le_pow hΔ hstep hk
    have h2 : (1 - γ) ^ (k - k₀) ≤ (Real.exp (-γ)) ^ (k - k₀) :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ)]) (k - k₀)
    have h3 : (Real.exp (-γ)) ^ (k - k₀) = Real.exp (-γ * (k - k₀ : ℕ)) := by
      rw [← Real.exp_natCast_mul, mul_comm]
    calc Δ k ≤ (1 - γ) ^ (k - k₀) * Δ k₀ := hpow
      _ ≤ Real.exp (-γ * (k - k₀ : ℕ)) * Δ k₀ := by
          rw [← h3]; exact mul_le_mul_of_nonneg_right h2 hpos.le

/-- Guard-free multiplicative one-step bound for power-law descent with exponent `p ≥ 0` (in
particular the superlinear regime `p ∈ (0, 1)`): if `u ≥ 0`, `v ≥ 0`, `γ ≥ 0`, `p ≥ 0`, and
`γ * u ^ p ≤ u - v`, then `v + γ * v ^ p ≤ u`. -/
theorem superlinear_step_add_rpow_le {u v γ p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hγ : 0 ≤ γ)
    (hp : 0 ≤ p) (hstep : γ * u ^ p ≤ u - v) : v + γ * v ^ p ≤ u := by
  have hv_le_u : v ≤ u := by linarith [mul_nonneg hγ (Real.rpow_nonneg hu p)]
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hv_le_u hp) hγ]

/-- Fractional one-step bound for power-law descent with exponent `p ≥ 0` (in particular the
superlinear regime `p ∈ (0, 1)`): if `u ≥ 0`, `v > 0`, `γ ≥ 0`, `p ≥ 0`, and `γ * u ^ p ≤ u - v`,
then `v ≤ u / (1 + γ * v ^ (p - 1))`. -/
theorem superlinear_step_le_div {u v γ p : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hγ : 0 ≤ γ)
    (hp : 0 ≤ p) (hstep : γ * u ^ p ≤ u - v) : v ≤ u / (1 + γ * v ^ (p - 1)) := by
  have hadd := superlinear_step_add_rpow_le hu hv.le hγ hp hstep
  have hden_pos : 0 < 1 + γ * v ^ (p - 1) := by
    linarith [mul_nonneg hγ (Real.rpow_nonneg hv.le (p - 1))]
  rw [le_div_iff₀ hden_pos]
  have hprod : v * (1 + γ * v ^ (p - 1)) = v + γ * v ^ p := by
    rw [Real.rpow_sub hv, Real.rpow_one]; field_simp [hv.ne']
  linarith

/-! ### Bounded indicator expectation bounds -/

/-- Upper bound for the expectation of an indicator of a nonnegative integrable random variable. -/
theorem integral_indicator_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {S : Set Ω} (hX_nonneg : 0 ≤ᵐ[μ] X) (hX_int : Integrable X μ)
    (hS : MeasurableSet S) : ∫ ω, S.indicator X ω ∂μ ≤ ∫ ω, X ω ∂μ := by
  refine integral_mono_ae (hX_int.indicator hS) hX_int ?_
  filter_upwards [hX_nonneg] with ω hω
  have hω' : 0 ≤ X ω := hω
  by_cases h : ω ∈ S <;> simp [Set.indicator, h, hω']

section BoundedIndicator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {C₀ δ : ℝ} {S : Set Ω}

private lemma nonneg_of_ae_bounds (hX_nonneg : 0 ≤ᵐ[μ] X) (hX_le : X ≤ᵐ[μ] fun _ ↦ C₀) :
    0 ≤ C₀ := by
  have hne : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨ω, h1, h2⟩ := (hX_nonneg.and hX_le).exists
  exact h1.trans h2

/-- Tight lower bound for the expectation of a bounded nonnegative random variable restricted to a
high-probability measurable event `S`: if `0 ≤ X ≤ C₀` a.e. and `1 - δ ≤ μ.real S`, then
`∫ ω, X ω ∂μ - C₀ * min δ 1 ≤ ∫ ω, S.indicator X ω ∂μ`. -/
theorem integral_sub_mul_min_le_integral_indicator (hX_int : Integrable X μ)
    (hX_nonneg : 0 ≤ᵐ[μ] X) (hX_le : X ≤ᵐ[μ] fun _ ↦ C₀) (hS : MeasurableSet S)
    (hδ : 1 - δ ≤ μ.real S) : ∫ ω, X ω ∂μ - C₀ * min δ 1 ≤ ∫ ω, S.indicator X ω ∂μ := by
  have hC₀ : 0 ≤ C₀ := nonneg_of_ae_bounds hX_nonneg hX_le
  have hsplit : ∫ ω, S.indicator X ω ∂μ + ∫ ω, Sᶜ.indicator X ω ∂μ = ∫ ω, X ω ∂μ := by
    rw [← integral_add (hX_int.indicator hS) (hX_int.indicator hS.compl)]
    congr 1 with ω; by_cases h : ω ∈ S <;> simp [Set.indicator, h]
  have hcompl_le : ∫ ω, Sᶜ.indicator X ω ∂μ ≤ C₀ * μ.real Sᶜ := by
    calc ∫ ω, Sᶜ.indicator X ω ∂μ = ∫ ω in Sᶜ, X ω ∂μ := integral_indicator hS.compl
      _ ≤ ∫ _ in Sᶜ, C₀ ∂μ :=
          setIntegral_mono_ae_restrict hX_int.integrableOn integrableOn_const
            (ae_restrict_of_ae hX_le)
      _ = C₀ * μ.real Sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hmeas_compl : μ.real Sᶜ ≤ min δ 1 := by
    rw [probReal_compl_eq_one_sub hS]
    exact le_min (by linarith) (by linarith [measureReal_nonneg (μ := μ) (s := S)])
  linarith [mul_le_mul_of_nonneg_left hmeas_compl hC₀]

/-- Linear-in-`δ` lower bound for the expectation of a bounded nonnegative random variable
restricted to a high-probability event `S`: `∫ ω, X ω ∂μ - C₀ * δ ≤ ∫ ω, S.indicator X ω ∂μ`. -/
theorem integral_sub_mul_le_integral_indicator (hX_int : Integrable X μ) (hX_nonneg : 0 ≤ᵐ[μ] X)
    (hX_le : X ≤ᵐ[μ] fun _ ↦ C₀) (hS : MeasurableSet S) (hδ : 1 - δ ≤ μ.real S) :
    ∫ ω, X ω ∂μ - C₀ * δ ≤ ∫ ω, S.indicator X ω ∂μ := by
  have hC₀ : 0 ≤ C₀ := nonneg_of_ae_bounds hX_nonneg hX_le
  have hmin := integral_sub_mul_min_le_integral_indicator hX_int hX_nonneg hX_le hS hδ
  linarith [mul_le_mul_of_nonneg_left (min_le_left δ 1) hC₀]

/-- Square-root-in-`δ` lower bound for the expectation of a bounded nonnegative random variable
restricted to a high-probability event `S`:
`∫ ω, X ω ∂μ - C₀ * Real.sqrt δ ≤ ∫ ω, S.indicator X ω ∂μ`. -/
theorem integral_sub_mul_sqrt_le_integral_indicator (hX_int : Integrable X μ)
    (hX_nonneg : 0 ≤ᵐ[μ] X) (hX_le : X ≤ᵐ[μ] fun _ ↦ C₀) (hS : MeasurableSet S)
    (hδ : 1 - δ ≤ μ.real S) : ∫ ω, X ω ∂μ - C₀ * Real.sqrt δ ≤ ∫ ω, S.indicator X ω ∂μ := by
  have hC₀ : 0 ≤ C₀ := nonneg_of_ae_bounds hX_nonneg hX_le
  have hδ_nonneg : 0 ≤ δ := by
    linarith [probReal_compl_eq_one_sub (μ := μ) hS, measureReal_nonneg (μ := μ) (s := Sᶜ)]
  have hmin_le_sqrt : min δ 1 ≤ Real.sqrt δ := by
    rcases le_total δ 1 with hle | hge
    · rw [min_eq_left hle]
      calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_nonneg).symm
        _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt (by nlinarith)
    · rw [min_eq_right hge]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hge
  have hmin := integral_sub_mul_min_le_integral_indicator hX_int hX_nonneg hX_le hS hδ
  linarith [mul_le_mul_of_nonneg_left hmin_le_sqrt hC₀]

end BoundedIndicator

/-! ### Upper-threshold truncation and stochastic conditional threshold complexity -/

/-- Upper-threshold truncation of a real scalar: retains `x` when `ε ≤ x` and zeroes values
strictly below `ε`. -/
noncomputable def truncAbove (ε x : ℝ) : ℝ := if ε ≤ x then x else 0

theorem truncAbove_def (ε x : ℝ) : truncAbove ε x = if ε ≤ x then x else 0 := rfl

@[simp, grind =]
theorem truncAbove_of_le {ε x : ℝ} (h : ε ≤ x) : truncAbove ε x = x := by simp [truncAbove, h]

@[simp, grind =]
theorem truncAbove_of_lt {ε x : ℝ} (h : x < ε) : truncAbove ε x = 0 := by
  simp [truncAbove, not_le.mpr h]

@[simp, grind =]
theorem truncAbove_eq_zero_iff {ε x : ℝ} (hε : 0 < ε) : truncAbove ε x = 0 ↔ x < ε := by
  by_cases h : ε ≤ x
  · rw [truncAbove_of_le h]; exact ⟨fun hx ↦ by linarith, fun hx ↦ (not_lt.mpr h hx).elim⟩
  · have hlt : x < ε := lt_of_not_ge h
    rw [truncAbove_of_lt hlt]; exact ⟨fun _ ↦ hlt, fun _ ↦ rfl⟩

theorem truncAbove_nonneg {ε x : ℝ} (hε : 0 ≤ ε) : 0 ≤ truncAbove ε x := by
  by_cases h : ε ≤ x
  · rw [truncAbove_of_le h]; exact hε.trans h
  · rw [truncAbove_of_lt (lt_of_not_ge h)]

theorem truncAbove_nonneg_of_nonneg {ε x : ℝ} (hx : 0 ≤ x) : 0 ≤ truncAbove ε x := by
  by_cases h : ε ≤ x
  · rwa [truncAbove_of_le h]
  · rw [truncAbove_of_lt (lt_of_not_ge h)]

theorem truncAbove_le_self {ε x : ℝ} (hx : 0 ≤ x) : truncAbove ε x ≤ x := by
  by_cases h : ε ≤ x
  · rw [truncAbove_of_le h]
  · rw [truncAbove_of_lt (lt_of_not_ge h)]; exact hx

theorem truncAbove_eq_indicator {Ω : Type*} (ε : ℝ) (f : Ω → ℝ) :
    (fun ω ↦ truncAbove ε (f ω)) = {ω | ε ≤ f ω}.indicator f := by
  ext ω; by_cases h : ε ≤ f ω <;> simp [truncAbove, Set.indicator, h]

private lemma integrable_rpow_of_condExp_power_descent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℝ} {k₀ k : ℕ} {γ ζ : ℝ}
    (hAdapt : StronglyAdapted ℱ Δ) (hInt : ∀ j, Integrable (Δ j) μ) (hNonneg : ∀ j, 0 ≤ᵐ[μ] Δ j)
    (hγ : 0 < γ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hk : k₀ ≤ k) : Integrable (fun ω ↦ (Δ k ω) ^ (1 + ζ)) μ := by
  have hmeas_Δ : Measurable (Δ k) := ((hAdapt k).mono (ℱ.le k)).measurable
  have hmeas_pow : AEStronglyMeasurable (fun ω ↦ γ * (Δ k ω) ^ (1 + ζ)) μ :=
    ((hmeas_Δ.pow_const (1 + ζ)).const_mul γ).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ Δ k ω - μ[Δ (k + 1) | ℱ k] ω) μ :=
    (hInt k).sub integrable_condExp
  have hbound : ∀ᵐ ω ∂μ, ‖γ * (Δ k ω) ^ (1 + ζ)‖ ≤ Δ k ω - μ[Δ (k + 1) | ℱ k] ω := by
    filter_upwards [hNonneg k, hDesc k hk] with ω hω hω_desc
    rw [Real.norm_of_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hω _))]; linarith
  have hint_mul := hdom.mono' hmeas_pow hbound
  have heq : (fun ω ↦ (Δ k ω) ^ (1 + ζ)) = fun ω ↦ γ⁻¹ * (γ * (Δ k ω) ^ (1 + ζ)) := by
    ext ω; field_simp [hγ.ne']
  rw [heq]; exact hint_mul.const_mul γ⁻¹

private lemma integrable_truncAbove_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℝ} {k₀ k : ℕ} {γ ζ ε : ℝ}
    (hAdapt : StronglyAdapted ℱ Δ) (hInt : ∀ j, Integrable (Δ j) μ) (hNonneg : ∀ j, 0 ≤ᵐ[μ] Δ j)
    (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hk : k₀ ≤ k) : Integrable (fun ω ↦ (truncAbove ε (Δ k ω)) ^ (1 + ζ)) μ := by
  have hSk : MeasurableSet {ω | ε ≤ Δ k ω} :=
    ℱ.le k _ (measurableSet_Ici.preimage (hAdapt k).measurable)
  have hbase := integrable_rpow_of_condExp_power_descent hAdapt hInt hNonneg hγ hDesc hk
  have heq : (fun ω ↦ (truncAbove ε (Δ k ω)) ^ (1 + ζ)) =
      {ω | ε ≤ Δ k ω}.indicator (fun ω ↦ (Δ k ω) ^ (1 + ζ)) := by
    ext ω; by_cases h : ε ≤ Δ k ω
    · simp [Set.indicator, h]
    · simp [Set.indicator, h, truncAbove_of_lt (lt_of_not_ge h),
        Real.zero_rpow (by linarith : (1 : ℝ) + ζ ≠ 0)]
  rw [heq]; exact hbase.indicator hSk

section StochasticComplexity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℝ} {k₀ k : ℕ} {γ ζ D₀ ε ρ : ℝ}
  (hAdapt : StronglyAdapted ℱ Δ) (hInt : ∀ j, Integrable (Δ j) μ)
  (hNonneg : ∀ j, 0 ≤ᵐ[μ] Δ j) (hMono : ∀ j ≥ k₀, Δ (j + 1) ≤ᵐ[μ] Δ j)

include hAdapt hInt hNonneg hMono

private lemma integral_truncAbove_sub_mul_integral_rpow_le (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hk : k₀ ≤ k) :
    ∫ ω, truncAbove ε (Δ (k + 1) ω) ∂μ ≤
      (∫ ω, truncAbove ε (Δ k ω) ∂μ) - γ * ∫ ω, (truncAbove ε (Δ k ω)) ^ (1 + ζ) ∂μ := by
  set S_k : Set Ω := {ω | ε ≤ Δ k ω}
  have hSk_ℱ : MeasurableSet[ℱ k] S_k := measurableSet_Ici.preimage (hAdapt k).measurable
  have hSk : MeasurableSet S_k := ℱ.le k S_k hSk_ℱ
  have hSnext : MeasurableSet {ω | ε ≤ Δ (k + 1) ω} :=
    ℱ.le (k + 1) _ (measurableSet_Ici.preimage (hAdapt (k + 1)).measurable)
  have hint_trunc_next : Integrable (fun ω ↦ truncAbove ε (Δ (k + 1) ω)) μ := by
    rw [truncAbove_eq_indicator]; exact (hInt (k + 1)).indicator hSnext
  have hle_ind : (fun ω ↦ truncAbove ε (Δ (k + 1) ω)) ≤ᵐ[μ] S_k.indicator (Δ (k + 1)) := by
    filter_upwards [hNonneg (k + 1), hMono k hk] with ω hω_nonneg hω_mono
    by_cases hmem : ω ∈ S_k
    · rw [Set.indicator_of_mem hmem]; exact truncAbove_le_self hω_nonneg
    · rw [Set.indicator_of_notMem hmem,
        truncAbove_of_lt (lt_of_le_of_lt hω_mono (lt_of_not_ge hmem))]
  have hint_rpow := integrable_rpow_of_condExp_power_descent hAdapt hInt hNonneg hγ hDesc hk
  have hint_rhs : Integrable (fun ω ↦ Δ k ω - γ * (Δ k ω) ^ (1 + ζ)) μ :=
    (hInt k).sub (hint_rpow.const_mul γ)
  have hstep1 : ∫ ω, truncAbove ε (Δ (k + 1) ω) ∂μ ≤ ∫ ω in S_k, Δ (k + 1) ω ∂μ := by
    rw [← integral_indicator hSk]
    exact integral_mono_ae hint_trunc_next ((hInt (k + 1)).indicator hSk) hle_ind
  have hstep2 : ∫ ω in S_k, Δ (k + 1) ω ∂μ = ∫ ω in S_k, μ[Δ (k + 1) | ℱ k] ω ∂μ :=
    (setIntegral_condExp (ℱ.le k) (hInt (k + 1)) hSk_ℱ).symm
  have hstep3 : ∫ ω in S_k, μ[Δ (k + 1) | ℱ k] ω ∂μ ≤
      ∫ ω in S_k, (Δ k ω - γ * (Δ k ω) ^ (1 + ζ)) ∂μ :=
    setIntegral_mono_ae_restrict integrable_condExp.integrableOn hint_rhs.integrableOn
      (ae_restrict_of_ae (hDesc k hk))
  have hstep4 : ∫ ω in S_k, (Δ k ω - γ * (Δ k ω) ^ (1 + ζ)) ∂μ =
      (∫ ω, truncAbove ε (Δ k ω) ∂μ) - γ * ∫ ω, (truncAbove ε (Δ k ω)) ^ (1 + ζ) ∂μ := by
    rw [integral_sub (hInt k).integrableOn (hint_rpow.const_mul γ).integrableOn,
      integral_const_mul, ← integral_indicator hSk, ← integral_indicator hSk,
      ← truncAbove_eq_indicator]
    refine congrArg (fun t ↦ (∫ ω, truncAbove ε (Δ k ω) ∂μ) - γ * t)
      (congrArg (fun g ↦ ∫ ω, g ω ∂μ) (funext fun ω ↦ ?_))
    by_cases hmem : ω ∈ S_k
    · simp only [Set.indicator_of_mem hmem, truncAbove_of_le hmem]
    · simp only [Set.indicator_of_notMem hmem, truncAbove_of_lt (lt_of_not_ge hmem),
        Real.zero_rpow (by linarith : (1 : ℝ) + ζ ≠ 0)]
  linarith

/-- One-step power-law descent for the truncated expectation
`θ k := ∫ ω, truncAbove ε (Δ k ω) ∂μ`: `θ (k + 1) ≤ θ k - γ * (θ k) ^ (1 + ζ)`. -/
theorem integral_truncAbove_power_descent_step (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hε : 0 < ε) (hk : k₀ ≤ k) :
    ∫ ω, truncAbove ε (Δ (k + 1) ω) ∂μ ≤
      (∫ ω, truncAbove ε (Δ k ω) ∂μ) - γ * (∫ ω, truncAbove ε (Δ k ω) ∂μ) ^ (1 + ζ) := by
  have hmain :=
    integral_truncAbove_sub_mul_integral_rpow_le (ε := ε) hAdapt hInt hNonneg hMono hγ hζ hDesc hk
  have hSk : MeasurableSet {ω | ε ≤ Δ k ω} :=
    ℱ.le k _ (measurableSet_Ici.preimage (hAdapt k).measurable)
  have hint_trunc : Integrable (fun ω ↦ truncAbove ε (Δ k ω)) μ := by
    rw [truncAbove_eq_indicator]; exact (hInt k).indicator hSk
  have hint_rpow := integrable_truncAbove_rpow (ε := ε) hAdapt hInt hNonneg hγ hζ hDesc hk
  have hjensen : (∫ ω, truncAbove ε (Δ k ω) ∂μ) ^ (1 + ζ) ≤
      ∫ ω, (truncAbove ε (Δ k ω)) ^ (1 + ζ) ∂μ :=
    (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 + ζ)).map_integral_le
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : (0 : ℝ) ≤ 1 + ζ)).continuousOn
      isClosed_Ici (Eventually.of_forall fun ω ↦ truncAbove_nonneg hε.le) hint_trunc hint_rpow
  linarith [mul_le_mul_of_nonneg_left hjensen hγ.le]

/-- One-step geometric contraction for the truncated expectation
`θ k := ∫ ω, truncAbove ε (Δ k ω) ∂μ`: `θ (k + 1) ≤ (1 - γ * ε ^ ζ) * θ k`. -/
theorem integral_truncAbove_linear_descent_step (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hε : 0 < ε) (hk : k₀ ≤ k) :
    ∫ ω, truncAbove ε (Δ (k + 1) ω) ∂μ ≤ (1 - γ * ε ^ ζ) * ∫ ω, truncAbove ε (Δ k ω) ∂μ := by
  have hmain :=
    integral_truncAbove_sub_mul_integral_rpow_le (ε := ε) hAdapt hInt hNonneg hMono hγ hζ hDesc hk
  have hSk : MeasurableSet {ω | ε ≤ Δ k ω} :=
    ℱ.le k _ (measurableSet_Ici.preimage (hAdapt k).measurable)
  have hint_trunc : Integrable (fun ω ↦ truncAbove ε (Δ k ω)) μ := by
    rw [truncAbove_eq_indicator]; exact (hInt k).indicator hSk
  have hint_rpow := integrable_truncAbove_rpow (ε := ε) hAdapt hInt hNonneg hγ hζ hDesc hk
  have hpt : ∀ ω, ε ^ ζ * truncAbove ε (Δ k ω) ≤ (truncAbove ε (Δ k ω)) ^ (1 + ζ) := by
    intro ω
    by_cases h : ε ≤ Δ k ω
    · rw [truncAbove_of_le h]
      have hpos : 0 < Δ k ω := hε.trans_le h
      calc ε ^ ζ * Δ k ω ≤ (Δ k ω) ^ ζ * Δ k ω :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hε.le h hζ.le) hpos.le
        _ = (Δ k ω) ^ (1 + ζ) := by rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
    · rw [truncAbove_of_lt (lt_of_not_ge h), mul_zero,
        Real.zero_rpow (by linarith : (1 : ℝ) + ζ ≠ 0)]
  have hint_le : ε ^ ζ * ∫ ω, truncAbove ε (Δ k ω) ∂μ ≤
      ∫ ω, (truncAbove ε (Δ k ω)) ^ (1 + ζ) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono (hint_trunc.const_mul (ε ^ ζ)) hint_rpow hpt
  linarith [mul_le_mul_of_nonneg_left hint_le hγ.le]

/-- One-step exponential contraction for the truncated expectation
`θ k := ∫ ω, truncAbove ε (Δ k ω) ∂μ`: `θ (k + 1) ≤ Real.exp (-γ * ε ^ ζ) * θ k`. -/
theorem integral_truncAbove_exp_descent_step (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hε : 0 < ε) (hk : k₀ ≤ k) :
    ∫ ω, truncAbove ε (Δ (k + 1) ω) ∂μ ≤ Real.exp (-γ * ε ^ ζ) * ∫ ω, truncAbove ε (Δ k ω) ∂μ := by
  have hlin := integral_truncAbove_linear_descent_step hAdapt hInt hNonneg hMono hγ hζ hDesc hε hk
  have hθk_nonneg : 0 ≤ ∫ ω, truncAbove ε (Δ k ω) ∂μ :=
    integral_nonneg fun ω ↦ truncAbove_nonneg hε.le
  rcases eq_or_lt_of_le hθk_nonneg with hzero | hpos
  · rw [← hzero, mul_zero] at hlin ⊢; exact hlin
  · linarith [mul_le_mul_of_nonneg_right (show 1 - γ * ε ^ ζ ≤ Real.exp (-γ * ε ^ ζ) by
      linarith [Real.add_one_le_exp (-γ * ε ^ ζ)]) hpos.le]

/-- Generalized Richtárik–Takáč high-probability threshold complexity theorem (strict event
`Δ k ω < ε`): under conditional power-law descent `μ[Δ (j + 1) | ℱ j] ≤ᵐ Δ j - γ * (Δ j) ^ (1 + ζ)`
(`γ, ζ > 0`) for `j ≥ k₀` and `∫ ω, Δ k₀ ω ∂μ ≤ D₀` (`D₀ > 0`), any `ε > 0`, `ρ ∈ (0, 1)`, and
`k ≥ k₀ + max 0 ((ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ)) + 1 + (1 / (γ * ε ^ ζ)) * Real.log (1 / ρ)`
satisfies `1 - ρ ≤ μ.real {ω | Δ k ω < ε}`. -/
theorem prob_lt_ge_of_condExp_power_descent (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hD₀_pos : 0 < D₀) (hD₀ : ∫ ω, Δ k₀ ω ∂μ ≤ D₀) (hε : 0 < ε) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k₀ : ℝ) + max 0 ((ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ)) + 1 +
      (1 / (γ * ε ^ ζ)) * Real.log (1 / ρ) ≤ (k : ℝ)) :
    1 - ρ ≤ μ.real {ω | Δ k ω < ε} := by
  set θ : ℕ → ℝ := fun j ↦ ∫ ω, truncAbove ε (Δ j ω) ∂μ
  have hθ_nonneg : ∀ j ≥ k₀, 0 ≤ θ j := fun j _ ↦ integral_nonneg fun ω ↦ truncAbove_nonneg hε.le
  have hθ_pow : ∀ j ≥ k₀, γ * (θ j) ^ (1 + ζ) ≤ θ j - θ (j + 1) := fun j hj ↦ by
    linarith [integral_truncAbove_power_descent_step hAdapt hInt hNonneg hMono hγ hζ hDesc hε hj]
  have hθ_lin : ∀ j ≥ k₀, (γ * ε ^ ζ) * θ j ≤ θ j - θ (j + 1) := fun j hj ↦ by
    linarith [integral_truncAbove_linear_descent_step hAdapt hInt hNonneg hMono hγ hζ hDesc hε hj]
  have hθ0_le : θ k₀ ≤ D₀ := by
    have hSk0 : MeasurableSet {ω | ε ≤ Δ k₀ ω} :=
      ℱ.le k₀ _ (measurableSet_Ici.preimage (hAdapt k₀).measurable)
    refine (show θ k₀ ≤ ∫ ω, Δ k₀ ω ∂μ by
      change ∫ ω, truncAbove ε (Δ k₀ ω) ∂μ ≤ ∫ ω, Δ k₀ ω ∂μ
      rw [truncAbove_eq_indicator]
      exact integral_indicator_le_integral_of_nonneg (hNonneg k₀) (hInt k₀) hSk0).trans hD₀
  set K₁ : ℝ := max 0 ((ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ))
  set n₁ : ℕ := Nat.ceil K₁
  set k₁ : ℕ := k₀ + n₁
  have hn₁_ge : K₁ ≤ (n₁ : ℝ) := Nat.le_ceil K₁
  have hn₁_lt : (n₁ : ℝ) < K₁ + 1 := Nat.ceil_lt_add_one (le_max_left _ _)
  have hθk₁_le : θ k₁ ≤ ε := by
    rcases eq_or_lt_of_le (hθ_nonneg k₁ (Nat.le_add_right k₀ n₁)) with hzero | hpos
    · rw [← hzero]; exact hε.le
    · have hpos0 : 0 < θ k₀ :=
        hpos.trans_le (antitone_of_power_descent hγ.le hθ_nonneg hθ_pow le_rfl
          (Nat.le_add_right k₀ n₁))
      have htele := inv_rpow_add_le_inv_rpow_of_power_descent hζ hγ.le hθ_nonneg hθ_pow
        (Nat.le_add_right k₀ n₁) hpos
      rw [Nat.add_sub_cancel_left] at htele
      have hD₀_inv : D₀ ^ (-ζ) ≤ (θ k₀) ^ (-ζ) := by
        rw [Real.rpow_neg hD₀_pos.le, Real.rpow_neg hpos0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpos0 ζ) (Real.rpow_le_rpow hpos0.le hθ0_le hζ.le)
      have hK₁_ge : (ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ) ≤ (n₁ : ℝ) :=
        (le_max_right _ _).trans hn₁_ge
      rw [div_le_iff₀ (mul_pos hζ hγ)] at hK₁_ge
      have hinv_le : ε ^ (-ζ) ≤ (θ k₁) ^ (-ζ) := by linarith
      rw [Real.rpow_neg hε.le, Real.rpow_neg hpos.le] at hinv_le
      have hpow_le : (θ k₁) ^ ζ ≤ ε ^ ζ :=
        (inv_le_inv₀ (Real.rpow_pos_of_pos hε ζ) (Real.rpow_pos_of_pos hpos ζ)).mp hinv_le
      calc θ k₁ = ((θ k₁) ^ ζ) ^ (1 / ζ) := by
            rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hζ.ne', Real.rpow_one]
        _ ≤ (ε ^ ζ) ^ (1 / ζ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hpos.le ζ) hpow_le (by positivity)
        _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hζ.ne', Real.rpow_one]
  have hlog_pos : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ.1 hρ.2)
  have hγe_pos : 0 < γ * ε ^ ζ := mul_pos hγ (Real.rpow_pos_of_pos hε ζ)
  have hk₁_le_k : k₁ ≤ k := by
    have : (k₁ : ℝ) ≤ (k : ℝ) := by
      have : 0 < (1 / (γ * ε ^ ζ)) * Real.log (1 / ρ) := by positivity
      push_cast [k₁]; linarith
    exact_mod_cast this
  have hphase2 : (1 / (γ * ε ^ ζ)) * Real.log (1 / ρ) ≤ ((k - k₁ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk₁_le_k]; push_cast [k₁]; linarith
  have hθk_le_exp := linear_descent_le_exp
    (fun j hj ↦ hθ_nonneg j ((Nat.le_add_right k₀ n₁).trans hj))
    (fun j hj ↦ hθ_lin j ((Nat.le_add_right k₀ n₁).trans hj)) hk₁_le_k
  have hexp_le : Real.exp (-(γ * ε ^ ζ) * ((k - k₁ : ℕ) : ℝ)) ≤ ρ := by
    have hprod := mul_le_mul_of_nonneg_left hphase2 hγe_pos.le
    rw [← mul_assoc, mul_one_div_cancel hγe_pos.ne', one_mul, one_div, Real.log_inv] at hprod
    calc Real.exp (-(γ * ε ^ ζ) * ((k - k₁ : ℕ) : ℝ)) ≤ Real.exp (Real.log ρ) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ρ := Real.exp_log hρ.1
  have hθk_le : θ k ≤ ρ * ε :=
    hθk_le_exp.trans ((mul_le_mul_of_nonneg_right hexp_le
      (hθ_nonneg k₁ (Nat.le_add_right k₀ n₁))).trans (mul_le_mul_of_nonneg_left hθk₁_le hρ.1.le))
  have hSk : MeasurableSet {ω | ε ≤ Δ k ω} :=
    ℱ.le k _ (measurableSet_Ici.preimage (hAdapt k).measurable)
  have hint_trunc_k : Integrable (fun ω ↦ truncAbove ε (Δ k ω)) μ := by
    rw [truncAbove_eq_indicator]; exact (hInt k).indicator hSk
  have hset_eq : {ω | ε ≤ Δ k ω} = {ω | ε ≤ truncAbove ε (Δ k ω)} := by
    ext ω; by_cases h : ε ≤ Δ k ω
    · simp [h]
    · simp [h, truncAbove_of_lt (lt_of_not_ge h), not_le.mpr hε]
  have hmarkov : ε * μ.real {ω | ε ≤ Δ k ω} ≤ θ k := by
    rw [hset_eq]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ truncAbove_nonneg hε.le)
      hint_trunc_k ε
  have hprob_ge : μ.real {ω | ε ≤ Δ k ω} ≤ ρ :=
    le_of_mul_le_mul_left (by linarith : ε * μ.real {ω | ε ≤ Δ k ω} ≤ ε * ρ) hε
  have hcompl : {ω | Δ k ω < ε} = {ω | ε ≤ Δ k ω}ᶜ := by
    ext ω; simp [Set.mem_compl_iff, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hSk]; linarith

/-- Generalized Richtárik–Takáč high-probability threshold complexity theorem (non-strict event
`Δ k ω ≤ ε`). -/
theorem prob_le_ge_of_condExp_power_descent (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hD₀_pos : 0 < D₀) (hD₀ : ∫ ω, Δ k₀ ω ∂μ ≤ D₀) (hε : 0 < ε) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k₀ : ℝ) + max 0 ((ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ)) + 1 +
      (1 / (γ * ε ^ ζ)) * Real.log (1 / ρ) ≤ (k : ℝ)) :
    1 - ρ ≤ μ.real {ω | Δ k ω ≤ ε} :=
  (prob_lt_ge_of_condExp_power_descent hAdapt hInt hNonneg hMono hγ hζ hDesc hD₀_pos hD₀ hε hρ
    hk).trans (measureReal_mono fun _ (hω : Δ k _ < ε) ↦ hω.le)

/-- Generalized Richtárik–Takáč complexity theorem when `ε ≤ D₀` (strict event `Δ k ω < ε`),
eliminating the `max 0` term. -/
theorem prob_lt_ge_of_condExp_power_descent_of_le (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hD₀ : ∫ ω, Δ k₀ ω ∂μ ≤ D₀) (hε : 0 < ε) (hεD₀ : ε ≤ D₀) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k₀ : ℝ) + (ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ) + 1 +
      (1 / (γ * ε ^ ζ)) * Real.log (1 / ρ) ≤ (k : ℝ)) :
    1 - ρ ≤ μ.real {ω | Δ k ω < ε} := by
  have hnonneg : 0 ≤ (ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ) :=
    div_nonneg (by linarith [Real.rpow_le_rpow_of_nonpos hε hεD₀ (by linarith : -ζ ≤ 0)])
      (mul_pos hζ hγ).le
  rw [← max_eq_right hnonneg] at hk
  exact prob_lt_ge_of_condExp_power_descent hAdapt hInt hNonneg hMono hγ hζ hDesc
    (hε.trans_le hεD₀) hD₀ hε hρ hk

/-- Generalized Richtárik–Takáč complexity theorem when `ε ≤ D₀` (non-strict event
`Δ k ω ≤ ε`). -/
theorem prob_le_ge_of_condExp_power_descent_of_le (hγ : 0 < γ) (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ (1 + ζ))
    (hD₀ : ∫ ω, Δ k₀ ω ∂μ ≤ D₀) (hε : 0 < ε) (hεD₀ : ε ≤ D₀) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k₀ : ℝ) + (ε ^ (-ζ) - D₀ ^ (-ζ)) / (ζ * γ) + 1 +
      (1 / (γ * ε ^ ζ)) * Real.log (1 / ρ) ≤ (k : ℝ)) :
    1 - ρ ≤ μ.real {ω | Δ k ω ≤ ε} :=
  (prob_lt_ge_of_condExp_power_descent_of_le hAdapt hInt hNonneg hMono hγ hζ hDesc hD₀ hε hεD₀ hρ
    hk).trans (measureReal_mono fun _ (hω : Δ k _ < ε) ↦ hω.le)

/-- Unit-normalized (`γ = 1`) Richtárik–Takáč complexity theorem (non-strict event
`Δ k ω ≤ ε`). -/
theorem prob_le_ge_of_condExp_power_descent_unit (hζ : 0 < ζ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - (Δ j ω) ^ (1 + ζ))
    (hD₀_pos : 0 < D₀) (hD₀ : ∫ ω, Δ k₀ ω ∂μ ≤ D₀) (hε : 0 < ε) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k₀ : ℝ) + max 0 ((ε ^ (-ζ) - D₀ ^ (-ζ)) / ζ) + 1 +
      (1 / ε ^ ζ) * Real.log (1 / ρ) ≤ (k : ℝ)) :
    1 - ρ ≤ μ.real {ω | Δ k ω ≤ ε} :=
  prob_le_ge_of_condExp_power_descent (γ := 1) hAdapt hInt hNonneg hMono one_pos hζ
    (fun j hj ↦ by simpa using hDesc j hj) hD₀_pos hD₀ hε hρ (by simpa using hk)

/-- Quadratic (`ζ = 1`) conditional-expectation complexity theorem (non-strict event
`Δ k ω ≤ ε`). -/
theorem prob_le_ge_of_condExp_quad_descent (hγ : 0 < γ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ 2)
    (hD₀_pos : 0 < D₀) (hD₀ : ∫ ω, Δ k₀ ω ∂μ ≤ D₀) (hε : 0 < ε) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k₀ : ℝ) + max 0 ((1 / γ) * (1 / ε - 1 / D₀)) + 1 +
      (1 / (γ * ε)) * Real.log (1 / ρ) ≤ (k : ℝ)) :
    1 - ρ ≤ μ.real {ω | Δ k ω ≤ ε} := by
  refine prob_le_ge_of_condExp_power_descent (ζ := 1) hAdapt hInt hNonneg hMono hγ one_pos
    (fun j hj ↦ ?_) hD₀_pos hD₀ hε hρ ?_
  · filter_upwards [hDesc j hj] with ω hω
    rwa [show (Δ j ω) ^ ((1 : ℝ) + 1) = (Δ j ω) ^ 2 by norm_num]
  · have hrew : (ε ^ (-(1 : ℝ)) - D₀ ^ (-(1 : ℝ))) / (1 * γ) = (1 / γ) * (1 / ε - 1 / D₀) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one, one_mul, one_div, one_div, one_div]; ring
    rwa [hrew, Real.rpow_one]

/-- Quadratic (`ζ = 1`) conditional-expectation complexity theorem when `ε ≤ D₀` (non-strict event
`Δ k ω ≤ ε`), in the form `k ≥ k₀ + (1 / (γ * ε)) * (1 + Real.log (1 / ρ)) + 1 - 1 / (γ * D₀)`. -/
theorem prob_le_ge_of_condExp_quad_descent_of_le (hγ : 0 < γ)
    (hDesc : ∀ j ≥ k₀, μ[Δ (j + 1) | ℱ j] ≤ᵐ[μ] fun ω ↦ Δ j ω - γ * (Δ j ω) ^ 2)
    (hD₀ : ∫ ω, Δ k₀ ω ∂μ ≤ D₀) (hε : 0 < ε) (hεD₀ : ε ≤ D₀) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k₀ : ℝ) + (1 / (γ * ε)) * (1 + Real.log (1 / ρ)) + 1 - 1 / (γ * D₀) ≤ (k : ℝ)) :
    1 - ρ ≤ μ.real {ω | Δ k ω ≤ ε} := by
  have hD₀_pos : 0 < D₀ := hε.trans_le hεD₀
  have hnonneg : 0 ≤ (1 / γ) * (1 / ε - 1 / D₀) :=
    mul_nonneg (by positivity) (by linarith [one_div_le_one_div_of_le hε hεD₀])
  refine prob_le_ge_of_condExp_quad_descent hAdapt hInt hNonneg hMono hγ hDesc hD₀_pos hD₀ hε hρ ?_
  rw [max_eq_right hnonneg]
  have halg : (1 / γ) * (1 / ε - 1 / D₀) + 1 + (1 / (γ * ε)) * Real.log (1 / ρ) =
      (1 / (γ * ε)) * (1 + Real.log (1 / ρ)) + 1 - 1 / (γ * D₀) := by
    field_simp [hγ.ne', hε.ne', hD₀_pos.ne']; ring
  linarith

end StochasticComplexity

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness on the nontrivial probability space `Bool` with uniform measure: there
exist a strictly increasing filtration `ℱ` (`ℱ 0 ≠ ℱ 1`) and a non-constant adapted integrable
process `Δ : ℕ → Bool → ℝ` (`Δ 1 true ≠ Δ 1 false`) satisfying every hypothesis of the
conditional quadratic descent theorem (`γ = 1`, `ζ = 1`, `k₀ = 0`). -/
theorem exists_condExp_power_descent_witness :
    ∃ (μ : @Measure Bool ⊤) (_ : @IsProbabilityMeasure Bool ⊤ μ)
      (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool)) (Δ : ℕ → Bool → ℝ),
      StronglyAdapted ℱ Δ ∧ (∀ k, Integrable (Δ k) μ) ∧ (∀ k, 0 ≤ᵐ[μ] Δ k) ∧
      (∀ k, Δ (k + 1) ≤ᵐ[μ] Δ k) ∧
      (∀ k, μ[Δ (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ Δ k ω - (Δ k ω) ^ (1 + (1 : ℝ))) ∧
      ℱ 0 ≠ ℱ 1 ∧ Δ 1 true ≠ Δ 1 false := by
  let mBool : MeasurableSpace Bool := ⊤
  have hmSing : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hμ_univ : μ Set.univ = 1 := by simp [μ, ENNReal.inv_two_add_inv_two]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by by_cases hi : i = 0 <;> [simp [hi]; simp [hi, show j ≠ 0 by omega]]
      le' := fun _ ↦ le_top }
  let Δ : ℕ → Bool → ℝ
    | 0, _ => 1 / 2
    | k + 1, b => if b then 1 / (4 * ((k : ℝ) + 1)) else 0
  refine ⟨μ, hprob, ℱ, Δ, ?_, fun _ ↦ Integrable.of_finite, ?_, ?_, ?_, ?_, by norm_num [Δ]⟩
  · intro k; cases k with
    | zero => exact stronglyMeasurable_const
    | succ k => exact (measurable_of_countable (Δ (k + 1))).stronglyMeasurable
  · intro k; refine Eventually.of_forall fun b ↦ ?_; cases k with
    | zero => norm_num [Δ]
    | succ k => cases b <;> dsimp [Δ] <;> positivity
  · intro k; refine Eventually.of_forall fun b ↦ ?_; cases k with
    | zero => cases b <;> norm_num [Δ]
    | succ k => cases b with
      | false => simp [Δ]
      | true => dsimp [Δ]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  · intro k; cases k with
    | zero =>
      have hcond : μ[Δ 1 | ℱ 0] = fun _ ↦ ∫ b, Δ 1 b ∂μ := by
        change μ[Δ 1 | ⊥] = fun _ ↦ ∫ b, Δ 1 b ∂μ
        rw [condExp_bot' (Δ 1)]
        have huniv : μ.real Set.univ = 1 := by rw [Measure.real, hμ_univ, ENNReal.toReal_one]
        ext b; change (μ.real Set.univ)⁻¹ • ∫ x, Δ 1 x ∂μ = ∫ x, Δ 1 x ∂μ
        rw [huniv, inv_one, one_smul]
      rw [hcond]; refine Eventually.of_forall fun _ ↦ ?_
      have hint1 : ∫ x, Δ 1 x ∂μ = 1 / 8 := by
        rw [integral_fintype]
        · simp [Measure.real, μ, Δ]; norm_num
        · exact Integrable.of_finite
      rw [hint1]; dsimp [Δ]; norm_num
    | succ k =>
      have hcond : μ[Δ (k + 2) | ℱ (k + 1)] = Δ (k + 2) := by
        change μ[Δ (k + 2) | ⊤] = Δ (k + 2)
        exact condExp_of_stronglyMeasurable le_rfl (measurable_of_countable _).stronglyMeasurable
          Integrable.of_finite
      rw [hcond]; refine Eventually.of_forall fun b ↦ ?_; cases b with
      | false => simp [Δ]
      | true =>
        dsimp [Δ]
        rw [show (1 / (4 * ((k : ℝ) + 1))) ^ ((1 : ℝ) + 1) = (1 / (4 * ((k : ℝ) + 1))) ^ 2 by
          norm_num]
        push_cast
        have hdiff : 1 / (4 * ((k : ℝ) + 1)) - 1 / (4 * ((k : ℝ) + 1 + 1)) =
            1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
        have hsq : (1 / (4 * ((k : ℝ) + 1))) ^ 2 ≤ 1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
  · intro heq
    have hmem : MeasurableSet[ℱ 1] ({true} : Set Bool) := trivial
    rw [← heq] at hmem
    rcases MeasurableSpace.measurableSet_bot_iff.mp hmem with h | h
    · exact (Set.singleton_nonempty true).ne_empty h
    · have : false ∈ ({true} : Set Bool) := by rw [h]; trivial
      simp at this

private noncomputable def uncondCounterStep (x : ℝ) (ω : Fin 50) : ℝ :=
  if x = 1 / 2 then (if ω = 0 then 25 / 51 else 0) else x - (1 / 50 : ℝ) * x ^ 2

private noncomputable def uncondCounterSeq : ℕ → ℝ
  | 0 => 25 / 51
  | n + 1 => uncondCounterSeq n - (1 / 50 : ℝ) * (uncondCounterSeq n) ^ 2

private lemma uncondCounterSeq_bounds (n : ℕ) :
    0 < uncondCounterSeq n ∧ uncondCounterSeq n < 1 / 2 := by
  induction n with
  | zero => norm_num [uncondCounterSeq]
  | succ n ih => rcases ih with ⟨hpos, hlt⟩; dsimp [uncondCounterSeq]; constructor <;> nlinarith

private lemma uncondCounterSeq_lower (n : ℕ) :
    1 / (100 + 2 * ((n : ℝ) + 1)) ≤ (1 / 50 : ℝ) * uncondCounterSeq n := by
  induction n with
  | zero => norm_num [uncondCounterSeq]
  | succ n ih =>
    set m : ℝ := (1 / 50 : ℝ) * uncondCounterSeq n
    set s : ℝ := 100 + 2 * ((n : ℝ) + 1)
    have hs : 2 ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs_pos : 0 < s := by linarith
    have hm_lt : m < 1 / 2 := by dsimp [m]; linarith [(uncondCounterSeq_bounds n).2]
    have hm_next : (1 / 50 : ℝ) * uncondCounterSeq (n + 1) = m - m ^ 2 := by
      dsimp [uncondCounterSeq, m]; ring
    rw [hm_next]
    have hmono : (1 / s) - (1 / s) ^ 2 ≤ m - m ^ 2 := by
      have : 1 / s ≤ 1 / 2 := by
        rw [one_div_le_one_div hs_pos (by norm_num : (0 : ℝ) < 2)]; exact hs
      nlinarith
    have hstep : 1 / (s + 2) ≤ 1 / s - (1 / s) ^ 2 := by
      rw [div_pow, one_pow, div_sub_div _ _ hs_pos.ne' (pow_ne_zero 2 hs_pos.ne'),
        div_le_div_iff₀ (by linarith : 0 < s + 2) (mul_pos hs_pos (sq_pos_of_pos hs_pos))]
      nlinarith
    rw [show 100 + 2 * (((n + 1 : ℕ) : ℝ) + 1) = s + 2 by dsimp [s]; push_cast; ring]
    exact hstep.trans hmono

/-- Sharpness counterexample refuting unconditional-expectation descent in the Richtárik–Takáč
complexity theorem: on `Fin 50` with uniform probability measure `μ`, there exist a time-homogeneous
Markov transition `step : ℝ → Fin 50 → ℝ`, trajectory `x : ℕ → Fin 50 → ℝ` (`x 0 _ = 1 / 2`,
`x (k + 1) ω = step (x k ω) ω`), nonnegative potential `Δ k ω = max (x k ω) 0`, `ζ = 1`,
`ε = 1 / 4`, and `ρ = Real.exp (-6) ∈ (0, 1)` such that `Δ` is pointwise nonnegative, nonincreasing,
and integrable, satisfies unconditional expectation descent
`∫ ω, Δ (k + 1) ω ∂μ ≤ ∫ ω, Δ k ω ∂μ - (∫ ω, Δ k ω ∂μ) ^ (1 + ζ)` for all `k`, and meets the
complexity threshold at `k = 28`, yet `μ.real {ω | Δ 28 ω ≤ ε} = 49 / 50 < 1 - ρ`. -/
theorem exists_unconditional_power_descent_counterexample :
    ∃ (μ : @Measure (Fin 50) ⊤) (_ : @IsProbabilityMeasure (Fin 50) ⊤ μ)
      (step : ℝ → Fin 50 → ℝ) (x Δ : ℕ → Fin 50 → ℝ) (ζ ε ρ : ℝ),
      (∀ ω, x 0 ω = 1 / 2) ∧ (∀ k ω, x (k + 1) ω = step (x k ω) ω) ∧
      (∀ k ω, Δ k ω = max (x k ω) 0) ∧
      0 < ζ ∧ 0 < ε ∧ (∀ ω, ε < Δ 0 ω) ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k ω, 0 ≤ Δ k ω) ∧ (∀ k ω, Δ (k + 1) ω ≤ Δ k ω) ∧ (∀ k, Integrable (Δ k) μ) ∧
      (∀ k, ∫ ω, Δ (k + 1) ω ∂μ ≤ ∫ ω, Δ k ω ∂μ - (∫ ω, Δ k ω ∂μ) ^ (1 + ζ)) ∧
      ((1 / ζ) * (1 / ε ^ ζ - 1 / (∫ ω, Δ 0 ω ∂μ) ^ ζ) + 2 +
        (1 / ε ^ ζ) * Real.log (1 / ρ) ≤ (28 : ℝ)) ∧
      μ.real {ω | Δ 28 ω ≤ ε} = 49 / 50 ∧ μ.real {ω | Δ 28 ω ≤ ε} < 1 - ρ := by
  let mFin : MeasurableSpace (Fin 50) := ⊤
  have hmSing : MeasurableSingletonClass (Fin 50) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Fin 50) := ((50 : ENNReal)⁻¹) • Measure.count
  have hμ_univ : μ Set.univ = 1 := by simp [μ, Measure.count_univ, ENNReal.inv_mul_cancel]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let x : ℕ → Fin 50 → ℝ := fun k ω ↦ Nat.rec (1 / 2) (fun _ cur ↦ uncondCounterStep cur ω) k
  let Δ : ℕ → Fin 50 → ℝ := fun k ω ↦ max (x k ω) 0
  have hx_succ : ∀ n ω, x (n + 1) ω = if ω = 0 then uncondCounterSeq n else 0 := by
    intro n ω
    induction n with
    | zero => simp [x, uncondCounterStep, uncondCounterSeq]
    | succ n ih =>
      change uncondCounterStep (x (n + 1) ω) ω = if ω = 0 then uncondCounterSeq (n + 1) else 0
      rw [ih]
      by_cases hω : ω = 0
      · simp only [hω, ↓reduceIte, uncondCounterStep]
        split_ifs with h
        · exact ((uncondCounterSeq_bounds n).2.ne h).elim
        · rfl
      · simp [hω, uncondCounterStep]
  have hΔ_eq_x : ∀ k ω, Δ k ω = x k ω := by
    intro k ω; apply max_eq_left; cases k with
    | zero => norm_num [x]
    | succ n =>
      rw [hx_succ n ω]
      split_ifs <;> [exact (uncondCounterSeq_bounds n).1.le; exact le_rfl]
  have hint_eval : ∀ f : Fin 50 → ℝ, ∫ ω, f ω ∂μ = (1 / 50 : ℝ) * ∑ ω : Fin 50, f ω := by
    intro f; rw [integral_fintype]
    · simp only [Measure.real, μ, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← Finset.mul_sum, one_div]
    · exact Integrable.of_finite
  have hint_zero : ∫ ω, Δ 0 ω ∂μ = 1 / 2 := by rw [hint_eval]; simp [hΔ_eq_x, x]
  have hint_succ : ∀ n, ∫ ω, Δ (n + 1) ω ∂μ = (1 / 50 : ℝ) * uncondCounterSeq n := by
    intro n; rw [hint_eval]; simp [hΔ_eq_x, hx_succ]
  have hprob28 : μ.real {ω | Δ 28 ω ≤ 1 / 4} = 49 / 50 := by
    have h28_pos : 1 / 4 < Δ 28 0 := by
      rw [hΔ_eq_x 28 0, show (28 : ℕ) = 27 + 1 from rfl, hx_succ 27 0]
      simp only [↓reduceIte]
      have hlow := uncondCounterSeq_lower 27; norm_num at hlow; linarith
    have hset : {ω : Fin 50 | Δ 28 ω ≤ 1 / 4} = ({0} : Set (Fin 50))ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      by_cases hω : ω = 0
      · subst hω; exact ⟨fun hle ↦ (not_le.mpr h28_pos hle).elim, fun h ↦ (h rfl).elim⟩
      · simp [hω, hΔ_eq_x, show (28 : ℕ) = 27 + 1 from rfl, hx_succ]
    rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0)]
    have hdir : μ.real ({0} : Set (Fin 50)) = 1 / 50 := by simp [Measure.real, μ]
    rw [hdir]; norm_num
  refine ⟨μ, hprob, uncondCounterStep, x, Δ, 1, 1 / 4, Real.exp (-6),
    fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, one_pos, by norm_num, ?_, ?_,
    fun _ _ ↦ le_max_right _ _, ?_, fun _ ↦ Integrable.of_finite, ?_, ?_, hprob28, ?_⟩
  · intro ω; rw [hΔ_eq_x 0 ω]; norm_num [x]
  · exact ⟨Real.exp_pos (-6), by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)⟩
  · intro k ω; rw [hΔ_eq_x (k + 1) ω, hΔ_eq_x k ω]; cases k with
    | zero =>
      rw [hx_succ 0 ω]; change (if ω = 0 then uncondCounterSeq 0 else 0) ≤ 1 / 2
      split_ifs <;> norm_num [uncondCounterSeq]
    | succ n =>
      rw [hx_succ (n + 1) ω, hx_succ n ω]; split_ifs
      · dsimp [uncondCounterSeq]; nlinarith [sq_nonneg (uncondCounterSeq n)]
      · exact le_rfl
  · intro k; cases k with
    | zero => rw [hint_zero, hint_succ 0]; norm_num [uncondCounterSeq]
    | succ n =>
      rw [hint_succ (n + 1), hint_succ n,
        show ((1 / 50 : ℝ) * uncondCounterSeq n) ^ ((1 : ℝ) + 1) =
          ((1 / 50 : ℝ) * uncondCounterSeq n) ^ 2 by norm_num]
      dsimp [uncondCounterSeq]
      linarith [show (1 / 50 : ℝ) * (uncondCounterSeq n - 1 / 50 * uncondCounterSeq n ^ 2) =
        (1 / 50 : ℝ) * uncondCounterSeq n - ((1 / 50 : ℝ) * uncondCounterSeq n) ^ 2 by ring]
  · rw [hint_zero]
    have hlog : Real.log (1 / Real.exp (-6)) = 6 := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [Real.rpow_one, Real.rpow_one, hlog]; norm_num
  · rw [hprob28]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) hexp1 6
        _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
    have hexp_neg6 : Real.exp (-6) ≤ 1 / 64 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp6
    linarith

end Optimization
