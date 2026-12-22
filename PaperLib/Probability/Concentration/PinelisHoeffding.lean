module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Pinelis Dimension-Free Hilbert-Space Hoeffding Inequality

This module develops Pinelis's dimension-free exponential concentration inequality for sums and
empirical averages of mutually independent centered bounded random vectors in an arbitrary real
Hilbert space (Pinelis 1992; Rosasco, Belkin, and De Vito 2010):

1. **Even-power hyperbolic series and differential identity**: defines
   `ProbabilityTheory.evenCoshSeries s = ∑' k : ℕ, s ^ k / ((2 * k)! : ℝ)`, proves global
   summability on `ℝ`, `evenCoshSeries (t ^ 2) = Real.cosh t`, smoothness
   (`ContDiff ℝ ⊤ evenCoshSeries`), nonnegativity of its first and second derivatives on `[0, ∞)`,
   and the exact ODE identity `4 * s * f''(s) + 2 * f'(s) = f(s)`.
2. **Pinelis single-step $\cosh$-norm bound**: for `u, v : H` with `‖v‖ ≤ D` and `c : ℝ`,
   differentiates `g(t) = Real.cosh (c * ‖u + t • v‖) = evenCoshSeries (c ^ 2 * ‖u + t • v‖ ^ 2)`
   twice to obtain `g''(t) ≤ c ^ 2 * D ^ 2 * g(t)`, applies the Wronskian integrating-factor
   argument on `[0, 1]` (including edge cases `c = 0` and `D = 0`) to separate the linear inner
   product term, and integrates against centered bounded Hilbert-space random vectors to obtain
   `∫ ω, Real.cosh (c * ‖u + X ω‖) ∂P ≤ Real.cosh (c * D) * Real.cosh (c * ‖u‖)` and
   `∫ ω, Real.cosh (c * ‖u + X ω‖) ∂P ≤ Real.exp (c ^ 2 * D ^ 2 / 2) * Real.cosh (c * ‖u‖)`.
3. **Inductive $\cosh$-MGF and Pinelis–Hoeffding tail bounds**: reduces finite sums in an arbitrary
   real Hilbert space to a separable closed subspace and applies Fubini induction to establish the
   $\cosh$-MGF bound
   `∫ ω, Real.cosh (c * ‖∑ i ∈ s, X i ω‖) ∂P ≤ exp (c ^ 2 * (∑ i ∈ s, D i ^ 2) / 2)`,
   the exponential moment bound `∫ ω, Real.exp (c * ‖∑ i ∈ s, X i ω‖) ∂P ≤ 2 * exp (...)`,
   heterogeneous and uniform Hoeffding tail bounds with prefactor `2`, and empirical-average
   quantile confidence bounds on `Fin n`.
4. **Domain-authentic non-vacuity witness**: constructs an explicit Rademacher-scaled orthonormal
   basis family on `EuclideanSpace ℝ (Fin 2)` witnessing all hypotheses and strictly nontrivial tail
   and quantile bounds `< 1`.

## Main declarations

- `ProbabilityTheory.evenCoshSeries`, `ProbabilityTheory.evenCoshSeries_def`,
  `ProbabilityTheory.summable_evenCoshSeries`, `ProbabilityTheory.evenCoshSeries_sq`,
  `ProbabilityTheory.contDiff_evenCoshSeries`, `ProbabilityTheory.deriv_evenCoshSeries_nonneg`,
  `ProbabilityTheory.deriv_deriv_evenCoshSeries_nonneg`,
  `ProbabilityTheory.evenCoshSeries_ode`: even-power hyperbolic series and ODE.
- `ProbabilityTheory.second_deriv_cosh_norm_add_smul_le`,
  `ProbabilityTheory.cosh_norm_add_le_cosh_mul_cosh_add_inner`,
  `ProbabilityTheory.integral_cosh_mul_norm_add_le_cosh_mul`,
  `ProbabilityTheory.integral_cosh_mul_norm_add_le`: Pinelis single-step $\cosh$-norm and
  expectation bounds.
- `ProbabilityTheory.iIndepFun.integral_cosh_mul_norm_sum_le`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le_of_norm_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_sqrt_log_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_average_gt_sqrt_log_le`,
  `ProbabilityTheory.iIndepFun.one_sub_le_measureReal_norm_average_le_sqrt_log`: inductive
  $\cosh$-MGF, tail, and quantile concentration inequalities.
- `ProbabilityTheory.exists_nontrivial_pinelisHoeffding_witness`: nontrivial
  `EuclideanSpace ℝ (Fin 2)` witness.

## References

* Marius-Constantin Dinu, Markus Holzleitner, Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, et
  al., *Addressing Parameter Choice Issues in Unsupervised Domain Adaptation by Aggregation*,
  arXiv:2305.01281 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Nat InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Even-power hyperbolic series and differential identity -/

section EvenCoshSeries

/-- Even-power hyperbolic series `∑' k : ℕ, s ^ k / ((2 * k)! : ℝ)`, satisfying
`evenCoshSeries (t ^ 2) = Real.cosh t` for all `t : ℝ`. -/
noncomputable def evenCoshSeries (s : ℝ) : ℝ :=
  ∑' k : ℕ, s ^ k / ((2 * k)! : ℝ)

/-- Defining series formula for `ProbabilityTheory.evenCoshSeries`. -/
theorem evenCoshSeries_def (s : ℝ) :
    evenCoshSeries s = ∑' k : ℕ, s ^ k / ((2 * k)! : ℝ) := by
  rw [evenCoshSeries]

/-- At `s = 0`, `evenCoshSeries 0 = 1`. -/
@[simp, grind =]
theorem evenCoshSeries_zero : evenCoshSeries 0 = 1 := by
  rw [evenCoshSeries_def]
  have h0 : (fun k : ℕ ↦ (0 : ℝ) ^ k / ((2 * k)! : ℝ)) = fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
    ext k
    rcases k with _ | k <;> simp
  rw [h0, tsum_ite_eq]

/-- The series defining `evenCoshSeries s` is summable for every `s : ℝ`. -/
theorem summable_evenCoshSeries (s : ℝ) :
    Summable fun k : ℕ ↦ s ^ k / ((2 * k)! : ℝ) := by
  refine (Real.summable_pow_div_factorial |s|).of_norm_bounded fun k ↦ ?_
  have hk_fac : (k ! : ℝ) ≤ ((2 * k)! : ℝ) := Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hk_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg s) k) hk_pos hk_fac

/-- For every `t : ℝ`, `evenCoshSeries (t ^ 2) = Real.cosh t`. -/
@[simp, grind =]
theorem evenCoshSeries_sq (t : ℝ) : evenCoshSeries (t ^ 2) = Real.cosh t := by
  simp [evenCoshSeries_def, Real.cosh_eq_tsum, pow_mul]

/-- `evenCoshSeries` is smooth (`ContDiff ℝ ⊤`) on all of `ℝ`. -/
theorem contDiff_evenCoshSeries : ContDiff ℝ ⊤ evenCoshSeries := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun k ↦ ((2 * k)! : ℝ)⁻¹
  have hp_rad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _
      (Eventually.of_forall fun k ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
    have h_eq : (fun k : ℕ ↦ ‖(((2 * (k + 1))! : ℝ)⁻¹)‖ / ‖(((2 * k)! : ℝ)⁻¹)‖) =
        fun k : ℕ ↦ (((2 * k + 2 : ℝ) * (2 * k + 1)))⁻¹ := by
      ext k
      have hfac : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
          show 2 * k + 1 = (2 * k) + 1 by omega, Nat.factorial_succ]
        ring
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hfac]
      push_cast
      field_simp
    rw [h_eq]
    refine tendsto_inv_atTop_zero.comp ?_
    exact tendsto_atTop_atTop.mpr fun M ↦ ⟨Nat.ceil (max M 0), fun k hk ↦ by
      have hk' : max M 0 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      nlinarith [le_max_left M 0, le_max_right M 0]⟩
  have h_eq : evenCoshSeries = p.sum := by
    ext s
    rw [evenCoshSeries_def, ← FormalMultilinearSeries.ofScalarsSum,
      FormalMultilinearSeries.ofScalars_sum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  rw [h_eq]
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    simpa [hp_rad] using p.analyticOnNhd
  exact han.contDiff

private lemma summable_evenCoshSeriesDeriv1 (s : ℝ) :
    Summable fun k : ℕ ↦ s ^ k / (2 * ((2 * k + 1)! : ℝ)) := by
  refine (Real.summable_pow_div_factorial |s|).of_norm_bounded fun k ↦ ?_
  have hk_fac : (k ! : ℝ) ≤ 2 * ((2 * k + 1)! : ℝ) := by
    have h1 : (k ! : ℝ) ≤ ((2 * k + 1)! : ℝ) := Nat.cast_le.mpr (Nat.factorial_le (by omega))
    linarith [show (0 : ℝ) ≤ ((2 * k + 1)! : ℝ) by positivity]
  have hk_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [norm_div, norm_pow, Real.norm_eq_abs, norm_mul, Real.norm_ofNat, Real.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg s) k) hk_pos hk_fac

private lemma summable_evenCoshSeriesDeriv2 (s : ℝ) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) * s ^ k / (2 * ((2 * k + 3)! : ℝ)) := by
  refine (Real.summable_pow_div_factorial |s|).of_norm_bounded fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden_pos : (0 : ℝ) < 2 * ((2 * k + 3)! : ℝ) := by positivity
  rw [norm_div, norm_mul, Real.norm_of_nonneg (by positivity), norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg hden_pos.le, div_le_div_iff₀ hden_pos hk_pos]
  have hfac : (k + 1 : ℝ) * (k ! : ℝ) ≤ 2 * ((2 * k + 3)! : ℝ) := by
    have h1 : ((k + 1)! : ℝ) ≤ ((2 * k + 3)! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    rw [Nat.factorial_succ] at h1
    push_cast at h1
    linarith [show (0 : ℝ) ≤ ((2 * k + 3)! : ℝ) by positivity]
  calc
    (k + 1 : ℝ) * |s| ^ k * (k ! : ℝ) = |s| ^ k * ((k + 1 : ℝ) * (k ! : ℝ)) := by ring
    _ ≤ |s| ^ k * (2 * ((2 * k + 3)! : ℝ)) :=
      mul_le_mul_of_nonneg_left hfac (pow_nonneg (abs_nonneg s) k)

/-- Explicit series derivative of `evenCoshSeries` at every `s : ℝ`. -/
theorem hasDerivAt_evenCoshSeries (s : ℝ) :
    HasDerivAt evenCoshSeries (∑' k : ℕ, s ^ k / (2 * ((2 * k + 1)! : ℝ))) s := by
  let R : ℝ := |s| + 1
  have hR_pos : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun k y ↦ y ^ k / ((2 * k)! : ℝ)
  let g' : ℕ → ℝ → ℝ := fun k y ↦ (k : ℝ) * y ^ (k - 1) / ((2 * k)! : ℝ)
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else R ^ (k - 1) / ((k - 1)! : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using Real.summable_pow_div_factorial R
  have hg : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k y) y :=
    fun k y _ ↦ (hasDerivAt_pow k y).div_const _
  have hg' : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rcases k with _ | m
    · simp [g', u]
    · simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one]
      have hm_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hden_pos : (0 : ℝ) < ((2 * (m + 1))! : ℝ) := by positivity
      rw [norm_div, norm_mul, Real.norm_of_nonneg (by positivity), norm_pow,
        Real.norm_of_nonneg hden_pos.le, div_le_div_iff₀ hden_pos hm_pos]
      have hpow : |y| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg y) hy.le m
      have hfac : (m + 1 : ℝ) * (m ! : ℝ) ≤ ((2 * (m + 1))! : ℝ) := by
        have h1 : ((m + 1)! : ℝ) ≤ ((2 * (m + 1))! : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (by omega))
        rw [Nat.factorial_succ] at h1
        push_cast at h1
        exact h1
      calc
        (m + 1 : ℝ) * |y| ^ m * (m ! : ℝ) ≤ (m + 1 : ℝ) * R ^ m * (m ! : ℝ) := by gcongr
        _ = R ^ m * ((m + 1 : ℝ) * (m ! : ℝ)) := by ring
        _ ≤ R ^ m * ((2 * (m + 1))! : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg hR_pos.le m)
  have h_raw : HasDerivAt evenCoshSeries (∑' k : ℕ, g' k s) s :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      hg hg' (Metric.mem_ball_self hR_pos) (summable_evenCoshSeries 0)
      (by simp [R])
  have h_sum_eq : (∑' k : ℕ, g' k s) = ∑' m : ℕ, s ^ m / (2 * ((2 * m + 1)! : ℝ)) := by
    have h_summ : Summable fun k : ℕ ↦ g' k s :=
      hu.of_norm_bounded fun k ↦ hg' k s (by simp [R])
    rw [h_summ.tsum_eq_zero_add]
    have h0 : g' 0 s = 0 := by simp [g']
    rw [h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    have hfac : (2 * (m + 1))! = 2 * (m + 1) * (2 * m + 1)! := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
    simp only [g', Nat.add_sub_cancel, hfac]
    push_cast
    field_simp
  exact h_raw.congr_deriv h_sum_eq

/-- Formula for `deriv evenCoshSeries s` as a power series. -/
theorem deriv_evenCoshSeries_eq (s : ℝ) :
    deriv evenCoshSeries s = ∑' k : ℕ, s ^ k / (2 * ((2 * k + 1)! : ℝ)) :=
  (hasDerivAt_evenCoshSeries s).deriv

/-- At `s = 0`, `deriv evenCoshSeries 0 = 1 / 2`. -/
@[simp, grind =]
theorem deriv_evenCoshSeries_zero : deriv evenCoshSeries 0 = 1 / 2 := by
  rw [deriv_evenCoshSeries_eq]
  have h0 : (fun k : ℕ ↦ (0 : ℝ) ^ k / (2 * ((2 * k + 1)! : ℝ))) =
      fun k ↦ if k = 0 then (1 / 2 : ℝ) else 0 := by
    ext k
    rcases k with _ | k <;> simp
  rw [h0, tsum_ite_eq]

/-- Explicit series second derivative of `evenCoshSeries` at every `s : ℝ`. -/
theorem hasDerivAt_deriv_evenCoshSeries (s : ℝ) :
    HasDerivAt (deriv evenCoshSeries)
      (∑' k : ℕ, (k + 1 : ℝ) * s ^ k / (2 * ((2 * k + 3)! : ℝ))) s := by
  have hfun : deriv evenCoshSeries = fun y : ℝ ↦ ∑' k : ℕ, y ^ k / (2 * ((2 * k + 1)! : ℝ)) :=
    funext deriv_evenCoshSeries_eq
  rw [hfun]
  let R : ℝ := |s| + 1
  have hR_pos : 0 < R := by positivity
  let h : ℕ → ℝ → ℝ := fun k y ↦ y ^ k / (2 * ((2 * k + 1)! : ℝ))
  let h' : ℕ → ℝ → ℝ := fun k y ↦ (k : ℝ) * y ^ (k - 1) / (2 * ((2 * k + 1)! : ℝ))
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else R ^ (k - 1) / ((k - 1)! : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using Real.summable_pow_div_factorial R
  have hh : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (h k) (h' k y) y :=
    fun k y _ ↦ (hasDerivAt_pow k y).div_const _
  have hh' : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → ‖h' k y‖ ≤ u k := by
    intro k y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rcases k with _ | m
    · simp [h', u]
    · simp only [h', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one]
      have hm_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hden_pos : (0 : ℝ) < 2 * ((2 * (m + 1) + 1)! : ℝ) := by positivity
      rw [norm_div, norm_mul, Real.norm_of_nonneg (by positivity), norm_pow,
        Real.norm_of_nonneg hden_pos.le, div_le_div_iff₀ hden_pos hm_pos]
      have hpow : |y| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg y) hy.le m
      have hfac : (m + 1 : ℝ) * (m ! : ℝ) ≤ 2 * ((2 * (m + 1) + 1)! : ℝ) := by
        have h1 : ((m + 1)! : ℝ) ≤ ((2 * (m + 1) + 1)! : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (by omega))
        rw [Nat.factorial_succ] at h1
        push_cast at h1
        linarith [show (0 : ℝ) ≤ ((2 * (m + 1) + 1)! : ℝ) by positivity]
      calc
        (m + 1 : ℝ) * |y| ^ m * (m ! : ℝ) ≤ (m + 1 : ℝ) * R ^ m * (m ! : ℝ) := by gcongr
        _ = R ^ m * ((m + 1 : ℝ) * (m ! : ℝ)) := by ring
        _ ≤ R ^ m * (2 * ((2 * (m + 1) + 1)! : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg hR_pos.le m)
  have h_raw : HasDerivAt (fun y ↦ ∑' k : ℕ, h k y) (∑' k : ℕ, h' k s) s :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      hh hh' (Metric.mem_ball_self hR_pos) (summable_evenCoshSeriesDeriv1 0)
      (by simp [R])
  have h_sum_eq :
      (∑' k : ℕ, h' k s) = ∑' m : ℕ, (m + 1 : ℝ) * s ^ m / (2 * ((2 * m + 3)! : ℝ)) := by
    have h_summ : Summable fun k : ℕ ↦ h' k s :=
      hu.of_norm_bounded fun k ↦ hh' k s (by simp [R])
    rw [h_summ.tsum_eq_zero_add]
    have h0 : h' 0 s = 0 := by simp [h']
    rw [h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    simp [h', show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
  exact h_raw.congr_deriv h_sum_eq

/-- Formula for `deriv (deriv evenCoshSeries) s` as a power series. -/
theorem deriv_deriv_evenCoshSeries_eq (s : ℝ) :
    deriv (deriv evenCoshSeries) s =
      ∑' k : ℕ, (k + 1 : ℝ) * s ^ k / (2 * ((2 * k + 3)! : ℝ)) :=
  (hasDerivAt_deriv_evenCoshSeries s).deriv

/-- For `0 ≤ s`, the first derivative `deriv evenCoshSeries s` is nonnegative. -/
theorem deriv_evenCoshSeries_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv evenCoshSeries s := by
  rw [deriv_evenCoshSeries_eq]
  exact tsum_nonneg fun k ↦ by positivity

/-- For `0 ≤ s`, the second derivative `deriv (deriv evenCoshSeries) s` is nonnegative. -/
theorem deriv_deriv_evenCoshSeries_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv (deriv evenCoshSeries) s := by
  rw [deriv_deriv_evenCoshSeries_eq]
  exact tsum_nonneg fun k ↦ by positivity

/-- Exact second-order linear ODE satisfied by `evenCoshSeries` on all of `ℝ`:
`4 * s * deriv (deriv evenCoshSeries) s + 2 * deriv evenCoshSeries s = evenCoshSeries s`. -/
theorem evenCoshSeries_ode (s : ℝ) :
    4 * s * deriv (deriv evenCoshSeries) s + 2 * deriv evenCoshSeries s = evenCoshSeries s := by
  rw [deriv_deriv_evenCoshSeries_eq, deriv_evenCoshSeries_eq, evenCoshSeries_def]
  have hs1 := summable_evenCoshSeriesDeriv1 s
  have hs2 := summable_evenCoshSeriesDeriv2 s
  have h1_mul :
      2 * (∑' k : ℕ, s ^ k / (2 * ((2 * k + 1)! : ℝ))) =
        1 + ∑' m : ℕ, s ^ (m + 1) / ((2 * m + 3)! : ℝ) := by
    rw [← tsum_mul_left, (hs1.mul_left 2).tsum_eq_zero_add]
    have h0 : (2 : ℝ) * (s ^ 0 / (2 * ((2 * 0 + 1)! : ℝ))) = 1 := by norm_num
    rw [h0]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    ring
  have h2_mul :
      (4 * s) * (∑' k : ℕ, (k + 1 : ℝ) * s ^ k / (2 * ((2 * k + 3)! : ℝ))) =
        ∑' m : ℕ, 2 * (m + 1 : ℝ) * s ^ (m + 1) / ((2 * m + 3)! : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    ring
  have hs1_shift : Summable fun m : ℕ ↦ s ^ (m + 1) / ((2 * m + 3)! : ℝ) := by
    have h := (summable_nat_add_iff 1).2 (hs1.mul_left 2)
    refine h.congr fun m ↦ ?_
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    ring
  have hs2_shift : Summable fun m : ℕ ↦ 2 * (m + 1 : ℝ) * s ^ (m + 1) / ((2 * m + 3)! : ℝ) :=
    (hs2.mul_left (4 * s)).congr fun m ↦ by ring
  rw [h2_mul, h1_mul, add_left_comm, ← hs2_shift.tsum_add hs1_shift,
    (summable_evenCoshSeries s).tsum_eq_zero_add]
  have h0_rhs : s ^ 0 / ((2 * 0)! : ℝ) = 1 := by norm_num
  rw [h0_rhs]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hfac : (2 * m + 3)! = (2 * m + 3) * (2 * (m + 1))! := by
    rw [show 2 * m + 3 = (2 * (m + 1)) + 1 by omega, Nat.factorial_succ]
  rw [hfac]
  push_cast
  have hne1 : ((2 * (m + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  ring

end EvenCoshSeries

/-! ### 2. Pinelis single-step $\cosh$-norm bound -/

section PinelisSingleStep

section Deterministic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_add_smul_sq (u v : H) (t : ℝ) :
    ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real u (t • v), inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma cosh_mul_norm_add_smul_eq (u v : H) (c t : ℝ) :
    Real.cosh (c * ‖u + t • v‖) = evenCoshSeries (c ^ 2 * ‖u + t • v‖ ^ 2) := by
  rw [show c ^ 2 * ‖u + t • v‖ ^ 2 = (c * ‖u + t • v‖) ^ 2 by ring, evenCoshSeries_sq]

/-- First derivative of `τ ↦ Real.cosh (c * ‖u + τ • v‖)` for arbitrary vectors `u, v` in a real
inner product space. -/
theorem hasDerivAt_cosh_norm_add_smul (u v : H) (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cosh (c * ‖u + τ • v‖))
      (2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u + t • v‖ ^ 2) * ⟪u + t • v, v⟫_ℝ) t := by
  let q : ℝ → ℝ := fun τ ↦ c ^ 2 * (‖u‖ ^ 2 + 2 * τ * ⟪u, v⟫_ℝ + τ ^ 2 * ‖v‖ ^ 2)
  have hq_eq (τ : ℝ) : q τ = c ^ 2 * ‖u + τ • v‖ ^ 2 := by
    dsimp [q]; rw [norm_add_smul_sq]
  have hq : HasDerivAt q (c ^ 2 * (0 + 2 * 1 * ⟪u, v⟫_ℝ + 2 * t ^ (2 - 1) * ‖v‖ ^ 2)) t :=
    (((hasDerivAt_const t (‖u‖ ^ 2)).add
      (((hasDerivAt_id' t).const_mul 2).mul_const ⟪u, v⟫_ℝ)).add
      ((hasDerivAt_pow 2 t).mul_const (‖v‖ ^ 2))).const_mul (c ^ 2)
  have hcomp : HasDerivAt (fun τ ↦ evenCoshSeries (q τ))
      (deriv evenCoshSeries (q t) *
        (c ^ 2 * (0 + 2 * 1 * ⟪u, v⟫_ℝ + 2 * t ^ (2 - 1) * ‖v‖ ^ 2))) t :=
    ((hasDerivAt_evenCoshSeries (q t)).deriv ▸ hasDerivAt_evenCoshSeries (q t)).comp t hq
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [cosh_mul_norm_add_smul_eq, hq_eq]
  · rw [hq_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    ring

/-- Derivative of `τ ↦ Real.cosh (c * ‖u + τ • v‖)` at `τ = 0`. -/
theorem deriv_cosh_norm_add_smul_zero (u v : H) (c : ℝ) :
    deriv (fun τ : ℝ ↦ Real.cosh (c * ‖u + τ • v‖)) 0 =
      2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u‖ ^ 2) * ⟪u, v⟫_ℝ := by
  simpa using (hasDerivAt_cosh_norm_add_smul u v c 0).deriv

private lemma hasDerivAt_deriv_cosh_norm_add_smul (u v : H) (c t : ℝ) :
    HasDerivAt (deriv (fun τ : ℝ ↦ Real.cosh (c * ‖u + τ • v‖)))
      (4 * c ^ 4 * deriv (deriv evenCoshSeries) (c ^ 2 * ‖u + t • v‖ ^ 2) * ⟪u + t • v, v⟫_ℝ ^ 2 +
        2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u + t • v‖ ^ 2) * ‖v‖ ^ 2) t := by
  have hfun : deriv (fun τ : ℝ ↦ Real.cosh (c * ‖u + τ • v‖)) =
      fun τ ↦ 2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u + τ • v‖ ^ 2) * ⟪u + τ • v, v⟫_ℝ :=
    funext fun τ ↦ (hasDerivAt_cosh_norm_add_smul u v c τ).deriv
  rw [hfun]
  let q : ℝ → ℝ := fun τ ↦ c ^ 2 * (‖u‖ ^ 2 + 2 * τ * ⟪u, v⟫_ℝ + τ ^ 2 * ‖v‖ ^ 2)
  have hq_eq (τ : ℝ) : q τ = c ^ 2 * ‖u + τ • v‖ ^ 2 := by
    dsimp [q]; rw [norm_add_smul_sq]
  have hq : HasDerivAt q (c ^ 2 * (0 + 2 * 1 * ⟪u, v⟫_ℝ + 2 * t ^ (2 - 1) * ‖v‖ ^ 2)) t :=
    (((hasDerivAt_const t (‖u‖ ^ 2)).add
      (((hasDerivAt_id' t).const_mul 2).mul_const ⟪u, v⟫_ℝ)).add
      ((hasDerivAt_pow 2 t).mul_const (‖v‖ ^ 2))).const_mul (c ^ 2)
  have hf1 : HasDerivAt (fun τ ↦ 2 * c ^ 2 * deriv evenCoshSeries (q τ))
      (2 * c ^ 2 * (deriv (deriv evenCoshSeries) (q t) *
        (c ^ 2 * (0 + 2 * 1 * ⟪u, v⟫_ℝ + 2 * t ^ (2 - 1) * ‖v‖ ^ 2)))) t :=
    (((hasDerivAt_deriv_evenCoshSeries (q t)).deriv ▸
      hasDerivAt_deriv_evenCoshSeries (q t)).comp t hq).const_mul (2 * c ^ 2)
  have hf2 : HasDerivAt (fun τ : ℝ ↦ ⟪u, v⟫_ℝ + τ * ‖v‖ ^ 2) (0 + 1 * ‖v‖ ^ 2) t :=
    (hasDerivAt_const t ⟪u, v⟫_ℝ).add ((hasDerivAt_id' t).mul_const (‖v‖ ^ 2))
  refine ((hf1.mul hf2).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, hq_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      conj_trivial]
  · rw [hq_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    ring

/-- Second-derivative differential inequality for `g(τ) = Real.cosh (c * ‖u + τ • v‖)`:
whenever `‖v‖ ≤ D`, `g''(t) ≤ c ^ 2 * D ^ 2 * g(t)` for every `t : ℝ`. -/
theorem second_deriv_cosh_norm_add_smul_le {u v : H} {D : ℝ} (hv : ‖v‖ ≤ D) (c t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ Real.cosh (c * ‖u + τ • v‖))) t ≤
      c ^ 2 * D ^ 2 * Real.cosh (c * ‖u + t • v‖) := by
  rw [(hasDerivAt_deriv_cosh_norm_add_smul u v c t).deriv, cosh_mul_norm_add_smul_eq]
  set s : ℝ := c ^ 2 * ‖u + t • v‖ ^ 2
  have hs : 0 ≤ s := by positivity
  have hcs : ⟪u + t • v, v⟫_ℝ ^ 2 ≤ ‖u + t • v‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 : |⟪u + t • v, v⟫_ℝ| ≤ ‖u + t • v‖ * ‖v‖ := abs_real_inner_le_norm (u + t • v) v
    calc
      ⟪u + t • v, v⟫_ℝ ^ 2 = |⟪u + t • v, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖u + t • v‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ‖u + t • v‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
  have h1 :
      4 * c ^ 4 * deriv (deriv evenCoshSeries) s * ⟪u + t • v, v⟫_ℝ ^ 2 ≤
        c ^ 2 * ‖v‖ ^ 2 * (4 * s * deriv (deriv evenCoshSeries) s) := by
    have hnonneg : 0 ≤ 4 * c ^ 4 * deriv (deriv evenCoshSeries) s :=
      mul_nonneg (by positivity) (deriv_deriv_evenCoshSeries_nonneg hs)
    calc
      4 * c ^ 4 * deriv (deriv evenCoshSeries) s * ⟪u + t • v, v⟫_ℝ ^ 2
          ≤ 4 * c ^ 4 * deriv (deriv evenCoshSeries) s * (‖u + t • v‖ ^ 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hnonneg
      _ = c ^ 2 * ‖v‖ ^ 2 * (4 * s * deriv (deriv evenCoshSeries) s) := by
        dsimp [s]; ring
  have h2 :
      4 * c ^ 4 * deriv (deriv evenCoshSeries) s * ⟪u + t • v, v⟫_ℝ ^ 2 +
          2 * c ^ 2 * deriv evenCoshSeries s * ‖v‖ ^ 2 ≤
        c ^ 2 * ‖v‖ ^ 2 * evenCoshSeries s := by
    calc
      4 * c ^ 4 * deriv (deriv evenCoshSeries) s * ⟪u + t • v, v⟫_ℝ ^ 2 +
          2 * c ^ 2 * deriv evenCoshSeries s * ‖v‖ ^ 2
          ≤ c ^ 2 * ‖v‖ ^ 2 * (4 * s * deriv (deriv evenCoshSeries) s) +
              c ^ 2 * ‖v‖ ^ 2 * (2 * deriv evenCoshSeries s) := by
            linarith [show 2 * c ^ 2 * deriv evenCoshSeries s * ‖v‖ ^ 2 =
              c ^ 2 * ‖v‖ ^ 2 * (2 * deriv evenCoshSeries s) by ring]
      _ = c ^ 2 * ‖v‖ ^ 2 * (4 * s * deriv (deriv evenCoshSeries) s +
            2 * deriv evenCoshSeries s) := by ring
      _ = c ^ 2 * ‖v‖ ^ 2 * evenCoshSeries s := by rw [evenCoshSeries_ode]
  have hv_sq : ‖v‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have heven_pos : 0 ≤ evenCoshSeries s := by
    rw [show s = (c * ‖u + t • v‖) ^ 2 by dsimp [s]; ring, evenCoshSeries_sq]
    exact (Real.cosh_pos _).le
  exact h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg c)) heven_pos)

private lemma cosh_norm_add_le_of_pos {u v : H} {D : ℝ} (hv : ‖v‖ ≤ D) {c : ℝ}
    (hc : 0 < c) (hD : 0 < D) :
    Real.cosh (c * ‖u + v‖) ≤
      Real.cosh (c * D) * Real.cosh (c * ‖u‖) +
        (Real.sinh (c * D) / (c * D)) *
          (2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) := by
  let a : ℝ := c * D
  have ha : 0 < a := mul_pos hc hD
  let g : ℝ → ℝ := fun τ ↦ Real.cosh (c * ‖u + τ • v‖)
  let w : ℝ → ℝ := fun t ↦
    g t * Real.cosh (a * (1 - t)) + (deriv g t / a) * Real.sinh (a * (1 - t))
  have hg1 (t : ℝ) : HasDerivAt g (deriv g t) t :=
    (hasDerivAt_cosh_norm_add_smul u v c t).deriv ▸ hasDerivAt_cosh_norm_add_smul u v c t
  have hg2 (t : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    (hasDerivAt_deriv_cosh_norm_add_smul u v c t).deriv ▸
      hasDerivAt_deriv_cosh_norm_add_smul u v c t
  have hw_deriv (t : ℝ) :
      HasDerivAt w (((deriv (deriv g) t - a ^ 2 * g t) / a) * Real.sinh (a * (1 - t))) t := by
    have hθ : HasDerivAt (fun τ : ℝ ↦ a * (1 - τ)) (-a) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul a
    have hcosh : HasDerivAt (fun τ : ℝ ↦ Real.cosh (a * (1 - τ)))
        (-a * Real.sinh (a * (1 - t))) t := by
      convert hθ.cosh using 1
      ring
    have hsinh : HasDerivAt (fun τ : ℝ ↦ Real.sinh (a * (1 - τ)))
        (-a * Real.cosh (a * (1 - t))) t := by
      convert hθ.sinh using 1
      ring
    have h1 := (hg1 t).mul hcosh
    have h2 := ((hg2 t).div_const a).mul hsinh
    convert h1.add h2 using 1
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
    ring
  have hw_diff : Differentiable ℝ w := fun t ↦ (hw_deriv t).differentiableAt
  have hw_anti : AntitoneOn w (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hw_diff.continuous.continuousOn
      hw_diff.differentiableOn fun t ht ↦ ?_
    have ht1 : t ≤ 1 := (interior_subset ht).2
    rw [(hw_deriv t).deriv]
    have hsinh_nonneg : 0 ≤ Real.sinh (a * (1 - t)) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le (sub_nonneg.mpr ht1))
    have hdiff_nonpos : deriv (deriv g) t - a ^ 2 * g t ≤ 0 := by
      have h2 := second_deriv_cosh_norm_add_smul_le (u := u) hv c t
      have ha_sq : a ^ 2 = c ^ 2 * D ^ 2 := by dsimp [a]; ring
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hdiff_nonpos ha.le)
      hsinh_nonneg
  have hw_le : w 1 ≤ w 0 :=
    hw_anti (by norm_num) (by norm_num) (by norm_num)
  have hw1 : w 1 = Real.cosh (c * ‖u + v‖) := by
    simp [w, g]
  have hw0 : w 0 = Real.cosh (c * D) * Real.cosh (c * ‖u‖) +
      (Real.sinh (c * D) / (c * D)) *
        (2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) := by
    have h0 := deriv_cosh_norm_add_smul_zero u v c
    simp only [w, g, a, sub_zero, mul_one, zero_smul, add_zero]
    rw [h0]
    ring
  linarith

/-- **Pinelis deterministic single-step $\cosh$-norm bound.** For any vectors `u, v` in a real
inner product space with `‖v‖ ≤ D` and any `c : ℝ`,
`Real.cosh (c * ‖u + v‖) ≤ Real.cosh (c * D) * Real.cosh (c * ‖u‖) +`
`(Real.sinh (c * D) / (c * D)) * (2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u‖ ^ 2) * ⟪u, v⟫_ℝ)`.
-/
theorem cosh_norm_add_le_cosh_mul_cosh_add_inner {u v : H} {D : ℝ} (hv : ‖v‖ ≤ D) (c : ℝ) :
    Real.cosh (c * ‖u + v‖) ≤
      Real.cosh (c * D) * Real.cosh (c * ‖u‖) +
        (Real.sinh (c * D) / (c * D)) *
          (2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) := by
  have hD_nonneg : 0 ≤ D := (norm_nonneg v).trans hv
  rcases eq_or_lt_of_le hD_nonneg with rfl | hD_pos
  · have hv0 : v = 0 := norm_le_zero_iff.mp hv
    simp [hv0]
  · rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have h_pos := cosh_norm_add_le_of_pos (u := u) hv (neg_pos.mpr hc_neg) hD_pos
      simpa [neg_mul, Real.cosh_neg, Real.sinh_neg, neg_div_neg_eq, neg_sq] using h_pos
    · simp
    · exact cosh_norm_add_le_of_pos hv hc_pos hD_pos

end Deterministic

section Expectation

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Integrability of `ω ↦ Real.cosh (c * ‖u + X ω‖)` for an integrable a.e. norm-bounded random
vector `X` on a finite measure space. -/
theorem integrable_cosh_mul_norm_add [IsFiniteMeasure P] {X : Ω → H} (hX : Integrable X P)
    {D : ℝ} (h_bound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ D) (u : H) (c : ℝ) :
    Integrable (fun ω ↦ Real.cosh (c * ‖u + X ω‖)) P := by
  have h_cont : Continuous fun x : H ↦ Real.cosh (c * ‖u + x‖) :=
    Real.continuous_cosh.comp (continuous_const.mul (continuous_const.add continuous_id).norm)
  refine (integrable_const (Real.cosh (|c| * (‖u‖ + max D 0)))).mono'
    (h_cont.comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
  filter_upwards [h_bound] with ω hω
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh, abs_mul, abs_mul,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (abs_nonneg c),
    abs_of_nonneg (add_nonneg (norm_nonneg u) (le_max_right D 0))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  linarith [norm_add_le u (X ω), hω, le_max_left D 0]

/-- **Pinelis single-step $\cosh$ expectation bound.** For a Bochner integrable zero-mean random
vector `X : Ω → H` on a probability space with `‖X ω‖ ≤ D` a.s.,
`∫ ω, Real.cosh (c * ‖u + X ω‖) ∂P ≤ Real.cosh (c * D) * Real.cosh (c * ‖u‖)`. -/
theorem integral_cosh_mul_norm_add_le_cosh_mul [IsProbabilityMeasure P] {X : Ω → H}
    (hX : Integrable X P) (h_mean : ∫ ω, X ω ∂P = 0)
    {D : ℝ} (h_bound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ D) (u : H) (c : ℝ) :
    ∫ ω, Real.cosh (c * ‖u + X ω‖) ∂P ≤ Real.cosh (c * D) * Real.cosh (c * ‖u‖) := by
  set α : ℝ := (Real.sinh (c * D) / (c * D)) *
    (2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u‖ ^ 2))
  let L : H →L[ℝ] ℝ := α • innerSL ℝ u
  have hL_apply (v : H) : L v = (Real.sinh (c * D) / (c * D)) *
      (2 * c ^ 2 * deriv evenCoshSeries (c ^ 2 * ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) := by
    simp only [L, smul_apply, innerSL_apply_apply, smul_eq_mul, α]
    ring
  have h_lhs_int : Integrable (fun ω ↦ Real.cosh (c * ‖u + X ω‖)) P :=
    integrable_cosh_mul_norm_add hX h_bound u c
  have h_rhs_int : Integrable (fun ω ↦ Real.cosh (c * D) * Real.cosh (c * ‖u‖) + L (X ω)) P :=
    (integrable_const _).add (L.integrable_comp hX)
  have h_ae : ∀ᵐ ω ∂P,
      Real.cosh (c * ‖u + X ω‖) ≤ Real.cosh (c * D) * Real.cosh (c * ‖u‖) + L (X ω) := by
    filter_upwards [h_bound] with ω hω
    rw [hL_apply]
    exact cosh_norm_add_le_cosh_mul_cosh_add_inner hω c
  calc
    ∫ ω, Real.cosh (c * ‖u + X ω‖) ∂P
        ≤ ∫ ω, (Real.cosh (c * D) * Real.cosh (c * ‖u‖) + L (X ω)) ∂P :=
      integral_mono_ae h_lhs_int h_rhs_int h_ae
    _ = Real.cosh (c * D) * Real.cosh (c * ‖u‖) + ∫ ω, L (X ω) ∂P := by
      rw [integral_add (integrable_const _) (L.integrable_comp hX), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    _ = Real.cosh (c * D) * Real.cosh (c * ‖u‖) := by
      rw [L.integral_comp_comm hX, h_mean, map_zero, add_zero]

/-- **Pinelis single-step sub-Gaussian $\cosh$ expectation bound.** For a Bochner integrable
zero-mean random vector `X : Ω → H` on a probability space with `‖X ω‖ ≤ D` a.s.,
`∫ ω, Real.cosh (c * ‖u + X ω‖) ∂P ≤ Real.exp (c ^ 2 * D ^ 2 / 2) * Real.cosh (c * ‖u‖)`. -/
theorem integral_cosh_mul_norm_add_le [IsProbabilityMeasure P] {X : Ω → H}
    (hX : Integrable X P) (h_mean : ∫ ω, X ω ∂P = 0)
    {D : ℝ} (h_bound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ D) (u : H) (c : ℝ) :
    ∫ ω, Real.cosh (c * ‖u + X ω‖) ∂P ≤
      Real.exp (c ^ 2 * D ^ 2 / 2) * Real.cosh (c * ‖u‖) := by
  refine (integral_cosh_mul_norm_add_le_cosh_mul hX h_mean h_bound u c).trans ?_
  have hcosh : Real.cosh (c * D) ≤ Real.exp (c ^ 2 * D ^ 2 / 2) := by
    simpa [mul_pow] using Real.cosh_le_exp_half_sq (c * D)
  exact mul_le_mul_of_nonneg_right hcosh (Real.cosh_pos _).le

end Expectation

end PinelisSingleStep

/-! ### 3. Inductive $\cosh$-MGF bound and Pinelis–Hoeffding tail inequalities -/

section InductiveMGFAndTails

section SeparableReduction

variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup H]

private lemma ae_norm_sum_le {X : ι → Ω → H} {s : Finset ι} {D : ι → ℝ}
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D i) :
    ∀ᵐ ω ∂P, ‖∑ i ∈ s, X i ω‖ ≤ ∑ i ∈ s, D i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    filter_upwards [h_bound a (mem_insert_self a t),
      ih fun i hi ↦ h_bound i (mem_insert_of_mem hi)] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [norm_add_le (X a ω) (∑ i ∈ t, X i ω)]

/-- Integrability of `ω ↦ Real.cosh (c * ‖∑ i ∈ s, X i ω‖)` for integrable a.e. bounded
random vectors in a Hilbert space. -/
theorem integrable_cosh_mul_norm_sum [IsFiniteMeasure P] {X : ι → Ω → H} {s : Finset ι}
    (h_int : ∀ i ∈ s, Integrable (X i) P) {D : ι → ℝ}
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D i) (c : ℝ) :
    Integrable (fun ω ↦ Real.cosh (c * ‖∑ i ∈ s, X i ω‖)) P := by
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    integrable_finsetSum s h_int
  simpa using integrable_cosh_mul_norm_add hsum_int (ae_norm_sum_le h_bound) 0 c

/-- Integrability of `ω ↦ Real.exp (c * ‖∑ i ∈ s, X i ω‖)` for integrable a.e. bounded
random vectors in a Hilbert space. -/
theorem integrable_exp_mul_norm_sum [IsFiniteMeasure P] {X : ι → Ω → H} {s : Finset ι}
    (h_int : ∀ i ∈ s, Integrable (X i) P) {D : ι → ℝ}
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D i) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * ‖∑ i ∈ s, X i ω‖)) P := by
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    integrable_finsetSum s h_int
  have h_cont : Continuous fun x : H ↦ Real.exp (c * ‖x‖) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  refine (integrable_const (Real.exp (|c| * max (∑ i ∈ s, D i) 0))).mono'
    (h_cont.comp_aestronglyMeasurable hsum_int.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_sum_le h_bound] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have h_le : c * ‖∑ i ∈ s, X i ω‖ ≤ |c| * max (∑ i ∈ s, D i) 0 := by
    calc
      c * ‖∑ i ∈ s, X i ω‖ ≤ |c| * ‖∑ i ∈ s, X i ω‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
      _ ≤ |c| * max (∑ i ∈ s, D i) 0 :=
        mul_le_mul_of_nonneg_left (hω.trans (le_max_left _ 0)) (abs_nonneg c)
  exact h_le

end SeparableReduction

section FubiniInduction

private lemma integral_add_eq_double_integral_and_integrable {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {U V : Ω → E} (hUV : IndepFun U V P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {G : E → ℝ} (hG : Continuous G)
    (h_int : Integrable (fun ω ↦ G (U ω + V ω)) P) :
    (∫ ω, G (U ω + V ω) ∂P = ∫ ω₁, (∫ ω₂, G (U ω₁ + V ω₂) ∂P) ∂P) ∧
      Integrable (fun ω₁ ↦ ∫ ω₂, G (U ω₁ + V ω₂) ∂P) P := by
  let g : E × E → ℝ := fun p ↦ G (p.1 + p.2)
  have hg_cont : Continuous g := hG.comp continuous_add
  have h_prod_int : Integrable g ((P.map U).prod (P.map V)) := by
    rwa [← hUV.map_prod_eq_prod_map_map hU hV,
      integrable_map_measure hg_cont.aestronglyMeasurable (hU.prodMk hV)]
  have h_inner_eq (u : E) : ∫ v, G (u + v) ∂(P.map V) = ∫ ω₂, G (u + V ω₂) ∂P :=
    integral_map hV (hG.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have h_left := h_prod_int.integral_prod_left
  refine ⟨?_, ((integrable_map_measure h_left.aestronglyMeasurable hU).mp h_left).congr
    (Eventually.of_forall fun ω₁ ↦ h_inner_eq (U ω₁))⟩
  calc
    ∫ ω, G (U ω + V ω) ∂P = ∫ p, g p ∂(P.map (fun ω ↦ (U ω, V ω))) :=
      (integral_map (hU.prodMk hV) hg_cont.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map U).prod (P.map V)) := by rw [hUV.map_prod_eq_prod_map_map hU hV]
    _ = ∫ u, (∫ v, G (u + v) ∂(P.map V)) ∂(P.map U) := integral_prod g h_prod_int
    _ = ∫ ω₁, (∫ v, G (U ω₁ + v) ∂(P.map V)) ∂P := integral_map hU h_left.aestronglyMeasurable
    _ = ∫ ω₁, (∫ ω₂, G (U ω₁ + V ω₂) ∂P) ∂P := by simp_rw [h_inner_eq]

private lemma integral_cosh_mul_norm_add_sum_le_separable {Ω ι E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ι → Ω → E} (h_indep : iIndepFun Y P) {s : Finset ι}
    (h_int : ∀ i ∈ s, Integrable (Y i) P) (h_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    {D : ι → ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ D i) (c : ℝ) (u : E) :
    ∫ ω, Real.cosh (c * ‖u + ∑ i ∈ s, Y i ω‖) ∂P ≤
      Real.exp (c ^ 2 * (∑ i ∈ s, D i ^ 2) / 2) * Real.cosh (c * ‖u‖) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | insert a t ha ih =>
    have h_int_t : ∀ i ∈ t, Integrable (Y i) P := fun i hi ↦ h_int i (mem_insert_of_mem hi)
    have h_mean_t : ∀ i ∈ t, ∫ ω, Y i ω ∂P = 0 := fun i hi ↦ h_mean i (mem_insert_of_mem hi)
    have h_bound_t : ∀ i ∈ t, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ D i :=
      fun i hi ↦ h_bound i (mem_insert_of_mem hi)
    have ha_int : Integrable (Y a) P := h_int a (mem_insert_self a t)
    have ha_mean : ∫ ω, Y a ω ∂P = 0 := h_mean a (mem_insert_self a t)
    have ha_bound : ∀ᵐ ω ∂P, ‖Y a ω‖ ≤ D a := h_bound a (mem_insert_self a t)
    let V : Ω → E := fun ω ↦ ∑ i ∈ t, Y i ω
    have hV_int : Integrable V P := integrable_finsetSum t h_int_t
    have hV_bound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ ∑ i ∈ t, D i := ae_norm_sum_le h_bound_t
    have h_sum_int : Integrable (fun ω ↦ Y a ω + V ω) P := ha_int.add hV_int
    have h_sum_bound : ∀ᵐ ω ∂P, ‖Y a ω + V ω‖ ≤ D a + ∑ i ∈ t, D i := by
      filter_upwards [ha_bound, hV_bound] with ω h1 h2
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hUV : IndepFun (Y a) V P := by
      have h_res := (h_indep.restrict (insert a t)).indepFun_finsetSum_of_notMem₀
        (i := ⟨a, mem_insert_self a t⟩)
        (s := t.attach.map ⟨fun x ↦ ⟨x.val, mem_insert_of_mem x.property⟩,
          fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩)
        (fun x ↦ (h_int x.val x.property).aemeasurable)
        (fun hmem ↦ by
          obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
          exact ha (Subtype.mk.inj hx ▸ x.property))
      refine h_res.symm.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun ω ↦ ?_)
      simp only [Finset.restrict, Finset.sum_apply, sum_map]
      exact Finset.sum_attach t (fun i ↦ Y i ω)
    let G : E → ℝ := fun x ↦ Real.cosh (c * ‖u + x‖)
    have hG_cont : Continuous G :=
      Real.continuous_cosh.comp (continuous_const.mul (continuous_const.add continuous_id).norm)
    have h_fub := integral_add_eq_double_integral_and_integrable hUV ha_int.aemeasurable
      hV_int.aemeasurable hG_cont (integrable_cosh_mul_norm_add h_sum_int h_sum_bound u c)
    have h_inner (v : E) :
        ∫ ω₂, Real.cosh (c * ‖u + (v + V ω₂)‖) ∂P ≤
          Real.exp (c ^ 2 * (∑ i ∈ t, D i ^ 2) / 2) * Real.cosh (c * ‖u + v‖) := by
      simpa [V, add_assoc] using ih h_int_t h_mean_t h_bound_t (u + v)
    have h_outer :
        ∫ ω₁, Real.cosh (c * ‖u + Y a ω₁‖) ∂P ≤
          Real.exp (c ^ 2 * D a ^ 2 / 2) * Real.cosh (c * ‖u‖) :=
      integral_cosh_mul_norm_add_le ha_int ha_mean ha_bound u c
    simp_rw [Finset.sum_insert ha]
    calc
      ∫ ω, Real.cosh (c * ‖u + (Y a ω + V ω)‖) ∂P
          = ∫ ω₁, (∫ ω₂, G (Y a ω₁ + V ω₂) ∂P) ∂P := h_fub.1
      _ ≤ ∫ ω₁, Real.exp (c ^ 2 * (∑ i ∈ t, D i ^ 2) / 2) * Real.cosh (c * ‖u + Y a ω₁‖) ∂P :=
        integral_mono h_fub.2
          ((integrable_cosh_mul_norm_add ha_int ha_bound u c).const_mul _)
          fun ω₁ ↦ h_inner (Y a ω₁)
      _ = Real.exp (c ^ 2 * (∑ i ∈ t, D i ^ 2) / 2) *
            ∫ ω₁, Real.cosh (c * ‖u + Y a ω₁‖) ∂P := integral_const_mul _ _
      _ ≤ Real.exp (c ^ 2 * (∑ i ∈ t, D i ^ 2) / 2) *
            (Real.exp (c ^ 2 * D a ^ 2 / 2) * Real.cosh (c * ‖u‖)) :=
        mul_le_mul_of_nonneg_left h_outer (Real.exp_pos _).le
      _ = Real.exp (c ^ 2 * (D a ^ 2 + ∑ i ∈ t, D i ^ 2) / 2) * Real.cosh (c * ‖u‖) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

end FubiniInduction

section MainInequalities

variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- **Pinelis inductive $\cosh$-MGF bound in an arbitrary real Hilbert space.** For mutually
independent centered integrable random vectors `(X i)_{i ∈ s}` with `‖X i ω‖ ≤ D i` a.s.,
`∫ ω, Real.cosh (c * ‖∑ i ∈ s, X i ω‖) ∂P ≤ Real.exp (c ^ 2 * (∑ i ∈ s, D i ^ 2) / 2)`
for every `c : ℝ`. -/
theorem iIndepFun.integral_cosh_mul_norm_sum_le {X : ι → Ω → H} (h_indep : iIndepFun X P)
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    {D : ι → ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D i) (c : ℝ) :
    ∫ ω, Real.cosh (c * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      Real.exp (c ^ 2 * (∑ i ∈ s, D i ^ 2) / 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  let f : s → Ω → H := fun i ↦ (h_int i.val i.property).aestronglyMeasurable.mk (X i.val)
  have hf_ae (i : s) : f i =ᵐ[P] X i.val :=
    (h_int i.val i.property).aestronglyMeasurable.ae_eq_mk.symm
  have hf_meas (i : s) : StronglyMeasurable (f i) :=
    (h_int i.val i.property).aestronglyMeasurable.stronglyMeasurable_mk
  let U : Set H := ⋃ i : s, Set.range (f i)
  have hU_sep : TopologicalSpace.IsSeparable U :=
    TopologicalSpace.isSeparable_iUnion.mpr fun i ↦ (hf_meas i).isSeparable_range
  let E₀ : Submodule ℝ H := (Submodule.span ℝ U).topologicalClosure
  have : TopologicalSpace.SeparableSpace E₀ := hU_sep.span.closure.separableSpace
  have : SecondCountableTopology E₀ := UniformSpace.secondCountable_of_separable E₀
  have : CompleteSpace E₀ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Y : s → Ω → E₀ := fun i ω ↦
    ⟨f i ω, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self ω⟩))⟩
  have hY_meas (i : s) : Measurable (Y i) :=
    (hf_meas i).measurable.subtype_mk
  have hY_indep : iIndepFun Y P := by
    have h_coe_indep : iIndepFun (fun i : s ↦ ((↑) : E₀ → H) ∘ Y i) P :=
      (h_indep.restrict s).congr fun i ↦ (hf_ae i).symm
    have h_emb : MeasurableEmbedding ((↑) : E₀ → H) :=
      MeasurableEmbedding.subtypeVal (Submodule.isClosed_topologicalClosure _).measurableSet
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h_coe_indep ⊢
    intro S sets hS
    have h_eq (i : s) : Y i ⁻¹' sets i = (((↑) : E₀ → H) ∘ Y i) ⁻¹' ((↑) '' sets i) := by
      ext ω
      simp
    simp_rw [h_eq]
    exact h_coe_indep S fun i hi ↦ h_emb.measurableSet_image.mpr (hS i hi)
  have hY_int (i : s) : Integrable (Y i) P := by
    refine (integrable_norm_iff (μ := P) (hY_meas i).aestronglyMeasurable).mp ?_
    exact (h_int i.val i.property).norm.congr (by filter_upwards [hf_ae i] with ω hω; simp [Y, hω])
  have hY_mean (i : s) : ∫ ω, Y i ω ∂P = 0 := by
    apply E₀.subtypeₗᵢ.injective
    rw [map_zero, ← E₀.subtypeₗᵢ.integral_comp_comm (Y i)]
    exact (integral_congr_ae (hf_ae i)).trans (h_mean i.val i.property)
  have hY_bound (i : s) : ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ D i.val := by
    filter_upwards [hf_ae i, h_bound i.val i.property] with ω h1 h2
    simpa [Y, h1] using h2
  have h_sep_bound := integral_cosh_mul_norm_add_sum_le_separable hY_indep (s := Finset.univ)
    (fun i _ ↦ hY_int i) (fun i _ ↦ hY_mean i) (fun i _ ↦ hY_bound i) c 0
  have h_norm_ae : (fun ω ↦ Real.cosh (c * ‖∑ i ∈ s, X i ω‖)) =ᵐ[P]
      fun ω ↦ Real.cosh (c * ‖(0 : E₀) + ∑ i : s, Y i ω‖) := by
    have h_all : ∀ᵐ ω ∂P, ∀ i : s, f i ω = X i.val ω := ae_all_iff.mpr hf_ae
    filter_upwards [h_all] with ω hω
    congr 2
    rw [zero_add, ← E₀.subtypeₗᵢ.norm_map, map_sum]
    have h_sum_eq : (∑ i : s, (Y i ω : H)) = ∑ i ∈ s, X i ω := by
      rw [← Finset.sum_coe_sort s (fun i ↦ X i ω)]
      exact Finset.sum_congr rfl fun i _ ↦ hω i
    rw [show (∑ x : s, E₀.subtypeₗᵢ (Y x ω)) = ∑ x : s, (Y x ω : H) from rfl, h_sum_eq]
  rw [integral_congr_ae h_norm_ae]
  refine h_sep_bound.trans_eq ?_
  rw [norm_zero, mul_zero, Real.cosh_zero, mul_one, ← Finset.sum_coe_sort s (fun i ↦ D i ^ 2)]

/-- **Pinelis exponential moment bound in an arbitrary real Hilbert space.** For mutually
independent centered integrable random vectors `(X i)_{i ∈ s}` with `‖X i ω‖ ≤ D i` a.s.,
`∫ ω, Real.exp (c * ‖∑ i ∈ s, X i ω‖) ∂P ≤ 2 * Real.exp (c ^ 2 * (∑ i ∈ s, D i ^ 2) / 2)`
for every `c : ℝ`. -/
theorem iIndepFun.integral_exp_mul_norm_sum_le_of_norm_le {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    {D : ι → ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D i) (c : ℝ) :
    ∫ ω, Real.exp (c * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      2 * Real.exp (c ^ 2 * (∑ i ∈ s, D i ^ 2) / 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hexp_int := integrable_exp_mul_norm_sum h_int h_bound c
  have hcosh_int := (integrable_cosh_mul_norm_sum h_int h_bound c).const_mul 2
  have h_pt (ω : Ω) : Real.exp (c * ‖∑ i ∈ s, X i ω‖) ≤ 2 * Real.cosh (c * ‖∑ i ∈ s, X i ω‖) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(c * ‖∑ i ∈ s, X i ω‖))]
  calc
    ∫ ω, Real.exp (c * ‖∑ i ∈ s, X i ω‖) ∂P
        ≤ ∫ ω, 2 * Real.cosh (c * ‖∑ i ∈ s, X i ω‖) ∂P := integral_mono hexp_int hcosh_int h_pt
    _ = 2 * ∫ ω, Real.cosh (c * ‖∑ i ∈ s, X i ω‖) ∂P := integral_const_mul _ _
    _ ≤ 2 * Real.exp (c ^ 2 * (∑ i ∈ s, D i ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (h_indep.integral_cosh_mul_norm_sum_le h_int h_mean h_bound c)
        (by norm_num)

/-- **Pinelis Hilbert-space Hoeffding inequality (heterogeneous norm bounds, weak threshold).**
For mutually independent centered integrable random vectors `(X i)_{i ∈ s}` with
`‖X i ω‖ ≤ D i` a.s. and `0 < ∑ i ∈ s, D i ^ 2`, every `t ≥ 0` satisfies
`P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * Real.exp (-(t ^ 2) / (2 * ∑ i ∈ s, D i ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_ge_le {X : ι → Ω → H} (h_indep : iIndepFun X P)
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    {D : ι → ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D i)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < ∑ i ∈ s, D i ^ 2) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ∑ i ∈ s, D i ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set V : ℝ := ∑ i ∈ s, D i ^ 2
  set c : ℝ := t / V
  have hc : 0 ≤ c := div_nonneg ht hV.le
  have hexp_int : Integrable (fun ω ↦ Real.exp (c * ‖∑ i ∈ s, X i ω‖)) P :=
    integrable_exp_mul_norm_sum h_int h_bound c
  have hmarkov := measure_ge_le_exp_mul_mgf t hc hexp_int
  have hmgf := h_indep.integral_exp_mul_norm_sum_le_of_norm_le h_int h_mean h_bound c
  have hexp_eq : Real.exp (-c * t) * (2 * Real.exp (c ^ 2 * V / 2)) =
      2 * Real.exp (-(t ^ 2) / (2 * V)) := by
    have hV_ne : V ≠ 0 := hV.ne'
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp [c]
    field_simp
    ring
  calc
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖}
        ≤ Real.exp (-c * t) * mgf (fun ω ↦ ‖∑ i ∈ s, X i ω‖) P c := hmarkov
    _ ≤ Real.exp (-c * t) * (2 * Real.exp (c ^ 2 * V / 2)) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = 2 * Real.exp (-(t ^ 2) / (2 * V)) := hexp_eq

/-- **Pinelis Hilbert-space Hoeffding inequality (heterogeneous norm bounds, strict threshold).**
Under the hypotheses of `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le`,
`P.real {ω | t < ‖∑ i ∈ s, X i ω‖} ≤ 2 * Real.exp (-(t ^ 2) / (2 * ∑ i ∈ s, D i ^ 2))`. -/
theorem iIndepFun.measureReal_norm_sum_gt_le {X : ι → Ω → H} (h_indep : iIndepFun X P)
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    {D : ι → ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D i)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < ∑ i ∈ s, D i ^ 2) :
    P.real {ω | t < ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ∑ i ∈ s, D i ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_norm_sum_ge_le h_int h_mean h_bound ht hV)

/-- **Pinelis Hilbert-space Hoeffding inequality (uniform norm bound, weak threshold).**
For mutually independent centered integrable random vectors `(X i)_{i ∈ s}` with
`‖X i ω‖ ≤ D` a.s. and `0 < (#s : ℝ) * D ^ 2`, every `t ≥ 0` satisfies
`P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * Real.exp (-(t ^ 2) / (2 * ((#s : ℝ) * D ^ 2)))`. -/
private theorem iIndepFun.measureReal_norm_sum_ge_le_of_norm_le {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    {D : ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < (#s : ℝ) * D ^ 2) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((#s : ℝ) * D ^ 2))) := by
  have hsum : (∑ _i ∈ s, D ^ 2) = (#s : ℝ) * D ^ 2 := by simp
  simpa [hsum] using h_indep.measureReal_norm_sum_ge_le h_int h_mean (D := fun _ ↦ D) h_bound ht
    (by simpa [hsum] using hV)

/-- **Pinelis Hilbert-space Hoeffding inequality (uniform norm bound, strict threshold).**
Under the hypotheses of `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_norm_le`,
`P.real {ω | t < ‖∑ i ∈ s, X i ω‖} ≤ 2 * Real.exp (-(t ^ 2) / (2 * ((#s : ℝ) * D ^ 2)))`. -/
private theorem iIndepFun.measureReal_norm_sum_gt_le_of_norm_le {X : ι → Ω → H}
    (h_indep : iIndepFun X P) {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (X i) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    {D : ℝ} (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D)
    {t : ℝ} (ht : 0 ≤ t) (hV : 0 < (#s : ℝ) * D ^ 2) :
    P.real {ω | t < ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((#s : ℝ) * D ^ 2))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_norm_sum_ge_le_of_norm_le h_int h_mean h_bound ht hV)

/-- **Pinelis Hilbert-space Hoeffding inequality for empirical averages on `Fin n`.**
For `n ≥ 1` mutually independent centered integrable random vectors `X : Fin n → Ω → H` with
`‖X i ω‖ ≤ D` a.s. (`0 < D`) and `0 ≤ t`,
`P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤ 2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * D ^ 2))`.
-/
theorem iIndepFun.measureReal_norm_average_ge_le_of_norm_le {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → H} (h_indep : iIndepFun X P) (h_int : ∀ i, Integrable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {D : ℝ} (hD : 0 < D) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * D ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hV : 0 < (#(Finset.univ : Finset (Fin n)) : ℝ) * D ^ 2 := by
    simpa using mul_pos hn_pos (sq_pos_of_pos hD)
  have h_set : {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} =
      {ω | (n : ℝ) * t ≤ ‖∑ i ∈ Finset.univ, X i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      le_inv_mul_iff₀ hn_pos]
  rw [h_set]
  refine (h_indep.measureReal_norm_sum_ge_le_of_norm_le (s := Finset.univ)
    (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_bound i)
    (mul_nonneg hn_pos.le ht) hV).trans_eq ?_
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hD_ne : D ≠ 0 := hD.ne'
  simp only [Finset.card_univ, Fintype.card_fin]
  congr 2
  field_simp

/-- **Quantile form of Pinelis's Hilbert-space Hoeffding inequality (weak threshold).**
For `n ≥ 1` mutually independent centered integrable random vectors `X : Fin n → Ω → H` with
`‖X i ω‖ ≤ D` a.s. (`0 < D`) and `δ ∈ (0, 1]`,
`P.real {ω | D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n ≤ ‖(n : ℝ)⁻¹ • ∑ i, X i ω‖} ≤ δ`.
-/
theorem iIndepFun.measureReal_norm_average_ge_sqrt_log_le {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → H} (h_indep : iIndepFun X P) (h_int : ∀ i, Integrable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {D : ℝ} (hD : 0 < D) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    P.real {ω | D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n ≤
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_log_nonneg : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
  set t : ℝ := D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n
  have ht : 0 ≤ t := by positivity
  refine (h_indep.measureReal_norm_average_ge_le_of_norm_le
    hn h_int h_mean hD h_bound ht).trans_eq ?_
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hD_ne : D ≠ 0 := hD.ne'
  have h_exp_arg : -(n : ℝ) * t ^ 2 / (2 * D ^ 2) = Real.log (δ / 2) := by
    have hsq1 : Real.sqrt (2 * Real.log (2 / δ)) ^ 2 = 2 * Real.log (2 / δ) :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    calc
      -(n : ℝ) * t ^ 2 / (2 * D ^ 2)
          = -(n : ℝ) * (D ^ 2 * Real.sqrt (2 * Real.log (2 / δ)) ^ 2 / Real.sqrt n ^ 2) /
              (2 * D ^ 2) := by dsimp [t]; ring
      _ = -(n : ℝ) * (D ^ 2 * (2 * Real.log (2 / δ)) / n) / (2 * D ^ 2) := by
        rw [hsq1, hsq2]
      _ = -Real.log (2 / δ) := by field_simp
      _ = Real.log (δ / 2) := by rw [← Real.log_inv, inv_div]
  rw [h_exp_arg, Real.exp_log (by positivity)]
  ring

/-- **Quantile form of Pinelis's Hilbert-space Hoeffding inequality (strict threshold).**
Under the hypotheses of `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_sqrt_log_le`,
`P.real {ω | D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n < ‖(n : ℝ)⁻¹ • ∑ i, X i ω‖} ≤ δ`.
-/
theorem iIndepFun.measureReal_norm_average_gt_sqrt_log_le {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → H} (h_indep : iIndepFun X P) (h_int : ∀ i, Integrable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {D : ℝ} (hD : 0 < D) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    P.real {ω | D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n <
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_norm_average_ge_sqrt_log_le hn h_int h_mean hD h_bound hδ₀ hδ₁)

/-- **High-probability confidence form of Pinelis's Hilbert-space Hoeffding inequality.**
For `n ≥ 1` mutually independent centered integrable random vectors `X : Fin n → Ω → H` with
`‖X i ω‖ ≤ D` a.s. (`0 < D`) and `δ ∈ (0, 1]`,
`1 - δ ≤`
`P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i, X i ω‖ ≤ D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n}`.
-/
theorem iIndepFun.one_sub_le_measureReal_norm_average_le_sqrt_log {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → H} (h_indep : iIndepFun X P) (h_int : ∀ i, Integrable (X i) P)
    (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {D : ℝ} (hD : 0 < D) (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 - δ ≤
      P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ≤
        D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set r : ℝ := D * Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n
  have hZ_meas : AEStronglyMeasurable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖) P :=
    ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (h_int i).aestronglyMeasurable).const_smul (n : ℝ)⁻¹).norm
  have h_null : NullMeasurableSet {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ≤ r} P :=
    hZ_meas.nullMeasurableSet_le aestronglyMeasurable_const
  have h_compl_eq :
      {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ≤ r}ᶜ =
        {ω | r < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} := by
    ext ω
    simp [not_le]
  have h_compl :
      P.real {ω | r < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖} =
        1 - P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ≤ r} := by
    rw [← h_compl_eq, measureReal_compl₀ h_null, probReal_univ]
  have h_gt := h_indep.measureReal_norm_average_gt_sqrt_log_le hn h_int h_mean hD h_bound hδ₀ hδ₁
  linarith

end MainInequalities

end InductiveMGFAndTails

/-! ### 4. Domain-authentic non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- **Non-vacuity witness for Pinelis's Hilbert-space Hoeffding inequality.**
On the nontrivial real Hilbert space `EuclideanSpace ℝ (Fin 2)` equipped with the product of two
independent Rademacher measures, the Rademacher-scaled orthonormal basis vectors `ω ↦ ω i • eᵢ`
are mutually independent, Bochner integrable, centered, unit-norm a.s., and satisfy both a
strictly nontrivial sum tail bound `≤ 2 * exp (-1) < 1` and a quantile confidence bound at
`δ = 1 / 2`. -/
theorem exists_nontrivial_pinelisHoeffding_witness :
    ∃ (P : Measure (Fin 2 → ℝ))
      (X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, Integrable (X i) P) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧ (∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (1 : ℝ)) ∧
        P.real {ω | (2 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} ≤ 2 * Real.exp (-1) ∧
        2 * Real.exp (-1 : ℝ) < 1 ∧
        P.real {ω | (1 : ℝ) * Real.sqrt (2 * Real.log (2 / (1 / 2))) / Real.sqrt 2 ≤
          ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, X i ω‖} ≤ 1 / 2 := by
  let P : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e i
  have hcoord_cont (i : Fin 2) : Continuous (fun r : ℝ ↦ r • e i) :=
    continuous_id.smul continuous_const
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun i r ↦ r • e i) (fun i ↦ (hcoord_cont i).measurable.aemeasurable)
  have h_meas (i : Fin 2) : AEStronglyMeasurable (X i) P :=
    ((hcoord_cont i).comp (continuous_apply i)).aestronglyMeasurable
  have h_eval (i : Fin 2) :
      MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω i) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
  have h_mean (i : Fin 2) : ∫ ω, X i ω ∂P = 0 := by
    have h_int : ∫ ω, ω i • e i ∂P = ∫ r, r • e i ∂TauCeti.Probability.rademacherMeasure := by
      rw [← (h_eval i).map_eq,
        integral_map (h_eval i).measurable.aemeasurable (hcoord_cont i).aestronglyMeasurable]
    rw [show ∫ ω, X i ω ∂P = ∫ ω, ω i • e i ∂P from rfl, h_int,
      TauCeti.Probability.integral_rademacherMeasure]
    simp
  have h_ae_abs (i : Fin 2) : ∀ᵐ ω ∂P, |ω i| = 1 := by
    filter_upwards [(h_eval i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)] with ω hω
    rcases hω with h | h <;> simp [show ω i = _ from h]
  have h_bound (i : Fin 2) : ∀ᵐ ω ∂P, ‖X i ω‖ ≤ (1 : ℝ) := by
    filter_upwards [h_ae_abs i] with ω hω
    simp [X, e, norm_smul, hω]
  have h_int (i : Fin 2) : Integrable (X i) P :=
    Integrable.of_bound (h_meas i) 1 (h_bound i)
  have h_tail :
      P.real {ω | (2 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} ≤ 2 * Real.exp (-1) := by
    have h := h_indep.measureReal_norm_sum_ge_le_of_norm_le (s := Finset.univ)
      (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i) (fun i _ ↦ h_bound i)
      (t := 2) (by norm_num) (by norm_num)
    rwa [show -((2 : ℝ) ^ 2) / (2 * ((#(Finset.univ : Finset (Fin 2)) : ℝ) * (1 : ℝ) ^ 2)) =
      -1 by norm_num] at h
  have h_lt_one : 2 * Real.exp (-1 : ℝ) < 1 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact hexp1
  have h_quant := h_indep.measureReal_norm_average_ge_sqrt_log_le (n := 2) (by norm_num)
    h_int h_mean (D := 1) (by norm_num) h_bound (δ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨P, X, inferInstance, inferInstance, h_indep, h_int, h_mean, h_bound, h_tail, h_lt_one,
    by simpa using h_quant⟩

end NonVacuityWitness

end ProbabilityTheory
