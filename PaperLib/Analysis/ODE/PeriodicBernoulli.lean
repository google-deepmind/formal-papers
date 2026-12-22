module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Periodic Time Averages and Non-Autonomous Bernoulli–Logistic ODEs

Periodic time averages, cohomological exponential multipliers, and the non-autonomous
Bernoulli–logistic ODE `v'(t) = v(t) * (a(t) - b(t) * v(t))`:

1. `ODE.periodicAverage` (linearity, monotonicity, shift invariance, asymptotic drift) and
   `ODE.periodicExpMultiplier` (continuity, periodicity, derivative, uniform positive bounds).
2. `ODE.IsBernoulliLogisticSolOn`, `ODE.IsBernoulliLogisticSol`, explicit forward IVP solution
   `ODE.bernoulliLogisticIVP`, unique positive `ω`-periodic solution `ODE.bernoulliPeriodicSol`
   with global attractivity on `[t₀, ∞)`, reciprocal comparison principles, and uniform continuous
   dependence under nonnegative periodic crowding perturbations.
3. Constant-coefficient specialization, positive/negative solution witnesses, and a sign-changing
   crowding counterexample demonstrating sharpness of `0 ≤ b`.

## Main declarations

- `ODE.periodicAverage`, `ODE.periodicAverage_const`,
  `ODE.integral_periodic_eq_mul_periodicAverage`,
  `ODE.tendsto_integral_atTop_of_periodicAverage_pos`,
  `ODE.tendsto_integral_atBot_of_periodicAverage_neg`
- `ODE.periodicExpMultiplier`, `ODE.periodic_periodicExpMultiplier`,
  `ODE.hasDerivAt_periodicExpMultiplier`, `ODE.exists_pos_bounds_periodicExpMultiplier`
- `ODE.IsBernoulliLogisticSolOn`, `ODE.IsBernoulliLogisticSol`,
  `ODE.bernoulliLogisticIVP`, `ODE.isBernoulliLogisticSolOn_bernoulliLogisticIVP_Ici`,
  `ODE.eqOn_bernoulliLogisticIVP_of_isBernoulliLogisticSolOn`
- `ODE.bernoulliPeriodicConst`, `ODE.bernoulliPeriodicSol`,
  `ODE.bernoulliPeriodicSol_pos`, `ODE.periodic_bernoulliPeriodicSol`,
  `ODE.isBernoulliLogisticSol_bernoulliPeriodicSol`,
  `ODE.eq_bernoulliPeriodicSol_of_periodic_sol`,
  `ODE.tendsto_abs_sub_bernoulliPeriodicSol_nhds_zero`
- `ODE.bernoulliLogistic_upper_comparison_Ici`,
  `ODE.bernoulliLogistic_lower_comparison_Ici`,
  `ODE.bernoulliLogistic_strict_lower_comparison_Ici_of_forall`,
  `ODE.exists_pos_bernoulliPeriodicSol_add_crowding_perturbation_lt`
- `ODE.bernoulliPeriodicSol_const`, `ODE.exists_isBernoulliLogisticSol_and_not`,
  `ODE.not_exists_pos_periodic_bernoulliLogisticSol_of_signChanging_b`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace ODE

/-! ### 1. Periodic time average and cohomological exponential multiplier -/

/-- The time average of `f : ℝ → ℝ` over `[0, ω]`, defined as `ω⁻¹ * ∫ t in 0..ω, f t`. -/
noncomputable def periodicAverage (ω : ℝ) (f : ℝ → ℝ) : ℝ :=
  ω⁻¹ * ∫ t in (0 : ℝ)..ω, f t

theorem periodicAverage_def (ω : ℝ) (f : ℝ → ℝ) :
    periodicAverage ω f = ω⁻¹ * ∫ t in (0 : ℝ)..ω, f t := rfl

@[simp]
theorem periodicAverage_const {ω : ℝ} (hω : ω ≠ 0) (c : ℝ) :
    periodicAverage ω (fun _ ↦ c) = c := by
  rw [periodicAverage_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ hω]

/-- A function strictly positive on `[0, ω]` (`0 < ω`) and interval integrable on `[0, ω]`
has strictly positive periodic average. -/
theorem periodicAverage_pos_of_pos {ω : ℝ} {f : ℝ → ℝ} (hω : 0 < ω)
    (hf : IntervalIntegrable f volume 0 ω) (hpos : ∀ t ∈ Icc 0 ω, 0 < f t) :
    0 < periodicAverage ω f := by
  rw [periodicAverage_def]
  refine mul_pos (inv_pos.mpr hω) ?_
  rw [intervalIntegral.integral_of_le hω.le, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ (hpos t (Ioc_subset_Icc_self ht)).le)
    hf.1]
  exact lt_of_lt_of_le (by simp [Real.volume_Ioc, hω])
    (measure_mono fun t ht ↦ ⟨(hpos t (Ioc_subset_Icc_self ht)).ne', ht⟩)

/-- A function nonnegative on `[0, ω]` (`0 ≤ ω`) has nonnegative periodic average. -/
theorem periodicAverage_nonneg_of_nonneg {ω : ℝ} {f : ℝ → ℝ} (hω : 0 ≤ ω)
    (hf : ∀ t ∈ Icc 0 ω, 0 ≤ f t) : 0 ≤ periodicAverage ω f :=
  mul_nonneg (inv_nonneg.mpr hω) (intervalIntegral.integral_nonneg hω hf)

/-- Monotonicity of `ODE.periodicAverage` on `[0, ω]` for `0 ≤ ω`. -/
theorem periodicAverage_mono {ω : ℝ} {f g : ℝ → ℝ} (hω : 0 ≤ ω)
    (hf : IntervalIntegrable f volume 0 ω) (hg : IntervalIntegrable g volume 0 ω)
    (hle : ∀ t ∈ Icc 0 ω, f t ≤ g t) : periodicAverage ω f ≤ periodicAverage ω g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hω hf hg hle) (inv_nonneg.mpr hω)

/-- Additivity of `ODE.periodicAverage` for interval-integrable functions on `[0, ω]`. -/
theorem periodicAverage_add {ω : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 ω) (hg : IntervalIntegrable g volume 0 ω) :
    periodicAverage ω (fun t ↦ f t + g t) = periodicAverage ω f + periodicAverage ω g := by
  simp only [periodicAverage_def, intervalIntegral.integral_add hf hg, mul_add]

/-- Subtractivity of `ODE.periodicAverage` for interval-integrable functions on `[0, ω]`. -/
theorem periodicAverage_sub {ω : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 ω) (hg : IntervalIntegrable g volume 0 ω) :
    periodicAverage ω (fun t ↦ f t - g t) = periodicAverage ω f - periodicAverage ω g := by
  simp only [periodicAverage_def, intervalIntegral.integral_sub hf hg, mul_sub]

/-- Negation law for `ODE.periodicAverage`. -/
theorem periodicAverage_neg (ω : ℝ) (f : ℝ → ℝ) :
    periodicAverage ω (fun t ↦ -f t) = -periodicAverage ω f := by
  simp only [periodicAverage_def, intervalIntegral.integral_neg, mul_neg]

/-- Constant scalar multiplication law for `ODE.periodicAverage`. -/
theorem periodicAverage_const_mul (ω c : ℝ) (f : ℝ → ℝ) :
    periodicAverage ω (fun t ↦ c * f t) = c * periodicAverage ω f := by
  simp only [periodicAverage_def, intervalIntegral.integral_const_mul]; ring

/-- The integral of an `ω`-periodic function over `[a, a + ω]` equals
`ω * periodicAverage ω f`. -/
theorem integral_periodic_eq_mul_periodicAverage {ω : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f ω) (a : ℝ) :
    ∫ t in a..(a + ω), f t = ω * periodicAverage ω f := by
  by_cases hω : ω = 0
  · subst hω; simp
  · rw [periodicAverage_def, mul_inv_cancel_left₀ hω, hf.intervalIntegral_add_eq a 0, zero_add]

/-- If `f` is `ω`-periodic (`0 < ω`) with positive periodic average, then `t ↦ ∫ s in t₀..t, f s`
diverges to `+∞` as `t → +∞`. -/
theorem tendsto_integral_atTop_of_periodicAverage_pos {ω : ℝ} {f : ℝ → ℝ}
    (hω : 0 < ω) (hf : Function.Periodic f ω) (havg : 0 < periodicAverage ω f) (t₀ : ℝ) :
    Tendsto (fun t ↦ ∫ s in t₀..t, f s) atTop atTop := by
  have hint_pos : 0 < ∫ s in (0 : ℝ)..ω, f s := by
    have h0 := integral_periodic_eq_mul_periodicAverage hf 0
    rw [zero_add] at h0; rw [h0]; exact mul_pos hω havg
  have hint : ∀ a b, IntervalIntegrable f volume a b :=
    hf.intervalIntegrable₀ hω.ne'
      (intervalIntegral.intervalIntegrable_of_integral_ne_zero hint_pos.ne')
  have heq : (fun t ↦ ∫ s in t₀..t, f s) =
      fun t ↦ (∫ s in (0 : ℝ)..t, f s) + (-∫ s in (0 : ℝ)..t₀, f s) := by
    ext t; linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 t₀) (hint t₀ t)]
  rw [heq]
  exact (hf.tendsto_atTop_intervalIntegral_of_pos hint_pos hω).atTop_add tendsto_const_nhds

/-- If `f` is `ω`-periodic (`0 < ω`) with negative periodic average, then `t ↦ ∫ s in t₀..t, f s`
diverges to `-∞` as `t → +∞`. -/
theorem tendsto_integral_atBot_of_periodicAverage_neg {ω : ℝ} {f : ℝ → ℝ}
    (hω : 0 < ω) (hf : Function.Periodic f ω) (havg : periodicAverage ω f < 0) (t₀ : ℝ) :
    Tendsto (fun t ↦ ∫ s in t₀..t, f s) atTop atBot := by
  have hneg_per : Function.Periodic (fun t ↦ -f t) ω := fun t ↦ congrArg Neg.neg (hf t)
  have hneg_avg : 0 < periodicAverage ω (fun t ↦ -f t) := by rw [periodicAverage_neg]; linarith
  simpa only [Function.comp_def, intervalIntegral.integral_neg, neg_neg] using
    tendsto_neg_atTop_atBot.comp
      (tendsto_integral_atTop_of_periodicAverage_pos hω hneg_per hneg_avg t₀)

/-- The cohomological exponential multiplier
`t ↦ exp (∫ s in 0..t, (g s - periodicAverage ω g))` normalizing a periodic rate `g` to its
time average. -/
noncomputable def periodicExpMultiplier (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, (g s - periodicAverage ω g))

theorem periodicExpMultiplier_def (ω : ℝ) (g : ℝ → ℝ) :
    periodicExpMultiplier ω g =
      fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, (g s - periodicAverage ω g)) := rfl

@[simp, grind =]
theorem periodicExpMultiplier_apply (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    periodicExpMultiplier ω g t =
      Real.exp (∫ s in (0 : ℝ)..t, (g s - periodicAverage ω g)) := rfl

/-- `ODE.periodicExpMultiplier` is strictly positive everywhere on `ℝ`. -/
theorem periodicExpMultiplier_pos (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    0 < periodicExpMultiplier ω g t := Real.exp_pos _

/-- `ODE.periodicExpMultiplier` evaluates to `1` at `t = 0`. -/
theorem periodicExpMultiplier_zero (ω : ℝ) (g : ℝ → ℝ) :
    periodicExpMultiplier ω g 0 = 1 := by simp

private lemma continuous_exp_integral {a : ℝ → ℝ} (ha : Continuous a) (t₀ : ℝ) :
    Continuous (fun t ↦ Real.exp (∫ s in t₀..t, a s)) :=
  Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun x y ↦ ha.intervalIntegrable x y) t₀)

/-- Continuity of `ODE.periodicExpMultiplier` for continuous `g`. -/
theorem continuous_periodicExpMultiplier {ω : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (periodicExpMultiplier ω g) :=
  continuous_exp_integral (hg.fun_sub continuous_const) 0

/-- Periodicity of `ODE.periodicExpMultiplier` for an `ω`-periodic function integrable on
`[0, ω]`. -/
theorem periodic_periodicExpMultiplier {ω : ℝ} {g : ℝ → ℝ}
    (hg_per : Function.Periodic g ω) (hg_int : IntervalIntegrable g volume 0 ω) :
    Function.Periodic (periodicExpMultiplier ω g) ω := by
  intro t
  by_cases hω : ω = 0
  · subst hω; simp
  · have hsub_all : ∀ a b, IntervalIntegrable (fun s ↦ g s - periodicAverage ω g) volume a b :=
      fun a b ↦ (hg_per.intervalIntegrable₀ hω hg_int a b).sub intervalIntegrable_const
    have hsub_per : Function.Periodic (fun s ↦ g s - periodicAverage ω g) ω :=
      fun s ↦ by simp only [hg_per s]
    have hzero : ∫ s in t..(t + ω), (g s - periodicAverage ω g) = 0 := by
      rw [hsub_per.intervalIntegral_add_eq t 0, zero_add,
        intervalIntegral.integral_sub hg_int intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        periodicAverage_def, mul_inv_cancel_left₀ hω, sub_self]
    rw [periodicExpMultiplier_apply, periodicExpMultiplier_apply,
      ← intervalIntegral.integral_add_adjacent_intervals (hsub_all 0 t) (hsub_all t (t + ω)),
      hzero, add_zero]

/-- Derivative of `ODE.periodicExpMultiplier` for continuous `g`. -/
theorem hasDerivAt_periodicExpMultiplier {ω : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (periodicExpMultiplier ω g)
      ((g t - periodicAverage ω g) * periodicExpMultiplier ω g t) t := by
  have hcont : Continuous (fun s ↦ g s - periodicAverage ω g) := hg.fun_sub continuous_const
  simpa only [periodicExpMultiplier_def, mul_comm] using
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.exp

private lemma exists_pos_bounds_of_continuous_periodic_pos {ω : ℝ} {φ : ℝ → ℝ}
    (hω : 0 < ω) (hcont : Continuous φ) (hper : Function.Periodic φ ω)
    (hpos : ∀ t, 0 < φ t) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ t : ℝ, c₁ ≤ φ t ∧ φ t ≤ c₂ := by
  have hne : (Icc (0 : ℝ) ω).Nonempty := ⟨0, left_mem_Icc.mpr hω.le⟩
  obtain ⟨t₁, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨φ t₁, φ t₂, hpos t₁, hmin ht₂, fun t ↦ ?_⟩
  let r : ℝ := Int.fract (t / ω) * ω
  have hr : r ∈ Icc (0 : ℝ) ω := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico ω t hω)
  have ht_eq : φ t = φ r := by
    conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq ω t hω.ne']
    exact hper.zsmul ⌊t / ω⌋ r
  rw [ht_eq]; exact ⟨hmin hr, hmax hr⟩

/-- Uniform positive lower and upper bounds on `ℝ` for `ODE.periodicExpMultiplier` of a continuous
`ω`-periodic function (`0 < ω`). -/
theorem exists_pos_bounds_periodicExpMultiplier {ω : ℝ} {g : ℝ → ℝ}
    (hω : 0 < ω) (hg_cont : Continuous g) (hg_per : Function.Periodic g ω) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ t : ℝ, c₁ ≤ periodicExpMultiplier ω g t ∧ periodicExpMultiplier ω g t ≤ c₂ :=
  exists_pos_bounds_of_continuous_periodic_pos hω (continuous_periodicExpMultiplier hg_cont)
    (periodic_periodicExpMultiplier hg_per (hg_cont.intervalIntegrable 0 ω))
    (periodicExpMultiplier_pos ω g)

/-! ### 2. Non-autonomous Bernoulli–logistic ODE `v' = v * (a - b * v)` -/

/-- A function `v : ℝ → ℝ` solves the non-autonomous Bernoulli–logistic differential equation
`v'(t) = v(t) * (a(t) - b(t) * v(t))` within `S ⊆ ℝ`. -/
def IsBernoulliLogisticSolOn (a b v : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt v (v t * (a t - b t * v t)) S t

/-- A function `v : ℝ → ℝ` solves the non-autonomous Bernoulli–logistic differential equation
`v'(t) = v(t) * (a(t) - b(t) * v(t))` everywhere on `ℝ`. -/
def IsBernoulliLogisticSol (a b v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt v (v t * (a t - b t * v t)) t

@[simp, grind =]
theorem isBernoulliLogisticSolOn_iff (a b v : ℝ → ℝ) (S : Set ℝ) :
    IsBernoulliLogisticSolOn a b v S ↔
      ∀ t ∈ S, HasDerivWithinAt v (v t * (a t - b t * v t)) S t := Iff.rfl

@[simp, grind =]
theorem isBernoulliLogisticSol_iff (a b v : ℝ → ℝ) :
    IsBernoulliLogisticSol a b v ↔
      ∀ t : ℝ, HasDerivAt v (v t * (a t - b t * v t)) t := Iff.rfl

/-- Restrict a global Bernoulli–logistic solution on `ℝ` to any subset `S ⊆ ℝ`. -/
theorem IsBernoulliLogisticSol.on {a b v : ℝ → ℝ}
    (hv : IsBernoulliLogisticSol a b v) (S : Set ℝ) : IsBernoulliLogisticSolOn a b v S :=
  fun t _ ↦ (hv t).hasDerivWithinAt

/-- Monotonicity of `ODE.IsBernoulliLogisticSolOn` under subset restriction. -/
theorem IsBernoulliLogisticSolOn.mono {a b v : ℝ → ℝ} {S T : Set ℝ}
    (hv : IsBernoulliLogisticSolOn a b v T) (hST : S ⊆ T) : IsBernoulliLogisticSolOn a b v S :=
  fun t ht ↦ (hv t (hST ht)).mono hST

/-- Every Bernoulli–logistic solution on `S` is continuous on `S`. -/
theorem IsBernoulliLogisticSolOn.continuousOn {a b v : ℝ → ℝ} {S : Set ℝ}
    (hv : IsBernoulliLogisticSolOn a b v S) : ContinuousOn v S :=
  fun t ht ↦ (hv t ht).continuousWithinAt

/-- Closed-form forward initial-value-problem solution of the non-autonomous Bernoulli–logistic
ODE `v' = v * (a - b * v)` with initial value `v(t₀) = v₀`. -/
noncomputable def bernoulliLogisticIVP (a b : ℝ → ℝ) (t₀ v₀ t : ℝ) : ℝ :=
  Real.exp (∫ s in t₀..t, a s) /
    (v₀⁻¹ + ∫ s in t₀..t, b s * Real.exp (∫ u in t₀..s, a u))

theorem bernoulliLogisticIVP_def (a b : ℝ → ℝ) (t₀ v₀ t : ℝ) :
    bernoulliLogisticIVP a b t₀ v₀ t =
      Real.exp (∫ s in t₀..t, a s) /
        (v₀⁻¹ + ∫ s in t₀..t, b s * Real.exp (∫ u in t₀..s, a u)) := rfl

/-- At `t = t₀`, `ODE.bernoulliLogisticIVP` recovers a nonzero initial value `v₀`. -/
theorem bernoulliLogisticIVP_self (a b : ℝ → ℝ) (t₀ : ℝ) {v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    bernoulliLogisticIVP a b t₀ v₀ t₀ = v₀ := by
  rw [bernoulliLogisticIVP_def, intervalIntegral.integral_same, intervalIntegral.integral_same,
    Real.exp_zero, add_zero, div_eq_iff (inv_ne_zero hv₀), mul_inv_cancel₀ hv₀]

/-- Forward positivity of `ODE.bernoulliLogisticIVP` on `[t₀, ∞)` for `0 < v₀` and `0 ≤ b` on
`[t₀, ∞)`. -/
theorem bernoulliLogisticIVP_pos {a b : ℝ → ℝ} {t₀ v₀ t : ℝ}
    (hv₀ : 0 < v₀) (hb : ∀ s ∈ Ici t₀, 0 ≤ b s) (ht : t ∈ Ici t₀) :
    0 < bernoulliLogisticIVP a b t₀ v₀ t := by
  rw [bernoulliLogisticIVP_def]
  exact div_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (inv_pos.mpr hv₀)
    (intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hb s hs.1) (Real.exp_pos _).le))

private lemma hasDerivWithinAt_integral_Ici {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContinuousOn f (Ici t₀)) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun x ↦ ∫ s in t₀..x, f s) (f t) (Ici t₀) t := by
  let f' : ℝ → ℝ := fun s ↦ f (max t₀ s)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hcongr : EqOn (fun x ↦ ∫ s in t₀..x, f s) (fun x ↦ ∫ s in t₀..x, f' s) (Ici t₀) :=
    fun x hx ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx] at hs; simp only [f', max_eq_right hs.1]
  simpa only [f', max_eq_right ht] using
    ((hf'.integral_hasStrictDerivAt t₀ t).hasDerivAt.hasDerivWithinAt (s := Ici t₀)).congr
      hcongr (hcongr ht)

/-- For continuous `a, b` on `[t₀, ∞)` with `0 ≤ b` on `[t₀, ∞)` and `0 < v₀`,
`ODE.bernoulliLogisticIVP a b t₀ v₀` solves the Bernoulli–logistic ODE on `[t₀, ∞)`. -/
theorem isBernoulliLogisticSolOn_bernoulliLogisticIVP_Ici {a b : ℝ → ℝ} {t₀ v₀ : ℝ}
    (ha : ContinuousOn a (Ici t₀)) (hb : ContinuousOn b (Ici t₀))
    (hb_nn : ∀ s ∈ Ici t₀, 0 ≤ b s) (hv₀ : 0 < v₀) :
    IsBernoulliLogisticSolOn a b (bernoulliLogisticIVP a b t₀ v₀) (Ici t₀) := by
  intro t ht
  set E : ℝ → ℝ := fun x ↦ Real.exp (∫ s in t₀..x, a s)
  set D : ℝ → ℝ := fun x ↦ v₀⁻¹ + ∫ s in t₀..x, b s * E s
  have hE_deriv : ∀ x ∈ Ici t₀, HasDerivWithinAt E (E x * a x) (Ici t₀) x :=
    fun x hx ↦ (hasDerivWithinAt_integral_Ici ha hx).exp
  have hD_deriv : HasDerivWithinAt D (b t * E t) (Ici t₀) t := by
    simpa only [zero_add] using (hasDerivWithinAt_const t (Ici t₀) v₀⁻¹).fun_add
      (hasDerivWithinAt_integral_Ici (hb.fun_mul fun x hx ↦ (hE_deriv x hx).continuousWithinAt) ht)
  have hDt : D t ≠ 0 := (add_pos_of_pos_of_nonneg (inv_pos.mpr hv₀)
    (intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (hb_nn s hs.1) (Real.exp_pos _).le)).ne'
  change HasDerivWithinAt (fun x ↦ E x / D x)
    ((E t / D t) * (a t - b t * (E t / D t))) (Ici t₀) t
  refine ((hE_deriv t ht).fun_div hD_deriv hDt).congr_deriv ?_
  field_simp [hDt]

private lemma reciprocal_mul_exp_eq_of_isBernoulliLogisticSolOn {a b v : ℝ → ℝ}
    {J : Set ℝ} (hJc : J.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J)
    (ha : ContinuousOn a J) (hb : ContinuousOn b J)
    (hv : IsBernoulliLogisticSolOn a b v J) (hv_pos : ∀ s ∈ J, 0 < v s) :
    (v t)⁻¹ * Real.exp (∫ s in t₀..t, a s) =
      (v t₀)⁻¹ + ∫ s in t₀..t, b s * Real.exp (∫ u in t₀..s, a u) := by
  have hsub : uIcc t₀ t ⊆ J := hJc.uIcc_subset ht₀ ht
  have hle : t₀ ⊓ t ≤ t₀ ⊔ t := inf_le_sup
  set a' : ℝ → ℝ := fun s ↦ a (projIcc (t₀ ⊓ t) (t₀ ⊔ t) hle s)
  set b' : ℝ → ℝ := fun s ↦ b (projIcc (t₀ ⊓ t) (t₀ ⊔ t) hle s)
  have ha' : Continuous a' := (ha.mono hsub).comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hb' : Continuous b' := (hb.mono hsub).comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have ha'_eq : ∀ s ∈ uIcc t₀ t, a' s = a s := fun s hs ↦ by simp [a', projIcc_of_mem hle hs]
  have hb'_eq : ∀ s ∈ uIcc t₀ t, b' s = b s := fun s hs ↦ by simp [b', projIcc_of_mem hle hs]
  set E' : ℝ → ℝ := fun x ↦ Real.exp (∫ s in t₀..x, a' s)
  set P : ℝ → ℝ := fun x ↦ (v x)⁻¹ * E' x - ∫ s in t₀..x, b' s * E' s
  have hP_deriv : ∀ x ∈ uIcc t₀ t, HasDerivWithinAt P ((0 : ℝ) • P x) (uIcc t₀ t) x := by
    intro x hx
    have hxJ : x ∈ J := hsub hx
    have hvx : v x ≠ 0 := (hv_pos x hxJ).ne'
    have hE'x := ((ha'.integral_hasStrictDerivAt t₀ x).hasDerivAt.exp).hasDerivWithinAt
      (s := uIcc t₀ t)
    have hI'x := ((hb'.fun_mul (continuous_exp_integral ha' t₀)).integral_hasStrictDerivAt
      t₀ x).hasDerivAt.hasDerivWithinAt (s := uIcc t₀ t)
    refine ((((hv x hxJ).mono hsub).fun_inv hvx |>.fun_mul hE'x).fun_sub hI'x).congr_deriv ?_
    rw [ha'_eq x hx, hb'_eq x hx, zero_smul]; field_simp [hvx]; ring
  have hconst := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    ordConnected_uIcc continuousOn_const hP_deriv left_mem_uIcc right_mem_uIcc
  simp only [intervalIntegral.integral_zero, Real.exp_zero, one_smul, P, E',
    intervalIntegral.integral_same, mul_one, sub_zero] at hconst
  have hA : ∫ s in t₀..t, a' s = ∫ s in t₀..t, a s :=
    intervalIntegral.integral_congr fun s hs ↦ ha'_eq s hs
  have hB : ∫ s in t₀..t, b' s * Real.exp (∫ u in t₀..s, a' u) =
      ∫ s in t₀..t, b s * Real.exp (∫ u in t₀..s, a u) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hsub_s := uIcc_subset_uIcc left_mem_uIcc hs
      rw [hb'_eq s hs, intervalIntegral.integral_congr fun u hu ↦ ha'_eq u (hsub_s hu)]
  rw [hA, hB] at hconst; linarith

/-- Uniqueness of positive forward solutions of the Bernoulli–logistic ODE on `[t₀, ∞)`:
every positive solution agrees on `[t₀, ∞)` with `ODE.bernoulliLogisticIVP`. -/
theorem eqOn_bernoulliLogisticIVP_of_isBernoulliLogisticSolOn {a b v : ℝ → ℝ} {t₀ : ℝ}
    (ha : ContinuousOn a (Ici t₀)) (hb : ContinuousOn b (Ici t₀))
    (hv : IsBernoulliLogisticSolOn a b v (Ici t₀)) (hv_pos : ∀ t ∈ Ici t₀, 0 < v t) :
    EqOn v (bernoulliLogisticIVP a b t₀ (v t₀)) (Ici t₀) := by
  intro t ht
  have hid := reciprocal_mul_exp_eq_of_isBernoulliLogisticSolOn
    ordConnected_Ici self_mem_Ici ht ha hb hv hv_pos
  have hv_t : 0 < v t := hv_pos t ht
  have hD_pos : 0 < (v t₀)⁻¹ + ∫ s in t₀..t, b s * Real.exp (∫ u in t₀..s, a u) := by
    rw [← hid]; exact mul_pos (inv_pos.mpr hv_t) (Real.exp_pos _)
  rw [bernoulliLogisticIVP_def, eq_div_iff hD_pos.ne', ← hid]; field_simp [hv_t.ne']

/-- The initial reciprocal constant
`(exp (∫ s in 0..ω, a s) - 1)⁻¹ * ∫ s in 0..ω, b s * exp (∫ u in 0..s, a u)` determining the
unique positive `ω`-periodic solution of `v' = v * (a - b * v)`. -/
noncomputable def bernoulliPeriodicConst (ω : ℝ) (a b : ℝ → ℝ) : ℝ :=
  (Real.exp (∫ s in (0 : ℝ)..ω, a s) - 1)⁻¹ *
    ∫ s in (0 : ℝ)..ω, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)

/-- The canonical positive `ω`-periodic solution of the non-autonomous Bernoulli–logistic
equation `v' = v * (a - b * v)`. -/
noncomputable def bernoulliPeriodicSol (ω : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, a s) *
    ((∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
      bernoulliPeriodicConst ω a b)⁻¹

theorem bernoulliPeriodicConst_def (ω : ℝ) (a b : ℝ → ℝ) :
    bernoulliPeriodicConst ω a b =
      (Real.exp (∫ s in (0 : ℝ)..ω, a s) - 1)⁻¹ *
        ∫ s in (0 : ℝ)..ω, b s * Real.exp (∫ u in (0 : ℝ)..s, a u) := rfl

theorem bernoulliPeriodicSol_def (ω : ℝ) (a b : ℝ → ℝ) :
    bernoulliPeriodicSol ω a b = fun t ↦
      Real.exp (∫ s in (0 : ℝ)..t, a s) *
        ((∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
          bernoulliPeriodicConst ω a b)⁻¹ := rfl

theorem bernoulliPeriodicSol_eq_exp_mul_inv_add (ω : ℝ) (a b : ℝ → ℝ) (t : ℝ) :
    bernoulliPeriodicSol ω a b t =
      Real.exp (∫ s in (0 : ℝ)..t, a s) *
        ((∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
          bernoulliPeriodicConst ω a b)⁻¹ := rfl

private lemma integral_pos_of_periodicAverage_pos {ω : ℝ} {f : ℝ → ℝ}
    (hω : 0 < ω) (havg : 0 < periodicAverage ω f) : 0 < ∫ s in (0 : ℝ)..ω, f s := by
  rw [periodicAverage_def] at havg
  have h := mul_pos hω havg; rwa [mul_inv_cancel_left₀ hω.ne'] at h

/-- Strict positivity of `ODE.bernoulliPeriodicConst` for continuous `a, b` with `0 < ω`,
`0 ≤ b`, `0 < periodicAverage ω a`, and `0 < periodicAverage ω b`. -/
theorem bernoulliPeriodicConst_pos {ω : ℝ} {a b : ℝ → ℝ}
    (hω : 0 < ω) (ha_cont : Continuous a) (hb_cont : Continuous b)
    (hb_nn : ∀ t, 0 ≤ b t) (ha_avg : 0 < periodicAverage ω a)
    (hb_avg : 0 < periodicAverage ω b) : 0 < bernoulliPeriodicConst ω a b := by
  rw [bernoulliPeriodicConst_def]
  have hB := integral_pos_of_periodicAverage_pos hω hb_avg
  have hexp_sub : 0 < Real.exp (∫ s in (0 : ℝ)..ω, a s) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (integral_pos_of_periodicAverage_pos hω ha_avg))
  have hexists : ∃ s ∈ Icc (0 : ℝ) ω, 0 < b s := by
    by_contra hnot; push Not at hnot
    have hcongr : ∫ s in (0 : ℝ)..ω, b s = ∫ _ in (0 : ℝ)..ω, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hω.le] at hs; exact le_antisymm (hnot s hs) (hb_nn s)
    have hzero : ∫ s in (0 : ℝ)..ω, b s = 0 := by
      simpa only [intervalIntegral.integral_zero] using hcongr
    linarith
  obtain ⟨s₀, hs₀, hbs₀⟩ := hexists
  exact mul_pos (inv_pos.mpr hexp_sub) (intervalIntegral.integral_pos hω
    (hb_cont.fun_mul (continuous_exp_integral ha_cont 0)).continuousOn
    (fun s _ ↦ mul_nonneg (hb_nn s) (Real.exp_pos _).le) ⟨s₀, hs₀, mul_pos hbs₀ (Real.exp_pos _)⟩)

private lemma exp_integral_add_period {ω : ℝ} {a : ℝ → ℝ}
    (ha_cont : Continuous a) (ha_per : Function.Periodic a ω) (t : ℝ) :
    Real.exp (∫ s in (0 : ℝ)..(t + ω), a s) =
      Real.exp (∫ s in (0 : ℝ)..ω, a s) * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (ha_cont.intervalIntegrable (μ := volume) 0 t)
    (ha_cont.intervalIntegrable (μ := volume) t (t + ω))
  have hper_int : ∫ s in t..(t + ω), a s = ∫ s in (0 : ℝ)..ω, a s := by
    simpa only [zero_add] using ha_per.intervalIntegral_add_eq t 0
  rw [← hsplit, hper_int, add_comm, Real.exp_add]

private lemma bernoulliPeriodicDenom_add_period {ω : ℝ} {a b : ℝ → ℝ}
    (hω : 0 < ω) (ha_cont : Continuous a) (ha_per : Function.Periodic a ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (ha_avg : 0 < periodicAverage ω a) (t : ℝ) :
    (∫ s in (0 : ℝ)..(t + ω), b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
        bernoulliPeriodicConst ω a b =
      Real.exp (∫ s in (0 : ℝ)..ω, a s) *
        ((∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
          bernoulliPeriodicConst ω a b) := by
  have hEω_sub : Real.exp (∫ s in (0 : ℝ)..ω, a s) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (integral_pos_of_periodicAverage_pos hω ha_avg))).ne'
  have hE_cont := continuous_exp_integral ha_cont 0
  have hsplit_I : ∫ s in (0 : ℝ)..(t + ω), b s * Real.exp (∫ u in (0 : ℝ)..s, a u) =
      (∫ s in (0 : ℝ)..ω, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
        ∫ s in ω..(t + ω), b s * Real.exp (∫ u in (0 : ℝ)..s, a u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hb_cont.fun_mul hE_cont).intervalIntegrable (μ := volume) 0 ω)
      ((hb_cont.fun_mul hE_cont).intervalIntegrable (μ := volume) ω (t + ω))).symm
  have hshift_I : ∫ s in ω..(t + ω), b s * Real.exp (∫ u in (0 : ℝ)..s, a u) =
      Real.exp (∫ u in (0 : ℝ)..ω, a u) *
        ∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun s ↦ b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) ω (a := (0 : ℝ)) (b := t)
    rw [zero_add] at hcomp; rw [← hcomp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [hb_per s, exp_integral_add_period ha_cont ha_per s]; ring
  rw [hsplit_I, hshift_I, bernoulliPeriodicConst_def]; field_simp [hEω_sub]; ring

/-- Periodicity of `ODE.bernoulliPeriodicSol`. -/
theorem periodic_bernoulliPeriodicSol {ω : ℝ} {a b : ℝ → ℝ}
    (hω : 0 < ω) (ha_cont : Continuous a) (ha_per : Function.Periodic a ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (ha_avg : 0 < periodicAverage ω a) : Function.Periodic (bernoulliPeriodicSol ω a b) ω := by
  intro t
  rw [bernoulliPeriodicSol_eq_exp_mul_inv_add, bernoulliPeriodicSol_eq_exp_mul_inv_add,
    exp_integral_add_period ha_cont ha_per t,
    bernoulliPeriodicDenom_add_period hω ha_cont ha_per hb_cont hb_per ha_avg t, mul_inv_rev]
  field_simp [(Real.exp_pos (∫ s in (0 : ℝ)..ω, a s)).ne']

section PeriodicSolProperties

variable {ω : ℝ} {a b : ℝ → ℝ}
  (hω : 0 < ω) (ha_cont : Continuous a) (ha_per : Function.Periodic a ω)
  (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
  (hb_nn : ∀ t, 0 ≤ b t) (ha_avg : 0 < periodicAverage ω a) (hb_avg : 0 < periodicAverage ω b)

include hω ha_cont ha_per hb_cont hb_per hb_nn ha_avg hb_avg

private lemma bernoulliPeriodicDenom_pos (t : ℝ) :
    0 < (∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
      bernoulliPeriodicConst ω a b := by
  have hC := bernoulliPeriodicConst_pos hω ha_cont hb_cont hb_nn ha_avg hb_avg
  obtain ⟨n, hn⟩ := exists_nat_ge (-t / ω)
  have hshift_nn : 0 ≤ t + (n : ℝ) * ω := by linarith [(div_le_iff₀ hω).mp hn]
  have hstep : ∀ k : ℕ, ∀ x : ℝ,
      (∫ s in (0 : ℝ)..(x + (k : ℝ) * ω), b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
          bernoulliPeriodicConst ω a b =
        (Real.exp (∫ s in (0 : ℝ)..ω, a s)) ^ k *
          ((∫ s in (0 : ℝ)..x, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
            bernoulliPeriodicConst ω a b) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [show x + ((k + 1 : ℕ) : ℝ) * ω = (x + (k : ℝ) * ω) + ω by push_cast; ring,
        bernoulliPeriodicDenom_add_period hω ha_cont ha_per hb_cont hb_per ha_avg,
        ih x, pow_succ', mul_assoc]
  have hpos_shift : 0 < (∫ s in (0 : ℝ)..(t + (n : ℝ) * ω),
      b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) + bernoulliPeriodicConst ω a b :=
    add_pos_of_nonneg_of_pos (intervalIntegral.integral_nonneg hshift_nn fun s _ ↦
      mul_nonneg (hb_nn s) (Real.exp_pos _).le) hC
  rw [hstep n t] at hpos_shift
  exact pos_of_mul_pos_right hpos_shift (pow_pos (Real.exp_pos _) n).le

/-- Strict positivity of `ODE.bernoulliPeriodicSol` everywhere on `ℝ`. -/
theorem bernoulliPeriodicSol_pos (t : ℝ) : 0 < bernoulliPeriodicSol ω a b t :=
  mul_pos (Real.exp_pos _) (inv_pos.mpr
    (bernoulliPeriodicDenom_pos hω ha_cont ha_per hb_cont hb_per hb_nn ha_avg hb_avg t))

/-- Continuity of `ODE.bernoulliPeriodicSol` on `ℝ`. -/
theorem continuous_bernoulliPeriodicSol : Continuous (bernoulliPeriodicSol ω a b) := by
  rw [bernoulliPeriodicSol_def]
  have hE_cont := continuous_exp_integral ha_cont 0
  have hD_cont : Continuous (fun t ↦
      (∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
        bernoulliPeriodicConst ω a b) :=
    (intervalIntegral.continuous_primitive
      (fun x y ↦ (hb_cont.fun_mul hE_cont).intervalIntegrable x y) 0).fun_add continuous_const
  exact hE_cont.fun_mul (hD_cont.inv₀ fun t ↦
    (bernoulliPeriodicDenom_pos hω ha_cont ha_per hb_cont hb_per hb_nn ha_avg hb_avg t).ne')

/-- `ODE.bernoulliPeriodicSol` solves the Bernoulli–logistic ODE everywhere on `ℝ`. -/
theorem isBernoulliLogisticSol_bernoulliPeriodicSol :
    IsBernoulliLogisticSol a b (bernoulliPeriodicSol ω a b) := by
  intro t
  set E : ℝ → ℝ := fun x ↦ Real.exp (∫ s in (0 : ℝ)..x, a s)
  set D : ℝ → ℝ := fun x ↦ (∫ s in (0 : ℝ)..x, b s * E s) + bernoulliPeriodicConst ω a b
  have hE_deriv : HasDerivAt E (E t * a t) t :=
    (ha_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.exp
  have hD_deriv : HasDerivAt D (b t * E t) t := by
    simpa only [add_zero] using
      ((hb_cont.fun_mul (continuous_exp_integral ha_cont 0)).integral_hasStrictDerivAt
        0 t).hasDerivAt.add_const (bernoulliPeriodicConst ω a b)
  have hDt : D t ≠ 0 :=
    (bernoulliPeriodicDenom_pos hω ha_cont ha_per hb_cont hb_per hb_nn ha_avg hb_avg t).ne'
  change HasDerivAt (fun x ↦ E x * (D x)⁻¹)
    ((E t * (D t)⁻¹) * (a t - b t * (E t * (D t)⁻¹))) t
  refine (hE_deriv.fun_mul (hD_deriv.fun_inv hDt)).congr_deriv ?_; field_simp [hDt]; ring

/-- Global attractivity of `ODE.bernoulliPeriodicSol`: every positive solution of
`v' = v * (a - b * v)` on `[t₀, ∞)` converges asymptotically to `bernoulliPeriodicSol ω a b`. -/
theorem tendsto_abs_sub_bernoulliPeriodicSol_nhds_zero {v : ℝ → ℝ} {t₀ : ℝ}
    (hv_sol : IsBernoulliLogisticSolOn a b v (Ici t₀)) (hv_pos : ∀ t ∈ Ici t₀, 0 < v t) :
    Tendsto (fun t ↦ |v t - bernoulliPeriodicSol ω a b t|) atTop (𝓝 0) := by
  set u := bernoulliPeriodicSol ω a b
  have hu_sol := (isBernoulliLogisticSol_bernoulliPeriodicSol hω ha_cont ha_per hb_cont hb_per
    hb_nn ha_avg hb_avg).on (Ici t₀)
  have hu_pos : ∀ t, 0 < u t :=
    bernoulliPeriodicSol_pos hω ha_cont ha_per hb_cont hb_per hb_nn ha_avg hb_avg
  obtain ⟨m, M, hm, hmM, hu_bounds⟩ := exists_pos_bounds_of_continuous_periodic_pos hω
    (continuous_bernoulliPeriodicSol hω ha_cont ha_per hb_cont hb_per hb_nn ha_avg hb_avg)
    (periodic_bernoulliPeriodicSol hω ha_cont ha_per hb_cont hb_per ha_avg) hu_pos
  have hM : 0 < M := hm.trans_le hmM
  set c : ℝ := (v t₀)⁻¹ - (u t₀)⁻¹
  have hdiff : ∀ t ∈ Ici t₀, (v t)⁻¹ - (u t)⁻¹ = c * Real.exp (-(∫ s in t₀..t, a s)) := by
    intro t ht
    have hv_id := reciprocal_mul_exp_eq_of_isBernoulliLogisticSolOn ordConnected_Ici
      self_mem_Ici ht ha_cont.continuousOn hb_cont.continuousOn hv_sol hv_pos
    have hu_id := reciprocal_mul_exp_eq_of_isBernoulliLogisticSolOn ordConnected_Ici
      self_mem_Ici ht ha_cont.continuousOn hb_cont.continuousOn hu_sol (fun s _ ↦ hu_pos s)
    rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']; simp only [c]; linarith
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-(∫ s in t₀..t, a s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_integral_atTop_of_periodicAverage_pos hω ha_per ha_avg t₀))
  have hev_small : ∀ᶠ t in atTop, |c| * Real.exp (-(∫ s in t₀..t, a s)) ≤ (2 * M)⁻¹ := by
    have h0 : Tendsto (fun t ↦ |c| * Real.exp (-(∫ s in t₀..t, a s))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp_zero.const_mul |c|
    exact (h0.eventually (Iio_mem_nhds (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * M)))).mono
      fun _ h ↦ h.le
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (by simpa only [mul_zero] using hexp_zero.const_mul (2 * M ^ 2 * |c|))
  filter_upwards [eventually_ge_atTop t₀, hev_small] with t ht hsmall
  have hvt_pos : 0 < v t := hv_pos t ht; have hut_pos : 0 < u t := hu_pos t
  have hdiff_t := hdiff t ht
  have hv_inv_ge : (2 * M)⁻¹ ≤ (v t)⁻¹ := by
    have hu_inv_ge : M⁻¹ ≤ (u t)⁻¹ := (inv_le_inv₀ hM hut_pos).mpr (hu_bounds t).2
    have habs : |(v t)⁻¹ - (u t)⁻¹| ≤ (2 * M)⁻¹ := by
      rw [hdiff_t, abs_mul, abs_of_pos (Real.exp_pos _)]; exact hsmall
    have hhalf : M⁻¹ - (2 * M)⁻¹ = (2 * M)⁻¹ := by field_simp [hM.ne']; ring
    linarith [neg_le_of_abs_le habs]
  have hvt_le : v t ≤ 2 * M := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hvt_pos)
      (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * M))).mpr hv_inv_ge
  have hrew : |v t - u t| = v t * u t * |(v t)⁻¹ - (u t)⁻¹| := by
    have h : v t - u t = -(v t * u t * ((v t)⁻¹ - (u t)⁻¹)) := by
      field_simp [hvt_pos.ne', hut_pos.ne']; ring
    rw [h, abs_neg, abs_mul, abs_of_pos (mul_pos hvt_pos hut_pos)]
  rw [hrew, hdiff_t, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hprod_le : v t * u t ≤ 2 * M ^ 2 := by
    calc v t * u t ≤ (2 * M) * M := mul_le_mul hvt_le (hu_bounds t).2 hut_pos.le (by positivity)
      _ = 2 * M ^ 2 := by ring
  calc v t * u t * (|c| * Real.exp (-(∫ s in t₀..t, a s)))
      ≤ 2 * M ^ 2 * (|c| * Real.exp (-(∫ s in t₀..t, a s))) :=
        mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (abs_nonneg c) (Real.exp_pos _).le)
    _ = 2 * M ^ 2 * |c| * Real.exp (-(∫ s in t₀..t, a s)) := by ring

end PeriodicSolProperties

/-- Uniqueness of positive `ω`-periodic solutions of `v' = v * (a - b * v)` on `ℝ`: any strictly
positive `ω`-periodic global solution coincides with `ODE.bernoulliPeriodicSol`. -/
theorem eq_bernoulliPeriodicSol_of_periodic_sol {ω : ℝ} {a b v : ℝ → ℝ}
    (hω : 0 < ω) (ha_cont : Continuous a) (hb_cont : Continuous b)
    (ha_avg : 0 < periodicAverage ω a) (hv_per : Function.Periodic v ω)
    (hv_sol : IsBernoulliLogisticSol a b v) (hv_pos : ∀ t, 0 < v t) :
    v = bernoulliPeriodicSol ω a b := by
  have hid : ∀ t : ℝ, (v t)⁻¹ * Real.exp (∫ s in (0 : ℝ)..t, a s) =
      (v 0)⁻¹ + ∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u) := fun t ↦
    reciprocal_mul_exp_eq_of_isBernoulliLogisticSolOn ordConnected_univ (mem_univ 0) (mem_univ t)
      ha_cont.continuousOn hb_cont.continuousOn (hv_sol.on univ) (fun s _ ↦ hv_pos s)
  have hω_id := hid ω
  rw [show v ω = v 0 by simpa only [zero_add] using hv_per 0] at hω_id
  have hEω_sub : Real.exp (∫ s in (0 : ℝ)..ω, a s) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (integral_pos_of_periodicAverage_pos hω ha_avg))).ne'
  have hv0_inv : (v 0)⁻¹ = bernoulliPeriodicConst ω a b := by
    rw [bernoulliPeriodicConst_def, eq_inv_mul_iff_mul_eq₀ hEω_sub]; linarith
  ext t
  have ht_id := hid t; rw [hv0_inv] at ht_id
  have hDt : (∫ s in (0 : ℝ)..t, b s * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
      bernoulliPeriodicConst ω a b ≠ 0 := by
    rw [add_comm, ← ht_id]; exact (mul_pos (inv_pos.mpr (hv_pos t)) (Real.exp_pos _)).ne'
  rw [bernoulliPeriodicSol_eq_exp_mul_inv_add, eq_mul_inv_iff_mul_eq₀ hDt, add_comm, ← ht_id]
  field_simp [(hv_pos t).ne']

/-! ### 3. Reciprocal comparison principles and crowding perturbation continuity -/

section Comparison

variable {a b u v v' : ℝ → ℝ} {t₀ : ℝ}

private lemma continuousOn_inv_sub_inv_Icc {f g : ℝ → ℝ} {t : ℝ}
    (hf_c : ContinuousOn f (Ici t₀)) (hg_c : ContinuousOn g (Ici t₀))
    (hf_pos : ∀ s ∈ Ici t₀, 0 < f s) (hg_pos : ∀ s ∈ Ici t₀, 0 < g s) :
    ContinuousOn (fun s ↦ (f s)⁻¹ - (g s)⁻¹) (Icc t₀ t) :=
  ((hf_c.mono Icc_subset_Ici_self).inv₀ fun s hs ↦ (hf_pos s hs.1).ne').fun_sub
    ((hg_c.mono Icc_subset_Ici_self).inv₀ fun s hs ↦ (hg_pos s hs.1).ne')

private lemma hasDerivAt_inv_sub_inv_Ioo {t s : ℝ}
    (hu_sol : IsBernoulliLogisticSolOn a b u (Ici t₀))
    (hu_pos : ∀ x ∈ Ici t₀, 0 < u x) (hv_pos : ∀ x ∈ Ici t₀, 0 < v x)
    (hv_deriv : ∀ x ∈ Ici t₀, HasDerivWithinAt v (v' x) (Ici t₀) x) (hs : s ∈ Ioo t₀ t) :
    HasDerivAt (fun x ↦ (v x)⁻¹ - (u x)⁻¹)
      (-v' s / (v s) ^ 2 + (u s * (a s - b s * u s)) / (u s) ^ 2) s := by
  have hs_ici : s ∈ Ici t₀ := hs.1.le
  simpa only [neg_div, sub_neg_eq_add] using
    (((hv_deriv s hs_ici).hasDerivAt (Ici_mem_nhds hs.1)).fun_inv (hv_pos s hs_ici).ne').fun_sub
      (((hu_sol s hs_ici).hasDerivAt (Ici_mem_nhds hs.1)).fun_inv (hu_pos s hs_ici).ne')

/-- **Upper reciprocal comparison on `[t₀, ∞)`**: if `u > 0` solves the Bernoulli–logistic ODE on
`[t₀, ∞)` and `v > 0` satisfies `v' ≤ v * (a - b * v)` on `[t₀, ∞)` with `v(t₀) ≤ u(t₀)`, then
`v(t) ≤ u(t)` for all `t ∈ [t₀, ∞)`. -/
theorem bernoulliLogistic_upper_comparison_Ici
    (ha : Continuous a) (hu_sol : IsBernoulliLogisticSolOn a b u (Ici t₀))
    (hu_pos : ∀ t ∈ Ici t₀, 0 < u t) (hv_pos : ∀ t ∈ Ici t₀, 0 < v t)
    (hv_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt v (v' t) (Ici t₀) t)
    (hv_le : ∀ t ∈ Ici t₀, v' t ≤ v t * (a t - b t * v t))
    (hinit : v t₀ ≤ u t₀) : ∀ t ∈ Ici t₀, v t ≤ u t := by
  intro t ht
  have hv_cont : ContinuousOn v (Ici t₀) := fun s hs ↦ (hv_deriv s hs).continuousWithinAt
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
    (continuousOn_inv_sub_inv_Icc hv_cont hu_sol.continuousOn hv_pos hu_pos)
    ha.continuousOn (ha.intervalIntegrable t₀ t)
    (fun s hs ↦ hasDerivAt_inv_sub_inv_Ioo hu_sol hu_pos hv_pos hv_deriv hs)
    (fun s hs ↦ by
      have hrew : -v' s / (v s) ^ 2 + u s * (a s - b s * u s) / (u s) ^ 2 +
          a s * ((v s)⁻¹ - (u s)⁻¹) = (v s * (a s - b s * v s) - v' s) / (v s) ^ 2 := by
        field_simp [(hu_pos s hs.1.le).ne', (hv_pos s hs.1.le).ne']; ring
      rw [hrew]; exact div_nonneg (sub_nonneg.mpr (hv_le s hs.1.le)) (sq_nonneg _))
  have hz0 : 0 ≤ (v t₀)⁻¹ - (u t₀)⁻¹ :=
    sub_nonneg.mpr ((inv_le_inv₀ (hu_pos t₀ self_mem_Ici) (hv_pos t₀ self_mem_Ici)).mpr hinit)
  exact (inv_le_inv₀ (hu_pos t ht) (hv_pos t ht)).mp
    (sub_nonneg.mp ((mul_nonneg hz0 (Real.exp_pos _).le).trans hcomp))

/-- **Lower reciprocal comparison on `[t₀, ∞)`**: if `u > 0` solves the Bernoulli–logistic ODE on
`[t₀, ∞)` and `v > 0` satisfies `v * (a - b * v) ≤ v'` on `[t₀, ∞)` with `u(t₀) ≤ v(t₀)`, then
`u(t) ≤ v(t)` for all `t ∈ [t₀, ∞)`. -/
theorem bernoulliLogistic_lower_comparison_Ici
    (ha : Continuous a) (hu_sol : IsBernoulliLogisticSolOn a b u (Ici t₀))
    (hu_pos : ∀ t ∈ Ici t₀, 0 < u t) (hv_pos : ∀ t ∈ Ici t₀, 0 < v t)
    (hv_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt v (v' t) (Ici t₀) t)
    (hv_ge : ∀ t ∈ Ici t₀, v t * (a t - b t * v t) ≤ v' t)
    (hinit : u t₀ ≤ v t₀) : ∀ t ∈ Ici t₀, u t ≤ v t := by
  intro t ht
  have hv_cont : ContinuousOn v (Ici t₀) := fun s hs ↦ (hv_deriv s hs).continuousWithinAt
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
    (continuousOn_inv_sub_inv_Icc hu_sol.continuousOn hv_cont hu_pos hv_pos)
    ha.continuousOn (ha.intervalIntegrable t₀ t)
    (fun s hs ↦ by
      simpa only [neg_sub] using
        (hasDerivAt_inv_sub_inv_Ioo hu_sol hu_pos hv_pos hv_deriv hs).fun_neg)
    (fun s hs ↦ by
      have hrew : -(-v' s / (v s) ^ 2 + u s * (a s - b s * u s) / (u s) ^ 2) +
          a s * ((u s)⁻¹ - (v s)⁻¹) = (v' s - v s * (a s - b s * v s)) / (v s) ^ 2 := by
        field_simp [(hu_pos s hs.1.le).ne', (hv_pos s hs.1.le).ne']; ring
      rw [hrew]; exact div_nonneg (sub_nonneg.mpr (hv_ge s hs.1.le)) (sq_nonneg _))
  have hz0 : 0 ≤ (u t₀)⁻¹ - (v t₀)⁻¹ :=
    sub_nonneg.mpr ((inv_le_inv₀ (hv_pos t₀ self_mem_Ici) (hu_pos t₀ self_mem_Ici)).mpr hinit)
  exact (inv_le_inv₀ (hv_pos t ht) (hu_pos t ht)).mp
    (sub_nonneg.mp ((mul_nonneg hz0 (Real.exp_pos _).le).trans hcomp))

/-- **Strict lower reciprocal comparison on `(t₀, ∞)`**: if `u > 0` solves the Bernoulli–logistic
ODE on `[t₀, ∞)` and `v > 0` satisfies the strict differential inequality
`v * (a - b * v) < v'` everywhere on `[t₀, ∞)` with `u(t₀) ≤ v(t₀)`, then `u(t) < v(t)` for all
`t > t₀`. -/
theorem bernoulliLogistic_strict_lower_comparison_Ici_of_forall
    (ha : Continuous a) (hu_sol : IsBernoulliLogisticSolOn a b u (Ici t₀))
    (hu_pos : ∀ t ∈ Ici t₀, 0 < u t) (hv_pos : ∀ t ∈ Ici t₀, 0 < v t)
    (hv_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt v (v' t) (Ici t₀) t)
    (hv_gt : ∀ t ∈ Ici t₀, v t * (a t - b t * v t) < v' t)
    (hinit : u t₀ ≤ v t₀) : ∀ t, t₀ < t → u t < v t := by
  intro t ht
  set E : ℝ → ℝ := fun x ↦ Real.exp (∫ s in t₀..x, a s)
  set w : ℝ → ℝ := fun x ↦ ((u x)⁻¹ - (v x)⁻¹) * E x
  have hv_cont : ContinuousOn v (Ici t₀) := fun s hs ↦ (hv_deriv s hs).continuousWithinAt
  have hw_cont : ContinuousOn w (Icc t₀ t) :=
    (continuousOn_inv_sub_inv_Icc hu_sol.continuousOn hv_cont hu_pos hv_pos).fun_mul
      (continuous_exp_integral ha t₀).continuousOn
  have hw_deriv : ∀ s ∈ Ioo t₀ t,
      HasDerivAt w ((v' s - v s * (a s - b s * v s)) / (v s) ^ 2 * E s) s := by
    intro s hs
    have hz_d : HasDerivAt (fun x ↦ (u x)⁻¹ - (v x)⁻¹)
        (-(-v' s / (v s) ^ 2 + u s * (a s - b s * u s) / (u s) ^ 2)) s := by
      simpa only [neg_sub] using
        (hasDerivAt_inv_sub_inv_Ioo hu_sol hu_pos hv_pos hv_deriv hs).fun_neg
    refine (hz_d.fun_mul (ha.integral_hasStrictDerivAt t₀ s).hasDerivAt.exp).congr_deriv ?_
    field_simp [(hu_pos s hs.1.le).ne', (hv_pos s hs.1.le).ne']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope w
    (fun s ↦ (v' s - v s * (a s - b s * v s)) / (v s) ^ 2 * E s) ht hw_cont hw_deriv
  have hslope_pos : 0 < (w t - w t₀) / (t - t₀) := by
    rw [← hslope]
    exact mul_pos (div_pos (sub_pos.mpr (hv_gt c hc.1.le)) (sq_pos_of_pos (hv_pos c hc.1.le)))
      (Real.exp_pos _)
  have hw0_nn : 0 ≤ w t₀ := by
    simp only [w, E, intervalIntegral.integral_same, Real.exp_zero, mul_one]
    exact sub_nonneg.mpr
      ((inv_le_inv₀ (hv_pos t₀ self_mem_Ici) (hu_pos t₀ self_mem_Ici)).mpr hinit)
  have hdiff_pos : 0 < (u t)⁻¹ - (v t)⁻¹ := pos_of_mul_pos_left
    (hw0_nn.trans_lt (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hslope_pos)))
    (Real.exp_pos _).le
  exact (inv_lt_inv₀ (hv_pos t ht.le) (hu_pos t ht.le)).mp (sub_pos.mp hdiff_pos)

end Comparison

/-- **Uniform crowding-perturbation continuity**: adding a small nonnegative `ω`-periodic
crowding perturbation `η * g` to `b` preserves nonnegativity and positive average and perturbs
`ODE.bernoulliPeriodicSol` uniformly on `ℝ` by less than any prescribed `ε > 0`. -/
theorem exists_pos_bernoulliPeriodicSol_add_crowding_perturbation_lt
    {ω : ℝ} {a b g : ℝ → ℝ} {ε : ℝ}
    (hω : 0 < ω) (ha_cont : Continuous a) (ha_per : Function.Periodic a ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g ω)
    (hb_nn : ∀ t, 0 ≤ b t) (hg_nn : ∀ t, 0 ≤ g t)
    (ha_avg : 0 < periodicAverage ω a) (hb_avg : 0 < periodicAverage ω b) (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η, 0 < η ∧ η < η₀ →
      (∀ t, 0 ≤ b t + η * g t) ∧
      0 < periodicAverage ω (fun s ↦ b s + η * g s) ∧
      ∀ t, |bernoulliPeriodicSol ω a (fun s ↦ b s + η * g s) t -
        bernoulliPeriodicSol ω a b t| < ε := by
  set E : ℝ → ℝ := fun x ↦ Real.exp (∫ s in (0 : ℝ)..x, a s)
  have hE_cont : Continuous E := continuous_exp_integral ha_cont 0
  obtain ⟨tE, _, htE_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hω.le⟩ hE_cont.continuousOn
  set ME : ℝ := E tE; set Cb : ℝ := bernoulliPeriodicConst ω a b
  set Cg : ℝ := bernoulliPeriodicConst ω a g; set Igω : ℝ := ∫ s in (0 : ℝ)..ω, g s * E s
  have hCb_pos : 0 < Cb := bernoulliPeriodicConst_pos hω ha_cont hb_cont hb_nn ha_avg hb_avg
  have hIgω_nn : 0 ≤ Igω :=
    intervalIntegral.integral_nonneg hω.le fun s _ ↦ mul_nonneg (hg_nn s) (Real.exp_pos _).le
  have hCg_nn : 0 ≤ Cg := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (integral_pos_of_periodicAverage_pos hω ha_avg))).le) hIgω_nn
  set M : ℝ := ME * (Igω + Cg) / Cb ^ 2; have hM_nn : 0 ≤ M := by positivity
  refine ⟨ε / (M + 1), by positivity, fun η ⟨hη_pos, hη_lt⟩ ↦ ?_⟩
  refine ⟨fun t ↦ add_nonneg (hb_nn t) (mul_nonneg hη_pos.le (hg_nn t)), ?_, fun t ↦ ?_⟩
  · rw [periodicAverage_add (hb_cont.intervalIntegrable 0 ω)
        ((continuous_const.fun_mul hg_cont).intervalIntegrable 0 ω), periodicAverage_const_mul]
    linarith [mul_nonneg hη_pos.le (periodicAverage_nonneg_of_nonneg hω.le fun t _ ↦ hg_nn t)]
  · have hper_bη := periodic_bernoulliPeriodicSol hω ha_cont ha_per
      (hb_cont.fun_add (continuous_const.fun_mul hg_cont) : Continuous (fun s ↦ b s + η * g s))
      (fun s ↦ by simp only [hb_per s, hg_per s]) ha_avg
    have hper_b := periodic_bernoulliPeriodicSol hω ha_cont ha_per hb_cont hb_per ha_avg
    let r : ℝ := Int.fract (t / ω) * ω
    have hr : r ∈ Icc (0 : ℝ) ω := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico ω t hω)
    have hshift : |bernoulliPeriodicSol ω a (fun s ↦ b s + η * g s) t -
        bernoulliPeriodicSol ω a b t| =
        |bernoulliPeriodicSol ω a (fun s ↦ b s + η * g s) r - bernoulliPeriodicSol ω a b r| := by
      conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq ω t hω.ne']
      rw [hper_bη.zsmul ⌊t / ω⌋ r, hper_b.zsmul ⌊t / ω⌋ r]
    rw [hshift, bernoulliPeriodicSol_eq_exp_mul_inv_add, bernoulliPeriodicSol_eq_exp_mul_inv_add]
    have hIb_add : ∀ x : ℝ, ∫ s in (0 : ℝ)..x, (b s + η * g s) * E s =
        (∫ s in (0 : ℝ)..x, b s * E s) + η * ∫ s in (0 : ℝ)..x, g s * E s := fun x ↦ by
      rw [show (fun s ↦ (b s + η * g s) * E s) = fun s ↦ b s * E s + η * (g s * E s) by
          ext s; ring,
        intervalIntegral.integral_add ((hb_cont.fun_mul hE_cont).intervalIntegrable 0 x)
          ((continuous_const.fun_mul (hg_cont.fun_mul hE_cont)).intervalIntegrable 0 x),
        intervalIntegral.integral_const_mul]
    set Db : ℝ := (∫ s in (0 : ℝ)..r, b s * E s) + Cb
    set Dg : ℝ := (∫ s in (0 : ℝ)..r, g s * E s) + Cg
    have hDb_ge : Cb ≤ Db := le_add_of_nonneg_left
      (intervalIntegral.integral_nonneg hr.1 fun s _ ↦ mul_nonneg (hb_nn s) (Real.exp_pos _).le)
    have hDb_pos : 0 < Db := hCb_pos.trans_le hDb_ge
    have hDg_nn : 0 ≤ Dg := add_nonneg
      (intervalIntegral.integral_nonneg hr.1 fun s _ ↦ mul_nonneg (hg_nn s) (Real.exp_pos _).le)
      hCg_nn
    have hDg_le : Dg ≤ Igω + Cg := by
      have hdiff_nn : 0 ≤ ∫ s in r..ω, g s * E s :=
        intervalIntegral.integral_nonneg hr.2 fun s _ ↦ mul_nonneg (hg_nn s) (Real.exp_pos _).le
      linarith [intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.fun_mul hE_cont).intervalIntegrable (μ := volume) 0 r)
        ((hg_cont.fun_mul hE_cont).intervalIntegrable (μ := volume) r ω)]
    have hDη_pos : 0 < Db + η * Dg := add_pos_of_pos_of_nonneg hDb_pos (mul_nonneg hη_pos.le hDg_nn)
    rw [show (∫ s in (0 : ℝ)..r, (b s + η * g s) * Real.exp (∫ u in (0 : ℝ)..s, a u)) +
        bernoulliPeriodicConst ω a (fun s ↦ b s + η * g s) = Db + η * Dg by
      have hC_add : bernoulliPeriodicConst ω a (fun s ↦ b s + η * g s) = Cb + η * Cg := by
        simp only [Cb, Cg, bernoulliPeriodicConst_def]
        rw [show ∫ s in (0 : ℝ)..ω, (b s + η * g s) * Real.exp (∫ u in (0 : ℝ)..s, a u) =
          (∫ s in (0 : ℝ)..ω, b s * E s) + η * ∫ s in (0 : ℝ)..ω, g s * E s from hIb_add ω]; ring
      rw [show ∫ s in (0 : ℝ)..r, (b s + η * g s) * Real.exp (∫ u in (0 : ℝ)..s, a u) =
        (∫ s in (0 : ℝ)..r, b s * E s) + η * ∫ s in (0 : ℝ)..r, g s * E s from hIb_add r, hC_add]
      ring]
    change |E r * (Db + η * Dg)⁻¹ - E r * Db⁻¹| < ε
    rw [show E r * (Db + η * Dg)⁻¹ - E r * Db⁻¹ = -(E r * (η * Dg) / ((Db + η * Dg) * Db)) by
        field_simp [hDη_pos.ne', hDb_pos.ne']; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have hden_ge : Cb ^ 2 ≤ (Db + η * Dg) * Db := by
      rw [sq]
      exact mul_le_mul (hDb_ge.trans (le_add_of_nonneg_right (mul_nonneg hη_pos.le hDg_nn)))
        hDb_ge hCb_pos.le (by positivity)
    have hnum_le : E r * (η * Dg) ≤ ME * (η * (Igω + Cg)) :=
      mul_le_mul (htE_max hr) (mul_le_mul_of_nonneg_left hDg_le hη_pos.le)
        (mul_nonneg hη_pos.le hDg_nn) (Real.exp_pos _).le
    calc E r * (η * Dg) / ((Db + η * Dg) * Db)
        ≤ ME * (η * (Igω + Cg)) / Cb ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hCb_pos) hden_ge
      _ = η * M := by simp only [M]; ring
      _ < ε / (M + 1) * M + ε / (M + 1) := by
          linarith [mul_le_mul_of_nonneg_right hη_lt.le hM_nn,
            show (0 : ℝ) < ε / (M + 1) by positivity]
      _ = ε := by field_simp [show M + 1 ≠ 0 by linarith]

/-! ### 4. Non-vacuity and sharpness witnesses -/

/-- Constant-coefficient specialization: for positive constants `a₀, b₀` and period `ω > 0`,
`ODE.bernoulliPeriodicSol` is the carrying-capacity equilibrium `a₀ / b₀`. -/
theorem bernoulliPeriodicSol_const {ω a₀ b₀ : ℝ} (hω : 0 < ω) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    bernoulliPeriodicSol ω (fun _ ↦ a₀) (fun _ ↦ b₀) = fun _ ↦ a₀ / b₀ := by
  refine (eq_bernoulliPeriodicSol_of_periodic_sol hω continuous_const continuous_const
    (by rwa [periodicAverage_const hω.ne']) (fun _ ↦ rfl)
    (fun t ↦ ?_) (fun _ ↦ div_pos ha₀ hb₀)).symm
  rw [show a₀ / b₀ * (a₀ - b₀ * (a₀ / b₀)) = 0 by field_simp [hb₀.ne']; ring]
  exact hasDerivAt_const t (a₀ / b₀)

/-- Non-vacuity and non-tautology witnesses for `ODE.IsBernoulliLogisticSol` on `ℝ`. -/
theorem exists_isBernoulliLogisticSol_and_not :
    (∃ a b v : ℝ → ℝ, IsBernoulliLogisticSol a b v ∧ ∀ t, 0 < v t) ∧
    (∃ a b v : ℝ → ℝ, ¬ IsBernoulliLogisticSol a b v) := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun t ↦ ?_, fun _ ↦ zero_lt_one⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun h ↦ ?_⟩⟩
  · simpa only [mul_one, sub_self, mul_zero] using hasDerivAt_const t (1 : ℝ)
  · have h0 := (h 0).unique (hasDerivAt_const (0 : ℝ) (2 : ℝ)); norm_num at h0

/-- **Sharpness witness for nonnegativity of `b`**: with `ω = 2π`, `a ≡ 1`, and sign-changing
`b(t) = 1 + 2 sin t - 2 cos t`, both coefficients are continuous and `2π`-periodic with
`periodicAverage (2π) a = 1 > 0` and `periodicAverage (2π) b = 1 > 0`, yet no strictly positive
`2π`-periodic solution of `v' = v * (a - b * v)` exists on `ℝ`. -/
theorem not_exists_pos_periodic_bernoulliLogisticSol_of_signChanging_b :
    let ω : ℝ := 2 * Real.pi
    let a : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → ℝ := fun t ↦ 1 + 2 * Real.sin t - 2 * Real.cos t
    0 < ω ∧ Continuous a ∧ Continuous b ∧
      Function.Periodic a ω ∧ Function.Periodic b ω ∧
      periodicAverage ω a = 1 ∧ periodicAverage ω b = 1 ∧
      ¬ ∃ v : ℝ → ℝ, Function.Periodic v ω ∧ IsBernoulliLogisticSol a b v ∧ ∀ t, 0 < v t := by
  intro ω a b
  have hω : 0 < ω := by positivity
  have ha_cont : Continuous a := continuous_const
  have hb_cont : Continuous b :=
    (continuous_const.fun_add (continuous_const.fun_mul Real.continuous_sin)).fun_sub
      (continuous_const.fun_mul Real.continuous_cos)
  have ha_avg : periodicAverage ω a = 1 := periodicAverage_const hω.ne' 1
  have hb_avg : periodicAverage ω b = 1 := by
    have hF : ∀ x ∈ uIcc (0 : ℝ) ω,
        HasDerivAt (fun t ↦ t - 2 * Real.cos t - 2 * Real.sin t) (b x) x := fun x _ ↦ by
      refine (((hasDerivAt_id x).fun_sub ((Real.hasDerivAt_cos x).const_mul 2)).fun_sub
        ((Real.hasDerivAt_sin x).const_mul 2)).congr_deriv ?_; simp only [b]; ring
    rw [periodicAverage_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hb_cont.intervalIntegrable 0 ω)]
    simp only [ω, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨hω, ha_cont, hb_cont, fun _ ↦ rfl,
    fun t ↦ by simp only [b, ω, Real.sin_add_two_pi, Real.cos_add_two_pi], ha_avg, hb_avg, ?_⟩
  rintro ⟨v, hv_per, hv_sol, hv_pos⟩
  have hv_eq := eq_bernoulliPeriodicSol_of_periodic_sol hω ha_cont hb_cont
    (by rw [ha_avg]; exact zero_lt_one) hv_per hv_sol hv_pos
  have hG : ∀ x ∈ uIcc (0 : ℝ) ω,
      HasDerivAt (fun s ↦ Real.exp s * (1 - 2 * Real.cos s))
        (b x * Real.exp (∫ u in (0 : ℝ)..x, a u)) x := fun x _ ↦ by
    refine ((Real.hasDerivAt_exp x).fun_mul
      ((hasDerivAt_const x (1 : ℝ)).fun_sub ((Real.hasDerivAt_cos x).const_mul 2))).congr_deriv ?_
    simp only [a, b, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring
  have hIω : ∫ s in (0 : ℝ)..ω, b s * Real.exp (∫ u in (0 : ℝ)..s, a u) = -(Real.exp ω - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((hb_cont.fun_mul (continuous_exp_integral ha_cont 0)).intervalIntegrable 0 ω)]
    simp only [ω, Real.cos_two_pi, Real.cos_zero, Real.exp_zero]; ring
  have hC : bernoulliPeriodicConst ω a b = -1 := by
    rw [bernoulliPeriodicConst_def, hIω, show ∫ s in (0 : ℝ)..ω, a s = ω by simp [a]]
    field_simp [(sub_pos.mpr (Real.one_lt_exp_iff.mpr hω)).ne']
  have hv0 : v 0 = -1 := by
    rw [hv_eq, bernoulliPeriodicSol_eq_exp_mul_inv_add, intervalIntegral.integral_same,
      intervalIntegral.integral_same, Real.exp_zero, zero_add, one_mul, hC, inv_neg, inv_one]
  linarith [hv_pos 0]

end ODE
