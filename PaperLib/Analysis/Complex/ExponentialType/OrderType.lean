module

public import PaperLib.Analysis.Complex.ThreeCircles
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Numerical Growth Order and Exponential Type of Complex Functions

This module defines the `ℝ≥0∞`-valued numerical growth order `PaperLib.Complex.entireOrder` and
exponential type `PaperLib.Complex.exponentialType` of complex functions `f : ℂ → ℂ` via the
circle maximum norm `Complex.circleMaxNorm` from `PaperLib.Analysis.Complex.ThreeCircles`. It
establishes global exponential-bound characterizations, the bridge to `TauCeti.OrderLE`, algebraic
and differentiation stability, Whittaker's Cauchy--Stirling derivative-root formula for exponential
type, and concrete sharpness examples.

## Main definitions

* `PaperLib.Complex.entireOrder`: `ℝ≥0∞`-valued numerical growth order defined from
  `Complex.circleMaxNorm`.
* `PaperLib.Complex.exponentialType`: `ℝ≥0∞`-valued exponential type defined from
  `Complex.circleMaxNorm`.

## Main results

* `PaperLib.Complex.entireOrder_def`, `PaperLib.Complex.entireOrder_congr`,
  `PaperLib.Complex.exponentialType_def`, `PaperLib.Complex.exponentialType_congr`,
  `PaperLib.Complex.exponentialType_eq_limsup_log_div`: unfolding, congruence, and simplified
  `limsup` formulas.
* `PaperLib.Complex.exponentialType_le_iff_forall_exp_bound`,
  `PaperLib.Complex.exponentialType_lt_iff_exists_exp_bound`,
  `PaperLib.Complex.exists_exp_bound_of_exponentialType_lt`,
  `PaperLib.Complex.exponentialType_lt_top_iff_exists_exp_bound`: global exponential growth
  characterizations for continuous functions.
* `PaperLib.Complex.entireOrder_le_one_of_exponentialType_lt_top`,
  `PaperLib.Complex.exponentialType_eq_zero_of_entireOrder_lt_one`,
  `PaperLib.Complex.entireOrder_le_of_orderLE`, `PaperLib.Complex.orderLE_of_entireOrder_le`:
  order--type relations and exact bridge to `TauCeti.OrderLE`.
* `PaperLib.Complex.exponentialType_const`, `PaperLib.Complex.entireOrder_const`,
  `PaperLib.Complex.exponentialType_polynomial_eval`,
  `PaperLib.Complex.entireOrder_polynomial_eval`, `PaperLib.Complex.exponentialType_neg`,
  `PaperLib.Complex.exponentialType_const_mul_le`, `PaperLib.Complex.exponentialType_const_mul`,
  `PaperLib.Complex.exponentialType_add_le`, `PaperLib.Complex.exponentialType_sub_le`,
  `PaperLib.Complex.exponentialType_add_eq_max_of_ne`,
  `PaperLib.Complex.exponentialType_sum_le`, `PaperLib.Complex.exponentialType_comp_add`,
  `PaperLib.Complex.exponentialType_comp_sub`, `PaperLib.Complex.exponentialType_deriv_le`,
  `PaperLib.Complex.exponentialType_iteratedDeriv_le`: stability under algebraic operations, affine
  translations/reflections, and differentiation.
* `PaperLib.Complex.limsup_iteratedDeriv_rpow_eq_exponentialType`,
  `PaperLib.Complex.exists_iteratedDeriv_bound_of_exponentialType_lt`: Whittaker's Cauchy--Stirling
  formula identifying exponential type with `limsup_{n → ∞} ‖f^{(n)}(z₀)‖^{1/n}` and its
  derivative bound.
* `PaperLib.Complex.exponentialType_cexp_mul`, `PaperLib.Complex.entireOrder_cexp_mul`,
  `PaperLib.Complex.exponentialType_sin_mul`, `PaperLib.Complex.exponentialType_sin_pi_mul_nat`,
  `PaperLib.Complex.exponentialType_cexp_sq`, `PaperLib.Complex.entireOrder_cexp_sq`: explicit
  order and type evaluations on exponentials, trigonometric functions, and `exp (z ^ 2)`.

## References

* R. P. Boas, Jr., *Entire Functions*, Academic Press, New York, 1954.
* B. Ya. Levin, *Lectures on Entire Functions*, Translations of Mathematical Monographs 150,
  American Mathematical Society, 1996, DOI `10.1090/mmono/150`.
* E. M. Stein, *Functions of Exponential Type*, Ann. of Math. (2) 65 (1957), no. 3, 582--592,
  DOI `10.2307/1970066`.
* Michel Waldschmidt, *Lidstone interpolation I. One variable*, arXiv:2303.04514 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology Asymptotics Bornology
open scoped ENNReal NNReal Nat BigOperators Pointwise
open _root_.Complex (circleMaxNorm circleMaxNorm_def norm_le_circleMaxNorm circleMaxNorm_le_iff I)

namespace PaperLib.Complex

/-! ### 1. Definitions and basic properties -/

/-- The numerical growth order of `f : ℂ → ℂ`, valued in `ℝ≥0∞`:
`limsup_{r → ∞} log (max 1 (log (max 1 (circleMaxNorm f 0 r)))) / log r`. -/
noncomputable def entireOrder (f : ℂ → ℂ) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦
      ENNReal.ofReal (Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r)))) / Real.log r))
    Filter.atTop

/-- Definitional unfolding of `PaperLib.Complex.entireOrder`. -/
theorem entireOrder_def (f : ℂ → ℂ) :
    entireOrder f =
      Filter.limsup
        (fun r : ℝ ↦
          ENNReal.ofReal
            (Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r)))) / Real.log r))
        Filter.atTop := by
  rfl

/-- Pointwise equal functions have the same numerical growth order. -/
theorem entireOrder_congr {f g : ℂ → ℂ} (h : ∀ z, f z = g z) :
    entireOrder f = entireOrder g :=
  congrArg entireOrder (funext h)

/-- The exponential type of `f : ℂ → ℂ`, valued in `ℝ≥0∞`:
`limsup_{r → ∞} log (max 1 (circleMaxNorm f 0 r)) / r`. -/
noncomputable def exponentialType (f : ℂ → ℂ) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦ ENNReal.ofReal (Real.log (max 1 (circleMaxNorm f 0 r)) / r))
    Filter.atTop

/-- Definitional unfolding of `PaperLib.Complex.exponentialType`. -/
theorem exponentialType_def (f : ℂ → ℂ) :
    exponentialType f =
      Filter.limsup
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (max 1 (circleMaxNorm f 0 r)) / r))
        Filter.atTop := by
  rfl

/-- Pointwise equal functions have the same exponential type. -/
theorem exponentialType_congr {f g : ℂ → ℂ} (h : ∀ z, f z = g z) :
    exponentialType f = exponentialType g :=
  congrArg exponentialType (funext h)

private lemma circleMaxNorm_nonneg_uncond (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    0 ≤ circleMaxNorm f c r := by
  rw [circleMaxNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)

/-- Clamping `circleMaxNorm f 0 r` below by `1` inside `exponentialType` is redundant because
`ENNReal.ofReal` sends nonpositive values to `0` and `circleMaxNorm f 0 r ≥ 0`. -/
theorem exponentialType_eq_limsup_log_div (f : ℂ → ℂ) :
    exponentialType f =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.log (circleMaxNorm f 0 r) / r))
        Filter.atTop := by
  rw [exponentialType_def]
  refine Filter.limsup_congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hnn : 0 ≤ circleMaxNorm f 0 r := circleMaxNorm_nonneg_uncond f 0 r
  rcases le_or_gt 1 (circleMaxNorm f 0 r) with h1 | h1
  · rw [max_eq_right h1]
  · rw [max_eq_left h1.le, Real.log_one, zero_div, ENNReal.ofReal_zero]
    symm
    refine ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg ?_ hr.le)
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
    · exact (Real.log_neg hpos h1).le

/-! ### 2. Global exponential-bound characterizations and order bridge -/

private lemma pos_of_lt_ofReal {a : ℝ≥0∞} {σ : ℝ} (h : a < ENNReal.ofReal σ) : 0 < σ := by
  by_contra hle
  push Not at hle
  rw [ENNReal.ofReal_of_nonpos hle] at h
  exact not_lt_bot h

private lemma ennreal_le_ofReal_of_forall_gt {a : ℝ≥0∞} {τ : ℝ}
    (h : ∀ ε > 0, a ≤ ENNReal.ofReal (τ + ε)) : a ≤ ENNReal.ofReal τ := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  by_cases hbt : b = ⊤
  · subst hbt; exact le_top
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (bot_le.trans_lt hb).ne' hbt
    have hlt : τ < b.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp ((ENNReal.ofReal_toReal hbt).symm ▸ hb)
    have hle := h (b.toReal - τ) (sub_pos.mpr hlt)
    rwa [add_sub_cancel, ENNReal.ofReal_toReal hbt] at hle

private lemma limsup_ofReal_le_of_eventually_le {α : Type*} {l : Filter α} {u : α → ℝ} {a : ℝ}
    (h : ∀ᶠ x in l, u x ≤ a) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (u x)) l ≤ ENNReal.ofReal a :=
  Filter.limsup_le_of_le (by isBoundedDefault) (h.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

private lemma circleMaxNorm_le_of_forall_norm_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) : circleMaxNorm f 0 r ≤ M := by
  rw [circleMaxNorm_def]
  exact csSup_le ((NormedSpace.sphere_nonempty.mpr hr).image _)
    (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)

private lemma exponentialType_le_of_exp_bound {f : ℂ → ℂ} {τ C : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (τ * ‖z‖)) :
    exponentialType f ≤ ENNReal.ofReal τ := by
  refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
  rw [exponentialType_def]
  refine limsup_ofReal_le_of_eventually_le ?_
  have hC1 : 1 ≤ max 1 C := le_max_left 1 C
  filter_upwards [eventually_gt_atTop (max 0 (Real.log (max 1 C) / ε))] with r hr
  have hr_pos : 0 < r := (le_max_left _ _).trans_lt hr
  have hM : circleMaxNorm f 0 r ≤ C * Real.exp (τ * r) :=
    circleMaxNorm_le_of_forall_norm_le hr_pos.le fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm] at hz
      exact hz ▸ hb z
  have hmax : max 1 (circleMaxNorm f 0 r) ≤ max 1 C * Real.exp (τ * r) :=
    max_le (one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp (mul_nonneg hτ hr_pos.le)))
      (hM.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le))
  have hlog : Real.log (max 1 (circleMaxNorm f 0 r)) ≤ Real.log (max 1 C) + τ * r := by
    calc Real.log (max 1 (circleMaxNorm f 0 r))
        ≤ Real.log (max 1 C * Real.exp (τ * r)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
      _ = Real.log (max 1 C) + τ * r := by
          rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hC1).ne' (Real.exp_pos _).ne',
            Real.log_exp]
  have hdiv : Real.log (max 1 C) / r ≤ ε := by
    rw [div_le_iff₀ hr_pos]
    linarith [(div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hr)]
  calc Real.log (max 1 (circleMaxNorm f 0 r)) / r
      ≤ (Real.log (max 1 C) + τ * r) / r := div_le_div_of_nonneg_right hlog hr_pos.le
    _ = Real.log (max 1 C) / r + τ := by rw [add_div, mul_div_cancel_right₀ τ hr_pos.ne']
    _ ≤ τ + ε := by linarith

/-- Global exponential-bound characterization of `exponentialType f ≤ ENNReal.ofReal τ` for a
continuous function `f : ℂ → ℂ` and `0 ≤ τ`. -/
theorem exponentialType_le_iff_forall_exp_bound {f : ℂ → ℂ} (hf : Continuous f) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    exponentialType f ≤ ENNReal.ofReal τ ↔
      ∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖) := by
  constructor
  · intro h ε hε
    have hlt : exponentialType f < ENNReal.ofReal (τ + ε) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    rw [exponentialType_def] at hlt
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault))
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hf.continuousOn.norm
    let C : ℝ := max 1 M
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    refine ⟨C, hC_pos, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ ≤ R
    · have hfz : ‖f z‖ ≤ M := hM ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩
      calc ‖f z‖ ≤ C * 1 := by simpa only [mul_one] using hfz.trans (le_max_right 1 M)
        _ ≤ C * Real.exp ((τ + ε) * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))) hC_pos.le
    · push Not at hz
      have hlt_z :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp (hR₀ ‖z‖ ((le_max_left R₀ 1).trans hz.le))
      have hlog_lt : Real.log (max 1 (circleMaxNorm f 0 ‖z‖)) < (τ + ε) * ‖z‖ :=
        (div_lt_iff₀ (hR_pos.trans hz)).mp hlt_z
      have hmax_le : max 1 (circleMaxNorm f 0 ‖z‖) ≤ Real.exp ((τ + ε) * ‖z‖) := by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        exact Real.exp_le_exp.mpr hlog_lt.le
      have hfz : ‖f z‖ ≤ Real.exp ((τ + ε) * ‖z‖) :=
        (norm_le_circleMaxNorm hf.continuousOn (mem_sphere_zero_iff_norm.mpr rfl)).trans
          ((le_max_right _ _).trans hmax_le)
      calc ‖f z‖ = 1 * ‖f z‖ := (one_mul _).symm
        _ ≤ C * Real.exp ((τ + ε) * ‖z‖) :=
          mul_le_mul (le_max_left 1 M) hfz (norm_nonneg _) hC_pos.le
  · intro h
    refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
    obtain ⟨C, _, hb⟩ := h ε hε
    exact exponentialType_le_of_exp_bound (by linarith) hb

/-- Strict exponential-type bound characterization for continuous `f : ℂ → ℂ` and `0 < σ`. -/
theorem exponentialType_lt_iff_exists_exp_bound {f : ℂ → ℂ} (hf : Continuous f) {σ : ℝ}
    (hσ : 0 < σ) :
    exponentialType f < ENNReal.ofReal σ ↔
      ∃ τ ∈ Set.Ico 0 σ, ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (τ * ‖z‖) := by
  constructor
  · intro h
    have hne : exponentialType f ≠ ⊤ := (h.trans ENNReal.ofReal_lt_top).ne
    let τ₀ : ℝ := (exponentialType f).toReal
    have hτ₀_eq : ENNReal.ofReal τ₀ = exponentialType f := ENNReal.ofReal_toReal hne
    have hτ₀_lt : τ₀ < σ := (ENNReal.ofReal_lt_ofReal_iff hσ).mp (hτ₀_eq.symm ▸ h)
    let ε : ℝ := (σ - τ₀) / 2
    obtain ⟨C, hC, hb⟩ := (exponentialType_le_iff_forall_exp_bound hf ENNReal.toReal_nonneg).mp
      hτ₀_eq.ge ε (by dsimp [ε]; linarith)
    refine ⟨τ₀ + ε, ⟨by dsimp [ε]; linarith [ENNReal.toReal_nonneg (a := exponentialType f)],
      by dsimp [ε]; linarith⟩, C, hC, hb⟩
  · rintro ⟨τ, ⟨hτ0, hτσ⟩, _, _, hb⟩
    exact (exponentialType_le_of_exp_bound hτ0 hb).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hσ).mpr hτσ)

/-- If `f : ℂ → ℂ` is continuous with `exponentialType f < ENNReal.ofReal σ`, then `‖f z‖` admits a
global bound `C * Real.exp (σ * ‖z‖)` with `C > 0`. -/
theorem exists_exp_bound_of_exponentialType_lt {f : ℂ → ℂ} {σ : ℝ} (hf : Continuous f)
    (h : exponentialType f < ENNReal.ofReal σ) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * ‖z‖) := by
  obtain ⟨τ, ⟨_, hτσ⟩, C, hC, hb⟩ :=
    (exponentialType_lt_iff_exists_exp_bound hf (pos_of_lt_ofReal h)).mp h
  refine ⟨C, hC, fun z ↦ (hb z).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτσ.le (norm_nonneg z))) hC.le

/-- Finite exponential type is equivalent for continuous functions to a global exponential bound
`‖f z‖ ≤ C * Real.exp (a * ‖z‖)` with `C > 0` and `a > 0`. -/
theorem exponentialType_lt_top_iff_exists_exp_bound {f : ℂ → ℂ} (hf : Continuous f) :
    exponentialType f < ⊤ ↔ ∃ C > 0, ∃ a > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖) := by
  constructor
  · intro h
    let a : ℝ := (exponentialType f).toReal + 1
    have ha : 0 < a := by dsimp [a]; linarith [ENNReal.toReal_nonneg (a := exponentialType f)]
    have hlt : exponentialType f < ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_toReal h.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff ha).mpr (by dsimp [a]; linarith)
    obtain ⟨C, hC, hb⟩ := exists_exp_bound_of_exponentialType_lt hf hlt
    exact ⟨C, hC, a, ha, hb⟩
  · rintro ⟨_, _, a, ha, hb⟩
    exact (exponentialType_le_of_exp_bound ha.le hb).trans_lt ENNReal.ofReal_lt_top

/-- Any function of finite exponential type has numerical growth order at most `1`. -/
theorem entireOrder_le_one_of_exponentialType_lt_top {f : ℂ → ℂ} (h : exponentialType f < ⊤) :
    entireOrder f ≤ 1 := by
  let M : ℝ := (exponentialType f).toReal + 1
  have hM : 0 < M := by dsimp [M]; linarith [ENNReal.toReal_nonneg (a := exponentialType f)]
  have hlt : exponentialType f < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal h.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM).mpr (by dsimp [M]; linarith)
  rw [exponentialType_def] at hlt
  have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  rw [← ENNReal.ofReal_one]
  refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
  rw [entireOrder_def]
  refine limsup_ofReal_le_of_eventually_le ?_
  have hev_eps : ∀ᶠ r : ℝ in atTop, Real.log M / Real.log r ≤ ε :=
    ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually (gt_mem_nhds hε)).mono
      fun _ hr ↦ hr.le
  filter_upwards [hev, hev_eps, eventually_gt_atTop (max 1 M⁻¹)] with r hr hre hr_big
  have hr1 : 1 < r := (le_max_left 1 M⁻¹).trans_lt hr_big
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hMr1 : 1 ≤ M * r := by
    calc (1 : ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hM.ne').symm
      _ ≤ M * r := mul_le_mul_of_nonneg_left ((le_max_right 1 M⁻¹).trans_lt hr_big).le hM.le
  have hlog_lt : Real.log (max 1 (circleMaxNorm f 0 r)) < M * r :=
    (div_lt_iff₀ hr_pos).mp ((ENNReal.ofReal_lt_ofReal_iff hM).mp hr)
  have hlog_le : Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r)))) ≤
      Real.log M + Real.log r := by
    calc Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r))))
        ≤ Real.log (M * r) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le hMr1 hlog_lt.le)
      _ = Real.log M + Real.log r := Real.log_mul hM.ne' hr_pos.ne'
  calc Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r)))) / Real.log r
      ≤ (Real.log M + Real.log r) / Real.log r :=
        div_le_div_of_nonneg_right hlog_le hlogr_pos.le
    _ = Real.log M / Real.log r + 1 := by rw [add_div, div_self hlogr_pos.ne']
    _ ≤ 1 + ε := by linarith

/-- Any function of numerical growth order strictly less than `1` has exponential type `0`. -/
theorem exponentialType_eq_zero_of_entireOrder_lt_one {f : ℂ → ℂ} (h : entireOrder f < 1) :
    exponentialType f = 0 := by
  have hne : entireOrder f ≠ ⊤ := (h.trans ENNReal.one_lt_top).ne
  let ρ : ℝ := (entireOrder f).toReal
  have hρ_lt : ρ < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    (by rwa [ENNReal.ofReal_toReal hne, ENNReal.ofReal_one])
  let α : ℝ := (ρ + 1) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith [ENNReal.toReal_nonneg (a := entireOrder f)]
  have hlt : entireOrder f < ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hα_pos).mpr (by dsimp [α]; linarith)
  rw [entireOrder_def] at hlt
  have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
  rw [zero_add, exponentialType_def]
  refine limsup_ofReal_le_of_eventually_le ?_
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ (α - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < -(α - 1) by dsimp [α]; linarith)).congr fun r ↦ by ring_nf
  have hev_eps : ∀ᶠ r : ℝ in atTop, r ^ (α - 1) ≤ ε :=
    (hrpow.eventually (gt_mem_nhds hε)).mono fun _ hr ↦ hr.le
  filter_upwards [hev, hev_eps, eventually_gt_atTop (1 : ℝ)] with r hr hre hr1
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlog_lt : Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r)))) < α * Real.log r :=
    (div_lt_iff₀ (Real.log_pos hr1)).mp ((ENNReal.ofReal_lt_ofReal_iff hα_pos).mp hr)
  have hinner : Real.log (max 1 (circleMaxNorm f 0 r)) ≤ r ^ α := by
    have hmax_le : max 1 (Real.log (max 1 (circleMaxNorm f 0 r))) ≤ r ^ α := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
        Real.rpow_def_of_pos hr_pos, mul_comm]
      exact Real.exp_le_exp.mpr hlog_lt.le
    exact (le_max_right _ _).trans hmax_le
  calc Real.log (max 1 (circleMaxNorm f 0 r)) / r
      ≤ r ^ α / r := div_le_div_of_nonneg_right hinner hr_pos.le
    _ = r ^ (α - 1) := by rw [Real.rpow_sub hr_pos, Real.rpow_one]
    _ ≤ ε := hre

/-- Bridge from `TauCeti.OrderLE`: if `0 ≤ A` and `TauCeti.OrderLE f A`, then
`entireOrder f ≤ ENNReal.ofReal A`. -/
theorem entireOrder_le_of_orderLE {f : ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A) (h : TauCeti.OrderLE f A) :
    entireOrder f ≤ ENNReal.ofReal A := by
  refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
  let A' : ℝ := A + ε / 2
  have hA'_pos : 0 < A' := by dsimp [A']; linarith
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (h.isBigO (show A < A' by dsimp [A']; linarith))
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hC₀
  let C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  rw [entireOrder_def]
  refine limsup_ofReal_le_of_eventually_le ?_
  have hpow_top : Tendsto (fun r : ℝ ↦ r ^ A') atTop atTop := tendsto_rpow_atTop hA'_pos
  have hev_logC : ∀ᶠ r : ℝ in atTop, Real.log C ≤ r ^ A' :=
    hpow_top.eventually (eventually_ge_atTop (Real.log C))
  have hev_one : ∀ᶠ r : ℝ in atTop, 1 ≤ 2 * r ^ A' :=
    (hpow_top.const_mul_atTop zero_lt_two).eventually (eventually_ge_atTop 1)
  have hev_eps : ∀ᶠ r : ℝ in atTop, Real.log 2 / Real.log r ≤ ε / 2 :=
    ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually
      (gt_mem_nhds (half_pos hε))).mono fun _ hr ↦ hr.le
  filter_upwards [hev_logC, hev_one, hev_eps, eventually_gt_atTop (max 1 R₀)]
    with r hr_logC hr_one hr_eps hr_big
  have hr1 : 1 < r := (le_max_left 1 R₀).trans_lt hr_big
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hM : circleMaxNorm f 0 r ≤ C * Real.exp (r ^ A') :=
    circleMaxNorm_le_of_forall_norm_le hr_pos.le fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm] at hz
      have hbd := hR₀ (hz.symm ▸ (le_max_right 1 R₀).trans hr_big.le)
      rw [hz, Real.norm_eq_abs, Real.abs_exp] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (Real.exp_pos _).le)
  have hmax1 : max 1 (circleMaxNorm f 0 r) ≤ C * Real.exp (r ^ A') :=
    max_le (one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp (Real.rpow_nonneg hr_pos.le _))) hM
  have hlog1 : Real.log (max 1 (circleMaxNorm f 0 r)) ≤ 2 * r ^ A' := by
    calc Real.log (max 1 (circleMaxNorm f 0 r))
        ≤ Real.log (C * Real.exp (r ^ A')) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax1
      _ = Real.log C + r ^ A' := by
          rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hC1).ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ 2 * r ^ A' := by linarith
  have hlog2 : Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r)))) ≤
      Real.log 2 + A' * Real.log r := by
    calc Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r))))
        ≤ Real.log (2 * r ^ A') :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le hr_one hlog1)
      _ = Real.log 2 + A' * Real.log r := by
          rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hr_pos A').ne', Real.log_rpow hr_pos]
  calc Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 r)))) / Real.log r
      ≤ (Real.log 2 + A' * Real.log r) / Real.log r :=
        div_le_div_of_nonneg_right hlog2 hlogr_pos.le
    _ = Real.log 2 / Real.log r + A' := by rw [add_div, mul_div_cancel_right₀ A' hlogr_pos.ne']
    _ ≤ A + ε := by dsimp [A']; linarith

/-- Bridge to `TauCeti.OrderLE`: for a continuous function `f : ℂ → ℂ` and `0 ≤ A`,
`entireOrder f ≤ ENNReal.ofReal A` implies `TauCeti.OrderLE f A`. Continuity ensures that the
circle norms on spheres are bounded above, guarding Mathlib's totalized `sSup`. -/
theorem orderLE_of_entireOrder_le {f : ℂ → ℂ} (hf : Continuous f) {A : ℝ} (hA : 0 ≤ A)
    (h : entireOrder f ≤ ENNReal.ofReal A) : TauCeti.OrderLE f A := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hA'_pos : 0 < A' := hA.trans_lt hA'
  have hlt : entireOrder f < ENNReal.ofReal A' :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hA'_pos).mpr hA')
  rw [entireOrder_def] at hlt
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault))
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_cobounded_le_norm (max R₀ 2)] with z hz
  have hz1 : 1 < ‖z‖ := by linarith [(le_max_right R₀ 2).trans hz]
  have hlt_z := (ENNReal.ofReal_lt_ofReal_iff hA'_pos).mp (hR₀ ‖z‖ ((le_max_left R₀ 2).trans hz))
  have hlog2_lt : Real.log (max 1 (Real.log (max 1 (circleMaxNorm f 0 ‖z‖)))) <
      A' * Real.log ‖z‖ :=
    (div_lt_iff₀ (Real.log_pos hz1)).mp hlt_z
  have hlog1_le : Real.log (max 1 (circleMaxNorm f 0 ‖z‖)) ≤ ‖z‖ ^ A' := by
    refine (le_max_right 1 _).trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
      Real.rpow_def_of_pos (zero_lt_one.trans hz1), mul_comm]
    exact Real.exp_le_exp.mpr hlog2_lt.le
  have hM_le : circleMaxNorm f 0 ‖z‖ ≤ Real.exp (‖z‖ ^ A') := by
    refine (le_max_right 1 _).trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact Real.exp_le_exp.mpr hlog1_le
  rw [one_mul, Real.norm_eq_abs, Real.abs_exp]
  exact (norm_le_circleMaxNorm hf.continuousOn (mem_sphere_zero_iff_norm.mpr rfl)).trans hM_le

/-! ### 3. Algebraic stability, affine invariance, and differentiation -/

/-- Every constant function has numerical growth order `0`. -/
@[simp]
theorem entireOrder_const (c : ℂ) : entireOrder (fun _ ↦ c) = 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  exact entireOrder_le_of_orderLE le_rfl (TauCeti.orderLE_const c 0)

/-- Every constant function has exponential type `0`. -/
@[simp]
theorem exponentialType_const (c : ℂ) : exponentialType (fun _ ↦ c) = 0 :=
  exponentialType_eq_zero_of_entireOrder_lt_one (by rw [entireOrder_const]; exact zero_lt_one)

/-- Every complex polynomial has numerical growth order `0`. -/
@[simp]
theorem entireOrder_polynomial_eval (p : Polynomial ℂ) : entireOrder p.eval = 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
  exact entireOrder_le_of_orderLE le_rfl p.orderLE_eval

/-- Every complex polynomial has exponential type `0`. -/
@[simp]
theorem exponentialType_polynomial_eval (p : Polynomial ℂ) : exponentialType p.eval = 0 :=
  exponentialType_eq_zero_of_entireOrder_lt_one
    (by rw [entireOrder_polynomial_eval]; exact zero_lt_one)

/-- Negation preserves exponential type. -/
@[simp]
theorem exponentialType_neg (f : ℂ → ℂ) : exponentialType (fun z ↦ -f z) = exponentialType f := by
  rw [exponentialType_def, exponentialType_def]
  refine Filter.limsup_congr (Eventually.of_forall fun r ↦ ?_)
  have hM : circleMaxNorm (fun z ↦ -f z) 0 r = circleMaxNorm f 0 r := by
    rw [circleMaxNorm_def, circleMaxNorm_def]
    simp only [norm_neg]
  rw [hM]

private lemma circleMaxNorm_const_mul (c : ℂ) (f : ℂ → ℂ) (r : ℝ) :
    circleMaxNorm (fun z ↦ c * f z) 0 r = ‖c‖ * circleMaxNorm f 0 r := by
  rw [circleMaxNorm_def, circleMaxNorm_def]
  have himg : (fun z ↦ ‖c * f z‖) '' sphere (0 : ℂ) r =
      ‖c‖ • ((fun z ↦ ‖f z‖) '' sphere (0 : ℂ) r) := by
    ext x
    simp only [mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨‖f z‖, ⟨z, hz, rfl⟩, (norm_mul c (f z)).symm⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, norm_mul c (f z)⟩
  rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

/-- Multiplying by a complex constant does not increase exponential type. -/
theorem exponentialType_const_mul_le (c : ℂ) (f : ℂ → ℂ) :
    exponentialType (fun z ↦ c * f z) ≤ exponentialType f := by
  by_cases htop : exponentialType f = ⊤
  · rw [htop]; exact le_top
  · let τ : ℝ := (exponentialType f).toReal
    have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
    have hτ_eq : ENNReal.ofReal τ = exponentialType f := ENNReal.ofReal_toReal htop
    rw [← hτ_eq]
    refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
    have hlt : exponentialType f < ENNReal.ofReal (τ + ε / 2) := by
      rw [← hτ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [exponentialType_def] at hlt
    have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    have hC1 : 1 ≤ max 1 ‖c‖ := le_max_left 1 ‖c‖
    have hev_eps : ∀ᶠ r : ℝ in atTop, Real.log (max 1 ‖c‖) / r ≤ ε / 2 :=
      ((tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (half_pos hε))).mono
        fun _ hr ↦ hr.le
    rw [exponentialType_def]
    refine limsup_ofReal_le_of_eventually_le ?_
    filter_upwards [hev, hev_eps, eventually_gt_atTop (0 : ℝ)] with r hr hre hr_pos
    have h1 : Real.log (max 1 (circleMaxNorm f 0 r)) / r < τ + ε / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hr
    have hmax : max 1 (circleMaxNorm (fun z ↦ c * f z) 0 r) ≤
        max 1 ‖c‖ * max 1 (circleMaxNorm f 0 r) := by
      rw [circleMaxNorm_const_mul]
      exact max_le (one_le_mul_of_one_le_of_one_le hC1 (le_max_left _ _))
        (mul_le_mul (le_max_right 1 ‖c‖) (le_max_right _ _)
          (circleMaxNorm_nonneg_uncond f 0 r) (zero_le_one.trans hC1))
    have hlog : Real.log (max 1 (circleMaxNorm (fun z ↦ c * f z) 0 r)) ≤
        Real.log (max 1 ‖c‖) + Real.log (max 1 (circleMaxNorm f 0 r)) := by
      calc Real.log (max 1 (circleMaxNorm (fun z ↦ c * f z) 0 r))
          ≤ Real.log (max 1 ‖c‖ * max 1 (circleMaxNorm f 0 r)) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
        _ = Real.log (max 1 ‖c‖) + Real.log (max 1 (circleMaxNorm f 0 r)) :=
            Real.log_mul (lt_of_lt_of_le zero_lt_one hC1).ne'
              (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    calc Real.log (max 1 (circleMaxNorm (fun z ↦ c * f z) 0 r)) / r
        ≤ (Real.log (max 1 ‖c‖) + Real.log (max 1 (circleMaxNorm f 0 r))) / r :=
          div_le_div_of_nonneg_right hlog hr_pos.le
      _ = Real.log (max 1 ‖c‖) / r + Real.log (max 1 (circleMaxNorm f 0 r)) / r := add_div _ _ _
      _ ≤ τ + ε := by linarith

/-- Multiplying by a nonzero complex constant preserves exponential type. -/
theorem exponentialType_const_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) :
    exponentialType (fun z ↦ c * f z) = exponentialType f := by
  refine le_antisymm (exponentialType_const_mul_le c f) ?_
  have hinv := exponentialType_const_mul_le c⁻¹ (fun z ↦ c * f z)
  rwa [exponentialType_congr fun z ↦ inv_mul_cancel_left₀ hc (f z)] at hinv

/-- Subadditivity of exponential type under addition of continuous functions. -/
theorem exponentialType_add_le {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    exponentialType (fun z ↦ f z + g z) ≤ max (exponentialType f) (exponentialType g) := by
  by_cases htop : max (exponentialType f) (exponentialType g) = ⊤
  · rw [htop]; exact le_top
  · let τ : ℝ := (max (exponentialType f) (exponentialType g)).toReal
    have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
    have hτ_eq : ENNReal.ofReal τ = max (exponentialType f) (exponentialType g) :=
      ENNReal.ofReal_toReal htop
    rw [← hτ_eq, exponentialType_le_iff_forall_exp_bound (hf.fun_add hg) hτ_nn]
    intro ε hε
    obtain ⟨C₁, hC₁, hf_bd⟩ :=
      (exponentialType_le_iff_forall_exp_bound hf hτ_nn).mp (hτ_eq.symm ▸ le_max_left _ _) ε hε
    obtain ⟨C₂, hC₂, hg_bd⟩ :=
      (exponentialType_le_iff_forall_exp_bound hg hτ_nn).mp (hτ_eq.symm ▸ le_max_right _ _) ε hε
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun z ↦ ?_⟩
    calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
      _ ≤ C₁ * Real.exp ((τ + ε) * ‖z‖) + C₂ * Real.exp ((τ + ε) * ‖z‖) :=
        add_le_add (hf_bd z) (hg_bd z)
      _ = (C₁ + C₂) * Real.exp ((τ + ε) * ‖z‖) := (add_mul C₁ C₂ _).symm

/-- Subadditivity of exponential type under subtraction of continuous functions. -/
theorem exponentialType_sub_le {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    exponentialType (fun z ↦ f z - g z) ≤ max (exponentialType f) (exponentialType g) := by
  rw [exponentialType_congr fun z ↦ sub_eq_add_neg (f z) (g z)]
  simpa only [exponentialType_neg] using exponentialType_add_le hf hg.fun_neg

/-- For continuous functions `f, g : ℂ → ℂ` with distinct exponential types, the exponential type
of `f + g` equals `max (exponentialType f) (exponentialType g)`. -/
theorem exponentialType_add_eq_max_of_ne {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hne : exponentialType f ≠ exponentialType g) :
    exponentialType (fun z ↦ f z + g z) = max (exponentialType f) (exponentialType g) := by
  refine le_antisymm (exponentialType_add_le hf hg) ?_
  rcases hne.lt_or_gt with hlt | hgt
  · have hsub := exponentialType_sub_le (hf.fun_add hg) hf
    rw [exponentialType_congr fun z ↦ add_sub_cancel_left (f z) (g z)] at hsub
    have hle : exponentialType g ≤ exponentialType (fun z ↦ f z + g z) :=
      (le_max_iff.mp hsub).resolve_right (not_le.mpr hlt)
    rwa [max_eq_right hlt.le]
  · have hsub := exponentialType_sub_le (hf.fun_add hg) hg
    rw [exponentialType_congr fun z ↦ add_sub_cancel_right (f z) (g z)] at hsub
    have hle : exponentialType f ≤ exponentialType (fun z ↦ f z + g z) :=
      (le_max_iff.mp hsub).resolve_right (not_le.mpr hgt)
    rwa [max_eq_left hgt.le]

/-- Subadditivity of exponential type for finite sums of continuous functions. -/
theorem exponentialType_sum_le {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, Continuous (F i)) :
    exponentialType (fun z ↦ ∑ i ∈ s, F i z) ≤ s.sup (fun i ↦ exponentialType (F i)) := by
  classical
  suffices Continuous (fun z ↦ ∑ i ∈ s, F i z) ∧
      exponentialType (fun z ↦ ∑ i ∈ s, F i z) ≤ s.sup (fun i ↦ exponentialType (F i)) from
    this.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, by simp⟩
  | insert i t hi ih =>
    have hFi : Continuous (F i) := hF i (Finset.mem_insert_self i t)
    obtain ⟨ht_cont, ht_le⟩ := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    refine ⟨(hFi.fun_add ht_cont).congr fun z ↦ (Finset.sum_insert (f := fun j ↦ F j z) hi).symm,
      ?_⟩
    rw [exponentialType_congr fun z ↦ Finset.sum_insert hi, Finset.sup_insert]
    exact (exponentialType_add_le hFi ht_cont).trans (sup_le_sup_left ht_le _)

private lemma exponentialType_comp_add_le (f : ℂ → ℂ) (hf : Continuous f) (a : ℂ) :
    exponentialType (fun z ↦ f (z + a)) ≤ exponentialType f := by
  by_cases htop : exponentialType f = ⊤
  · rw [htop]; exact le_top
  · let τ : ℝ := (exponentialType f).toReal
    have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
    have hτ_eq : ENNReal.ofReal τ = exponentialType f := ENNReal.ofReal_toReal htop
    have hf_cont : Continuous (fun z ↦ f (z + a)) := hf.comp (continuous_id.add continuous_const)
    rw [← hτ_eq, exponentialType_le_iff_forall_exp_bound hf_cont hτ_nn]
    intro ε hε
    obtain ⟨C, hC, hb⟩ := (exponentialType_le_iff_forall_exp_bound hf hτ_nn).mp hτ_eq.ge ε hε
    refine ⟨C * Real.exp ((τ + ε) * ‖a‖), mul_pos hC (Real.exp_pos _), fun z ↦ ?_⟩
    calc ‖f (z + a)‖ ≤ C * Real.exp ((τ + ε) * ‖z + a‖) := hb (z + a)
      _ ≤ C * Real.exp ((τ + ε) * (‖z‖ + ‖a‖)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_add_le z a) (by linarith))) hC.le
      _ = C * Real.exp ((τ + ε) * ‖a‖) * Real.exp ((τ + ε) * ‖z‖) := by
        rw [mul_add, Real.exp_add]; ring

/-- Translation invariance of exponential type for continuous functions. -/
theorem exponentialType_comp_add (f : ℂ → ℂ) (hf : Continuous f) (a : ℂ) :
    exponentialType (fun z ↦ f (z + a)) = exponentialType f := by
  refine le_antisymm (exponentialType_comp_add_le f hf a) ?_
  have hback := exponentialType_comp_add_le (fun z ↦ f (z + a))
    (hf.comp (continuous_id.add continuous_const)) (-a)
  rwa [exponentialType_congr fun z ↦ by rw [add_assoc, neg_add_cancel, add_zero]] at hback

private lemma exponentialType_comp_neg (f : ℂ → ℂ) :
    exponentialType (fun z ↦ f (-z)) = exponentialType f := by
  rw [exponentialType_def, exponentialType_def]
  refine Filter.limsup_congr (Eventually.of_forall fun r ↦ ?_)
  have hM : circleMaxNorm (fun z ↦ f (-z)) 0 r = circleMaxNorm f 0 r := by
    rw [circleMaxNorm_def, circleMaxNorm_def]
    congr 1
    ext x
    simp only [mem_image, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨-z, by simpa using hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨-z, by simpa using hz, by rw [neg_neg]⟩
  rw [hM]

/-- Reflection-translation invariance `z ↦ f (a - z)` of exponential type for continuous
functions. -/
theorem exponentialType_comp_sub (f : ℂ → ℂ) (hf : Continuous f) (a : ℂ) :
    exponentialType (fun z ↦ f (a - z)) = exponentialType f := by
  have heq : exponentialType (fun z ↦ f (a - z)) =
      exponentialType (fun z ↦ (fun w ↦ f (-w)) (z + (-a))) :=
    exponentialType_congr fun z ↦ by congr 1; ring
  rw [heq, exponentialType_comp_add (fun w ↦ f (-w)) (hf.comp continuous_neg) (-a),
    exponentialType_comp_neg]

/-- Differentiation does not increase the exponential type of an entire function. -/
theorem exponentialType_deriv_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    exponentialType (deriv f) ≤ exponentialType f := by
  by_cases htop : exponentialType f = ⊤
  · rw [htop]; exact le_top
  · let τ : ℝ := (exponentialType f).toReal
    have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
    have hτ_eq : ENNReal.ofReal τ = exponentialType f := ENNReal.ofReal_toReal htop
    rw [← hτ_eq, exponentialType_le_iff_forall_exp_bound hf.deriv.continuous hτ_nn]
    intro ε hε
    obtain ⟨C, hC, hb⟩ :=
      (exponentialType_le_iff_forall_exp_bound hf.continuous hτ_nn).mp hτ_eq.ge ε hε
    refine ⟨C * Real.exp (τ + ε), mul_pos hC (Real.exp_pos _), fun z ↦ ?_⟩
    have hCbd : ∀ w ∈ sphere z 1,
        ‖f w‖ ≤ C * Real.exp (τ + ε) * Real.exp ((τ + ε) * ‖z‖) := fun w hw ↦ by
      have hwz : ‖w - z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
      have hw_le : ‖w‖ ≤ 1 + ‖z‖ := by
        calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ = 1 + ‖z‖ := by rw [hwz]
      calc ‖f w‖ ≤ C * Real.exp ((τ + ε) * ‖w‖) := hb w
        _ ≤ C * Real.exp ((τ + ε) * (1 + ‖z‖)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_le (by linarith))) hC.le
        _ = C * Real.exp (τ + ε) * Real.exp ((τ + ε) * ‖z‖) := by
          rw [mul_add, mul_one, Real.exp_add, mul_assoc]
    simpa only [div_one] using
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hf.diffContOnCl hCbd

/-- Iterated differentiation does not increase the exponential type of an entire function. -/
theorem exponentialType_iteratedDeriv_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    exponentialType (iteratedDeriv n f) ≤ exponentialType f := by
  induction n with
  | zero => rw [exponentialType_congr fun z ↦ congrFun (iteratedDeriv_zero (f := f)) z]
  | succ n ih =>
    rw [exponentialType_congr fun z ↦ congrFun (iteratedDeriv_succ (f := f) (n := n)) z]
    exact (exponentialType_deriv_le (hf.iteratedDeriv n)).trans ih

/-! ### 4. Whittaker's Cauchy--Stirling formula for exponential type -/

private lemma tendsto_rpow_inv_nat_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp h0

private lemma tendsto_nat_rpow_inv_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    exact ht.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), div_eq_mul_inv]

private lemma factorial_div_pow_le_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n ! : ℝ) / ((n : ℝ) / Real.exp 1) ^ n ≤ Real.exp 1 * Real.sqrt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at hanti
  have hpos1 : (0 : ℝ) < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
  have hpos2 : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have hst : ((m + 1)! : ℝ) / (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) =
      Stirling.stirlingSeq (m + 1) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
    rw [Stirling.stirlingSeq]
    field_simp [hpos1.ne', hpos2.ne']
  rw [hst]
  calc Stirling.stirlingSeq (m + 1) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ))
      ≤ (Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hanti hpos1.le
    _ = Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_mul zero_le_two, div_mul_eq_mul_div, mul_div_assoc,
          mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma exists_pow_bound_of_limsup_rpow_lt {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {σ : ℝ}
    (h : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (a n ^ ((n : ℝ)⁻¹))) Filter.atTop <
      ENNReal.ofReal σ) :
    ∃ C > 0, ∀ n : ℕ, a n ≤ C * σ ^ n := by
  have hσ : 0 < σ := pos_of_lt_ofReal h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt h (by isBoundedDefault))
  let N : ℕ := max N₀ 1
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, a k / σ ^ k
  have hC_ge1 : 1 ≤ C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (s := Finset.range N) fun k _ ↦
      div_nonneg (ha k) (pow_nonneg hσ.le k)]
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hsum := Finset.single_le_sum (f := fun k ↦ a k / σ ^ k)
      (fun k _ ↦ div_nonneg (ha k) (pow_nonneg hσ.le k)) (Finset.mem_range.mpr hn)
    exact (div_le_iff₀ (pow_pos hσ n)).mp (by dsimp [C]; linarith)
  · push Not at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hn)
    have hlt_n := (ENNReal.ofReal_lt_ofReal_iff hσ).mp (hN₀ n ((le_max_left N₀ 1).trans hn))
    have hpow : a n ≤ σ ^ n := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (ha n) _) hlt_n.le n
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (ha n), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one] at h1
    calc a n = 1 * a n := (one_mul _).symm
      _ ≤ C * σ ^ n := mul_le_mul hC_ge1 hpow (ha n) hC_pos.le

private lemma limsup_iteratedDeriv_rpow_le_exponentialType {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (z₀ : ℂ) :
    Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (‖iteratedDeriv n f z₀‖ ^ ((n : ℝ)⁻¹))) Filter.atTop ≤
      exponentialType f := by
  by_cases htop : exponentialType f = ⊤
  · rw [htop]; exact le_top
  · let τ : ℝ := (exponentialType f).toReal
    have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
    have hτ_eq : ENNReal.ofReal τ = exponentialType f := ENNReal.ofReal_toReal htop
    rw [← hτ_eq]
    refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
    let s : ℝ := τ + ε / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hlt : exponentialType f < ENNReal.ofReal s := by
      rw [← hτ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [s]; linarith)
    obtain ⟨C, hC, hb⟩ := exists_exp_bound_of_exponentialType_lt hf.continuous hlt
    let C₀ : ℝ := C * Real.exp (s * ‖z₀‖) * Real.exp 1
    have hC₀_pos : 0 < C₀ := mul_pos (mul_pos hC (Real.exp_pos _)) (Real.exp_pos _)
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((n : ℝ)⁻¹)) ^ ((1 : ℝ) / 2)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const (1 : ℝ) ((1 : ℝ) / 2) (Or.inl one_ne_zero)).tendsto.comp
            tendsto_nat_rpow_inv_one
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n),
        ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm]
    have hprod_tend :
        Tendsto (fun n : ℕ ↦ C₀ ^ ((n : ℝ)⁻¹) * (Real.sqrt n) ^ ((n : ℝ)⁻¹) * s)
          atTop (𝓝 s) := by
      simpa only [one_mul] using
        (((tendsto_rpow_inv_nat_one hC₀_pos).mul hsqrt_tend).mul_const s)
    have hev_le : ∀ᶠ n : ℕ in atTop,
        C₀ ^ ((n : ℝ)⁻¹) * (Real.sqrt n) ^ ((n : ℝ)⁻¹) * s ≤ τ + ε :=
      (hprod_tend.eventually (gt_mem_nhds (show s < τ + ε by dsimp [s]; linarith))).mono
        fun _ h ↦ h.le
    refine limsup_ofReal_le_of_eventually_le ?_
    filter_upwards [hev_le, eventually_ge_atTop 1] with n hne hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let R : ℝ := (n : ℝ) / s
    have hR_pos : 0 < R := div_pos hn_pos hs_pos
    have hball : ∀ w ∈ sphere z₀ R, ‖f w‖ ≤ C * Real.exp (s * ‖z₀‖) * Real.exp n := fun w hw ↦ by
      have hwz : ‖w - z₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hw
      have hw_le : ‖w‖ ≤ R + ‖z₀‖ := by
        calc ‖w‖ = ‖(w - z₀) + z₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ = R + ‖z₀‖ := by rw [hwz]
      calc ‖f w‖ ≤ C * Real.exp (s * ‖w‖) := hb w
        _ ≤ C * Real.exp (s * (R + ‖z₀‖)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_le hs_pos.le)) hC.le
        _ = C * Real.exp (s * ‖z₀‖) * Real.exp n := by
          rw [mul_add, Real.exp_add, show s * R = n from mul_div_cancel₀ _ hs_pos.ne']
          ring
    have hcauchy :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hf.diffContOnCl hball
    have hderiv_le : ‖iteratedDeriv n f z₀‖ ≤ C₀ * Real.sqrt n * s ^ n := by
      have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_natCast_mul, mul_one]
      have hstep : (n ! : ℝ) * (C * Real.exp (s * ‖z₀‖) * Real.exp n) / R ^ n =
          C * Real.exp (s * ‖z₀‖) * ((n ! : ℝ) / ((n : ℝ) / Real.exp 1) ^ n) * s ^ n := by
        rw [hexp_n]
        dsimp [R]
        rw [div_pow, div_pow]
        field_simp [hs_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne']
      calc ‖iteratedDeriv n f z₀‖
          ≤ (n ! : ℝ) * (C * Real.exp (s * ‖z₀‖) * Real.exp n) / R ^ n := hcauchy
        _ = C * Real.exp (s * ‖z₀‖) * ((n ! : ℝ) / ((n : ℝ) / Real.exp 1) ^ n) * s ^ n := hstep
        _ ≤ C * Real.exp (s * ‖z₀‖) * (Real.exp 1 * Real.sqrt n) * s ^ n := by
          gcongr; exact factorial_div_pow_le_stirling n hn1
        _ = C₀ * Real.sqrt n * s ^ n := by dsimp [C₀]; ring
    have hrpow_le : ‖iteratedDeriv n f z₀‖ ^ ((n : ℝ)⁻¹) ≤
        C₀ ^ ((n : ℝ)⁻¹) * (Real.sqrt n) ^ ((n : ℝ)⁻¹) * s := by
      calc ‖iteratedDeriv n f z₀‖ ^ ((n : ℝ)⁻¹)
          ≤ (C₀ * Real.sqrt n * s ^ n) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (norm_nonneg _) hderiv_le (inv_nonneg.mpr hn_pos.le)
        _ = (C₀ * Real.sqrt n) ^ ((n : ℝ)⁻¹) * (s ^ n) ^ ((n : ℝ)⁻¹) :=
            Real.mul_rpow (mul_nonneg hC₀_pos.le (Real.sqrt_nonneg _)) (pow_nonneg hs_pos.le n)
        _ = C₀ ^ ((n : ℝ)⁻¹) * (Real.sqrt n) ^ ((n : ℝ)⁻¹) * s := by
            rw [Real.mul_rpow hC₀_pos.le (Real.sqrt_nonneg _), ← Real.rpow_natCast,
              ← Real.rpow_mul hs_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    exact hrpow_le.trans hne

private lemma exponentialType_le_limsup_iteratedDeriv_rpow {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (z₀ : ℂ) :
    exponentialType f ≤
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal (‖iteratedDeriv n f z₀‖ ^ ((n : ℝ)⁻¹))) Filter.atTop := by
  let L : ℝ≥0∞ := Filter.limsup
    (fun n : ℕ ↦ ENNReal.ofReal (‖iteratedDeriv n f z₀‖ ^ ((n : ℝ)⁻¹))) Filter.atTop
  change exponentialType f ≤ L
  by_cases htop : L = ⊤
  · rw [htop]; exact le_top
  · let τ : ℝ := L.toReal
    have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
    have hτ_eq : ENNReal.ofReal τ = L := ENNReal.ofReal_toReal htop
    rw [← hτ_eq, exponentialType_le_iff_forall_exp_bound hf.continuous hτ_nn]
    intro ε hε
    let s : ℝ := τ + ε
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hlt : L < ENNReal.ofReal s := by
      rw [← hτ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [s]; linarith)
    obtain ⟨C, hC_pos, hcoeff⟩ :=
      exists_pow_bound_of_limsup_rpow_lt (fun n ↦ norm_nonneg (iteratedDeriv n f z₀)) hlt
    refine ⟨C * Real.exp (s * ‖z₀‖), mul_pos hC_pos (Real.exp_pos _), fun z ↦ ?_⟩
    have htaylor := Complex.hasSum_taylorSeries_of_entire hf z₀ z
    have hexp_hasSum : HasSum (fun n : ℕ ↦ C * ((s * ‖z - z₀‖) ^ n / (n ! : ℝ)))
        (C * Real.exp (s * ‖z - z₀‖)) := by
      have h0 : HasSum (fun n : ℕ ↦ (s * ‖z - z₀‖) ^ n / (n ! : ℝ))
          (Real.exp (s * ‖z - z₀‖)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (s * ‖z - z₀‖)
      exact h0.mul_left C
    have hterm_le : ∀ n : ℕ,
        ‖(n ! : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n f z₀‖ ≤
          C * ((s * ‖z - z₀‖) ^ n / (n ! : ℝ)) := fun n ↦ by
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
      calc (n ! : ℝ)⁻¹ * (‖z - z₀‖ ^ n * ‖iteratedDeriv n f z₀‖)
          ≤ (n ! : ℝ)⁻¹ * (‖z - z₀‖ ^ n * (C * s ^ n)) := by gcongr; exact hcoeff n
        _ = C * ((s * ‖z - z₀‖) ^ n / (n ! : ℝ)) := by rw [mul_pow, div_eq_inv_mul]; ring
    have hnorm_le : ‖f z‖ ≤ C * Real.exp (s * ‖z - z₀‖) := by
      have hnorm_sum : Summable
          (fun n : ℕ ↦ ‖(n ! : ℂ)⁻¹ • (z - z₀) ^ n • iteratedDeriv n f z₀‖) :=
        hexp_hasSum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      rw [← htaylor.tsum_eq]
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans
        ((hnorm_sum.tsum_le_tsum hterm_le hexp_hasSum.summable).trans hexp_hasSum.tsum_eq.le)
    calc ‖f z‖ ≤ C * Real.exp (s * ‖z - z₀‖) := hnorm_le
      _ ≤ C * Real.exp (s * (‖z‖ + ‖z₀‖)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_sub_le z z₀) hs_pos.le)) hC_pos.le
      _ = C * Real.exp (s * ‖z₀‖) * Real.exp ((τ + ε) * ‖z‖) := by
        dsimp [s]; rw [mul_add, Real.exp_add]; ring

/-- **Whittaker's Cauchy--Stirling formula**: for any entire function `f : ℂ → ℂ` and any center
`z₀ : ℂ`, `limsup_{n → ∞} ‖iteratedDeriv n f z₀‖ ^ (1 / n) = exponentialType f`. -/
theorem limsup_iteratedDeriv_rpow_eq_exponentialType {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (z₀ : ℂ) :
    Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (‖iteratedDeriv n f z₀‖ ^ ((n : ℝ)⁻¹))) Filter.atTop =
      exponentialType f :=
  le_antisymm (limsup_iteratedDeriv_rpow_le_exponentialType hf z₀)
    (exponentialType_le_limsup_iteratedDeriv_rpow hf z₀)

/-- Derivative growth bound for entire functions of exponential type strictly less than `σ`:
if `exponentialType f < ENNReal.ofReal σ`, then at every center `z₀ : ℂ` there exists `C > 0`
such that `‖iteratedDeriv n f z₀‖ ≤ C * σ ^ n` for all `n : ℕ`. -/
theorem exists_iteratedDeriv_bound_of_exponentialType_lt {f : ℂ → ℂ} {σ : ℝ}
    (hf : Differentiable ℂ f) (h : exponentialType f < ENNReal.ofReal σ) (z₀ : ℂ) :
    ∃ C > 0, ∀ n : ℕ, ‖iteratedDeriv n f z₀‖ ≤ C * σ ^ n := by
  rw [← limsup_iteratedDeriv_rpow_eq_exponentialType hf z₀] at h
  exact exists_pow_bound_of_limsup_rpow_lt (fun n ↦ norm_nonneg (iteratedDeriv n f z₀)) h

/-! ### 5. Concrete examples and sharpness witnesses -/

private lemma circleMaxNorm_cexp_mul (ζ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    circleMaxNorm (fun z ↦ Complex.exp (ζ * z)) 0 r = Real.exp (‖ζ‖ * r) := by
  have hcont : ContinuousOn (fun z ↦ Complex.exp (ζ * z)) (sphere 0 r) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine le_antisymm ((circleMaxNorm_le_iff hr hcont).mpr fun z hz ↦ ?_) ?_
  · rw [mem_sphere_zero_iff_norm] at hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (ζ * z)).trans (by rw [norm_mul, hz]))
  · by_cases hζ : ζ = 0
    · subst hζ
      have hz : (r : ℂ) ∈ sphere (0 : ℂ) r := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      simpa using norm_le_circleMaxNorm hcont hz
    · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      let z : ℂ := ((r / ‖ζ‖ : ℝ) : ℂ) * starRingEnd ℂ ζ
      have hz : z ∈ sphere (0 : ℂ) r := by
        rw [mem_sphere_zero_iff_norm]
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr hζ_pos.le), Complex.norm_conj,
          div_mul_cancel₀ r hζ_pos.ne']
      have hmul : ζ * z = ((‖ζ‖ * r : ℝ) : ℂ) := by
        dsimp [z]
        rw [mul_left_comm, Complex.mul_conj', Complex.ofReal_mul]
        push_cast
        field_simp [hζ_pos.ne']
      have hnorm : ‖Complex.exp (ζ * z)‖ = Real.exp (‖ζ‖ * r) := by
        rw [hmul, Complex.norm_exp, Complex.ofReal_re]
      exact hnorm ▸ norm_le_circleMaxNorm hcont hz

/-- The exponential function `z ↦ Complex.exp (ζ * z)` has exponential type `‖ζ‖`. -/
theorem exponentialType_cexp_mul (ζ : ℂ) :
    exponentialType (fun z ↦ Complex.exp (ζ * z)) = ENNReal.ofReal ‖ζ‖ := by
  rw [exponentialType_def]
  have ht : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal
        (Real.log (max 1 (circleMaxNorm (fun z ↦ Complex.exp (ζ * z)) 0 r)) / r))
      atTop (𝓝 (ENNReal.ofReal ‖ζ‖)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [circleMaxNorm_cexp_mul ζ hr.le,
      max_eq_right (Real.one_le_exp (mul_nonneg (norm_nonneg ζ) hr.le)),
      Real.log_exp, mul_div_cancel_right₀ ‖ζ‖ hr.ne']
  exact ht.limsup_eq

/-- For `ζ ≠ 0`, `z ↦ Complex.exp (ζ * z)` has numerical growth order `1`. -/
theorem entireOrder_cexp_mul {ζ : ℂ} (hζ : ζ ≠ 0) :
    entireOrder (fun z ↦ Complex.exp (ζ * z)) = 1 := by
  rw [entireOrder_def, ← ENNReal.ofReal_one]
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have ht_real : Tendsto (fun r : ℝ ↦ Real.log ‖ζ‖ / Real.log r + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add_const 1
  have ht : Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal
        (Real.log (max 1 (Real.log (max 1 (circleMaxNorm (fun z ↦ Complex.exp (ζ * z)) 0 r)))) /
          Real.log r))
      atTop (𝓝 (ENNReal.ofReal 1)) := by
    refine (ENNReal.tendsto_ofReal ht_real).congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 ‖ζ‖⁻¹)] with r hr
    have hr1 : 1 < r := (le_max_left 1 ‖ζ‖⁻¹).trans_lt hr
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    have h1 : 1 ≤ ‖ζ‖ * r := by
      calc (1 : ℝ) = ‖ζ‖ * ‖ζ‖⁻¹ := (mul_inv_cancel₀ hζ_pos.ne').symm
        _ ≤ ‖ζ‖ * r := mul_le_mul_of_nonneg_left ((le_max_right 1 ‖ζ‖⁻¹).trans_lt hr).le hζ_pos.le
    rw [circleMaxNorm_cexp_mul ζ hr_pos.le,
      max_eq_right (Real.one_le_exp (mul_nonneg hζ_pos.le hr_pos.le)),
      Real.log_exp, max_eq_right h1, Real.log_mul hζ_pos.ne' hr_pos.ne',
      add_div, div_self hlogr_pos.ne']
  exact ht.limsup_eq

/-- The sine function `z ↦ Complex.sin (α * z)` has exponential type `‖α‖`. -/
theorem exponentialType_sin_mul (α : ℂ) :
    exponentialType (fun z ↦ Complex.sin (α * z)) = ENNReal.ofReal ‖α‖ := by
  refine le_antisymm ?_ ?_
  · have hsin_eq : ∀ z : ℂ, Complex.sin (α * z) =
        ((2 * I)⁻¹ * Complex.exp ((α * I) * z)) - ((2 * I)⁻¹ * Complex.exp ((-(α * I)) * z)) :=
      fun z ↦ by
        rw [Complex.sin]
        have h1 : α * z * I = (α * I) * z := by ring
        have h2 : -(α * z) * I = (-(α * I)) * z := by ring
        rw [h1, h2]
        field_simp [Complex.I_ne_zero]
        ring_nf
        rw [Complex.I_sq]
        ring
    rw [exponentialType_congr hsin_eq]
    have hc1 : Continuous (fun z : ℂ ↦ (2 * I)⁻¹ * Complex.exp ((α * I) * z)) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun z : ℂ ↦ (2 * I)⁻¹ * Complex.exp ((-(α * I)) * z)) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
    calc exponentialType
          (fun z ↦ (2 * I)⁻¹ * Complex.exp ((α * I) * z) -
            (2 * I)⁻¹ * Complex.exp ((-(α * I)) * z))
        ≤ max (exponentialType (fun z ↦ (2 * I)⁻¹ * Complex.exp ((α * I) * z)))
            (exponentialType (fun z ↦ (2 * I)⁻¹ * Complex.exp ((-(α * I)) * z))) :=
          exponentialType_sub_le hc1 hc2
      _ ≤ max (exponentialType (fun z ↦ Complex.exp ((α * I) * z)))
            (exponentialType (fun z ↦ Complex.exp ((-(α * I)) * z))) :=
          max_le_max (exponentialType_const_mul_le _ _) (exponentialType_const_mul_le _ _)
      _ = ENNReal.ofReal ‖α‖ := by
          rw [exponentialType_cexp_mul, exponentialType_cexp_mul, norm_neg, norm_mul,
            Complex.norm_I, mul_one, max_self]
  · by_cases hα : α = 0
    · subst hα; simp
    · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hcont : Continuous (fun z : ℂ ↦ Complex.sin (α * z)) :=
        Complex.continuous_sin.comp (continuous_const.mul continuous_id)
      have hlow_tend : Tendsto (fun r : ℝ ↦ Real.log (1 / 4 : ℝ) / r + ‖α‖) atTop (𝓝 ‖α‖) := by
        simpa only [id_eq, zero_add] using (tendsto_const_nhds.div_atTop tendsto_id).add_const ‖α‖
      have hlim_low :
          Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.log (1 / 4 : ℝ) / r + ‖α‖)) atTop =
            ENNReal.ofReal ‖α‖ :=
        (ENNReal.tendsto_ofReal hlow_tend).limsup_eq
      rw [← hlim_low, exponentialType_def]
      refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [eventually_gt_atTop (max 0 ‖α‖⁻¹)] with r hr
      have hr_pos : 0 < r := (le_max_left 0 ‖α‖⁻¹).trans_lt hr
      have h1 : 1 ≤ ‖α‖ * r := by
        calc (1 : ℝ) = ‖α‖ * ‖α‖⁻¹ := (mul_inv_cancel₀ hα_pos.ne').symm
          _ ≤ ‖α‖ * r := mul_le_mul_of_nonneg_left ((le_max_right 0 ‖α‖⁻¹).trans_lt hr).le hα_pos.le
      let z : ℂ := (-I) * (((r / ‖α‖ : ℝ) : ℂ) * starRingEnd ℂ α)
      have hz : z ∈ sphere (0 : ℂ) r := by
        rw [mem_sphere_zero_iff_norm]
        dsimp [z]
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_pos.le hα_pos.le), Complex.norm_conj,
          div_mul_cancel₀ r hα_pos.ne']
      have hαz : α * z = -(((‖α‖ * r : ℝ) : ℂ) * I) := by
        dsimp [z]
        have hcore : α * (((r / ‖α‖ : ℝ) : ℂ) * starRingEnd ℂ α) = ((‖α‖ * r : ℝ) : ℂ) := by
          rw [mul_left_comm, Complex.mul_conj', Complex.ofReal_mul]
          push_cast
          field_simp [hα_pos.ne']
        calc α * ((-I) * (((r / ‖α‖ : ℝ) : ℂ) * starRingEnd ℂ α))
            = -(α * (((r / ‖α‖ : ℝ) : ℂ) * starRingEnd ℂ α) * I) := by ring
          _ = -(((‖α‖ * r : ℝ) : ℂ) * I) := by rw [hcore]
      have hsinh_nn : 0 ≤ Real.sinh (‖α‖ * r) := by
        rw [Real.sinh_eq]
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) zero_le_two
      have hsin_norm : ‖Complex.sin (α * z)‖ = Real.sinh (‖α‖ * r) := by
        rw [hαz, Complex.sin_neg, norm_neg, Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one,
          ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsinh_nn]
      have hsinh_ge : (1 / 4 : ℝ) * Real.exp (‖α‖ * r) ≤ Real.sinh (‖α‖ * r) := by
        rw [Real.sinh_eq]
        have hexp2 : 2 ≤ Real.exp (2 * (‖α‖ * r)) := by
          linarith [Real.add_one_le_exp (2 * (‖α‖ * r))]
        have hneg_le : Real.exp (-(‖α‖ * r)) ≤ (1 / 2 : ℝ) * Real.exp (‖α‖ * r) := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          have hmul : Real.exp (‖α‖ * r) * Real.exp (‖α‖ * r) = Real.exp (2 * (‖α‖ * r)) := by
            rw [← Real.exp_add, two_mul]
          linarith
        linarith
      have hM_ge : (1 / 4 : ℝ) * Real.exp (‖α‖ * r) ≤
          max 1 (circleMaxNorm (fun w ↦ Complex.sin (α * w)) 0 r) :=
        hsinh_ge.trans
          ((hsin_norm ▸ norm_le_circleMaxNorm hcont.continuousOn hz).trans (le_max_right _ _))
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_ge : Real.log (1 / 4 : ℝ) + ‖α‖ * r ≤
          Real.log (max 1 (circleMaxNorm (fun w ↦ Complex.sin (α * w)) 0 r)) := by
        calc Real.log (1 / 4 : ℝ) + ‖α‖ * r
            = Real.log ((1 / 4 : ℝ) * Real.exp (‖α‖ * r)) := by
              rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ Real.log (max 1 (circleMaxNorm (fun w ↦ Complex.sin (α * w)) 0 r)) :=
              Real.log_le_log (by positivity) hM_ge
      calc Real.log (1 / 4 : ℝ) / r + ‖α‖
          = (Real.log (1 / 4 : ℝ) + ‖α‖ * r) / r := by
            rw [add_div, mul_div_cancel_right₀ ‖α‖ hr_pos.ne']
        _ ≤ Real.log (max 1 (circleMaxNorm (fun w ↦ Complex.sin (α * w)) 0 r)) / r :=
            div_le_div_of_nonneg_right hlog_ge hr_pos.le

/-- The sine function `z ↦ Complex.sin (k * π * z)` (`k : ℕ`) has exponential type `k * π`. -/
theorem exponentialType_sin_pi_mul_nat (k : ℕ) :
    exponentialType (fun z ↦ Complex.sin ((k : ℂ) * Real.pi * z)) =
      ENNReal.ofReal (k * Real.pi) := by
  have h := exponentialType_sin_mul ((k : ℂ) * (Real.pi : ℂ))
  have hnorm : ‖(k : ℂ) * (Real.pi : ℂ)‖ = (k : ℝ) * Real.pi := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le]
  rwa [hnorm] at h

private lemma circleMaxNorm_cexp_sq {r : ℝ} (hr : 0 ≤ r) :
    circleMaxNorm (fun z ↦ Complex.exp (z ^ 2)) 0 r = Real.exp (r ^ 2) := by
  have hcont : ContinuousOn (fun z ↦ Complex.exp (z ^ 2)) (sphere 0 r) :=
    (Complex.continuous_exp.comp (continuous_id.pow 2)).continuousOn
  refine le_antisymm ((circleMaxNorm_le_iff hr hcont).mpr fun z hz ↦ ?_) ?_
  · rw [mem_sphere_zero_iff_norm] at hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (z ^ 2)).trans (by rw [norm_pow, hz]))
  · have hz : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    have hnorm : ‖Complex.exp ((r : ℂ) ^ 2)‖ = Real.exp (r ^ 2) := by
      rw [Complex.norm_exp, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hnorm ▸ norm_le_circleMaxNorm hcont hz

/-- The function `z ↦ Complex.exp (z ^ 2)` has infinite exponential type. -/
theorem exponentialType_cexp_sq : exponentialType (fun z ↦ Complex.exp (z ^ 2)) = ⊤ := by
  rw [exponentialType_def]
  have ht : Tendsto
      (fun r : ℝ ↦
        ENNReal.ofReal (Real.log (max 1 (circleMaxNorm (fun z ↦ Complex.exp (z ^ 2)) 0 r)) / r))
      atTop (𝓝 ⊤) := by
    refine ENNReal.tendsto_ofReal_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [circleMaxNorm_cexp_sq hr.le, max_eq_right (Real.one_le_exp (sq_nonneg r)),
      Real.log_exp, sq, mul_div_cancel_right₀ r hr.ne']
  exact ht.limsup_eq

/-- The function `z ↦ Complex.exp (z ^ 2)` has numerical growth order `2`. -/
theorem entireOrder_cexp_sq : entireOrder (fun z ↦ Complex.exp (z ^ 2)) = 2 := by
  rw [entireOrder_def]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2]
  have ht : Tendsto
      (fun r : ℝ ↦
        ENNReal.ofReal
          (Real.log (max 1 (Real.log (max 1 (circleMaxNorm (fun z ↦ Complex.exp (z ^ 2)) 0 r)))) /
            Real.log r))
      atTop (𝓝 (ENNReal.ofReal 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    have hsq1 : 1 ≤ r ^ 2 := one_le_pow₀ hr1.le
    rw [circleMaxNorm_cexp_sq hr_pos.le, max_eq_right (Real.one_le_exp (sq_nonneg r)),
      Real.log_exp, max_eq_right hsq1, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ (2 : ℝ) hlogr_pos.ne']
  exact ht.limsup_eq

end PaperLib.Complex
