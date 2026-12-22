module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Moving-Boundary Brownian First-Passage Laws and Exterior Fortet Identity

This module develops the one-dimensional Brownian heat kernel bridge, moving-boundary first-passage
times and hitting laws, and strong Markov disintegration along continuous moving boundaries
yielding the exterior Fortet integral identity (see
`PaperLib.Probability.BrownianMotion.MovingBoundary.KilledDensity`, `Uniqueness`, and
`BoundaryFlux` for `movingBoundaryKilledDensity`, its heat PDE, and uniqueness):

1. **One-dimensional Brownian heat kernel**:
   `ProbabilityTheory.brownianHeatKernel t x := TauCeti.heatKernel (t / 2) x`, with closed form on
   `t > 0`, positivity, symmetry, Gaussian density identification `gaussianPDFReal 0 t x`, unit
   mass, uniform off-diagonal bounds, and the 1D heat equation
   `∂_t G(t, x) = (1 / 2) ∂_{xx} G(t, x)`.
2. **Moving-boundary first-passage time and hitting law**:
   `ProbabilityTheory.movingBoundaryPassageTime x₀ F W ω` and its finite-part hitting measure
   `ProbabilityTheory.movingBoundaryPassageLaw x₀ F W P`, stopping-time and Borel measurability,
   strict positivity when `x₀ < F 0`, pathwise hitting characterization on `{τ < ⊤}`, and
   intermediate-value crossing bound.
3. **Strong Markov disintegration and exterior Fortet identity**:
   using upward dyadic stopping approximation, bounded continuous test functions vanishing at `F t`
   disintegrate cleanly against `movingBoundaryPassageLaw`, yielding the exterior Fortet identity
   `brownianHeatKernel t (x - x₀) = ∫ s in Ioo 0 t, brownianHeatKernel (t - s) (x - F s) ∂σ`
   for all `t > 0` and `x > F t`.

## Main declarations

* `ProbabilityTheory.brownianHeatKernel`, `ProbabilityTheory.brownianHeatKernel_def`,
  `ProbabilityTheory.brownianHeatKernel_eq_of_pos`, `ProbabilityTheory.brownianHeatKernel_pos`,
  `ProbabilityTheory.brownianHeatKernel_nonneg`, `ProbabilityTheory.brownianHeatKernel_neg`,
  `ProbabilityTheory.brownianHeatKernel_le_of_pos`,
  `ProbabilityTheory.brownianHeatKernel_bound_of_ge`,
  `ProbabilityTheory.integral_brownianHeatKernel`,
  `ProbabilityTheory.brownianHeatKernel_eq_gaussianPDFReal`,
  `ProbabilityTheory.hasDerivAt_brownianHeatKernel_time`,
  `ProbabilityTheory.hasDerivAt_brownianHeatKernel_space`,
  `ProbabilityTheory.brownianHeatKernel_heat_eq`.
* `ProbabilityTheory.movingBoundaryPassageTime`,
  `ProbabilityTheory.movingBoundaryPassageTime_def`,
  `ProbabilityTheory.isStoppingTime_movingBoundaryPassageTime`,
  `ProbabilityTheory.measurable_movingBoundaryPassageTime`,
  `ProbabilityTheory.movingBoundaryPassageTime_pos_of_lt`,
  `ProbabilityTheory.movingBoundaryPassageTime_spec_of_lt_top`,
  `ProbabilityTheory.movingBoundaryPassageTime_lt_of_gt`,
  `ProbabilityTheory.movingBoundaryPassageLaw`,
  `ProbabilityTheory.movingBoundaryPassageLaw_def`,
  `ProbabilityTheory.isFiniteMeasure_movingBoundaryPassageLaw`,
  `ProbabilityTheory.movingBoundaryPassageLaw_apply`,
  `ProbabilityTheory.movingBoundaryPassageLaw_Iic_zero`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.setIntegral_movingBoundaryPassageTime_lt`,
  `IsFilteredPreBrownianReal.brownianHeatKernel_eq_integral_movingBoundaryPassageLaw`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. One-Dimensional Brownian Heat Kernel -/

section BrownianHeatKernel

/-- **One-dimensional Brownian heat kernel** `G(t, x) = (2πt)^(-1/2) exp(-x^2 / (2t))` for `t > 0`,
defined as the canonical half-time rescaling `TauCeti.heatKernel (t / 2) x` solving
`∂_t G = (1 / 2) ∂_{xx} G`. -/
def brownianHeatKernel (t x : ℝ) : ℝ := TauCeti.heatKernel (t / 2) x

/-- Definitional expansion of `brownianHeatKernel` in terms of `TauCeti.heatKernel`. -/
theorem brownianHeatKernel_def (t x : ℝ) :
    brownianHeatKernel t x = TauCeti.heatKernel (t / 2) x := rfl

/-- Closed-form expression of `brownianHeatKernel t x` for `0 < t`:
`(Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t))`. -/
theorem brownianHeatKernel_eq_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    brownianHeatKernel t x = (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t)) := by
  rw [brownianHeatKernel_def, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one]
  have h1 : 4 * Real.pi * (t / 2) = 2 * Real.pi * t := by ring
  have h2 : -(‖x‖ ^ 2) / (4 * (t / 2)) = -x ^ 2 / (2 * t) := by
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, h2, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

/-- For `t ≤ 0`, the totalized `brownianHeatKernel t x` evaluates to `0`. -/
theorem brownianHeatKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    brownianHeatKernel t x = 0 := by
  rw [brownianHeatKernel_def, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one]
  have hbase : 4 * Real.pi * (t / 2) ≤ 0 := by nlinarith [Real.pi_pos]
  rcases hbase.eq_or_lt with h0 | hneg
  · rw [h0, Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_def_of_neg hneg]
    have hcos : Real.cos (-(1 : ℝ) / 2 * Real.pi) = 0 := by
      rw [show -(1 : ℝ) / 2 * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    simp [hcos]

/-- Strict positivity of `brownianHeatKernel t x` for `0 < t`. -/
theorem brownianHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < brownianHeatKernel t x :=
  TauCeti.heatKernel_pos (half_pos ht) x

/-- Nonnegativity of `brownianHeatKernel t x` for all `t, x : ℝ`. -/
theorem brownianHeatKernel_nonneg (t x : ℝ) : 0 ≤ brownianHeatKernel t x := by
  by_cases ht : 0 < t
  · exact (brownianHeatKernel_pos ht x).le
  · rw [brownianHeatKernel_of_nonpos (not_lt.mp ht) x]

/-- Pointwise upper bound `brownianHeatKernel t x ≤ (Real.sqrt (2 * Real.pi * t))⁻¹` for `0 < t`. -/
theorem brownianHeatKernel_le_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    brownianHeatKernel t x ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by
  rw [brownianHeatKernel_eq_of_pos ht x]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by positivity)))

/-- Uniform bound on `brownianHeatKernel r z` when `|z| ≥ δ > 0`, independent of `r > 0`. -/
theorem brownianHeatKernel_bound_of_ge {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {z : ℝ}
    (hz : δ ≤ |z|) :
    brownianHeatKernel r z ≤ max ((Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹) (2 / δ) := by
  rw [brownianHeatKernel_eq_of_pos hr z]
  by_cases hle : δ ^ 2 ≤ r
  · refine le_trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z))
        (by positivity)))) (le_max_of_le_left ?_)
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  · have hr_lt : r < δ ^ 2 := lt_of_not_ge hle
    have hexp_le : Real.exp (-z ^ 2 / (2 * r)) ≤ 2 * r / δ ^ 2 := by
      have harg : δ ^ 2 / (2 * r) ≤ z ^ 2 / (2 * r) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_abs z]) (by positivity)
      have h1 : δ ^ 2 / (2 * r) ≤ Real.exp (z ^ 2 / (2 * r)) :=
        (by linarith [Real.add_one_le_exp (z ^ 2 / (2 * r))] :
          z ^ 2 / (2 * r) ≤ Real.exp (z ^ 2 / (2 * r))).trans' harg
      rw [show -z ^ 2 / (2 * r) = -(z ^ 2 / (2 * r)) by ring, Real.exp_neg, inv_le_comm₀
        (Real.exp_pos _) (by positivity)]
      simpa [inv_div] using h1
    have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    calc (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-z ^ 2 / (2 * r))
        ≤ (Real.sqrt r)⁻¹ * (2 * r / δ ^ 2) := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          rw [Real.sqrt_mul (by positivity), mul_inv]
          exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hpi)
      _ = 2 * Real.sqrt r / δ ^ 2 := by
          have hr2 : (Real.sqrt r)⁻¹ * r = Real.sqrt r := by
            conv_lhs => rhs; rw [← Real.sq_sqrt hr.le]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne', one_mul]
          rw [show (Real.sqrt r)⁻¹ * (2 * r / δ ^ 2) = 2 * ((Real.sqrt r)⁻¹ * r) / δ ^ 2 by ring,
            hr2]
      _ ≤ 2 * δ / δ ^ 2 := by
          gcongr; exact (Real.sqrt_lt' hδ).mpr hr_lt |>.le
      _ = 2 / δ := by field_simp [hδ.ne']
    exact le_max_right _ _

/-- Spatial evenness of `brownianHeatKernel`. -/
@[simp]
theorem brownianHeatKernel_neg (t x : ℝ) :
    brownianHeatKernel t (-x) = brownianHeatKernel t x :=
  TauCeti.heatKernel_neg (t / 2) x

/-- Smoothness of `brownianHeatKernel t` in the spatial variable for every `t`. -/
theorem contDiff_brownianHeatKernel (t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (brownianHeatKernel t) :=
  TauCeti.contDiff_heatKernel (t / 2)

/-- Joint continuity of `brownianHeatKernel` on `{p : ℝ × ℝ | 0 < p.1}`. -/
theorem continuousOn_brownianHeatKernel :
    ContinuousOn (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) {p : ℝ × ℝ | 0 < p.1} := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * p.1)))
      {p : ℝ × ℝ | 0 < p.1} := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_
      exact (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hp)).ne'
    · refine ContinuousOn.rexp (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_)
      exact (mul_pos two_pos hp).ne'
  exact hcont.congr fun p hp ↦ brownianHeatKernel_eq_of_pos hp p.2

/-- Joint Borel measurability of `brownianHeatKernel`. -/
@[fun_prop]
theorem measurable_uncurry_brownianHeatKernel :
    Measurable (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) := by
  simp_rw [brownianHeatKernel_def, TauCeti.heatKernel_apply]
  fun_prop

/-- Unit spatial integral `∫ x : ℝ, brownianHeatKernel t x = 1` for `0 < t`. -/
@[simp]
theorem integral_brownianHeatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, brownianHeatKernel t x = 1 :=
  TauCeti.integral_heatKernel (half_pos ht)

/-- Integrability of `brownianHeatKernel t` on `ℝ` for `0 < t`. -/
theorem integrable_brownianHeatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (brownianHeatKernel t) :=
  TauCeti.integrable_heatKernel (half_pos ht)

/-- Identification with Mathlib's centered Gaussian PDF `gaussianPDFReal 0 t x` for `t : ℝ≥0`
with `0 < t`. -/
theorem brownianHeatKernel_eq_gaussianPDFReal {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    brownianHeatKernel (t : ℝ) x = gaussianPDFReal 0 t x := by
  rw [brownianHeatKernel_eq_of_pos (NNReal.coe_pos.mpr ht) x, gaussianPDFReal_def]
  simp

/-- Spatial derivative of `brownianHeatKernel t` for `0 < t`. -/
theorem hasDerivAt_brownianHeatKernel_space {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (brownianHeatKernel t) (-(x / t) * brownianHeatKernel t x) x := by
  have hfun : brownianHeatKernel t =
      fun y ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-y ^ 2 / (2 * t)) :=
    funext (brownianHeatKernel_eq_of_pos ht)
  rw [hfun]
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * t)))
      (Real.exp (-x ^ 2 / (2 * t)) * (-(2 * x) / (2 * t))) x := by
    have hpoly : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * t)) (-(2 * x) / (2 * t)) x := by
      simpa using (((hasDerivAt_pow 2 x).neg).div_const (2 * t))
    exact hpoly.exp
  refine (hexp.const_mul (Real.sqrt (2 * Real.pi * t))⁻¹).congr_deriv ?_
  rw [← hfun, brownianHeatKernel_eq_of_pos ht x]
  field_simp [ht.ne']

/-- Time derivative of `brownianHeatKernel · x` for `0 < t`. -/
theorem hasDerivAt_brownianHeatKernel_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ brownianHeatKernel s x)
      ((1 / 2 : ℝ) * (x ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t x) t := by
  have h1 := TauCeti.hasDerivAt_heatKernel (half_pos ht) x
  have h2 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id t).div_const 2
  refine (h1.comp t h2).congr_deriv ?_
  rw [TauCeti.laplacian_heatKernel, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    ← brownianHeatKernel_def]
  field_simp [ht.ne']
  ring

/-- The 1D Brownian heat kernel solves `∂_t G(t, x) = (1 / 2) ∂_{xx} G(t, x)` for `t > 0`. -/
theorem brownianHeatKernel_heat_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ brownianHeatKernel s x) t =
      (1 / 2 : ℝ) * deriv (deriv (brownianHeatKernel t)) x := by
  rw [(hasDerivAt_brownianHeatKernel_time ht x).deriv]
  have hd1 : deriv (brownianHeatKernel t) =
      fun y ↦ -(y / t) * brownianHeatKernel t y :=
    funext fun y ↦ (hasDerivAt_brownianHeatKernel_space ht y).deriv
  have hd2 : HasDerivAt (fun y ↦ -(y / t) * brownianHeatKernel t y)
      ((x ^ 2 / t ^ 2 - 1 / t) * brownianHeatKernel t x) x := by
    have hl : HasDerivAt (fun y : ℝ ↦ -(y / t)) (-(1 / t)) x :=
      ((hasDerivAt_id x).div_const t).neg.congr_deriv (by ring)
    refine (hl.mul (hasDerivAt_brownianHeatKernel_space ht x)).congr_deriv ?_
    field_simp [ht.ne']
    ring
  rw [hd1, hd2.deriv]
  ring

end BrownianHeatKernel

/-! ### 2. Moving-Boundary First-Passage Time and Hitting Law -/

section MovingBoundary

variable {Ω : Type*}

/-- **Moving-boundary first-passage time**: the first time `t ≥ 0` at which `x₀ + W t ω` reaches
or crosses the boundary `F (t : ℝ)`, defined canonically via `Function.hittingAfter` on
`Set.Ici 0`. -/
def movingBoundaryPassageTime (x₀ : ℝ) (F : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    WithTop ℝ≥0 :=
  Function.hittingAfter (fun t ↦ x₀ + W t ω - F (t : ℝ)) (Set.Ici 0) 0

/-- Definitional expansion of `movingBoundaryPassageTime`. -/
theorem movingBoundaryPassageTime_def (x₀ : ℝ) (F : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    movingBoundaryPassageTime x₀ F W ω =
      Function.hittingAfter (fun t ↦ x₀ + W t ω - F (t : ℝ)) (Set.Ici 0) 0 := rfl

/-- `movingBoundaryPassageTime x₀ F W` is an `ℱ`-stopping time whenever `W` is `ℱ`-adapted with
everywhere-continuous paths and `F` is continuous. -/
theorem isStoppingTime_movingBoundaryPassageTime {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {x₀ : ℝ} {F : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) (hF : Continuous F) :
    IsStoppingTime ℱ (movingBoundaryPassageTime x₀ F W) := by
  refine Adapted.isStoppingTime_hittingAfter_of_isClosed ?_ ?_ isClosed_Ici 0
  · exact fun t ↦ ((hW t).const_add x₀).sub_const (F (t : ℝ))
  · exact fun ω ↦ (continuous_const.add (hcont ω)).sub (hF.comp NNReal.continuous_coe)

/-- Borel measurability of `movingBoundaryPassageTime x₀ F W`. -/
@[fun_prop]
theorem measurable_movingBoundaryPassageTime {mΩ : MeasurableSpace Ω}
    {x₀ : ℝ} {F : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (hF : Continuous F) :
    Measurable (movingBoundaryPassageTime x₀ F W) :=
  TauCeti.Probability.measurable_hittingAfter_Ici
    (fun t ↦ ((hW t).const_add x₀).sub_const (F (t : ℝ)))
    (fun ω ↦ (continuous_const.add (hcont ω)).sub (hF.comp NNReal.continuous_coe)) 0

/-- If `x₀ < F 0`, `W 0 ω = 0`, and paths and boundary are continuous, then the moving-boundary
first-passage time is strictly positive. -/
theorem movingBoundaryPassageTime_pos_of_lt {x₀ : ℝ} {F : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (hF : Continuous F) (h0 : W 0 ω = 0) (hx₀ : x₀ < F 0) :
    0 < movingBoundaryPassageTime x₀ F W ω := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω' ↦ x₀ + W t ω' - F (t : ℝ)
  have hX_cont : Continuous (X · ω) :=
    (continuous_const.add hcont).sub (hF.comp NNReal.continuous_coe)
  exact isClosed_Ici.lt_hittingAfter_of_isRightContinuous hX_cont.isRightContinuous
    (by simp only [X, NNReal.coe_zero, h0, add_zero, mem_Ici, not_le]; linarith)

/-- On the finite-passage event `{τ < ⊤}`, a continuous path starting below or at `F 0` meets the
boundary `x₀ + W τ ω = F τ` at `τ` and satisfies `x₀ + W s ω ≤ F s` for all `s ≤ τ`. -/
theorem movingBoundaryPassageTime_spec_of_lt_top {x₀ : ℝ} {F : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (hF : Continuous F) (h0 : W 0 ω = 0) (hx₀ : x₀ ≤ F 0)
    (hfin : movingBoundaryPassageTime x₀ F W ω < ⊤) :
    x₀ + W ((movingBoundaryPassageTime x₀ F W ω).untopD 0) ω =
        F (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ) ∧
      ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω →
        x₀ + W s ω ≤ F (s : ℝ) := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω' ↦ x₀ + W t ω' - F (t : ℝ)
  have hX_cont : Continuous (X · ω) :=
    (continuous_const.add hcont).sub (hF.comp NNReal.continuous_coe)
  have hX0 : X 0 ω ≤ 0 := by
    simp only [X, h0, add_zero, NNReal.coe_zero]
    linarith
  obtain ⟨heq, hle⟩ := levelPassageTime_spec_of_lt_top hX_cont hX0 hfin
  refine ⟨sub_eq_zero.mp heq, fun s hs ↦ sub_nonpos.mp (hle s hs)⟩

/-- If `x₀ < F 0`, `W 0 ω = 0`, and `F t < x₀ + W t ω`, then the moving-boundary first-passage time
occurred strictly before `t`. -/
theorem movingBoundaryPassageTime_lt_of_gt {x₀ : ℝ} {F : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (hF : Continuous F) (h0 : W 0 ω = 0) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (hgt : F (t : ℝ) < x₀ + W t ω) :
    movingBoundaryPassageTime x₀ F W ω < (t : WithTop ℝ≥0) := by
  have hle : movingBoundaryPassageTime x₀ F W ω ≤ (t : WithTop ℝ≥0) :=
    Function.hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (mem_Ici.mpr (sub_nonneg.mpr hgt.le))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfin : movingBoundaryPassageTime x₀ F W ω < ⊤ := heq ▸ WithTop.coe_lt_top t
  have hspec := (movingBoundaryPassageTime_spec_of_lt_top hcont hF h0 hx₀.le hfin).1
  have huntop : (movingBoundaryPassageTime x₀ F W ω).untopD 0 = t := by
    rw [heq]; rfl
  rw [huntop] at hspec
  linarith

/-- **Moving-boundary first-passage law**: the pushforward of `P` restricted to the finite-passage
event `{ω | movingBoundaryPassageTime x₀ F W ω < ⊤}` onto `ℝ` via `(τ ω).untopD 0`. -/
def movingBoundaryPassageLaw [MeasurableSpace Ω] (x₀ : ℝ) (F : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Measure ℝ :=
  (P.restrict {ω | movingBoundaryPassageTime x₀ F W ω < ⊤}).map
    (fun ω ↦ (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ))

/-- Definitional expansion of `movingBoundaryPassageLaw`. -/
theorem movingBoundaryPassageLaw_def [MeasurableSpace Ω] (x₀ : ℝ) (F : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) :
    movingBoundaryPassageLaw x₀ F W P =
      (P.restrict {ω | movingBoundaryPassageTime x₀ F W ω < ⊤}).map
        (fun ω ↦ (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ)) := rfl

/-- `movingBoundaryPassageLaw x₀ F W P` is a finite measure whenever `P` is a finite measure. -/
instance isFiniteMeasure_movingBoundaryPassageLaw [MeasurableSpace Ω] (x₀ : ℝ) (F : ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    IsFiniteMeasure (movingBoundaryPassageLaw x₀ F W P) := by
  rw [movingBoundaryPassageLaw_def]
  infer_instance

/-- Measure of a Borel set `B` under `movingBoundaryPassageLaw x₀ F W P`. -/
theorem movingBoundaryPassageLaw_apply [MeasurableSpace Ω] {x₀ : ℝ} {F : ℝ → ℝ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (hF : Continuous F) {B : Set ℝ} (hB : MeasurableSet B) :
    movingBoundaryPassageLaw x₀ F W P B =
      P {ω | movingBoundaryPassageTime x₀ F W ω < ⊤ ∧
        (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ) ∈ B} := by
  have hτ : Measurable (movingBoundaryPassageTime x₀ F W) :=
    measurable_movingBoundaryPassageTime hW hcont hF
  have hf : Measurable (fun ω ↦ (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hτ.untopD 0)
  rw [movingBoundaryPassageLaw_def, Measure.map_apply hf hB,
    Measure.restrict_apply (hf hB), inter_comm]
  rfl

/-- Under `x₀ < F 0`, continuous paths starting at `0` give zero mass to `(-∞, 0]`. -/
theorem movingBoundaryPassageLaw_Iic_zero [MeasurableSpace Ω] {x₀ : ℝ} {F : ℝ → ℝ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) (hF : Continuous F) (hx₀ : x₀ < F 0) :
    movingBoundaryPassageLaw x₀ F W P (Set.Iic 0) = 0 := by
  rw [movingBoundaryPassageLaw_apply hW hcont hF measurableSet_Iic]
  have hempty : {ω | movingBoundaryPassageTime x₀ F W ω < ⊤ ∧
      (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ) ∈ Set.Iic 0} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_Iic, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hfin
    have hpos : 0 < movingBoundaryPassageTime x₀ F W ω :=
      movingBoundaryPassageTime_pos_of_lt (hcont ω) hF (h0 ω) hx₀
    cases hτ : movingBoundaryPassageTime x₀ F W ω with
    | top => exact False.elim ((hτ ▸ hfin).false)
    | coe u =>
      have hu_pos : 0 < u := WithTop.coe_lt_coe.mp (hτ ▸ hpos)
      exact NNReal.coe_pos.mpr hu_pos
  rw [hempty, measure_empty]

end MovingBoundary

end ProbabilityTheory

/-! ### 3. Strong Markov Disintegration for Moving Boundaries -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section MovingBoundaryDisintegration

open ProbabilityTheory

private def dyadPt (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma dyadPt_strictMono (n : ℕ) : StrictMono (dyadPt n) := fun _ _ h ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by positivity)

private lemma dyadicCeil_untopD_tendsto (u : WithTop ℝ≥0) :
    Tendsto (fun n ↦ (dyadicCeilTime n u).untopD 0) atTop (𝓝 (u.untopD 0)) := by
  cases u with
  | top => simp
  | coe r =>
    have heq : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
      filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with x hx
      cases x with
      | top => exact absurd rfl hx
      | coe _ => rfl
    exact ((WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' heq.symm).comp
      (tendsto_dyadicCeilTime (r : WithTop ℝ≥0))

private lemma measurableSet_dyadicCell {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (n k : ℕ) :
    MeasurableSet[ℱ (dyadPt n k)] {ω | dyadicCeilTime n (τ ω) = (dyadPt n k : WithTop ℝ≥0)} := by
  have hτn := hτ.dyadicCeilTime n
  cases k with
  | zero =>
    have heq : {ω | dyadicCeilTime n (τ ω) = (dyadPt n 0 : WithTop ℝ≥0)} =
        {ω | dyadicCeilTime n (τ ω) ≤ (dyadPt n 0 : WithTop ℝ≥0)} := by
      ext ω; simp [dyadPt]
    rw [heq]; exact hτn _
  | succ k =>
    have heq : {ω | dyadicCeilTime n (τ ω) = (dyadPt n (k + 1) : WithTop ℝ≥0)} =
        {ω | dyadicCeilTime n (τ ω) ≤ (dyadPt n (k + 1) : WithTop ℝ≥0)} \
          {ω | dyadicCeilTime n (τ ω) ≤ (dyadPt n k : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]; constructor
      · intro h; rw [h]; exact ⟨le_rfl, WithTop.coe_lt_coe.mpr (dyadPt_strictMono n k.lt_succ_self)⟩
      · rintro ⟨hle, hgt⟩
        have hne : τ ω ≠ ⊤ := fun ht ↦ by
          rw [ht, dyadicCeilTime_top] at hle; exact WithTop.not_top_le_coe _ hle
        cases hval : τ ω with
        | top => exact absurd hval hne
        | coe r =>
          have hj : dyadicCeilTime n (τ ω) = (dyadPt n ⌈r * 2 ^ n⌉₊ : WithTop ℝ≥0) := by
            rw [hval]; exact dyadicCeilTime_coe n r
          rw [hj] at hle hgt
          have h1 := (dyadPt_strictMono n).le_iff_le.mp (WithTop.coe_le_coe.mp hle)
          have h2 := (dyadPt_strictMono n).lt_iff_lt.mp (WithTop.coe_lt_coe.mp hgt)
          have hk_eq : ⌈r * 2 ^ n⌉₊ = k + 1 := by omega
          rw [← hval, hj, hk_eq]
    rw [heq]
    exact (hτn _).diff (ℱ.mono ((dyadPt_strictMono n).monotone (Nat.le_succ k)) _ (hτn _))

private def gaussSmooth (ψ : ℝ → ℝ) (r z : ℝ) : ℝ :=
  ∫ y : ℝ, ψ (z + √r * y) * brownianHeatKernel 1 y

private lemma gaussSmooth_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {C : ℝ} (hC : ∀ x, |ψ x| ≤ C) : Continuous (fun p : ℝ × ℝ ↦ gaussSmooth ψ p.1 p.2) := by
  refine continuous_of_dominated (bound := fun y ↦ C * brownianHeatKernel 1 y) ?_ ?_ ?_ ?_
  · intro p
    exact ((hψ.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (contDiff_brownianHeatKernel (k := 0) 1).continuous).aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg 1 y)]
    exact mul_le_mul_of_nonneg_right (hC _) (brownianHeatKernel_nonneg 1 y)
  · exact (integrable_brownianHeatKernel one_pos).const_mul C
  · refine Eventually.of_forall fun y ↦ ?_
    exact (hψ.comp (continuous_snd.add ((continuous_sqrt.comp continuous_fst).mul
      continuous_const))).mul continuous_const

private lemma gaussSmooth_zero (ψ : ℝ → ℝ) (z : ℝ) : gaussSmooth ψ 0 z = ψ z := by
  simp [gaussSmooth, integral_const_mul, integral_brownianHeatKernel one_pos]

private lemma brownianHeatKernel_scale {r : ℝ} (hr : 0 < r) (u : ℝ) :
    √r * brownianHeatKernel r (√r * u) = brownianHeatKernel 1 u := by
  rw [brownianHeatKernel_eq_of_pos hr, brownianHeatKernel_eq_of_pos one_pos, mul_one,
    show 2 * Real.pi * r = (2 * Real.pi) * r by ring, Real.sqrt_mul (by positivity), mul_inv,
    mul_pow, Real.sq_sqrt hr.le,
    show -(r * u ^ 2) / (2 * r) = -u ^ 2 / 2 by field_simp [hr.ne'],
    ← mul_assoc, mul_left_comm √r (√(2 * Real.pi))⁻¹ (√r)⁻¹,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', mul_one, mul_one]

private lemma gaussSmooth_eq_integral_gaussianReal {ψ : ℝ → ℝ} (r : ℝ≥0) (z : ℝ) :
    ∫ y : ℝ, ψ (z + y) ∂(gaussianReal 0 r) = gaussSmooth ψ (r : ℝ) z := by
  by_cases hr : r = 0
  · subst hr; simp [gaussSmooth_zero]
  have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr
  rw [integral_gaussianReal_eq_integral_smul hr]
  simp_rw [smul_eq_mul, ← brownianHeatKernel_eq_gaussianPDFReal hr_pos,
    mul_comm (brownianHeatKernel _ _)]
  have hs_pos : 0 < √(r : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hr_pos)
  have hsub := Measure.integral_comp_mul_left
    (fun y ↦ ψ (z + y) * brownianHeatKernel (r : ℝ) y) (√(r : ℝ))
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)] at hsub
  have hmul : ∫ y : ℝ, ψ (z + y) * brownianHeatKernel (r : ℝ) y =
      √(r : ℝ) * ∫ x : ℝ, ψ (z + √(r : ℝ) * x) * brownianHeatKernel (r : ℝ) (√(r : ℝ) * x) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  rw [hmul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [gaussSmooth]
  have hs := brownianHeatKernel_scale (NNReal.coe_pos.mpr hr_pos) u
  calc √(r : ℝ) * (ψ (z + √(r : ℝ) * u) * brownianHeatKernel (r : ℝ) (√(r : ℝ) * u))
      = (√(r : ℝ) * brownianHeatKernel (r : ℝ) (√(r : ℝ) * u)) * ψ (z + √(r : ℝ) * u) := by ring
    _ = ψ (z + √(r : ℝ) * u) * brownianHeatKernel 1 u := by rw [hs, mul_comm]

private lemma gaussSmooth_eq_integral_brownianHeatKernel {ψ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (z : ℝ) :
    gaussSmooth ψ r z = ∫ x : ℝ, ψ x * brownianHeatKernel r (x - z) := by
  have hs_pos : 0 < √r := Real.sqrt_pos.mpr hr
  have hsub := Measure.integral_comp_mul_left
    (fun y ↦ ψ (z + y) * brownianHeatKernel r y) (√r)
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)] at hsub
  have h1 : gaussSmooth ψ r z = ∫ y : ℝ, ψ (z + y) * brownianHeatKernel r y := by
    have hmul : ∫ y : ℝ, ψ (z + y) * brownianHeatKernel r y =
        √r * ∫ x : ℝ, ψ (z + √r * x) * brownianHeatKernel r (√r * x) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    rw [hmul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [gaussSmooth]
    have hs := brownianHeatKernel_scale hr u
    calc ψ (z + √r * u) * brownianHeatKernel 1 u
        = ψ (z + √r * u) * (√r * brownianHeatKernel r (√r * u)) := by rw [hs]
      _ = √r * (ψ (z + √r * u) * brownianHeatKernel r (√r * u)) := by ring
  rw [h1, ← integral_add_right_eq_self (fun x ↦ ψ x * brownianHeatKernel r (x - z)) z]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, add_comm y z]

private lemma setIntegral_dyadicCell_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[ℱ s] E)
    (x₀ : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ x, |ψ x| ≤ C) :
    ∫ ω in E, ψ (x₀ + W t ω) ∂P = ∫ ω in E, gaussSmooth ψ (t - s : ℝ≥0) (x₀ + W s ω) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ x₀ + W s ω
  let Y : Ω → ℝ := fun ω ↦ W t ω - W s ω
  have hX_filt : Measurable[ℱ s] X := (hW.adapted s).const_add x₀
  have hX_meas : Measurable X := hX_filt.mono (ℱ.le s) le_rfl
  have hY_meas : Measurable Y :=
    ((hW.adapted t).mono (ℱ.le t) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)
  have hE_meas : MeasurableSet E := ℱ.le s _ hE
  have hprod : (P.restrict E).map (fun ω ↦ (X ω, Y ω)) =
      ((P.restrict E).map X).prod (gaussianReal 0 (t - s)) := by
    refine Measure.ext_prod fun {S₁} {S₂} hS₁ hS₂ ↦ ?_
    have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
    rw [Measure.map_apply hXY_meas (hS₁.prod hS₂), Measure.restrict_apply (hXY_meas (hS₁.prod hS₂)),
      Measure.prod_prod, Measure.map_apply hX_meas hS₁, Measure.restrict_apply (hX_meas hS₁)]
    have h1 : (fun ω ↦ (X ω, Y ω)) ⁻¹' (S₁ ×ˢ S₂) ∩ E = (E ∩ X ⁻¹' S₁) ∩ Y ⁻¹' S₂ := by
      ext ω; simp [and_assoc, and_comm]
    have hEX : MeasurableSet[ℱ s] (E ∩ X ⁻¹' S₁) := hE.inter (hX_filt hS₁)
    have hY_ev : MeasurableSet[.comap Y inferInstance] (Y ⁻¹' S₂) := ⟨S₂, hS₂, rfl⟩
    have hind := hW.indep_sub hst
    rw [Indep_iff] at hind
    have hind_eq := hind (Y ⁻¹' S₂) (E ∩ X ⁻¹' S₁) hY_ev hEX
    rw [inter_comm] at hind_eq
    have hY_law : P (Y ⁻¹' S₂) = gaussianReal 0 (t - s) S₂ :=
      (hW.toIsPreBrownianReal.hasLaw_sub_of_le hst).measure_eq hS₂
    rw [h1, hind_eq, mul_comm, inter_comm (X ⁻¹' S₁) E, hY_law]
  have hf_int : Integrable (fun p : ℝ × ℝ ↦ ψ (p.1 + p.2))
      (((P.restrict E).map X).prod (gaussianReal 0 (t - s))) :=
    Integrable.of_bound (hψ.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ hC _)
  have hlhs : ∫ ω in E, ψ (x₀ + W t ω) ∂P =
      ∫ p : ℝ × ℝ, ψ (p.1 + p.2) ∂((P.restrict E).map (fun ω ↦ (X ω, Y ω))) := by
    have hmap := integral_map (hX_meas.prodMk hY_meas).aemeasurable
      (hψ.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (μ := P.restrict E) (f := fun p : ℝ × ℝ ↦ ψ (p.1 + p.2))
    rw [hmap]
    symm
    refine setIntegral_congr_fun hE_meas fun ω _ ↦ ?_
    simp [X, Y]
  rw [hlhs, hprod, integral_prod _ hf_int]
  simp_rw [gaussSmooth_eq_integral_gaussianReal (t - s)]
  have hgs_cont : Continuous (fun x ↦ gaussSmooth ψ (t - s : ℝ≥0) x) :=
    (gaussSmooth_continuous hψ hC).comp (continuous_const.prodMk continuous_id)
  rw [integral_map hX_meas.aemeasurable hgs_cont.aestronglyMeasurable]

private lemma dyadicCeil_le_iff_mem_range {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    {ω | dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)} =
      ⋃ k ∈ Finset.range (⌊t * 2 ^ n⌋₊ + 1),
        {ω | dyadicCeilTime n (τ ω) = (dyadPt n k : WithTop ℝ≥0)} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro hle
    have hne : τ ω ≠ ⊤ := fun htop ↦ by
      rw [htop, dyadicCeilTime_top] at hle; exact WithTop.not_top_le_coe _ hle
    cases hval : τ ω with
    | top => exact absurd hval hne
    | coe r =>
      refine ⟨⌈r * 2 ^ n⌉₊, Nat.lt_succ_of_le ?_, ?_⟩
      · have hle' : (dyadPt n ⌈r * 2 ^ n⌉₊ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
          change (((⌈r * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
          rw [← dyadicCeilTime_coe n r, ← hval]; exact hle
        have hle_nn : (⌈r * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n ≤ t := WithTop.coe_le_coe.mp hle'
        rw [div_le_iff₀ (by positivity)] at hle_nn
        exact Nat.le_floor (by exact_mod_cast hle_nn)
      · exact dyadicCeilTime_coe n r
  · rintro ⟨k, hk, heq⟩
    rw [heq, WithTop.coe_le_coe]
    dsimp only [dyadPt]
    rw [div_le_iff₀ (by positivity)]
    have hk_le : (k : ℝ≥0) ≤ ⌊t * 2 ^ n⌋₊ := by exact_mod_cast Nat.le_of_lt_succ hk
    exact hk_le.trans (Nat.floor_le (by positivity))

/-- **Strong Markov moving-boundary disintegration**: for a filtered pre-Brownian motion with
everywhere-continuous paths starting at `0` (`x₀ < F 0`, `0 < t`) and any bounded continuous
test function `ψ` vanishing at `F t`, the integral of `ψ (x₀ + W t)` on `{τ_F < t}` equals the
integral of `∫ x, ψ x * brownianHeatKernel (t - s) (x - F s)` over `s ∈ (0, t)` against
`movingBoundaryPassageLaw x₀ F W P`. -/
theorem setIntegral_movingBoundaryPassageTime_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ C, ∀ x, |ψ x| ≤ C) (hψ_Ft : ψ (F (t : ℝ)) = 0) :
    ∫ ω in {ω | movingBoundaryPassageTime x₀ F W ω < (t : WithTop ℝ≥0)},
        ψ (x₀ + W t ω) ∂P =
      ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
        (∫ x : ℝ, ψ x * brownianHeatKernel ((t : ℝ) - s) (x - F s))
          ∂(movingBoundaryPassageLaw x₀ F W P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC⟩ := hψ_bdd
  have hC_nn : 0 ≤ C := (abs_nonneg (ψ 0)).trans (hC 0)
  let τ := movingBoundaryPassageTime x₀ F W
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_movingBoundaryPassageTime hW.adapted hcont hF
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime hW_meas hcont hF
  let Φ := gaussSmooth ψ
  have hΦ_cont : Continuous (fun p : ℝ × ℝ ↦ Φ p.1 p.2) := gaussSmooth_continuous hψ_cont hC
  have hΦ_bdd : ∀ r z, |Φ r z| ≤ C := fun r z ↦ by
    have hint_y : Integrable (fun y : ℝ ↦ ψ (z + √r * y) * brownianHeatKernel 1 y) :=
      ((integrable_brownianHeatKernel one_pos).const_mul C).mono'
        (((hψ_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
          (contDiff_brownianHeatKernel (k := 0) 1).continuous).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg 1 y)]
          exact mul_le_mul_of_nonneg_right (hC _) (brownianHeatKernel_nonneg 1 y))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ y : ℝ, ‖ψ (z + √r * y) * brownianHeatKernel 1 y‖
        ≤ ∫ y : ℝ, C * brownianHeatKernel 1 y := by
          refine integral_mono hint_y.norm ((integrable_brownianHeatKernel one_pos).const_mul C)
            fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg 1 y)]
          exact mul_le_mul_of_nonneg_right (hC _) (brownianHeatKernel_nonneg 1 y)
      _ = C := by rw [integral_const_mul, integral_brownianHeatKernel one_pos, mul_one]
  let LHS : ℕ → Ω → ℝ := fun n ↦
    {ω | dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)}.indicator (fun ω ↦ ψ (x₀ + W t ω))
  let RHS : ℕ → Ω → ℝ := fun n ↦
    {ω | dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)}.indicator
      (fun ω ↦ Φ ((t - (dyadicCeilTime n (τ ω)).untopD 0 : ℝ≥0) : ℝ)
        (x₀ + W ((dyadicCeilTime n (τ ω)).untopD 0) ω))
  have hRHS_sum (n : ℕ) : RHS n = ∑ k ∈ Finset.range (⌊t * 2 ^ n⌋₊ + 1),
      ({ω | dyadicCeilTime n (τ ω) = (dyadPt n k : WithTop ℝ≥0)}).indicator
        (fun ω ↦ Φ ((t - dyadPt n k : ℝ≥0) : ℝ) (x₀ + W (dyadPt n k) ω)) := by
    let N := ⌊t * 2 ^ n⌋₊
    let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (dyadPt n k : WithTop ℝ≥0)}
    have hS_eq := dyadicCeil_le_iff_mem_range τ n t
    ext ω; rw [Finset.sum_apply]
    by_cases hω : ω ∈ {ω' | dyadicCeilTime n (τ ω') ≤ (t : WithTop ℝ≥0)}
    · have hω' : ω ∈ ⋃ k ∈ Finset.range (N + 1), E k := hS_eq ▸ hω
      simp only [mem_iUnion, exists_prop] at hω'
      obtain ⟨k₀, hk₀, hωk₀⟩ := hω'
      dsimp only [RHS]
      rw [indicator_of_mem hω, Finset.sum_eq_single k₀]
      · rw [indicator_of_mem hωk₀]
        have huntop : (dyadicCeilTime n (τ ω)).untopD 0 = dyadPt n k₀ := by
          rw [show dyadicCeilTime n (τ ω) = (dyadPt n k₀ : WithTop ℝ≥0) from hωk₀]; rfl
        rw [huntop]
      · intro k _ hne
        exact indicator_of_notMem (f := fun ω ↦ Φ ((t - dyadPt n k : ℝ≥0) : ℝ)
          (x₀ + W (dyadPt n k) ω)) fun (h : ω ∈ E k) ↦ hne
          ((dyadPt_strictMono n).injective (WithTop.coe_injective (h.symm.trans hωk₀)))
      · intro hk₀'; exact absurd hk₀ hk₀'
    · dsimp only [RHS]
      rw [indicator_of_notMem hω, Finset.sum_eq_zero]
      intro k hk
      exact indicator_of_notMem (f := fun ω ↦ Φ ((t - dyadPt n k : ℝ≥0) : ℝ)
        (x₀ + W (dyadPt n k) ω)) fun h ↦ hω (hS_eq ▸ mem_biUnion hk h)
  have hint_eq (n : ℕ) : ∫ ω, LHS n ω ∂P = ∫ ω, RHS n ω ∂P := by
    let N : ℕ := ⌊t * 2 ^ n⌋₊
    let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (dyadPt n k : WithTop ℝ≥0)}
    have hE_filt (k : ℕ) : MeasurableSet[ℱ (dyadPt n k)] (E k) := measurableSet_dyadicCell hτ_st n k
    have hE_meas (k : ℕ) : MeasurableSet (E k) := ℱ.le (dyadPt n k) _ (hE_filt k)
    have hE_disj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint E := fun j _ k _ hjk ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro ω hj hk
      exact hjk ((dyadPt_strictMono n).injective (WithTop.coe_injective (hj.symm.trans hk)))
    have hS_eq := dyadicCeil_le_iff_mem_range τ n t
    have hS_meas : MeasurableSet {ω | dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)} :=
      ℱ.le t _ ((hτ_st.dyadicCeilTime n) t)
    have hLHS_int : Integrable (fun ω ↦ ψ (x₀ + W t ω)) P :=
      Integrable.of_bound (hψ_cont.measurable.comp ((hW_meas t).const_add x₀)).aestronglyMeasurable
        C (Eventually.of_forall fun ω ↦ hC _)
    have hRHS_int_k (k : ℕ) : Integrable
        ((E k).indicator (fun ω ↦ Φ ((t - dyadPt n k : ℝ≥0) : ℝ) (x₀ + W (dyadPt n k) ω))) P :=
      (Integrable.of_bound
        (((hΦ_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          ((hW_meas (dyadPt n k)).const_add x₀)).aestronglyMeasurable)
        C (Eventually.of_forall fun ω ↦ hΦ_bdd _ _)).indicator (hE_meas k)
    rw [show ∫ ω, LHS n ω ∂P = ∫ ω in {ω | dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)},
        ψ (x₀ + W t ω) ∂P from integral_indicator hS_meas,
      hS_eq, integral_biUnion_finset (Finset.range (N + 1)) (fun k _ ↦ hE_meas k) hE_disj
        (fun _ _ ↦ hLHS_int.integrableOn),
      hRHS_sum n]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ ↦ hRHS_int_k k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : dyadPt n k ≤ t := by
      dsimp only [dyadPt]
      rw [div_le_iff₀ (by positivity)]
      have hkn : (k : ℝ≥0) ≤ ⌊t * 2 ^ n⌋₊ :=
        by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact hkn.trans (Nat.floor_le (by positivity))
    rw [integral_indicator (hE_meas k)]
    exact setIntegral_dyadicCell_eq hW hk_le (hE_filt k) x₀ hψ_cont hC
  let L_lim : Ω → ℝ := {ω | τ ω < (t : WithTop ℝ≥0)}.indicator (fun ω ↦ ψ (x₀ + W t ω))
  let R_lim : Ω → ℝ := {ω | τ ω < (t : WithTop ℝ≥0)}.indicator
    (fun ω ↦ Φ ((t - (τ ω).untopD 0 : ℝ≥0) : ℝ) (x₀ + W ((τ ω).untopD 0) ω))
  have hLHS_aesm (n : ℕ) : AEStronglyMeasurable (LHS n) P :=
    ((hψ_cont.measurable.comp ((hW_meas t).const_add x₀)).indicator
      (ℱ.le t _ ((hτ_st.dyadicCeilTime n) t))).aestronglyMeasurable
  have hRHS_aesm (n : ℕ) : AEStronglyMeasurable (RHS n) P := by
    rw [hRHS_sum n]
    refine Finset.aestronglyMeasurable_sum _ fun k _ ↦ ?_
    have hEk : MeasurableSet {ω | dyadicCeilTime n (τ ω) = (dyadPt n k : WithTop ℝ≥0)} :=
      ℱ.le (dyadPt n k) _ (measurableSet_dyadicCell hτ_st n k)
    exact (((hΦ_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
      ((hW_meas (dyadPt n k)).const_add x₀)).indicator hEk).aestronglyMeasurable
  have hLHS_lim : ∀ ω, Tendsto (fun n ↦ LHS n ω) atTop (𝓝 (L_lim ω)) := fun ω ↦ by
    rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
    · have hev : ∀ᶠ n in atTop, dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0) :=
        ((tendsto_dyadicCeilTime (τ ω)).eventually (eventually_lt_nhds hlt)).mono fun _ h ↦ h.le
      dsimp only [L_lim]; rw [indicator_of_mem hlt]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
    · have hfin : τ ω < ⊤ := heq ▸ WithTop.coe_lt_top t
      have hspec := (movingBoundaryPassageTime_spec_of_lt_top (hcont ω) hF (h0 ω) hx₀.le hfin).1
      have huntop : (τ ω).untopD 0 = t := by rw [heq]; rfl
      rw [huntop] at hspec
      dsimp only [L_lim]
      rw [indicator_of_notMem (show ω ∉ {ω | τ ω < (t : WithTop ℝ≥0)} from not_lt.mpr heq.ge)]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp only [LHS]
      by_cases hn : dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)
      · rw [indicator_of_mem hn, hspec, hψ_Ft]
      · rw [indicator_of_notMem hn]
    · dsimp only [L_lim]
      rw [indicator_of_notMem (show ω ∉ {ω | τ ω < (t : WithTop ℝ≥0)} from not_lt.mpr hgt.le)]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (indicator_of_notMem (f := fun ω ↦ ψ (x₀ + W t ω))
        (show ω ∉ {ω | dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)} from
          fun hle ↦ (not_lt.mpr ((le_dyadicCeilTime n (τ ω)).trans hle)) hgt)).symm
  have hRHS_lim : ∀ ω, Tendsto (fun n ↦ RHS n ω) atTop (𝓝 (R_lim ω)) := fun ω ↦ by
    rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
    · have hev : ∀ᶠ n in atTop, dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0) :=
        ((tendsto_dyadicCeilTime (τ ω)).eventually (eventually_lt_nhds hlt)).mono fun _ h ↦ h.le
      have htend_untop := dyadicCeil_untopD_tendsto (τ ω)
      have htend_r : Tendsto (fun n ↦ ((t - (dyadicCeilTime n (τ ω)).untopD 0 : ℝ≥0) : ℝ))
          atTop (𝓝 ((t - (τ ω).untopD 0 : ℝ≥0) : ℝ)) :=
        NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_const_nhds.sub htend_untop)
      have htend_z : Tendsto (fun n ↦ x₀ + W ((dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
          (𝓝 (x₀ + W ((τ ω).untopD 0) ω)) :=
        tendsto_const_nhds.add (((hcont ω).tendsto _).comp htend_untop)
      have htend_Φ : Tendsto (fun n ↦ Φ ((t - (dyadicCeilTime n (τ ω)).untopD 0 : ℝ≥0) : ℝ)
            (x₀ + W ((dyadicCeilTime n (τ ω)).untopD 0) ω)) atTop
          (𝓝 (Φ ((t - (τ ω).untopD 0 : ℝ≥0) : ℝ) (x₀ + W ((τ ω).untopD 0) ω))) :=
        (hΦ_cont.tendsto _).comp (htend_r.prodMk_nhds htend_z)
      dsimp only [R_lim]; rw [indicator_of_mem hlt]
      exact htend_Φ.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn _).symm)
    · have hfin : τ ω < ⊤ := heq ▸ WithTop.coe_lt_top t
      have hspec := (movingBoundaryPassageTime_spec_of_lt_top (hcont ω) hF (h0 ω) hx₀.le hfin).1
      have huntop : (τ ω).untopD 0 = t := by rw [heq]; rfl
      rw [huntop] at hspec
      dsimp only [R_lim]
      rw [indicator_of_notMem (show ω ∉ {ω | τ ω < (t : WithTop ℝ≥0)} from not_lt.mpr heq.ge)]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp only [RHS, Φ]
      by_cases hn : dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)
      · have hceil : dyadicCeilTime n (τ ω) = (t : WithTop ℝ≥0) :=
          le_antisymm hn (heq ▸ le_dyadicCeilTime n (τ ω))
        have huntop_n : (dyadicCeilTime n (τ ω)).untopD 0 = t := by rw [hceil]; rfl
        rw [indicator_of_mem hn, huntop_n, tsub_self, NNReal.coe_zero, hspec,
          gaussSmooth_zero, hψ_Ft]
      · rw [indicator_of_notMem hn]
    · dsimp only [R_lim]
      rw [indicator_of_notMem (show ω ∉ {ω | τ ω < (t : WithTop ℝ≥0)} from not_lt.mpr hgt.le)]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      exact (indicator_of_notMem (f := fun ω ↦
          Φ ((t - (dyadicCeilTime n (τ ω)).untopD 0 : ℝ≥0) : ℝ)
            (x₀ + W ((dyadicCeilTime n (τ ω)).untopD 0) ω))
        (show ω ∉ {ω | dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)} from
          fun hle ↦ (not_lt.mpr ((le_dyadicCeilTime n (τ ω)).trans hle)) hgt)).symm
  have hLHS_tend := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hLHS_aesm
    (integrable_const C) (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [LHS]
      by_cases h : dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)
      · rw [indicator_of_mem h]; exact hC _
      · rw [indicator_of_notMem h, abs_zero]; exact hC_nn)
    (Eventually.of_forall hLHS_lim)
  have hRHS_tend := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hRHS_aesm
    (integrable_const C) (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [RHS]
      by_cases h : dyadicCeilTime n (τ ω) ≤ (t : WithTop ℝ≥0)
      · rw [indicator_of_mem h]; exact hΦ_bdd _ _
      · rw [indicator_of_notMem h, abs_zero]; exact hC_nn)
    (Eventually.of_forall hRHS_lim)
  simp_rw [hint_eq] at hLHS_tend
  have hlim_eq : ∫ ω, L_lim ω ∂P = ∫ ω, R_lim ω ∂P := tendsto_nhds_unique hLHS_tend hRHS_tend
  have hlt_meas : MeasurableSet {ω | τ ω < (t : WithTop ℝ≥0)} :=
    measurableSet_lt hτ_meas measurable_const
  rw [integral_indicator hlt_meas] at hlim_eq
  rw [integral_indicator hlt_meas] at hlim_eq
  let φ : Ω → ℝ := fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)
  have hφ_meas : Measurable φ := NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  have hpre : {ω | τ ω < (t : WithTop ℝ≥0)} =
      {ω | τ ω < ⊤} ∩ φ ⁻¹' Set.Ioo (0 : ℝ) (t : ℝ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, φ]
    constructor
    · intro hlt
      have hfin : τ ω < ⊤ := lt_trans hlt (WithTop.coe_lt_top t)
      have hpos : 0 < τ ω := movingBoundaryPassageTime_pos_of_lt (hcont ω) hF (h0 ω) hx₀
      cases hval : τ ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        simp only [WithTop.untopD_coe]
        exact ⟨WithTop.coe_lt_top u, NNReal.coe_pos.mpr (WithTop.coe_lt_coe.mp (hval ▸ hpos)),
          NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp (hval ▸ hlt))⟩
    · rintro ⟨hfin, _, hut⟩
      cases hval : τ ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        rw [hval, WithTop.untopD_coe] at hut
        exact WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hut)
  have hR_congr : EqOn
      (fun ω ↦ Φ ((t - (τ ω).untopD 0 : ℝ≥0) : ℝ) (x₀ + W ((τ ω).untopD 0) ω))
      (fun ω ↦ Φ ((t : ℝ) - φ ω) (F (φ ω))) {ω | τ ω < (t : WithTop ℝ≥0)} := by
    intro ω hω
    have hfin : τ ω < ⊤ := lt_trans hω (WithTop.coe_lt_top t)
    have hspec := (movingBoundaryPassageTime_spec_of_lt_top (hcont ω) hF (h0 ω) hx₀.le hfin).1
    have hu_lt : (τ ω).untopD 0 < t := by
      cases hval : τ ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        rw [WithTop.untopD_coe]
        exact WithTop.coe_lt_coe.mp (by rw [← hval]; exact hω)
    have hsub : ((t - (τ ω).untopD 0 : ℝ≥0) : ℝ) = (t : ℝ) - φ ω := NNReal.coe_sub hu_lt.le
    dsimp only
    rw [hsub, hspec]
  have hΦF_cont : Continuous (fun s : ℝ ↦ Φ ((t : ℝ) - s) (F s)) :=
    hΦ_cont.comp ((continuous_const.sub continuous_id).prodMk hF)
  have hRHS_map :
      ∫ ω in {ω | τ ω < (t : WithTop ℝ≥0)}, Φ ((t : ℝ) - φ ω) (F (φ ω)) ∂P =
        ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), Φ ((t : ℝ) - s) (F s)
          ∂(movingBoundaryPassageLaw x₀ F W P) := by
    rw [movingBoundaryPassageLaw_def,
      setIntegral_map measurableSet_Ioo hΦF_cont.aestronglyMeasurable hφ_meas.aemeasurable,
      Measure.restrict_restrict (hφ_meas measurableSet_Ioo), inter_comm, ← hpre]
  rw [hlim_eq, setIntegral_congr_fun hlt_meas hR_congr, hRHS_map]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  exact gaussSmooth_eq_integral_brownianHeatKernel (sub_pos.mpr hs.2) (F s)

/-- **Exterior Fortet identity**: for a filtered pre-Brownian motion with everywhere-continuous
paths starting at `0`, `x₀ < F 0`, `0 < t`, and `F t < x`, the free transition density
`brownianHeatKernel t (x - x₀)` equals the moving-boundary passage integral against
`movingBoundaryPassageLaw x₀ F W P`. -/
theorem brownianHeatKernel_eq_integral_movingBoundaryPassageLaw {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : F (t : ℝ) < x) :
    brownianHeatKernel (t : ℝ) (x - x₀) =
      ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
        brownianHeatKernel ((t : ℝ) - s) (x - F s) ∂(movingBoundaryPassageLaw x₀ F W P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ := movingBoundaryPassageLaw x₀ F W P
  let g₁ : ℝ → ℝ := fun y ↦ brownianHeatKernel (t : ℝ) (y - x₀)
  let g₂ : ℝ → ℝ := fun y ↦
    ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), brownianHeatKernel ((t : ℝ) - s) (y - F s) ∂σ
  have hlocal_bd : ∀ x₀' : ℝ, F (t : ℝ) < x₀' →
      ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Ioo (x₀' - δ) (x₀' + δ),
        ∀ s ∈ Set.Ioo (0 : ℝ) (t : ℝ), brownianHeatKernel ((t : ℝ) - s) (y - F s) ≤ M := by
    intro x₀' hx₀'
    let δ : ℝ := (x₀' - F (t : ℝ)) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hF.continuousAt δ hδ
    let η' : ℝ := min η ((t : ℝ) / 2)
    have hη' : 0 < η' := lt_min hη_pos (half_pos (NNReal.coe_pos.mpr ht))
    let M : ℝ := max (max ((Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹) (2 / δ))
      ((Real.sqrt (2 * Real.pi * η'))⁻¹)
    refine ⟨δ, hδ, M, le_trans (by positivity) (le_max_right _ _), fun y hy s hs ↦ ?_⟩
    by_cases hs_near : (t : ℝ) - s < η'
    · have hs_dist : dist s (t : ℝ) < η := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]
        exact lt_of_lt_of_le hs_near (min_le_left _ _)
      have hFs : |F s - F (t : ℝ)| < δ := by simpa [Real.dist_eq] using hη hs_dist
      have hyF : δ ≤ |y - F s| := by
        have h1 : y - F s ≥ (x₀' - δ) - (F (t : ℝ) + δ) := by
          linarith [hy.1, (abs_lt.mp hFs).2]
        have h2 : (x₀' - δ) - (F (t : ℝ) + δ) = δ := by dsimp [δ]; ring
        exact le_trans (by linarith) (le_abs_self (y - F s))
      exact (brownianHeatKernel_bound_of_ge (sub_pos.mpr hs.2) hδ hyF).trans (le_max_left _ _)
    · have hge : η' ≤ (t : ℝ) - s := not_lt.mp hs_near
      refine (brownianHeatKernel_le_of_pos (sub_pos.mpr hs.2) _).trans
        (le_trans ?_ (le_max_right _ _))
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  have hg₁_cont : Continuous g₁ :=
    (contDiff_brownianHeatKernel (k := 0) (t : ℝ)).continuous.comp
      (continuous_id.sub continuous_const)
  have hg₂_cont : ContinuousAt g₂ x := by
    obtain ⟨δ, hδ, M, _, hM⟩ := hlocal_bd x hx
    refine continuousAt_of_dominated (F := fun y s ↦ brownianHeatKernel ((t : ℝ) - s) (y - F s))
      (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · refine Eventually.of_forall fun y ↦ ?_
      refine AEStronglyMeasurable.mono_measure ?_ Measure.restrict_le_self
      exact (measurable_uncurry_brownianHeatKernel.comp
        ((measurable_const.sub measurable_id).prodMk
          (measurable_const.sub hF.measurable))).aestronglyMeasurable
    · refine eventually_nhds_iff.mpr ⟨Set.Ioo (x - δ) (x + δ), fun y hy ↦ ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
      exact hM y hy s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
      have hmem : ((t : ℝ) - s, x - F s) ∈ {p : ℝ × ℝ | 0 < p.1} := sub_pos.mpr hs.2
      have hcont_at : ContinuousAt (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2)
          ((t : ℝ) - s, x - F s) :=
        continuousOn_brownianHeatKernel.continuousAt (hopen.mem_nhds hmem)
      have harg : ContinuousAt (fun y : ℝ ↦ ((t : ℝ) - s, y - F s)) x :=
        continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const)
      exact hcont_at.comp_of_eq harg rfl
  by_contra hne
  have hdiff_cont : ContinuousAt (fun y ↦ g₁ y - g₂ y) x := hg₁_cont.continuousAt.sub hg₂_cont
  let d : ℝ := |g₁ x - g₂ x| / 2
  have hd : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.continuousAt_iff.mp hdiff_cont d hd
  obtain ⟨δ, hδ, M, _, hM⟩ := hlocal_bd x hx
  let ε : ℝ := min (min (ε₀ / 2) (δ / 2)) ((x - F (t : ℝ)) / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₀) (half_pos hδ)) (half_pos (sub_pos.mpr hx))
  let ψ : ℝ → ℝ := fun y ↦ max (1 - |y - x| / ε) 0
  have hψ_cont : Continuous ψ :=
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const ε)).max
      continuous_const
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y ↦ le_max_right _ _
  have hψ_le_one : ∀ y, ψ y ≤ 1 := fun y ↦
    max_le (by linarith [div_nonneg (abs_nonneg (y - x)) hε_pos.le]) zero_le_one
  have hψ_bdd : ∃ C, ∀ y, |ψ y| ≤ C :=
    ⟨1, fun y ↦ by rw [abs_of_nonneg (hψ_nonneg y)]; exact hψ_le_one y⟩
  have hψ_supp : ∀ y, ψ y ≠ 0 → |y - x| < ε := fun y hy ↦ by
    by_contra hge
    have h1 : 1 - |y - x| / ε ≤ 0 := by
      rw [sub_nonpos, one_le_div hε_pos]; exact not_lt.mp hge
    exact hy (max_eq_right h1)
  have hψ_Ft : ψ (F (t : ℝ)) = 0 := by
    by_contra hne0
    have hlt := hψ_supp (F (t : ℝ)) hne0
    have hε_le : ε ≤ (x - F (t : ℝ)) / 2 := min_le_right _ _
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx)] at hlt
    linarith
  have hint_W : ∫ ω in {ω | movingBoundaryPassageTime x₀ F W ω < (t : WithTop ℝ≥0)},
      ψ (x₀ + W t ω) ∂P = ∫ y : ℝ, ψ y * g₁ y := by
    have hsub : ∫ ω in {ω | movingBoundaryPassageTime x₀ F W ω < (t : WithTop ℝ≥0)},
        ψ (x₀ + W t ω) ∂P = ∫ ω, ψ (x₀ + W t ω) ∂P := by
      have hτ_meas : Measurable (movingBoundaryPassageTime x₀ F W) :=
        measurable_movingBoundaryPassageTime (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont hF
      rw [← integral_indicator (measurableSet_lt hτ_meas measurable_const)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : movingBoundaryPassageTime x₀ F W ω < (t : WithTop ℝ≥0)
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        by_contra hnz
        have hlt := hψ_supp (x₀ + W t ω) (Ne.symm hnz)
        have hε_le : ε ≤ (x - F (t : ℝ)) / 2 := min_le_right _ _
        have hgt : F (t : ℝ) < x₀ + W t ω := by linarith [(abs_lt.mp hlt).1]
        exact hmem (movingBoundaryPassageTime_lt_of_gt (hcont ω) hF (h0 ω) hx₀ hgt)
    rw [hsub]
    have hlaw : HasLaw (fun ω ↦ x₀ + W t ω) (gaussianReal x₀ t) P := by
      simpa [add_comm] using gaussianReal_add_const (hW.hasLaw_eval t) x₀
    have hW_meas : Measurable (fun ω ↦ x₀ + W t ω) :=
      ((hW.adapted t).mono (ℱ.le t) le_rfl).const_add x₀
    rw [← integral_map hW_meas.aemeasurable hψ_cont.aestronglyMeasurable, hlaw.map_eq,
      integral_gaussianReal_eq_integral_smul ht.ne']
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g₁]
    rw [smul_eq_mul, mul_comm, gaussianPDFReal_def,
      brownianHeatKernel_eq_of_pos (NNReal.coe_pos.mpr ht) (y - x₀)]
  have hint_disint :=
    hW.setIntegral_movingBoundaryPassageTime_lt hcont h0 hF hx₀ ht hψ_cont hψ_bdd hψ_Ft
  rw [hint_W] at hint_disint
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ ψ p.2 * brownianHeatKernel ((t : ℝ) - p.1) (p.2 - F p.1))
      ((σ.restrict (Set.Ioo (0 : ℝ) (t : ℝ))).prod volume) := by
    let B : ℝ × ℝ → ℝ := fun p ↦ (Set.Icc (x - ε) (x + ε)).indicator (fun _ ↦ M) p.2
    have hB_int : Integrable B ((σ.restrict (Set.Ioo (0 : ℝ) (t : ℝ))).prod volume) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (σ.restrict (Set.Ioo (0 : ℝ) (t : ℝ))) :=
        integrable_const 1
      have h2 : Integrable (fun y : ℝ ↦ (Set.Icc (x - ε) (x + ε)).indicator (fun _ ↦ M) y)
          volume :=
        (integrableOn_const (C := M) (by simp)).integrable_indicator measurableSet_Icc
      simpa [B, one_mul] using h1.mul_prod h2
    refine hB_int.mono' ?_ ?_
    · exact ((hψ_cont.measurable.comp measurable_snd).mul
        (measurable_uncurry_brownianHeatKernel.comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_snd.sub (hF.measurable.comp measurable_fst))))).aestronglyMeasurable
    · refine (Measure.ae_prod_iff_ae_ae (measurableSet_le ?_ ?_)).mpr ?_
      · exact ((hψ_cont.measurable.comp measurable_snd).mul
          (measurable_uncurry_brownianHeatKernel.comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_snd.sub (hF.measurable.comp measurable_fst))))).norm
      · exact ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        filter_upwards with y
        dsimp only [B]
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hψ_nonneg y) (brownianHeatKernel_nonneg _ _))]
        by_cases hy : y ∈ Set.Icc (x - ε) (x + ε)
        · rw [indicator_of_mem hy]
          have hε_δ : ε ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          have hy_δ : y ∈ Set.Ioo (x - δ) (x + δ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          calc ψ y * brownianHeatKernel ((t : ℝ) - s) (y - F s)
              ≤ 1 * M := mul_le_mul (hψ_le_one y) (hM y hy_δ s hs)
                (brownianHeatKernel_nonneg _ _) zero_le_one
            _ = M := one_mul M
        · have hψ0 : ψ y = 0 := by
            by_contra hnz
            have hlt := hψ_supp y hnz
            exact hy ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          rw [hψ0, zero_mul, indicator_of_notMem hy]
  have hfub : ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
      (∫ y : ℝ, ψ y * brownianHeatKernel ((t : ℝ) - s) (y - F s)) ∂σ =
      ∫ y : ℝ, ψ y * g₂ y := by
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g₂]
    rw [integral_const_mul]
  rw [hfub] at hint_disint
  have h1_int : Integrable (fun y : ℝ ↦ ψ y * g₁ y) := by
    have hI : Integrable (fun y : ℝ ↦ (Set.Icc (x - ε) (x + ε)).indicator (fun z ↦ g₁ z) y) :=
      (hg₁_cont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
    refine hI.norm.mono'
      ((hψ_cont.mul hg₁_cont).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hy : y ∈ Set.Icc (x - ε) (x + ε)
    · rw [indicator_of_mem hy, abs_mul, abs_of_nonneg (hψ_nonneg y)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le_one y)
    · have hψ0 : ψ y = 0 := by
        by_contra hnz
        have hlt := hψ_supp y hnz
        exact hy ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      rw [hψ0, zero_mul, abs_zero]
      exact abs_nonneg _
  have h2_int : Integrable (fun y : ℝ ↦ ψ y * g₂ y) := by
    simpa only [g₂, integral_const_mul] using hprod_int.integral_prod_right
  have hdiff_int : Integrable (fun y : ℝ ↦ ψ y * (g₁ y - g₂ y)) :=
    (h1_int.sub h2_int).congr (Eventually.of_forall fun y ↦ (mul_sub _ _ _).symm)
  have hzero_int : ∫ y : ℝ, ψ y * (g₁ y - g₂ y) = 0 := by
    simp_rw [mul_sub, integral_sub h1_int h2_int, hint_disint, sub_self]
  have h_abs_int : 0 < |∫ y : ℝ, ψ y * (g₁ y - g₂ y)| := by
    let sgn : ℝ := if 0 < g₁ x - g₂ x then 1 else -1
    have hsgn_abs : |sgn| = 1 := by by_cases h : 0 < g₁ x - g₂ x <;> simp [sgn, h]
    have hsgn_d : sgn * (g₁ x - g₂ x) = |g₁ x - g₂ x| := by
      dsimp only [sgn]
      split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (sub_ne_zero.mpr hne))]
    have hball : ∀ y ∈ Set.Icc (x - ε) (x + ε), d < sgn * (g₁ y - g₂ y) := fun y hy ↦ by
      have hε_ε₀ : ε ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hdist : dist y x < ε₀ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hdiff := abs_lt.mp (by simpa [Real.dist_eq] using hε₀_ball hdist)
      have hsub_abs : |sgn * ((g₁ y - g₂ y) - (g₁ x - g₂ x))| < d := by
        rw [abs_mul, hsgn_abs, one_mul]
        exact abs_lt.mpr ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩
      have h_eq : sgn * (g₁ y - g₂ y) = |g₁ x - g₂ x| + sgn * ((g₁ y - g₂ y) - (g₁ x - g₂ x)) := by
        rw [← hsgn_d]; ring
      have hd2 : d = |g₁ x - g₂ x| / 2 := rfl
      linarith [(abs_lt.mp hsub_abs).1]
    have h_half : ∀ y ∈ Set.Icc (x - ε / 2) (x + ε / 2), 1 / 2 ≤ ψ y := fun y hy ↦ by
      have habs : |y - x| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hdiv : |y - x| / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε_pos]; linarith
      exact le_max_of_le_left (by linarith)
    have hge0 : ∀ y, (Set.Icc (x - ε / 2) (x + ε / 2)).indicator (fun _ ↦ 1 / 2 * d) y ≤
        sgn * (ψ y * (g₁ y - g₂ y)) := fun y ↦ by
      by_cases hy2 : y ∈ Set.Icc (x - ε / 2) (x + ε / 2)
      · rw [indicator_of_mem hy2]
        have hy1 : y ∈ Set.Icc (x - ε) (x + ε) := ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
        have hlin : 1 / 2 * d ≤ ψ y * (sgn * (g₁ y - g₂ y)) := by
          nlinarith [hball y hy1, h_half y hy2]
        linarith
      · rw [indicator_of_notMem hy2]
        by_cases hy1 : y ∈ Set.Icc (x - ε) (x + ε)
        · have hnonneg : 0 ≤ ψ y * (sgn * (g₁ y - g₂ y)) :=
            mul_nonneg (hψ_nonneg y) (hd.trans (hball y hy1)).le
          linarith
        · have hψ0 : ψ y = 0 := by
            by_contra hnz
            have hlt := hψ_supp y hnz
            exact hy1 ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          rw [hψ0, zero_mul, mul_zero]
    have hint_pos : ∫ y : ℝ, (Set.Icc (x - ε / 2) (x + ε / 2)).indicator (fun _ ↦ 1 / 2 * d) y ≤
        ∫ y : ℝ, sgn * (ψ y * (g₁ y - g₂ y)) :=
      integral_mono ((integrableOn_const (C := 1 / 2 * d) (by simp)).integrable_indicator
        measurableSet_Icc) (hdiff_int.const_mul sgn) hge0
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by linarith), integral_const_mul] at hint_pos
    have hgt0 : 0 < sgn * ∫ y : ℝ, ψ y * (g₁ y - g₂ y) := by
      refine lt_of_lt_of_le ?_ hint_pos
      rw [smul_eq_mul, show x + ε / 2 - (x - ε / 2) = ε by ring]
      nlinarith
    have habs_eq : |sgn * ∫ y : ℝ, ψ y * (g₁ y - g₂ y)| = |∫ y : ℝ, ψ y * (g₁ y - g₂ y)| := by
      rw [abs_mul, hsgn_abs, one_mul]
    rw [← habs_eq]
    exact abs_pos.mpr hgt0.ne'
  rw [hzero_int, abs_zero] at h_abs_int
  exact lt_irrefl 0 h_abs_int

end MovingBoundaryDisintegration

end TauCeti.Probability.IsFilteredPreBrownianReal

