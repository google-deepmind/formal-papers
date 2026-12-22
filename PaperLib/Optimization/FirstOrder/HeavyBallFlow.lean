module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heavy-Ball Damped Second-Order Gradient Flow and Haraux–Jendoubi Convergence

Continuous-time damped second-order gradient systems (Polyak's heavy-ball differential equation
$\lambda \ddot{w}(t) + \dot{w}(t) + \nabla F(w(t)) = 0$), scalar linear damping convolution
estimates, mechanical Lyapunov energy dissipation, asymptotic stationarity on bounded trajectories,
and global trajectory convergence for real-analytic potentials under standard Lean axioms.

1. **Scalar damped linear ODEs**: closed-form variation-of-constants representation, integrated
   exponential kernel identities, $L^\infty$ and $L^1([0, \infty))$ stability, vanishing at
   infinity, total integral conservation for $\lambda \dot{f}(t) + f(t) + g(t) = 0$ with
   $\lambda > 0$, and an explicit sharpness witness for $\lambda < 0$.
2. **Heavy-ball flow and time rescaling**: `IsHeavyBallFlowAB` and `IsHeavyBallFlow` on real
   normed and Hilbert spaces, time-reparametrisation reductions (`IsHeavyBallFlowAB.timeRescale`,
   `IsHeavyBallFlow.sqrtLambdaRescale`), and open-ray $C^3$ regularity bootstrap
   (`IsHeavyBallFlow.contDiffOn_three_of_contDiff`).
3. **Mechanical energy dissipation** (Polyak, *USSR Comput. Math. Math. Phys.* 4(5):1–17, 1964;
   Alvarez, *SIAM J. Control Optim.* 38(4):1102–1119, 2000; Attouch, Goudou, and Redont,
   *Commun. Contemp. Math.* 2(1):1–34, 2000): `heavyBallEnergy`, exact derivative
   $-\|\dot{w}(t)\|^2$, finite-horizon energy identity, monotonicity, and global $L^2([0, \infty))$
   velocity dissipation for lower-bounded potentials.
4. **Asymptotic stationarity and real-analytic convergence** (Attouch, Goudou, and Redont,
   *Commun. Contemp. Math.* 2(1):1–34, 2000; Haraux and Jendoubi, *J. Differential Equations*
   144(2):313–320, 1998): vanishing velocity, vanishing gradient, and asymptotic energy limit for
   bounded $C^2$ trajectories (`tendsto_heavyBallFlow_of_contDiff`), and finite trajectory length
   $\dot{w} \in L^1([0, \infty))$ plus single-point convergence to a critical point for bounded
   real-analytic trajectories (`tendsto_heavyBallFlow_of_analyticOnNhd`).

## Main declarations

- `Optimization.ode_convolution_solution_from`, `Optimization.ode_convolution_solution`,
  `Optimization.ode_convolution_integral_from`, `Optimization.ode_convolution_integral`,
  `Optimization.integral_convolution_exp_from`, `Optimization.integral_convolution_exp`.
- `Optimization.ode_regularity_linfty`, `Optimization.ode_regularity_l1_interval`,
  `Optimization.ode_regularity_integrableOn`, `Optimization.ode_regularity_tendsto_zero`,
  `Optimization.ode_regularity_integral_eq_neg`, `Optimization.exists_ode_unbounded_of_neg_lam`.
- `Optimization.IsHeavyBallFlowAB` (`_def`, `_iff`), `Optimization.IsHeavyBallFlow` (`_def`,
  `_iff`), `Optimization.IsHeavyBallFlowAB.timeRescale`,
  `Optimization.IsHeavyBallFlow.sqrtLambdaRescale`,
  `Optimization.IsHeavyBallFlow.contDiffOn_three_of_contDiff`.
- `Optimization.heavyBallEnergy` (`_def`, `_apply`),
  `Optimization.IsHeavyBallFlow.hasDerivAt_heavyBallEnergy`,
  `Optimization.IsHeavyBallFlow.heavyBallEnergy_add_integral_eq`,
  `Optimization.IsHeavyBallFlow.heavyBallEnergy_antitoneOn`,
  `Optimization.IsHeavyBallFlow.integrableOn_norm_deriv_sq_of_bddBelow`.
- `Optimization.tendsto_heavyBallFlow_of_contDiff`,
  `Optimization.tendsto_heavyBallFlow_of_analyticOnNhd`,
  `Optimization.heavyBallFlow_quadratic_exp_witness`.

## References

* Hristo Papazov, Scott Pesme, Nicolas Flammarion, *Leveraging Continuous Time to Understand
  Momentum When Training Diagonal Linear Networks*, arXiv:2403.05293 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace Optimization

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

/-! ### 1. Scalar Damped First-Order Linear ODEs -/

section ScalarDampedODE

/-- Closed-form variation-of-constants formula on $[t_0, \infty)$ for a scalar linear damped ODE
$\lambda \dot{f}(t) + f(t) + g(t) = 0$ with $\lambda \ne 0$: for all $t \ge t_0$,
$f(t) = f(t_0) e^{-(t - t_0)/\lambda} -
\frac{1}{\lambda} \int_{t_0}^t g(s) e^{-(t - s)/\lambda}\,ds$. -/
theorem ode_convolution_solution_from {lam t₀ : ℝ} (hlam : lam ≠ 0) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (deriv f t) t) (hg : ContinuousOn g (Ici t₀))
    (hode : ∀ t ≥ t₀, lam * deriv f t + f t + g t = 0) {t : ℝ} (ht : t₀ ≤ t) :
    f t = f t₀ * Real.exp (-(t - t₀) / lam) -
      (1 / lam) * ∫ s in t₀..t, g s * Real.exp (-(t - s) / lam) := by
  have hF_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt (fun x ↦ f x * Real.exp (x / lam))
      (-(1 / lam) * g s * Real.exp (s / lam)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (x / lam)) (Real.exp (s / lam) * (1 / lam)) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).div_const lam).exp
    refine ((hf s hs.1).mul hexp).congr_deriv ?_
    have hfd : deriv f s = -(f s + g s) / lam :=
      eq_div_of_mul_eq hlam (by linarith [hode s hs.1])
    rw [hfd]; field_simp; ring
  have hF'_int : IntervalIntegrable
      (fun s ↦ -(1 / lam) * g s * Real.exp (s / lam)) volume t₀ t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact (continuousOn_const.mul (hg.mono Icc_subset_Ici_self)).mul
        (Real.continuous_exp.comp (continuous_id.div_const lam)).continuousOn)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hF_deriv s (Ioo_subset_Icc_self hs)) hF'_int
  have hfactor : (∫ s in t₀..t, -(1 / lam) * g s * Real.exp (s / lam)) * Real.exp (-t / lam) =
      -(1 / lam) * ∫ s in t₀..t, g s * Real.exp (-(t - s) / lam) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp_eq : Real.exp (s / lam) * Real.exp (-t / lam) = Real.exp (-(t - s) / lam) := by
      rw [← Real.exp_add]; congr 1; ring
    calc -(1 / lam) * g s * Real.exp (s / lam) * Real.exp (-t / lam)
        = -(1 / lam) * (g s * (Real.exp (s / lam) * Real.exp (-t / lam))) := by ring
      _ = -(1 / lam) * (g s * Real.exp (-(t - s) / lam)) := by rw [hexp_eq]
  have hmul := congrArg (· * Real.exp (-t / lam)) hint
  have h1 : f t * Real.exp (t / lam) * Real.exp (-t / lam) = f t := by
    rw [mul_assoc, ← Real.exp_add, show t / lam + -t / lam = 0 by ring, Real.exp_zero, mul_one]
  have h2 : f t₀ * Real.exp (t₀ / lam) * Real.exp (-t / lam) =
      f t₀ * Real.exp (-(t - t₀) / lam) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfactor, sub_mul, h1, h2] at hmul; linarith

/-- Closed-form variation-of-constants formula on $[0, \infty)$ for a scalar linear damped ODE
$\lambda \dot{f}(t) + f(t) + g(t) = 0$ with $\lambda \ne 0$. -/
theorem ode_convolution_solution {lam : ℝ} (hlam : lam ≠ 0) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hg : ContinuousOn g (Ici 0))
    (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 * Real.exp (-t / lam) -
      (1 / lam) * ∫ s in (0 : ℝ)..t, g s * Real.exp (-(t - s) / lam) := by
  simpa using ode_convolution_solution_from hlam hf hg hode ht

/-- Integrated representation on $[t_0, T]$ for $\lambda \dot{f}(t) + f(t) + g(t) = 0$ with
$\lambda \ne 0$:
$\int_{t_0}^T f(t)\,dt = \lambda f(t_0)(1 - e^{-(T - t_0)/\lambda}) -
\int_{t_0}^T g(t)(1 - e^{-(T - t)/\lambda})\,dt$. -/
theorem ode_convolution_integral_from {lam t₀ : ℝ} (hlam : lam ≠ 0) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (deriv f t) t) (hg : ContinuousOn g (Ici t₀))
    (hode : ∀ t ≥ t₀, lam * deriv f t + f t + g t = 0) {T : ℝ} (hT : t₀ ≤ T) :
    ∫ t in t₀..T, f t =
      lam * f t₀ * (1 - Real.exp (-(T - t₀) / lam)) -
        ∫ t in t₀..T, g t * (1 - Real.exp (-(T - t) / lam)) := by
  have hf_cont : ContinuousOn f (Ici t₀) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume t₀ T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact hf_cont.mono Icc_subset_Ici_self)
  have hg_int : IntervalIntegrable g volume t₀ T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact hg.mono Icc_subset_Ici_self)
  have hge_int : IntervalIntegrable (fun t ↦ g t * Real.exp (-(T - t) / lam)) volume t₀ T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT]
      exact (hg.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp
        ((continuous_const.sub continuous_id).neg.div_const lam)).continuousOn)
  have hf'_int : IntervalIntegrable (fun t ↦ -(f t + g t) / lam) volume t₀ T := by
    rw [show (fun t ↦ -(f t + g t) / lam) = fun t ↦ -(1 / lam) * (f t + g t) by ext t; ring]
    exact (hf_int.add hg_int).const_mul (-(1 / lam))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (hf_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hf t ht.1.le).congr_deriv
      (eq_div_of_mul_eq hlam (by linarith [hode t ht.1.le]) : deriv f t = _))
    hf'_int
  have hftc_rew : ∫ t in t₀..T, -(f t + g t) / lam =
      -(1 / lam) * ((∫ t in t₀..T, f t) + ∫ t in t₀..T, g t) := by
    rw [← intervalIntegral.integral_add hf_int hg_int, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hftc_rew] at hftc
  have hsum_eq : (∫ t in t₀..T, f t) + ∫ t in t₀..T, g t = lam * f t₀ - lam * f T := by
    have hmul := congrArg (fun x ↦ -lam * x) hftc
    have : -lam * (-(1 / lam) * ((∫ t in t₀..T, f t) + ∫ t in t₀..T, g t)) =
        (∫ t in t₀..T, f t) + ∫ t in t₀..T, g t := by field_simp
    linarith
  have hlam_sol : lam * f T =
      lam * f t₀ * Real.exp (-(T - t₀) / lam) - ∫ t in t₀..T, g t * Real.exp (-(T - t) / lam) := by
    have hmul := congrArg (lam * ·) (ode_convolution_solution_from hlam hf hg hode hT)
    have : lam * (f t₀ * Real.exp (-(T - t₀) / lam) -
        (1 / lam) * ∫ s in t₀..T, g s * Real.exp (-(T - s) / lam)) =
      lam * f t₀ * Real.exp (-(T - t₀) / lam) -
        ∫ s in t₀..T, g s * Real.exp (-(T - s) / lam) := by field_simp
    linarith
  have hsplit : ∫ t in t₀..T, g t * (1 - Real.exp (-(T - t) / lam)) =
      (∫ t in t₀..T, g t) - ∫ t in t₀..T, g t * Real.exp (-(T - t) / lam) := by
    rw [← intervalIntegral.integral_sub hg_int hge_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith

/-- Integrated representation on $[0, T]$ for $\lambda \dot{f}(t) + f(t) + g(t) = 0$ with
$\lambda \ne 0$. -/
theorem ode_convolution_integral {lam : ℝ} (hlam : lam ≠ 0) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hg : ContinuousOn g (Ici 0))
    (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, f t =
      lam * f 0 * (1 - Real.exp (-T / lam)) -
        ∫ t in (0 : ℝ)..T, g t * (1 - Real.exp (-(T - t) / lam)) := by
  simpa using ode_convolution_integral_from hlam hf hg hode hT

/-- Iterated exponential convolution kernel identity on $[t_0, T]$ for any function `g`
continuous on $[t_0, \infty)$ and $\lambda \ne 0$:
$\int_{t_0}^T \left(\int_{t_0}^t g(s) e^{-(t - s)/\lambda}\,ds\right) dt =
\lambda \int_{t_0}^T g(t) (1 - e^{-(T - t)/\lambda})\,dt$. -/
theorem integral_convolution_exp_from {lam t₀ : ℝ} (hlam : lam ≠ 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici t₀)) {T : ℝ} (hT : t₀ ≤ T) :
    ∫ t in t₀..T, (∫ s in t₀..t, g s * Real.exp (-(t - s) / lam)) =
      lam * ∫ t in t₀..T, g t * (1 - Real.exp (-(T - t) / lam)) := by
  let GExt : ℝ → ℝ := fun s ↦ g (max t₀ s) * Real.exp (s / lam)
  have hGExt : Continuous GExt :=
    (hg.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left t₀ s).mul
      (Real.continuous_exp.comp (continuous_id.div_const lam))
  let f : ℝ → ℝ := fun t ↦ -(1 / lam) * Real.exp (-t / lam) * ∫ s in t₀..t, GExt s
  have hf_deriv_at : ∀ t ≥ t₀, HasDerivAt f (-(f t + g t) / lam) t := fun t ht ↦ by
    have hI := intervalIntegral.integral_hasDerivAt_right (hGExt.intervalIntegrable t₀ t)
      (hGExt.stronglyMeasurableAtFilter volume (𝓝 t)) hGExt.continuousAt
    have h1 : HasDerivAt (fun x ↦ -x / lam) (-1 / lam) t := by
      simpa [neg_div] using ((hasDerivAt_id' t).neg).div_const lam
    refine ((h1.exp.const_mul (-(1 / lam))).mul hI).congr_deriv ?_
    have hG_eq : Real.exp (-t / lam) * GExt t = g t := by
      dsimp [GExt]; rw [max_eq_right ht, ← mul_assoc, mul_comm (Real.exp (-t / lam)), mul_assoc,
        ← Real.exp_add, show -t / lam + t / lam = 0 by ring, Real.exp_zero, mul_one]
    dsimp [f]; rw [← hG_eq]; field_simp; ring
  have hf : ∀ t ≥ t₀, HasDerivAt f (deriv f t) t :=
    fun t ht ↦ (hf_deriv_at t ht).differentiableAt.hasDerivAt
  have hode : ∀ t ≥ t₀, lam * deriv f t + f t + g t = 0 := fun t ht ↦ by
    rw [(hf_deriv_at t ht).deriv]; field_simp; ring
  have hf0 : f t₀ = 0 := by simp [f]
  have hsol : ∀ t ∈ uIcc t₀ T, ∫ s in t₀..t, g s * Real.exp (-(t - s) / lam) = -lam * f t := by
    intro t ht; rw [uIcc_of_le hT] at ht
    have h := ode_convolution_solution_from hlam hf hg hode ht.1
    rw [hf0, zero_mul, zero_sub] at h
    have hmul := congrArg (-lam * ·) h
    have : -lam * -(1 / lam * ∫ s in t₀..t, g s * Real.exp (-(t - s) / lam)) =
        ∫ s in t₀..t, g s * Real.exp (-(t - s) / lam) := by field_simp
    linarith
  rw [intervalIntegral.integral_congr hsol, intervalIntegral.integral_const_mul,
    ode_convolution_integral_from hlam hf hg hode hT, hf0]
  ring

/-- Iterated exponential convolution kernel identity on $[0, T]$ for any function `g`
continuous on $[0, \infty)$ and $\lambda \ne 0$. -/
theorem integral_convolution_exp {lam : ℝ} (hlam : lam ≠ 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, g s * Real.exp (-(t - s) / lam)) =
      lam * ∫ t in (0 : ℝ)..T, g t * (1 - Real.exp (-(T - t) / lam)) := by
  simpa using integral_convolution_exp_from hlam hg hT

private lemma abs_ode_solution_le_convolution {lam : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hf0 : f 0 = 0)
    (hg : ContinuousOn g (Ici 0)) (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    |f t| ≤ (1 / lam) * ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam) := by
  have hsol := ode_convolution_solution hlam.ne' hf hg hode ht
  rw [hf0, zero_mul, zero_sub] at hsol
  rw [hsol, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hlam)]
  gcongr
  have hint_abs :
      ∫ s in (0 : ℝ)..t, |g s * Real.exp (-(t - s) / lam)| =
        ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [← hint_abs]
  exact intervalIntegral.abs_integral_le_integral_abs ht

/-- $L^\infty$ stability for $\lambda \dot{f} + f + g = 0$ with $f(0) = 0$ and $\lambda > 0$: if
$|g(t)| \le M$ for all $t \ge 0$, then $|f(t)| \le M$ for all $t \ge 0$. -/
theorem ode_regularity_linfty {lam M : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hf0 : f 0 = 0)
    (hg : ContinuousOn g (Ici 0)) (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0)
    (hM : ∀ t ≥ 0, |g t| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    |f t| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0 le_rfl)
  have hexp_cont : Continuous fun s ↦ Real.exp (-(t - s) / lam) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const lam)
  have h1_int : IntervalIntegrable (fun s ↦ |g s| * Real.exp (-(t - s) / lam)) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]; exact (hg.norm.mono Icc_subset_Ici_self).mul hexp_cont.continuousOn)
  have h2_int : IntervalIntegrable (fun s ↦ M * Real.exp (-(t - s) / lam)) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]; exact continuousOn_const.mul hexp_cont.continuousOn)
  have hmono : ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam) ≤
      ∫ s in (0 : ℝ)..t, M * Real.exp (-(t - s) / lam) :=
    intervalIntegral.integral_mono_on ht h1_int h2_int fun s hs ↦
      mul_le_mul_of_nonneg_right (hM s hs.1) (Real.exp_pos _).le
  have hexp_int : ∫ s in (0 : ℝ)..t, M * Real.exp (-(t - s) / lam) =
      M * lam * (1 - Real.exp (-t / lam)) := by
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ M * lam * Real.exp (-(t - x) / lam))
        (M * Real.exp (-(t - s) / lam)) s := fun s ↦ by
      have hlin : HasDerivAt (fun x ↦ -(t - x) / lam) (1 / lam) s :=
        ((((hasDerivAt_const s t).sub (hasDerivAt_id' s)).neg).congr_deriv (by ring)).div_const lam
      exact (hlin.exp.const_mul (M * lam)).congr_deriv (by have := hlam.ne'; field_simp)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hderiv s) h2_int
    rw [hftc, sub_self, neg_zero, zero_div, Real.exp_zero, sub_zero]; ring
  calc |f t|
      ≤ (1 / lam) * ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam) :=
        abs_ode_solution_le_convolution hlam hf hf0 hg hode ht
    _ ≤ (1 / lam) * ∫ s in (0 : ℝ)..t, M * Real.exp (-(t - s) / lam) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = M * (1 - Real.exp (-t / lam)) := by rw [hexp_int]; have := hlam.ne'; field_simp
    _ ≤ M := by linarith [mul_nonneg hM0 (Real.exp_pos (-t / lam)).le]

/-- Finite-horizon $L^1$ bound for $\lambda \dot{f} + f + g = 0$ with $f(0) = 0$ and $\lambda > 0$:
for all $T \ge 0$, $\int_0^T |f(t)|\,dt \le \int_0^T |g(t)|\,dt$. -/
theorem ode_regularity_l1_interval {lam : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hf0 : f 0 = 0)
    (hg : ContinuousOn g (Ici 0)) (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, |f t| ≤ ∫ t in (0 : ℝ)..T, |g t| := by
  have hf_cont : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hg_abs : ContinuousOn (fun s ↦ |g s|) (Ici 0) := continuous_abs.comp_continuousOn hg
  have hf_abs_int : IntervalIntegrable (fun t ↦ |f t|) volume 0 T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT]; exact (continuous_abs.comp_continuousOn hf_cont).mono Icc_subset_Ici_self)
  have hg_abs_int : IntervalIntegrable (fun t ↦ |g t|) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact hg_abs.mono Icc_subset_Ici_self)
  let GExt : ℝ → ℝ := fun s ↦ |g (max 0 s)| * Real.exp (s / lam)
  have hGExt : Continuous GExt :=
    (hg_abs.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s).mul
      (Real.continuous_exp.comp (continuous_id.div_const lam))
  have hconv_cont : ContinuousOn
      (fun t ↦ (1 / lam) * ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam)) (Icc 0 T) := by
    have hcont_ext : Continuous
        (fun t ↦ (1 / lam) * Real.exp (-t / lam) * ∫ s in (0 : ℝ)..t, GExt s) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const lam))).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hGExt.intervalIntegrable a b) 0)
    refine hcont_ext.continuousOn.congr fun t ht ↦ ?_
    change (1 / lam) * ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam) =
      (1 / lam) * Real.exp (-t / lam) * ∫ s in (0 : ℝ)..t, GExt s
    rw [mul_assoc, ← intervalIntegral.integral_const_mul (Real.exp (-t / lam))]
    refine congrArg ((1 / lam) * ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht.1] at hs
    dsimp [GExt]; rw [max_eq_right hs.1, ← mul_assoc, mul_comm (Real.exp (-t / lam)), mul_assoc,
      ← Real.exp_add]; congr 2; ring
  have hconv_int : IntervalIntegrable
      (fun t ↦ (1 / lam) * ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam)) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT])
  have hstep1 := intervalIntegral.integral_mono_on hT hf_abs_int hconv_int fun t ht ↦
    abs_ode_solution_le_convolution hlam hf hf0 hg hode ht.1
  have hstep2 :
      ∫ t in (0 : ℝ)..T, ((1 / lam) * ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-(t - s) / lam)) =
      ∫ t in (0 : ℝ)..T, |g t| * (1 - Real.exp (-(T - t) / lam)) := by
    rw [intervalIntegral.integral_const_mul, integral_convolution_exp hlam.ne' hg_abs hT]
    have := hlam.ne'; field_simp
  have hge_int : IntervalIntegrable
      (fun t ↦ |g t| * (1 - Real.exp (-(T - t) / lam))) volume 0 T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT]
      exact (hg_abs.mono Icc_subset_Ici_self).mul (continuousOn_const.sub
        (Real.continuous_exp.comp
          ((continuous_const.sub continuous_id).neg.div_const lam)).continuousOn))
  have hstep3 : ∫ t in (0 : ℝ)..T, |g t| * (1 - Real.exp (-(T - t) / lam)) ≤
      ∫ t in (0 : ℝ)..T, |g t| :=
    intervalIntegral.integral_mono_on hT hge_int hg_abs_int fun t _ ↦ by
      nlinarith [abs_nonneg (g t), (Real.exp_pos (-(T - t) / lam)).le]
  linarith

/-- Global $L^1([0, \infty))$ integrability and norm bound for $\lambda \dot{f} + f + g = 0$ with
$f(0) = 0$ and $\lambda > 0$: if $g$ is integrable on $[0, \infty)$, then $f$ is integrable on
$[0, \infty)$ and $\int_{[0, \infty)} |f(t)|\,dt \le \int_{[0, \infty)} |g(t)|\,dt$. -/
theorem ode_regularity_integrableOn {lam : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hf0 : f 0 = 0)
    (hg : ContinuousOn g (Ici 0)) (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0)
    (hg_int : IntegrableOn g (Ici 0)) :
    IntegrableOn f (Ici 0) ∧ ∫ t in Ici (0 : ℝ), |f t| ≤ ∫ t in Ici (0 : ℝ), |g t| := by
  have hf_cont : ContinuousOn f (Ici 0) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hf_loc : ∀ T : ℝ, IntegrableOn f (Ioc 0 T) := fun T ↦ by
    rcases le_or_gt 0 T with hT | hT
    · exact (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.mpr hT.le)]; exact integrableOn_empty
  have hg_lim := intervalIntegral_tendsto_integral_Ioi 0
    (hg_int.mono_set Ioi_subset_Ici_self).norm tendsto_id
  obtain ⟨B, hB⟩ := hg_lim.isBoundedUnder_le
  have hf_ioi : IntegrableOn f (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 hf_loc tendsto_id
      (by
        filter_upwards [eventually_ge_atTop (0 : ℝ), hB] with T hT hBT
        exact (ode_regularity_l1_interval hlam hf hf0 hg hode hT).trans
          (by simpa [Real.norm_eq_abs] using hBT))
  have hf_ici : IntegrableOn f (Ici 0) := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨hf_ici, ?_⟩
  have hf_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, |f t|) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), |f t|)) := by
    simpa [Real.norm_eq_abs] using intervalIntegral_tendsto_integral_Ioi 0 hf_ioi.norm tendsto_id
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  refine le_of_tendsto_of_tendsto hf_lim (by simpa [Real.norm_eq_abs] using hg_lim) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact ode_regularity_l1_interval hlam hf hf0 hg hode hT

/-- Decay at infinity for $\lambda \dot{f} + f + g = 0$ with $f(0) = 0$ and $\lambda > 0$: if $g$
is integrable on $[0, \infty)$, then both $f(t)$ and the convolution integral
$\int_0^t g(s) e^{-(t - s)/\lambda}\,ds$ converge to $0$ as $t \to \infty$. -/
theorem ode_regularity_tendsto_zero {lam : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hf0 : f 0 = 0)
    (hg : ContinuousOn g (Ici 0)) (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0)
    (hg_int : IntegrableOn g (Ici 0)) :
    Tendsto f atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s * Real.exp (-(t - s) / lam)) atTop (𝓝 0) := by
  have hg_lim : Tendsto (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, |g s|) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), |g s|)) := by
    simpa [Real.norm_eq_abs] using intervalIntegral_tendsto_integral_Ioi 0
      (hg_int.mono_set Ioi_subset_Ici_self).norm tendsto_id
  have hg_half_lim : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(t / 2), |g s|) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), |g s|)) :=
    (hg_lim.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-t / (2 * lam))) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by positivity : 0 < 2 * lam))).congr
      fun t ↦ by simp only [Function.comp_apply, id_eq, neg_div]
  have hupper_zero : Tendsto (fun t : ℝ ↦
      Real.exp (-t / (2 * lam)) * (∫ s in (0 : ℝ)..(t / 2), |g s|) +
        ((∫ s in (0 : ℝ)..t, |g s|) - ∫ s in (0 : ℝ)..(t / 2), |g s|)) atTop (𝓝 0) := by
    simpa using (hexp_zero.mul hg_half_lim).add (hg_lim.sub hg_half_lim)
  have hconv_zero :
      Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s * Real.exp (-(t - s) / lam)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper_zero)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    have hge_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun s ↦ g s * Real.exp (-(t - s) / lam)) volume a b := fun a b ha hab ↦
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hab]
        exact (hg.mono fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1).mul (Real.continuous_exp.comp
          ((continuous_const.sub continuous_id).neg.div_const lam)).continuousOn)
    have hg_abs_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun s ↦ |g s|) volume a b := fun a b ha hab ↦
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hab]
        exact (continuous_abs.comp_continuousOn hg).mono fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1)
    have ht2 : 0 ≤ t / 2 := by linarith
    have ht2_le : t / 2 ≤ t := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hge_int 0 (t / 2) le_rfl ht2)
      (hge_int (t / 2) t ht2 ht2_le)]
    have hleft : |∫ s in (0 : ℝ)..(t / 2), g s * Real.exp (-(t - s) / lam)| ≤
        Real.exp (-t / (2 * lam)) * ∫ s in (0 : ℝ)..(t / 2), |g s| := by
      calc |∫ s in (0 : ℝ)..(t / 2), g s * Real.exp (-(t - s) / lam)|
          ≤ ∫ s in (0 : ℝ)..(t / 2), |g s * Real.exp (-(t - s) / lam)| :=
            intervalIntegral.abs_integral_le_integral_abs ht2
        _ ≤ ∫ s in (0 : ℝ)..(t / 2), |g s| * Real.exp (-t / (2 * lam)) :=
            intervalIntegral.integral_mono_on ht2 (hge_int 0 (t / 2) le_rfl ht2).norm
              ((hg_abs_int 0 (t / 2) le_rfl ht2).mul_const _) fun s hs ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
                have hle := div_le_div_of_nonneg_right (by linarith [hs.2] : -(t - s) ≤ -(t / 2))
                  hlam.le
                exact hle.trans_eq (by ring)
        _ = Real.exp (-t / (2 * lam)) * ∫ s in (0 : ℝ)..(t / 2), |g s| := by
            rw [intervalIntegral.integral_mul_const, mul_comm]
    have hright : |∫ s in (t / 2)..t, g s * Real.exp (-(t - s) / lam)| ≤
        (∫ s in (0 : ℝ)..t, |g s|) - ∫ s in (0 : ℝ)..(t / 2), |g s| := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_abs_int 0 (t / 2) le_rfl ht2) (hg_abs_int (t / 2) t ht2 ht2_le)
      calc |∫ s in (t / 2)..t, g s * Real.exp (-(t - s) / lam)|
          ≤ ∫ s in (t / 2)..t, |g s * Real.exp (-(t - s) / lam)| :=
            intervalIntegral.abs_integral_le_integral_abs ht2_le
        _ ≤ ∫ s in (t / 2)..t, |g s| :=
            intervalIntegral.integral_mono_on ht2_le (hge_int (t / 2) t ht2 ht2_le).norm
              (hg_abs_int (t / 2) t ht2 ht2_le) fun s hs ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                have hexp_le : Real.exp (-(t - s) / lam) ≤ 1 := by
                  rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr
                    (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hlam.le)
                nlinarith [abs_nonneg (g s)]
        _ = (∫ s in (0 : ℝ)..t, |g s|) - ∫ s in (0 : ℝ)..(t / 2), |g s| := by linarith
    exact (abs_add_le _ _).trans (add_le_add hleft hright)
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    have hneg0 : Tendsto (fun t ↦ -(1 / lam) * ∫ s in (0 : ℝ)..t, g s * Real.exp (-(t - s) / lam))
        atTop (𝓝 0) := by simpa using hconv_zero.const_mul (-(1 / lam))
    refine hneg0.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsol := ode_convolution_solution hlam.ne' hf hg hode ht
    rw [hf0, zero_mul, zero_sub] at hsol; linarith
  exact ⟨hf_zero, hconv_zero⟩

/-- Total integral identity for $\lambda \dot{f} + f + g = 0$ with $f(0) = 0$ and $\lambda > 0$: if
$g$ is integrable on $[0, \infty)$, then
$\int_{[0, \infty)} f(t)\,dt = -\int_{[0, \infty)} g(t)\,dt$ and
$\lim_{T \to \infty} \int_0^T g(t)(1 - e^{-(T - t)/\lambda})\,dt = \int_{[0, \infty)} g(t)\,dt$.
-/
theorem ode_regularity_integral_eq_neg {lam : ℝ} (hlam : 0 < lam) {f g : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t) (hf0 : f 0 = 0)
    (hg : ContinuousOn g (Ici 0)) (hode : ∀ t ≥ 0, lam * deriv f t + f t + g t = 0)
    (hg_int : IntegrableOn g (Ici 0)) :
    ∫ t in Ici (0 : ℝ), f t = -∫ t in Ici (0 : ℝ), g t ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, g t * (1 - Real.exp (-(T - t) / lam)))
        atTop (𝓝 (∫ t in Ici (0 : ℝ), g t)) := by
  have hf_ici := (ode_regularity_integrableOn hlam hf hf0 hg hode hg_int).1
  have hzero := ode_regularity_tendsto_zero hlam hf hf0 hg hode hg_int
  have hf_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (∫ t in Ici (0 : ℝ), f t)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0 (hf_ici.mono_set Ioi_subset_Ici_self) tendsto_id
  have hg_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g t) atTop
      (𝓝 (∫ t in Ici (0 : ℝ), g t)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0 (hg_int.mono_set Ioi_subset_Ici_self) tendsto_id
  have hkern_lim : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, g t * (1 - Real.exp (-(T - t) / lam)))
      atTop (𝓝 (∫ t in Ici (0 : ℝ), g t)) := by
    have hdiff : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, g t) -
        ∫ s in (0 : ℝ)..T, g s * Real.exp (-(T - s) / lam))
        atTop (𝓝 (∫ t in Ici (0 : ℝ), g t)) := by simpa using hg_lim.sub hzero.2
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hg_i : IntervalIntegrable g volume 0 T :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact hg.mono Icc_subset_Ici_self)
    have hge_i : IntervalIntegrable (fun s ↦ g s * Real.exp (-(T - s) / lam)) volume 0 T :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hT]
        exact (hg.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp
          ((continuous_const.sub continuous_id).neg.div_const lam)).continuousOn)
    rw [← intervalIntegral.integral_sub hg_i hge_i]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hf_neg_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop
      (𝓝 (-∫ t in Ici (0 : ℝ), g t)) := by
    refine hkern_lim.neg.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hint := ode_convolution_integral hlam.ne' hf hg hode hT
    rw [hf0] at hint; linarith
  exact ⟨tendsto_nhds_unique hf_lim hf_neg_lim, hkern_lim⟩

/-- Sharpness of $\lambda > 0$: when $\lambda = -1 < 0$, $f(t) = e^t - 1$ and $g(t) = 1$
satisfy $f(0) = 0$, $|g(t)| \le 1$, and $\lambda \dot{f}(t) + f(t) + g(t) = 0$ for all
$t \ge 0$, yet $f$ is unbounded on $[0, \infty)$. -/
theorem exists_ode_unbounded_of_neg_lam :
    ∃ (lam : ℝ) (f g : ℝ → ℝ),
      lam < 0 ∧ f 0 = 0 ∧ ContinuousOn g (Ici 0) ∧
        (∀ t ≥ 0, |g t| ≤ 1) ∧
        (∀ t ≥ 0, HasDerivAt f (deriv f t) t) ∧
        (∀ t ≥ 0, lam * deriv f t + f t + g t = 0) ∧
        ¬ ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t - 1
  let g : ℝ → ℝ := fun _ ↦ 1
  refine ⟨-1, f, g, by norm_num, by simp [f], continuousOn_const, fun t _ ↦ by simp [g],
    fun t _ ↦ ((Real.hasDerivAt_exp t).sub_const 1).differentiableAt.hasDerivAt,
    fun t _ ↦ by rw [((Real.hasDerivAt_exp t).sub_const 1).deriv]; dsimp [f, g]; ring, ?_⟩
  rintro ⟨M, hM⟩
  let t : ℝ := max 0 (M + 1)
  have hexp := Real.add_one_le_exp t
  have hft := hM t (le_max_left 0 (M + 1))
  rw [abs_of_nonneg (by dsimp [f]; linarith [le_max_left 0 (M + 1)])] at hft
  dsimp [f] at hft; linarith [le_max_right 0 (M + 1)]

end ScalarDampedODE

/-! ### 2. Heavy-Ball Flow, Time Reparametrisation, and Smoothness Bootstrap -/

section HeavyBallFlowDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-parameter heavy-ball flow equation $a \ddot{w}(t) + b \dot{w}(t) + G(w(t)) = 0$ for all
$t \ge 0$ along a $C^2$ trajectory $w : \mathbb{R} \to E$. -/
def IsHeavyBallFlowAB (G : E → E) (a b : ℝ) (w : ℝ → E) : Prop :=
  ContDiff ℝ 2 w ∧ ∀ t ≥ 0, a • deriv (deriv w) t + b • deriv w t + G (w t) = 0

theorem isHeavyBallFlowAB_def (G : E → E) (a b : ℝ) (w : ℝ → E) :
    IsHeavyBallFlowAB G a b w ↔
      ContDiff ℝ 2 w ∧ ∀ t ≥ 0, a • deriv (deriv w) t + b • deriv w t + G (w t) = 0 := by
  rfl

@[simp, grind =]
theorem isHeavyBallFlowAB_iff (G : E → E) (a b : ℝ) (w : ℝ → E) :
    IsHeavyBallFlowAB G a b w ↔
      ContDiff ℝ 2 w ∧ ∀ t ≥ 0, a • deriv (deriv w) t + b • deriv w t + G (w t) = 0 := by
  rfl

/-- Single-parameter heavy-ball flow equation $\lambda \ddot{w}(t) + \dot{w}(t) + G(w(t)) = 0$
for all $t \ge 0$ along a $C^2$ trajectory $w : \mathbb{R} \to E$. -/
def IsHeavyBallFlow (G : E → E) (lam : ℝ) (w : ℝ → E) : Prop :=
  IsHeavyBallFlowAB G lam 1 w

theorem isHeavyBallFlow_def (G : E → E) (lam : ℝ) (w : ℝ → E) :
    IsHeavyBallFlow G lam w ↔ IsHeavyBallFlowAB G lam 1 w := by rfl

@[simp, grind =]
theorem isHeavyBallFlow_iff (G : E → E) (lam : ℝ) (w : ℝ → E) :
    IsHeavyBallFlow G lam w ↔
      ContDiff ℝ 2 w ∧ ∀ t ≥ 0, lam • deriv (deriv w) t + deriv w t + G (w t) = 0 := by
  simp [IsHeavyBallFlow, isHeavyBallFlowAB_iff]

private lemma differentiable_of_contDiff_two {w : ℝ → E} (hw : ContDiff ℝ 2 w) :
    Differentiable ℝ w ∧ Differentiable ℝ (deriv w) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) w := hw
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma deriv_comp_const_mul (w : ℝ → E) (hw : Differentiable ℝ w) (c t : ℝ) :
    deriv (fun s ↦ w (c * s)) t = c • deriv w (c * t) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  exact ((hw (c * t)).hasDerivAt.scomp t h1).deriv

private lemma deriv_deriv_comp_const_mul (w : ℝ → E) (hw : ContDiff ℝ 2 w) (c t : ℝ) :
    deriv (deriv (fun s ↦ w (c * s))) t = c ^ 2 • deriv (deriv w) (c * t) := by
  rcases differentiable_of_contDiff_two hw with ⟨hw1, hw2⟩
  have h1 : deriv (fun s ↦ w (c * s)) = fun s ↦ c • deriv w (c * s) :=
    funext fun s ↦ deriv_comp_const_mul w hw1 c s
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  have h2 : HasDerivAt (fun s ↦ deriv w (c * s)) (c • deriv (deriv w) (c * t)) t :=
    (hw2 (c * t)).hasDerivAt.scomp t hlin
  rw [h1]
  exact ((h2.const_smul c).congr_deriv (by rw [smul_smul, sq])).deriv

/-- Time-reparametrisation of a two-parameter heavy-ball flow: if
$a \ddot{w}(t) + b \dot{w}(t) + G(w(t)) = 0$ with $b > 0$, then $\tilde{w}(t) := w(b t)$ is a
heavy-ball flow for $G$ with parameter $\lambda = a / b^2$, $\tilde{w}(0) = w(0)$, and
$\dot{\tilde{w}}(0) = b \dot{w}(0)$. -/
theorem IsHeavyBallFlowAB.timeRescale {G : E → E} {a b : ℝ} {w : ℝ → E}
    (hw : IsHeavyBallFlowAB G a b w) (hb : 0 < b) :
    IsHeavyBallFlow G (a / b ^ 2) (fun t ↦ w (b * t)) ∧
      (fun t ↦ w (b * t)) 0 = w 0 ∧
      deriv (fun t ↦ w (b * t)) 0 = b • deriv w 0 := by
  rcases (isHeavyBallFlowAB_iff G a b w).mp hw with ⟨hsmooth, hode⟩
  have hw1 := (differentiable_of_contDiff_two hsmooth).1
  have hb_ne : b ≠ 0 := hb.ne'
  refine ⟨(isHeavyBallFlow_iff G (a / b ^ 2) _).mpr
    ⟨hsmooth.comp (contDiff_const.mul contDiff_id), ?_⟩, by simp,
    by simpa using deriv_comp_const_mul w hw1 b 0⟩
  intro t ht
  rw [deriv_comp_const_mul w hw1 b t, deriv_deriv_comp_const_mul w hsmooth b t, smul_smul]
  have hcancel : a / b ^ 2 * b ^ 2 = a := by field_simp [hb_ne]
  rw [hcancel]
  exact hode (b * t) (mul_nonneg hb.le ht)

/-- Reparametrisation of a heavy-ball flow with $\lambda > 0$ into unit inertia:
$\hat{w}(t) := w(\sqrt{\lambda}\, t)$ satisfies
$\ddot{\hat{w}}(t) + \lambda^{-1/2} \dot{\hat{w}}(t) + G(\hat{w}(t)) = 0$ for $t \ge 0$. -/
theorem IsHeavyBallFlow.sqrtLambdaRescale {G : E → E} {lam : ℝ} {w : ℝ → E}
    (hw : IsHeavyBallFlow G lam w) (hlam : 0 < lam) :
    IsHeavyBallFlowAB G 1 (1 / √lam) (fun t ↦ w (√lam * t)) := by
  rcases (isHeavyBallFlow_iff G lam w).mp hw with ⟨hsmooth, hode⟩
  have hw1 := (differentiable_of_contDiff_two hsmooth).1
  have hsqrt_pos : 0 < √lam := Real.sqrt_pos.mpr hlam
  refine (isHeavyBallFlowAB_iff G 1 (1 / √lam) _).mpr
    ⟨hsmooth.comp (contDiff_const.mul contDiff_id), ?_⟩
  intro t ht
  rw [one_smul, deriv_comp_const_mul w hw1 √lam t, deriv_deriv_comp_const_mul w hsmooth √lam t,
    Real.sq_sqrt hlam.le, smul_smul]
  have hcancel : (1 / √lam) * √lam = 1 := by field_simp [hsqrt_pos.ne']
  rw [hcancel, one_smul]
  exact hode (√lam * t) (mul_nonneg hsqrt_pos.le ht)

/-- Regularity bootstrap: if $w$ is a heavy-ball flow for a $C^1$ vector field $G$ with
$\lambda > 0$, then $w$ is of class $C^3$ on $(0, \infty)$. -/
theorem IsHeavyBallFlow.contDiffOn_three_of_contDiff {G : E → E} {lam : ℝ} {w : ℝ → E}
    (hw : IsHeavyBallFlow G lam w) (hlam : 0 < lam) (hG : ContDiff ℝ 1 G) :
    ContDiffOn ℝ 3 w (Ioi 0) := by
  rcases (isHeavyBallFlow_iff G lam w).mp hw with ⟨hsmooth, hode⟩
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) w := hsmooth
  have hw2 := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  have hw_c1 : ContDiff ℝ 1 w := hsmooth.of_le (by norm_num)
  have hrhs_c1 : ContDiff ℝ 1 (fun t ↦ (-lam⁻¹) • (deriv w t + G (w t))) :=
    (hw2.2.2.add (hG.comp hw_c1)).const_smul (-lam⁻¹)
  have hddw_c1 : ContDiffOn ℝ 1 (deriv (deriv w)) (Ioi 0) :=
    hrhs_c1.contDiffOn.congr fun t ht ↦ by
      have h0 := hode t (le_of_lt ht)
      have hsub : lam • deriv (deriv w) t = -(deriv w t + G (w t)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h0)
      rw [neg_smul, ← smul_neg, ← hsub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have hdw_c2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) (deriv w) (Ioi 0) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨(differentiable_of_contDiff_two hsmooth).2.differentiableOn, by simp, hddw_c1⟩
  have h3 : ContDiffOn ℝ ((2 : ℕ∞ω) + 1) w (Ioi 0) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hw2.1.differentiableOn, by simp, hdw_c2⟩
  exact h3

end HeavyBallFlowDef

/-! ### 3. Mechanical Energy Dissipation -/

section MechanicalEnergy

/-- Mechanical Lyapunov energy along a curve $w : \mathbb{R} \to E$:
$\mathcal{E}_{F, \lambda, w}(t) = F(w(t)) + \frac{\lambda}{2} \|\dot{w}(t)\|^2$. -/
noncomputable def heavyBallEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (w : ℝ → E) : ℝ → ℝ :=
  fun t ↦ F (w t) + (lam / 2) * ‖deriv w t‖ ^ 2

theorem heavyBallEnergy_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (w : ℝ → E) :
    heavyBallEnergy F lam w = fun t ↦ F (w t) + (lam / 2) * ‖deriv w t‖ ^ 2 := by rfl

@[simp, grind =]
theorem heavyBallEnergy_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (lam : ℝ) (w : ℝ → E) (t : ℝ) :
    heavyBallEnergy F lam w t = F (w t) + (lam / 2) * ‖deriv w t‖ ^ 2 := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along a heavy-ball flow for a Riesz gradient field $G$ of $F$, the mechanical energy has
exact derivative $\frac{d}{dt}\mathcal{E}_{F,\lambda,w}(t) = -\|\dot{w}(t)\|^2$ for $t \ge 0$. -/
theorem IsHeavyBallFlow.hasDerivAt_heavyBallEnergy {F : E → ℝ} {G : E → E} {lam : ℝ} {w : ℝ → E}
    (hw : IsHeavyBallFlow G lam w) (hgrad : ∀ t ≥ 0, HasGradientAt F (G (w t)) (w t))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (heavyBallEnergy F lam w) (-‖deriv w t‖ ^ 2) t := by
  rcases (isHeavyBallFlow_iff G lam w).mp hw with ⟨hsmooth, hode⟩
  rcases differentiable_of_contDiff_two hsmooth with ⟨hw1, hw2⟩
  have hF : HasDerivAt (fun s ↦ F (w s)) ⟪G (w t), deriv w t⟫_ℝ t := by
    have hcomp := (hgrad t ht).hasFDerivAt.comp_hasDerivAt t (hw1 t).hasDerivAt
    refine hcomp.congr_deriv ?_
    exact InnerProductSpace.toDual_apply_apply
  have hnormSq :
      HasDerivAt (fun s ↦ ‖deriv w s‖ ^ 2) (2 * ⟪deriv (deriv w) t, deriv w t⟫_ℝ) t := by
    have hinner := ((hw2 t).hasDerivAt).inner ℝ ((hw2 t).hasDerivAt)
    refine (hinner.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])).congr_deriv ?_
    rw [real_inner_comm]; ring
  have hcomb := hF.add (hnormSq.const_mul (lam / 2))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [heavyBallEnergy_apply])).congr_deriv ?_
  have hode_t : lam • deriv (deriv w) t + G (w t) = -deriv w t := by
    have h0 := hode t ht
    rw [add_right_comm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  calc ⟪G (w t), deriv w t⟫_ℝ + lam / 2 * (2 * ⟪deriv (deriv w) t, deriv w t⟫_ℝ)
      = lam * ⟪deriv (deriv w) t, deriv w t⟫_ℝ + ⟪G (w t), deriv w t⟫_ℝ := by ring
    _ = ⟪lam • deriv (deriv w) t + G (w t), deriv w t⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left]
    _ = ⟪-deriv w t, deriv w t⟫_ℝ := by rw [hode_t]
    _ = -‖deriv w t‖ ^ 2 := by rw [inner_neg_left, real_inner_self_eq_norm_sq]

/-- Energy dissipation identity: for every $t \ge 0$,
$\mathcal{E}_{F, \lambda, w}(t) + \int_0^t \|\dot{w}(s)\|^2\,ds =
\mathcal{E}_{F, \lambda, w}(0)$. -/
theorem IsHeavyBallFlow.heavyBallEnergy_add_integral_eq {F : E → ℝ} {G : E → E} {lam : ℝ}
    {w : ℝ → E} (hw : IsHeavyBallFlow G lam w)
    (hgrad : ∀ t ≥ 0, HasGradientAt F (G (w t)) (w t)) {t : ℝ} (ht : 0 ≤ t) :
    heavyBallEnergy F lam w t + ∫ s in (0 : ℝ)..t, ‖deriv w s‖ ^ 2 =
      heavyBallEnergy F lam w 0 := by
  have hw2 := (differentiable_of_contDiff_two ((isHeavyBallFlow_iff G lam w).mp hw).1).2
  have hcontE : ContinuousOn (heavyBallEnergy F lam w) (Icc 0 t) :=
    fun s hs ↦ (hw.hasDerivAt_heavyBallEnergy hgrad hs.1).continuousAt.continuousWithinAt
  have hint_norm : IntervalIntegrable (fun s ↦ ‖deriv w s‖ ^ 2) volume 0 t :=
    (hw2.continuous.norm.pow 2).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcontE
    (fun s hs ↦ hw.hasDerivAt_heavyBallEnergy hgrad hs.1.le) hint_norm.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Antitonicity of the mechanical energy along a heavy-ball flow on $[0, \infty)$. -/
theorem IsHeavyBallFlow.heavyBallEnergy_antitoneOn {F : E → ℝ} {G : E → E} {lam : ℝ} {w : ℝ → E}
    (hw : IsHeavyBallFlow G lam w) (hgrad : ∀ t ≥ 0, HasGradientAt F (G (w t)) (w t)) :
    AntitoneOn (heavyBallEnergy F lam w) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have h1 := hw.heavyBallEnergy_add_integral_eq hgrad hs₁
  have h2 := hw.heavyBallEnergy_add_integral_eq hgrad hs₂
  have hw2 := (differentiable_of_contDiff_two ((isHeavyBallFlow_iff G lam w).mp hw).1).2
  have hint : IntervalIntegrable (fun s ↦ ‖deriv w s‖ ^ 2) volume s₁ s₂ :=
    (hw2.continuous.norm.pow 2).intervalIntegrable s₁ s₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((hw2.continuous.norm.pow 2).intervalIntegrable 0 s₁) hint
  simp only [Pi.pow_apply] at hadd
  have hnonneg : 0 ≤ ∫ s in s₁..s₂, ‖deriv w s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hle fun s _ ↦ sq_nonneg _
  linarith

private lemma integrableOn_norm_deriv_sq_of_bddBelow_on {F : E → ℝ} {G : E → E} {lam c : ℝ}
    {w : ℝ → E} (hw : IsHeavyBallFlow G lam w) (hlam : 0 ≤ lam)
    (hgrad : ∀ t ≥ 0, HasGradientAt F (G (w t)) (w t)) (hc : ∀ t ≥ 0, c ≤ F (w t)) :
    IntegrableOn (fun t ↦ ‖deriv w t‖ ^ 2) (Ici 0) volume ∧
      ∫ t in Ici (0 : ℝ), ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w 0 - c ∧
      ∀ t ≥ 0, (lam / 2) * ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w 0 - c := by
  have hw2 := (differentiable_of_contDiff_two ((isHeavyBallFlow_iff G lam w).mp hw).1).2
  have hvel_bd : ∀ t ≥ 0, (lam / 2) * ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w 0 - c := by
    intro t ht
    have hid := hw.heavyBallEnergy_add_integral_eq hgrad ht
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖deriv w s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
    have hEt : c + (lam / 2) * ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w t := by
      rw [heavyBallEnergy_apply]; linarith [hc t ht]
    linarith
  have hfin_int : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w 0 - c := by
    intro T hT
    have hid := hw.heavyBallEnergy_add_integral_eq hgrad hT
    have hET : c ≤ heavyBallEnergy F lam w T := by
      rw [heavyBallEnergy_apply]
      nlinarith [hc T hT, sq_nonneg ‖deriv w T‖]
    linarith
  have hloc : ∀ T : ℝ, IntegrableOn (fun t ↦ ‖deriv w t‖ ^ 2) (Ioc 0 T) volume := fun T ↦
    (hw2.continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hioi : IntegrableOn (fun t ↦ ‖deriv w t‖ ^ 2) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (heavyBallEnergy F lam w 0 - c)
      0 hloc tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖deriv w _‖)] using hfin_int T hT
  have hici : IntegrableOn (fun t ↦ ‖deriv w t‖ ^ 2) (Ici 0) volume := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hlim :
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ‖deriv w t‖ ^ 2) atTop
        (𝓝 (∫ t in Ici (0 : ℝ), ‖deriv w t‖ ^ 2)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0 hioi tendsto_id
  have hglobal : ∫ t in Ici (0 : ℝ), ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w 0 - c :=
    le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact hfin_int T hT)
  exact ⟨hici, hglobal, hvel_bd⟩

/-- Global $L^2([0, \infty))$ velocity dissipation and uniform kinetic energy bound when
$\lambda \ge 0$ and $F$ is bounded below by $c$. -/
theorem IsHeavyBallFlow.integrableOn_norm_deriv_sq_of_bddBelow {F : E → ℝ} {G : E → E}
    {lam c : ℝ} {w : ℝ → E} (hw : IsHeavyBallFlow G lam w) (hlam : 0 ≤ lam)
    (hgrad : ∀ t ≥ 0, HasGradientAt F (G (w t)) (w t)) (hc : ∀ x, c ≤ F x) :
    IntegrableOn (fun t ↦ ‖deriv w t‖ ^ 2) (Ici 0) volume ∧
      ∫ t in Ici (0 : ℝ), ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w 0 - c ∧
      ∀ t ≥ 0, (lam / 2) * ‖deriv w t‖ ^ 2 ≤ heavyBallEnergy F lam w 0 - c :=
  integrableOn_norm_deriv_sq_of_bddBelow_on hw hlam hgrad fun t _ ↦ hc (w t)

end MechanicalEnergy

/-! ### 4. Asymptotic Stationarity and Haraux–Jendoubi Global Convergence -/

section HarauxJendoubi

private lemma contDiff_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {n : ℕ∞ω}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (gradient F) := by
  let L : StrongDual ℝ E →L[ℝ] E :=
    { toLinearMap := (InnerProductSpace.toDual ℝ E).symm.toLinearMap
      cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
  have hlin : L ∘ fderiv ℝ F = gradient F := by
    ext x; rfl
  rw [← hlin]
  exact L.contDiff.comp (hF.fderiv_right le_rfl)

private lemma hasDerivAt_gradient_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {w : ℝ → E} (hw : ContDiff ℝ 2 w) (t : ℝ) :
    HasDerivAt (fun s ↦ gradient F (w s)) (fderiv ℝ (gradient F) (w t) (deriv w t)) t := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) F := hF
  have hg1 : ContDiff ℝ 1 (gradient F) := contDiff_gradient_of_contDiff h2
  have hg_diff : Differentiable ℝ (gradient F) := hg1.differentiable one_ne_zero
  have hw_diff := (differentiable_of_contDiff_two hw).1
  exact (hg_diff (w t)).hasFDerivAt.comp_hasDerivAt t (hw_diff t).hasDerivAt

private lemma gradient_lipschitz_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (R : ℝ) :
    ∃ L > 0, (∀ x ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ (gradient F) x‖ ≤ L) ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
        ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖ := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) F := hF
  have hg1 : ContDiff ℝ 1 (gradient F) := contDiff_gradient_of_contDiff h2
  have hcont_df : Continuous (fun x ↦ fderiv ℝ (gradient F) x) :=
    ((contDiff_one_iff_fderiv).mp hg1).2
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  have hball_sub : Metric.closedBall (0 : E) R ⊆ Metric.closedBall (0 : E) (max R 0) :=
    Metric.closedBall_subset_closedBall (le_max_left R 0)
  have hcpt : IsCompact (Metric.closedBall (0 : E) (max R 0)) :=
    isCompact_closedBall 0 (max R 0)
  have hne : (Metric.closedBall (0 : E) (max R 0)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨x₀, _, hx₀⟩ := hcpt.exists_isMaxOn hne hcont_df.norm.continuousOn
  let L : ℝ := ‖fderiv ℝ (gradient F) x₀‖ + 1
  have hL : 0 < L := by positivity
  have hbound : ∀ x ∈ Metric.closedBall (0 : E) (max R 0), ‖fderiv ℝ (gradient F) x‖ ≤ L :=
    fun x hx ↦ (hx₀ hx).trans (by linarith)
  refine ⟨L, hL, fun x hx ↦ hbound x (hball_sub hx), fun x hx y hy ↦ ?_⟩
  exact (convex_closedBall (0 : E) (max R 0)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hg1.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    hbound (hball_sub hy) (hball_sub hx)

private lemma tendsto_of_antitoneOn_bddBelow {f : ℝ → ℝ} {c : ℝ}
    (hanti : AntitoneOn f (Ici 0)) (hbdd : ∀ t ≥ 0, c ≤ f t) :
    ∃ EInf : ℝ, Tendsto f atTop (𝓝 EInf) ∧ ∀ t ≥ 0, EInf ≤ f t := by
  let S : Set ℝ := f '' Ici 0
  have hSne : S.Nonempty := ⟨f 0, 0, self_mem_Ici, rfl⟩
  have hSbdd : BddBelow S := ⟨c, fun _ ⟨t, ht, hft⟩ ↦ hft ▸ hbdd t ht⟩
  refine ⟨sInf S, ?_, fun t ht ↦ csInf_le hSbdd ⟨t, ht, rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_ici : t ∈ Ici 0 := ht₀.trans ht
  have hle1 : sInf S ≤ f t := csInf_le hSbdd ⟨t, ht_ici, rfl⟩
  have hle2 : f t ≤ f t₀ := hanti ht₀ ht_ici ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- **Bounded Trajectory Asymptotic Stationarity** (Attouch, Goudou, and Redont 2000): for a
$C^2$ potential $F$ on a finite-dimensional real inner product space $E$ and $\lambda > 0$, any
bounded heavy-ball flow trajectory $w$ for $\nabla F$ satisfies $\dot{w}(t) \to 0$,
$\nabla F(w(t)) \to 0$, and $F(w(t)) \to E_\infty$ as $t \to \infty$. -/
theorem tendsto_heavyBallFlow_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {lam : ℝ} {w : ℝ → E}
    (hlam : 0 < lam) (hF : ContDiff ℝ 2 F) (hw : IsHeavyBallFlow (gradient F) lam w)
    (hbdd : ∃ R : ℝ, ∀ t ≥ 0, ‖w t‖ ≤ R) :
    Tendsto (deriv w) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ gradient F (w t)) atTop (𝓝 0) ∧
      ∃ EInf : ℝ, Tendsto (fun t ↦ F (w t)) atTop (𝓝 EInf) := by
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hwB : ∀ t ≥ 0, w t ∈ Metric.closedBall (0 : E) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₀ t ht).trans (le_max_left R₀ 0)
  have hcpt : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR⟩
  have hF_diff : Differentiable ℝ F := hF.differentiable two_ne_zero
  have hgrad : ∀ t ≥ 0, HasGradientAt F (gradient F (w t)) (w t) :=
    fun t _ ↦ (hF_diff (w t)).hasGradientAt
  obtain ⟨xc, _, hxc⟩ := hcpt.exists_isMinOn hne hF.continuous.continuousOn
  let c : ℝ := F xc
  have hFc : ∀ t ≥ 0, c ≤ F (w t) := fun t ht ↦ hxc (hwB t ht)
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) F := hF
  have hg1 : ContDiff ℝ 1 (gradient F) := contDiff_gradient_of_contDiff h2
  obtain ⟨xg, _, hxg⟩ := hcpt.exists_isMaxOn hne hg1.continuous.norm.continuousOn
  let M₁ : ℝ := ‖gradient F xg‖
  have hM₁ : ∀ t ≥ 0, ‖gradient F (w t)‖ ≤ M₁ := fun t ht ↦ hxg (hwB t ht)
  obtain ⟨L, hL, _, hLip⟩ := gradient_lipschitz_on_closedBall hF R
  obtain ⟨hint_sq, _, hvel_bd⟩ := integrableOn_norm_deriv_sq_of_bddBelow_on hw hlam.le hgrad hFc
  let M₂ : ℝ := √(max ((heavyBallEnergy F lam w 0 - c) * (2 / lam)) 0)
  have hM₂_nn : 0 ≤ M₂ := Real.sqrt_nonneg _
  have hvel_norm : ∀ t ≥ 0, ‖deriv w t‖ ≤ M₂ := fun t ht ↦ by
    have hmul : ‖deriv w t‖ ^ 2 ≤ (heavyBallEnergy F lam w 0 - c) * (2 / lam) :=
      calc ‖deriv w t‖ ^ 2 = (lam / 2 * ‖deriv w t‖ ^ 2) * (2 / lam) := by field_simp [hlam.ne']
        _ ≤ (heavyBallEnergy F lam w 0 - c) * (2 / lam) :=
          mul_le_mul_of_nonneg_right (hvel_bd t ht) (by positivity)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_max_of_le_left hmul))
  rcases (isHeavyBallFlow_iff (gradient F) lam w).mp hw with ⟨hsmooth, hode⟩
  rcases differentiable_of_contDiff_two hsmooth with ⟨hw1, hw2⟩
  let u : ℝ → ℝ := fun t ↦ ‖deriv w t‖ ^ 2
  have hddw_bd : ∀ t ≥ 0, ‖deriv (deriv w) t‖ ≤ lam⁻¹ * (M₂ + M₁) := fun t ht ↦ by
    have hode_t : deriv (deriv w) t = (-lam⁻¹) • (deriv w t + gradient F (w t)) := by
      have hsub : lam • deriv (deriv w) t = -(deriv w t + gradient F (w t)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hode t ht)
      rw [neg_smul, ← smul_neg, ← hsub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rw [hode_t, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hlam)]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (hvel_norm t ht) (hM₁ t ht))) (inv_nonneg.mpr hlam.le)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (2 * ⟪deriv (deriv w) t, deriv w t⟫_ℝ) t := fun t ↦ by
    refine (((hw2 t).hasDerivAt.inner ℝ (hw2 t).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only [u]; rw [real_inner_self_eq_norm_sq])).congr_deriv ?_
    rw [real_inner_comm]; ring
  let Ku : ℝ := 2 * (lam⁻¹ * (M₂ + M₁)) * M₂
  have hu_uc : UniformContinuousOn u (Ici 0) := by
    have hbound_du : ∀ t ∈ Ici (0 : ℝ), ‖2 * ⟪deriv (deriv w) t, deriv w t⟫_ℝ‖ ≤ Ku := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have h0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 le_rfl)
      calc 2 * |⟪deriv (deriv w) t, deriv w t⟫_ℝ|
          ≤ 2 * (‖deriv (deriv w) t‖ * ‖deriv w t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ 2 * ((lam⁻¹ * (M₂ + M₁)) * M₂) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hddw_bd t ht) (hvel_norm t ht) (norm_nonneg _) (by positivity))
            (by norm_num)
        _ = Ku := by ring
    have hlip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖u s - u t‖ ≤ Ku * ‖s - t‖ :=
      fun s hs t ht ↦ (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ _ ↦ (hu_deriv τ).hasDerivWithinAt) hbound_du ht hs
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hKu_nn : 0 ≤ Ku := (norm_nonneg _).trans (hbound_du 0 le_rfl)
    refine ⟨ε / (Ku + 1), by positivity, fun x hx y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc ‖u x - u y‖ ≤ Ku * ‖x - y‖ := hlip x hx y hy
      _ ≤ (Ku + 1) * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Ku + 1) * (ε / (Ku + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := by field_simp
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hint_sq hu_uc
  have hdw_lim : Tendsto (deriv w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hu_lim
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hE_anti := hw.heavyBallEnergy_antitoneOn hgrad
  have hE_bdd : ∀ t ≥ 0, c ≤ heavyBallEnergy F lam w t := fun t ht ↦ by
    rw [heavyBallEnergy_apply]; nlinarith [hFc t ht, sq_nonneg ‖deriv w t‖]
  obtain ⟨EInf, hE_lim, _⟩ := tendsto_of_antitoneOn_bddBelow hE_anti hE_bdd
  have hF_lim : Tendsto (fun t ↦ F (w t)) atTop (𝓝 EInf) := by
    have hsub := hE_lim.sub (hu_lim.const_mul (lam / 2))
    rw [mul_zero, sub_zero] at hsub
    exact hsub.congr fun t ↦ by rw [heavyBallEnergy_apply]; dsimp [u]; ring
  have hddw_cont : Continuous (deriv (deriv w)) :=
    contDiff_zero.mp ((contDiff_succ_iff_deriv (n := (0 : ℕ∞ω))).mp
      ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hsmooth).2.2).2.2
  have hgrad_lim : Tendsto (fun t ↦ gradient F (w t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let C : ℝ := 2 * lam + 1 + L
    have hC_pos : 0 < C := by positivity
    let η : ℝ := ε / (2 * C)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hdw_lim η (by positivity)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have htT : T ≤ t := (le_max_left T 0).trans ht
    rw [dist_zero_right]
    let v : E := gradient F (w t)
    have hvel_η : ∀ τ ∈ Icc t (t + 1), ‖deriv w τ‖ ≤ η := fun τ hτ ↦ by
      have hlt := hT τ (htT.trans hτ.1); rw [dist_zero_right] at hlt; exact hlt.le
    have hw_mvt : ∀ s ∈ Icc t (t + 1), ‖w t - w s‖ ≤ η := fun s hs ↦ by
      have hmvt := (convex_Icc t (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ _ ↦ (hw1 τ).hasDerivAt.hasDerivWithinAt) hvel_η hs (left_mem_Icc.mpr (by linarith))
      have hst : ‖t - s‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
      exact hmvt.trans (mul_le_of_le_one_right (by positivity) hst)
    have hgrad_ode : ∀ s ≥ 0, ⟪v, gradient F (w s)⟫_ℝ =
        -lam * ⟪v, deriv (deriv w) s⟫_ℝ - ⟪v, deriv w s⟫_ℝ := fun s hs ↦ by
      have h0 : gradient F (w s) = -(lam • deriv (deriv w) s + deriv w s) :=
        eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hode s hs)
      rw [h0, inner_neg_right, inner_add_right, real_inner_smul_right]; ring
    have hint_grad : IntervalIntegrable (fun s ↦ ⟪v, gradient F (w s)⟫_ℝ) volume t (t + 1) :=
      (continuous_const.inner (hg1.continuous.comp hw1.continuous)).intervalIntegrable t (t + 1)
    have hanti_ode : ∀ s : ℝ, HasDerivAt (fun τ ↦ -lam * ⟪v, deriv w τ⟫_ℝ - ⟪v, w τ⟫_ℝ)
        (-lam * ⟪v, deriv (deriv w) s⟫_ℝ - ⟪v, deriv w s⟫_ℝ) s := fun s ↦ by
      simpa using (((hasDerivAt_const s v).inner ℝ (hw2 s).hasDerivAt).const_mul (-lam)).fun_sub
        ((hasDerivAt_const s v).inner ℝ (hw1 s).hasDerivAt)
    have hint_ode_rhs : IntervalIntegrable
        (fun s ↦ -lam * ⟪v, deriv (deriv w) s⟫_ℝ - ⟪v, deriv w s⟫_ℝ) volume t (t + 1) :=
      ((continuous_const.mul (continuous_const.inner hddw_cont)).sub
        (continuous_const.inner hw2.continuous)).intervalIntegrable t (t + 1)
    have hftc_ode : ∫ s in t..(t + 1), (-lam * ⟪v, deriv (deriv w) s⟫_ℝ - ⟪v, deriv w s⟫_ℝ) =
        lam * ⟪v, deriv w t - deriv w (t + 1)⟫_ℝ + ⟪v, w t - w (t + 1)⟫_ℝ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        (fun s _ ↦ (hanti_ode s).continuousAt.continuousWithinAt) (fun s _ ↦ hanti_ode s)
        hint_ode_rhs
      rw [hftc, inner_sub_right, inner_sub_right]; ring
    have heq_int : ∫ s in t..(t + 1), ⟪v, gradient F (w s)⟫_ℝ =
        lam * ⟪v, deriv w t - deriv w (t + 1)⟫_ℝ + ⟪v, w t - w (t + 1)⟫_ℝ := by
      rw [← hftc_ode]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs; exact hgrad_ode s (ht0.trans hs.1)
    have hint_diff : IntervalIntegrable
        (fun s ↦ ⟪v, gradient F (w t) - gradient F (w s)⟫_ℝ) volume t (t + 1) :=
      (continuous_const.inner (continuous_const.sub
        (hg1.continuous.comp hw1.continuous))).intervalIntegrable t (t + 1)
    have hnorm_sq_eq : ‖v‖ ^ 2 = (∫ s in t..(t + 1), ⟪v, gradient F (w s)⟫_ℝ) +
        ∫ s in t..(t + 1), ⟪v, gradient F (w t) - gradient F (w s)⟫_ℝ := by
      rw [← intervalIntegral.integral_add hint_grad hint_diff]
      have hcongr : ∀ s, ⟪v, gradient F (w s)⟫_ℝ +
          ⟪v, gradient F (w t) - gradient F (w s)⟫_ℝ = ‖v‖ ^ 2 := fun s ↦ by
        rw [← inner_add_right, add_sub_cancel, real_inner_self_eq_norm_sq]
      simp_rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hterm1 : |∫ s in t..(t + 1), ⟪v, gradient F (w s)⟫_ℝ| ≤ ‖v‖ * (2 * lam * η + η) := by
      rw [heq_int]
      have hd1 : ‖deriv w t - deriv w (t + 1)‖ ≤ 2 * η := (norm_sub_le _ _).trans (by
        linarith [hvel_η t (left_mem_Icc.mpr (by linarith)),
          hvel_η (t + 1) (right_mem_Icc.mpr (by linarith))])
      have hd2 := hw_mvt (t + 1) (right_mem_Icc.mpr (by linarith))
      calc |lam * ⟪v, deriv w t - deriv w (t + 1)⟫_ℝ + ⟪v, w t - w (t + 1)⟫_ℝ|
          ≤ lam * |⟪v, deriv w t - deriv w (t + 1)⟫_ℝ| + |⟪v, w t - w (t + 1)⟫_ℝ| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hlam])
        _ ≤ lam * (‖v‖ * ‖deriv w t - deriv w (t + 1)‖) + ‖v‖ * ‖w t - w (t + 1)‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hlam.le)
              (abs_real_inner_le_norm _ _)
        _ ≤ lam * (‖v‖ * (2 * η)) + ‖v‖ * η := by gcongr
        _ = ‖v‖ * (2 * lam * η + η) := by ring
    have hterm2 : |∫ s in t..(t + 1), ⟪v, gradient F (w t) - gradient F (w s)⟫_ℝ| ≤
        ‖v‖ * (L * η) := by
      have hbd : ∀ s ∈ uIoc t (t + 1),
          ‖⟪v, gradient F (w t) - gradient F (w s)⟫_ℝ‖ ≤ ‖v‖ * (L * η) := fun s hs ↦ by
        have hs_cc : s ∈ Icc t (t + 1) := by
          have hsub := uIoc_subset_uIcc hs; rwa [uIcc_of_le (by linarith)] at hsub
        have hgrad_diff : ‖gradient F (w t) - gradient F (w s)‖ ≤ L * η :=
          (hLip (w t) (hwB t ht0) (w s) (hwB s (ht0.trans hs_cc.1))).trans
            (mul_le_mul_of_nonneg_left (hw_mvt s hs_cc) hL.le)
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hgrad_diff (norm_nonneg _))
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rwa [Real.norm_eq_abs, show t + 1 - t = 1 by ring, abs_one, mul_one] at hint_le
    have hsq_le : ‖v‖ * ‖v‖ ≤ ‖v‖ * (C * η) := by
      calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := by ring
        _ ≤ |∫ s in t..(t + 1), ⟪v, gradient F (w s)⟫_ℝ| +
              |∫ s in t..(t + 1), ⟪v, gradient F (w t) - gradient F (w s)⟫_ℝ| := by
            rw [hnorm_sq_eq]; exact add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ ‖v‖ * (2 * lam * η + η) + ‖v‖ * (L * η) := add_le_add hterm1 hterm2
        _ = ‖v‖ * (C * η) := by dsimp [C]; ring
    have hCη : C * η = ε / 2 := by dsimp [C, η]; field_simp [hC_pos.ne']
    by_cases hv : ‖v‖ = 0
    · simpa [v, hv] using hε
    · exact (le_of_mul_le_mul_left hsq_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))).trans_lt
        (by linarith)
  exact ⟨hdw_lim, hgrad_lim, EInf, hF_lim⟩

/-- **Haraux–Jendoubi Global Convergence** (Haraux and Jendoubi 1998): for a globally real-analytic
potential $F$ on a finite-dimensional real inner product space $E$ and $\lambda > 0$, any bounded
heavy-ball flow trajectory $w$ for $\nabla F$ has finite velocity length
$\dot{w} \in L^1([0, \infty))$ and converges to a critical point $w_\infty \in E$ satisfying
$\nabla F(w_\infty) = 0$ with $\dot{w}(t) \to 0$. -/
theorem tendsto_heavyBallFlow_of_analyticOnNhd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {lam : ℝ} {w : ℝ → E}
    (hlam : 0 < lam) (hF : AnalyticOnNhd ℝ F Set.univ)
    (hw : IsHeavyBallFlow (gradient F) lam w) (hbdd : ∃ R : ℝ, ∀ t ≥ 0, ‖w t‖ ≤ R) :
    IntegrableOn (deriv w) (Ici 0) volume ∧
      ∃ wInf : E, gradient F wInf = 0 ∧
        Tendsto w atTop (𝓝 wInf) ∧ Tendsto (deriv w) atTop (𝓝 0) := by
  have hF_c2 : ContDiff ℝ 2 F := hF.contDiff
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) F := hF_c2
  have hg1 : ContDiff ℝ 1 (gradient F) := contDiff_gradient_of_contDiff h2
  have hF_cont : Continuous F := hF_c2.continuous
  have hgrad : ∀ t ≥ 0, HasGradientAt F (gradient F (w t)) (w t) :=
    fun t _ ↦ ((hF_c2.differentiable two_ne_zero) (w t)).hasGradientAt
  obtain ⟨hdw_lim, hgrad_lim, EInf, hF_lim⟩ :=
    tendsto_heavyBallFlow_of_contDiff hlam hF_c2 hw hbdd
  rcases hbdd with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 0
  let B : Set E := Metric.closedBall 0 R
  have hcptB : IsCompact B := isCompact_closedBall 0 R
  have hwB : ∀ t ≥ 0, w t ∈ B := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hR₀ t ht).trans (le_max_left R₀ 0)
  let Tset : ℕ → Set E := fun n ↦ closure (w '' Ici (n : ℝ))
  let K : Set E := ⋂ n : ℕ, Tset n
  have hTset_subB : ∀ n : ℕ, Tset n ⊆ B := fun n ↦
    hcptB.isClosed.closure_subset_iff.mpr fun _ ⟨t, ht, hxt⟩ ↦
      hxt ▸ hwB t (le_trans (Nat.cast_nonneg n) ht)
  have hK_ne : K.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Tset
      (fun n ↦ closure_mono (image_mono (Ici_subset_Ici.mpr (by exact_mod_cast Nat.le_succ n))))
      (fun n ↦ ⟨w n, subset_closure ⟨n, self_mem_Ici, rfl⟩⟩)
      (hcptB.of_isClosed_subset isClosed_closure (hTset_subB 0)) (fun _ ↦ isClosed_closure)
  have hK_comp : IsCompact K :=
    hcptB.of_isClosed_subset (isClosed_iInter fun _ ↦ isClosed_closure)
      fun _ hx ↦ hTset_subB 0 (mem_iInter.mp hx 0)
  have hK_const : ∀ x ∈ K, F x = EInf := fun x hx ↦ eq_of_forall_dist_le fun ε hε ↦ by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hF_lim ε hε
    obtain ⟨n, hn⟩ := exists_nat_ge T
    have hsub_cl : Tset n ⊆ {z : E | |F z - EInf| ≤ ε} :=
      (isClosed_le (hF_cont.sub continuous_const).abs continuous_const).closure_subset_iff.mpr
        fun _ ⟨t, ht, hxt⟩ ↦ by
          subst hxt; have hlt := hT t (hn.trans ht); rw [Real.dist_eq] at hlt; exact hlt.le
    simpa [Real.dist_eq] using hsub_cl (mem_iInter.mp hx n)
  have hdist_lim : Tendsto (fun t ↦ Metric.infDist (w t) K) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    rcases hnot with ⟨ε, hε, hfreq⟩
    choose seq hseq_ge hseq_far using fun n : ℕ ↦ hfreq (n : ℝ)
    obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ := hcptB.tendsto_subseq fun n ↦
      hwB (seq n) (le_trans (Nat.cast_nonneg n) (hseq_ge n))
    have hzK : z ∈ K := mem_iInter.mpr fun m ↦ mem_closure_of_tendsto hφ_lim <|
      (eventually_ge_atTop m).mono fun k hk ↦
        ⟨seq (φ k), le_trans (by exact_mod_cast hk.trans (hφ_mono.id_le k)) (hseq_ge (φ k)), rfl⟩
    have hinf0 : Tendsto (fun k ↦ Metric.infDist (w (seq (φ k))) K) atTop (𝓝 0) := by
      have hct := ((Metric.continuous_infDist_pt K).tendsto z).comp hφ_lim
      rwa [Metric.infDist_zero_of_mem hzK] at hct
    obtain ⟨k, hk⟩ := (hinf0.eventually (Metric.ball_mem_nhds 0 hε)).exists
    have hle := hseq_far (φ k)
    linarith
  obtain ⟨ε, hε, μ, hμ, β, hβ, hloj⟩ :=
    VariationalAnalysis.exists_uniform_lojasiewicz_gradient_ineq_of_isCompact
      hK_comp hK_ne hK_const (fun x _ ↦ hF x (Set.mem_univ x))
  have hβ1 : 1 < β := hβ.1
  have hβ2 : β ≤ 2 := hβ.2
  have hβ_pos : 0 < β := by linarith
  let θ : ℝ := β⁻¹
  have hθ_pos : 0 < θ := inv_pos.mpr hβ_pos
  have hθ1_pos : 0 < 1 - θ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hβ1)
  obtain ⟨L, hL, hL_df, _⟩ := gradient_lipschitz_on_closedBall hF_c2 R
  let δ : ℝ := min (1 / (4 * L)) (lam / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδL : δ * L ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le).trans_eq (by field_simp [hL.ne'])
  have hδlam : δ / (2 * lam) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [hlam.ne']; norm_num)
  let H : ℝ → ℝ := fun t ↦
    (F (w t) - EInf) + (lam / 2) * ‖deriv w t‖ ^ 2 + δ * ⟪gradient F (w t), deriv w t⟫_ℝ
  let H' : ℝ → ℝ := fun t ↦
    -‖deriv w t‖ ^ 2 + δ * (⟪gradient F (w t), deriv (deriv w) t⟫_ℝ +
      ⟪fderiv ℝ (gradient F) (w t) (deriv w t), deriv w t⟫_ℝ)
  let c₁ : ℝ := min (1 / 2) (δ / (2 * lam))
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (by positivity)
  rcases (isHeavyBallFlow_iff (gradient F) lam w).mp hw with ⟨hsmooth, hode⟩
  rcases differentiable_of_contDiff_two hsmooth with ⟨hw1, hw2⟩
  have hH_deriv : ∀ t ≥ 0, HasDerivAt H (H' t) t := fun t ht ↦ by
    have hE := (hw.hasDerivAt_heavyBallEnergy hgrad ht).sub_const EInf
    have hcross := ((hasDerivAt_gradient_comp hF_c2 hsmooth t).inner ℝ
      (hw2 t).hasDerivAt).const_mul δ
    refine (hE.add hcross).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp [H]; rw [heavyBallEnergy_apply]; ring
  have hH'_bd : ∀ t ≥ 0, H' t ≤ -c₁ * (‖deriv w t‖ ^ 2 + ‖gradient F (w t)‖ ^ 2) := fun t ht ↦ by
    have hddw_t : deriv (deriv w) t = (-lam⁻¹) • (deriv w t + gradient F (w t)) := by
      have hsub := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hode t ht)
      rw [neg_smul, ← smul_neg, ← hsub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    have h1 : ⟪gradient F (w t), deriv (deriv w) t⟫_ℝ =
        -lam⁻¹ * ⟪gradient F (w t), deriv w t⟫_ℝ - lam⁻¹ * ‖gradient F (w t)‖ ^ 2 := by
      rw [hddw_t, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
    have h2 : |⟪fderiv ℝ (gradient F) (w t) (deriv w t), deriv w t⟫_ℝ| ≤
        L * ‖deriv w t‖ ^ 2 := by
      have hop := ((fderiv ℝ (gradient F) (w t)).le_opNorm (deriv w t)).trans
        (mul_le_mul_of_nonneg_right (hL_df (w t) (hwB t ht)) (norm_nonneg _))
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (by ring))
    have h3 : |⟪gradient F (w t), deriv w t⟫_ℝ| ≤
        (1 / 2) * (‖gradient F (w t)‖ ^ 2 + ‖deriv w t‖ ^ 2) := by
      have hcs := abs_real_inner_le_norm (gradient F (w t)) (deriv w t)
      nlinarith [sq_nonneg (‖gradient F (w t)‖ - ‖deriv w t‖)]
    have hcross1 : δ * ⟪fderiv ℝ (gradient F) (w t) (deriv w t), deriv w t⟫_ℝ ≤
        (δ * L) * ‖deriv w t‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le).trans
        ((mul_le_mul_of_nonneg_left h2 hδ_pos.le).trans_eq (by ring))
    have hcross2 : -(δ * lam⁻¹ * ⟪gradient F (w t), deriv w t⟫_ℝ) ≤
        (δ / (2 * lam)) * (‖gradient F (w t)‖ ^ 2 + ‖deriv w t‖ ^ 2) := by
      have hpos : 0 ≤ δ * lam⁻¹ := mul_nonneg hδ_pos.le (inv_nonneg.mpr hlam.le)
      calc -(δ * lam⁻¹ * ⟪gradient F (w t), deriv w t⟫_ℝ)
          ≤ (δ * lam⁻¹) * |⟪gradient F (w t), deriv w t⟫_ℝ| := by
            simpa [abs_neg, abs_mul, abs_of_nonneg hpos] using
              le_abs_self (-(δ * lam⁻¹ * ⟪gradient F (w t), deriv w t⟫_ℝ))
        _ ≤ (δ * lam⁻¹) * ((1 / 2) * (‖gradient F (w t)‖ ^ 2 + ‖deriv w t‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 hpos
        _ = (δ / (2 * lam)) * (‖gradient F (w t)‖ ^ 2 + ‖deriv w t‖ ^ 2) := by field_simp [hlam.ne']
    have hH'_rew : H' t = -‖deriv w t‖ ^ 2 + -(δ * lam⁻¹ * ⟪gradient F (w t), deriv w t⟫_ℝ) -
        (δ / lam) * ‖gradient F (w t)‖ ^ 2 +
        δ * ⟪fderiv ℝ (gradient F) (w t) (deriv w t), deriv w t⟫_ℝ := by
      dsimp [H']; rw [h1]; field_simp [hlam.ne']; ring
    have hc1_a : -1 + δ * L + δ / (2 * lam) ≤ -c₁ := by
      linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * lam))]
    have hc1_b : -(δ / lam) + δ / (2 * lam) ≤ -c₁ := by
      linarith [min_le_right (1 / 2 : ℝ) (δ / (2 * lam)),
        show -(δ / lam) + δ / (2 * lam) = -(δ / (2 * lam)) by ring]
    have h_ub : H' t ≤ (-1 + δ * L + δ / (2 * lam)) * ‖deriv w t‖ ^ 2 +
        (-(δ / lam) + δ / (2 * lam)) * ‖gradient F (w t)‖ ^ 2 := by rw [hH'_rew]; linarith
    linarith [add_le_add (mul_le_mul_of_nonneg_right hc1_a (sq_nonneg ‖deriv w t‖))
      (mul_le_mul_of_nonneg_right hc1_b (sq_nonneg ‖gradient F (w t)‖))]
  have hH_cont : Continuous H :=
    (((hF_cont.comp hw1.continuous).sub continuous_const).add
      (continuous_const.mul (hw2.continuous.norm.pow 2))).add
      (continuous_const.mul ((hg1.continuous.comp hw1.continuous).inner hw2.continuous))
  have hH_anti : AntitoneOn H (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hH_cont.continuousOn
      (fun t ht ↦ (hH_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hH'_bd t (interior_subset ht)).trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hc₁_pos.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ F (w t) - EInf) atTop (𝓝 0) := by
      simpa using hF_lim.sub_const EInf
    have h2 : Tendsto (fun t ↦ (lam / 2) * ‖deriv w t‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hdw_lim.norm.pow 2).const_mul (lam / 2))
    have h3 : Tendsto (fun t ↦ δ * ⟪gradient F (w t), deriv w t⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        (by simpa using ((hgrad_lim.norm.mul hdw_lim.norm).const_mul δ))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hδ_pos.le
    convert (h1.add h2).add h3; ring
  have hH_nonneg : ∀ t ≥ 0, 0 ≤ H t := fun t ht ↦
    le_of_tendsto hH_lim ((eventually_ge_atTop t).mono fun s hs ↦ hH_anti ht (ht.trans hs) hs)
  obtain ⟨T_dist, hT_dist⟩ := Metric.tendsto_atTop.mp hdist_lim ε hε
  obtain ⟨T_dw, hT_dw⟩ := Metric.tendsto_atTop.mp hdw_lim 1 one_pos
  obtain ⟨T_gr, hT_gr⟩ := Metric.tendsto_atTop.mp hgrad_lim 1 one_pos
  let T₀ : ℝ := max 0 (max T_dist (max T_dw T_gr))
  have hT₀_nn : 0 ≤ T₀ := le_max_left _ _
  have hT₀_dist : ∀ t ≥ T₀, Metric.infDist (w t) K < ε := fun t ht ↦ by
    have h := hT_dist t ((le_max_left _ _ |>.trans (le_max_right _ _)).trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
  have hT₀_dw : ∀ t ≥ T₀, ‖deriv w t‖ ≤ 1 := fun t ht ↦ by
    have h := hT_dw t (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans ht))
    rw [dist_zero_right] at h; exact h.le
  have hT₀_gr : ∀ t ≥ T₀, ‖gradient F (w t)‖ ≤ 1 := fun t ht ↦ by
    have h := hT_gr t (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans ht))
    rw [dist_zero_right] at h; exact h.le
  let S : ℝ → ℝ := fun t ↦ ‖deriv w t‖ + ‖gradient F (w t)‖
  let C₂ : ℝ := μ⁻¹ + lam / 2 + δ
  have hC₂_pos : 0 < C₂ := by positivity
  have hH_rpow_le : ∀ t ≥ T₀, H t ^ θ ≤ C₂ ^ θ * S t := fun t ht ↦ by
    have hS_nn : 0 ≤ S t := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hgrad_le_S : ‖gradient F (w t)‖ ≤ S t := le_add_of_nonneg_left (norm_nonneg _)
    have hdw_le_S : ‖deriv w t‖ ≤ S t := le_add_of_nonneg_right (norm_nonneg _)
    have hF_bd : |F (w t) - EInf| ≤ μ⁻¹ * S t ^ β := by
      have hl := hloj (w t) (hT₀_dist t ht)
      have h1 : |F (w t) - EInf| ≤ μ⁻¹ * ‖gradient F (w t)‖ ^ β :=
        calc |F (w t) - EInf| = μ⁻¹ * (μ * |F (w t) - EInf|) := by field_simp [hμ.ne']
          _ ≤ μ⁻¹ * ‖gradient F (w t)‖ ^ β := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hμ.le)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hgrad_le_S hβ_pos.le) (inv_nonneg.mpr hμ.le))
    have rpow_sq_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ 2 ≤ x ^ β := fun x hx0 hx1 ↦ by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · rw [zero_pow (by norm_num), Real.zero_rpow hβ_pos.ne']
      · rw [← Real.rpow_two x]; exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hβ2
    have hdw_sq : ‖deriv w t‖ ^ 2 ≤ S t ^ β :=
      (rpow_sq_le _ (norm_nonneg _) (hT₀_dw t ht)).trans
        (Real.rpow_le_rpow (norm_nonneg _) hdw_le_S hβ_pos.le)
    have hgr_sq : ‖gradient F (w t)‖ ^ 2 ≤ S t ^ β :=
      (rpow_sq_le _ (norm_nonneg _) (hT₀_gr t ht)).trans
        (Real.rpow_le_rpow (norm_nonneg _) hgrad_le_S hβ_pos.le)
    have hcross_le : δ * ⟪gradient F (w t), deriv w t⟫_ℝ ≤ δ * S t ^ β := by
      have hcs : |⟪gradient F (w t), deriv w t⟫_ℝ| ≤
          (1 / 2) * (‖gradient F (w t)‖ ^ 2 + ‖deriv w t‖ ^ 2) := by
        have hcs0 := abs_real_inner_le_norm (gradient F (w t)) (deriv w t)
        nlinarith [sq_nonneg (‖gradient F (w t)‖ - ‖deriv w t‖)]
      calc δ * ⟪gradient F (w t), deriv w t⟫_ℝ
          ≤ δ * |⟪gradient F (w t), deriv w t⟫_ℝ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
        _ ≤ δ * ((1 / 2) * (‖gradient F (w t)‖ ^ 2 + ‖deriv w t‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hδ_pos.le
        _ ≤ δ * ((1 / 2) * (S t ^ β + S t ^ β)) := by gcongr
        _ = δ * S t ^ β := by ring
    have hH_le : H t ≤ C₂ * S t ^ β := by
      have h1 : F (w t) - EInf ≤ μ⁻¹ * S t ^ β := (le_abs_self _).trans hF_bd
      have h2 : (lam / 2) * ‖deriv w t‖ ^ 2 ≤ (lam / 2) * S t ^ β :=
        mul_le_mul_of_nonneg_left hdw_sq (by positivity)
      dsimp [H, C₂]; linarith
    have hpow := Real.rpow_le_rpow (hH_nonneg t (hT₀_nn.trans ht)) hH_le hθ_pos.le
    rw [Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg hS_nn β),
      ← Real.rpow_mul hS_nn, show β * θ = 1 by dsimp [θ]; field_simp [hβ_pos.ne'],
      Real.rpow_one] at hpow
    exact hpow
  have hint_dw : IntegrableOn (deriv w) (Ici 0) volume := by
    by_cases hzero : ∃ T₁ ≥ T₀, H T₁ = 0
    · rcases hzero with ⟨T₁, hT₁, hHT₁⟩
      have hT₁_nn : 0 ≤ T₁ := hT₀_nn.trans hT₁
      have hH_zero : ∀ t ≥ T₁, H t = 0 := fun t ht ↦
        le_antisymm ((hH_anti hT₁_nn (hT₁_nn.trans ht) ht).trans_eq hHT₁)
          (hH_nonneg t (hT₁_nn.trans ht))
      have hdw_zero : ∀ t > T₁, deriv w t = 0 := fun t ht ↦ by
        have hderiv0 : HasDerivAt H 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds ht) fun s (hs : T₁ < s) ↦ hH_zero s hs.le)
        have hEq0 : H' t = 0 := (hH_deriv t (hT₁_nn.trans ht.le)).unique hderiv0
        have hbd := hH'_bd t (hT₁_nn.trans ht.le)
        rw [hEq0] at hbd
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖gradient F (w t)‖]))
      have h_head : IntegrableOn (deriv w) (Icc 0 (T₁ + 1)) volume :=
        hw2.continuous.continuousOn.integrableOn_Icc
      have h_tail : IntegrableOn (deriv w) (Ioi (T₁ + 1)) volume :=
        (integrableOn_zero (μ := volume) (s := Ioi (T₁ + 1))).congr_fun
          (fun t (ht : T₁ + 1 < t) ↦ (hdw_zero t (by linarith)).symm) measurableSet_Ioi
      exact (h_head.union h_tail).mono_set fun t (ht : 0 ≤ t) ↦
        (le_or_gt t (T₁ + 1)).imp (fun hle ↦ ⟨ht, hle⟩) id
    · push Not at hzero
      have hH_pos : ∀ t ≥ T₀, 0 < H t := fun t ht ↦
        lt_of_le_of_ne (hH_nonneg t (hT₀_nn.trans ht)) (Ne.symm (hzero t ht))
      let c₂ : ℝ := (1 - θ) * c₁ / (2 * C₂ ^ θ)
      have hc₂_pos : 0 < c₂ := div_pos (mul_pos hθ1_pos hc₁_pos)
        (mul_pos two_pos (Real.rpow_pos_of_pos hC₂_pos θ))
      let Φ : ℝ → ℝ := fun t ↦ H t ^ (1 - θ)
      have hH'_cont : Continuous H' := by
        have hddw_cont : Continuous (deriv (deriv w)) :=
          contDiff_zero.mp ((contDiff_succ_iff_deriv (n := (0 : ℕ∞ω))).mp
            ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hsmooth).2.2).2.2
        have hdf_cont : Continuous (fun x ↦ fderiv ℝ (gradient F) x) :=
          (contDiff_one_iff_fderiv.mp hg1).2
        exact (hw2.continuous.norm.pow 2).neg.add (continuous_const.mul
          (((hg1.continuous.comp hw1.continuous).inner hddw_cont).add
            ((hdf_cont.comp hw1.continuous).clm_apply hw2.continuous |>.inner hw2.continuous)))
      have hbound : ∀ T ≥ T₀, ∫ t in T₀..T, ‖deriv w t‖ ≤ c₂⁻¹ * Φ T₀ := fun T hT ↦ by
        let Φ' : ℝ → ℝ := fun t ↦ (1 - θ) * H t ^ (-θ) * H' t
        have hΦ_deriv : ∀ t ∈ Icc T₀ T, HasDerivAt Φ (Φ' t) t := fun t ht ↦
          ((Real.hasDerivAt_rpow_const (p := 1 - θ)
            (Or.inl (hH_pos t ht.1).ne')).comp t (hH_deriv t (hT₀_nn.trans ht.1))).congr_deriv
            (by rw [show (1 - θ) - 1 = -θ by ring])
        have hΦ'_cont : ContinuousOn Φ' (Icc T₀ T) :=
          (continuousOn_const.mul (hH_cont.continuousOn.rpow_const fun t (ht : t ∈ Icc T₀ T) ↦
            Or.inl (hH_pos t ht.1).ne')).mul hH'_cont.continuousOn
        have hint_Φ' : IntervalIntegrable Φ' volume T₀ T := by
          rw [← uIcc_of_le hT] at hΦ'_cont; exact hΦ'_cont.intervalIntegrable
        have hpoint : ∀ t ∈ Icc T₀ T, c₂ * ‖deriv w t‖ ≤ (-Φ') t := fun t ht ↦ by
          have hHt_pos := hH_pos t ht.1
          have hS_pos : 0 < S t := by
            by_contra! hle
            have hS0 : S t = 0 := le_antisymm hle (add_nonneg (norm_nonneg _) (norm_nonneg _))
            have hH0 := hH_rpow_le t ht.1; rw [hS0, mul_zero] at hH0
            linarith [Real.rpow_pos_of_pos hHt_pos θ]
          have hH_negθ : (C₂ ^ θ * S t)⁻¹ ≤ H t ^ (-θ) := by
            rw [Real.rpow_neg hHt_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hHt_pos θ) (hH_rpow_le t ht.1)
          have hS_sq : S t ^ 2 / 2 ≤ ‖deriv w t‖ ^ 2 + ‖gradient F (w t)‖ ^ 2 := by
            dsimp [S]; nlinarith [sq_nonneg (‖deriv w t‖ - ‖gradient F (w t)‖)]
          have hnegH' : c₁ * (S t ^ 2 / 2) ≤ -H' t :=
            (mul_le_mul_of_nonneg_left hS_sq hc₁_pos.le).trans
              (by linarith [hH'_bd t (hT₀_nn.trans ht.1)])
          have hprod := mul_le_mul hH_negθ hnegH' (by positivity) (Real.rpow_nonneg hHt_pos.le _)
          have hCθ : C₂ ^ θ ≠ 0 := (Real.rpow_pos_of_pos hC₂_pos θ).ne'
          rw [show (C₂ ^ θ * S t)⁻¹ * (c₁ * (S t ^ 2 / 2)) = (c₁ / (2 * C₂ ^ θ)) * S t by
            field_simp [hCθ, hS_pos.ne']] at hprod
          have hmul1 := mul_le_mul_of_nonneg_left hprod hθ1_pos.le
          have hdw_le : ‖deriv w t‖ ≤ S t := le_add_of_nonneg_right (norm_nonneg _)
          calc c₂ * ‖deriv w t‖ ≤ c₂ * S t := mul_le_mul_of_nonneg_left hdw_le hc₂_pos.le
            _ = (1 - θ) * ((c₁ / (2 * C₂ ^ θ)) * S t) := by dsimp [c₂]; ring
            _ ≤ (1 - θ) * (H t ^ (-θ) * (-H' t)) := hmul1
            _ = (-Φ') t := by dsimp [Φ']; ring
        have hint_mono := intervalIntegral.integral_mono_on hT
          ((hw2.continuous.norm.intervalIntegrable T₀ T).const_mul c₂) hint_Φ'.neg hpoint
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
          (fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hΦ_deriv t (Ioo_subset_Icc_self ht)) hint_Φ'
        have hPhi_nn : 0 ≤ Φ T := Real.rpow_nonneg (hH_nonneg T (hT₀_nn.trans hT)) _
        rw [intervalIntegral.integral_const_mul] at hint_mono
        have hneg_eq : ∫ t in T₀..T, (-Φ') t = -(∫ t in T₀..T, Φ' t) :=
          intervalIntegral.integral_neg
        have hc₂_le : c₂ * ∫ t in T₀..T, ‖deriv w t‖ ≤ Φ T₀ := by linarith
        calc ∫ t in T₀..T, ‖deriv w t‖
            = c₂⁻¹ * (c₂ * ∫ t in T₀..T, ‖deriv w t‖) := by field_simp [hc₂_pos.ne']
          _ ≤ c₂⁻¹ * Φ T₀ := mul_le_mul_of_nonneg_left hc₂_le (inv_nonneg.mpr hc₂_pos.le)
      have hnorm_tail : IntegrableOn (fun t ↦ ‖deriv w t‖) (Ioi T₀) volume := by
        refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (c₂⁻¹ * Φ T₀) T₀
          (fun T ↦ hw2.continuous.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          tendsto_id ?_
        filter_upwards [eventually_ge_atTop T₀] with T hT
        have hnn : 0 ≤ ∫ t in T₀..T, ‖deriv w t‖ :=
          intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hbound T hT
      have h_tail := (integrable_norm_iff hw2.continuous.aestronglyMeasurable).mp hnorm_tail
      have h_head : IntegrableOn (deriv w) (Icc 0 T₀) volume :=
        hw2.continuous.continuousOn.integrableOn_Icc
      exact (h_head.union h_tail).mono_set fun t (ht : 0 ≤ t) ↦
        (le_or_gt t T₀).imp (fun hle ↦ ⟨ht, hle⟩) id
  let wInf : E := w 0 + ∫ t in Ici (0 : ℝ), deriv w t
  have hw_lim : Tendsto w atTop (𝓝 wInf) := by
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume) 0
      (hint_dw.mono_set Ioi_subset_Ici_self) tendsto_id
    rw [← integral_Ici_eq_integral_Ioi] at hlim
    refine (tendsto_const_nhds.add hlim).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      hw1.continuous.continuousOn (fun s _ ↦ (hw1 s).hasDerivAt)
      (hw2.continuous.intervalIntegrable 0 t)
    simp only [id_eq]; rw [hftc, add_sub_cancel]
  exact ⟨hint_dw, wInf, tendsto_nhds_unique (hg1.continuous.continuousAt.tendsto.comp hw_lim)
    hgrad_lim, hw_lim, hdw_lim⟩

/-- Non-stationary quadratic witness for `tendsto_heavyBallFlow_of_analyticOnNhd`: on
$E = \mathbb{R}$ with $F(x) = \frac{1}{8} x^2$ and $\lambda = 1$, $w(t) = e^{-t / 2}$ satisfies all
hypotheses with $w(0) = 1 \ne 0$, converges to the unique critical point $0$, and has integrable
velocity $\dot{w} \in L^1([0, \infty))$. -/
theorem heavyBallFlow_quadratic_exp_witness :
    let F : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x ^ 2
    let w : ℝ → ℝ := fun t ↦ Real.exp (-t / 2)
    AnalyticOnNhd ℝ F Set.univ ∧ IsHeavyBallFlow (gradient F) 1 w ∧
      (∃ R : ℝ, ∀ t ≥ 0, ‖w t‖ ≤ R) ∧ w 0 ≠ 0 ∧ IntegrableOn (deriv w) (Ici 0) volume ∧
      Tendsto w atTop (𝓝 0) ∧ gradient F 0 = 0 := by
  let F : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x ^ 2
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t / 2)
  have hF_an : AnalyticOnNhd ℝ F Set.univ := fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow 2)
  have hw_smooth : ContDiff ℝ 2 w := Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).neg.div_const 2)
  have hdw : deriv w = fun t ↦ (-1 / 2 : ℝ) * Real.exp (-t / 2) := funext fun t ↦ by
    simpa [w, mul_comm] using (h1 t).exp.deriv
  have hddw : deriv (deriv w) = fun t ↦ (1 / 4 : ℝ) * Real.exp (-t / 2) := by
    rw [hdw]; exact funext fun t ↦ by linarith [((h1 t).exp.const_mul (-1 / 2 : ℝ)).deriv]
  have hgrad : ∀ x : ℝ, gradient F x = (1 / 4 : ℝ) * x := fun x ↦ by
    have hd : HasDerivAt F ((1 / 4 : ℝ) * x) x := by
      simpa [F] using ((hasDerivAt_pow 2 x).const_mul (1 / 8 : ℝ)).congr_deriv (by ring)
    rw [gradient_eq_deriv', hd.deriv]
  have hw_flow : IsHeavyBallFlow (gradient F) 1 w := (isHeavyBallFlow_iff _ 1 w).mpr
    ⟨hw_smooth, fun t _ ↦ by rw [one_smul, hddw, hdw, hgrad]; dsimp [w]; ring⟩
  have hbdd : ∃ R : ℝ, ∀ t ≥ 0, ‖w t‖ ≤ R := ⟨1, fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)⟩
  obtain ⟨hint, wInf, hwInf_crit, hw_lim, _⟩ :=
    tendsto_heavyBallFlow_of_analyticOnNhd one_pos hF_an hw_flow hbdd
  have hw0_lim : Tendsto w atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).congr
      (fun t ↦ by simp [div_eq_mul_inv, w])
  exact ⟨hF_an, hw_flow, hbdd, by simp, hint, hw0_lim,
    (tendsto_nhds_unique hw_lim hw0_lim) ▸ hwInf_crit⟩

end HarauxJendoubi

end Optimization
