module

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpLyapunov

import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpContinuity
import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpIncrements
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Dynkin Expectation Evolution Formulas for Poisson Jump-Driven SDEs

This module proves the Dynkin expectation differentiation and integral evolution formulas for
multi-channel and single-channel Poisson jump-driven stochastic differential equations on real
Banach spaces:

1. **Right derivative** (`ProbabilityTheory.hasDerivWithinAt_expectation_lyapunov`): for
   $t \ge t_0$, $u \mapsto \mathbb{E}[V(X(t_0, x_0, u_+))]$ is right-differentiable at $t$ with
   right derivative $\mathbb{E}[(\mathcal{L}V)(t, X(t_0, x_0, t))]$.
2. **Dynkin integral formula** (`ProbabilityTheory.expectation_sub_eq_integral_generator`): for
   $t_0 \le s \le t$, $\mathbb{E}[V(X_t)] - \mathbb{E}[V(X_s)] =
   \int_s^t \mathbb{E}[(\mathcal{L}V)(u, X_{u_+})]\,\mathrm{d}u$.
3. **Two-sided differentiability** (`ProbabilityTheory.hasDerivAt_expectation_lyapunov`): for
   $t > t_0$, $u \mapsto \mathbb{E}[V(X(t_0, x_0, u_+))]$ is two-sided differentiable at $t$.
4. **Single-channel specializations**
   (`ProbabilityTheory.hasDerivWithinAt_expectation_lyapunov_single`,
   `ProbabilityTheory.expectation_sub_eq_integral_generator_single`,
   `ProbabilityTheory.hasDerivAt_expectation_lyapunov_single`).

All results hold under the standard Lean axioms.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function Metric
open scoped ENNReal Nat NNReal Topology Interval

namespace ProbabilityTheory

/-! ### Increment measurability and asymptotic integral estimates -/

section DynkinHelpers

private lemma one_add_sq_le (r : ℝ) : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by
  nlinarith [sq_nonneg (1 - r)]

private lemma norm_coeff_le {E : Type*} [NormedAddCommGroup E] {h : ℝ → E → E} {L B : ℝ≥0}
    (h_lip : ∀ t x y, ‖h t x - h t y‖ ≤ L * ‖x - y‖) (h_zero : ∀ t, ‖h t 0‖ ≤ B)
    (t : ℝ) (x : E) : ‖h t x‖ ≤ (L : ℝ) * ‖x‖ + (B : ℝ) :=
  (norm_le_norm_sub_add _ _).trans
    (add_le_add (by simpa only [sub_zero] using h_lip t x 0) (h_zero t))

private lemma linear_mul_add_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    a * r + b ≤ (a + b + 1) * (1 + r) := by nlinarith only [ha, hb, hr]

private lemma tendsto_mul_exp_neg (c r : ℝ) :
    Tendsto (fun h : ℝ ↦ c * Real.exp (-(r * h))) (𝓝[Set.Ioi 0] 0) (𝓝 c) := by
  simpa using (((Real.continuous_exp.comp
    (continuous_neg.comp (continuous_const_mul r))).const_mul c).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma comap_incr_le {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) (t s : ℝ≥0) :
    MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance ≤ mΩ :=
  (measurable_pi_iff.mpr fun k ↦
    (((hN.coord k).adapted s).mono (ℱ.le s) le_rfl).sub
      (((hN.coord k).adapted t).mono (ℱ.le t) le_rfl)).comap_le

private lemma measurable_incr_sum {Ω κ : Type*} [Fintype κ] (N : κ → ℝ≥0 → Ω → ℕ) (t s : ℝ≥0) :
    Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance]
      (fun ω ↦ ∑ k : κ, (N k s ω - N k t ω)) :=
  Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).comp
    (measurable_iff_comap_le.mpr le_rfl : Measurable[MeasurableSpace.comap
      (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance] (fun ω (k : κ) ↦ N k s ω - N k t ω))

private lemma measurable_incr_coord {Ω κ : Type*} (N : κ → ℝ≥0 → Ω → ℕ) (t s : ℝ≥0) (k : κ) :
    Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance]
      (fun ω ↦ N k s ω - N k t ω) :=
  (measurable_pi_apply k).comp (measurable_iff_comap_le.mpr le_rfl :
    Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance]
      (fun ω (k : κ) ↦ N k s ω - N k t ω))

private lemma tendsto_add_right_Ioi (t : ℝ) :
    Tendsto (fun h : ℝ ↦ t + h) (𝓝[Set.Ioi 0] 0) (𝓝[Set.Ioi t] t) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((tendsto_const_nhds (x := t)).add
      (continuousAt_id (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by simpa using hh)

private lemma abs_add_jump_sub_le_sq {E : Type*} [NormedAddCommGroup E]
    (V : E → ℝ) {KV : ℝ≥0} (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    {gk : E → E} {Lg Bg : ℝ≥0} (hgk_lip : ∀ x y, ‖gk x - gk y‖ ≤ Lg * ‖x - y‖)
    (hgk_zero : ‖gk 0‖ ≤ Bg) (x : E) :
    |V (x + gk x) - V x| ≤
      (KV : ℝ) * (2 + 2 * (1 + (Lg : ℝ) + (Bg : ℝ)) ^ 2) * (1 + ‖x‖ ^ 2) := by
  have h0 : ‖x + gk x‖ ≤ ‖x‖ + ((Lg : ℝ) * ‖x‖ + (Bg : ℝ)) := (norm_add_le x (gk x)).trans
    (add_le_add le_rfl (norm_coeff_le (fun _ ↦ hgk_lip) (fun _ ↦ hgk_zero) 0 x))
  have hadd : ‖x + gk x‖ ≤ (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + ‖x‖) :=
    h0.trans (by nlinarith only [NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg, norm_nonneg x])
  have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hadd; rw [mul_pow] at h1
  have hsq : ‖x + gk x‖ ^ 2 ≤ 2 * (1 + (Lg : ℝ) + (Bg : ℝ)) ^ 2 * (1 + ‖x‖ ^ 2) :=
    h1.trans ((mul_le_mul_of_nonneg_left (one_add_sq_le ‖x‖) (sq_nonneg _)).trans_eq (by ring))
  calc |V (x + gk x) - V x| ≤ |V (x + gk x)| + |V x| := abs_sub _ _
    _ ≤ (KV : ℝ) * (1 + ‖x + gk x‖ ^ 2) + (KV : ℝ) * (1 + ‖x‖ ^ 2) :=
        add_le_add (hV_quad _) (hV_quad _)
    _ ≤ (KV : ℝ) * (2 + 2 * (1 + (Lg : ℝ) + (Bg : ℝ)) ^ 2) * (1 + ‖x‖ ^ 2) := by
        have hKV : 0 ≤ (KV : ℝ) := KV.val_nonneg; nlinarith only [hsq, hKV, sq_nonneg ‖x‖]

private lemma continuous_time_of_uncurry {E : Type*} [TopologicalSpace E] {f : ℝ → E → E}
    (hf : Continuous (Function.uncurry f)) (x : E) : Continuous (fun s ↦ f s x) :=
  hf.comp (continuous_id.prodMk continuous_const)

private lemma lipschitzWith_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E → E}
    {L : ℝ≥0} (hf : ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖) (t : ℝ) : LipschitzWith L (f t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf t x y

private lemma tendsto_integral_A0_div_right {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0} (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖) (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖) (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KD : ℝ≥0}
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) {t : ℝ≥0} (ht₀t : t₀ ≤ t) :
    let X := multiPoissonJumpSDEFlow f g N t₀ x₀
    Tendsto (fun h : ℝ ↦
        h⁻¹ * ∫ ω in {ω | ∑ k : κ, (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω) = 0},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ ω, fderiv ℝ V (X t ω) (f (t : ℝ) (X t ω)) ∂P)) := by
  classical
  let X := multiPoissonJumpSDEFlow f g N t₀ x₀
  have hfc := continuous_time_of_uncurry hf_cont
  have hflip := lipschitzWith_of_norm_sub_le hf_lip
  obtain ⟨Y, hY_meas, hY_ae⟩ :=
    exists_filtered_measurable_flow_ae_eq hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ ht₀t
  have hY_asm : AEStronglyMeasurable Y P :=
    (aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN
      t₀ x₀ t).congr (EventuallyEq.symm hY_ae)
  have hint_normY : Integrable (fun ω ↦ 1 + ‖Y ω‖ ^ 2) P :=
    (integrable_one_add_norm_sq_flow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
      t₀ x₀ t).congr (by filter_upwards [hY_ae] with ω hω; rw [hω])
  let H : ℝ → E → ℝ := fun u x ↦
    fderiv ℝ V (ODE.nonautonomousSolution f hfc hflip (t : ℝ) x u)
      (f u (ODE.nonautonomousSolution f hfc hflip (t : ℝ) x u))
  have hode_cont :
      Continuous (fun p : ℝ × E ↦ ODE.nonautonomousSolution f hfc hflip (t : ℝ) p.2 p.1) :=
    (ODE.continuous_nonautonomousSolution f hfc hflip).comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
  have hH_cont : Continuous (Function.uncurry H) :=
    ((hV.continuous_fderiv (by decide)).comp hode_cont).clm_apply
      (hf_cont.comp (continuous_fst.prodMk hode_cont))
  let Cy : ℝ := (1 + (Bf : ℝ)) * Real.exp (Lf : ℝ)
  let CH : ℝ := 8 * (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) * Cy ^ 2
  have hCy_ge1 : 1 ≤ Cy := one_le_mul_of_one_le_of_one_le
    (by linarith [NNReal.coe_nonneg Bf]) (Real.one_le_exp (NNReal.coe_nonneg Lf))
  have hH_bnd : ∀ u ∈ Set.Icc (t : ℝ) ((t : ℝ) + 1), ∀ x : E, |H u x| ≤ CH * (1 + ‖x‖ ^ 2) := by
    intro u hu x; let y := ODE.nonautonomousSolution f hfc hflip (t : ℝ) x u
    have hu_abs : |u - (t : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    have h2 : ‖x‖ + (Bf : ℝ) * |u - (t : ℝ)| ≤ (1 + (Bf : ℝ)) * (1 + ‖x‖) := by
      nlinarith only [hu_abs, NNReal.coe_nonneg Bf, norm_nonneg x]
    have hy_norm : ‖y‖ ≤ Cy * (1 + ‖x‖) :=
      (norm_nonautonomousSolution_le hfc hflip hf_zero (t : ℝ) u x).trans
        ((mul_le_mul h2 (Real.exp_le_exp.mpr (mul_le_of_le_one_right (NNReal.coe_nonneg Lf)
          hu_abs)) (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp [Cy]; ring))
    have hgrad : |H u x| ≤ (KD : ℝ) * (1 + ‖y‖) * ((Lf : ℝ) * ‖y‖ + (Bf : ℝ)) := by
      dsimp [H]; rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ V y).le_opNorm _).trans (mul_le_mul (hV_grad y)
        (norm_coeff_le hf_lip hf_zero u y) (norm_nonneg _) (by positivity))
    have h1y : 1 + ‖y‖ ≤ 2 * Cy * (1 + ‖x‖) := by
      linarith [one_le_mul_of_one_le_of_one_le hCy_ge1 (le_add_of_nonneg_right (norm_nonneg x))]
    have hsq : (1 + ‖y‖) ^ 2 ≤ 8 * Cy ^ 2 * (1 + ‖x‖ ^ 2) :=
      (((sq_le_sq₀ (by positivity) (by positivity)).mpr h1y).trans_eq (mul_pow _ _ _)).trans
        ((mul_le_mul_of_nonneg_left (one_add_sq_le ‖x‖) (by positivity)).trans_eq (by ring))
    calc |H u x| ≤ (KD : ℝ) * (1 + ‖y‖) * (((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖y‖)) :=
          hgrad.trans (mul_le_mul_of_nonneg_left
            (linear_mul_add_le Lf.val_nonneg Bf.val_nonneg (norm_nonneg y)) (by positivity))
      _ = (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖y‖) ^ 2 := by ring
      _ ≤ CH * (1 + ‖x‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp [CH]; ring)
  have hH_sub_bnd : ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (t : ℝ) ((t : ℝ) + h), ∀ x : E,
      |H u x - H (t : ℝ) x| ≤ (2 * CH) * (1 + ‖x‖ ^ 2) := fun h hh u hu x ↦ (abs_sub _ _).trans <|
    by linarith [hH_bnd u ⟨hu.1, hu.2.trans (by linarith [hh.2])⟩ x,
      hH_bnd (t : ℝ) ⟨le_rfl, by linarith⟩ x]
  have hode_diff_quo : ∀ h > (0 : ℝ), h ≤ 1 → ∀ x : E,
      |h⁻¹ * (V (ODE.nonautonomousSolution f hfc hflip (t : ℝ) x ((t : ℝ) + h)) - V x) -
          H (t : ℝ) x| ≤
        rightOscModulus H (t : ℝ) ((t : ℝ) + h) x := by
    intro h hh hh1 x
    have hint_c : IntervalIntegrable (fun u ↦ H u x) volume (t : ℝ) ((t : ℝ) + h) :=
      (hH_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hftc : ∫ u in (t : ℝ)..((t : ℝ) + h), H u x =
        V (ODE.nonautonomousSolution f hfc hflip (t : ℝ) x ((t : ℝ) + h)) - V x := by
      simpa [H, Function.comp_def, ODE.nonautonomousSolution_self] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
          ((hV.differentiable (by decide) _).hasFDerivAt).comp_hasDerivAt u
            (ODE.hasDerivAt_nonautonomousSolution f hfc hflip (t : ℝ) x u)) hint_c
    have hsub_int :
        h⁻¹ * (V (ODE.nonautonomousSolution f hfc hflip (t : ℝ) x ((t : ℝ) + h)) - V x) -
          H (t : ℝ) x =
        h⁻¹ * ∫ u in (t : ℝ)..((t : ℝ) + h), (H u x - H (t : ℝ) x) := by
      rw [← hftc, intervalIntegral.integral_sub hint_c intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      field_simp [ne_of_gt hh]
    have hint_le : ‖∫ u in (t : ℝ)..((t : ℝ) + h), (H u x - H (t : ℝ) x)‖ ≤
        rightOscModulus H (t : ℝ) ((t : ℝ) + h) x * |((t : ℝ) + h) - (t : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hu
        exact norm_sub_le_rightOscModulus hH_cont (fun τ hτ ↦ hH_sub_bnd h ⟨hh.le, hh1⟩ τ hτ x)
          ⟨hu.1.le, hu.2⟩)
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh] at hint_le
    rw [hsub_int, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hh).le).trans_eq
      (by field_simp [ne_of_gt hh])
  let F_ode : ℝ → Ω → ℝ := fun h ω ↦
    h⁻¹ * (V (ODE.nonautonomousSolution f hfc hflip (t : ℝ) (Y ω) ((t : ℝ) + h)) - V (Y ω))
  have htend_ode : Tendsto (fun h : ℝ ↦ ∫ ω, F_ode h ω ∂P) (𝓝[Set.Ioi 0] 0)
      (𝓝 (∫ ω, H (t : ℝ) (Y ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 3 * CH * (1 + ‖Y ω‖ ^ 2))
      (eventually_nhdsWithin_of_forall fun h _ ↦ (continuous_const.mul ((hV.continuous.comp
        (hode_cont.comp (continuous_const.prodMk continuous_id))).sub
          hV.continuous)).comp_aestronglyMeasurable hY_asm)
      (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        refine ae_of_all P fun ω ↦ ?_; rw [Real.norm_eq_abs]
        have h2 := (rightOscModulus_le (H := H) (t := (t : ℝ)) (u := (t : ℝ) + h)
          (M := fun x ↦ 2 * CH * (1 + ‖x‖ ^ 2)) (hH_sub_bnd h ⟨hh.1.le, hh.2.le⟩)
            (Y ω)).trans_eq (max_eq_left (by positivity))
        have h4 : |F_ode h ω| ≤ |F_ode h ω - H (t : ℝ) (Y ω)| + |H (t : ℝ) (Y ω)| := by
          simpa using abs_add_le (F_ode h ω - H (t : ℝ) (Y ω)) (H (t : ℝ) (Y ω))
        linarith [hode_diff_quo h hh.1 hh.2.le (Y ω), hH_bnd (t : ℝ) ⟨le_rfl, by linarith⟩ (Y ω)])
      (hint_normY.const_mul (3 * CH))
      (by
        filter_upwards with ω
        have htend_os := (tendsto_rightOscModulus hH_cont (t : ℝ) (Y ω)).comp
          (tendsto_add_right_Ioi (t : ℝ))
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (Metric.tendsto_nhds.mp htend_os) ε hε]
          with h hh hosc
        dsimp only [Function.comp_def] at hosc
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (rightOscModulus_nonneg _ _ _ _)] at hosc
        rw [Real.dist_eq]; exact (hode_diff_quo h hh.1 hh.2.le (Y ω)).trans_lt hosc)
  have hgoal_eq :
      (fun h : ℝ ↦
        h⁻¹ * ∫ ω in {ω | ∑ k : κ, (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω) = 0},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P) =ᶠ[𝓝[Set.Ioi 0] 0]
      (fun h : ℝ ↦ Real.exp (-((∑ k : κ, (r k : ℝ)) * h)) * ∫ ω, F_ode h ω ∂P) := by
    filter_upwards [self_mem_nhdsWithin] with h (_ : 0 < h)
    let s : ℝ≥0 := Real.toNNReal ((t : ℝ) + h)
    have hs_coe : (s : ℝ) = (t : ℝ) + h := Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg t])
    have hts : t ≤ s := NNReal.coe_le_coe.mp (by rw [hs_coe]; linarith)
    let A0 : Set Ω := {ω | ∑ k : κ, (N k s ω - N k t ω) = 0}
    have hA0_mΔ : MeasurableSet[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω)
        inferInstance] A0 := (measurable_incr_sum N t s) (measurableSet_singleton 0)
    have hA0_ae : ∀ᵐ ω ∂P, ω ∈ A0 →
        (V (X s ω) - V (X t ω)) =
          V (ODE.nonautonomousSolution f hfc hflip (t : ℝ) (Y ω) (s : ℝ)) - V (Y ω) := by
      filter_upwards [ae_isSimpleDisjointCounting hN, hY_ae] with ω hpath hY hωA
      have hcount : ∑ k : κ, N k s ω = ∑ k : κ, N k t ω := Finset.sum_congr rfl fun k _ ↦ by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hωA k
          (Finset.mem_univ k)
        have hle : N k t ω ≤ N k s ω := ((isSimpleDisjointCounting_iff _).mp hpath).2.1 k hts
        omega
      have hXs : X s ω = ODE.nonautonomousSolution f hfc hflip (t : ℝ) (Y ω) (s : ℝ) := by
        dsimp [X]
        rw [← multiPoissonJumpSDEFlow_trans hfc hflip g N hpath ht₀t hts x₀,
          multiPoissonJumpSDEFlow_eq_of_count_eq hfc hflip g N hts _ hcount, ← hY]
      rw [hXs, hY]
    have hU_meas : Measurable[ℱ t]
        (fun ω ↦ V (ODE.nonautonomousSolution f hfc hflip (t : ℝ) (Y ω) (s : ℝ)) - V (Y ω)) :=
      ((hV.continuous.comp (hode_cont.comp (continuous_const.prodMk continuous_id))).sub
        hV.continuous).measurable.comp hY_meas
    rw [setIntegral_congr_ae ((comap_incr_le hN t s) _ hA0_mΔ) hA0_ae,
      setIntegral_of_isFilteredIndepPoisson_incr hN hts hU_meas hA0_mΔ,
      measureReal_sum_sub_eq_zero hN hts, hs_coe, add_sub_cancel_left]
    dsimp [F_ode]; rw [integral_const_mul]; ring
  have hY_eq_X : ∫ ω, H (t : ℝ) (Y ω) ∂P = ∫ ω, fderiv ℝ V (X t ω) (f (t : ℝ) (X t ω)) ∂P :=
    integral_congr_ae (hY_ae.mono fun ω hω ↦ by
      dsimp [H]; rw [hω, ODE.nonautonomousSolution_self])
  have hexp_1 : Tendsto (fun h : ℝ ↦ Real.exp (-((∑ k : κ, (r k : ℝ)) * h)))
      (𝓝[Set.Ioi 0] 0) (𝓝 1) := by simpa using tendsto_mul_exp_neg 1 (∑ k : κ, (r k : ℝ))
  simpa [hY_eq_X] using (hexp_1.mul htend_ode).congr' hgoal_eq.symm

private lemma tendsto_integral_A1_div_right {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0} (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖) (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖) (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) {t : ℝ≥0} (ht₀t : t₀ ≤ t) (k : κ) :
    let X := multiPoissonJumpSDEFlow f g N t₀ x₀
    Tendsto (fun h : ℝ ↦
        h⁻¹ * ∫ ω in {ω | (∑ i : κ, (N i (Real.toNNReal ((t : ℝ) + h)) ω - N i t ω)) = 1 ∧
            (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω) = 1},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((r k : ℝ) * ∫ ω, (V (X t ω + g k (t : ℝ) (X t ω)) - V (X t ω)) ∂P)) := by
  classical
  dsimp only
  let X := multiPoissonJumpSDEFlow f g N t₀ x₀
  obtain ⟨Y, hY_meas, hY_ae⟩ :=
    exists_filtered_measurable_flow_ae_eq hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ ht₀t
  have hY_asm : AEStronglyMeasurable Y P :=
    (aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN
      t₀ x₀ t).congr (EventuallyEq.symm hY_ae)
  have hint_normY : Integrable (fun ω ↦ 1 + ‖Y ω‖ ^ 2) P :=
    (integrable_one_add_norm_sq_flow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
      t₀ x₀ t).congr (by filter_upwards [hY_ae] with ω hω; rw [hω])
  let U : Ω → ℝ := fun ω ↦ V (Y ω + g k (t : ℝ) (Y ω)) - V (Y ω)
  have hU_cont : Continuous (fun x : E ↦ V (x + g k (t : ℝ) x) - V x) :=
    (hV.continuous.comp (continuous_id.add
      ((hg_cont k).comp (continuous_const.prodMk continuous_id)))).sub hV.continuous
  have hU_meas : Measurable[ℱ t] U := hU_cont.measurable.comp hY_meas
  have hU_int : Integrable U P :=
    (hint_normY.const_mul ((KV : ℝ) * (2 + 2 * (1 + (Lg : ℝ) + (Bg : ℝ)) ^ 2))).mono'
      (hU_cont.comp_aestronglyMeasurable hY_asm) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_add_jump_sub_le_sq V hV_quad (hg_lip k (t : ℝ)) (hg_zero k (t : ℝ)) (Y ω))
  let C_d : ℝ := ((Lf : ℝ) + 1) * ((Bf : ℝ) + 1) * Real.exp (Lf : ℝ)
  let C_y : ℝ := (1 + (Bf : ℝ)) * Real.exp (Lf : ℝ)
  let C_z : ℝ := (1 + (Lg : ℝ) + (Bg : ℝ)) * (1 + C_y)
  let C_w : ℝ := (1 + (Bf : ℝ)) * Real.exp (Lf : ℝ) * C_z
  let C_err : ℝ := 2 * (KD : ℝ) * (1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ))) *
    (C_d * (C_z + 1 + (Lg : ℝ)))
  let C_osc : ℝ := (KD : ℝ) * (1 + C_w + (1 + (Lg : ℝ) + (Bg : ℝ)))
  let E_h : ℝ → Ω → ℝ := fun h ω ↦ C_err * (1 + ‖Y ω‖ ^ 2) * h +
    C_osc * (1 + ‖Y ω‖) * rightOscModulus (g k) (t : ℝ) ((t : ℝ) + h) (Y ω)
  have hEh_meas : ∀ h : ℝ, Measurable[ℱ t] (E_h h) := fun h ↦
    ((((measurable_const.add (continuous_norm.pow 2).measurable).const_mul C_err).mul_const h).add
      (((measurable_const.add continuous_norm.measurable).const_mul C_osc).mul
        (measurable_rightOscModulus (hg_cont k) (t : ℝ) ((t : ℝ) + h)))).comp hY_meas
  let C_dom : ℝ := C_err + 4 * C_osc * ((Lg : ℝ) + (Bg : ℝ))
  have hEh_dom : ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ω : Ω,
      0 ≤ E_h h ω ∧ E_h h ω ≤ C_dom * (1 + ‖Y ω‖ ^ 2) := fun h hh ω ↦ by
    have hgk_unif : ∀ u ∈ Set.Icc (t : ℝ) ((t : ℝ) + h), ∀ x : E,
        ‖g k u x - g k (t : ℝ) x‖ ≤ 2 * ((Lg : ℝ) + (Bg : ℝ)) * (1 + ‖x‖) := fun u _ x ↦ by
      have h1 : ‖g k u x - g k (t : ℝ) x‖ ≤ 2 * ((Lg : ℝ) * ‖x‖ + (Bg : ℝ)) :=
        (norm_sub_le _ _).trans <| by
          linarith [norm_coeff_le (hg_lip k) (hg_zero k) u x,
            norm_coeff_le (hg_lip k) (hg_zero k) (t : ℝ) x]
      nlinarith only [h1, NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg, norm_nonneg x]
    have hosc_le : rightOscModulus (g k) (t : ℝ) ((t : ℝ) + h) (Y ω) ≤
        2 * ((Lg : ℝ) + (Bg : ℝ)) * (1 + ‖Y ω‖) :=
      (rightOscModulus_le hgk_unif (Y ω)).trans_eq (max_eq_left (by positivity))
    have hC_osc_nn : 0 ≤ C_osc := by dsimp [C_osc]; positivity
    have hC_err_nn : 0 ≤ C_err := by dsimp [C_err, C_osc]; positivity
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg hC_err_nn (by positivity)) hh.1.le)
      (mul_nonneg (mul_nonneg hC_osc_nn (by positivity)) (rightOscModulus_nonneg _ _ _ _)), ?_⟩
    have hterm1 := mul_le_of_le_one_right
      (mul_nonneg hC_err_nn (show 0 ≤ 1 + ‖Y ω‖ ^ 2 by positivity)) hh.2.le
    have hterm2 : C_osc * (1 + ‖Y ω‖) * rightOscModulus (g k) (t : ℝ) ((t : ℝ) + h) (Y ω) ≤
        4 * C_osc * ((Lg : ℝ) + (Bg : ℝ)) * (1 + ‖Y ω‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hosc_le (by positivity)).trans <| by
        calc C_osc * (1 + ‖Y ω‖) * (2 * ((Lg : ℝ) + (Bg : ℝ)) * (1 + ‖Y ω‖))
            = 2 * C_osc * ((Lg : ℝ) + (Bg : ℝ)) * (1 + ‖Y ω‖) ^ 2 := by ring
          _ ≤ 2 * C_osc * ((Lg : ℝ) + (Bg : ℝ)) * (2 * (1 + ‖Y ω‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (one_add_sq_le ‖Y ω‖) (by positivity)
          _ = 4 * C_osc * ((Lg : ℝ) + (Bg : ℝ)) * (1 + ‖Y ω‖ ^ 2) := by ring
    exact (add_le_add hterm1 hterm2).trans_eq (by dsimp [E_h, C_dom]; ring)
  have htend_Eh : Tendsto (fun h : ℝ ↦ ∫ ω, E_h h ω ∂P) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (bound := fun ω ↦ C_dom * (1 + ‖Y ω‖ ^ 2)) (f := fun _ ↦ (0 : ℝ))
      (eventually_nhdsWithin_of_forall fun h _ ↦
        ((hEh_meas h).mono (ℱ.le t) le_rfl).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        exact ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hEh_dom h hh ω).1]; exact (hEh_dom h hh ω).2)
      (hint_normY.const_mul C_dom)
      (by
        filter_upwards with ω
        have h1 : Tendsto (fun h : ℝ ↦ C_err * (1 + ‖Y ω‖ ^ 2) * h) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := C_err * (1 + ‖Y ω‖ ^ 2))).mul
            (continuousAt_id (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
        simpa [E_h] using h1.add <| by
          simpa using (tendsto_const_nhds (x := C_osc * (1 + ‖Y ω‖))).mul
            ((tendsto_rightOscModulus (hg_cont k) (t : ℝ) (Y ω)).comp
              (tendsto_add_right_Ioi (t : ℝ))))
  let R : ℝ := ∑ i : κ, (r i : ℝ)
  have hmain_bound : ∀ᶠ h in 𝓝[Set.Ioi 0] 0,
      |h⁻¹ * ∫ ω in {ω | (∑ i : κ, (N i (Real.toNNReal ((t : ℝ) + h)) ω - N i t ω)) = 1 ∧
            (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω) = 1},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P -
        (r k : ℝ) * Real.exp (-(R * h)) * ∫ ω, U ω ∂P| ≤
      (r k : ℝ) * Real.exp (-(R * h)) * ∫ ω, E_h h ω ∂P := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    let s : ℝ≥0 := Real.toNNReal ((t : ℝ) + h)
    have hs_coe : (s : ℝ) = (t : ℝ) + h :=
      Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg t, hh.1])
    have hts : t ≤ s := NNReal.coe_le_coe.mp (by rw [hs_coe]; linarith [hh.1])
    let A1k : Set Ω := {ω | (∑ i : κ, (N i s ω - N i t ω)) = 1 ∧ (N k s ω - N k t ω) = 1}
    have hA1k_mΔ : MeasurableSet[MeasurableSpace.comap (fun ω (i : κ) ↦ N i s ω - N i t ω)
        inferInstance] A1k :=
      ((measurable_incr_sum N t s) (measurableSet_singleton 1)).inter
        ((measurable_incr_coord N t s k) (measurableSet_singleton 1))
    have hP_A1k : P.real A1k = (r k : ℝ) * h * Real.exp (-(R * h)) := by
      rw [measureReal_sum_sub_eq_one_and_coord hN hts k, hs_coe, add_sub_cancel_left]
    have hdiff_int : Integrable (fun ω ↦ V (X s ω) - V (X t ω)) P :=
      (integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀
        V hV hV_quad s).sub (integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip
          hg_zero hN t₀ x₀ V hV hV_quad t)
    have hae_err : ∀ᵐ ω ∂P.restrict A1k, ‖V (X s ω) - V (X t ω) - U ω‖ ≤ E_h h ω := by
      refine (ae_restrict_iff' ((comap_incr_le hN t s) _ hA1k_mΔ)).mpr ?_
      filter_upwards [ae_isSimpleDisjointCounting hN, hY_ae] with ω hpath hY hωA
      have hsub_sum : ∀ i, N i t ω ≤ N i s ω := fun i ↦
        ((isSimpleDisjointCounting_iff _).mp hpath).2.1 i hts
      have hsum_eq : ∑ i : κ, N i s ω = ∑ i : κ, N i t ω + 1 := by
        have h1 := hωA.1; rw [Finset.sum_tsub_distrib _ (fun i _ ↦ hsub_sum i)] at h1
        have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hsub_sum i; omega
      have hk_eq : N k s ω = N k t ω + 1 := by have h1 := hωA.2; have hle := hsub_sum k; omega
      have hfc := continuous_time_of_uncurry hf_cont
      have hflip := lipschitzWith_of_norm_sub_le hf_lip
      have htrans : X s ω = multiPoissonJumpSDEFlow f g N t (Y ω) s ω := by
        dsimp [X]; rw [← multiPoissonJumpSDEFlow_trans hfc hflip g N hpath ht₀t hts x₀, hY]
      obtain ⟨τ, htτ, hτs, hsingle⟩ := multiPoissonJumpSDEFlow_eq_single_jump hfc hflip g N hpath
        hts (Y ω) k hsum_eq hk_eq
      have hbnd := abs_single_jump_lyapunov_sub_le hfc hflip hf_zero (hg_cont k) (hg_lip k)
        (hg_zero k) V hV hV_grad (NNReal.coe_le_coe.mpr htτ.le) (NNReal.coe_le_coe.mpr hτs)
        (by rw [hs_coe]; linarith [hh.2]) (Y ω)
      have heq_sub : V (X s ω) - V (X t ω) - U ω = V (X s ω) - V (Y ω + g k (t : ℝ) (Y ω)) := by
        dsimp [U]; rw [hY]; ring
      rw [Real.norm_eq_abs, heq_sub, htrans, hsingle]
      exact hbnd.trans_eq
        (by dsimp only [E_h, C_err, C_osc, C_w, C_z, C_y, C_d]; rw [hs_coe]; ring)
    have hEh_int : Integrable (E_h h) P := (hint_normY.const_mul C_dom).mono'
      ((hEh_meas h).mono (ℱ.le t) le_rfl).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hEh_dom h hh ω).1]; exact (hEh_dom h hh ω).2)
    have hint_err : |∫ ω in A1k, (V (X s ω) - V (X t ω)) ∂P - ∫ ω in A1k, U ω ∂P| ≤
        ∫ ω in A1k, E_h h ω ∂P := by
      rw [← integral_sub hdiff_int.integrableOn hU_int.integrableOn]
      exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (hdiff_int.sub hU_int).norm.integrableOn hEh_int.integrableOn hae_err)
    have hne : h ≠ 0 := ne_of_gt hh.1
    have hmul_eq : h⁻¹ * ∫ ω in A1k, (V (X s ω) - V (X t ω)) ∂P -
          (r k : ℝ) * Real.exp (-(R * h)) * ∫ ω, U ω ∂P =
        h⁻¹ * (∫ ω in A1k, (V (X s ω) - V (X t ω)) ∂P - ∫ ω in A1k, U ω ∂P) := by
      rw [setIntegral_of_isFilteredIndepPoisson_incr hN hts hU_meas hA1k_mΔ, hP_A1k]
      field_simp [hne]
    have hEh_eq : (r k : ℝ) * Real.exp (-(R * h)) * ∫ ω, E_h h ω ∂P =
        h⁻¹ * ∫ ω in A1k, E_h h ω ∂P := by
      rw [setIntegral_of_isFilteredIndepPoisson_incr hN hts (hEh_meas h) hA1k_mΔ, hP_A1k]
      field_simp [hne]
    rw [hmul_eq, abs_mul, abs_of_pos (inv_pos.mpr hh.1), hEh_eq]
    exact mul_le_mul_of_nonneg_left hint_err (inv_pos.mpr hh.1).le
  have htend_exp := tendsto_mul_exp_neg (r k : ℝ) R
  have hU_eq_X : ∫ ω, U ω ∂P = ∫ ω, (V (X t ω + g k (t : ℝ) (X t ω)) - V (X t ω)) ∂P :=
    integral_congr_ae (by filter_upwards [hY_ae] with ω hω; dsimp [U]; rw [hω])
  rw [← hU_eq_X]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (htend_exp.mul tendsto_const_nhds).sub (htend_exp.mul htend_Eh))
    (by simpa using (htend_exp.mul tendsto_const_nhds).add (htend_exp.mul htend_Eh))
    (hmain_bound.mono fun h hh ↦ by linarith [abs_le.mp hh])
    (hmain_bound.mono fun h hh ↦ by linarith [abs_le.mp hh])

private lemma tendsto_integral_A2_div_right {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Fintype κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0} (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖) (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖) (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2)) {t : ℝ≥0} (ht₀t : t₀ ≤ t) :
    let X := multiPoissonJumpSDEFlow f g N t₀ x₀
    Tendsto (fun h : ℝ ↦
        h⁻¹ * ∫ ω in {ω | 2 ≤ ∑ k : κ, (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω)},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  classical
  dsimp only
  let X := multiPoissonJumpSDEFlow f g N t₀ x₀
  obtain ⟨Y, hY_meas, hY_ae⟩ :=
    exists_filtered_measurable_flow_ae_eq hf_cont hf_lip hf_zero hg_cont hN t₀ x₀ ht₀t
  have hint_normY : Integrable (fun ω ↦ 1 + ‖Y ω‖ ^ 2) P :=
    (integrable_one_add_norm_sq_flow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
      t₀ x₀ t).congr (by filter_upwards [hY_ae] with ω hω; rw [hω])
  let M₁ : ℝ := Real.exp ((Lf : ℝ) + (Bf : ℝ))
  let b : ℝ := 1 + (Lg : ℝ) + (Bg : ℝ)
  let c : ℝ := 2 * Real.log b
  let R : ℝ := ∑ k : κ, (r k : ℝ)
  have hb_ge1 : 1 ≤ b := by dsimp [b]; linarith [NNReal.coe_nonneg Lg, NNReal.coe_nonneg Bg]
  have hb_pos : 0 < b := by linarith
  have hc_nn : 0 ≤ c := mul_nonneg zero_le_two (Real.log_nonneg hb_ge1)
  let U₁ : Ω → ℝ := fun ω ↦ (KV : ℝ) * (1 + ‖Y ω‖ ^ 2)
  let U₂ : Ω → ℝ := fun ω ↦ (KV : ℝ) * (1 + 2 * M₁ ^ 2) * (1 + ‖Y ω‖ ^ 2)
  have hU₁_meas : Measurable[ℱ t] U₁ :=
    ((measurable_const.add (continuous_norm.pow 2).measurable).const_mul (KV : ℝ)).comp hY_meas
  have hU₂_meas : Measurable[ℱ t] U₂ := ((measurable_const.add
    (continuous_norm.pow 2).measurable).const_mul ((KV : ℝ) * (1 + 2 * M₁ ^ 2))).comp hY_meas
  let C₁ : ℝ := ∫ ω, U₁ ω ∂P
  let C₂ : ℝ := ∫ ω, U₂ ω ∂P
  have hbound : ∀ᶠ h in 𝓝[Set.Ioi 0] 0,
      |h⁻¹ * ∫ ω in {ω | 2 ≤ ∑ k : κ, (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω)},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P| ≤
        h⁻¹ * (C₁ * (1 - Real.exp (-(R * h)) - (R * h) * Real.exp (-(R * h))) +
          C₂ * (Real.exp ((R * h) * (Real.exp c - 1)) - Real.exp (-(R * h)) -
            ((R * h) * Real.exp (-(R * h))) * Real.exp c)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    let s : ℝ≥0 := Real.toNNReal ((t : ℝ) + h)
    have hs_coe : (s : ℝ) = (t : ℝ) + h :=
      Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg t, hh.1])
    have hts : t ≤ s := NNReal.coe_le_coe.mp (by rw [hs_coe]; linarith [hh.1])
    let A2 : Set Ω := {ω | 2 ≤ ∑ k : κ, (N k s ω - N k t ω)}
    have hA2_mΔ : MeasurableSet[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω)
        inferInstance] A2 := (measurable_incr_sum N t s) measurableSet_Ici
    let Z : Ω → ℝ := fun ω ↦ Real.exp (c * ((∑ k : κ, (N k s ω - N k t ω) : ℕ) : ℝ))
    have hZ_mΔ : Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω)
        inferInstance] Z :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        (measurable_of_countable (Nat.cast : ℕ → ℝ))).comp (measurable_incr_sum N t s)
    have hlaw := hasLaw_sum_sub_poissonMeasure hN hts
    have hU₁_int : Integrable U₁ P := hint_normY.const_mul (KV : ℝ)
    have hU₂_int : Integrable U₂ P := hint_normY.const_mul ((KV : ℝ) * (1 + 2 * M₁ ^ 2))
    have hUZ_int : Integrable (fun ω ↦ U₂ ω * Z ω) P :=
      (indepFun_of_isFilteredIndepPoisson_incr hN hts hU₂_meas hZ_mΔ).integrable_mul hU₂_int
        (hlaw.integrable_comp (f := fun n : ℕ ↦ Real.exp (c * (n : ℝ)))
          ((TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure
            ((∑ k : κ, r k) * (s - t)) c).comp_measurable (measurable_of_countable Nat.cast)))
    have hdiff_int : Integrable (fun ω ↦ V (X s ω) - V (X t ω)) P :=
      (integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀
        V hV hV_quad s).sub (integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip
          hg_zero hN t₀ x₀ V hV hV_quad t)
    have hae_bnd : ∀ᵐ ω ∂P, |V (X s ω) - V (X t ω)| ≤ U₁ ω + U₂ ω * Z ω := by
      filter_upwards [ae_isSimpleDisjointCounting hN, hY_ae] with ω hpath hY
      have hm_path : ∀ k, Monotone (fun u ↦ N k u ω) :=
        ((isSimpleDisjointCounting_iff _).mp hpath).2.1
      have hfc := continuous_time_of_uncurry hf_cont
      have hflip := lipschitzWith_of_norm_sub_le hf_lip
      have htrans : X s ω = multiPoissonJumpSDEFlow f g N t (Y ω) s ω := by
        dsimp [X]; rw [← multiPoissonJumpSDEFlow_trans hfc hflip g N hpath ht₀t hts x₀, hY]
      have hnorm := norm_multiPoissonJumpSDEFlow_le hfc hflip hf_zero hg_lip hg_zero N
        hts (Y ω) ω
      rw [← htrans, (Finset.sum_tsub_distrib _ (fun k _ ↦ hm_path k hts)).symm] at hnorm
      have hnorm' : ‖X s ω‖ ≤ M₁ * (1 + ‖Y ω‖) * b ^ (∑ k : κ, (N k s ω - N k t ω)) := by
        have h1 : (1 + ‖Y ω‖) * Real.exp (((Lf : ℝ) + (Bf : ℝ)) * ((s : ℝ) - (t : ℝ))) ≤
            M₁ * (1 + ‖Y ω‖) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            (mul_le_of_le_one_right (add_nonneg Lf.val_nonneg Bf.val_nonneg)
              (by rw [hs_coe]; linarith [hh.2]))) (by positivity)
        linarith [hnorm.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hb_pos.le _))]
      have hZ_eq : (b ^ (∑ k : κ, (N k s ω - N k t ω))) ^ 2 = Z ω := by
        rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos,
          Nat.cast_mul, Nat.cast_ofNat]
        dsimp [Z, c]; congr 1; ring
      have hsq_s : 1 + ‖X s ω‖ ^ 2 ≤ (1 + 2 * M₁ ^ 2) * (1 + ‖Y ω‖ ^ 2) * Z ω := by
        have hsq' : ‖X s ω‖ ^ 2 ≤ M₁ ^ 2 * (1 + ‖Y ω‖) ^ 2 * Z ω :=
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm').trans_eq
            (by rw [← hZ_eq]; ring)
        have hsq'' : ‖X s ω‖ ^ 2 ≤ 2 * M₁ ^ 2 * (1 + ‖Y ω‖ ^ 2) * Z ω :=
          hsq'.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_add_sq_le ‖Y ω‖) (sq_nonneg _))
              (Real.exp_pos _).le).trans_eq (by ring))
        have h1_le : 1 ≤ (1 + ‖Y ω‖ ^ 2) * Z ω :=
          one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _))
            (Real.one_le_exp (mul_nonneg hc_nn (Nat.cast_nonneg _)))
        linarith only [hsq'', h1_le, show (1 + 2 * M₁ ^ 2) * (1 + ‖Y ω‖ ^ 2) * Z ω =
          (1 + ‖Y ω‖ ^ 2) * Z ω + 2 * M₁ ^ 2 * (1 + ‖Y ω‖ ^ 2) * Z ω by ring]
      have hXt : X t ω = Y ω := hY.symm
      calc |V (X s ω) - V (X t ω)| ≤ |V (X s ω)| + |V (X t ω)| := abs_sub _ _
        _ ≤ (KV : ℝ) * (1 + ‖X s ω‖ ^ 2) + (KV : ℝ) * (1 + ‖X t ω‖ ^ 2) :=
            add_le_add (hV_quad _) (hV_quad _)
        _ ≤ (KV : ℝ) * ((1 + 2 * M₁ ^ 2) * (1 + ‖Y ω‖ ^ 2) * Z ω) +
              (KV : ℝ) * (1 + ‖Y ω‖ ^ 2) := by rw [hXt]; gcongr
        _ = U₁ ω + U₂ ω * Z ω := by dsimp [U₁, U₂]; ring
    have hint_A2 : |∫ ω in A2, (V (X s ω) - V (X t ω)) ∂P| ≤
        (∫ ω in A2, U₁ ω ∂P) + ∫ ω in A2, U₂ ω * Z ω ∂P := by
      rw [← integral_add hU₁_int.integrableOn hUZ_int.integrableOn]
      exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
        hdiff_int.norm.integrableOn (hU₁_int.add hUZ_int).integrableOn
        (ae_restrict_of_ae (by filter_upwards [hae_bnd] with ω hω; rwa [Real.norm_eq_abs])))
    have hU₂_fac : ∫ ω in A2, U₂ ω * Z ω ∂P =
        C₂ * (Real.exp ((R * h) * (Real.exp c - 1)) - Real.exp (-(R * h)) -
          ((R * h) * Real.exp (-(R * h))) * Real.exp c) := by
      rw [setIntegral_mul_of_isFilteredIndepPoisson_incr hN hts hU₂_meas hZ_mΔ hA2_mΔ,
        ← integral_indicator ((comap_incr_le hN t s) _ hA2_mΔ),
        integral_indicator_ge_two_exp_mul hlaw c, NNReal.coe_mul, NNReal.coe_sum,
        NNReal.coe_sub hts, hs_coe, add_sub_cancel_left]
    rw [setIntegral_of_isFilteredIndepPoisson_incr hN hts hU₁_meas hA2_mΔ,
      measureReal_sum_sub_ge_two hN hts, hU₂_fac, hs_coe, add_sub_cancel_left] at hint_A2
    rw [abs_mul, abs_of_pos (inv_pos.mpr hh.1)]
    exact mul_le_mul_of_nonneg_left hint_A2 (inv_pos.mpr hh.1).le
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_poisson_tail_exp_div R C₁ C₂ c) (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound)

end DynkinHelpers

/-! ### Dynkin expectation differentiation and integral evolution formulas -/

section DynkinFormulas

/-- **Dynkin right-differentiability theorem**: for every $t \ge t_0$, the expected Lyapunov map
$u \mapsto \mathbb{E}[V(X(t_0, x_0, u_+))]$ is right-differentiable at $t$ with right derivative
$\mathbb{E}[(\mathcal{L}V)(t, X(t_0, x_0, t))]$.

All results hold under the standard Lean axioms. -/
theorem hasDerivWithinAt_expectation_lyapunov {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0} (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖) (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖) (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) {t : ℝ≥0} (ht₀t : t₀ ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ ∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P)
      (∫ ω, multiPoissonJumpGenerator f g r V (t : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω) ∂P)
      (Set.Ici (t : ℝ)) (t : ℝ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let X := multiPoissonJumpSDEFlow f g N t₀ x₀
  have hsum_tend := ((tendsto_integral_A0_div_right hf_cont hf_lip hf_zero hg_cont hg_lip
    hg_zero hN t₀ x₀ V hV hV_grad ht₀t).add (tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_integral_A1_div_right hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN t₀ x₀ V hV
        hV_quad hV_grad ht₀t k)).add (tendsto_integral_A2_div_right hf_cont hf_lip hf_zero hg_cont
          hg_lip hg_zero hN t₀ x₀ V hV hV_quad ht₀t)
  rw [add_zero] at hsum_tend
  have hgen_eq :
      (∫ ω, fderiv ℝ V (X t ω) (f (t : ℝ) (X t ω)) ∂P) +
        (∑ k : κ, (r k : ℝ) * ∫ ω, (V (X t ω + g k (t : ℝ) (X t ω)) - V (X t ω)) ∂P) =
      ∫ ω, multiPoissonJumpGenerator f g r V (t : ℝ) (X t ω) ∂P := by
    have hasm := aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hN
      t₀ x₀ t
    have hint_norm := integrable_one_add_norm_sq_flow hf_cont hf_lip hf_zero hg_cont hg_lip
      hg_zero hN t₀ x₀ t
    have hint_drift : Integrable (fun ω ↦ fderiv ℝ V (X t ω) (f (t : ℝ) (X t ω))) P :=
      (hint_norm.const_mul (2 * (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1))).mono'
        (((hV.continuous_fderiv (by decide)).clm_apply
          (hf_cont.comp (continuous_const.prodMk continuous_id))).comp_aestronglyMeasurable hasm)
        (ae_of_all P fun ω ↦ by
          have h1 := ((fderiv ℝ V (X t ω)).le_opNorm _).trans (mul_le_mul (hV_grad _)
            (norm_coeff_le hf_lip hf_zero (t : ℝ) (X t ω)) (norm_nonneg _) (by positivity))
          calc ‖fderiv ℝ V (X t ω) (f (t : ℝ) (X t ω))‖
              ≤ (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖X t ω‖) ^ 2 :=
                (h1.trans (mul_le_mul_of_nonneg_left
                  (linear_mul_add_le Lf.val_nonneg Bf.val_nonneg (norm_nonneg _))
                  (by positivity))).trans_eq (by ring)
            _ ≤ 2 * (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) * (1 + ‖X t ω‖ ^ 2) :=
                (mul_le_mul_of_nonneg_left (one_add_sq_le ‖X t ω‖)
                  (show 0 ≤ (KD : ℝ) * ((Lf : ℝ) + (Bf : ℝ) + 1) by positivity)).trans_eq
                    (by ring))
    have hint_jump : ∀ k : κ,
        Integrable (fun ω ↦ (r k : ℝ) * (V (X t ω + g k (t : ℝ) (X t ω)) - V (X t ω))) P :=
      fun k ↦ (hint_norm.const_mul
        ((r k : ℝ) * (KV : ℝ) * (2 + 2 * (1 + (Lg : ℝ) + (Bg : ℝ)) ^ 2))).mono'
        ((continuous_const.mul ((hV.continuous.comp (continuous_id.add ((hg_cont k).comp
          (continuous_const.prodMk continuous_id)))).sub hV.continuous)).comp_aestronglyMeasurable
            hasm) (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (r k))]
          exact (mul_le_mul_of_nonneg_left (abs_add_jump_sub_le_sq V hV_quad (hg_lip k (t : ℝ))
            (hg_zero k (t : ℝ)) (X t ω)) (NNReal.coe_nonneg (r k))).trans_eq (by ring))
    simp_rw [multiPoissonJumpGenerator_def]
    rw [integral_add hint_drift (integrable_finsetSum _ fun k _ ↦ hint_jump k),
      integral_finsetSum _ fun k _ ↦ hint_jump k]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  rw [hgen_eq] at hsum_tend
  have hpart :
      (fun h : ℝ ↦ h⁻¹ * ((∫ ω, V (X (Real.toNNReal ((t : ℝ) + h)) ω) ∂P) - ∫ ω, V (X t ω) ∂P))
        =ᶠ[𝓝[Set.Ioi 0] 0]
      (fun h : ℝ ↦
        (h⁻¹ * ∫ ω in {ω | ∑ k : κ, (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω) = 0},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P) +
        (∑ k : κ, h⁻¹ * ∫ ω in
            {ω | (∑ i : κ, (N i (Real.toNNReal ((t : ℝ) + h)) ω - N i t ω)) = 1 ∧
              (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω) = 1},
            (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P) +
        (h⁻¹ * ∫ ω in {ω | 2 ≤ ∑ k : κ, (N k (Real.toNNReal ((t : ℝ) + h)) ω - N k t ω)},
          (V (X (Real.toNNReal ((t : ℝ) + h)) ω) - V (X t ω)) ∂P)) := by
    filter_upwards [self_mem_nhdsWithin] with h (_ : 0 < h)
    let s : ℝ≥0 := Real.toNNReal ((t : ℝ) + h)
    let F : Ω → ℝ := fun ω ↦ V (X s ω) - V (X t ω)
    have hint_s := integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
      t₀ x₀ V hV hV_quad s
    have hint_t := integrable_lyapunov_at_time hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
      t₀ x₀ V hV hV_quad t
    have hF_int : Integrable F P := hint_s.sub hint_t
    let A0 : Set Ω := {ω | ∑ k : κ, (N k s ω - N k t ω) = 0}
    let A1 : κ → Set Ω := fun k ↦
      {ω | (∑ i : κ, (N i s ω - N i t ω)) = 1 ∧ (N k s ω - N k t ω) = 1}
    let A2 : Set Ω := {ω | 2 ≤ ∑ k : κ, (N k s ω - N k t ω)}
    have hmΔ_le := comap_incr_le hN t s; have hm_sum := measurable_incr_sum N t s
    have hA0_m : MeasurableSet A0 := hmΔ_le _ (hm_sum (measurableSet_singleton 0))
    have hA1_m : ∀ k, MeasurableSet (A1 k) := fun k ↦ hmΔ_le _ ((hm_sum
      (measurableSet_singleton 1)).inter
        ((measurable_incr_coord N t s k) (measurableSet_singleton 1)))
    have hA2_m : MeasurableSet A2 := hmΔ_le _ (hm_sum measurableSet_Ici)
    have hsum_int : Integrable (fun ω ↦ ∑ k : κ, (A1 k).indicator F ω) P :=
      integrable_finsetSum _ fun k _ ↦ hF_int.indicator (hA1_m k)
    have h01_int : Integrable (fun ω ↦ A0.indicator F ω + ∑ k : κ, (A1 k).indicator F ω) P :=
      (hF_int.indicator hA0_m).add hsum_int
    rw [← integral_sub hint_s hint_t]
    change h⁻¹ * ∫ ω, F ω ∂P = _
    rw [show ∫ ω, F ω ∂P =
        (∫ ω in A0, F ω ∂P) + (∑ k : κ, ∫ ω in A1 k, F ω ∂P) + (∫ ω in A2, F ω ∂P) by
      rw [integral_congr_ae (ae_of_all P fun ω ↦ sum_indicator_sum_sub_partition N t s F ω),
        integral_add h01_int (hF_int.indicator hA2_m),
        integral_add (hF_int.indicator hA0_m) hsum_int,
        integral_finsetSum _ fun k _ ↦ hF_int.indicator (hA1_m k),
        integral_indicator hA0_m, integral_indicator hA2_m]
      simp_rw [integral_indicator (hA1_m _)], mul_add, mul_add, Finset.mul_sum]
  have hIci_diff : Set.Ici (t : ℝ) \ {(t : ℝ)} = Set.Ioi (t : ℝ) := by
    ext u; simp [lt_iff_le_and_ne, ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hIci_diff]
  have hsub_tend : Tendsto (fun u : ℝ ↦ u - (t : ℝ)) (𝓝[Set.Ioi (t : ℝ)] (t : ℝ))
      (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuousAt_id (x := (t : ℝ))).tendsto.sub
        (tendsto_const_nhds (x := (t : ℝ)))).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u (hu : (t : ℝ) < u) ↦ by simpa using sub_pos.mpr hu)
  refine ((hsum_tend.congr' hpart.symm).comp hsub_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (_ : (t : ℝ) < u)
  dsimp [X]; simp only [slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel, Real.toNNReal_coe]

/-- **Dynkin integral formula**: for all $t_0 \le s \le t$, the expected generator
$u \mapsto \mathbb{E}[(\mathcal{L}V)(u, X(t_0, x_0, u_+))]$ is interval integrable on $[s, t]$ and
\[
  \mathbb{E}[V(X(t_0, x_0, t))] - \mathbb{E}[V(X(t_0, x_0, s))]
  = \int_s^t \mathbb{E}[(\mathcal{L}V)(u, X(t_0, x_0, u_+))]\,\mathrm{d}u.
\] -/
theorem expectation_sub_eq_integral_generator {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0} (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖) (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖) (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2)) (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {s t : ℝ≥0} (ht₀s : t₀ ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun u : ℝ ↦ ∫ ω, multiPoissonJumpGenerator f g r V u
        (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P)
      volume (s : ℝ) (t : ℝ) ∧
      (∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω) ∂P) -
        (∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ s ω) ∂P) =
      ∫ u in (s : ℝ)..(t : ℝ), ∫ ω, multiPoissonJumpGenerator f g r V u
        (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P := by
  let F_exp : ℝ → ℝ := fun u ↦
    ∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P
  let G_gen : ℝ → ℝ := fun u ↦ ∫ ω, multiPoissonJumpGenerator f g r V u
    (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hG_int : IntervalIntegrable G_gen volume (s : ℝ) (t : ℝ) :=
    ContinuousOn.intervalIntegrable_of_Icc hst' fun u hu ↦ by
      have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u :=
        Real.coe_toNNReal u (le_trans (NNReal.coe_nonneg s) hu.1)
      rcases eq_or_lt_of_le hu.1 with rfl | hsu
      · exact (continuousWithinAt_expectation_generator_right hf_cont hf_lip hf_zero hg_cont
          hg_lip hg_zero hN t₀ x₀ V hV hV_quad hV_grad ht₀s).mono Set.Icc_subset_Ici_self
      · have hc := continuousAt_expectation_generator hf_cont hf_lip hf_zero hg_cont hg_lip
          hg_zero hN t₀ x₀ V hV hV_quad hV_grad
          (ht₀s.trans_lt (NNReal.coe_lt_coe.mp (hu_coe.symm ▸ hsu)))
        rw [hu_coe] at hc; exact hc.continuousWithinAt
  have hF_cont : ContinuousOn F_exp (Set.Icc (s : ℝ) (t : ℝ)) := fun u hu ↦ by
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u :=
      Real.coe_toNNReal u (le_trans (NNReal.coe_nonneg s) hu.1)
    rcases eq_or_lt_of_le hu.1 with rfl | hsu
    · exact (hasDerivWithinAt_expectation_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip
        hg_zero hN t₀ x₀ V hV hV_quad hV_grad ht₀s).continuousWithinAt.mono
          Set.Icc_subset_Ici_self
    · have hc := continuousAt_expectation_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip
        hg_zero hN t₀ x₀ V hV hV_quad (ht₀s.trans_lt (NNReal.coe_lt_coe.mp (hu_coe.symm ▸ hsu)))
      rw [hu_coe] at hc; exact hc.continuousWithinAt
  have hF_deriv : ∀ x ∈ Set.Ioo (s : ℝ) (t : ℝ),
      HasDerivWithinAt F_exp (G_gen x) (Set.Ioi x) x := fun x hx ↦ by
    have hx_coe : ((Real.toNNReal x : ℝ≥0) : ℝ) = x :=
      Real.coe_toNNReal x (le_trans (NNReal.coe_nonneg s) hx.1.le)
    have hdw := hasDerivWithinAt_expectation_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip
      hg_zero hN t₀ x₀ V hV hV_quad hV_grad
      (ht₀s.trans (NNReal.coe_le_coe.mp (hx_coe.symm ▸ hx.1.le)))
    rw [hx_coe] at hdw; exact hdw.mono Set.Ioi_subset_Ici_self
  exact ⟨hG_int, by simpa [F_exp, Real.toNNReal_coe] using
    (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      hst' hF_cont hF_deriv hG_int).symm⟩

/-- **Two-sided differentiability at strictly positive offsets**: for every $t > t_0$, the
expected Lyapunov map $u \mapsto \mathbb{E}[V(X(t_0, x_0, u_+))]$ is two-sided differentiable
at $t$ with derivative $\mathbb{E}[(\mathcal{L}V)(t, X(t_0, x_0, t))]$. -/
theorem hasDerivAt_expectation_lyapunov {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0} (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖) (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖) (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N r)
    (t₀ : ℝ≥0) (x₀ : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV KD : ℝ≥0}
    (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) {t : ℝ≥0} (ht₀t : t₀ < t) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P)
      (∫ ω, multiPoissonJumpGenerator f g r V (t : ℝ)
        (multiPoissonJumpSDEFlow f g N t₀ x₀ t ω) ∂P) (t : ℝ) := by
  let F_exp : ℝ → ℝ := fun u ↦
    ∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P
  let G_gen : ℝ → ℝ := fun u ↦ ∫ ω, multiPoissonJumpGenerator f g r V u
    (multiPoissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P
  let mid : ℝ := ((t₀ : ℝ) + (t : ℝ)) / 2
  have hlt : (t₀ : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr ht₀t
  have hmid_mem : (t : ℝ) ∈ Set.Ioo mid ((t : ℝ) + 1) :=
    ⟨by dsimp [mid]; linarith [hlt], by linarith⟩
  have hint := (expectation_sub_eq_integral_generator hf_cont hf_lip hf_zero hg_cont hg_lip
    hg_zero hN t₀ x₀ V hV hV_quad hV_grad le_rfl ht₀t.le).1
  have hcont_at : ∀ u ∈ Set.Ioo mid ((t : ℝ) + 1), ContinuousAt G_gen u := fun u hu ↦ by
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u
      (by dsimp [mid] at hu; linarith [NNReal.coe_nonneg t₀, NNReal.coe_nonneg t, hu.1])
    have ht₀u : t₀ < Real.toNNReal u :=
      NNReal.coe_lt_coe.mp (by rw [hu_coe]; dsimp [mid] at hu; linarith [hu.1, hlt])
    simpa [hu_coe] using continuousAt_expectation_generator hf_cont hf_lip hf_zero hg_cont
      hg_lip hg_zero hN t₀ x₀ V hV hV_quad hV_grad ht₀u
  have hderiv_int := (intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcont_at (t : ℝ) hmid_mem)
    (hcont_at (t : ℝ) hmid_mem)).const_add
      (∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ t₀ ω) ∂P)
  have hev : (fun u : ℝ ↦ (∫ ω, V (multiPoissonJumpSDEFlow f g N t₀ x₀ t₀ ω) ∂P) +
      ∫ x in (t₀ : ℝ)..u, G_gen x) =ᶠ[𝓝 (t : ℝ)] F_exp := by
    filter_upwards [Ioo_mem_nhds hmid_mem.1 hmid_mem.2] with u hu
    have hu_coe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u
      (by dsimp [mid] at hu; linarith [NNReal.coe_nonneg t₀, NNReal.coe_nonneg t, hu.1])
    have ht₀u : t₀ ≤ Real.toNNReal u :=
      NNReal.coe_le_coe.mp (by rw [hu_coe]; dsimp [mid] at hu; linarith [hu.1, hlt])
    have hsub := (expectation_sub_eq_integral_generator hf_cont hf_lip hf_zero hg_cont hg_lip
      hg_zero hN t₀ x₀ V hV hV_quad hV_grad le_rfl ht₀u).2
    rw [hu_coe] at hsub; dsimp [F_exp, G_gen]; linarith [hsub]
  simpa [G_gen, Real.toNNReal_coe] using hderiv_int.congr_of_eventuallyEq hev.symm

/-- Single-channel specialization of `ProbabilityTheory.hasDerivWithinAt_expectation_lyapunov`
for autonomous drift and jump coefficients $(f, g)$ and Poisson process $N$ of rate $r$. -/
theorem hasDerivWithinAt_expectation_lyapunov_single {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r) (t₀ : ℝ≥0) (x₀ : E)
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV KD : ℝ≥0} (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) {t : ℝ≥0} (ht₀t : t₀ ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ ∫ ω, V (poissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P)
      (∫ ω, poissonJumpGenerator f g r V (poissonJumpSDEFlow f g N t₀ x₀ t ω) ∂P)
      (Set.Ici (t : ℝ)) (t : ℝ) := by
  simpa [poissonJumpSDEFlow_def, poissonJumpGenerator_def, multiPoissonJumpGenerator_def] using
    hasDerivWithinAt_expectation_lyapunov (f := fun _ x ↦ f x) (g := fun (_ : Unit) _ x ↦ g x)
      (hf_cont.comp continuous_snd) (fun _ x y ↦ hf_lip x y) (Bf := ‖f 0‖₊) (fun _ ↦ le_rfl)
      (fun _ ↦ hg_cont.comp continuous_snd) (fun _ _ x y ↦ hg_lip x y) (Bg := ‖g 0‖₊)
      (fun _ _ ↦ le_rfl) hN.isFilteredIndepPoisson t₀ x₀ V hV hV_quad hV_grad ht₀t

/-- Single-channel specialization of `ProbabilityTheory.expectation_sub_eq_integral_generator`
for autonomous drift and jump coefficients $(f, g)$ and Poisson process $N$ of rate $r$. -/
theorem expectation_sub_eq_integral_generator_single {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r) (t₀ : ℝ≥0) (x₀ : E)
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV KD : ℝ≥0} (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) {s t : ℝ≥0} (ht₀s : t₀ ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun u : ℝ ↦ ∫ ω, poissonJumpGenerator f g r V
        (poissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P) volume (s : ℝ) (t : ℝ) ∧
      (∫ ω, V (poissonJumpSDEFlow f g N t₀ x₀ t ω) ∂P) -
        (∫ ω, V (poissonJumpSDEFlow f g N t₀ x₀ s ω) ∂P) =
      ∫ u in (s : ℝ)..(t : ℝ), ∫ ω, poissonJumpGenerator f g r V
        (poissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P := by
  simpa [poissonJumpSDEFlow_def, poissonJumpGenerator_def, multiPoissonJumpGenerator_def] using
    expectation_sub_eq_integral_generator (f := fun _ x ↦ f x) (g := fun (_ : Unit) _ x ↦ g x)
      (hf_cont.comp continuous_snd) (fun _ x y ↦ hf_lip x y) (Bf := ‖f 0‖₊) (fun _ ↦ le_rfl)
      (fun _ ↦ hg_cont.comp continuous_snd) (fun _ _ x y ↦ hg_lip x y) (Bg := ‖g 0‖₊)
      (fun _ _ ↦ le_rfl) hN.isFilteredIndepPoisson t₀ x₀ V hV hV_quad hV_grad ht₀s hst

/-- Single-channel specialization of `ProbabilityTheory.hasDerivAt_expectation_lyapunov`
for autonomous drift and jump coefficients $(f, g)$ and Poisson process $N$ of rate $r$. -/
theorem hasDerivAt_expectation_lyapunov_single {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r) (t₀ : ℝ≥0) (x₀ : E)
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) {KV KD : ℝ≥0} (hV_quad : ∀ x, |V x| ≤ KV * (1 + ‖x‖ ^ 2))
    (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖)) {t : ℝ≥0} (ht₀t : t₀ < t) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ ω, V (poissonJumpSDEFlow f g N t₀ x₀ (Real.toNNReal u) ω) ∂P)
      (∫ ω, poissonJumpGenerator f g r V (poissonJumpSDEFlow f g N t₀ x₀ t ω) ∂P) (t : ℝ) := by
  simpa [poissonJumpSDEFlow_def, poissonJumpGenerator_def, multiPoissonJumpGenerator_def] using
    hasDerivAt_expectation_lyapunov (f := fun _ x ↦ f x) (g := fun (_ : Unit) _ x ↦ g x)
      (hf_cont.comp continuous_snd) (fun _ x y ↦ hf_lip x y) (Bf := ‖f 0‖₊) (fun _ ↦ le_rfl)
      (fun _ ↦ hg_cont.comp continuous_snd) (fun _ _ x y ↦ hg_lip x y) (Bg := ‖g 0‖₊)
      (fun _ _ ↦ le_rfl) hN.isFilteredIndepPoisson t₀ x₀ V hV hV_quad hV_grad ht₀t

end DynkinFormulas

end ProbabilityTheory
