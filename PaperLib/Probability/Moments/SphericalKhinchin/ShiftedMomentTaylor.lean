/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.SphericalKhinchin.ShiftedMoment

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Shifted Spherical Moments: Integral Taylor Remainder and Quantitative Second Derivatives

This module establishes the integral Taylor remainder for regularized shifted spherical moments
and proves quantitative second-derivative lower bounds in the sub-quartic ($2 \le p \le 4$) and
super-quartic ($p \ge 4$) regimes together with the $\delta \to 0^+$ limit for $p > 4$.

## Main declarations

* `ProbabilityTheory.shiftedSphereRegMoment_taylor_remainder`: integral Taylor remainder on
  $[0, \infty)$ for $\delta > 0$.
* `ProbabilityTheory.le_iteratedDeriv_two_shiftedSphereRegMoment_of_le_four`: sharp Jensen
  second-derivative lower bound for $2 \le p \le 4$, $d \ge 2$.
* `ProbabilityTheory.le_iteratedDeriv_two_shiftedSphereRegMoment_of_four_le`: regularized
  second-derivative lower bound for $p \ge 4$, $d \ge 2$.
* `ProbabilityTheory.tendsto_biharmonicBallIntegral_nhdsGT_zero`: $\delta \to 0^+$ convergence
  of the regularized biharmonic ball integral for $p > 4$.
* `ProbabilityTheory.beta_mul_norm_rpow_le_biharmonicBallIntegral`: lower bound
  $\beta_{p,d}\,\|v\|^{p - 4}$ on the unregularized biharmonic ball integral for $p \ge 4$.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section ShiftedMomentTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integral Taylor remainder for `shiftedSphereRegMoment`.** For $\delta > 0$, $s > 0$, and
every $t \ge 0$,
$g_{v,p,\delta}(t) - g_{v,p,\delta}(s) - (t - s) g'_{v,p,\delta}(s) =
(t - s)^2 \int_0^1 (1 - \tau)\,g''_{v,p,\delta}(s + \tau (t - s))\,\mathrm{d}\tau$. -/
theorem shiftedSphereRegMoment_taylor_remainder (v : E) (p : ℝ) {δ s t : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (ht : 0 ≤ t) :
    shiftedSphereRegMoment v p δ t - shiftedSphereRegMoment v p δ s -
        (t - s) * deriv (shiftedSphereRegMoment v p δ) s =
      (t - s) ^ 2 * ∫ τ in Ioo (0 : ℝ) 1,
        (1 - τ) * iteratedDeriv 2 (shiftedSphereRegMoment v p δ) (s + τ * (t - s)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : shiftedSphereRegMoment v p δ = fun _ ↦ 0 := by
      funext w
      have hμ : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
      simp [shiftedSphereRegMoment_def]
    simp [hzero]
  set g := shiftedSphereRegMoment v p δ
  have hΨ4 : ContDiff ℝ 4 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hΨ2 : ContDiff ℝ 2 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hg_eq : g = fun w ↦
      ∫ u : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt w • (u : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v p δ)
  set d := finrank ℝ E
  let g₁ : ℝ → ℝ := fun w ↦ (1 / (2 * (d : ℝ))) *
    ∫ x, (Δ (regRadialPow p δ : E → ℝ)) (v + Real.sqrt w • x) ∂uniformBallMeasure (0 : E) 1
  let g₂ : ℝ → ℝ := fun w ↦ (1 / (4 * (d : ℝ))) *
    ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
      ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt w) • x)
        ∂uniformBallMeasure (0 : E) 1
  have hg₁_eq : ∀ w > 0, HasDerivAt g (g₁ w) w := fun w hw ↦ by
    rw [hg_eq]
    exact hasDerivAt_integral_uniformSphereMeasure_shift_sqrt hΨ2 v hw
  have hderiv_g : ∀ w > 0, deriv g w = g₁ w := fun w hw ↦ (hg₁_eq w hw).deriv
  have hg₂_eq : ∀ w > 0, HasDerivAt (deriv g) (g₂ w) w := fun w hw ↦ by
    rw [hg_eq]
    exact hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hw
  have hiter_g : ∀ w > 0, iteratedDeriv 2 g w = g₂ w := fun w hw ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hg₂_eq w hw).deriv]
  have hΔ_cont : Continuous (Δ (regRadialPow p δ : E → ℝ)) := hΨ2.continuous_laplacian
  have hΔ2_cont : Continuous (Δ (Δ (regRadialPow p δ : E → ℝ))) :=
    (hΨ4.laplacian (m := 2) (by norm_num)).continuous_laplacian
  have hg₁_cont : Continuous g₁ := by
    refine continuous_const.mul ?_
    rw [continuous_iff_continuousAt]
    intro w₀
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall v (Real.sqrt (|w₀| + 1)))
      |>.exists_bound_of_continuousOn hΔ_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ C₁)
      (Eventually.of_forall fun w ↦
        (hΔ_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
          |>.aestronglyMeasurable)
      (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun w hw ↦ by
        filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
        refine hC₁ _ ?_
        rw [mem_closedBall, dist_self_add_left, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hx1 : ‖x‖ ≤ 1 := by simpa using hx
        have hw_le : w ≤ |w₀| + 1 := by
          rw [mem_ball, Real.dist_eq] at hw
          have := abs_sub_lt_iff.mp hw
          linarith [le_abs_self w₀]
        calc Real.sqrt w * ‖x‖ ≤ Real.sqrt (|w₀| + 1) * 1 :=
              mul_le_mul (Real.sqrt_le_sqrt hw_le) hx1 (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (|w₀| + 1) := mul_one _⟩)
      (integrable_const C₁)
      (ae_of_all _ fun x ↦
        (hΔ_cont.comp (continuous_const.add (Real.continuous_sqrt.smul continuous_const)))
          |>.continuousAt)
  have hg₂_cont : Continuous g₂ := by
    refine continuous_const.mul ?_
    have hinner_cont : Continuous fun p_rw : ℝ × ℝ ↦
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (p_rw.1 * Real.sqrt p_rw.2) • x)
          ∂uniformBallMeasure (0 : E) 1 := by
      rw [continuous_iff_continuousAt]
      intro p₀
      set R₀ := (|p₀.1| + 1) * Real.sqrt (|p₀.2| + 1)
      obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall v R₀).exists_bound_of_continuousOn
        hΔ2_cont.continuousOn
      refine continuousAt_of_dominated (bound := fun _ ↦ C₂)
        (Eventually.of_forall fun q ↦
          (hΔ2_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
            |>.aestronglyMeasurable)
        (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun q hq ↦ by
          filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
          refine hC₂ _ ?_
          rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          have hx1 : ‖x‖ ≤ 1 := by simpa using hx
          have hq_dist : dist q.1 p₀.1 < 1 :=
            (le_max_left _ _).trans_lt (by simpa only [Prod.dist_eq] using mem_ball.mp hq)
          have hq2_dist : dist q.2 p₀.2 < 1 :=
            (le_max_right _ _).trans_lt (by simpa only [Prod.dist_eq] using mem_ball.mp hq)
          rw [Real.dist_eq] at hq_dist hq2_dist
          have hr_le : |q.1| ≤ |p₀.1| + 1 := by
            have := abs_sub_lt_iff.mp hq_dist
            rw [abs_le']
            constructor <;> linarith [neg_abs_le p₀.1, le_abs_self p₀.1]
          have hw_le : q.2 ≤ |p₀.2| + 1 := by
            have := abs_sub_lt_iff.mp hq2_dist
            linarith [le_abs_self p₀.2]
          calc |q.1| * Real.sqrt q.2 * ‖x‖
              ≤ (|p₀.1| + 1) * Real.sqrt (|p₀.2| + 1) * 1 := by
                gcongr
            _ = R₀ := mul_one _⟩)
        (integrable_const C₂)
        (ae_of_all _ fun x ↦
          (hΔ2_cont.comp (continuous_const.add
            ((continuous_fst.mul (Real.continuous_sqrt.comp continuous_snd)).smul
              continuous_const))).continuousAt)
    rw [continuous_iff_continuousAt]
    intro w₀
    obtain ⟨C₃, hC₃⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall w₀ 1))
        |>.exists_bound_of_continuousOn hinner_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ |C₃|)
      (Eventually.of_forall fun w ↦
        ((continuous_id.pow (d + 1)).mul
          (hinner_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun w hw ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr.1 _)]
          have hC₃_rw : |∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt w) • x)
              ∂uniformBallMeasure (0 : E) 1| ≤ |C₃| :=
            (hC₃ (r, w) ⟨⟨hr.1.le, hr.2.le⟩, ball_subset_closedBall hw⟩).trans (le_abs_self C₃)
          calc r ^ (d + 1) * |∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt w) • x)
                ∂uniformBallMeasure (0 : E) 1|
              ≤ 1 * |C₃| := mul_le_mul (pow_le_one₀ hr.1.le hr.2.le) hC₃_rw (abs_nonneg _)
                zero_le_one
            _ = |C₃| := one_mul _⟩)
      (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦
        (continuous_const.mul (hinner_cont.comp (continuous_const.prodMk continuous_id)))
          |>.continuousAt)
  let w : ℝ → ℝ := fun τ ↦ s + τ * (t - s)
  have hw_pos : ∀ τ < (1 : ℝ), 0 ≤ τ → 0 < w τ := fun τ hτ1 hτ0 ↦ by
    have : w τ = (1 - τ) * s + τ * t := by dsimp [w]; ring
    rw [this]
    have h1 : 0 < (1 - τ) * s := mul_pos (sub_pos.mpr hτ1) hs
    have h2 : 0 ≤ τ * t := mul_nonneg hτ0 ht
    linarith
  let Φ : ℝ → ℝ := fun τ ↦ g (w τ) + (1 - τ) * (t - s) * g₁ (w τ)
  have hΦ_cont : Continuous Φ :=
    ((continuous_shiftedSphereRegMoment v p hδ).comp
      (continuous_const.add (continuous_id.mul continuous_const))).add
      (((continuous_const.sub continuous_id).mul continuous_const).mul
        (hg₁_cont.comp (continuous_const.add (continuous_id.mul continuous_const))))
  have hΦ0 : Φ 0 = g s + (t - s) * deriv g s := by
    simp [Φ, w, hderiv_g s hs]
  have hΦ1 : Φ 1 = g t := by
    simp [Φ, w]
  have hftc : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Φ ρ - Φ 0 = ∫ τ in (0 : ℝ)..ρ, (t - s) ^ 2 * ((1 - τ) * g₂ (w τ)) := by
    intro ρ hρ
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Φ) (f' := fun τ ↦ (t - s) ^ 2 * ((1 - τ) * g₂ (w τ)))
      (fun τ hτ ↦ ?_) ?_).symm
    · rw [Set.uIcc_of_le hρ.1.le] at hτ
      have hwτ : 0 < w τ := hw_pos τ (hτ.2.trans_lt hρ.2) hτ.1
      have hdw : HasDerivAt w (t - s) τ := by
        simpa [w] using ((hasDerivAt_id τ).mul_const (t - s)).const_add s
      have hdg : HasDerivAt (fun τ ↦ g (w τ)) (g₁ (w τ) * (t - s)) τ :=
        (hg₁_eq (w τ) hwτ).comp τ hdw
      have hg₁_deriv_at : HasDerivAt g₁ (g₂ (w τ)) (w τ) := by
        have hev : g₁ =ᶠ[𝓝 (w τ)] deriv g :=
          Filter.eventually_of_mem (Ioi_mem_nhds hwτ) fun u hu ↦ (hderiv_g u hu).symm
        exact (hg₂_eq (w τ) hwτ).congr_of_eventuallyEq hev
      have hdg₁ : HasDerivAt (fun τ ↦ g₁ (w τ)) (g₂ (w τ) * (t - s)) τ :=
        hg₁_deriv_at.comp τ hdw
      have hfactor : HasDerivAt (fun τ ↦ (1 - τ) * (t - s)) (-(t - s)) τ := by
        simpa using ((hasDerivAt_id τ).const_sub 1).mul_const (t - s)
      have hprod := hfactor.mul hdg₁
      exact (hdg.add hprod).congr_deriv (by ring)
    · exact (continuous_const.mul ((continuous_const.sub continuous_id).mul
        (hg₂_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))))
        |>.intervalIntegrable 0 ρ
  have hlhs_lim : Tendsto (fun ρ ↦ Φ ρ - Φ 0) (𝓝[<] 1) (𝓝 (Φ 1 - Φ 0)) :=
    (hΦ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  have hint_cont : Continuous fun τ : ℝ ↦ (t - s) ^ 2 * ((1 - τ) * g₂ (w τ)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hg₂_cont.comp (continuous_const.add (continuous_id.mul continuous_const))))
  have hrhs_lim : Tendsto
      (fun ρ ↦ ∫ τ in (0 : ℝ)..ρ, (t - s) ^ 2 * ((1 - τ) * g₂ (w τ)))
      (𝓝[<] 1)
      (𝓝 (∫ τ in (0 : ℝ)..1, (t - s) ^ 2 * ((1 - τ) * g₂ (w τ)))) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ hint_cont.intervalIntegrable a b) 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have heq_lim : Φ 1 - Φ 0 = ∫ τ in (0 : ℝ)..1, (t - s) ^ 2 * ((1 - τ) * g₂ (w τ)) :=
    tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun ρ hρ ↦
        (hftc ρ hρ).symm))
  rw [hΦ1, hΦ0, show g t - (g s + (t - s) * deriv g s) = g t - g s - (t - s) * deriv g s by ring,
    intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume), integral_const_mul] at heq_lim
  rw [heq_lim]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [hiter_g (w τ) (hw_pos τ hτ.2 hτ.1.le)]

/-- Helper: $r \mapsto \int_{B(0, 1)} f(v + (r \sqrt{u}) x)\,\mathrm{d}\mu_{B}(x)$ is continuous on
$\mathbb{R}$ when $f$ is continuous on $E$. -/
private lemma continuous_integral_uniformBallMeasure_mul_sqrt (v : E) {f : E → ℝ}
    (hf : Continuous f) (u : ℝ) :
    Continuous fun r : ℝ ↦ ∫ x, f (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 := by
  rw [continuous_iff_continuousAt]
  intro r₀
  obtain ⟨C, hC⟩ := (isCompact_closedBall v ((|r₀| + 1) * Real.sqrt u + 1))
    |>.exists_bound_of_continuousOn hf.continuousOn
  refine continuousAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun r ↦
      (hf.comp (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable)
    (eventually_nhds_iff_ball.mpr ⟨1, one_pos, fun r hr ↦ by
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
      refine hC _ ?_
      rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hx1 : ‖x‖ ≤ 1 := by simpa using hx
      have hr_le : |r| ≤ |r₀| + 1 := by
        rw [mem_ball, Real.dist_eq] at hr
        have := abs_sub_lt_iff.mp hr
        rw [abs_le']
        constructor <;> linarith [neg_abs_le r₀, le_abs_self r₀]
      calc |r| * Real.sqrt u * ‖x‖
          ≤ (|r₀| + 1) * Real.sqrt u * 1 := by gcongr
        _ ≤ (|r₀| + 1) * Real.sqrt u + 1 := by linarith⟩)
    (integrable_const C)
    (ae_of_all _ fun x ↦
      (hf.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
        |>.continuousAt)

/-- Helper: a continuous function on $E$ is integrable with respect to `uniformBallMeasure 0 1`. -/
private lemma integrable_uniformBallMeasure_of_continuous {f : E → ℝ} (hf : Continuous f) :
    Integrable f (uniformBallMeasure (0 : E) 1) := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hint_on : IntegrableOn f (closedBall (0 : E) 1) (uniformBallMeasure (0 : E) 1) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)
  rwa [IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_closedBall_uniformBallMeasure (0 : E) 1)] at hint_on

/-- **Quantitative second-derivative lower bound for $2 \le p \le 4$, $d \ge 2$.**
With $\beta_{p,d} = \frac{p(p-2)(p+d-2)(p+d-4)}{4 d (d+2)}$,
$\beta_{p,d}\,(\|v\|^2 + \delta + \frac{d}{d + 4} u)^{(p - 4)/2} \le g''_{v,p,\delta}(u)$. -/
theorem le_iteratedDeriv_two_shiftedSphereRegMoment_of_le_four (hd : 2 ≤ finrank ℝ E)
    (v : E) {p δ u : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) (hδ : 0 < δ) (hu : 0 < u) :
    (p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) /
        (4 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2))) *
      (‖v‖ ^ 2 + δ + ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 4)) * u) ^ ((p - 4) / 2) ≤
      iteratedDeriv 2 (shiftedSphereRegMoment v p δ) u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hΨ4 : ContDiff ℝ 4 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hg_eq : shiftedSphereRegMoment v p δ = fun w ↦
      ∫ z : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt w • (z : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v p δ)
  rw [hg_eq, iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hu]
  set C₀ := p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by linarith)
  have hΔ2_cont : Continuous (Δ (Δ (regRadialPow p δ : E → ℝ))) :=
    (hΨ4.laplacian (m := 2) (by norm_num)).continuous_laplacian
  let qPow : ℝ := (p - 4) / 2
  have hqPow_nonpos : qPow ≤ 0 := by dsimp [qPow]; linarith
  let L_fn : E → ℝ := fun x ↦ (‖x‖ ^ 2 + δ) ^ qPow
  have hL_cont : Continuous L_fn :=
    (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
      Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ)))
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hint_L_x : ∀ r : ℝ, Integrable
      (fun x : E ↦ L_fn (v + (r * Real.sqrt u) • x)) (uniformBallMeasure (0 : E) 1) :=
    fun r ↦ integrable_uniformBallMeasure_of_continuous
      (hL_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
  have hint_Δ2_x : ∀ r : ℝ, Integrable
      (fun x : E ↦ (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x))
      (uniformBallMeasure (0 : E) 1) :=
    fun r ↦ integrable_uniformBallMeasure_of_continuous
      (hΔ2_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
  have hcont_L_r : Continuous fun r : ℝ ↦
      ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 :=
    continuous_integral_uniformBallMeasure_mul_sqrt v hL_cont u
  have hcont_Δ2_r : Continuous fun r : ℝ ↦
      ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
        ∂uniformBallMeasure (0 : E) 1 :=
    continuous_integral_uniformBallMeasure_mul_sqrt v hΔ2_cont u
  have hint_L_r : IntegrableOn (fun r : ℝ ↦ C₀ * (r ^ (d + 1) *
        ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1))
      (Ioo (0 : ℝ) 1) := by
    have hc : Continuous fun r : ℝ ↦ C₀ * (r ^ (d + 1) *
        ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1) := by fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_Δ2_r : IntegrableOn (fun r : ℝ ↦ r ^ (d + 1) *
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
          ∂uniformBallMeasure (0 : E) 1)
      (Ioo (0 : ℝ) 1) := by
    have hc : Continuous fun r : ℝ ↦ r ^ (d + 1) *
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
          ∂uniformBallMeasure (0 : E) 1 := by fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hstep1 : C₀ * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
        ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 ≤
      ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
          ∂uniformBallMeasure (0 : E) 1 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_L_r hint_Δ2_r measurableSet_Ioo fun r hr ↦ ?_
    rw [← mul_assoc, mul_comm C₀ (r ^ (d + 1)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.1.le _)
    rw [← integral_const_mul]
    refine integral_mono ((hint_L_x r).const_mul C₀) (hint_Δ2_x r) fun x ↦ ?_
    exact biharmonic_regRadialPow_ge_of_le_four hd hp2 hp4 hδ _
  set ν : Measure ℝ := (ENNReal.ofReal (d + 2 : ℝ) • volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    (fun r ↦ ENNReal.ofReal (r ^ (d + 1)))
  have hdens_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d + 1))) := by fun_prop
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_smul_measure,
      smul_eq_mul]
    have hpow_int : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (d + 1)) =
        (ENNReal.ofReal (d + 2 : ℝ))⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · have hint_eq : ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) = (d + 2 : ℝ)⁻¹ := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
            ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
          norm_num
          ring
        rw [hint_eq, ENNReal.ofReal_inv_of_pos (by positivity)]
      · have hc : Continuous fun r : ℝ ↦ r ^ (d + 1) := by fun_prop
        exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ pow_nonneg hr.1.le _
    rw [hpow_int]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  let μprod : Measure (ℝ × E) := ν.prod (uniformBallMeasure (0 : E) 1)
  have : IsProbabilityMeasure μprod := inferInstance
  have hν_int : ∀ f : ℝ → ℝ, IntegrableOn f (Ioo (0 : ℝ) 1) →
      ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * f r = ((d : ℝ) + 2)⁻¹ * ∫ r, f r ∂ν := by
    intro f _
    have h1 : ∫ r, f r ∂ν =
        ((d : ℝ) + 2) * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * f r := by
      rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [ENNReal.toReal_ofReal (pow_nonneg hr.1.le _), smul_eq_mul]
    rw [h1, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hae_ν : ∀ᵐ r ∂ν, r ∈ Icc (0 : ℝ) 1 := by
    rw [ae_withDensity_iff hdens_meas]
    exact Measure.ae_smul_measure
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr _ ↦ ⟨hr.1.le, hr.2.le⟩) _
  have hae_prod : ∀ᵐ q : ℝ × E ∂μprod, q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) 1 := by
    have hprod_ae : ∀ᵐ q : ℝ × E ∂ν.prod (uniformBallMeasure (0 : E) 1),
        q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ closedBall (0 : E) 1 := by
      rw [Measure.ae_prod_iff_ae_ae
        (p := fun q : ℝ × E ↦ q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ closedBall (0 : E) 1)
        (measurableSet_Icc.prod measurableSet_closedBall)]
      filter_upwards [hae_ν] with r hr
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
      exact ⟨hr, hx⟩
    exact hprod_ae
  have hL_prod : Integrable (fun q : ℝ × E ↦ L_fn (v + (q.1 * Real.sqrt u) • q.2)) μprod := by
    have hcont_q : Continuous fun q : ℝ × E ↦ L_fn (v + (q.1 * Real.sqrt u) • q.2) :=
      hL_cont.comp
        (continuous_const.add ((continuous_fst.mul continuous_const).smul continuous_snd))
    obtain ⟨B, hB⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : E) 1))
        |>.exists_bound_of_continuousOn hcont_q.continuousOn
    refine Integrable.of_bound hcont_q.aestronglyMeasurable B ?_
    filter_upwards [hae_prod] with q hq
    exact hB q hq
  have hprod_eq : ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
        ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 =
      ((d : ℝ) + 2)⁻¹ * ∫ q : ℝ × E, L_fn (v + (q.1 * Real.sqrt u) • q.2) ∂μprod := by
    rw [hν_int _ (hcont_L_r.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      integral_prod _ hL_prod]
  let G : ℝ → ℝ := fun y ↦ y ^ qPow
  have hG_conv : ConvexOn ℝ (Ioi (0 : ℝ)) G := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne')
      (f' := fun y ↦ qPow * y ^ (qPow - 1))
      (f'' := fun y ↦ qPow * (qPow - 1) * y ^ (qPow - 2))
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact (((hasDerivAt_id y).rpow_const (p := qPow) (Or.inl hy.ne')).congr_deriv
          (by simp [id])).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        have hd1 : HasDerivAt (fun w : ℝ ↦ qPow * w ^ (qPow - 1))
            (qPow * (qPow - 1) * y ^ (qPow - 2)) y :=
          (((hasDerivAt_id y).rpow_const (p := qPow - 1) (Or.inl hy.ne')).const_mul qPow)
            |>.congr_deriv (by
              have hsub : qPow - 1 - 1 = qPow - 2 := by ring
              simp only [id, one_mul, hsub]
              ring)
        exact hd1.hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        have hq1 : qPow - 1 ≤ 0 := by linarith
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hqPow_nonpos hq1)
          (Real.rpow_nonneg hy.le _))
  have hG_conv_Ici : ConvexOn ℝ (Ici δ) G :=
    hG_conv.subset (Ici_subset_Ioi.mpr hδ) (convex_Ici δ)
  have hG_cont_Ici : ContinuousOn G (Ici δ) :=
    continuousOn_id.rpow_const fun y hy ↦ Or.inl ((hδ.trans_le (mem_Ici.mp hy)).ne')
  let arg : ℝ × E → ℝ := fun q ↦ ‖v + (q.1 * Real.sqrt u) • q.2‖ ^ 2 + δ
  have harg_mem : ∀ᵐ q ∂μprod, arg q ∈ Ici δ := ae_of_all _ fun q ↦ by
    change δ ≤ ‖v + (q.1 * Real.sqrt u) • q.2‖ ^ 2 + δ
    linarith [sq_nonneg ‖v + (q.1 * Real.sqrt u) • q.2‖]
  have harg_int : Integrable arg μprod := by
    have hcont_arg : Continuous arg :=
      ((continuous_norm.pow 2).comp
        (continuous_const.add ((continuous_fst.mul continuous_const).smul continuous_snd))).add
          continuous_const
    obtain ⟨B, hB⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : E) 1))
        |>.exists_bound_of_continuousOn hcont_arg.continuousOn
    refine Integrable.of_bound hcont_arg.aestronglyMeasurable B ?_
    filter_upwards [hae_prod] with q hq
    exact hB q hq
  have hGarg_eq : (G ∘ arg) = fun q : ℝ × E ↦ L_fn (v + (q.1 * Real.sqrt u) • q.2) := rfl
  have hjensen := hG_conv_Ici.map_integral_le hG_cont_Ici isClosed_Ici harg_mem harg_int
    (by rw [hGarg_eq]; exact hL_prod)
  have harg_eval : ∫ q : ℝ × E, arg q ∂μprod =
      ‖v‖ ^ 2 + δ + ((d : ℝ) / ((d : ℝ) + 4)) * u := by
    have hexpand : ∀ q : ℝ × E, arg q =
        (‖v‖ ^ 2 + δ) + 2 * (q.1 * Real.sqrt u) * ⟪v, q.2⟫ +
          (q.1 ^ 2 * u) * ‖q.2‖ ^ 2 := fun q ↦ by
      dsimp [arg]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        Real.sq_sqrt hu.le, real_inner_smul_right]
      ring
    simp_rw [hexpand]
    have hint_r_ball : Integrable (fun x : E ↦ ⟪v, x⟫) (uniformBallMeasure (0 : E) 1) :=
      ((memLp_id_uniformBallMeasure (0 : E) 1 1).integrable le_rfl).const_inner v
    have hint_norm_ball : Integrable (fun x : E ↦ ‖x‖ ^ 2) (uniformBallMeasure (0 : E) 1) :=
      (memLp_id_uniformBallMeasure (0 : E) 1 2).norm.integrable_sq
    have hmean_x : ∫ x : E, ⟪v, x⟫ ∂uniformBallMeasure (0 : E) 1 = 0 := by
      have hid_int : Integrable (fun x : E ↦ x) (uniformBallMeasure (0 : E) 1) :=
        (memLp_id_uniformBallMeasure (0 : E) 1 1).integrable le_rfl
      rw [integral_inner hid_int, integral_id_uniformBallMeasure (0 : E) zero_le_one,
        inner_zero_right]
    have hsq_x : ∫ x : E, ‖x‖ ^ 2 ∂uniformBallMeasure (0 : E) 1 =
        (d : ℝ) / ((d : ℝ) + 2) := by
      simpa using integral_norm_sub_sq_uniformBallMeasure (0 : E) zero_le_one
    have hr2_ν : ∫ r : ℝ, r ^ 2 ∂ν = ((d : ℝ) + 2) / ((d : ℝ) + 4) := by
      have h1 : ∫ r, r ^ 2 ∂ν = ((d : ℝ) + 2) * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * r ^ 2 := by
        rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
          integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [ENNReal.toReal_ofReal (pow_nonneg hr.1.le _), smul_eq_mul]
      rw [h1]
      have hint_val : ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * r ^ 2 = ((d : ℝ) + 4)⁻¹ := by
        have hpow_eq : ∀ r : ℝ, r ^ (d + 1) * r ^ 2 = r ^ (d + 3) := fun r ↦ by
          rw [← pow_add]
        simp_rw [hpow_eq]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
          ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
        norm_num
        ring
      rw [hint_val]
      ring
    have hr_int_ν : ∀ k : ℕ, Integrable (fun r : ℝ ↦ r ^ k) ν := fun k ↦ by
      have hbd : ∀ᵐ r ∂ν, ‖r ^ k‖ ≤ (1 : ℝ) := by
        filter_upwards [hae_ν] with r hr
        rw [Real.norm_of_nonneg (pow_nonneg hr.1 _)]
        exact pow_le_one₀ hr.1 hr.2
      exact Integrable.of_bound (continuous_id.pow k).aestronglyMeasurable 1 hbd
    have hprod_t2 : ∫ q : ℝ × E, 2 * (q.1 * Real.sqrt u) * ⟪v, q.2⟫ ∂μprod = 0 := by
      have hfac : (fun q : ℝ × E ↦ (2 * Real.sqrt u * q.1) * ⟪v, q.2⟫) =
          fun q ↦ 2 * (q.1 * Real.sqrt u) * ⟪v, q.2⟫ := by ext q; ring
      rw [← hfac, integral_prod_mul (f := fun r : ℝ ↦ 2 * Real.sqrt u * r)
        (g := fun x : E ↦ ⟪v, x⟫), hmean_x, mul_zero]
    have hprod_t3 : ∫ q : ℝ × E, (q.1 ^ 2 * u) * ‖q.2‖ ^ 2 ∂μprod =
        ((d : ℝ) / ((d : ℝ) + 4)) * u := by
      rw [integral_prod_mul (f := fun r : ℝ ↦ r ^ 2 * u) (g := fun x : E ↦ ‖x‖ ^ 2),
        integral_mul_const, hr2_ν, hsq_x]
      field_simp
    have hint_t1 : Integrable (fun _ : ℝ × E ↦ ‖v‖ ^ 2 + δ) μprod := integrable_const _
    have hint_t2 : Integrable (fun q : ℝ × E ↦ 2 * (q.1 * Real.sqrt u) * ⟪v, q.2⟫) μprod := by
      have hfac : (fun q : ℝ × E ↦ 2 * (q.1 * Real.sqrt u) * ⟪v, q.2⟫) =
          fun q ↦ (2 * Real.sqrt u * q.1 ^ 1) * ⟪v, q.2⟫ := by ext q; ring
      rw [hfac]
      exact ((hr_int_ν 1).const_mul (2 * Real.sqrt u)).mul_prod hint_r_ball
    have hint_t3 : Integrable (fun q : ℝ × E ↦ (q.1 ^ 2 * u) * ‖q.2‖ ^ 2) μprod :=
      ((hr_int_ν 2).mul_const u).mul_prod hint_norm_ball
    have hint_t12 : Integrable
        (fun q : ℝ × E ↦ (‖v‖ ^ 2 + δ) + 2 * (q.1 * Real.sqrt u) * ⟪v, q.2⟫) μprod :=
      hint_t1.add hint_t2
    rw [integral_add hint_t12 hint_t3, integral_add hint_t1 hint_t2,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hprod_t2, hprod_t3, add_zero]
  rw [harg_eval] at hjensen
  change (‖v‖ ^ 2 + δ + ((d : ℝ) / ((d : ℝ) + 4)) * u) ^ qPow ≤
      ∫ q : ℝ × E, L_fn (v + (q.1 * Real.sqrt u) • q.2) ∂μprod at hjensen
  have hfinal : (C₀ / (4 * (d : ℝ) * ((d : ℝ) + 2))) *
          (‖v‖ ^ 2 + δ + ((d : ℝ) / ((d : ℝ) + 4)) * u) ^ qPow ≤
      (1 / (4 * (d : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
          ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
            ∂uniformBallMeasure (0 : E) 1 := by
    have hstep0 : (C₀ / (4 * (d : ℝ) * ((d : ℝ) + 2))) *
            (‖v‖ ^ 2 + δ + ((d : ℝ) / ((d : ℝ) + 4)) * u) ^ qPow =
        (1 / (4 * (d : ℝ))) * (C₀ * (((d : ℝ) + 2)⁻¹ *
            (‖v‖ ^ 2 + δ + ((d : ℝ) / ((d : ℝ) + 4)) * u) ^ qPow)) := by field_simp
    rw [hstep0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ hstep1
    rw [hprod_eq]
    gcongr
  exact hfinal

/-- **Quantitative second-derivative lower bound for $p \ge 4$, $d \ge 2$.** -/
theorem le_iteratedDeriv_two_shiftedSphereRegMoment_of_four_le (hd : 2 ≤ finrank ℝ E)
    (v : E) {p δ u : ℝ} (hp4 : 4 ≤ p) (hδ : 0 < δ) (hu : 0 < u) :
    (p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) /
        (4 * (finrank ℝ E : ℝ))) *
      ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
            ∂uniformBallMeasure (0 : E) 1 ≤
      iteratedDeriv 2 (shiftedSphereRegMoment v p δ) u := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  have hΨ4 : ContDiff ℝ 4 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hg_eq : shiftedSphereRegMoment v p δ = fun w ↦
      ∫ z : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt w • (z : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v p δ)
  rw [hg_eq, iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v hu]
  set C₀ := p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4)
  have hΔ2_cont : Continuous (Δ (Δ (regRadialPow p δ : E → ℝ))) :=
    (hΨ4.laplacian (m := 2) (by norm_num)).continuous_laplacian
  let L_fn : E → ℝ := fun x ↦ ‖x‖ ^ 4 * (‖x‖ ^ 2 + δ) ^ ((p - 8) / 2)
  have hL_cont : Continuous L_fn :=
    (continuous_norm.pow 4).mul
      (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
        Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ)))
  have hint_L_x : ∀ r : ℝ, Integrable
      (fun x : E ↦ L_fn (v + (r * Real.sqrt u) • x)) (uniformBallMeasure (0 : E) 1) :=
    fun r ↦ integrable_uniformBallMeasure_of_continuous
      (hL_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
  have hint_Δ2_x : ∀ r : ℝ, Integrable
      (fun x : E ↦ (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x))
      (uniformBallMeasure (0 : E) 1) :=
    fun r ↦ integrable_uniformBallMeasure_of_continuous
      (hΔ2_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
  have hcont_L_r : Continuous fun r : ℝ ↦
      ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 :=
    continuous_integral_uniformBallMeasure_mul_sqrt v hL_cont u
  have hcont_Δ2_r : Continuous fun r : ℝ ↦
      ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
        ∂uniformBallMeasure (0 : E) 1 :=
    continuous_integral_uniformBallMeasure_mul_sqrt v hΔ2_cont u
  have hint_L_r : IntegrableOn (fun r : ℝ ↦ C₀ * (r ^ (d + 1) *
        ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1))
      (Ioo (0 : ℝ) 1) := by
    have hc : Continuous fun r : ℝ ↦ C₀ * (r ^ (d + 1) *
        ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1) := by fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_Δ2_r : IntegrableOn (fun r : ℝ ↦ r ^ (d + 1) *
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
          ∂uniformBallMeasure (0 : E) 1)
      (Ioo (0 : ℝ) 1) := by
    have hc : Continuous fun r : ℝ ↦ r ^ (d + 1) *
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
          ∂uniformBallMeasure (0 : E) 1 := by fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hstep : C₀ * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
        ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 ≤
      ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
        ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
          ∂uniformBallMeasure (0 : E) 1 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_L_r hint_Δ2_r measurableSet_Ioo fun r hr ↦ ?_
    rw [← mul_assoc, mul_comm C₀ (r ^ (d + 1)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.1.le _)
    rw [← integral_const_mul]
    refine integral_mono ((hint_L_x r).const_mul C₀) (hint_Δ2_x r) fun x ↦ ?_
    simpa only [C₀, L_fn, mul_assoc] using biharmonic_regRadialPow_ge_of_four_le hd hp4 hδ _
  have hstep0 : (C₀ / (4 * (d : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
          ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 =
      (1 / (4 * (d : ℝ))) * (C₀ * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
          ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1) := by ring
  change (C₀ / (4 * (d : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
          ∫ x, L_fn (v + (r * Real.sqrt u) • x) ∂uniformBallMeasure (0 : E) 1 ≤
      (1 / (4 * (d : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
          ∫ x, (Δ (Δ (regRadialPow p δ : E → ℝ))) (v + (r * Real.sqrt u) • x)
            ∂uniformBallMeasure (0 : E) 1
  rw [hstep0]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- **Limit of the regularized biharmonic ball integral as $\delta \to 0^+$ for $p > 4$.** -/
theorem tendsto_biharmonicBallIntegral_nhdsGT_zero (v : E) {p : ℝ} (hp4 : 4 < p) (u : ℝ) :
    Tendsto (fun δ ↦ ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
            ∂uniformBallMeasure (0 : E) 1)
      (𝓝[>] 0)
      (𝓝 (∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1)) := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  set R := ‖v‖ + Real.sqrt u + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set M := max (R ^ (p - 4)) (R ^ 4 * (R ^ 2 + 1) ^ ((p - 8) / 2))
  have hM_nn : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg hR_pos.le _)
  have hpt_bd : ∀ y : E, ‖y‖ ≤ R → ∀ δ ∈ Ioo (0 : ℝ) 1,
      ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤ M := fun y hy δ hδ ↦ by
    rcases le_or_gt 8 p with hp8 | hp8
    · have h1 : (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤ (R ^ 2 + 1) ^ ((p - 8) / 2) :=
        Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hδ.1.le)
          (by nlinarith [norm_nonneg y, hδ.2]) (by linarith)
      have h2 : ‖y‖ ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (norm_nonneg y) hy 4
      exact (mul_le_mul h2 h1
        (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _) (by positivity)).trans
        (le_max_right _ _)
    · rcases eq_or_ne y 0 with rfl | hy0
      · simp [hM_nn]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have h1 : (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) ≤ (‖y‖ ^ 2) ^ ((p - 8) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy_pos) (by linarith [hδ.1]) (by linarith)
        have h2 : ‖y‖ ^ 4 * (‖y‖ ^ 2) ^ ((p - 8) / 2) = ‖y‖ ^ (p - 4) := by
          rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le, ← Real.rpow_natCast ‖y‖ 4,
            ← Real.rpow_add hy_pos]
          congr 1; push_cast; ring
        calc ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2)
            ≤ ‖y‖ ^ 4 * (‖y‖ ^ 2) ^ ((p - 8) / 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ‖y‖ ^ (p - 4) := h2
          _ ≤ R ^ (p - 4) := Real.rpow_le_rpow hy_pos.le hy (by linarith)
          _ ≤ M := le_max_left _ _
  have hpt_lim : ∀ y : E,
      Tendsto (fun δ ↦ ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2)) (𝓝[>] 0)
        (𝓝 (‖y‖ ^ (p - 4))) := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [Real.zero_rpow (show p - 4 ≠ 0 by linarith)]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hcont : ContinuousAt (fun δ : ℝ ↦ ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2)) 0 :=
        continuousAt_const.mul
          ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by simp [hy_pos.ne'])))
      have hev : ‖y‖ ^ 4 * (‖y‖ ^ 2 + 0) ^ ((p - 8) / 2) = ‖y‖ ^ (p - 4) := by
        rw [add_zero, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le,
          ← Real.rpow_natCast ‖y‖ 4, ← Real.rpow_add hy_pos]
        congr 1; push_cast; ring
      simpa only [hev] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_yrx : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) 1,
      ‖v + (r * Real.sqrt u) • x‖ ≤ R := fun r hr x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    have hr1 : r ≤ 1 := hr.2.le
    calc ‖v + (r * Real.sqrt u) • x‖
        ≤ ‖v‖ + ‖(r * Real.sqrt u) • x‖ := norm_add_le _ _
      _ = ‖v‖ + r * Real.sqrt u * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.sqrt_nonneg _))]
      _ ≤ ‖v‖ + 1 * Real.sqrt u * 1 := by gcongr
      _ ≤ R := by dsimp [R]; linarith
  have hinner_lim : ∀ r ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun δ ↦ ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1)
        (𝓝[>] 0)
        (𝓝 (∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1)) := by
    intro r hr
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ M)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        (((continuous_norm.pow 4).mul
          (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
            Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ.1)))).comp
              (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ by
        filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _))]
        exact hpt_bd _ (hnorm_yrx r hr x hx) δ hδ)
      (integrable_const M)
      (ae_of_all _ fun x ↦ hpt_lim _)
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ M)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ ?_)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ ?_)
    (integrableOn_const (by simp))
    ?_
  · have hL_cont : Continuous fun y : E ↦ ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) :=
      (continuous_norm.pow 4).mul
        (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
          Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ.1)))
    exact ((continuous_id.pow (finrank ℝ E + 1)).mul
      (continuous_integral_uniformBallMeasure_mul_sqrt v hL_cont u)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hnn_int : 0 ≤ ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
        (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1 :=
      integral_nonneg fun x ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.1.le) _)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) hnn_int)]
    have hle_M : ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
        (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2) ∂uniformBallMeasure (0 : E) 1 ≤
        M := by
      have hL_cont : Continuous fun y : E ↦ ‖y‖ ^ 4 * (‖y‖ ^ 2 + δ) ^ ((p - 8) / 2) :=
        (continuous_norm.pow 4).mul
          (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
            Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ.1)))
      have hint_x : Integrable (fun x : E ↦ ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
          (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2))
          (uniformBallMeasure (0 : E) 1) :=
        integrable_uniformBallMeasure_of_continuous
          (hL_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
      calc ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
              (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
              ∂uniformBallMeasure (0 : E) 1
          ≤ ∫ _, M ∂uniformBallMeasure (0 : E) 1 := by
            refine integral_mono_ae hint_x (integrable_const M) ?_
            filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with x hx
            exact hpt_bd _ (hnorm_yrx r hr x hx) δ hδ
        _ = M := by simp [probReal_univ]
    calc r ^ (finrank ℝ E + 1) * ∫ x, ‖v + (r * Real.sqrt u) • x‖ ^ 4 *
            (‖v + (r * Real.sqrt u) • x‖ ^ 2 + δ) ^ ((p - 8) / 2)
            ∂uniformBallMeasure (0 : E) 1
        ≤ 1 * M := mul_le_mul (pow_le_one₀ hr.1.le hr.2.le) hle_M hnn_int zero_le_one
      _ = M := one_mul M
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hinner_lim r hr).const_mul (r ^ (finrank ℝ E + 1))

/-- **Lower bound on the $p \ge 4$ biharmonic ball integral.** For $d \ge 2$, $p \ge 4$,
$\beta_{p,d}\,\|v\|^{p - 4} \le \frac{p(p-2)(p+d-2)(p+d-4)}{4 d}
\int_0^1 r^{d+1} \int_{B(0,1)} \|v + r\sqrt{t}\,x\|^{p-4}\,\mathrm{d}\mu_{B(E)}(x)\,\mathrm{d}r$. -/
theorem beta_mul_norm_rpow_le_biharmonicBallIntegral (hd : 2 ≤ finrank ℝ E) (v : E)
    {p : ℝ} (hp4 : 4 ≤ p) (t : ℝ) :
    (p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) /
        (4 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2))) * ‖v‖ ^ (p - 4) ≤
      (p * (p - 2) * (p + (finrank ℝ E : ℝ) - 2) * (p + (finrank ℝ E : ℝ) - 4) /
        (4 * (finrank ℝ E : ℝ))) *
      ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x, ‖v + (r * Real.sqrt t) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 := by
  set d := finrank ℝ E
  have hq : 0 ≤ p - 4 := by linarith
  have hcont_r : Continuous fun r : ℝ ↦
      ∫ x, ‖v + (r * Real.sqrt t) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 :=
    continuous_integral_uniformBallMeasure_mul_sqrt v
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq) t
  have hint_rhs : IntegrableOn (fun r : ℝ ↦ r ^ (d + 1) *
        ∫ x, ‖v + (r * Real.sqrt t) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1)
      (Ioo (0 : ℝ) 1) := by
    have hc : Continuous fun r : ℝ ↦ r ^ (d + 1) *
        ∫ x, ‖v + (r * Real.sqrt t) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 := by fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_lhs : IntegrableOn (fun r : ℝ ↦ r ^ (d + 1) * ‖v‖ ^ (p - 4)) (Ioo (0 : ℝ) 1) := by
    have hc : Continuous fun r : ℝ ↦ r ^ (d + 1) * ‖v‖ ^ (p - 4) := by fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_eval : ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) * ‖v‖ ^ (p - 4) =
      ((d : ℝ) + 2)⁻¹ * ‖v‖ ^ (p - 4) := by
    rw [integral_mul_const]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
    ring
  have hint_le : ((d : ℝ) + 2)⁻¹ * ‖v‖ ^ (p - 4) ≤
      ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
        ∫ x, ‖v + (r * Real.sqrt t) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 := by
    rw [← hint_eval]
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (norm_rpow_le_integral_uniformBallMeasure hd v (r * Real.sqrt t) hq)
      (pow_nonneg hr.1.le _)
  set C₀ := p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4)
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC₀ : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  calc (C₀ / (4 * (d : ℝ) * ((d : ℝ) + 2))) * ‖v‖ ^ (p - 4)
      = (C₀ / (4 * (d : ℝ))) * (((d : ℝ) + 2)⁻¹ * ‖v‖ ^ (p - 4)) := by field_simp
    _ ≤ (C₀ / (4 * (d : ℝ))) * ∫ r in Ioo (0 : ℝ) 1, r ^ (d + 1) *
          ∫ x, ‖v + (r * Real.sqrt t) • x‖ ^ (p - 4) ∂uniformBallMeasure (0 : E) 1 :=
        mul_le_mul_of_nonneg_left hint_le (div_nonneg hC₀ (by positivity))

end ShiftedMomentTaylor

end ProbabilityTheory
