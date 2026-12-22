/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar Angle Lifting and Cherkas Comparison Box

Reusable polar-angle lifting and monotone angular-velocity estimates (`ODE.polar_cherkas_omega_le`)
together with the local Cherkas comparison box (`ODE.exists_cherkas_box`) for analytic Liénard
systems with odd restoring force.

## References

* Olga S. Rozanova, *Criterion of singularity formation for radial solutions of the pressureless
  Euler-Poisson equations in exceptional dimension*, arXiv:2408.13794 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Interval NNReal

namespace ODE

section PolarAndBox

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f t = f t₀ := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
    (fun x hx ↦ (hf' x (by rwa [interior_Icc] at hx)).hasDerivWithinAt) fun _ _ ↦ le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun x hx ↦ (hf' x (by rwa [interior_Icc] at hx)).hasDerivWithinAt) fun _ _ ↦ le_rfl
  rcases le_total t t₀ with hle | hle
  · exact le_antisymm (hmono ht ht₀ hle) (hanti ht ht₀ hle)
  · exact le_antisymm (hanti ht₀ ht hle) (hmono ht₀ ht hle)

private lemma polar_lift_of_hasDerivAt {U U' Z Z' : ℝ → ℝ} {a b t₀ θ₀ : ℝ}
    (ha : a ≤ t₀) (hb : t₀ ≤ b) (hU : ∀ t ∈ Icc a b, HasDerivAt U (U' t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z' t) t) (hU' : ContinuousOn U' (Icc a b))
    (hZ' : ContinuousOn Z' (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < U t ^ 2 + Z t ^ 2)
    (hθU : U t₀ = √(U t₀ ^ 2 + Z t₀ ^ 2) * Real.cos θ₀)
    (hθZ : Z t₀ = √(U t₀ ^ 2 + Z t₀ ^ 2) * Real.sin θ₀) :
    let ω : ℝ → ℝ := fun t ↦ (U t * Z' t - Z t * U' t) / (U t ^ 2 + Z t ^ 2)
    let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, ω s
    ContinuousOn θ (Icc a b) ∧ (∀ t ∈ Ioo a b, HasDerivAt θ (ω t) t) ∧
      (∀ t ∈ Icc a b, U t = √(U t ^ 2 + Z t ^ 2) * Real.cos (θ t) ∧
        Z t = √(U t ^ 2 + Z t ^ 2) * Real.sin (θ t)) := by
  intro ω θ; have hab := ha.trans hb
  have hU_c : ContinuousOn U (Icc a b) := fun t ht ↦ (hU t ht).continuousAt.continuousWithinAt
  have hZ_c : ContinuousOn Z (Icc a b) := fun t ht ↦ (hZ t ht).continuousAt.continuousWithinAt
  have hω_c : ContinuousOn ω (Icc a b) := ((hU_c.mul hZ').sub (hZ_c.mul hU')).div
    ((hU_c.pow 2).add (hZ_c.pow 2)) fun t ht ↦ (hpos t ht).ne'
  have hω_int : IntervalIntegrable ω volume a b := hω_c.intervalIntegrable_of_Icc hab
  have hθ_c : ContinuousOn θ (Icc a b) := continuousOn_const.add <| by
    have hp := intervalIntegral.continuousOn_primitive_interval' hω_int
      (by rw [uIcc_of_le hab]; exact ⟨ha, hb⟩)
    rwa [uIcc_of_le hab] at hp
  have hθ_d : ∀ t ∈ Ioo a b, HasDerivAt θ (ω t) t := fun t ht ↦
    (intervalIntegral.integral_hasDerivAt_right (hω_int.mono_set (by
      rw [uIcc_of_le hab]; exact uIcc_subset_Icc ⟨ha, hb⟩ (Ioo_subset_Icc_self ht)))
      ((hω_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hω_c.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add θ₀
  let R : ℝ → ℝ := fun t ↦ √(U t ^ 2 + Z t ^ 2)
  let p : ℝ → ℝ := fun t ↦ U t / R t; let q : ℝ → ℝ := fun t ↦ Z t / R t
  let c : ℝ → ℝ := fun t ↦ p t * Real.cos (θ t) + q t * Real.sin (θ t)
  let s : ℝ → ℝ := fun t ↦ -p t * Real.sin (θ t) + q t * Real.cos (θ t)
  have hR_pos : ∀ t ∈ Icc a b, 0 < R t := fun t ht ↦ Real.sqrt_pos.mpr (hpos t ht)
  have hR_c : ContinuousOn R (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn ((hU_c.pow 2).add (hZ_c.pow 2))
  have hc_c : ContinuousOn c (Icc a b) :=
    ((hU_c.div hR_c fun t ht ↦ (hR_pos t ht).ne').mul
      (Real.continuous_cos.comp_continuousOn hθ_c)).add
      ((hZ_c.div hR_c fun t ht ↦ (hR_pos t ht).ne').mul
        (Real.continuous_sin.comp_continuousOn hθ_c))
  have hs_c : ContinuousOn s (Icc a b) :=
    (((hU_c.div hR_c fun t ht ↦ (hR_pos t ht).ne').neg).mul
      (Real.continuous_sin.comp_continuousOn hθ_c)).add
      ((hZ_c.div hR_c fun t ht ↦ (hR_pos t ht).ne').mul
        (Real.continuous_cos.comp_continuousOn hθ_c))
  have hcs_d : ∀ t ∈ Ioo a b, HasDerivAt c 0 t ∧ HasDerivAt s 0 t := fun t ht ↦ by
    have ht_cc := Ioo_subset_Icc_self ht; have hRt_ne := (hR_pos t ht_cc).ne'
    have hR_sq : R t ^ 2 = U t ^ 2 + Z t ^ 2 := Real.sq_sqrt (hpos t ht_cc).le
    have hsum : HasDerivAt (fun x ↦ U x ^ 2 + Z x ^ 2) (2 * U t * U' t + 2 * Z t * Z' t) t := by
      convert ((hU t ht_cc).pow 2).fun_add ((hZ t ht_cc).pow 2) using 1; ring
    have hR_d := hsum.sqrt (hpos t ht_cc).ne'
    have hp_d : HasDerivAt p (-(ω t) * q t) t := by
      refine ((hU t ht_cc).fun_div hR_d hRt_ne).congr_deriv ?_
      dsimp only [ω, q]; rw [show √(U t ^ 2 + Z t ^ 2) = R t from rfl]
      field_simp [hRt_ne, (hpos t ht_cc).ne']; rw [hR_sq]; ring
    have hq_d : HasDerivAt q (ω t * p t) t := by
      refine ((hZ t ht_cc).fun_div hR_d hRt_ne).congr_deriv ?_
      dsimp only [ω, p]; rw [show √(U t ^ 2 + Z t ^ 2) = R t from rfl]
      field_simp [hRt_ne, (hpos t ht_cc).ne']; rw [hR_sq]; ring
    have hcd := (Real.hasDerivAt_cos (θ t)).comp t (hθ_d t ht)
    have hsd := (Real.hasDerivAt_sin (θ t)).comp t (hθ_d t ht)
    exact ⟨((hp_d.fun_mul hcd).fun_add (hq_d.fun_mul hsd)).congr_deriv (by simp; ring),
      ((hp_d.neg.fun_mul hsd).fun_add (hq_d.fun_mul hcd)).congr_deriv (by simp; ring)⟩
  have hR0_ne : R t₀ ≠ 0 := (hR_pos t₀ ⟨ha, hb⟩).ne'
  have hp0 : p t₀ = Real.cos θ₀ := by dsimp only [p]; rw [hθU, mul_div_cancel_left₀ _ hR0_ne]
  have hq0 : q t₀ = Real.sin θ₀ := by dsimp only [q]; rw [hθZ, mul_div_cancel_left₀ _ hR0_ne]
  have hc0 : c t₀ = 1 := by
    dsimp only [c, θ]; simp only [integral_same, add_zero]
    rw [hp0, hq0]; simpa [sq] using Real.cos_sq_add_sin_sq θ₀
  have hs0 : s t₀ = 0 := by
    dsimp only [s, θ]; simp only [integral_same, add_zero]; rw [hp0, hq0]; ring
  refine ⟨hθ_c, hθ_d, fun t ht ↦ ?_⟩
  have hc1 := (eq_of_hasDerivAt_zero_Icc ⟨ha, hb⟩ ht hc_c (fun x hx ↦ (hcs_d x hx).1)).trans hc0
  have hs1 := (eq_of_hasDerivAt_zero_Icc ⟨ha, hb⟩ ht hs_c (fun x hx ↦ (hcs_d x hx).2)).trans hs0
  have htrig := Real.cos_sq_add_sin_sq (θ t)
  have hp_eq : p t = Real.cos (θ t) := by
    have h1 : p t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) =
        c t * Real.cos (θ t) - s t * Real.sin (θ t) := by dsimp only [c, s]; ring
    rw [htrig, mul_one, hc1, hs1] at h1; linarith
  have hq_eq : q t = Real.sin (θ t) := by
    have h1 : q t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) =
        c t * Real.sin (θ t) + s t * Real.cos (θ t) := by dsimp only [c, s]; ring
    rw [htrig, mul_one, hc1, hs1] at h1; linarith
  exact ⟨by rw [← hp_eq]; dsimp only [p, R]; rw [mul_div_cancel₀ _ (hR_pos t ht).ne'],
    by rw [← hq_eq]; dsimp only [q, R]; rw [mul_div_cancel₀ _ (hR_pos t ht).ne']⟩


private lemma lipschitzOnWith_Icc_of_hasDerivAt {F F' : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K F (Icc a b) := by
  rcases lt_or_ge b a with hlt | hle
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hlt]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'
  refine ⟨Real.toNNReal (max M 0), (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx ↦ (hF x hx).hasDerivWithinAt) fun x hx ↦ ?_⟩
  change ‖F' x‖ ≤ (Real.toNNReal (max M 0) : ℝ)
  exact (hM x hx).trans ((le_max_left M 0).trans_eq (Real.coe_toNNReal _ (le_max_right M 0)).symm)


/-- Constructs a local Cherkas comparison box `[-r₁, r₁]` around `0` containing an odd analytic
local inverse `φ` of `u = cherkasCoord g`, uniform bounds `c₁ ≤ u' ≤ c₂`, Lipschitz constants for
`(F, g, f)`, and quadratic primitive bound `|F y| ≤ K_F * u y ^ 2`. -/
theorem exists_cherkas_box {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hg'0 : 0 < deriv g 0) {r_max : ℝ} (hr_max : 0 < r_max) :
    let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s; let u := cherkasCoord g
    ∃ (φ : ℝ → ℝ) (r₁ u₀ M_φ c₁ c₂ K_F : ℝ) (Kf Kg Lf : ℝ≥0),
      0 < r₁ ∧ r₁ ≤ r_max ∧ 0 < u₀ ∧ 0 ≤ M_φ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 ≤ K_F ∧
      AnalyticAt ℝ φ 0 ∧ φ 0 = 0 ∧ ContinuousOn (deriv u) (Icc (-r₁) r₁) ∧
      LipschitzOnWith Kf F (Icc (-r₁) r₁) ∧ LipschitzOnWith Kg g (Icc (-r₁) r₁) ∧
      LipschitzOnWith Lf f (Icc (-r₁) r₁) ∧ (∀ y ∈ Icc (-r₁) r₁, HasDerivAt F (f y) y) ∧
      (∀ y ∈ Icc (-r₁) r₁, g (-y) = -g y ∧ u (-y) = -u y ∧ u y * deriv u y = g y ∧
        HasDerivAt u (deriv u y) y ∧ c₁ ≤ deriv u y ∧ deriv u y ≤ c₂ ∧ φ (u y) = y) ∧
      (∀ y ∈ Icc (-r₁) r₁, c₁ * |y| ≤ |u y| ∧ |u y| ≤ c₂ * |y| ∧ |F y| ≤ K_F * u y ^ 2) ∧
      (∀ w ∈ Icc (-u₀) u₀, φ w ∈ Ioo (-r₁) r₁ ∧ u (φ w) = w ∧ φ (-w) = -φ w ∧
        HasDerivAt φ (deriv φ w) w ∧ 0 < deriv φ w ∧ |deriv φ w| ≤ M_φ) := by
  intro F u; have hu_an : AnalyticAt ℝ u 0 := analyticAt_cherkasCoord hg hg0 hg'0
  have hball_fgu : ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt F (f y) y ∧ HasDerivAt f (deriv f y) y ∧
      HasDerivAt g (deriv g y) y ∧ g (-y) = -g y ∧ ContinuousAt (deriv f) y ∧
      ContinuousAt (deriv g) y ∧ ContinuousAt (deriv u) y := by
    have hfc : ∀ᶠ y in 𝓝 (0 : ℝ), ContinuousAt f y :=
      hf.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt
    filter_upwards [hasDerivAt_intervalIntegral_zero hfc, hf.eventually_analyticAt,
      hg.eventually_analyticAt, hg_odd, hf.deriv.eventually_analyticAt,
      hg.deriv.eventually_analyticAt, hu_an.deriv.eventually_analyticAt] with y h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2.differentiableAt.hasDerivAt, h3.differentiableAt.hasDerivAt, h4,
      h5.continuousAt, h6.continuousAt, h7.continuousAt⟩
  obtain ⟨r_b, hr_b, hball_b⟩ := Metric.eventually_nhds_iff_ball.1 hball_fgu
  obtain ⟨φ, r₁, u₀, M_φ, hr₁_pos, hr₁_le, hu₀_pos, hM_φ_nn, hφ_an, hφ0, h_u_inv, h_φ_inv⟩ :=
    exists_cherkasInverse hg hg_odd hg0 hg'0 (lt_min hr_max (half_pos hr_b))
  have hmem_b : ∀ y ∈ Icc (-r₁) r₁, y ∈ ball (0 : ℝ) r_b := fun y hy ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have hle := hr₁_le.trans (min_le_right _ _); exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨Kf, hKf⟩ := lipschitzOnWith_Icc_of_hasDerivAt (fun y hy ↦ (hball_b y (hmem_b y hy)).1)
    (fun y hy ↦ (hball_b y (hmem_b y hy)).2.1.continuousAt.continuousWithinAt)
  obtain ⟨Kg, hKg⟩ := lipschitzOnWith_Icc_of_hasDerivAt (fun y hy ↦ (hball_b y (hmem_b y hy)).2.2.1)
    (fun y hy ↦ (hball_b y (hmem_b y hy)).2.2.2.2.2.1.continuousWithinAt)
  obtain ⟨Lf, hLf⟩ := lipschitzOnWith_Icc_of_hasDerivAt (fun y hy ↦ (hball_b y (hmem_b y hy)).2.1)
    (fun y hy ↦ (hball_b y (hmem_b y hy)).2.2.2.2.1.continuousWithinAt)
  have hdu_c : ContinuousOn (deriv u) (Icc (-r₁) r₁) :=
    fun y hy ↦ (hball_b y (hmem_b y hy)).2.2.2.2.2.2.continuousWithinAt
  obtain ⟨y_min, hy_min, hmin_du⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, neg_nonpos.mpr hr₁_pos.le, hr₁_pos.le⟩ hdu_c
  obtain ⟨y_max, hy_max, hmax_du⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, neg_nonpos.mpr hr₁_pos.le, hr₁_pos.le⟩ hdu_c
  let c₁ := deriv u y_min; let c₂ := deriv u y_max
  have hc₁_pos : 0 < c₁ := (h_u_inv y_min hy_min).2.2.2.2.1
  let K_F : ℝ := (Lf : ℝ) / (2 * c₁ ^ 2)
  have h_u_bounds : ∀ y ∈ Icc (-r₁) r₁, c₁ * |y| ≤ |u y| ∧ |u y| ≤ c₂ * |y| := fun y hy ↦ by
    have hu_nn : ∀ x ∈ Icc 0 r₁, c₁ * x ≤ u x ∧ u x ≤ c₂ * x := fun x hx ↦ by
      have hml := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r₁)
        (fun z hz ↦ ((h_u_inv z ⟨by linarith [hz.1], hz.2⟩).2.2.2.1.sub
          ((hasDerivAt_id' z).const_mul c₁)).continuousAt.continuousWithinAt)
        (fun z hz ↦ by rw [interior_Icc] at hz; exact ((h_u_inv z ⟨by linarith [hz.1],
          hz.2.le⟩).2.2.2.1.sub ((hasDerivAt_id' z).const_mul c₁)).hasDerivWithinAt)
        (fun z hz ↦ by rw [interior_Icc] at hz; rw [mul_one]
                       exact sub_nonneg.mpr (hmin_du ⟨by linarith [hz.1], hz.2.le⟩))
      have hmu := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r₁)
        (fun z hz ↦ (((hasDerivAt_id' z).const_mul c₂).sub
          (h_u_inv z ⟨by linarith [hz.1], hz.2⟩).2.2.2.1).continuousAt.continuousWithinAt)
        (fun z hz ↦ by rw [interior_Icc] at hz; exact (((hasDerivAt_id' z).const_mul c₂).sub
          (h_u_inv z ⟨by linarith [hz.1], hz.2.le⟩).2.2.2.1).hasDerivWithinAt)
        (fun z hz ↦ by rw [interior_Icc] at hz; rw [mul_one]
                       exact sub_nonneg.mpr (hmax_du ⟨by linarith [hz.1], hz.2.le⟩))
      have h1 := hml ⟨le_rfl, hr₁_pos.le⟩ hx hx.1; have h2 := hmu ⟨le_rfl, hr₁_pos.le⟩ hx hx.1
      dsimp only [Pi.sub_apply] at h1 h2; have hu0 : u 0 = 0 := cherkasCoord_zero g
      change u 0 - c₁ * 0 ≤ u x - c₁ * x at h1; change c₂ * 0 - u 0 ≤ c₂ * x - u x at h2
      rw [hu0] at h1 h2; exact ⟨by linarith, by linarith⟩
    rcases le_total 0 y with hy0 | hy0
    · obtain ⟨hl, hr⟩ := hu_nn y ⟨hy0, hy.2⟩
      rw [abs_of_nonneg hy0, abs_of_nonneg (by nlinarith)]; exact ⟨hl, hr⟩
    · obtain ⟨hl, hr⟩ := hu_nn (-y) ⟨by linarith, by linarith [hy.1]⟩
      rw [abs_of_nonpos hy0, ← abs_neg (u y), ← (h_u_inv y hy).1, abs_of_nonneg (by nlinarith)]
      exact ⟨hl, hr⟩
  refine ⟨φ, r₁, u₀, M_φ, c₁, c₂, K_F, Kf, Kg, Lf, hr₁_pos, hr₁_le.trans (min_le_left _ _),
    hu₀_pos, hM_φ_nn, hc₁_pos, hmin_du hy_max, by positivity, hφ_an, hφ0, hdu_c,
    hKf, hKg, hLf, fun y hy ↦ (hball_b y (hmem_b y hy)).1,
    fun y hy ↦ ⟨(hball_b y (hmem_b y hy)).2.2.2.1, (h_u_inv y hy).1, (h_u_inv y hy).2.2.1,
      (h_u_inv y hy).2.2.2.1, hmin_du hy, hmax_du hy, (h_u_inv y hy).2.2.2.2.2⟩,
    fun y hy ↦ ?_, h_φ_inv⟩
  obtain ⟨hlb, hub⟩ := h_u_bounds y hy
  have hf_bound : ∀ x ∈ Icc (-r₁) r₁, |f x| ≤ (Lf : ℝ) * |x| := fun x hx ↦ by
    simpa [Real.dist_eq, hf0] using hLf.dist_le_mul x hx 0 ⟨by linarith, hr₁_pos.le⟩
  have hFy_sq : |F y| ≤ (Lf : ℝ) / 2 * y ^ 2 := by
    rcases le_total 0 y with hy0 | hy0
    · have hint : (∫ s in (0 : ℝ)..y, (Lf : ℝ) * s) = (Lf : ℝ) / 2 * y ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      simpa [F, Real.norm_eq_abs, hint] using intervalIntegral.norm_integral_le_of_norm_le
        (f := f) (g := fun s ↦ (Lf : ℝ) * s) hy0 (ae_of_all volume fun s hs ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg hs.1.le] using
            hf_bound s ⟨by linarith [hs.1], hs.2.trans hy.2⟩)
        (Continuous.intervalIntegrable (continuous_const.mul continuous_id) 0 y :
          IntervalIntegrable _ volume 0 y)
    · have hint : (∫ s in y..0, (Lf : ℝ) * (-s)) = (Lf : ℝ) / 2 * y ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring
      have hle := intervalIntegral.norm_integral_le_of_norm_le (f := f)
        (g := fun s ↦ (Lf : ℝ) * (-s)) hy0 (ae_of_all volume fun s hs ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonpos hs.2] using
            hf_bound s ⟨hy.1.trans hs.1.le, by linarith [hs.2]⟩)
        (Continuous.intervalIntegrable (continuous_const.mul continuous_id.neg) y 0 :
          IntervalIntegrable _ volume y 0)
      have hFy_eq : F y = -∫ s in y..0, f s := by dsimp [F]; rw [intervalIntegral.integral_symm]
      rw [Real.norm_eq_abs, hint] at hle; rw [hFy_eq, abs_neg]; exact hle
  have h_sq_le : c₁ ^ 2 * y ^ 2 ≤ u y ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hlb 2
  refine ⟨hlb, hub, ?_⟩
  calc |F y| ≤ (Lf : ℝ) / 2 * y ^ 2 := hFy_sq
    _ = K_F * (c₁ ^ 2 * y ^ 2) := by dsimp [K_F]; field_simp [hc₁_pos.ne']
    _ ≤ K_F * u y ^ 2 := mul_le_mul_of_nonneg_left h_sq_le (by positivity)

/-- Polar-angle lifting along a Cherkas trajectory `(u(Y t), Z t)` with strict angular velocity
bound `θ' ≤ -(c₁ / 2)`. -/
theorem polar_cherkas_omega_le {g F u Y Z : ℝ → ℝ} {a b t₀ θ₀ r₁ c₁ K_F : ℝ} {Kg : ℝ≥0}
    (ha : a ≤ t₀) (hb : t₀ ≤ b) (hc₁ : 0 < c₁) (hK_F : 0 ≤ K_F)
    (hKg : LipschitzOnWith Kg g (Icc (-r₁) r₁)) (hdu_c : ContinuousOn (deriv u) (Icc (-r₁) r₁))
    (hF_c : ContinuousOn F (Icc (-r₁) r₁))
    (hu_p : ∀ y ∈ Icc (-r₁) r₁, u y * deriv u y = g y ∧ HasDerivAt u (deriv u y) y ∧ c₁ ≤ deriv u y)
    (hF_bd : ∀ y ∈ Icc (-r₁) r₁, |F y| ≤ K_F * u y ^ 2)
    (hY_mem : ∀ t ∈ Icc a b, Y t ∈ Icc (-r₁) r₁)
    (hY_d : ∀ t ∈ Icc a b, HasDerivAt Y (Z t - F (Y t)) t)
    (hZ_d : ∀ t ∈ Icc a b, HasDerivAt Z (-g (Y t)) t)
    (hUZ_pos : ∀ t ∈ Icc a b, 0 < u (Y t) ^ 2 + Z t ^ 2)
    (hKZ : ∀ t ∈ Icc a b, K_F * |Z t| ≤ 1 / 2)
    (hθU : u (Y t₀) = √(u (Y t₀) ^ 2 + Z t₀ ^ 2) * Real.cos θ₀)
    (hθZ : Z t₀ = √(u (Y t₀) ^ 2 + Z t₀ ^ 2) * Real.sin θ₀) :
    ∃ θ : ℝ → ℝ, θ t₀ = θ₀ ∧ ContinuousOn θ (Icc a b) ∧ StrictAntiOn θ (Icc a b) ∧
      AntitoneOn (fun t ↦ θ t + (c₁ / 2) * t) (Icc a b) ∧
      (∀ t ∈ Icc a b, u (Y t) = √(u (Y t) ^ 2 + Z t ^ 2) * Real.cos (θ t) ∧
        Z t = √(u (Y t) ^ 2 + Z t ^ 2) * Real.sin (θ t)) := by
  let U : ℝ → ℝ := fun t ↦ u (Y t); let U' : ℝ → ℝ := fun t ↦ deriv u (Y t) * (Z t - F (Y t))
  have hY_c : ContinuousOn Y (Icc a b) := fun t ht ↦ (hY_d t ht).continuousAt.continuousWithinAt
  have hZ_c : ContinuousOn Z (Icc a b) := fun t ht ↦ (hZ_d t ht).continuousAt.continuousWithinAt
  obtain ⟨hθ_c, hθ_d, hθ_eq⟩ := polar_lift_of_hasDerivAt ha hb
    (fun t ht ↦ (hu_p (Y t) (hY_mem t ht)).2.1.comp t (hY_d t ht)) hZ_d
    ((hdu_c.comp hY_c hY_mem).mul (hZ_c.sub (hF_c.comp hY_c hY_mem)))
    (hKg.continuousOn.comp hY_c hY_mem).neg hUZ_pos hθU hθZ
  let ω := fun t ↦ (U t * (-g (Y t)) - Z t * U' t) / (U t ^ 2 + Z t ^ 2)
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, ω s
  have hω_le : ∀ t ∈ Icc a b, ω t ≤ -(c₁ / 2) := fun t ht ↦ by
    obtain ⟨hode, -, hc₁_le⟩ := hu_p (Y t) (hY_mem t ht)
    have hω_eq : ω t = -deriv u (Y t) * (1 - Z t * F (Y t) / (U t ^ 2 + Z t ^ 2)) := by
      dsimp only [ω, U, U']; have hne := (hUZ_pos t ht).ne'; field_simp [hne]; rw [← hode]; ring
    have hrem : |Z t * F (Y t) / (U t ^ 2 + Z t ^ 2)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (hUZ_pos t ht), div_le_iff₀ (hUZ_pos t ht)]
      have hF1 : |F (Y t)| ≤ K_F * (U t ^ 2 + Z t ^ 2) := (hF_bd (Y t) (hY_mem t ht)).trans
        (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Z t)]) hK_F)
      calc |Z t * F (Y t)| = |Z t| * |F (Y t)| := abs_mul _ _
        _ ≤ |Z t| * (K_F * (U t ^ 2 + Z t ^ 2)) := mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)
        _ = (K_F * |Z t|) * (U t ^ 2 + Z t ^ 2) := by ring
        _ ≤ (1 / 2) * (U t ^ 2 + Z t ^ 2) := mul_le_mul_of_nonneg_right (hKZ t ht) (hUZ_pos t ht).le
    have hfac : 1 / 2 ≤ 1 - Z t * F (Y t) / (U t ^ 2 + Z t ^ 2) := by linarith [(abs_le.mp hrem).2]
    rw [hω_eq]; nlinarith
  refine ⟨θ, by simp [θ], hθ_c, strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hθ_c
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hθ_d t ht).hasDerivWithinAt)
    (fun t ht ↦ lt_of_le_of_lt (hω_le t (interior_subset ht)) (by linarith)),
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (hθ_c.add (continuousOn_const.mul continuousOn_id))
      (fun t ht ↦ by rw [interior_Icc] at ht; exact ((hθ_d t ht).add
        ((hasDerivAt_id' t).const_mul (c₁ / 2))).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; have h := hω_le t (Ioo_subset_Icc_self ht)
        dsimp only [ω, U, U'] at h; dsimp only [Function.comp_def] at h ⊢; linarith), hθ_eq⟩


end PolarAndBox

end ODE
