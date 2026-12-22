module

public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence

/-!
# Starlike Univalence and the Ma–Minda Starlike Class

This module establishes the logarithmic derivative bridges for `Complex.IsNormalizedAnalytic` and
`Complex.IsSchlicht`, proves the Alexander–Starlike univalence theorem (`Complex.IsStarlikeOfOrder`
of order `α ≥ 0` implies `Complex.IsSchlicht` and nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`), and develops the Ma–Minda starlike class `Complex.IsMaMindaStarlike`
together with its Carathéodory specialization and Koebe extremal witness.

## Main declarations

- `Complex.IsSchlicht.dslope_ne_zero`,
  `Complex.IsNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope`,
  `Complex.IsSchlicht.logDerivNormalized_eq_deriv_div_dslope`,
  `Complex.IsSchlicht.logDerivNormalized_eq_mul_deriv_div`: logarithmic derivative identities.
- `Complex.isSchlicht_of_re_logDerivNormalized_pos`, `Complex.IsStarlikeOfOrder.isSchlicht`,
  `Complex.IsStarlikeOfOrder.deriv_ne_zero`, `Complex.isStarlikeOfOrder_zero_iff`: univalence and
  nonvanishing derivative for starlike functions of order `α ≥ 0`.
- `Complex.IsMaMindaStarlike`, `Complex.isMaMindaStarlike_iff`,
  `Complex.IsMaMindaStarlike.isStarlikeOfOrder_zero`, `Complex.IsMaMindaStarlike.isSchlicht`,
  `Complex.IsMaMindaStarlike.deriv_ne_zero`,
  `Complex.isStarlikeOfOrder_zero_koebeFun`,
  `Complex.isMaMindaStarlike_cayleyCaratheodoryKernel_koebeFun`: Ma–Minda starlike class and
  Koebe extremal witnesses.

## References

* Pradip Das, Nabadwip Sarkar, *Radii of Concavity for Subclasses of Univalent Functions
  Associated with the Exponential Mapping*, arXiv:2609.26154 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Complex

/-! ### Logarithmic derivative bridges -/

section LogDerivBridges

/-- Every normalized schlicht function has nonvanishing difference quotient `dslope f 0` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.dslope_ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [hf.isNormalizedAnalytic.dslope_zero]
    exact one_ne_zero
  · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
    exact div_ne_zero
      (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))) hz0

/-- For `IsNormalizedAnalytic f` and `z ∈ Metric.ball (0 : ℂ) 1` with `dslope f 0 z ≠ 0`,
`logDerivNormalized f z = deriv f z / dslope f 0 z`. -/
theorem IsNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hd : dslope f 0 z ≠ 0) : logDerivNormalized f z = deriv f z / dslope f 0 z := by
  have hmul : (fun w ↦ w * dslope f 0 w) = f := funext fun w ↦ (hf.eq_mul_dslope w).symm
  have hds : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hdf : deriv f z = dslope f 0 z + z * deriv (dslope f 0) z := by
    have hprod := ((hasDerivAt_id' z).fun_mul hds).deriv
    rw [hmul, one_mul] at hprod
    exact hprod
  rw [logDerivNormalized_def, hdf]
  field_simp [hd]

/-- For `IsSchlicht f` and `z ∈ Metric.ball (0 : ℂ) 1`,
`logDerivNormalized f z = deriv f z / dslope f 0 z`. -/
theorem IsSchlicht.logDerivNormalized_eq_deriv_div_dslope {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized f z = deriv f z / dslope f 0 z :=
  hf.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope hz (hf.dslope_ne_zero hz)

/-- For `IsSchlicht f` and nonzero `z ∈ Metric.ball (0 : ℂ) 1`,
`logDerivNormalized f z = z * deriv f z / f z`. -/
theorem IsSchlicht.logDerivNormalized_eq_mul_deriv_div {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    logDerivNormalized f z = z * deriv f z / f z := by
  rw [hf.logDerivNormalized_eq_deriv_div_dslope hz, hf.isNormalizedAnalytic.dslope_eq_div hz0,
    div_div_eq_mul_div]
  ring

end LogDerivBridges

/-! ### Starlike univalence theorem -/

section StarlikeUnivalence

private lemma exists_phase_split {φ : ℝ → ℝ} (hmono : StrictMono φ) (hcont : Continuous φ)
    (hper : ∀ t : ℝ, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) :
    ∃ (k : ℤ) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧
      φ a = (k : ℝ) * (2 * Real.pi) ∧ φ b = (k : ℝ) * (2 * Real.pi) + Real.pi ∧
      φ (a + 2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
  let k : ℤ := ⌊φ 0 / (2 * Real.pi)⌋ + 1
  let y₀ : ℝ := (k : ℝ) * (2 * Real.pi)
  have hy₀_lo : φ 0 ≤ y₀ := (div_le_iff₀ Real.two_pi_pos).mp
    (by push_cast [k]; exact (Int.lt_floor_add_one _).le)
  have hy₀_hi : y₀ ≤ φ (2 * Real.pi) := by
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (φ 0 / (2 * Real.pi)))
    have hper0 : φ (2 * Real.pi) = φ 0 + 2 * Real.pi := by simpa using hper 0
    rw [hper0]
    dsimp [y₀, k]
    push_cast
    linarith
  obtain ⟨a, _, hφa⟩ :=
    intermediate_value_Icc Real.two_pi_pos.le hcont.continuousOn ⟨hy₀_lo, hy₀_hi⟩
  have hφa2 : φ (a + 2 * Real.pi) = y₀ + 2 * Real.pi := by rw [hper a, hφa]
  obtain ⟨b, _, hφb⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : a ≤ a + 2 * Real.pi)
    hcont.continuousOn (show y₀ + Real.pi ∈ Icc (φ a) (φ (a + 2 * Real.pi)) from
      ⟨by linarith [hφa, Real.pi_pos], by linarith [hφa2, Real.pi_pos]⟩)
  exact ⟨k, a, b, hmono.lt_iff_lt.mp (by linarith [hφa, hφb, Real.pi_pos]),
    hmono.lt_iff_lt.mp (by linarith [hφb, hφa2, Real.pi_pos]), hφa, hφb, hφa2⟩

private lemma injOn_scaled_of_re_logDerivNormalized_pos {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (logDerivNormalized f z).re)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Set.InjOn (fun z ↦ f ((r : ℂ) * z)) (Metric.ball 0 1) := by
  let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r⁻¹) :=
    hf.differentiableOn.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id)
      fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) := fun _ hz ↦
    hg_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz).trans_lt ((one_lt_inv₀ hr0).mpr hr1))))
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_deriv0 : HasDerivAt g (r : ℂ) 0 := by
    have hf0 : HasDerivAt f 1 ((r : ℂ) * 0) := by
      simpa [hf.deriv_zero] using (hf.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    simpa [g, Function.comp_def] using
      hf0.comp 0 (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ))
  have hg_nc : ¬ Set.EqOn g (fun _ ↦ g 0) (Metric.ball 0 1) := fun hconst ↦
    (Complex.ofReal_ne_zero.mpr hr0.ne') (hg_deriv0.unique
      ((hasDerivAt_const (0 : ℂ) (g 0)).congr_of_eventuallyEq
        (hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_mem))))
  have hrz_mem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
  have hg_zero_iff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = 0 ↔ z = 0 := fun z hz ↦ by
    dsimp only [g]
    rw [hf.eq_mul_dslope ((r : ℂ) * z), mul_eq_zero, mul_eq_zero,
      or_iff_left (hne _ (hrz_mem z hz)),
      or_iff_right (Complex.ofReal_ne_zero.mpr hr0.ne')]
  have hg0_off : (0 : ℂ) ∉ g '' Metric.sphere (0 : ℂ) 1 := by
    rintro ⟨z, hz, hgz⟩
    have hz_ne : z ≠ 0 := by
      intro hz0
      subst hz0
      simp at hz
    exact hz_ne ((hg_zero_iff z (sphere_subset_closedBall hz)).mp hgz)
  have hg_wind0 : unitCircleWindingNumber g 0 = 1 := by
    rw [unitCircleWindingNumber_eq_sum_analyticOrderNatAt hg_an hg0_off (S := {0})
      (fun z hz ↦ by simp only [Finset.mem_singleton] at hz; rwa [hz])
      (fun z hz hgz ↦ by
        simp only [Finset.mem_singleton]
        exact (hg_zero_iff z (ball_subset_closedBall hz)).mp hgz)]
    have hg0_at : AnalyticAt ℂ g 0 := hg_an 0 (mem_closedBall_self zero_le_one)
    have hord : analyticOrderAt g 0 = 1 :=
      hg0_at.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp [g, hf.map_zero])
        (by rw [hg_deriv0.deriv]; exact Complex.ofReal_ne_zero.mpr hr0.ne')
    simp [analyticOrderNatAt, hord]
  let ζ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * I)
  let γ : ℝ → ℂ := fun t ↦ g (Complex.exp ((t : ℂ) * I))
  have hζ_mem : ∀ t : ℝ, ζ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦
    hrz_mem _ (sphere_subset_closedBall (by simp [Complex.norm_exp_ofReal_mul_I]))
  have hζ_ne : ∀ t : ℝ, ζ t ≠ 0 := fun t ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
  have hζ_per : ∀ t : ℝ, ζ (t + 2 * Real.pi) = ζ t := fun t ↦ by
    simp only [ζ, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hζ_deriv : ∀ t : ℝ, HasDerivAt ζ (I * ζ t) t := fun t ↦
    (((by simpa using (hasDerivAt_id t).ofReal_comp.mul_const I :
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t).cexp).const_mul (r : ℂ)).congr_deriv
      (by dsimp [ζ]; ring)
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t h0 ↦
    hg0_off ⟨Complex.exp ((t : ℂ) * I), by simp [Complex.norm_exp_ofReal_mul_I], h0⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (I * ζ t * deriv f (ζ t)) t := fun t ↦
    ((hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hζ_mem t))).hasDerivAt.scomp t (hζ_deriv t)).congr_deriv
      (by rw [smul_eq_mul])
  let q : ℝ → ℂ := fun t ↦ deriv γ t / γ t
  have hq_eq : ∀ t : ℝ, q t = I * logDerivNormalized f (ζ t) := fun t ↦ by
    have hd_ne : dslope f 0 (ζ t) ≠ 0 := hne _ (hζ_mem t)
    dsimp only [q]
    rw [(hγ_deriv t).deriv]
    change (I * ζ t * deriv f (ζ t)) / f (ζ t) = _
    rw [hf.eq_mul_dslope (ζ t),
      hf.logDerivNormalized_eq_deriv_div_dslope (hζ_mem t) hd_ne]
    field_simp [hζ_ne t, hd_ne]
  have hq_cont : Continuous q := by
    have hlog_diff := differentiableOn_logDerivNormalized isOpen_ball h0_mem hf.differentiableOn hne
    have hq_fun : q = fun t : ℝ ↦ I * logDerivNormalized f (ζ t) := funext hq_eq
    rw [hq_fun]
    exact continuous_const.mul (hlog_diff.continuousOn.comp_continuous
      (continuous_iff_continuousAt.mpr fun t ↦ (hζ_deriv t).continuousAt) hζ_mem)
  let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (q s).im
  let C : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (q s).re
  have hq_im_cont : Continuous (fun s : ℝ ↦ (q s).im) := Complex.continuous_im.comp hq_cont
  have hq_re_cont : Continuous (fun s : ℝ ↦ (q s).re) := Complex.continuous_re.comp hq_cont
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (q t).im t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hq_im_cont.intervalIntegrable 0 t)
      hq_im_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hq_im_cont.continuousAt
  have hC_deriv : ∀ t : ℝ, HasDerivAt C (q t).re t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hq_re_cont.intervalIntegrable 0 t)
      hq_re_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hq_re_cont.continuousAt
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hθ_mono : StrictMono θ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hθ_deriv t).deriv, hq_eq t, Complex.I_mul_im]
    exact hpos (ζ t) (hζ_mem t)
  have hq_per : Function.Periodic q (2 * Real.pi) := fun t ↦ by
    rw [hq_eq, hq_eq, hζ_per t]
  have hθ_per : ∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi := fun t ↦ by
    have him_per : Function.Periodic (fun s : ℝ ↦ (q s).im) (2 * Real.pi) :=
      fun s ↦ congrArg Complex.im (hq_per s)
    have hshift : ∫ s in t..(t + 2 * Real.pi), (q s).im =
        ∫ s in (-Real.pi)..Real.pi, (q s).im := by
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        him_per.intervalIntegral_add_eq t (-Real.pi)
    have hwind_re := re_unitCircleWindingNumber_eq_integral
      (isPiecewiseC1On_comp_exp_mul_I (hg_an.mono sphere_subset_closedBall) (-Real.pi) Real.pi)
      hg0_off
    rw [hg_wind0, one_re] at hwind_re
    have hint_two_pi : ∫ s in (-Real.pi)..Real.pi, (q s).im = 2 * Real.pi := by
      have h1 := (div_eq_one_iff_eq Real.two_pi_pos.ne').mp hwind_re.symm
      simpa [q, γ] using h1
    dsimp only [θ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hq_im_cont.intervalIntegrable 0 t)
      (hq_im_cont.intervalIntegrable t (t + 2 * Real.pi)), hshift, hint_two_pi]
  have hγ_polar : ∀ t : ℝ, γ t = γ 0 * (Real.exp (C t) : ℂ) * Complex.exp ((θ t : ℂ) * I) := by
    let u : ℝ → ℂ := fun t ↦ (γ t / γ 0) * Complex.exp (-((θ t : ℂ) * I) - (C t : ℂ))
    have hu0 : u 0 = 1 := by
      have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
      have hC0 : C 0 = 0 := intervalIntegral.integral_same
      simp [u, hθ0, hC0, div_self (hγ_ne 0)]
    have hu_deriv : ∀ t : ℝ, HasDerivAt u 0 t := fun t ↦ by
      have hγ_d : HasDerivAt γ (q t * γ t) t :=
        (hγ_deriv t).congr_deriv
          (by rw [← (hγ_deriv t).deriv]; exact (div_mul_cancel₀ _ (hγ_ne t)).symm)
      have hθc : HasDerivAt (fun s : ℝ ↦ ((θ s : ℂ) * I)) (((q t).im : ℂ) * I) t :=
        (hθ_deriv t).ofReal_comp.mul_const I
      have hCc : HasDerivAt (fun s : ℝ ↦ (C s : ℂ)) ((q t).re : ℂ) t :=
        (hC_deriv t).ofReal_comp
      have hexp_arg : HasDerivAt (fun s : ℝ ↦ -((θ s : ℂ) * I) - (C s : ℂ)) (-q t) t :=
        (hθc.neg.sub hCc).congr_deriv (by linear_combination -(Complex.re_add_im (q t)))
      exact ((hγ_d.div_const (γ 0)).mul hexp_arg.cexp).congr_deriv (by ring)
    have hu_eq : ∀ t : ℝ, u t = 1 := fun t ↦
      (is_const_of_deriv_eq_zero (fun s ↦ (hu_deriv s).differentiableAt)
        (fun s ↦ (hu_deriv s).deriv) t 0).trans hu0
    intro t
    have h1 : (γ t / γ 0) * (Complex.exp ((C t : ℂ) + (θ t : ℂ) * I))⁻¹ = 1 := by
      have h0 := hu_eq t
      dsimp only [u] at h0
      rwa [show -((θ t : ℂ) * I) - (C t : ℂ) = -((C t : ℂ) + (θ t : ℂ) * I) by ring,
        Complex.exp_neg] at h0
    field_simp [hγ_ne 0, Complex.exp_ne_zero _] at h1
    rw [h1, Complex.exp_add, Complex.ofReal_exp]
    ring
  refine injOn_ball_of_re_unitCircleWindingNumber_le_one hg_an hg_nc fun w hw ↦ ?_
  by_cases hw0 : w = 0
  · subst hw0
    rw [hg_wind0, one_re]
  · let α : ℝ := Complex.arg (w / γ 0)
    obtain ⟨k, a, b, hab, hba2, hφa, hφb, hφa2⟩ := exists_phase_split (φ := fun t ↦ θ t - α)
      (fun _ _ h ↦ sub_lt_sub_right (hθ_mono h) α) (hθ_cont.sub continuous_const)
      (fun t ↦ by rw [hθ_per t]; ring)
    have hw_polar : w = γ 0 * (‖w / γ 0‖ : ℂ) * Complex.exp ((α : ℂ) * I) := by
      have harg := Complex.norm_mul_exp_arg_mul_I (w / γ 0)
      dsimp only [α]
      rw [mul_assoc, harg, mul_div_cancel₀ _ (hγ_ne 0)]
    have hw_norm_pos : 0 < ‖w / γ 0‖ := norm_pos_iff.mpr (div_ne_zero hw0 (hγ_ne 0))
    have hw_norm_ne : (‖w / γ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_norm_pos.ne'
    have hγ_div_w : ∀ t : ℝ, γ t / w =
        ((Real.exp (C t) / ‖w / γ 0‖ : ℝ) : ℂ) * Complex.exp (((θ t - α : ℝ) : ℂ) * I) :=
      fun t ↦ by
        conv_lhs => rw [hγ_polar t, hw_polar]
        rw [ofReal_div, Complex.ofReal_exp,
          show ((θ t - α : ℝ) : ℂ) * I = (θ t : ℂ) * I - (α : ℂ) * I by push_cast; ring,
          Complex.exp_sub]
        field_simp [hγ_ne 0, hw_norm_ne, Complex.exp_ne_zero _]
    have him_mul : ∀ t : ℝ,
        (w⁻¹ * (γ t - w)).im = (Real.exp (C t) / ‖w / γ 0‖) * Real.sin (θ t - α) := fun t ↦ by
      rw [show w⁻¹ * (γ t - w) = γ t / w - 1 by field_simp [hw0], sub_im, one_im, sub_zero,
        hγ_div_w t, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    let η : ℝ → ℂ := fun t ↦ γ t - w
    have hη_ne : ∀ t : ℝ, η t ≠ 0 := fun t h0 ↦
      hw ⟨Complex.exp ((t : ℂ) * I), by simp [Complex.norm_exp_ofReal_mul_I], sub_eq_zero.mp h0⟩
    have hη_c1_mul : ∀ u : ℂ, ∀ c d : ℝ, TauCeti.IsPiecewiseC1On (fun t ↦ u * η t) c d :=
      fun u c d ↦ isPiecewiseC1On_comp_exp_mul_I
        (analyticOnNhd_const.mul ((hg_an.mono sphere_subset_closedBall).sub analyticOnNhd_const))
        c d
    have hη_c1 : ∀ c d : ℝ, TauCeti.IsPiecewiseC1On η c d := fun c d ↦ by
      simpa [η] using hη_c1_mul 1 c d
    have hvar1 : pathAngleVar η a b ≤ Real.pi := by
      rw [← pathAngleVar_const_mul (inv_ne_zero hw0)]
      refine pathAngleVar_le_pi_of_im_nonneg (hη_c1_mul w⁻¹ a b) fun t ht ↦ ?_
      rw [uIcc_of_le hab.le] at ht
      refine ⟨mul_ne_zero (inv_ne_zero hw0) (hη_ne t), ?_⟩
      dsimp only [η]
      rw [him_mul t]
      have h1 : θ a ≤ θ t := hθ_mono.monotone ht.1
      have h2 : θ t ≤ θ b := hθ_mono.monotone ht.2
      have hsin : 0 ≤ Real.sin (θ t - α) := by
        set u := (θ t - α) - (k : ℝ) * (2 * Real.pi)
        have h := Real.sin_add_int_mul_two_pi u k
        rw [show u + (k : ℤ) * (2 * Real.pi) = θ t - α by dsimp [u]; ring] at h
        rw [h]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact mul_nonneg (div_nonneg (Real.exp_pos _).le hw_norm_pos.le) hsin
    have hvar2 : pathAngleVar η b (a + 2 * Real.pi) ≤ Real.pi := by
      rw [← pathAngleVar_const_mul (neg_ne_zero.mpr (inv_ne_zero hw0))]
      refine pathAngleVar_le_pi_of_im_nonneg (hη_c1_mul (-w⁻¹) b (a + 2 * Real.pi)) fun t ht ↦ ?_
      rw [uIcc_of_le hba2.le] at ht
      refine ⟨mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw0)) (hη_ne t), ?_⟩
      dsimp only [η]
      rw [neg_mul, neg_im, him_mul t]
      have h1 : θ b ≤ θ t := hθ_mono.monotone ht.1
      have h2 : θ t ≤ θ (a + 2 * Real.pi) := hθ_mono.monotone ht.2
      have hsin : Real.sin (θ t - α) ≤ 0 := by
        set u := (θ t - α) - ((k : ℝ) * (2 * Real.pi) + Real.pi)
        have h := Real.sin_add_int_mul_two_pi (u + Real.pi) k
        rw [show u + Real.pi + (k : ℤ) * (2 * Real.pi) = θ t - α by
          dsimp [u]; ring, Real.sin_add_pi] at h
        have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi (x := u) (by linarith) (by linarith)
        linarith
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (Real.exp_pos (C t)).le hw_norm_pos.le) hsin)
    have hshift : pathAngleVar η (-Real.pi) Real.pi = pathAngleVar η a (a + 2 * Real.pi) := by
      rw [pathAngleVar_eq_integral (hη_c1 (-Real.pi) Real.pi) (fun t _ ↦ hη_ne t),
        pathAngleVar_eq_integral (hη_c1 a (a + 2 * Real.pi)) (fun t _ ↦ hη_ne t)]
      have hη_per : Function.Periodic η (2 * Real.pi) := fun t ↦ by
        dsimp [η, γ]
        exact congrArg (fun z ↦ f z - w) (hζ_per t)
      have hper : Function.Periodic (fun t : ℝ ↦ (deriv η t / η t).im) (2 * Real.pi) :=
        fun t ↦ by
          have hd : deriv η (t + 2 * Real.pi) = deriv η t := by
            simpa only [Function.comp_def, funext hη_per] using
              (deriv_comp_add_const η (2 * Real.pi) t).symm
          dsimp only
          rw [hd, hη_per t]
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        hper.intervalIntegral_add_eq (-Real.pi) a
    rw [re_unitCircleWindingNumber_eq_pathAngleVar_div]
    change pathAngleVar η (-Real.pi) Real.pi / (2 * Real.pi) ≤ 1
    rw [hshift, ← pathAngleVar_add (hη_c1 a b) (hη_c1 b (a + 2 * Real.pi))
      (fun t _ ↦ hη_ne t) (fun t _ ↦ hη_ne t), div_le_one Real.two_pi_pos]
    linarith

/-- **Starlike univalence criterion.** If `f ∈ Complex.IsNormalizedAnalytic` has nonvanishing
difference quotient `dslope f 0` and strictly positive `(logDerivNormalized f z).re` throughout
`Metric.ball (0 : ℂ) 1`, then `f` is univalent (`Complex.IsSchlicht`). -/
theorem isSchlicht_of_re_logDerivNormalized_pos {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (logDerivNormalized f z).re) : IsSchlicht f := by
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨hf, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_⟩
  let r : ℝ := (1 + max ‖z₁‖ ‖z₂‖) / 2
  have hmax : max ‖z₁‖ ‖z₂‖ < 1 := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  have hr0 : 0 < r := by
    dsimp [r]
    linarith [le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
  have hr1 : r < 1 := by
    dsimp [r]
    linarith
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hdiv_mem : ∀ z : ℂ, ‖z‖ ≤ max ‖z₁‖ ‖z₂‖ → z / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    fun z h ↦ by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        div_lt_one hr0]
      dsimp [r]
      linarith
  exact (div_left_inj₀ hrc_ne).mp
    (injOn_scaled_of_re_logDerivNormalized_pos hf hne hpos hr0 hr1
      (hdiv_mem z₁ (le_max_left _ _)) (hdiv_mem z₂ (le_max_right _ _))
      (by dsimp only; rw [mul_div_cancel₀ _ hrc_ne, mul_div_cancel₀ _ hrc_ne, hfeq]))

/-- **Univalence of starlike functions of nonnegative order.** Every function in
`Complex.IsStarlikeOfOrder α` with `0 ≤ α` belongs to `Complex.IsSchlicht`. -/
theorem IsStarlikeOfOrder.isSchlicht {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) : IsSchlicht f := by
  obtain ⟨hf_norm, hne, hgt⟩ := isStarlikeOfOrder_iff.mp hf
  exact isSchlicht_of_re_logDerivNormalized_pos (isNormalizedHolomorphicOn_ball_iff.mp hf_norm) hne
    fun z hz ↦ hα.trans_lt (hgt z hz)

/-- Every starlike function of order `α ≥ 0` has nonvanishing complex derivative throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeOfOrder.deriv_ne_zero {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := by
  obtain ⟨hf_norm, hne, hgt⟩ := isStarlikeOfOrder_iff.mp hf
  have hA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf_norm
  have hlog : logDerivNormalized f z = deriv f z / dslope f 0 z :=
    hA.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz)
  have hpos : 0 < (logDerivNormalized f z).re := hα.trans_lt (hgt z hz)
  intro hd0
  rw [hd0, zero_div] at hlog
  simp [hlog] at hpos

/-- Characterization of starlike functions of order `0` via `Complex.IsNormalizedAnalytic`. -/
theorem isStarlikeOfOrder_zero_iff {f : ℂ → ℂ} :
    IsStarlikeOfOrder 0 f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (logDerivNormalized f z).re := by
  rw [isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]

end StarlikeUnivalence

/-! ### Ma–Minda starlike class and Koebe extremal witnesses -/

section MaMindaStarlike

/-- The Ma–Minda starlike class $\mathcal{S}^*(\Phi)$ on `Metric.ball (0 : ℂ) 1`: functions in
`Complex.IsNormalizedAnalytic` with nonvanishing `dslope f 0` on `Metric.ball (0 : ℂ) 1` whose
normalized logarithmic derivative `Complex.logDerivNormalized f` is subordinate to `Φ`. -/
def IsMaMindaStarlike (Φ f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    IsSubordinate (logDerivNormalized f) Φ

/-- Definitional characterization of `Complex.IsMaMindaStarlike`. -/
@[simp, grind =]
theorem isMaMindaStarlike_iff {Φ f : ℂ → ℂ} :
    IsMaMindaStarlike Φ f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      IsSubordinate (logDerivNormalized f) Φ := Iff.rfl

/-- Every function in `Complex.IsMaMindaStarlike Φ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsMaMindaStarlike.isNormalizedAnalytic {Φ f : ℂ → ℂ} (hf : IsMaMindaStarlike Φ f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsMaMindaStarlike Φ` has nonvanishing difference quotient
`dslope f 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaStarlike.dslope_ne_zero {Φ f : ℂ → ℂ} (hf : IsMaMindaStarlike Φ f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsMaMindaStarlike Φ` satisfies
`IsSubordinate (logDerivNormalized f) Φ`. -/
theorem IsMaMindaStarlike.isSubordinate {Φ f : ℂ → ℂ} (hf : IsMaMindaStarlike Φ f) :
    IsSubordinate (logDerivNormalized f) Φ := hf.2.2

private lemma dslope_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      heq hz, heq (mem_ball_self one_pos)]

private lemma logDerivNormalized_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (logDerivNormalized f₁) (logDerivNormalized f₂) (Metric.ball 0 1) := fun z hz ↦ by
  have hd := dslope_eqOn_of_eqOn_ball heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

/-- Membership in `Complex.IsMaMindaStarlike Φ` is preserved by agreement of `f` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaStarlike.congr {Φ f₁ f₂ : ℂ → ℂ} (hf : IsMaMindaStarlike Φ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsMaMindaStarlike Φ f₂ :=
  ⟨hf.isNormalizedAnalytic.congr heq,
    fun z hz ↦ by rw [← dslope_eqOn_of_eqOn_ball heq hz]; exact hf.dslope_ne_zero hz,
    hf.isSubordinate.congr_left (logDerivNormalized_eqOn_of_eqOn_ball heq)⟩

/-- Membership in `Complex.IsMaMindaStarlike` is preserved by agreement of `Φ` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaStarlike.congr_subord {Φ₁ Φ₂ f : ℂ → ℂ} (hf : IsMaMindaStarlike Φ₁ f)
    (heq : Set.EqOn Φ₁ Φ₂ (Metric.ball 0 1)) : IsMaMindaStarlike Φ₂ f :=
  ⟨hf.isNormalizedAnalytic, hf.2.1, hf.isSubordinate.congr_right heq⟩

/-- For any `Φ` with `Φ 0 = 1`, the identity map belongs to `Complex.IsMaMindaStarlike Φ`. -/
theorem isMaMindaStarlike_id_of_map_zero_eq_one {Φ : ℂ → ℂ} (hΦ0 : Φ 0 = 1) :
    IsMaMindaStarlike Φ id := by
  have hd : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      simp [dslope_same]
    · rw [dslope_of_ne _ hz, slope_def_field]
      simp [div_self hz]
  refine ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero,
    isSubordinate_iff.mpr ⟨fun _ ↦ 0, isSchwarzMap_zero, fun _ _ ↦ ?_⟩⟩
  rw [logDerivNormalized_def, hd, deriv_const, mul_zero, zero_div, add_zero,
    Function.comp_apply, hΦ0]

/-- When `Φ ∈ Complex.IsNormalizedCaratheodory`, every `f ∈ Complex.IsMaMindaStarlike Φ` is
starlike of order `0`. -/
theorem IsMaMindaStarlike.isStarlikeOfOrder_zero {Φ f : ℂ → ℂ}
    (hΦ : IsNormalizedCaratheodory Φ) (hf : IsMaMindaStarlike Φ f) : IsStarlikeOfOrder 0 f := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  refine isStarlikeOfOrder_zero_iff.mpr ⟨hf.isNormalizedAnalytic, hf.2.1, fun z hz ↦ ?_⟩
  rw [hsub hz, Function.comp_apply]
  exact hΦ.re_pos (hω.mapsTo hz)

/-- When `Φ ∈ Complex.IsNormalizedCaratheodory`, every `f ∈ Complex.IsMaMindaStarlike Φ` belongs
to `Complex.IsSchlicht`. -/
theorem IsMaMindaStarlike.isSchlicht {Φ f : ℂ → ℂ} (hΦ : IsNormalizedCaratheodory Φ)
    (hf : IsMaMindaStarlike Φ f) : IsSchlicht f :=
  (hf.isStarlikeOfOrder_zero hΦ).isSchlicht le_rfl

/-- When `Φ ∈ Complex.IsNormalizedCaratheodory`, every `f ∈ Complex.IsMaMindaStarlike Φ` has
nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaStarlike.deriv_ne_zero {Φ f : ℂ → ℂ} (hΦ : IsNormalizedCaratheodory Φ)
    (hf : IsMaMindaStarlike Φ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  (hf.isStarlikeOfOrder_zero hΦ).deriv_ne_zero le_rfl hz

/-- The Koebe function `Complex.koebeFun` belongs to `Complex.IsMaMindaStarlike` with respect to
the extremal Cayley–Carathéodory kernel `Complex.cayleyCaratheodoryKernel`. -/
theorem isMaMindaStarlike_cayleyCaratheodoryKernel_koebeFun :
    IsMaMindaStarlike cayleyCaratheodoryKernel koebeFun := by
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hd_koebe : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt koebeFun ((1 + z) / (1 - z) ^ 3) z := fun z hz ↦ by
    have dlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    have hq := (hasDerivAt_id' z).fun_div (dlin.fun_pow 2) (pow_ne_zero 2 (h1z z hz))
    rw [← koebeFun_def] at hq
    refine hq.congr_deriv ?_
    have hne := h1z z hz
    simp only [Nat.cast_ofNat]
    field_simp [hne]
    ring
  have hk_norm : IsNormalizedAnalytic koebeFun :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd_koebe z hz).differentiableAt.differentiableWithinAt, koebeFun_zero,
        by simpa using (hd_koebe 0 (mem_ball_self one_pos)).deriv⟩
  have hdslope_eq : Set.EqOn (dslope koebeFun 0) (fun z ↦ ((1 - z) ^ 2)⁻¹)
      (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hk_norm.deriv_zero]
      simp
    · rw [hk_norm.dslope_eq_div hz0, koebeFun_apply]
      field_simp [hz0, h1z z hz]
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope koebeFun 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope_eq hz]
    exact inv_ne_zero (pow_ne_zero 2 (h1z z hz))
  have hlog_eq : Set.EqOn (logDerivNormalized koebeFun) cayleyCaratheodoryKernel
      (Metric.ball 0 1) := fun z hz ↦ by
    rw [hk_norm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope_ne z hz),
      (hd_koebe z hz).deriv, hdslope_eq hz, cayleyCaratheodoryKernel_apply]
    field_simp [h1z z hz]
  exact ⟨hk_norm, hdslope_ne, (IsSubordinate.refl cayleyCaratheodoryKernel).congr_left hlog_eq.symm⟩

/-- The Koebe function `Complex.koebeFun` is starlike of order `0`. -/
theorem isStarlikeOfOrder_zero_koebeFun : IsStarlikeOfOrder 0 koebeFun :=
  isMaMindaStarlike_cayleyCaratheodoryKernel_koebeFun.isStarlikeOfOrder_zero
    isNormalizedCaratheodory_cayleyCaratheodoryKernel

/-- Positive non-vacuity witness for `Complex.IsMaMindaStarlike`. -/
theorem exists_isMaMindaStarlike : ∃ Φ f : ℂ → ℂ, IsMaMindaStarlike Φ f :=
  ⟨cayleyCaratheodoryKernel, koebeFun, isMaMindaStarlike_cayleyCaratheodoryKernel_koebeFun⟩

/-- Negative non-tautology witness for `Complex.IsMaMindaStarlike`. -/
theorem exists_not_isMaMindaStarlike : ∃ Φ f : ℂ → ℂ, ¬ IsMaMindaStarlike Φ f :=
  ⟨cayleyCaratheodoryKernel, fun _ ↦ 0,
    fun hf ↦ not_isNormalizedAnalytic_const 0 hf.isNormalizedAnalytic⟩

end MaMindaStarlike

end Complex
