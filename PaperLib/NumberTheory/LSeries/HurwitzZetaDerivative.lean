/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.DigammaMultiplication
public import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Analytic Continuation, Regularization, and Derivatives of the Hurwitz Zeta Function

This module constructs the Euler–Maclaurin analytic continuation `Complex.hurwitzZetaCont` and
pole-regularized continuation `Complex.hurwitzZetaReg` of the Hurwitz zeta function on
`{s : ℂ | -1 < s.re}` for `0 < a.re`, defines the generalized Stieltjes constants `γ_k(a)`, and
proves Lerch's derivative formula at `s = 0` together with `ζ'(-2)` and `ζ'(-1)`.

## Main declarations

* `Complex.hurwitzZetaCont`, `Complex.hurwitzZetaCont_def`,
  `Complex.differentiableOn_hurwitzZetaCont`, `Complex.hurwitzZetaCont_eq_tsum`,
  `Complex.hurwitzZetaCont_eq_hurwitzZeta`, `Complex.hurwitzZetaCont_add_one`,
  `Complex.hurwitzZetaCont_zero`
* `Complex.hurwitzZetaReg`, `Complex.hurwitzZetaReg_def`, `Complex.hurwitzZetaReg_eq_sub_inv`,
  `Complex.differentiableOn_hurwitzZetaReg`, `Complex.analyticAt_hurwitzZetaReg`,
  `Complex.hurwitzZetaReg_one_eq_neg_digamma`
* `Complex.generalizedStieltjesConstant`, `Complex.generalizedStieltjesConstant_def`,
  `Complex.generalizedStieltjesConstant_zero`, `Complex.generalizedStieltjesConstant_one`,
  `Complex.generalizedStieltjesConstant_two`, `Real.generalizedStieltjesConstant`,
  `Real.generalizedStieltjesConstant_def`, `Real.generalizedStieltjesConstant_zero`
* `Complex.deriv_hurwitzZetaCont_zero`, `HurwitzZeta.deriv_hurwitzZeta_eq_log_Gamma`,
  `Complex.deriv_riemannZeta_neg_two`, `Complex.deriv_riemannZeta_neg_one_eq_log_glaisher`

## References

* Robert Reynolds, *Extended Blumberg-Dieckmann Series*, arXiv:2306.12565 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace Complex

/-! ### Euler–Maclaurin Integrals and Analyticity Helpers -/

private lemma nat_neg_ne_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) :=
  fun m hm ↦ by have h := congrArg Complex.re hm; simp at h; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma re_nat_add_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 < ((n : ℂ) + a + (u : ℂ)).re := by
  simp only [add_re, natCast_re, ofReal_re]; positivity

private lemma mem_slitPlane_nat_add {a : ℂ} (ha : 0 < a.re) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (n : ℂ) + a + (u : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (re_nat_add_pos ha n hu))

private lemma norm_nat_add_ge {a : ℂ} (ha : 0 < a.re) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (n : ℝ) ≤ ‖(n : ℂ) + a + (u : ℂ)‖ :=
  (show (n : ℝ) ≤ ((n : ℂ) + a + (u : ℂ)).re by
    simp only [add_re, natCast_re, ofReal_re]; linarith).trans (re_le_norm _)

private lemma norm_cpow_le_mul_exp (z w : ℂ) :
    ‖z ^ w‖ ≤ ‖z‖ ^ w.re * Real.exp (π * |w.im|) := by
  have harg : -(arg z * w.im) ≤ π * |w.im| := (neg_le_abs _).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)))
  have hle := norm_cpow_le z w
  rw [div_eq_mul_inv, ← Real.exp_neg] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
    (Real.rpow_nonneg (norm_nonneg z) _))

private lemma norm_nat_add_cpow_le {s a : ℂ} (ha : 0 < a.re) (hs : 0 ≤ s.re) {n : ℕ}
    (hn : 1 ≤ n) : ‖((n : ℂ) + a) ^ (-s)‖ ≤ Real.exp (π * |s.im|) * (n : ℝ) ^ (-s.re) := by
  have h1 := norm_cpow_le_mul_exp ((n : ℂ) + a) (-s)
  simp only [neg_re, neg_im, abs_neg] at h1
  have h2 := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn : (0 : ℝ) < n)
    (by simpa using norm_nat_add_ge ha n le_rfl) (by linarith : -s.re ≤ 0)
  rw [mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

private lemma summable_nat_add_cpow {s a : ℂ} (ha : 0 < a.re) (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ((n : ℂ) + a) ^ (-s)) := by
  refine ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).mul_left
    (Real.exp (π * |s.im|))).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_nat_add_cpow_le ha (by linarith) hn

private lemma tendsto_nat_add_cpow_zero {s a : ℂ} (ha : 0 < a.re) (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ) + a) ^ (-s)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ (by simpa [mul_zero] using ((tendsto_rpow_neg_atTop hs).comp
      tendsto_natCast_atTop_atTop).const_mul (Real.exp (π * |s.im|))))
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact norm_nat_add_cpow_le ha hs.le hN

private def emTerm (s a : ℂ) (n : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)

private lemma norm_emTerm_le {s a : ℂ} (ha : 0 < a.re) {σ₀ T : ℝ} (hσ : σ₀ ≤ s.re)
    (hσ1 : -1 < σ₀) (hT : |s.im| ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    ‖emTerm s a n‖ ≤ Real.exp (π * T) * (n : ℝ) ^ (-σ₀ - 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : ∀ u ∈ Ι (0 : ℝ) 1,
      ‖(u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)‖ ≤
        Real.exp (π * T) * (n : ℝ) ^ (-σ₀ - 2) := fun u hu ↦ by
    rw [uIoc_of_le zero_le_one] at hu
    have hpoly : ‖(u * (1 - u) : ℂ)‖ ≤ 1 := by
      rw [show (u * (1 - u) : ℂ) = ((u * (1 - u) : ℝ) : ℂ) by push_cast; rfl,
        norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2))]
      nlinarith [hu.1, hu.2]
    have hpow := norm_cpow_le_mul_exp ((n : ℂ) + a + (u : ℂ)) (-s - 2)
    simp only [sub_re, neg_re, re_ofNat, sub_im, neg_im, im_ofNat, sub_zero, abs_neg] at hpow
    have h2 : ‖(n : ℂ) + a + (u : ℂ)‖ ^ (-s.re - 2) ≤ (n : ℝ) ^ (-σ₀ - 2) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) (norm_nat_add_ge ha n hu.1.le)
        (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    have h3 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT Real.pi_pos.le)
    rw [norm_mul]
    exact (mul_le_mul hpoly hpow (norm_nonneg _) zero_le_one).trans (by
      rw [one_mul, mul_comm]
      exact mul_le_mul h3 h2 (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
  simpa [emTerm, abs_of_nonneg zero_le_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma summable_emTerm {s a : ℂ} (ha : 0 < a.re) (hs : -1 < s.re) :
    Summable (emTerm s a) := by
  refine ((Real.summable_nat_rpow.mpr (by linarith : -s.re - 2 < -1)).mul_left
    (Real.exp (π * |s.im|))).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_emTerm_le ha le_rfl hs le_rfl hn

private lemma continuousOn_emIntegrand {a : ℂ} (ha : 0 < a.re) (n : ℕ) (s : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2))
      (Icc 0 1) :=
  (Continuous.continuousOn (by fun_prop)).mul
    (ContinuousOn.cpow (Continuous.continuousOn (by fun_prop)) continuousOn_const
      fun _ hu ↦ mem_slitPlane_nat_add ha n hu.1)

private lemma differentiableAt_emTerm {a : ℂ} (ha : 0 < a.re) (n : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun z ↦ emTerm z a n) s := by
  let F' : ℂ → ℝ → ℂ := fun z u ↦
    -(u * (1 - u) : ℂ) * (((n : ℂ) + a + (u : ℂ)) ^ (-z - 2) * log ((n : ℂ) + a + (u : ℂ)))
  have hslit : ∀ p ∈ closedBall s 1 ×ˢ Icc (0 : ℝ) 1, (n : ℂ) + a + (p.2 : ℂ) ∈ slitPlane :=
    fun p hp ↦ mem_slitPlane_nat_add ha n hp.2.1
  have hcont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (closedBall s 1 ×ˢ Icc (0 : ℝ) 1) :=
    (Continuous.continuousOn (by fun_prop : Continuous fun p : ℂ × ℝ ↦
      -(p.2 * (1 - p.2) : ℂ))).mul (((by fun_prop : Continuous fun p : ℂ × ℝ ↦
        (n : ℂ) + a + (p.2 : ℂ)).continuousOn.cpow (by fun_prop :
          Continuous fun p : ℂ × ℝ ↦ -p.1 - 2).continuousOn hslit).mul
        ((by fun_prop : Continuous fun p : ℂ × ℝ ↦
          (n : ℂ) + a + (p.2 : ℂ)).continuousOn.clog hslit))
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall s 1).prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds s zero_lt_one) (Eventually.of_forall fun z ↦ by
      rw [uIoc_of_le zero_le_one]
      exact ((continuousOn_emIntegrand ha n z).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((continuousOn_emIntegrand ha n s).integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    (by
      rw [uIoc_of_le zero_le_one]
      exact ((hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hv ↦
        ⟨mem_closedBall_self zero_le_one, hv⟩).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards with u hu z hz
      rw [uIoc_of_le zero_le_one] at hu
      exact hC (z, u) ⟨ball_subset_closedBall hz, Ioc_subset_Icc_self hu⟩)
    intervalIntegrable_const (by
      filter_upwards with u hu z _
      rw [uIoc_of_le zero_le_one] at hu
      have hd := ((hasDerivAt_id z).neg.sub_const 2).const_cpow
        (Or.inl (slitPlane_ne_zero (mem_slitPlane_nat_add ha n hu.1.le)))
      exact (hd.const_mul (u * (1 - u) : ℂ)).congr_deriv
        (by dsimp [F']; ring))).2.differentiableAt

private lemma differentiableOn_emRemainder {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun s ↦ ∑' n : ℕ, emTerm s a n) {s : ℂ | -1 < s.re} := by
  intro s₀ (hs₀ : -1 < s₀.re)
  let r : ℝ := (s₀.re + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let σ₀ : ℝ := s₀.re - r
  let T : ℝ := |s₀.im| + r
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall s₀ r).exists_bound_of_continuousOn
    (continuous_iff_continuousAt.mpr fun z ↦
      (differentiableAt_emTerm ha 0 z).continuousAt).continuousOn
  let uBound : ℕ → ℝ := fun n ↦ if n = 0 then C₀ else Real.exp (π * T) * (n : ℝ) ^ (-σ₀ - 2)
  have hu : Summable uBound := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by dsimp [σ₀, r]; linarith))).mul_left _
  have hdiff_ball : DifferentiableOn ℂ (fun s ↦ ∑' n : ℕ, emTerm s a n) (ball s₀ r) := by
    refine differentiableOn_tsum_of_summable_norm hu
      (fun n z _ ↦ (differentiableAt_emTerm ha n z).differentiableWithinAt) isOpen_ball ?_
    intro n w hw
    rcases eq_or_ne n 0 with rfl | hn
    · exact hC₀ w (ball_subset_closedBall hw)
    · dsimp [uBound]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      have hw_dist : ‖w - s₀‖ < r := mem_ball_iff_norm.mp hw
      have hre := abs_lt.mp ((abs_re_le_norm (w - s₀)).trans_lt hw_dist)
      have him := (abs_im_le_norm (w - s₀)).trans_lt hw_dist
      simp only [sub_re] at hre; simp only [sub_im] at him
      exact norm_emTerm_le ha (by dsimp [σ₀]; linarith) (by dsimp [σ₀, r]; linarith)
        (by dsimp [T]; linarith [abs_sub_abs_le_abs_sub w.im s₀.im]) (Nat.pos_of_ne_zero hn)
  exact (hdiff_ball.differentiableAt (ball_mem_nhds s₀ hr)).differentiableWithinAt

private lemma emTerm_euler_maclaurin {s a : ℂ} (ha : 0 < a.re) (hs1 : s ≠ 1) (n : ℕ) :
    (s * (s + 1) / 2) * emTerm s a n =
      (1 / 2 : ℂ) * (((n : ℂ) + a) ^ (-s) + ((n + 1 : ℕ) + a : ℂ) ^ (-s)) -
        (((n + 1 : ℕ) + a : ℂ) ^ (1 - s) - ((n : ℂ) + a) ^ (1 - s)) / (1 - s) := by
  let z : ℝ → ℂ := fun u ↦ (n : ℂ) + a + (u : ℂ)
  let G : ℝ → ℂ := fun u ↦ -(s / 2) * (u * (1 - u) : ℂ) * z u ^ (-s - 1) +
    ((u : ℂ) - 1 / 2) * z u ^ (-s) - z u ^ (1 - s) / (1 - s)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((s * (s + 1) / 2) * ((u * (1 - u) : ℂ) * z u ^ (-s - 2))) u := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have hp (w : ℂ) : HasDerivAt (fun t : ℝ ↦ z t ^ w) (w * z u ^ (w - 1)) u :=
      (((hasDerivAt_id (u : ℂ)).const_add ((n : ℂ) + a)).cpow_const
        (mem_slitPlane_nat_add ha n hu.1)).comp_ofReal.congr_deriv (mul_one _)
    have hpoly : HasDerivAt (fun t : ℝ ↦ (t * (1 - t) : ℂ)) (1 - 2 * (u : ℂ)) u := by
      have hreal : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * u) u :=
        ((hasDerivAt_id u).mul ((hasDerivAt_id u).const_sub 1)).congr_deriv (by simp; ring)
      simpa [mul_comm] using hreal.ofReal_comp
    have hA : HasDerivAt (fun t : ℝ ↦ -(s / 2) * (t * (1 - t) : ℂ) * z t ^ (-s - 1))
        (-(s / 2) * (1 - 2 * (u : ℂ)) * z u ^ (-s - 1) +
          -(s / 2) * (u * (1 - u) : ℂ) * ((-s - 1) * z u ^ (-s - 2))) u := by
      have htmp := (hpoly.const_mul (-(s / 2))).mul (hp (-s - 1))
      rw [show -s - 1 - 1 = -s - 2 by ring] at htmp; exact htmp.congr_deriv (by ring)
    have hB := (Complex.ofRealCLM.hasDerivAt.sub_const (1 / 2 : ℂ)).mul (hp (-s))
    have hC : HasDerivAt (fun t : ℝ ↦ z t ^ (1 - s) / (1 - s))
        ((1 - s) * z u ^ (-s) / (1 - s)) u := by
      simpa [show (1 - s) - 1 = -s by ring] using (hp (1 - s)).div_const (1 - s)
    refine ((hA.add hB).sub hC).congr_deriv ?_
    simp only [ofRealCLM_apply, ofReal_one]
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1.symm)]; ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (s * (s + 1) / 2) * ((u * (1 - u) : ℂ) * z u ^ (-s - 2))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_emIntegrand ha n s)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  change (s * (s + 1) / 2) * emTerm s a n = G 1 - G 0 at hftc
  rw [hftc]; dsimp [G, z]; simp only [sub_self, mul_zero, zero_mul, add_zero, sub_zero]
  rw [show (n : ℂ) + a + 1 = ((n + 1 : ℕ) : ℂ) + a by push_cast; ring]; push_cast; ring

private lemma emSum_partial {s a : ℂ} (ha : 0 < a.re) (hs1 : s ≠ 1) (N : ℕ) :
    a ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * a ^ (-s) +
        (s * (s + 1) / 2) * ∑ n ∈ Finset.range N, emTerm s a n =
      (∑ n ∈ Finset.range N, ((n : ℂ) + a) ^ (-s)) +
        (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) + ((N : ℂ) + a) ^ (1 - s) / (s - 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    have h1 (z : ℂ) : z ^ (1 - s) / (1 - s) = -(z ^ (1 - s) / (s - 1)) := by
      rw [show 1 - s = -(s - 1) by ring, div_neg]
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, Finset.sum_range_succ,
      emTerm_euler_maclaurin ha hs1 N, sub_div, h1 _, h1 _]
    ring

private lemma isOpen_re_gt_neg_one_sdiff_one : IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 1} :=
  (isOpen_lt continuous_const continuous_re).inter isOpen_compl_singleton

private lemma isPreconnected_re_gt_neg_one_sdiff_one :
    IsPreconnected {s : ℂ | -1 < s.re ∧ s ≠ 1} := by
  let S : Set ℂ := {s : ℂ | -1 < s.re ∧ s ≠ 1}
  have hconv : Convex ℝ {s : ℂ | -1 < s.re} := convex_halfSpace_re_gt (-1)
  refine (IsPathConnected.isConnected ⟨(2 : ℂ), by norm_num [S], fun s hs ↦ ?_⟩).isPreconnected
  have hseg_im : ∀ {z : ℂ}, -1 < z.re → z.im ≠ 0 → JoinedIn S (2 : ℂ) z := fun hz hzim ↦
    JoinedIn.of_segment_subset fun w hw ↦ ⟨hconv.segment_subset (by norm_num) hz hw, by
      rcases (segment_eq_image ℝ (2 : ℂ) _ ▸ hw) with ⟨t, _, rfl⟩
      intro h1
      have him := congrArg Complex.im h1
      simp only [add_im, smul_im, smul_eq_mul, im_ofNat, mul_zero, zero_add, one_im] at him
      rcases mul_eq_zero.mp him with ht0 | hz0
      · simp [ht0] at h1
      · exact hzim hz0⟩
  by_cases hzim : s.im = 0
  · refine (hseg_im (by simpa using hs.1) (by simp [hzim])).trans
      (show JoinedIn S (s + I) s from JoinedIn.of_segment_subset fun w hw ↦
        ⟨hconv.segment_subset (by simpa using hs.1) hs.1 hw, fun h1 ↦ ?_⟩)
    rcases (segment_eq_image ℝ (s + I) s ▸ hw) with ⟨t, _, rfl⟩
    have hre := congrArg Complex.re h1
    simp only [add_re, smul_re, smul_eq_mul, I_re, add_zero, one_re] at hre
    exact hs.2 (Complex.ext (by simp only [one_re]; linarith) hzim)
  · exact hseg_im hs.1 hzim

/-! ### Part 1: Euler–Maclaurin Analytic Continuation and Regularization -/

/-- Euler–Maclaurin analytic continuation of the Hurwitz zeta function `ζ(s, a)` to the
half-plane `{s : ℂ | -1 < s.re ∧ s ≠ 1}` for parameters `a : ℂ` with `0 < a.re`. -/
def hurwitzZetaCont (s a : ℂ) : ℂ :=
  a ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * a ^ (-s) +
    (s * (s + 1) / 2) *
      ∑' n : ℕ, ∫ u in (0 : ℝ)..1, (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)

/-- Unfolding identity for `Complex.hurwitzZetaCont`. -/
theorem hurwitzZetaCont_def (s a : ℂ) :
    hurwitzZetaCont s a =
      a ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * a ^ (-s) +
        (s * (s + 1) / 2) *
          ∑' n : ℕ, ∫ u in (0 : ℝ)..1,
            (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2) := by rfl

private lemma hurwitzZetaCont_eq_emTerm {s a : ℂ} :
    hurwitzZetaCont s a =
      a ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * a ^ (-s) +
        (s * (s + 1) / 2) * ∑' n : ℕ, emTerm s a n := by rfl

/-- `Complex.hurwitzZetaCont` is holomorphic on `{s : ℂ | -1 < s.re ∧ s ≠ 1}` for `0 < a.re`. -/
theorem differentiableOn_hurwitzZetaCont {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun s ↦ hurwitzZetaCont s a) {s : ℂ | -1 < s.re ∧ s ≠ 1} := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  intro s hs
  have h1 := (((hasDerivAt_id s).const_sub 1).const_cpow (Or.inl ha0)).differentiableAt.div
    ((differentiableAt_id).sub (differentiableAt_const 1)) (sub_ne_zero.mpr hs.2)
  have h2 := (((hasDerivAt_id s).neg).const_cpow (Or.inl ha0)).differentiableAt.const_mul
    (1 / 2 : ℂ)
  have h4 := (differentiableOn_emRemainder ha).differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs.1)
  exact ((h1.add h2).add ((by fun_prop :
    DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1) / 2) s).mul h4)).differentiableWithinAt

/-- For `0 < a.re` and `1 < s.re`, `Complex.hurwitzZetaCont s a` equals the Dirichlet series
`∑' n : ℕ, ((n : ℂ) + a) ^ (-s)`. -/
theorem hurwitzZetaCont_eq_tsum {s a : ℂ} (ha : 0 < a.re) (hs : 1 < s.re) :
    hurwitzZetaCont s a = ∑' n : ℕ, ((n : ℂ) + a) ^ (-s) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hlim_rem : Tendsto (fun N : ℕ ↦ a ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * a ^ (-s) +
        (s * (s + 1) / 2) * ∑ n ∈ Finset.range N, emTerm s a n)
      atTop (𝓝 (hurwitzZetaCont s a)) := by
    rw [hurwitzZetaCont_eq_emTerm]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      (summable_emTerm ha (by linarith)).hasSum.tendsto_sum_nat)
  have hlim_dir := (summable_nat_add_cpow ha hs).hasSum.tendsto_sum_nat
  have hlim_tail1 := tendsto_nat_add_cpow_zero ha (by linarith : 0 < s.re)
  have hlim_tail2 : Tendsto (fun N : ℕ ↦ ((N : ℂ) + a) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    have ht := (tendsto_nat_add_cpow_zero (s := s - 1) ha (by simp; linarith)).div_const (s - 1)
    rw [zero_div] at ht
    exact ht.congr fun N ↦ by rw [neg_sub]
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, ((n : ℂ) + a) ^ (-s)) +
        (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) + ((N : ℂ) + a) ^ (1 - s) / (s - 1))
      atTop (𝓝 (∑' n : ℕ, ((n : ℂ) + a) ^ (-s))) := by
    simpa using (hlim_dir.add (hlim_tail1.const_mul _)).add hlim_tail2
  exact tendsto_nhds_unique hlim_rem (hlim_rhs.congr fun N ↦ (emSum_partial ha hs1 N).symm)

/-- For `x ∈ (0, 1]` and `-1 < s.re` with `s ≠ 1`, `Complex.hurwitzZetaCont s x` coincides with
Mathlib's `HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s`. -/
theorem hurwitzZetaCont_eq_hurwitzZeta {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : -1 < s.re) (hs1 : s ≠ 1) :
    hurwitzZetaCont s (x : ℂ) = HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s := by
  have hxpos : 0 < (x : ℂ).re := by simpa using hx.1
  have hf_an := (differentiableOn_hurwitzZetaCont hxpos).analyticOnNhd
    isOpen_re_gt_neg_one_sdiff_one
  have hg_an : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (x : UnitAddCircle))
      {z : ℂ | -1 < z.re ∧ z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (HurwitzZeta.differentiableAt_hurwitzZeta
      (x : UnitAddCircle) hz.2).differentiableWithinAt) isOpen_re_gt_neg_one_sdiff_one
  have hev : (fun z ↦ hurwitzZetaCont z (x : ℂ)) =ᶠ[𝓝 (2 : ℂ)]
      HurwitzZeta.hurwitzZeta (x : UnitAddCircle) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z (hz : 1 < z.re)
    rw [hurwitzZetaCont_eq_tsum hxpos hz,
      ← (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (Ioc_subset_Icc_self hx) hz).tsum_eq]
    exact tsum_congr fun n ↦ by rw [cpow_neg, one_div]
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_re_gt_neg_one_sdiff_one
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | -1 < z.re ∧ z ≠ 1}) hev ⟨hs, hs1⟩

/-- Translation recurrence `hurwitzZetaCont s a = a ^ (-s) + hurwitzZetaCont s (a + 1)` on the
half-plane `{s : ℂ | -1 < s.re ∧ s ≠ 1}` for `0 < a.re`. -/
theorem hurwitzZetaCont_add_one {s a : ℂ} (ha : 0 < a.re) (hs : -1 < s.re) (hs1 : s ≠ 1) :
    hurwitzZetaCont s a = a ^ (-s) + hurwitzZetaCont s (a + 1) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have hf_an := (differentiableOn_hurwitzZetaCont ha).analyticOnNhd isOpen_re_gt_neg_one_sdiff_one
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ a ^ (-z) + hurwitzZetaCont z (a + 1))
      {z : ℂ | -1 < z.re ∧ z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      ((((hasDerivAt_id z).neg.const_cpow (Or.inl ha0)).differentiableAt).add
        ((differentiableOn_hurwitzZetaCont ha1).differentiableAt
          (isOpen_re_gt_neg_one_sdiff_one.mem_nhds hz))).differentiableWithinAt)
      isOpen_re_gt_neg_one_sdiff_one
  have hev : (fun z ↦ hurwitzZetaCont z a) =ᶠ[𝓝 (2 : ℂ)]
      (fun z ↦ a ^ (-z) + hurwitzZetaCont z (a + 1)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z (hz : 1 < z.re)
    rw [hurwitzZetaCont_eq_tsum ha hz, hurwitzZetaCont_eq_tsum ha1 hz,
      (summable_nat_add_cpow ha hz).tsum_eq_zero_add, Nat.cast_zero, zero_add]
    exact congrArg _ (tsum_congr fun n ↦ by push_cast; ring_nf)
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_re_gt_neg_one_sdiff_one
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | -1 < z.re ∧ z ≠ 1}) hev ⟨hs, hs1⟩

/-- Special value `Complex.hurwitzZetaCont 0 a = 1 / 2 - a`. -/
@[simp]
theorem hurwitzZetaCont_zero (a : ℂ) : hurwitzZetaCont 0 a = 1 / 2 - a := by
  rw [hurwitzZetaCont_def]
  simp only [sub_zero, cpow_one, zero_sub, zero_mul, zero_div]
  rw [cpow_neg, cpow_zero, inv_one, mul_one, div_neg, div_one]; ring

/-- Pole-regularized analytic continuation of `ζ(s, a) - (s - 1)⁻¹` to `{s : ℂ | -1 < s.re}`
for `0 < a.re`. -/
def hurwitzZetaReg (s a : ℂ) : ℂ :=
  dslope (fun z : ℂ ↦ a ^ (1 - z)) 1 s + (1 / 2 : ℂ) * a ^ (-s) +
    (s * (s + 1) / 2) *
      ∑' n : ℕ, ∫ u in (0 : ℝ)..1, (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2)

/-- Unfolding identity for `Complex.hurwitzZetaReg`. -/
theorem hurwitzZetaReg_def (s a : ℂ) :
    hurwitzZetaReg s a =
      dslope (fun z : ℂ ↦ a ^ (1 - z)) 1 s + (1 / 2 : ℂ) * a ^ (-s) +
        (s * (s + 1) / 2) *
          ∑' n : ℕ, ∫ u in (0 : ℝ)..1,
            (u * (1 - u) : ℂ) * ((n : ℂ) + a + (u : ℂ)) ^ (-s - 2) := by rfl

/-- Away from `s = 1`, `Complex.hurwitzZetaReg s a` equals
`Complex.hurwitzZetaCont s a - (s - 1)⁻¹`. -/
theorem hurwitzZetaReg_eq_sub_inv {s a : ℂ} (hs1 : s ≠ 1) :
    hurwitzZetaReg s a = hurwitzZetaCont s a - (s - 1)⁻¹ := by
  rw [hurwitzZetaReg_def, hurwitzZetaCont_def, dslope_of_ne _ hs1, slope_def_field]
  simp only [sub_self, cpow_zero]; ring

/-- `Complex.hurwitzZetaReg` is holomorphic on `{s : ℂ | -1 < s.re}` for `0 < a.re`. -/
theorem differentiableOn_hurwitzZetaReg {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun s ↦ hurwitzZetaReg s a) {s : ℂ | -1 < s.re} := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hd_dslope : DifferentiableOn ℂ (dslope (fun z : ℂ ↦ a ^ (1 - z)) 1) {s : ℂ | -1 < s.re} :=
    (differentiableOn_dslope ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (-1 : ℝ) < (1 : ℂ).re))).mpr (Differentiable.differentiableOn fun z ↦
        (((hasDerivAt_id z).const_sub 1).const_cpow (Or.inl ha0)).differentiableAt)
  intro s hs
  have h1 := hd_dslope.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
  have h2 := (((hasDerivAt_id s).neg).const_cpow (Or.inl ha0)).differentiableAt.const_mul
    (1 / 2 : ℂ)
  have h4 := (differentiableOn_emRemainder ha).differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
  exact ((h1.add h2).add ((by fun_prop :
    DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1) / 2) s).mul h4)).differentiableWithinAt

/-- `Complex.hurwitzZetaReg · a` is complex-analytic at every `s` with `-1 < s.re` when
`0 < a.re`. -/
theorem analyticAt_hurwitzZetaReg {a : ℂ} (ha : 0 < a.re) {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ (fun z ↦ hurwitzZetaReg z a) s :=
  ((differentiableOn_hurwitzZetaReg ha).analyticOnNhd
    (isOpen_lt continuous_const continuous_re)) s hs

/-- Regularized value at `s = 1`: `Complex.hurwitzZetaReg 1 a = -Complex.digamma a` for
`0 < a.re`. -/
@[simp]
theorem hurwitzZetaReg_one_eq_neg_digamma {a : ℂ} (ha : 0 < a.re) :
    hurwitzZetaReg 1 a = -digamma a := by
  have hdiff_reg : ContinuousAt (fun s : ℂ ↦ hurwitzZetaReg s a - riemannZeta₀ s) 1 :=
    (((differentiableOn_hurwitzZetaReg ha).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))).sub
      differentiable_riemannZeta₀.differentiableAt).continuousAt
  have hlim_lhs : Tendsto (fun σ : ℝ ↦ hurwitzZetaReg (σ : ℂ) a - riemannZeta₀ (σ : ℂ))
      (𝓝[>] 1) (𝓝 (hurwitzZetaReg 1 a - Real.eulerMascheroniConstant)) := by
    simpa [Function.comp_def, riemannZeta₀_one] using
      (hdiff_reg.tendsto.comp (continuous_ofReal.continuousAt.tendsto (x := (1 : ℝ)))).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  let g : ℕ → ℝ → ℂ := fun n σ ↦ ((n : ℂ) + a) ^ (-(σ : ℂ)) - ((n : ℂ) + 1) ^ (-(σ : ℂ))
  have hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Icc 1 2) := fun n ↦
    (ContinuousOn.cpow continuousOn_const continuous_ofReal.continuousOn.neg fun _ _ ↦
      Or.inl (by simpa using re_nat_add_pos ha n le_rfl)).sub
    (ContinuousOn.cpow continuousOn_const continuous_ofReal.continuousOn.neg fun _ _ ↦
      Or.inl (by simp only [add_re, natCast_re, one_re]; positivity))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont 0)
  let uBound : ℕ → ℝ := fun n ↦ if n = 0 then C₀ else 2 * ‖a - 1‖ * (n : ℝ) ^ (-2 : ℝ)
  have hu : Summable uBound := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))).mul_left _
  have hbound : ∀ n : ℕ, ∀ σ ∈ Icc (1 : ℝ) 2, ‖g n σ‖ ≤ uBound n := fun n σ hσ ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hC₀ σ hσ
    · dsimp [uBound]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      let φ : ℝ → ℂ := fun t ↦ ((n : ℂ) + 1 + (t : ℂ) * (a - 1)) ^ (-(σ : ℂ))
      let φ' : ℝ → ℂ := fun t ↦
        -(σ : ℂ) * (a - 1) * ((n : ℂ) + 1 + (t : ℂ) * (a - 1)) ^ (-((σ + 1 : ℝ) : ℂ))
      have hre (t : ℝ) : ((n : ℂ) + 1 + (t : ℂ) * (a - 1)).re = (n : ℝ) + (1 - t) + t * a.re := by
        simp only [add_re, natCast_re, one_re, mul_re, ofReal_re, ofReal_im, sub_re, zero_mul,
          sub_zero]; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hslit : ∀ t ∈ Icc (0 : ℝ) 1, (n : ℂ) + 1 + (t : ℂ) * (a - 1) ∈ slitPlane := fun t ht ↦
        mem_slitPlane_iff.mpr (Or.inl (by rw [hre t]; nlinarith [ht.1, ht.2, hn1]))
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        refine (((((hasDerivAt_id (t : ℂ)).mul_const (a - 1)).const_add
          ((n : ℂ) + 1)).cpow_const (c := -(σ : ℂ)) (hslit t ht)).comp_ofReal).congr_deriv ?_
        simp only [id_eq, one_mul]; dsimp [φ']
        rw [show -(σ : ℂ) - 1 = -((σ + 1 : ℝ) : ℂ) by push_cast; ring]; ring
      have hint : IntervalIntegrable φ' volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          ((continuousOn_const.mul (((by fun_prop : Continuous fun t : ℝ ↦
            (n : ℂ) + 1 + (t : ℂ) * (a - 1)).continuousOn).cpow continuousOn_const
              hslit)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      rw [show g n σ = φ 1 - φ 0 by
            dsimp [g, φ]; simp only [one_mul, zero_mul, add_zero]; ring_nf,
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hle : ∀ t ∈ Ι (0 : ℝ) 1, ‖φ' t‖ ≤ 2 * ‖a - 1‖ * (n : ℝ) ^ (-2 : ℝ) := fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have hpow : ‖((n : ℂ) + 1 + (t : ℂ) * (a - 1)) ^ (-((σ + 1 : ℝ) : ℂ))‖ ≤
            (n : ℝ) ^ (-2 : ℝ) := by
          rw [show -((σ + 1 : ℝ) : ℂ) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
          exact (Real.rpow_le_rpow_of_nonpos (by positivity) ((show (n : ℝ) ≤
            ((n : ℂ) + 1 + (t : ℂ) * (a - 1)).re by
              rw [hre t]; nlinarith [ht.1, ht.2, ha]).trans (re_le_norm _))
            (by linarith [hσ.1])).trans
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hσ.1]))
        have hσ2 : ‖-(σ : ℂ)‖ ≤ 2 := by
          rw [norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.1])]
          exact hσ.2
        dsimp [φ']; rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hσ2 (norm_nonneg _)) hpow
          (norm_nonneg _) (by positivity)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hle).trans_eq (by simp)
  have hlim_rhs : Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, g n σ) (𝓝[>] 1) (𝓝 (∑' n : ℕ, g n 1)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (1 : ℝ) < 2)]
    exact ((continuousOn_tsum hg_cont hu hbound).continuousWithinAt
      (left_mem_Icc.mpr one_le_two)).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
  have heq : (fun σ : ℝ ↦ hurwitzZetaReg (σ : ℂ) a - riemannZeta₀ (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun σ : ℝ ↦ ∑' n : ℕ, g n σ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
    have hre1 : 1 < (σ : ℂ).re := by simpa using hσ.1
    have hne1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.1.ne'
    rw [hurwitzZetaReg_eq_sub_inv hne1, hurwitzZetaCont_eq_tsum ha hre1, sub_sub,
      ← riemannZeta_eq_inv_sub_add hne1, zeta_eq_tsum_one_div_nat_add_one_cpow hre1]
    simp_rw [one_div, ← cpow_neg]
    exact ((summable_nat_add_cpow (s := (σ : ℂ)) ha hre1).tsum_sub
      (summable_nat_add_cpow (s := (σ : ℂ)) (a := 1) (by norm_num) hre1)).symm
  have hval := tendsto_nhds_unique (hlim_lhs.congr' heq) hlim_rhs
  have hg1 : ∑' n : ℕ, g n 1 = -digamma a - Real.eulerMascheroniConstant := by
    rw [show (fun n : ℕ ↦ g n 1) = fun n : ℕ ↦ -(1 / ((n : ℂ) + 1) - 1 / (a + n)) from
        funext fun n ↦ by
          dsimp [g]; simp only [cpow_neg_one, ← one_div, add_comm (n : ℂ) a]; ring,
      tsum_neg, digamma_eq_gaussSeries (nat_neg_ne_of_re_pos ha)]
    ring
  rw [hg1] at hval; linear_combination hval

/-- Generalized Stieltjes constant `γ_k(a) = (-1)^k * iteratedDeriv k (hurwitzZetaReg · a) 1`. -/
def generalizedStieltjesConstant (k : ℕ) (a : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * iteratedDeriv k (fun s ↦ hurwitzZetaReg s a) 1

/-- Unfolding identity for `Complex.generalizedStieltjesConstant`. -/
theorem generalizedStieltjesConstant_def (k : ℕ) (a : ℂ) :
    generalizedStieltjesConstant k a =
      (-1 : ℂ) ^ k * iteratedDeriv k (fun s ↦ hurwitzZetaReg s a) 1 := by rfl

/-- Zeroth generalized Stieltjes constant `γ_0(a) = -Complex.digamma a` for `0 < a.re`. -/
@[simp]
theorem generalizedStieltjesConstant_zero {a : ℂ} (ha : 0 < a.re) :
    generalizedStieltjesConstant 0 a = -digamma a := by
  rw [generalizedStieltjesConstant_def, pow_zero, one_mul, iteratedDeriv_zero,
    hurwitzZetaReg_one_eq_neg_digamma ha]

/-- First generalized Stieltjes constant `γ_1(a) = -deriv (hurwitzZetaReg · a) 1`. -/
@[simp]
theorem generalizedStieltjesConstant_one (a : ℂ) :
    generalizedStieltjesConstant 1 a = -deriv (fun s ↦ hurwitzZetaReg s a) 1 := by
  rw [generalizedStieltjesConstant_def, pow_one, iteratedDeriv_one, neg_one_mul]

/-- Second generalized Stieltjes constant `γ_2(a) = deriv (deriv (hurwitzZetaReg · a)) 1`. -/
@[simp]
theorem generalizedStieltjesConstant_two (a : ℂ) :
    generalizedStieltjesConstant 2 a = deriv (deriv (fun s ↦ hurwitzZetaReg s a)) 1 := by
  rw [generalizedStieltjesConstant_def, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul,
    iteratedDeriv_succ, iteratedDeriv_one]

end Complex

namespace Real

/-- Real generalized Stieltjes constant
`γ_k(x) = Re (Complex.generalizedStieltjesConstant k x)`. -/
def generalizedStieltjesConstant (k : ℕ) (x : ℝ) : ℝ :=
  (Complex.generalizedStieltjesConstant k (x : ℂ)).re

/-- Unfolding identity for `Real.generalizedStieltjesConstant`. -/
theorem generalizedStieltjesConstant_def (k : ℕ) (x : ℝ) :
    generalizedStieltjesConstant k x = (Complex.generalizedStieltjesConstant k (x : ℂ)).re := by
  rfl

/-- Zeroth real generalized Stieltjes constant `γ_0(x) = -Real.digamma x` for `0 < x`. -/
@[simp]
theorem generalizedStieltjesConstant_zero {x : ℝ} (hx : 0 < x) :
    generalizedStieltjesConstant 0 x = -digamma x := by
  rw [generalizedStieltjesConstant_def,
    Complex.generalizedStieltjesConstant_zero (by simpa using hx),
    Complex.digamma_ofReal, Complex.neg_re, Complex.ofReal_re]

end Real

namespace Complex

/-! ### Part 2: Lerch's Formula and Special Zeta Derivatives -/

private def lerchDerivZero (x : ℝ) : ℝ :=
  (x - 1 / 2) * Real.log x - x +
    (1 / 2) * ∑' n : ℕ, ∫ u in (0 : ℝ)..1, u * (1 - u) / ((n : ℝ) + x + u) ^ 2

private lemma intervalIntegrable_lerch_term {z : ℝ} (hz : 0 < z) (n : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ u * (1 - u) / ((n : ℝ) + z + u) ^ 2) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
  rw [uIcc_of_le zero_le_one] at hu
  have hpos : 0 < (n : ℝ) + z + u := by linarith [hu.1]
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

private lemma summable_lerchDerivZero_term {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ ∫ u in (0 : ℝ)..1, u * (1 - u) / ((n : ℝ) + x + u) ^ 2) := by
  refine (Real.summable_nat_rpow.mpr
    (by norm_num : (-2 : ℝ) < -1)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbound : ∀ u ∈ Ι (0 : ℝ) 1,
      ‖u * (1 - u) / ((n : ℝ) + x + u) ^ 2‖ ≤ (n : ℝ) ^ (-2 : ℝ) := fun u hu ↦ by
    rw [uIoc_of_le zero_le_one] at hu
    have hden : (n : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) + x + u) ^ 2 := by
      exact_mod_cast pow_le_pow_left₀ (by positivity) (by linarith [hu.1] : (n : ℝ) ≤ _) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2))
      (sq_nonneg _)), Real.rpow_neg (by positivity), ← one_div]
    exact div_le_div₀ zero_le_one (by nlinarith [hu.1, hu.2]) (by positivity) hden
  simpa [abs_of_nonneg zero_le_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma deriv_hurwitzZetaCont_zero_eq_lerchDerivZero {x : ℝ} (hx : 0 < x) :
    deriv (fun s ↦ hurwitzZetaCont s (x : ℂ)) 0 = (lerchDerivZero x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hq : HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ (1 - s) / (s - 1))
      ((x : ℂ) * log (x : ℂ) - (x : ℂ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).const_sub 1).const_cpow (Or.inl hx0)
    refine ((by simpa [sub_zero, cpow_one] using h1 :
      HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ (1 - s)) (-(x : ℂ) * log (x : ℂ)) 0).div
      ((hasDerivAt_id (0 : ℂ)).sub_const 1) (by norm_num)).congr_deriv ?_
    simp only [id_eq, sub_zero, cpow_one, zero_sub]; ring
  have h3 : HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) * (x : ℂ) ^ (-s))
      (-(1 / 2 : ℂ) * log (x : ℂ)) 0 :=
    (((hasDerivAt_neg (0 : ℂ)).const_cpow (Or.inl hx0)).const_mul (1 / 2 : ℂ)).congr_deriv
      (by simp only [neg_zero, cpow_zero]; ring)
  have hrem : DifferentiableAt ℂ (fun s ↦ ∑' n : ℕ, emTerm s (x : ℂ) n) 0 :=
    (differentiableOn_emRemainder (by simpa using hx)).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (-1 : ℝ) < (0 : ℂ).re))
  have hpoly : HasDerivAt (fun s : ℂ ↦ s * (s + 1) / 2) (1 / 2 : ℂ) 0 :=
    (((hasDerivAt_id (0 : ℂ)).mul ((hasDerivAt_id (0 : ℂ)).add_const 1)).div_const 2).congr_deriv
      (by simp)
  have h4 : HasDerivAt (fun s : ℂ ↦ (s * (s + 1) / 2) * ∑' n : ℕ, emTerm s (x : ℂ) n)
      ((1 / 2 : ℂ) * ∑' n : ℕ, emTerm 0 (x : ℂ) n) 0 :=
    (hpoly.mul hrem.hasDerivAt).congr_deriv (by simp only [zero_mul, zero_div, add_zero])
  have h12 : DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ (1 - s) / (s - 1) +
      (1 / 2 : ℂ) * (x : ℂ) ^ (-s)) 0 := hq.differentiableAt.add h3.differentiableAt
  rw [show (fun s : ℂ ↦ hurwitzZetaCont s (x : ℂ)) = fun s : ℂ ↦ ((x : ℂ) ^ (1 - s) / (s - 1) +
      (1 / 2 : ℂ) * (x : ℂ) ^ (-s)) + (s * (s + 1) / 2) * ∑' n : ℕ, emTerm s (x : ℂ) n from rfl,
    deriv_fun_add h12 h4.differentiableAt,
    deriv_fun_add hq.differentiableAt h3.differentiableAt, hq.deriv, h3.deriv, h4.deriv]
  have hem : ∑' n : ℕ, emTerm 0 (x : ℂ) n =
      ((∑' n : ℕ, ∫ u in (0 : ℝ)..1, u * (1 - u) / ((n : ℝ) + x + u) ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_tsum]; refine tsum_congr fun n ↦ ?_
    have hc := Complex.ofRealCLM.intervalIntegral_comp_comm (intervalIntegrable_lerch_term hx n)
    simp only [ofRealCLM_apply] at hc; rw [← hc]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [neg_zero, zero_sub, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
    push_cast; rw [div_eq_mul_inv]
  rw [hem, ← ofReal_log hx.le]; dsimp [lerchDerivZero]; push_cast; ring

private lemma convexOn_lerchDerivZero : ConvexOn ℝ (Ioi 0) lerchDerivZero := by
  have hpart1 : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ (x - 1 / 2) * Real.log x - x) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (f' := fun t : ℝ ↦ Real.log t - (2 * t)⁻¹) (f'' := fun t : ℝ ↦ t⁻¹ + (2 * t ^ 2)⁻¹)
      (fun x (hx : 0 < x) ↦ (((continuousAt_id.sub continuousAt_const).mul
        (Real.continuousAt_log hx.ne')).sub continuousAt_id).continuousWithinAt)
      (by rw [interior_Ioi]; intro x (hx : 0 < x)
          exact ((((hasDerivAt_id x).sub_const (1 / 2)).mul (Real.hasDerivAt_log hx.ne')).sub
            (hasDerivAt_id x) |>.congr_deriv
            (by simp only [id_eq]; field_simp [hx.ne']; ring)).hasDerivWithinAt)
      (by rw [interior_Ioi]; intro x (hx : 0 < x)
          have hi : HasDerivAt (fun t : ℝ ↦ (2 * t)⁻¹) (-2 / (2 * x) ^ 2) x :=
            (((hasDerivAt_id x).const_mul 2).inv (by positivity : 2 * x ≠ 0)).congr_deriv
              (by simp only [id_eq]; field_simp [hx.ne'])
          exact (((Real.hasDerivAt_log hx.ne').sub hi).congr_deriv
            (by field_simp [hx.ne']; ring)).hasDerivWithinAt)
      (by rw [interior_Ioi]; intro x (hx : 0 < x); positivity)
  have hpart2 : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦
      (1 / 2) * ∑' n : ℕ, ∫ u in (0 : ℝ)..1, u * (1 - u) / ((n : ℝ) + x + u) ^ 2) := by
    refine (convexOn_iff_forall_pos.mpr ⟨convex_Ioi 0,
      fun x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab ↦ ?_⟩).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hxy : 0 < a * x + b * y := by positivity
    have hterm : ∀ n : ℕ,
        (∫ u in (0 : ℝ)..1, u * (1 - u) / ((n : ℝ) + (a * x + b * y) + u) ^ 2) ≤
          a * (∫ u in (0 : ℝ)..1, u * (1 - u) / ((n : ℝ) + x + u) ^ 2) +
            b * (∫ u in (0 : ℝ)..1, u * (1 - u) / ((n : ℝ) + y + u) ^ 2) := fun n ↦ by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((intervalIntegrable_lerch_term hx n).const_mul a)
          ((intervalIntegrable_lerch_term hy n).const_mul b)]
      refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_lerch_term hxy n)
        (((intervalIntegrable_lerch_term hx n).const_mul a).add
          ((intervalIntegrable_lerch_term hy n).const_mul b)) fun u hu ↦ ?_
      have hconv_pt := (convexOn_zpow (-2 : ℤ)).2
        (by linarith [hu.1] : (0 : ℝ) < (n : ℝ) + x + u)
        (by linarith [hu.1] : (0 : ℝ) < (n : ℝ) + y + u) ha.le hb.le hab
      rw [show a • ((n : ℝ) + x + u) + b • ((n : ℝ) + y + u) =
          (n : ℝ) + (a * x + b * y) + u by
        simp only [smul_eq_mul]; linear_combination ((n : ℝ) + u) * hab] at hconv_pt
      simp only [smul_eq_mul, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast] at hconv_pt
      have hmul := mul_le_mul_of_nonneg_left hconv_pt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
      simpa only [div_eq_mul_inv] using (le_of_eq_of_le (by ring) (hmul.trans_eq (by ring)))
    have hsx := (summable_lerchDerivZero_term hx).mul_left a
    have hsy := (summable_lerchDerivZero_term hy).mul_left b
    simp only [smul_eq_mul]; rw [← tsum_mul_left, ← tsum_mul_left, ← hsx.tsum_add hsy]
    exact Summable.tsum_le_tsum hterm (summable_lerchDerivZero_term hxy) (hsx.add hsy)
  exact hpart1.add hpart2

/-- **Lerch's derivative formula** for `Complex.hurwitzZetaCont`: for every positive real `x`,
`deriv (fun s ↦ hurwitzZetaCont s (x : ℂ)) 0 = Real.log (Real.Gamma x) - Real.log (2 * π) / 2`.
-/
theorem deriv_hurwitzZetaCont_zero {x : ℝ} (hx : 0 < x) :
    deriv (fun s ↦ hurwitzZetaCont s (x : ℂ)) 0 =
      ((Real.log (Real.Gamma x) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (lerchDerivZero y + Real.log (2 * π) / 2)
  have hf_conv : ConvexOn ℝ (Ioi 0) (Real.log ∘ f) := by
    rw [show Real.log ∘ f = fun y ↦ lerchDerivZero y + Real.log (2 * π) / 2 from
      funext fun y ↦ Real.log_exp _]
    exact convexOn_lerchDerivZero.add_const _
  have hf_feq : ∀ {y : ℝ}, 0 < y → f (y + 1) = y * f y := fun {y} hy ↦ by
    have hev : (fun s : ℂ ↦ hurwitzZetaCont s (y : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
        fun s : ℂ ↦ (y : ℂ) ^ (-s) + hurwitzZetaCont s ((y + 1 : ℝ) : ℂ) := by
      filter_upwards [isOpen_re_gt_neg_one_sdiff_one.mem_nhds
        (by norm_num : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1})] with s hs
      simpa using hurwitzZetaCont_add_one (by simpa using hy) hs.1 hs.2
    have hdy := hev.deriv_eq
    have hpow : HasDerivAt (fun s : ℂ ↦ (y : ℂ) ^ (-s)) (-log (y : ℂ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne'))
    have hcont1 : DifferentiableAt ℂ (fun s : ℂ ↦ hurwitzZetaCont s ((y + 1 : ℝ) : ℂ)) 0 :=
      (differentiableOn_hurwitzZetaCont (by simp; linarith)).differentiableAt
        (isOpen_re_gt_neg_one_sdiff_one.mem_nhds (by norm_num))
    rw [deriv_hurwitzZetaCont_zero_eq_lerchDerivZero hy,
      deriv_fun_add hpow.differentiableAt hcont1, hpow.deriv,
      deriv_hurwitzZetaCont_zero_eq_lerchDerivZero (by linarith), ← ofReal_log hy.le] at hdy
    have hreal : lerchDerivZero y = -Real.log y + lerchDerivZero (y + 1) := by
      apply ofReal_injective; push_cast; exact hdy
    dsimp [f]; rw [show lerchDerivZero (y + 1) + Real.log (2 * π) / 2 =
      Real.log y + (lerchDerivZero y + Real.log (2 * π) / 2) by linarith,
      Real.exp_add, Real.exp_log hy]
  have hf_one : f 1 = 1 := by
    have hev : (fun s : ℂ ↦ hurwitzZetaCont s ((1 : ℝ) : ℂ)) =ᶠ[𝓝 (0 : ℂ)] riemannZeta := by
      filter_upwards [isOpen_re_gt_neg_one_sdiff_one.mem_nhds
        (by norm_num : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1})] with s hs
      rw [hurwitzZetaCont_eq_hurwitzZeta ⟨zero_lt_one, le_rfl⟩ hs.1 hs.2,
        show ((1 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) by simp,
        HurwitzZeta.hurwitzZeta_zero]
    have hdz := hev.deriv_eq
    have hlog2pi : log (2 * (π : ℂ)) = ((Real.log (2 * π) : ℝ) : ℂ) := by
      rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_log (by positivity : (0 : ℝ) ≤ 2 * π)]
    rw [deriv_hurwitzZetaCont_zero_eq_lerchDerivZero zero_lt_one, deriv_riemannZeta_zero,
      hlog2pi] at hdz
    have hl1 : lerchDerivZero 1 = -Real.log (2 * π) / 2 := by
      apply ofReal_injective; push_cast; exact hdz
    dsimp [f]; rw [hl1, neg_div, neg_add_cancel, Real.exp_zero]
  have hlog := congrArg Real.log
    (Real.eq_Gamma_of_log_convex hf_conv hf_feq (fun _ ↦ Real.exp_pos _) hf_one hx)
  dsimp [f] at hlog; rw [Real.log_exp] at hlog
  rw [deriv_hurwitzZetaCont_zero_eq_lerchDerivZero hx]; congr 1; linarith

end Complex

namespace HurwitzZeta

/-- **Lerch's derivative formula** for `HurwitzZeta.hurwitzZeta`: for `x ∈ (0, 1]`,
`deriv (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) 0` equals
`Real.log (Real.Gamma x) - Real.log (2 * π) / 2`. -/
theorem deriv_hurwitzZeta_eq_log_Gamma {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    deriv (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma x) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  have hev : HurwitzZeta.hurwitzZeta (x : UnitAddCircle) =ᶠ[𝓝 (0 : ℂ)]
      fun s ↦ Complex.hurwitzZetaCont s (x : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re |>.inter
      isOpen_compl_singleton).mem_nhds (by norm_num : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1})]
      with s hs
    exact (Complex.hurwitzZetaCont_eq_hurwitzZeta hx hs.1 hs.2).symm
  rw [hev.deriv_eq]; exact Complex.deriv_hurwitzZetaCont_zero hx.1

end HurwitzZeta

namespace Complex

/-- Special derivative value of the Riemann zeta function at `s = -2`:
`deriv riemannZeta (-2) = -riemannZeta 3 / (4 * π ^ 2)`. -/
theorem deriv_riemannZeta_neg_two :
    deriv riemannZeta (-2) = -riemannZeta 3 / (4 * (π : ℂ) ^ 2) := by
  have hev : (fun s : ℂ ↦ riemannZeta (1 - s)) =ᶠ[𝓝 (3 : ℂ)] fun s : ℂ ↦
      (2 * ((2 * (π : ℂ)) ^ (-s)) * Gamma s * riemannZeta s) * cos ((π : ℂ) * s / 2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (3 : ℂ).re)] with s (hs : 1 < s.re)
    rw [riemannZeta_one_sub (nat_neg_ne_of_re_pos (by linarith)) (fun h ↦ by simp [h] at hs)]
    ring
  have hd_lhs : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s)) (-deriv riemannZeta (-2)) 3 := by
    simpa [Function.comp_def, show (1 : ℂ) - 3 = -2 by norm_num] using
      HasDerivAt.comp (h := fun s : ℂ ↦ 1 - s) 3
        ((differentiableAt_riemannZeta (by norm_num : (1 : ℂ) - 3 ≠ 1)).hasDerivAt)
        ((hasDerivAt_id (3 : ℂ)).const_sub 1)
  have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_pref : DifferentiableAt ℂ
      (fun s : ℂ ↦ 2 * ((2 * (π : ℂ)) ^ (-s)) * Gamma s * riemannZeta s) 3 :=
    (((((hasDerivAt_id (3 : ℂ)).neg).const_cpow (Or.inl (mul_ne_zero two_ne_zero hpi_ne))
      ).differentiableAt.const_mul 2).mul (differentiableAt_Gamma 3
      (nat_neg_ne_of_re_pos (by norm_num : (0 : ℝ) < (3 : ℂ).re)))).mul
      (differentiableAt_riemannZeta (by norm_num))
  have hpi3 : (π : ℂ) * 3 / 2 = (π : ℂ) + (π : ℂ) / 2 := by ring
  have hd_cos : HasDerivAt (fun s : ℂ ↦ cos ((π : ℂ) * s / 2)) ((π : ℂ) / 2) 3 := by
    refine (((hasDerivAt_cos ((π : ℂ) * 3 / 2)).comp (3 : ℂ)
      (((hasDerivAt_id (3 : ℂ)).const_mul (π : ℂ)).div_const 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hpi3, sin_add, sin_pi, cos_pi, sin_pi_div_two]; ring
  have heq := hd_lhs.unique ((hd_pref.hasDerivAt.fun_mul hd_cos).congr_of_eventuallyEq hev)
  rw [show cos ((π : ℂ) * 3 / 2) = 0 by rw [hpi3, cos_add, cos_pi, sin_pi, cos_pi_div_two]; ring,
    mul_zero, zero_add, show Gamma 3 = 2 by
      rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num,
    show (2 * (π : ℂ)) ^ (-(3 : ℂ)) = 1 / (8 * (π : ℂ) ^ 3) by
      rw [show (-(3 : ℂ)) = -((3 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast, one_div]; ring]
    at heq
  have hval : -deriv riemannZeta (-2) = riemannZeta 3 / (4 * (π : ℂ) ^ 2) := by
    rw [heq]; field_simp [hpi_ne]; ring
  linear_combination -hval

/-- Special derivative value of the Riemann zeta function at `s = -1`:
`deriv riemannZeta (-1) = 1 / 12 - Real.log Real.glaisherKinkelinConstant`. -/
theorem deriv_riemannZeta_neg_one_eq_log_glaisher :
    deriv riemannZeta (-1) = ((1 / 12 - Real.log Real.glaisherKinkelinConstant : ℝ) : ℂ) := by
  have hreal : ∀ y : ℝ, ((riemannZeta (y : ℂ)).re : ℂ) = riemannZeta (y : ℂ) := fun y ↦ by
    have hc := riemannZeta_conj (y : ℂ); rw [conj_ofReal] at hc
    have him : (riemannZeta (y : ℂ)).im = 0 := by
      have h := congrArg Complex.im hc; simp only [conj_im] at h; linarith
    exact Complex.ext rfl him.symm
  have hc : HasDerivAt (fun y : ℝ ↦ riemannZeta (y : ℂ)) (deriv riemannZeta (-1)) (-1) := by
    simpa using (differentiableAt_riemannZeta
      (by norm_num : ((-1 : ℝ) : ℂ) ≠ 1)).hasDerivAt.comp_ofReal
  have hr : HasDerivAt (fun y : ℝ ↦ ((riemannZeta (y : ℂ)).re : ℂ))
      (((deriv riemannZeta (-1)).re : ℝ) : ℂ) (-1) :=
    ofRealCLM.hasFDerivAt.comp_hasDerivAt (-1 : ℝ) (reCLM.hasFDerivAt.comp_hasDerivAt (-1 : ℝ) hc)
  rw [funext hreal] at hr
  rw [hc.unique hr, Real.log_glaisherKinkelinConstant]; congr 1; ring

end Complex
