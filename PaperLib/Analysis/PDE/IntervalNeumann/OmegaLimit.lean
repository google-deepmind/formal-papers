/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IntervalNeumann.EnergyDissipation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.IntervalNeumann.Resolvent
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# `L²`-to-`C¹` Interpolation and `ω`-Limit Steady States for 1D Neumann Parabolic Equations

Establishes `L²`-to-`C¹` interpolation under uniform `C²` bounds and homogeneous Neumann boundary
conditions (`PaperLib.PDE.neumann_l2_to_c1_interpolation`) and proves existence of a `C²([0, L])`
Neumann `ω`-limit steady state attaining the limiting energy
(`PaperLib.PDE.exists_omegaLimit_neumann_steadyState`) via Arzelà–Ascoli precompactness and the
Neumann resolvent representation, under standard Lean axioms.

## Main results

* `PaperLib.PDE.neumann_l2_to_c1_interpolation`: `L²`-to-`C¹` interpolation under uniform `C²`
  bounds and homogeneous Neumann boundary conditions.
* `PaperLib.PDE.exists_omegaLimit_neumann_steadyState`: Arzelà–Ascoli precompactness and
  `C²([0, L])` Neumann `ω`-limit steady state with `neumannEnergy L d₁ F w = E_inf`.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open _root_.PDE MeasureTheory Filter Metric Real Set Topology intervalIntegral
open scoped Real Interval BoundedContinuousFunction

private lemma ae_ne (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by rw [ae_iff]; simp

private lemma ii_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable


private lemma contDiffOn_two_deriv_props {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc 0 L)) :
    ContinuousOn v (Icc 0 L) ∧ ContinuousOn (derivWithin v (Icc 0 L)) (Icc 0 L) ∧
      ContinuousOn (derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L)) (Icc 0 L) ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt v (derivWithin v (Icc 0 L) x) x ∧
        derivWithin v (Icc 0 L) x = deriv v x) ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt (derivWithin v (Icc 0 L)) (deriv (deriv v) x) x ∧
        derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x) := by
  have hu : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hv1 : ContDiffOn ℝ 1 (derivWithin v (Icc 0 L)) (Icc 0 L) :=
    hv.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd1 : ∀ x ∈ Ioo 0 L, HasDerivAt v (derivWithin v (Icc 0 L) x) x ∧
      derivWithin v (Icc 0 L) x = deriv v x := fun x hx ↦ by
    have hda := (hv.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact ⟨hda, hda.deriv.symm⟩
  have hd2 : ∀ x ∈ Ioo 0 L, HasDerivAt (derivWithin v (Icc 0 L)) (deriv (deriv v) x) x ∧
      derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x := fun x hx ↦ by
    have hda := (hv1.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hev : derivWithin v (Icc 0 L) =ᶠ[𝓝 x] deriv v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hd1 y hy).2
    have heq : derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x := by
      rw [← hda.deriv, hev.deriv_eq]
    exact ⟨heq ▸ hda, heq⟩
  exact ⟨hv.continuousOn, hv1.continuousOn,
    (hv1.derivWithin hu (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn, hd1, hd2⟩


/-! ### Section 2: `L²`-to-`C¹` Interpolation Under Uniform `C²` Bounds -/

section L2ToC1Interpolation

private lemma sq_intervalIntegral_mul_le_of_cont {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b := ii_Icc hab (hf.pow 2)
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b := ii_Icc hab (hg.pow 2)
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b := ii_Icc hab (hf.mul hg)
  set A := ∫ x in a..b, f x ^ 2; set B := ∫ x in a..b, f x * g x; set C := ∫ x in a..b, g x ^ 2
  have hA : 0 ≤ A := integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 :=
      integral_nonneg hab fun x _ ↦ by
        rw [show (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 = (t * f x - g x) ^ 2 by ring]
        exact sq_nonneg _
    rwa [integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne; have h := hquad ((C + 1) / (2 * B)); rw [← hA0] at h
      have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hA (hquad (B / A))
    have : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

private lemma integral_abs_le_sqrt_mul_sqrt_sq {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) :
    ∫ y in (0 : ℝ)..L, |f y| ≤ Real.sqrt L * Real.sqrt (∫ y in (0 : ℝ)..L, f y ^ 2) := by
  have hcs := sq_intervalIntegral_mul_le_of_cont hL.le (continuousOn_const (c := (1 : ℝ))) hf.abs
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one, sq_abs] at hcs
  have h1 := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq (integral_nonneg hL.le fun _ _ ↦ abs_nonneg _), Real.sqrt_mul hL.le] at h1

private lemma derivWithin_eq_zero_of_neumann {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv0 : HasDerivWithinAt v 0 (Ici 0) 0) (hvL : HasDerivWithinAt v 0 (Iic L) L) :
    derivWithin v (Icc 0 L) 0 = 0 ∧ derivWithin v (Icc 0 L) L = 0 :=
  ⟨(hv0.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hL 0 (left_mem_Icc.mpr hL.le)),
   (hvL.mono Icc_subset_Iic_self).derivWithin (uniqueDiffOn_Icc hL L (right_mem_Icc.mpr hL.le))⟩

/-- **`L²`-to-`C¹` interpolation under uniform `C²` bounds and Neumann boundary conditions.**
Given `L > 0`, `B ≥ 0`, and `σ > 0`, there exists `σ₀ > 0` such that any two `C²([0, L])`
functions `v, w` satisfying homogeneous Neumann boundary conditions and `|v''|, |w''| ≤ B` on
`(0, L)` with `‖v - w‖_{L²(0, L)} < σ₀` satisfy `|v(x) - w(x)| < σ` and
`|v'(x) - w'(x)| < σ` for every `x ∈ [0, L]`. -/
theorem neumann_l2_to_c1_interpolation {L B σ : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hσ : 0 < σ) :
    ∃ σ₀ > (0 : ℝ), ∀ {v w : ℝ → ℝ},
      ContDiffOn ℝ 2 v (Set.Icc 0 L) → ContDiffOn ℝ 2 w (Set.Icc 0 L) →
      HasDerivWithinAt v 0 (Set.Ici 0) 0 → HasDerivWithinAt v 0 (Set.Iic L) L →
      HasDerivWithinAt w 0 (Set.Ici 0) 0 → HasDerivWithinAt w 0 (Set.Iic L) L →
      (∀ x ∈ Set.Ioo 0 L, |deriv (deriv v) x| ≤ B ∧ |deriv (deriv w) x| ≤ B) →
      Real.sqrt (∫ x in (0 : ℝ)..L, (v x - w x) ^ 2) < σ₀ →
      ∀ x ∈ Set.Icc 0 L,
        |v x - w x| < σ ∧ |derivWithin v (Set.Icc 0 L) x - derivWithin w (Set.Icc 0 L) x| < σ := by
  let σ₁ : ℝ := min σ (σ / (2 * L)); let r : ℝ := min L (σ₁ / (4 * B + 1))
  have hσ₁_pos : 0 < σ₁ := lt_min hσ (by positivity)
  have hr_pos : 0 < r := lt_min hL (by positivity)
  let σ₀ : ℝ := min (σ * Real.sqrt L / 2) (((σ₁ / 2) ^ 2 * r) / (2 * B * Real.sqrt L + 1))
  refine ⟨σ₀, lt_min (by positivity) (by positivity),
    fun {v w} hv hw hv0 hvL hw0 hwL hB_bd hL2 x hx ↦ ?_⟩
  let z : ℝ → ℝ := fun y ↦ v y - w y
  let z₁ : ℝ → ℝ := derivWithin z (Icc 0 L); let z₂ : ℝ → ℝ := derivWithin z₁ (Icc 0 L)
  obtain ⟨hz_cont, hz₁_cont, hz₂_cont, hzd1, hzd2⟩ := contDiffOn_two_deriv_props hL (hv.sub hw)
  obtain ⟨_, _, _, _, hvd2⟩ := contDiffOn_two_deriv_props hL hv
  obtain ⟨_, _, _, _, hwd2⟩ := contDiffOn_two_deriv_props hL hw
  have hz₁_eq : ∀ y ∈ Icc 0 L, z₁ y = derivWithin v (Icc 0 L) y - derivWithin w (Icc 0 L) y :=
    fun y hy ↦ derivWithin_sub (hv.differentiableOn (by norm_num) y hy)
      (hw.differentiableOn (by norm_num) y hy)
  have hz_bc : z₁ 0 = 0 ∧ z₁ L = 0 := by
    obtain ⟨hv0', hvL'⟩ := derivWithin_eq_zero_of_neumann hL hv0 hvL
    obtain ⟨hw0', hwL'⟩ := derivWithin_eq_zero_of_neumann hL hw0 hwL
    exact ⟨by rw [hz₁_eq 0 (left_mem_Icc.mpr hL.le), hv0', hw0', sub_self],
      by rw [hz₁_eq L (right_mem_Icc.mpr hL.le), hvL', hwL', sub_self]⟩
  have hz₂_bd : ∀ y ∈ Ioo 0 L, |z₂ y| ≤ 2 * B := fun y hy ↦ by
    have hder : HasDerivAt z₁ (deriv (deriv v) y - deriv (deriv w) y) y :=
      ((hvd2 y hy).1.sub (hwd2 y hy).1).congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhds hy.1 hy.2] with t ht using hz₁_eq t ht)
    have hval : z₂ y = deriv (deriv v) y - deriv (deriv w) y := by
      dsimp only [z₂, z₁]; rw [(hzd2 y hy).2, ← (hzd2 y hy).1.deriv, hder.deriv]
    rw [hval]
    linarith [abs_sub (deriv (deriv v) y) (deriv (deriv w) y), (hB_bd y hy).1, (hB_bd y hy).2]
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := z) (v := z₁) (u' := z₁)
    (v' := z₂) (by rwa [uIcc_of_le hL.le]) (by rwa [uIcc_of_le hL.le])
    (fun y hy ↦ (hzd1 y (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hy)).1)
    (fun y hy ↦ by
      have hy' : y ∈ Ioo 0 L := by simpa [min_eq_left hL.le, max_eq_right hL.le] using hy
      dsimp only [z₁, z₂]; rw [(hzd2 y hy').2]; exact (hzd2 y hy').1)
    (ii_Icc hL.le hz₁_cont) (ii_Icc hL.le hz₂_cont)
  rw [hz_bc.1, hz_bc.2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hz₁_sq_lt : ∫ y in (0 : ℝ)..L, z₁ y ^ 2 < (σ₁ / 2) ^ 2 * r := by
    have hsq_eq : ∫ y in (0 : ℝ)..L, z₁ y ^ 2 = -∫ y in (0 : ℝ)..L, z y * z₂ y := by
      have : ∫ y in (0 : ℝ)..L, z₁ y * z₁ y = ∫ y in (0 : ℝ)..L, z₁ y ^ 2 :=
        integral_congr fun y _ ↦ (sq (z₁ y)).symm
      linarith
    have habs_int : |∫ y in (0 : ℝ)..L, z y * z₂ y| ≤ 2 * B * ∫ y in (0 : ℝ)..L, |z y| := by
      refine (abs_integral_le_integral_abs hL.le).trans <|
        (integral_mono_ae_restrict hL.le (ii_Icc hL.le (hz_cont.mul hz₂_cont)).abs
          (ii_Icc hL.le (continuousOn_const.mul hz_cont.abs)) ?_).trans_eq
            (intervalIntegral.integral_const_mul _ _)
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_ne 0),
        ae_restrict_of_ae (ae_ne L)] with y hy hy0 hyL
      dsimp only [Pi.mul_apply]; rw [abs_mul, mul_comm (2 * B)]
      exact mul_le_mul_of_nonneg_left
        (hz₂_bd y ⟨lt_of_le_of_ne hy.1 hy0.symm, lt_of_le_of_ne hy.2 hyL⟩) (abs_nonneg _)
    have hz₁_sq_le : ∫ y in (0 : ℝ)..L, z₁ y ^ 2 ≤
        2 * B * Real.sqrt L * Real.sqrt (∫ y in (0 : ℝ)..L, z y ^ 2) := by
      rw [hsq_eq]
      exact (((neg_le_abs _).trans habs_int).trans (mul_le_mul_of_nonneg_left
        (integral_abs_le_sqrt_mul_sqrt_sq hL hz_cont) (by positivity))).trans_eq (by ring)
    have hmul : (2 * B * Real.sqrt L + 1) * σ₀ ≤ (σ₁ / 2) ^ 2 * r :=
      (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    have hσ₀_pos : 0 < σ₀ := lt_min (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hL2.le (show 0 ≤ 2 * B * Real.sqrt L by positivity)]
  have hz₁_lip : ∀ p ∈ Icc 0 L, ∀ q ∈ Icc 0 L, |z₁ p - z₁ q| ≤ 2 * B * |p - q| := by
    intro p hp q hq
    wlog hpq : p ≤ q generalizing p q
    · rw [abs_sub_comm (z₁ p), abs_sub_comm p]; exact this q hq p hp (le_of_not_ge hpq)
    have hsub : Icc p q ⊆ Icc 0 L := Icc_subset_Icc hp.1 hq.2
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hpq (hz₁_cont.mono hsub) (fun y hy ↦ by
      have hy' : y ∈ Ioo 0 L := ⟨lt_of_le_of_lt hp.1 hy.1, lt_of_lt_of_le hy.2 hq.2⟩
      rw [(hzd2 y hy').2]; exact (hzd2 y hy').1) (ii_Icc hpq (hz₂_cont.mono hsub))
    rw [abs_sub_comm (z₁ p), ← hftc, abs_sub_comm p, abs_of_nonneg (sub_nonneg.mpr hpq)]
    refine (abs_integral_le_integral_abs hpq).trans <|
      (integral_mono_ae_restrict hpq (ii_Icc hpq (hz₂_cont.mono hsub)).abs
        (intervalIntegrable_const (c := 2 * B)) ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_ne p),
      ae_restrict_of_ae (ae_ne q)] with y hy hyp hyq
    exact hz₂_bd y ⟨lt_of_le_of_lt hp.1 (lt_of_le_of_ne hy.1 hyp.symm),
      lt_of_lt_of_le (lt_of_le_of_ne hy.2 hyq) hq.2⟩
  have hz₁_lt_σ₁ : ∀ y ∈ Icc 0 L, |z₁ y| < σ₁ := fun y hy ↦ by
    by_contra hge; push Not at hge
    let a : ℝ := if y + r ≤ L then y else L - r; let b : ℝ := a + r
    have hab : a ≤ b := by dsimp only [b]; linarith
    have ha0 : 0 ≤ a := by
      dsimp only [a]; split_ifs
      · exact hy.1
      · linarith [min_le_left L (σ₁ / (4 * B + 1))]
    have hbL : b ≤ L := by dsimp only [b, a]; split_ifs with h <;> [exact h; linarith]
    have hy_in : y ∈ Icc a b := by
      dsimp only [b, a]; split_ifs with h
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, by linarith [hy.2]⟩
    have hlow : ∀ t ∈ Icc a b, (σ₁ / 2) ^ 2 ≤ z₁ t ^ 2 := fun t ht ↦ by
      have hdist : |t - y| ≤ r :=
        abs_le.mpr ⟨by linarith [ht.1, hy_in.2], by linarith [ht.2, hy_in.1]⟩
      have hdiff : |z₁ t - z₁ y| ≤ σ₁ / 2 :=
        ((hz₁_lip t ⟨ha0.trans ht.1, ht.2.trans hbL⟩ y hy).trans (mul_le_mul_of_nonneg_left
          (hdist.trans (min_le_right _ _)) (by positivity))).trans
            (by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith)
      have habs : σ₁ / 2 ≤ |z₁ t| := by
        have := abs_add_le (z₁ t) (z₁ y - z₁ t); rw [add_sub_cancel, abs_sub_comm] at this; linarith
      simpa [sq_abs] using pow_le_pow_left₀ (by positivity) habs 2
    have hi_full : IntervalIntegrable (fun t ↦ z₁ t ^ 2) volume 0 L :=
      ii_Icc hL.le (hz₁_cont.pow 2)
    have hi1 := hi_full.mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le hL.le]; exact Icc_subset_Icc_right (hab.trans hbL))
    have hi2 := hi_full.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hL.le]; exact Icc_subset_Icc ha0 hbL)
    have hi3 := hi_full.mono_set (by
      rw [uIcc_of_le hbL, uIcc_of_le hL.le]; exact Icc_subset_Icc_left (ha0.trans hab))
    have hsplit : (∫ t in (0 : ℝ)..a, z₁ t ^ 2) + (∫ t in a..b, z₁ t ^ 2) +
        (∫ t in b..L, z₁ t ^ 2) = ∫ t in (0 : ℝ)..L, z₁ t ^ 2 := by
      rw [integral_add_adjacent_intervals hi1 hi2,
        integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    have hsub_ge : (σ₁ / 2) ^ 2 * r ≤ ∫ t in a..b, z₁ t ^ 2 := by
      have hm := integral_mono_on hab intervalIntegrable_const hi2 hlow
      rwa [intervalIntegral.integral_const, smul_eq_mul, show b - a = r by dsimp [b]; ring,
        mul_comm] at hm
    have := integral_nonneg (μ := volume) ha0 fun t _ ↦ sq_nonneg (z₁ t)
    have := integral_nonneg (μ := volume) hbL fun t _ ↦ sq_nonneg (z₁ t); linarith
  obtain ⟨x₁, hx₁, hx₁_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hz_cont.abs
  have hzx₁_lt : |z x₁| < σ / 2 := by
    have hlow : L * |z x₁| ^ 2 ≤ ∫ y in (0 : ℝ)..L, z y ^ 2 := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using integral_mono_on (μ := volume)
        hL.le intervalIntegrable_const (ii_Icc hL.le (hz_cont.pow 2)) fun y hy ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx₁_min hy) 2
    have hsq_lt : ∫ y in (0 : ℝ)..L, z y ^ 2 < σ₀ ^ 2 := by
      have h1 := pow_lt_pow_left₀ hL2 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)] at h1
    have hsq_le : σ₀ ^ 2 ≤ L * (σ / 2) ^ 2 :=
      (pow_le_pow_left₀ (lt_min (by positivity) (by positivity)).le (min_le_left _ _) 2).trans_eq
        (by rw [show (σ * Real.sqrt L / 2) ^ 2 = (Real.sqrt L) ^ 2 * (σ / 2) ^ 2 by ring,
          Real.sq_sqrt hL.le])
    have : |z x₁| ^ 2 < (σ / 2) ^ 2 := by nlinarith
    nlinarith [abs_nonneg (z x₁)]
  have hdiff_le : |z x - z x₁| ≤ σ / 2 := by
    have hsub : Icc (min x₁ x) (max x₁ x) ⊆ Icc 0 L :=
      Icc_subset_Icc (le_min hx₁.1 hx.1) (max_le hx₁.2 hx.2)
    have hz₁_int := ii_Icc (min_le_max (a := x₁) (b := x)) (hz₁_cont.mono hsub)
    have hftc := integral_eq_sub_of_hasDerivAt_of_le (min_le_max (a := x₁) (b := x))
      (hz_cont.mono hsub) (fun y hy ↦ (hzd1 y ⟨lt_of_le_of_lt (le_min hx₁.1 hx.1) hy.1,
        lt_of_lt_of_le hy.2 (max_le hx₁.2 hx.2)⟩).1) hz₁_int
    have habs_eq : |z x - z x₁| = |∫ y in min x₁ x..max x₁ x, z₁ y| := by
      rw [hftc]; rcases le_total x₁ x with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm]
    rw [habs_eq]
    exact ((abs_integral_le_integral_abs min_le_max).trans <|
      (integral_mono_on min_le_max hz₁_int.abs intervalIntegrable_const fun y hy ↦
        (hz₁_lt_σ₁ y (hsub hy)).le.trans (min_le_right _ _)).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul])).trans <|
      (mul_le_mul_of_nonneg_right
        (show max x₁ x - min x₁ x ≤ L by linarith [le_min hx₁.1 hx.1, max_le hx₁.2 hx.2])
        (by positivity)).trans_eq (by field_simp [hL.ne'])
  exact ⟨lt_of_le_of_lt (by simpa using abs_add_le (z x₁) (z x - z x₁)) (by linarith),
    by rw [← hz₁_eq x hx]; exact (hz₁_lt_σ₁ x hx).trans_le (min_le_left _ _)⟩

end L2ToC1Interpolation

/-! ### Section 4: Precompactness and `ω`-Limit Steady State -/

section OmegaLimit

private lemma exists_subseq_tendsto_of_bdd_lipschitz {L C K : ℝ} (hL : 0 < L)
    {U : ℕ → ℝ → ℝ} (hcont : ∀ k, ContinuousOn (U k) (Icc 0 L))
    (hbdd : ∀ k, ∀ x ∈ Icc 0 L, |U k x| ≤ C)
    (hlip : ∀ k, ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |U k x - U k y| ≤ K * |x - y|) :
    ∃ (w₀ : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn w₀ (Icc 0 L) ∧
      ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ k, ∀ x ∈ Icc 0 L, |U (φ k) x - w₀ x| ≤ d k := by
  let F : ℕ → (Icc 0 L →ᵇ ℝ) := fun k ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ U k x.val, (hcont k).comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
    (2 * C) fun x y ↦ by
      change |U k x.val - U k y.val| ≤ 2 * C
      exact (abs_sub _ _).trans (by linarith [hbdd k x.val x.property, hbdd k y.val y.property])
  have hF_apply : ∀ k (x : Icc 0 L), F k x = U k x.val := fun _ _ ↦ rfl
  have hcomp : IsCompact (closure (Set.range F)) := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℝ) C) (isCompact_closedBall 0 C) (Set.range F)
    (by rintro _ x ⟨k, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hF_apply]
        exact hbdd k x.val x.property)
    (Metric.equicontinuous_of_continuity_modulus (fun t ↦ K * t)
      (by simpa only [mul_zero] using (continuous_const_mul K).tendsto 0) _
      fun x y ⟨_, ⟨k, rfl⟩⟩ ↦ by
        simpa only [Real.dist_eq, Subtype.dist_eq, hF_apply] using hlip k x.val x.property y.val
            y.property)
  obtain ⟨wb, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  refine ⟨Set.IccExtend hL.le wb, φ, hφ, (wb.continuous.comp continuous_projIcc).continuousOn,
    fun k ↦ dist (F (φ k)) wb, tendsto_iff_dist_tendsto_zero.mp hlim, fun k x hx ↦ ?_⟩
  simpa only [Real.dist_eq, hF_apply, Set.IccExtend_of_mem hL.le wb hx] using
    BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := wb) ⟨x, hx⟩

private lemma lipschitz_and_deriv_bound_of_c2_neumann {L K₂ : ℝ} (hL : 0 < L) (hK₂ : 0 ≤ K₂)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Icc 0 L))
    (hv0 : HasDerivWithinAt v 0 (Ici 0) 0) (hvL : HasDerivWithinAt v 0 (Iic L) L)
    (hc2 : ∀ x ∈ Icc 0 L, |deriv (deriv v) x| ≤ K₂) :
    (∀ x ∈ Icc 0 L, |derivWithin v (Icc 0 L) x| ≤ K₂ * L) ∧
      (∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |v x - v y| ≤ (K₂ * L) * |x - y|) := by
  obtain ⟨hv_cont, hv'_cont, hv''_cont, hvd1, hvd2⟩ := contDiffOn_two_deriv_props hL hv
  have hv'0 := (derivWithin_eq_zero_of_neumann hL hv0 hvL).1
  have hv'_bd : ∀ x ∈ Icc 0 L, |derivWithin v (Icc 0 L) x| ≤ K₂ * L := fun x hx ↦ by
    have hhi := ii_Icc hx.1 (hv''_cont.mono (Icc_subset_Icc_right hx.2))
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hv'_cont.mono (Icc_subset_Icc_right hx.2)) (fun y hy ↦ by
        have hy' : y ∈ Ioo 0 L := ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩
        rw [(hvd2 y hy').2]; exact (hvd2 y hy').1) hhi
    rw [hv'0, sub_zero] at hftc; rw [← hftc]
    have h1 : ∫ y in (0 : ℝ)..x, |derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) y| ≤ K₂ * x := by
      refine (integral_mono_ae_restrict hx.1 hhi.abs (intervalIntegrable_const (c := K₂))
        ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm])
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_ne 0),
        ae_restrict_of_ae (ae_ne x)] with y hy hy0 hyx
      have hy' : y ∈ Ioo 0 L :=
        ⟨lt_of_le_of_ne hy.1 hy0.symm, lt_of_lt_of_le (lt_of_le_of_ne hy.2 hyx) hx.2⟩
      rw [(hvd2 y hy').2]; exact hc2 y (Ioo_subset_Icc_self hy')
    exact ((abs_integral_le_integral_abs hx.1).trans h1).trans (mul_le_mul_of_nonneg_left hx.2 hK₂)
  refine ⟨hv'_bd, fun x hx y hy ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (v x), abs_sub_comm x]; exact this y hy x hx (le_of_not_ge hxy)
  have hsub : Icc x y ⊆ Icc 0 L := Icc_subset_Icc hx.1 hy.2
  have hi := ii_Icc hxy (hv'_cont.mono hsub)
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hxy (hv_cont.mono hsub)
    (fun z hz ↦ (hvd1 z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩).1) hi
  rw [abs_sub_comm (v x), ← hftc, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact (abs_integral_le_integral_abs hxy).trans <|
    (integral_mono_on hxy hi.abs intervalIntegrable_const fun z hz ↦ hv'_bd z (hsub hz)).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])

private lemma omegaLimit_eq_resolvent {L d₁ m M C_u M_f : ℝ} (hL : 0 < L) (hd₁ : 0 < d₁)
    {f w₀ : ℝ → ℝ} {V : ℕ → ℝ → ℝ} (hf_Icc : ContinuousOn f (Icc m M))
    (hf_bd : ∀ s ∈ Icc m M, |f s| ≤ M_f) (hCu : ∀ s ∈ Icc m M, |s| ≤ C_u)
    (hV_reg : ∀ k, ContDiffOn ℝ 2 (V k) (Icc 0 L))
    (hV_bds : ∀ k, ∀ x ∈ Icc 0 L, m ≤ V k x ∧ V k x ≤ M)
    (hV_bc : ∀ k, HasDerivWithinAt (V k) 0 (Ici 0) 0 ∧ HasDerivWithinAt (V k) 0 (Iic L) L)
    (hw₀_cont : ContinuousOn w₀ (Icc 0 L)) (hw₀_bds : ∀ x ∈ Icc 0 L, m ≤ w₀ x ∧ w₀ x ≤ M)
    (hV_pt : ∀ x ∈ Icc 0 L, Tendsto (fun k ↦ V k x) atTop (𝓝 (w₀ x)))
    (hR_lim : Tendsto (fun k ↦ ∫ x in (0 : ℝ)..L, (d₁ * deriv (deriv (V k)) x + f (V k x)) ^ 2)
      atTop (𝓝 0)) :
    ∀ x ∈ Icc 0 L, w₀ x = intervalNeumannResolvent L (fun y ↦ w₀ y + d₁⁻¹ * f (w₀ y)) x := by
  let g_lim : ℝ → ℝ := fun y ↦ w₀ y + d₁⁻¹ * f (w₀ y)
  have hg_lim : ContinuousOn g_lim (Icc 0 L) :=
    hw₀_cont.add (continuousOn_const.mul (hf_Icc.comp hw₀_cont hw₀_bds))
  intro x hx
  have hKc : ContinuousOn (intervalNeumannKernel L x) (Icc 0 L) :=
    (continuous_intervalNeumannKernel_right L x).continuousOn
  obtain ⟨yK, _, hyK⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hKc
  set M_K : ℝ := intervalNeumannKernel L x yK
  have hK_bd : ∀ y ∈ Icc 0 L, |intervalNeumannKernel L x y| ≤ M_K := fun y hy ↦ by
    rw [abs_of_nonneg (intervalNeumannKernel_nonneg hL.le x y)]; exact hyK hy
  have hMK_nn : 0 ≤ M_K := intervalNeumannKernel_nonneg hL.le x yK
  have hintK : ∀ {q : ℝ → ℝ}, ContinuousOn q (Icc 0 L) →
      IntervalIntegrable (fun s ↦ intervalNeumannKernel L x s * q s) volume 0 L :=
    fun hq ↦ ii_Icc hL.le (hKc.mul hq)
  let I₁ : ℕ → ℝ := fun k ↦ ∫ y in (0 : ℝ)..L, intervalNeumannKernel L x y *
    ((V k y - w₀ y) + d₁⁻¹ * (f (V k y) - f (w₀ y)))
  let I₂ : ℕ → ℝ := fun k ↦ ∫ y in (0 : ℝ)..L, intervalNeumannKernel L x y *
    (d₁⁻¹ * (d₁ * derivWithin (derivWithin (V k) (Icc 0 L)) (Icc 0 L) y + f (V k y)))
  have hdiff_eq : ∀ k, V k x - intervalNeumannResolvent L g_lim x = I₁ k - I₂ k := fun k ↦ by
    obtain ⟨hv_cont, _, hv''_cont, hvd1, hvd2⟩ := contDiffOn_two_deriv_props hL (hV_reg k)
    let v'' : ℝ → ℝ := derivWithin (derivWithin (V k) (Icc 0 L)) (Icc 0 L)
    let g_k : ℝ → ℝ := fun y ↦ V k y - v'' y
    have hrep : V k x = intervalNeumannResolvent L g_k x :=
      eq_intervalNeumannResolvent_of_ode hL (hv_cont.sub hv''_cont) hv_cont
        (fun y hy ↦ (hvd1 y hy).1.differentiableAt)
        (fun y hy ↦ ((hvd2 y hy).1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦
            (hvd1 z hz).2.symm)).differentiableAt)
        (fun y hy ↦ by
          change -deriv (deriv (V k)) y + V k y = V k y - v'' y
          dsimp only [v'']; rw [(hvd2 y hy).2]; ring) (hV_bc k).1 (hV_bc k).2 x hx
    rw [hrep, intervalNeumannResolvent_def, intervalNeumannResolvent_def]
    have hfV : ContinuousOn (fun y ↦ f (V k y)) (Icc 0 L) := hf_Icc.comp hv_cont (hV_bds k)
    have hfw : ContinuousOn (fun y ↦ f (w₀ y)) (Icc 0 L) := hf_Icc.comp hw₀_cont hw₀_bds
    rw [← integral_sub (hintK (q := g_k) (hv_cont.sub hv''_cont)) (hintK (q := g_lim) hg_lim),
      ← integral_sub
        (hintK (q := fun y ↦ (V k y - w₀ y) + d₁⁻¹ * (f (V k y) - f (w₀ y)))
          ((hv_cont.sub hw₀_cont).add (continuousOn_const.mul (hfV.sub hfw))))
        (hintK (q := fun y ↦ d₁⁻¹ * (d₁ * v'' y + f (V k y)))
          (continuousOn_const.mul ((continuousOn_const.mul hv''_cont).add hfV)))]
    exact integral_congr fun y _ ↦ by dsimp only [g_k, g_lim, v'']; field_simp [hd₁.ne']; ring
  have hI₁_lim : Tendsto I₁ atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in Ioc (0 : ℝ) L, (0 : ℝ) by simp]
    simp_rw [I₁, integral_of_le hL.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_K * (2 * C_u + d₁⁻¹ * (2 * M_f)))
      (fun k ↦ ((hKc.mul (((hV_reg k).continuousOn.sub hw₀_cont).add (continuousOn_const.mul
        ((hf_Icc.comp (hV_reg k).continuousOn (hV_bds k)).sub
          (hf_Icc.comp hw₀_cont hw₀_bds))))).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (integrable_const _) (fun k ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hyc := Ioc_subset_Icc_self hy; rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hK_bd y hyc) ((abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (by linarith [hCu _ (hV_bds k y hyc), hCu _ (hw₀_bds y hyc)])) ?_))
          (abs_nonneg _) hMK_nn
        rw [abs_mul, abs_of_pos (inv_pos.mpr hd₁)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (by linarith [hf_bd _ (hV_bds k y hyc), hf_bd _ (hw₀_bds y hyc)]))
          (inv_nonneg.mpr hd₁.le))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hyc := Ioc_subset_Icc_self hy
        have h1 := (hV_pt y hyc).sub (tendsto_const_nhds (x := w₀ y))
        have h2 := ((hf_Icc (w₀ y) (hw₀_bds y hyc)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hV_pt y hyc)
            (Filter.Eventually.of_forall fun k ↦ hV_bds k y hyc))).sub
          (tendsto_const_nhds (x := f (w₀ y)))
        simpa only [Function.comp_def, sub_self, mul_zero, add_zero] using
          ((h1.add (h2.const_mul d₁⁻¹)).const_mul (intervalNeumannKernel L x y)))
  have hI₂_lim : Tendsto I₂ atTop (𝓝 0) := by
    have hbd : ∀ k, |I₂ k| ≤ d₁⁻¹ * M_K * Real.sqrt L *
        Real.sqrt (∫ y in (0 : ℝ)..L, (d₁ * deriv (deriv (V k)) y + f (V k y)) ^ 2) := fun k ↦ by
      obtain ⟨hv_cont, _, hv''_cont, _, hvd2⟩ := contDiffOn_two_deriv_props hL (hV_reg k)
      let Ak : ℝ → ℝ := fun y ↦
        d₁ * derivWithin (derivWithin (V k) (Icc 0 L)) (Icc 0 L) y + f (V k y)
      have hAk_c : ContinuousOn Ak (Icc 0 L) :=
        (continuousOn_const.mul hv''_cont).add (hf_Icc.comp hv_cont (hV_bds k))
      have hAk_sq : ∫ y in (0 : ℝ)..L, Ak y ^ 2 =
          ∫ y in (0 : ℝ)..L, (d₁ * deriv (deriv (V k)) y + f (V k y)) ^ 2 := by
        refine integral_congr_ae ?_; filter_upwards [ae_ne L] with y hyL hy
        rw [uIoc_of_le hL.le] at hy; dsimp only [Ak]
        rw [(hvd2 y ⟨hy.1, lt_of_le_of_ne hy.2 hyL⟩).2]
      have habs_le := integral_abs_le_sqrt_mul_sqrt_sq hL hAk_c; rw [hAk_sq] at habs_le
      have hstep : |I₂ k| ≤ d₁⁻¹ * M_K * ∫ y in (0 : ℝ)..L, |Ak y| :=
        (abs_integral_le_integral_abs hL.le).trans <|
          (integral_mono_on hL.le
            (hintK (q := fun y ↦ d₁⁻¹ * Ak y) (continuousOn_const.mul hAk_c)).abs
            (show IntervalIntegrable (fun y ↦ d₁⁻¹ * M_K * |Ak y|) volume 0 L from
              ii_Icc hL.le (continuousOn_const.mul hAk_c.abs)) fun y hy ↦ by
              rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd₁)]
              have := mul_le_mul_of_nonneg_right (hK_bd y hy)
                (mul_nonneg (inv_nonneg.mpr hd₁.le) (abs_nonneg (Ak y)))
              linarith).trans_eq (intervalIntegral.integral_const_mul _ _)
      exact (hstep.trans (mul_le_mul_of_nonneg_left habs_le (by positivity))).trans_eq (by ring)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using (((Real.continuous_sqrt.tendsto 0).comp hR_lim).const_mul
        (d₁⁻¹ * M_K * Real.sqrt L)))
      (fun _ ↦ norm_nonneg _) fun k ↦ by rw [Real.norm_eq_abs]; exact hbd k
  have h1 : Tendsto (fun k ↦ I₁ k - I₂ k + intervalNeumannResolvent L g_lim x) atTop
      (𝓝 (intervalNeumannResolvent L g_lim x)) := by
    simpa using (hI₁_lim.sub hI₂_lim).add
      (tendsto_const_nhds (x := intervalNeumannResolvent L g_lim x))
  exact tendsto_nhds_unique (hV_pt x hx) (h1.congr fun k ↦ by linarith [hdiff_eq k])

private lemma omegaLimit_energy_eq {L d₁ m M δ K₂ M_f M_F E_inf : ℝ} (hL : 0 < L) (hd₁ : 0 < d₁)
    (hK₂ : 0 ≤ K₂) {f F w : ℝ → ℝ} {V : ℕ → ℝ → ℝ}
    (hIcc_sub : Icc m M ⊆ Ioo (m - δ) (M + δ))
    (hF_deriv : ∀ s ∈ Ioo (m - δ) (M + δ), HasDerivAt F (f s) s)
    (hf_bd : ∀ s ∈ Icc m M, |f s| ≤ M_f) (hF_bd : ∀ s ∈ Icc m M, |F s| ≤ M_F)
    (hV_reg : ∀ k, ContDiffOn ℝ 2 (V k) (Icc 0 L))
    (hV_bds : ∀ k, ∀ x ∈ Icc 0 L, m ≤ V k x ∧ V k x ≤ M)
    (hV_bc : ∀ k, HasDerivWithinAt (V k) 0 (Ici 0) 0 ∧ HasDerivWithinAt (V k) 0 (Iic L) L)
    (hV_c2 : ∀ k, ∀ x ∈ Icc 0 L, |deriv (deriv (V k)) x| ≤ K₂)
    (hw_reg : ContDiffOn ℝ 2 w (Icc 0 L)) (hw_bds : ∀ x ∈ Icc 0 L, m ≤ w x ∧ w x ≤ M)
    (hw_ode : ∀ x ∈ Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0)
    (hw_bc : HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L)
    (hV_pt : ∀ x ∈ Icc 0 L, Tendsto (fun k ↦ V k x) atTop (𝓝 (w x)))
    (hL2_lim : Tendsto (fun k ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (V k x - w x) ^ 2)) atTop (𝓝 0))
    (hE_lim : Tendsto (fun k ↦ neumannEnergy L d₁ F (V k)) atTop (𝓝 E_inf)) :
    neumannEnergy L d₁ F w = E_inf := by
  have hF_Icc : ContinuousOn F (Icc m M) := fun s hs ↦
    (hF_deriv s (hIcc_sub hs)).continuousAt.continuousWithinAt
  set B : ℝ := max K₂ (d₁⁻¹ * M_f)
  have hw_c2 : ∀ x ∈ Ioo 0 L, |deriv (deriv w) x| ≤ B := fun x hx ↦ by
    have h1 : deriv (deriv w) x = -(d₁⁻¹ * f (w x)) := by
      have := hw_ode x hx; field_simp [hd₁.ne']; linarith
    rw [h1, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hd₁)]
    exact (mul_le_mul_of_nonneg_left (hf_bd _ (hw_bds x (Ioo_subset_Icc_self hx)))
      (inv_nonneg.mpr hd₁.le)).trans (le_max_right _ _)
  have hderiv_pt : ∀ x ∈ Icc 0 L,
      Tendsto (fun k ↦ derivWithin (V k) (Icc 0 L) x) atTop (𝓝 (derivWithin w (Icc 0 L) x)) :=
    fun x hx ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨σ₀, hσ₀, hinterp⟩ :=
        neumann_l2_to_c1_interpolation hL (le_trans hK₂ (le_max_left _ _)) hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL2_lim) σ₀ hσ₀
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt : Real.sqrt (∫ y in (0 : ℝ)..L, (V k y - w y) ^ 2) < σ₀ := by
        have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
      rw [Real.dist_eq]
      exact (hinterp (hV_reg k) hw_reg (hV_bc k).1 (hV_bc k).2 hw_bc.1 hw_bc.2
        (fun y hy ↦ ⟨(hV_c2 k y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _), hw_c2 y hy⟩)
        hlt x hx).2
  refine tendsto_nhds_unique ?_ hE_lim
  simp_rw [neumannEnergy_def, integral_of_le hL.le]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ d₁ / 2 * (K₂ * L) ^ 2 + M_F)
    (fun k ↦ (((continuousOn_const.mul ((contDiffOn_two_deriv_props hL (hV_reg k)).2.1.pow 2)).sub
      (hF_Icc.comp (hV_reg k).continuousOn (hV_bds k))).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) (integrable_const _)
    (fun k ↦ by
      have hv'_bd := (lipschitz_and_deriv_bound_of_c2_neumann hL hK₂ (hV_reg k)
        (hV_bc k).1 (hV_bc k).2 (hV_c2 k)).1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hyc := Ioc_subset_Icc_self hy; rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ (hF_bd _ (hV_bds k y hyc)))
      rw [abs_mul, abs_of_pos (by positivity : 0 < d₁ / 2), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv'_bd y hyc) 2)
        (by positivity))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hyc := Ioc_subset_Icc_self hy
      exact (((hderiv_pt y hyc).pow 2).const_mul (d₁ / 2)).sub
        ((hF_deriv (w y) (hIcc_sub (hw_bds y hyc))).continuousAt.tendsto.comp (hV_pt y hyc)))

/-- **Existence of a `C²([0, L])` Neumann `ω`-limit steady state.**
Under the hypotheses of `neumannEnergy_dissipation_and_arcLength` with limiting energy `E_inf`,
there exist a `C²([0, L])` steady state `w` solving `d₁ w'' + f(w) = 0` on `(0, L)` with
homogeneous Neumann boundary conditions `w'(0⁺) = w'(L⁻) = 0`, range in `[m, M]`, and
`neumannEnergy L d₁ F w = E_inf`, together with a sequence `t k → +∞` (`t k ≥ T₀ + 1`) such that
`‖u(·, t k) - w‖_{L²(0, L)} → 0`. -/
theorem exists_omegaLimit_neumann_steadyState
    {L d₁ T₀ m M δ C_g μ K₂ : ℝ} {f F : ℝ → ℝ} {g u : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hT₀ : 0 ≤ T₀) (hmM : m ≤ M) (hδ : 0 < δ)
    (hC_g : 0 ≤ C_g) (hμ : 0 < μ) (hK₂ : 0 ≤ K₂)
    (hf_cont : ContinuousOn f (Set.Ioo (m - δ) (M + δ)))
    (hF_deriv : ∀ s ∈ Set.Ioo (m - δ) (M + δ), HasDerivAt F (f s) s)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 L ×ˢ Set.Ici T₀))
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc 0 L ×ˢ Set.Ici T₀))
    (hu_bds : ∀ t ≥ T₀, ∀ x ∈ Set.Icc 0 L, m ≤ u x t ∧ u x t ≤ M)
    (hu_reg : ∀ t > T₀, ContDiffOn ℝ 2 (fun y ↦ u y t) (Set.Icc 0 L))
    (hu_pde : ∀ t > T₀, ∀ x ∈ Set.Ioo 0 L, DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = f (u x t) + g x t)
    (hu_bc : ∀ t > T₀, HasDerivWithinAt (fun y ↦ u y t) 0 (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Set.Iic L) L)
    (hu_c2 : ∀ t ≥ T₀ + 1, ∀ x ∈ Set.Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ K₂)
    (hg_decay : ∀ t ≥ T₀, ∀ x ∈ Set.Icc 0 L, |g x t| ≤ C_g * Real.exp (-μ * t))
    {E_inf : ℝ}
    (hE_lim : Filter.Tendsto (fun t ↦ neumannEnergy L d₁ F (fun y ↦ u y t))
      Filter.atTop (nhds E_inf)) :
    ∃ (w : ℝ → ℝ) (t : ℕ → ℝ),
      ContDiffOn ℝ 2 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, m ≤ w x ∧ w x ≤ M) ∧
      (∀ x ∈ Set.Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0) ∧
      (HasDerivWithinAt w 0 (Set.Ici 0) 0 ∧ HasDerivWithinAt w 0 (Set.Iic L) L) ∧
      neumannEnergy L d₁ F w = E_inf ∧ (∀ k, T₀ + 1 ≤ t k) ∧
      Filter.Tendsto t Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (u x (t k) - w x) ^ 2))
        Filter.atTop (nhds 0) := by
  obtain ⟨_, hInt_RGV, _, _, _, _, hH_lim, _, hH_step⟩ :=
    neumannEnergy_dissipation_and_arcLength hL hd₁ hT₀ hmM hδ hC_g hμ hK₂ hf_cont hF_deriv
      hu_cont hg_cont hu_bds hu_reg hu_pde hu_bc hu_c2 hg_decay
  let T₁ : ℝ := T₀ + 1
  let R : ℝ → ℝ := fun t ↦
    ∫ x in (0 : ℝ)..L, (d₁ * deriv (deriv (fun y ↦ u y t)) x + f (u x t)) ^ 2
  let H : ℝ → ℝ := fun t ↦ neumannEnergy L d₁ F (fun y ↦ u y t) +
    (L * C_g ^ 2 / (4 * μ)) * Real.exp (-2 * μ * t)
  have hIcc_sub : Icc m M ⊆ Ioo (m - δ) (M + δ) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf_Icc : ContinuousOn f (Icc m M) := hf_cont.mono hIcc_sub
  have hF_Icc : ContinuousOn F (Icc m M) := fun s hs ↦
    (hF_deriv s (hIcc_sub hs)).continuousAt.continuousWithinAt
  obtain ⟨sf, _, hsf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmM) hf_Icc.abs
  obtain ⟨sF, _, hsF_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmM) hF_Icc.abs
  have hEx_s : ∀ k : ℕ, ∃ s ∈ Icc (T₁ + k) (T₁ + k + 1),
      R s ≤ 2 * (H (T₁ + k) - H (T₁ + k + 1)) + 1 / ((k : ℝ) + 1) := fun k ↦ by
    by_contra h; push Not at h
    have hk : T₁ ≤ T₁ + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := hH_step (T₁ + k) (T₁ + k + 1) hk (by linarith)
    have h2 := integral_mono_on (by linarith : T₁ + k ≤ T₁ + k + 1) intervalIntegrable_const
      (hInt_RGV (T₁ + k) (T₁ + k + 1) hk (by linarith)).1 fun s hs ↦ (h s hs).le
    rw [intervalIntegral.integral_const, smul_eq_mul, show T₁ + k + 1 - (T₁ + k) = 1 by ring,
      one_mul] at h2
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose s hs_mem hR_s using hEx_s
  have hR_s_lim : Tendsto (fun k ↦ R (s k)) atTop (𝓝 0) := by
    have htop1 : Tendsto (fun k : ℕ ↦ T₁ + (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h1 := (((hH_lim.comp htop1).sub
      (hH_lim.comp (tendsto_atTop_add_const_right _ (1 : ℝ) htop1))).const_mul 2).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, sub_self, mul_zero, zero_add] using h1)
      (fun k ↦ integral_nonneg hL.le fun _ _ ↦ sq_nonneg _) hR_s
  have hs_ge : ∀ k, T₁ ≤ s k := fun k ↦ by linarith [(hs_mem k).1, Nat.cast_nonneg (α := ℝ) k]
  have hCu : ∀ z ∈ Icc m M, |z| ≤ max |m| |M| := fun z hz ↦ abs_le.mpr
    ⟨by linarith [hz.1, neg_abs_le m, le_max_left |m| |M|],
     by linarith [hz.2, le_abs_self M, le_max_right |m| |M|]⟩
  obtain ⟨w₀, φ, hφ, hw₀_cont, d, hd_lim, hd_bd⟩ := exists_subseq_tendsto_of_bdd_lipschitz hL
    (U := fun k x ↦ u x (s k)) (fun k ↦ (hu_reg (s k) (by linarith [hs_ge k])).continuousOn)
    (fun k x hx ↦ hCu _ (hu_bds (s k) (by linarith [hs_ge k]) x hx))
    (fun k ↦ (lipschitz_and_deriv_bound_of_c2_neumann hL hK₂ (hu_reg (s k) (by linarith [hs_ge k]))
      (hu_bc (s k) (by linarith [hs_ge k])).1 (hu_bc (s k) (by linarith [hs_ge k])).2
      (hu_c2 (s k) (hs_ge k))).2)
  let t : ℕ → ℝ := fun k ↦ s (φ k); have ht_ge : ∀ k, T₁ ≤ t k := fun k ↦ hs_ge (φ k)
  have ht_top : Tendsto t atTop atTop := tendsto_atTop_mono (fun k ↦ (hs_mem (φ k)).1)
    (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have hu_pt : ∀ x ∈ Icc 0 L, Tendsto (fun k ↦ u x (t k)) atTop (𝓝 (w₀ x)) := fun x hx ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hd_lim (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [Real.norm_eq_abs]; exact hd_bd k x hx
  have hw₀_bds : ∀ x ∈ Icc 0 L, m ≤ w₀ x ∧ w₀ x ≤ M := fun x hx ↦
    ⟨ge_of_tendsto (hu_pt x hx) (Filter.Eventually.of_forall fun k ↦
        (hu_bds (t k) (by linarith [ht_ge k]) x hx).1),
     le_of_tendsto (hu_pt x hx) (Filter.Eventually.of_forall fun k ↦
        (hu_bds (t k) (by linarith [ht_ge k]) x hx).2)⟩
  let g_lim : ℝ → ℝ := fun y ↦ w₀ y + d₁⁻¹ * f (w₀ y)
  let w : ℝ → ℝ := intervalNeumannResolvent L g_lim
  have hg_lim : ContinuousOn g_lim (Icc 0 L) :=
    hw₀_cont.add (continuousOn_const.mul (hf_Icc.comp hw₀_cont hw₀_bds))
  have hw_eq : ∀ x ∈ Icc 0 L, w₀ x = w x := omegaLimit_eq_resolvent hL hd₁ hf_Icc
    (fun z hz ↦ hsf_max hz) hCu (fun k ↦ hu_reg (t k) (by linarith [ht_ge k]))
    (fun k ↦ hu_bds (t k) (by linarith [ht_ge k])) (fun k ↦ hu_bc (t k) (by linarith [ht_ge k]))
    hw₀_cont hw₀_bds hu_pt (hR_s_lim.comp hφ.tendsto_atTop)
  have hw_reg : ContDiffOn ℝ 2 w (Icc 0 L) := contDiffOn_intervalNeumannResolvent hL hg_lim
  have hw_bds : ∀ x ∈ Icc 0 L, m ≤ w x ∧ w x ≤ M := fun x hx ↦ hw_eq x hx ▸ hw₀_bds x hx
  have hw_ode : ∀ x ∈ Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0 := fun x hx ↦ by
    have h1 := sub_deriv_deriv_intervalNeumannResolvent hL hg_lim hx
    dsimp only [w, g_lim] at h1; rw [hw_eq x (Ioo_subset_Icc_self hx)] at h1
    have h2 : deriv (deriv w) x = -(d₁⁻¹ * f (w x)) := by linarith
    rw [h2]; field_simp [hd₁.ne']; ring
  have hw_bc : HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L :=
    ⟨hasDerivWithinAt_intervalNeumannResolvent_zero hL hg_lim,
     hasDerivWithinAt_intervalNeumannResolvent_right hL hg_lim⟩
  have hL2_lim : Tendsto (fun k ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (u x (t k) - w x) ^ 2))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hd_lim.const_mul (Real.sqrt L)) (fun _ ↦ Real.sqrt_nonneg _) fun k ↦ ?_
    have hd_nn : 0 ≤ d k := (abs_nonneg _).trans (hd_bd k 0 (left_mem_Icc.mpr hL.le))
    have hsq : ∫ x in (0 : ℝ)..L, (u x (t k) - w x) ^ 2 ≤ L * d k ^ 2 :=
      (integral_mono_on hL.le
        (show IntervalIntegrable (fun x ↦ (u x (t k) - w x) ^ 2) volume 0 L from
          ii_Icc hL.le (((hu_reg (t k) (by linarith [ht_ge k])).continuousOn.sub
            hw_reg.continuousOn).pow 2))
        (intervalIntegrable_const (c := d k ^ 2)) fun x hx ↦ by
          rw [← hw_eq x hx]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd_bd k x hx) 2).trans_eq
        (by simp [intervalIntegral.integral_const, smul_eq_mul])
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul hL.le, Real.sqrt_sq hd_nn])
  exact ⟨w, t, hw_reg, hw_bds, hw_ode, hw_bc,
    omegaLimit_energy_eq hL hd₁ hK₂ hIcc_sub hF_deriv (fun z hz ↦ hsf_max hz)
      (fun z hz ↦ hsF_max hz) (fun k ↦ hu_reg (t k) (by linarith [ht_ge k]))
      (fun k ↦ hu_bds (t k) (by linarith [ht_ge k])) (fun k ↦ hu_bc (t k) (by linarith [ht_ge k]))
      (fun k ↦ hu_c2 (t k) (ht_ge k)) hw_reg hw_bds hw_ode hw_bc
      (fun x hx ↦ hw_eq x hx ▸ hu_pt x hx) hL2_lim (hE_lim.comp ht_top),
    ht_ge, ht_top, hL2_lim⟩

end OmegaLimit

end PaperLib.PDE

end
