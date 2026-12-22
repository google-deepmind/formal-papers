/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Convex.IntegralInequalities
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Approximate Convexity, Regularity, Kernels, and Hermite–Hadamard Inequalities

This file develops approximate convexity, segment and radial regularity, probability and
Fejér kernels on `[0, 1]`, and weighted lower/upper Hermite–Hadamard inequalities on convex
subsets of real vector spaces:

1. **Difference-set geometry (`D - D`)**: `Convex.zero_mem_sub_self`, `Convex.neg_mem_sub_self`,
   `Convex.sub_self_convex`, `Convex.smul_mem_sub_self_of_abs_le_one`, and
   `Convex.smul_mem_sub_self_of_mem_Icc`.
2. **Segment and radial regularity**: `Convex.IsSegmentLowerSemicontinuousOn`,
   `Convex.IsSegmentUpperSemicontinuousOn`, `Convex.IsSegmentContinuousOn`,
   `Convex.IsHemiintegrableOn`, `Convex.IsLocallyBoundedAboveOn`,
   `Convex.IsRadiallyLowerSemicontinuousOn`, `Convex.IsRadiallyUpperSemicontinuousOn`,
   `Convex.IsRadiallyIncreasingOn`, `Convex.IsRadiallyMeasurableOn`,
   `Convex.IsRadiallyBoundedOn`, `Convex.IsRadiallyIntegrableOn`, and implication bridges.
3. **Approximate convexity, probability/Fejér kernels, and approximate Hermite–Hadamard**:
   `Convex.IsApproxJensenConvexOn`, `Convex.IsEpsConvexOn`, `Convex.IsNormPowerJensenConvexOn`,
   `Convex.IsProbabilityKernelOn`, `Convex.IsFejerKernelOn`, `Convex.SatisfiesApproxLowerHHOn`,
   `Convex.SatisfiesApproxUpperHHOn`, and barycenter formulas.
4. **Classical Hermite–Hadamard and Niculescu–Persson converses**:
   `ConvexOn.isSegmentUpperSemicontinuousOn`, `ConvexOn.isHemiintegrableOn`,
   `ConvexOn.satisfiesApproxLowerHHOn_zero`, `ConvexOn.satisfiesApproxUpperHHOn_zero`,
   `Convex.SatisfiesApproxLowerHHOn.convexOn_of_zero`,
   `Convex.SatisfiesApproxUpperHHOn.convexOn_of_zero`,
   `Convex.convexOn_iff_satisfiesApproxLowerHHOn_zero`,
   `Convex.convexOn_iff_satisfiesApproxUpperHHOn_zero`.
5. **Approximate Hermite–Hadamard, segment boundedness, and weighted integrability**:
   `Convex.IsEpsConvexOn.satisfiesApproxLowerHHOn`,
   `Convex.IsEpsConvexOn.satisfiesApproxUpperHHOn`,
   `Convex.IsEpsConvexOn.satisfiesApproxUpperHHOn_kernel`,
   `Convex.IsApproxJensenConvexOn.bddAbove_segment_of_isHemiintegrableOn`,
   `Convex.IsApproxJensenConvexOn.bddBelow_segment_of_bddAbove`,
   `Convex.IsApproxJensenConvexOn.integrableOn_segment_mul_of_isHemiintegrableOn`,
   `Convex.IsApproxJensenConvexOn.isHemiintegrableOn_of_isSegmentUpperSemicontinuousOn`,
   `Convex.IsApproxJensenConvexOn.integrableOn_segment_mul_of_isSegmentUpperSemicontinuousOn`.

## Main declarations

All predicates, bridges, converses, regularity theorems, and `[Nontrivial]` witnesses listed above
and in `Witnesses` (`Convex.isApproxJensenConvexOn_sq_witness` through
`Convex.not_satisfiesApproxUpperHHOn_neg_sq_witness`).
-/

public section

open MeasureTheory Set
open scoped Pointwise Topology

namespace Convex

section PrivateHelpers

private lemma segment_mem_of_convex {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {D : Set X} (hD : Convex ℝ D) {x y : X} (hx : x ∈ D) (hy : y ∈ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • x + (1 - t) • y ∈ D :=
  hD hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

private lemma segment_sub_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : X) (s t : ℝ) :
    (s • x + (1 - s) • y) - (t • x + (1 - t) • y) = (s - t) • (x - y) := by module

private lemma segment_midpoint_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : X) (s t : ℝ) :
    (1 / 2 : ℝ) • (s • x + (1 - s) • y) + (1 / 2 : ℝ) • (t • x + (1 - t) • y) =
      ((s + t) / 2) • x + (1 - (s + t) / 2) • y := by module

private lemma segment_comp_affine {X : Type*} [AddCommGroup X] [Module ℝ X]
    (x y : X) (a b t : ℝ) :
    t • (b • x + (1 - b) • y) + (1 - t) • (a • x + (1 - a) • y) =
      (t * b + (1 - t) * a) • x + (1 - (t * b + (1 - t) * a)) • y := by module

private lemma setIntegral_Icc_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma setIntegral_Icc_affine (a b : ℝ) :
    ∫ t in Icc (0 : ℝ) 1, (a * t + b) = a / 2 + b := by
  rw [setIntegral_Icc_eq_intervalIntegral]
  have h1 : IntervalIntegrable (fun t : ℝ ↦ a * t) volume 0 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integrableOn_Icc_comp_one_sub {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun t : ℝ ↦ g (1 - t)) (Icc (0 : ℝ) 1) volume := by
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (by simpa using (hint.comp_sub_left 1).symm)

private lemma setIntegral_Icc_comp_one_sub (g : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, g (1 - t) = ∫ t in Icc (0 : ℝ) 1, g t := by
  rw [setIntegral_Icc_eq_intervalIntegral, setIntegral_Icc_eq_intervalIntegral,
    intervalIntegral.integral_comp_sub_left g 1]
  simp

private lemma aestronglyMeasurable_of_domRestrict_measurable {g : ℝ → ℝ}
    (hg : Measurable ((Icc (0 : ℝ) 1).domRestrict g)) :
    AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)) :=
  (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hg).aestronglyMeasurable

private lemma integrableOn_Icc_of_aestronglyMeasurable_of_bdd {g : ℝ → ℝ} {M : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hbdd : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M) :
    IntegrableOn g (Icc (0 : ℝ) 1) volume := by
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa [Real.norm_eq_abs] using hbdd t ht

private lemma integrableOn_Icc_mul_of_bdd {g ρ : ℝ → ℝ} {M : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hbdd : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M)
    (hρ : IntegrableOn ρ (Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun t : ℝ ↦ g t * ρ t) (Icc (0 : ℝ) 1) volume :=
  hρ.bdd_mul hmeas (c := M) <| by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_eq_abs] using hbdd t ht

private lemma abs_le_max_abs {x L U : ℝ} (hL : L ≤ x) (hU : x ≤ U) :
    |x| ≤ max |U| |L| :=
  abs_le.mpr ⟨by linarith [neg_abs_le L, le_max_right |U| |L|],
    by linarith [le_abs_self U, le_max_left |U| |L|]⟩

private lemma convexOn_Icc_segment {X : Type*} [AddCommGroup X] [Module ℝ X]
    {D : Set X} {f : X → ℝ} (hf : ConvexOn ℝ D f) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ f (t • x + (1 - t) • y)) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
  have hcomb : (a * s + b * t) • x + (1 - (a * s + b * t)) • y =
      a • (s • x + (1 - s) • y) + b • (t • x + (1 - t) • y) := by
    rw [show 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) by linarith]; module
  simpa only [smul_eq_mul, hcomb] using
    hf.2 (segment_mem_of_convex hf.1 hx hy hs) (segment_mem_of_convex hf.1 hx hy ht) ha hb hab

private lemma bdd_Icc_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ (Icc (0 : ℝ) 1) g) :
    ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ M := by
  set U := max (g 0) (g 1)
  set L := 2 * g (1 / 2) - U
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ U := fun t ht ↦ by
    have h := hg.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
    nlinarith [ht.1, ht.2, le_max_left (g 0) (g 1), le_max_right (g 0) (g 1)]
  refine ⟨max |U| |L|, fun t ht ↦ ?_⟩
  have h1mt : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hmid := @hg.2 t ht (1 - t) h1mt (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * (1 - t) = 1 / 2 by ring] at hmid
  exact abs_le_max_abs (by linarith [hup (1 - t) h1mt]) (hup t ht)

private lemma aestronglyMeasurable_Icc_of_convexOn {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Icc (0 : ℝ) 1) g) :
    AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hcont : ContinuousOn g (Ioo (0 : ℝ) 1) := by
    simpa only [interior_Icc] using hg.continuousOn_interior
  have hIoo := hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioo
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hIoo

private lemma upperSemicontinuousWithinAt_zero_of_convexOn {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Icc (0 : ℝ) 1) g) :
    UpperSemicontinuousWithinAt g (Icc (0 : ℝ) 1) 0 := by
  intro y hy
  by_cases hle : g 1 ≤ g 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h := hg.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 s)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h; nlinarith [hs.1, hs.2]
  · push Not at hle
    set δ := (y - g 0) / (g 1 - g 0)
    filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1)
      (Iio_mem_nhds (div_pos (sub_pos.mpr hy) (sub_pos.mpr hle)))] with s ⟨hs, hsδ⟩
    have h := hg.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 s)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
    have hmul := mul_lt_mul_of_pos_right (mem_Iio.mp hsδ) (sub_pos.mpr hle)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hle.ne')] at hmul
    linarith

private lemma upperSemicontinuousOn_Icc_of_convexOn {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Icc (0 : ℝ) 1) g) :
    UpperSemicontinuousOn g (Icc (0 : ℝ) 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact upperSemicontinuousWithinAt_zero_of_convexOn hg
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hg' : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun s : ℝ ↦ g (1 - s)) := by
        refine ⟨convex_Icc 0 1, fun s hs u hu a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul]
        rw [show 1 - (a * s + b * u) = a * (1 - s) + b * (1 - u) by linarith]
        simpa only [smul_eq_mul] using hg.2 ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
          ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩ ha hb hab
      have h0 : UpperSemicontinuousWithinAt (fun s : ℝ ↦ g (1 - s)) (Icc (0 : ℝ) 1) (1 - 1) := by
        simpa only [sub_self] using upperSemicontinuousWithinAt_zero_of_convexOn hg'
      have hcomp := h0.comp (g := fun s : ℝ ↦ 1 - s)
        (Continuous.continuousWithinAt (by fun_prop))
        (fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) ↦ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩)
      simpa only [Function.comp_def, sub_sub_cancel] using hcomp
    · have hcont : ContinuousOn g (Ioo (0 : ℝ) 1) := by
        simpa only [interior_Icc] using hg.continuousOn_interior
      exact (hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩)).continuousWithinAt
        |>.upperSemicontinuousWithinAt

private lemma exists_left_zero_le_of_lsc {c : ℝ → ℝ}
    (hc : LowerSemicontinuousOn c (Icc (0 : ℝ) 1)) (hc0 : c 0 = 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hcu : 0 < c u) :
    ∃ a ∈ Ico (0 : ℝ) u, c a ≤ 0 ∧ ∀ t ∈ Ioo a u, 0 < c t := by
  have hu0 : 0 < u := hu.1.lt_of_ne (by rintro rfl; linarith)
  set S : Set ℝ := {s ∈ Icc (0 : ℝ) u | ∀ t ∈ Ioc s u, 0 < c t}
  have huS : u ∈ S := ⟨⟨hu.1, le_rfl⟩, fun _ ht ↦ absurd ht.1 (not_lt.mpr ht.2)⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  set a := sInf S
  have ha0 : 0 ≤ a := le_csInf ⟨u, huS⟩ fun _ hs ↦ hs.1.1
  have ha_lt : a < u := by
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hc u hu 0 hcu))
    set s' := max 0 (u - δ / 2)
    have hs'_lt : s' < u := max_lt hu0 (by linarith)
    exact (csInf_le hSbdd ⟨⟨le_max_left _ _, hs'_lt.le⟩, fun t ht ↦ hball
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (u - δ / 2), ht.1],
        by linarith [ht.2]⟩) ⟨(le_max_left _ _).trans ht.1.le, ht.2.trans hu.2⟩⟩).trans_lt hs'_lt
  have hpos : ∀ t ∈ Ioo a u, 0 < c t := fun t ht ↦ by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨u, huS⟩ ht.1
    exact hs.2 t ⟨hst, ht.2.le⟩
  refine ⟨a, ⟨ha0, ha_lt⟩, ?_, hpos⟩
  by_contra! hca
  have ha_pos : 0 < a := ha0.lt_of_ne (fun h ↦ by rw [← h] at hca; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hc a ⟨ha0, ha_lt.le.trans hu.2⟩ 0 hca))
  set s' := max 0 (a - δ / 2)
  have hs'_lt : s' < a := max_lt ha_pos (by linarith)
  refine not_lt.mpr (csInf_le hSbdd ⟨⟨le_max_left _ _, hs'_lt.le.trans ha_lt.le⟩, fun t ht ↦ ?_⟩)
    hs'_lt
  rcases lt_trichotomy t a with hta | rfl | hat
  · exact hball (by rw [Real.dist_eq, abs_lt]; exact
      ⟨by linarith [le_max_right (0 : ℝ) (a - δ / 2), ht.1], by linarith⟩)
      ⟨(le_max_left _ _).trans ht.1.le, ht.2.trans hu.2⟩
  · exact hca
  · rcases eq_or_lt_of_le ht.2 with rfl | htu
    · exact hcu
    · exact hpos t ⟨hat, htu⟩

private lemma approxMidpoint_dyadic_bound {g : ℝ → ℝ} {M : ℝ}
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g ((s + t) / 2) ≤ (g s + g t) / 2 + M)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    g (s / 2 ^ n) ≤ (1 - 1 / (2 : ℝ) ^ n) * g 0 + (1 / (2 : ℝ) ^ n) * g s +
      (2 - 2 / (2 : ℝ) ^ n) * M := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hsk : s / 2 ^ k ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 h2k.le, (div_le_one h2k).mpr (hs.2.trans (one_le_pow₀ (by norm_num)))⟩
    have hstep := hmid 0 ⟨le_rfl, zero_le_one⟩ (s / 2 ^ k) hsk
    rw [show (0 + s / (2 : ℝ) ^ k) / 2 = s / 2 ^ (k + 1) by rw [pow_succ]; ring] at hstep
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ 2 k
    calc
      g (s / 2 ^ (k + 1)) ≤
          (g 0 + ((1 - 1 / (2 : ℝ) ^ k) * g 0 + (1 / (2 : ℝ) ^ k) * g s +
            (2 - 2 / (2 : ℝ) ^ k) * M)) / 2 + M := by linarith
      _ = (1 - 1 / (2 : ℝ) ^ (k + 1)) * g 0 + (1 / (2 : ℝ) ^ (k + 1)) * g s +
            (2 - 2 / (2 : ℝ) ^ (k + 1)) * M := by rw [hpow]; ring

private lemma setIntegral_Icc_sub_le_abs_unit {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∫ u in Icc a b, g u ≤ ∫ u in Icc (0 : ℝ) 1, |g u| := by
  have habs : IntegrableOn (fun u ↦ |g u|) (Icc (0 : ℝ) 1) volume := hg.abs
  calc
    ∫ u in Icc a b, g u ≤ ∫ u in Icc a b, |g u| :=
      setIntegral_mono_on (hg.mono_set (Icc_subset_Icc ha hb))
        (habs.mono_set (Icc_subset_Icc ha hb)) measurableSet_Icc fun u _ ↦ le_abs_self (g u)
    _ ≤ ∫ u in Icc (0 : ℝ) 1, |g u| :=
      setIntegral_mono_set habs (Filter.Eventually.of_forall fun u ↦ abs_nonneg (g u))
        (Filter.Eventually.of_forall (Icc_subset_Icc ha hb))

private lemma approxMidpoint_central_bound {g : ℝ → ℝ} {M : ℝ}
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume)
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g ((s + t) / 2) ≤ (g s + g t) / 2 + M)
    {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    g t ≤ 4 * (∫ u in Icc (0 : ℝ) 1, |g u|) + M := by
  have hsub1 : IntervalIntegrable g volume (t - 1 / 4) t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hg.mono_set (Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])))
  have hsub2 : IntervalIntegrable g volume t (t + 1 / 4) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hg.mono_set (Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])))
  have hintL : IntervalIntegrable (fun h : ℝ ↦ g (t - h)) volume 0 (1 / 4) := by
    simpa [sub_zero] using (hsub1.comp_sub_left t).symm
  have hintR : IntervalIntegrable (fun h : ℝ ↦ g (t + h)) volume 0 (1 / 4) := by
    simpa [add_zero] using hsub2.comp_add_left t
  have havg : IntervalIntegrable (fun h : ℝ ↦ (g (t - h) + g (t + h)) / 2) volume 0 (1 / 4) :=
    (hintL.add hintR).div_const 2
  have hmono : ∫ _ in (0 : ℝ)..(1 / 4), g t ≤
      ∫ h in (0 : ℝ)..(1 / 4), ((g (t - h) + g (t + h)) / 2 + M) := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (havg.add intervalIntegrable_const) fun h hh ↦ ?_
    have h1 := hmid (t - h) ⟨by linarith [ht.1, hh.2], by linarith [ht.2, hh.1]⟩
      (t + h) ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩
    rwa [show (t - h + (t + h)) / 2 = t by ring] at h1
  have hL : ∫ h in (0 : ℝ)..(1 / 4), g (t - h) ≤ ∫ u in Icc (0 : ℝ) 1, |g u| := by
    rw [intervalIntegral.integral_comp_sub_left g t, sub_zero,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_Icc_sub_le_abs_unit hg (by linarith [ht.1]) (by linarith [ht.2])
  have hR : ∫ h in (0 : ℝ)..(1 / 4), g (t + h) ≤ ∫ u in Icc (0 : ℝ) 1, |g u| := by
    rw [intervalIntegral.integral_comp_add_left g t, add_zero,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_Icc_sub_le_abs_unit hg (by linarith [ht.1]) (by linarith [ht.2])
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add havg intervalIntegrable_const,
    intervalIntegral.integral_div, intervalIntegral.integral_add hintL hintR,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hmono
  linarith

private lemma approxMidpoint_left_tail_bound {g : ℝ → ℝ} {M C₀ : ℝ} (hM : 0 ≤ M)
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g ((s + t) / 2) ≤ (g s + g t) / 2 + M)
    (hC₀ : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), g s ≤ C₀)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    g t ≤ max (g 0) C₀ + 2 * M := by
  classical
  have hex : ∃ n : ℕ, (1 / 4 : ℝ) ≤ (2 : ℝ) ^ n * t := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 / 4 : ℝ) / t)
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
    exact ⟨n, by nlinarith [(div_lt_iff₀ ht0).mp hn, ht0]⟩
  set n := Nat.find hex
  have hn_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ n * t := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0, pow_zero, one_mul] at hn_ge; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hk_lt : (2 : ℝ) ^ k * t < 1 / 4 :=
    not_le.mp (Nat.find_min hex (show k < n by omega))
  set s := (2 : ℝ) ^ (k + 1) * t
  have hs_lo : (1 / 4 : ℝ) ≤ s := by
    have : n = k + 1 := hk
    simpa only [s, this] using hn_ge
  have hs_hi : s ≤ 3 / 4 := by
    have : s = 2 * ((2 : ℝ) ^ k * t) := by simp only [s, pow_succ]; ring
    linarith
  have hdy := approxMidpoint_dyadic_bound hmid (k + 1) (s := s)
    ⟨by linarith, by linarith⟩
  have ht_eq : s / 2 ^ (k + 1) = t := by
    have hne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    simp only [s]; field_simp [hne]
  rw [ht_eq] at hdy
  have hinv_le : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hinv_nn : 0 ≤ 1 / (2 : ℝ) ^ (k + 1) := by positivity
  have h2inv_nn : 0 ≤ 2 / (2 : ℝ) ^ (k + 1) := by positivity
  have hgs : g s ≤ C₀ := hC₀ s ⟨hs_lo, hs_hi⟩
  nlinarith [hgs, le_max_left (g 0) C₀, le_max_right (g 0) C₀, h2inv_nn]

private lemma bddAbove_Icc_of_integrableOn_of_approxMidpoint {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : IntegrableOn g (Icc (0 : ℝ) 1) volume)
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g ((s + t) / 2) ≤ (g s + g t) / 2 + M) :
    BddAbove (g '' Icc (0 : ℝ) 1) := by
  set C₀ := 4 * (∫ u in Icc (0 : ℝ) 1, |g u|) + M
  have hC₀ : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), g s ≤ C₀ := fun _ hs ↦
    approxMidpoint_central_bound hg hmid hs
  refine ⟨max (max C₀ (g 0)) (g 1) + 2 * M, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hC_le : C₀ ≤ max (max C₀ (g 0)) (g 1) := (le_max_left C₀ (g 0)).trans (le_max_left _ _)
  have hg0_le : g 0 ≤ max (max C₀ (g 0)) (g 1) := (le_max_right C₀ (g 0)).trans (le_max_left _ _)
  have hg1_le : g 1 ≤ max (max C₀ (g 0)) (g 1) := le_max_right _ _
  by_cases ht0 : t = 0
  · subst ht0; linarith
  · by_cases ht1 : t = 1
    · subst ht1; linarith
    · by_cases hlt1 : t < 1 / 4
      · have h := approxMidpoint_left_tail_bound hM hmid hC₀ (t := t)
          (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hlt1
        linarith [max_le hg0_le hC_le]
      · by_cases hgt3 : 3 / 4 < t
        · set g' : ℝ → ℝ := fun u ↦ g (1 - u)
          have hmid' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
              g' ((s + u) / 2) ≤ (g' s + g' u) / 2 + M := fun s hs u hu ↦ by
            simpa only [g', show (1 - s + (1 - u)) / 2 = 1 - (s + u) / 2 by ring] using
              hmid (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
                (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have h := approxMidpoint_left_tail_bound hM hmid'
            (fun s hs ↦ hC₀ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (t := 1 - t)
            (by linarith [lt_of_le_of_ne ht.2 ht1]) (by linarith)
          simp only [g', sub_zero, sub_sub_cancel] at h
          linarith [max_le hg1_le hC_le]
        · linarith [hC₀ t ⟨not_lt.mp hlt1, not_lt.mp hgt3⟩]

end PrivateHelpers

/-! ### Difference-set geometry -/

section DifferenceSet

variable {X : Type*}

/-- Zero belongs to `D - D` whenever `D` is nonempty. -/
theorem zero_mem_sub_self [AddGroup X] {D : Set X} (hD : D.Nonempty) : (0 : X) ∈ D - D := by
  obtain ⟨x, hx⟩ := hD; exact ⟨x, hx, x, hx, sub_self x⟩

/-- The difference set `D - D` is symmetric under negation. -/
theorem neg_mem_sub_self [AddGroup X] {D : Set X} {u : X} (hu : u ∈ D - D) : -u ∈ D - D := by
  rcases hu with ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, (neg_sub x y).symm⟩

/-- The difference set `D - D` of a convex set `D` is convex. -/
theorem sub_self_convex [AddCommGroup X] [Module ℝ X] {D : Set X} (hD : Convex ℝ D) :
    Convex ℝ (D - D) :=
  hD.sub hD

/-- If `D` is convex and `u ∈ D - D`, then `c • u ∈ D - D` for all `|c| ≤ 1`. -/
theorem smul_mem_sub_self_of_abs_le_one [AddCommGroup X] [Module ℝ X] {D : Set X}
    (hD : Convex ℝ D) {u : X} (hu : u ∈ D - D) {c : ℝ} (hc : |c| ≤ 1) : c • u ∈ D - D := by
  obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hc
  have hmem := (sub_self_convex hD) hu (neg_mem_sub_self hu)
    (a := (1 + c) / 2) (b := (1 - c) / 2) (by linarith) (by linarith) (by ring)
  rwa [show ((1 + c) / 2 : ℝ) • u + ((1 - c) / 2 : ℝ) • (-u) = c • u by module] at hmem

/-- If `D` is convex and `u ∈ D - D`, then `t • u ∈ D - D` for all `t ∈ [0, 1]`. -/
theorem smul_mem_sub_self_of_mem_Icc [AddCommGroup X] [Module ℝ X] {D : Set X}
    (hD : Convex ℝ D) {u : X} (hu : u ∈ D - D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • u ∈ D - D :=
  smul_mem_sub_self_of_abs_le_one hD hu (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)

end DifferenceSet

/-! ### Segment and radial regularity predicates -/

section SegmentRegularity

variable {X : Type*} [AddCommMonoid X] [Module ℝ X]

/-- `f` is segment lower semicontinuous on `D` if `t ↦ f (t • x + (1 - t) • y)` is lower
semicontinuous on `[0, 1]` for all `x, y ∈ D`. -/
def IsSegmentLowerSemicontinuousOn (D : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
    LowerSemicontinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1)

theorem isSegmentLowerSemicontinuousOn_def (D : Set X) (f : X → ℝ) :
    IsSegmentLowerSemicontinuousOn D f = (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      LowerSemicontinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1)) := by rfl

@[simp, grind =] theorem isSegmentLowerSemicontinuousOn_iff (D : Set X) (f : X → ℝ) :
    IsSegmentLowerSemicontinuousOn D f ↔ ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      LowerSemicontinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1) := by rfl

/-- `f` is segment upper semicontinuous on `D` if `t ↦ f (t • x + (1 - t) • y)` is upper
semicontinuous on `[0, 1]` for all `x, y ∈ D`. -/
def IsSegmentUpperSemicontinuousOn (D : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
    UpperSemicontinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1)

theorem isSegmentUpperSemicontinuousOn_def (D : Set X) (f : X → ℝ) :
    IsSegmentUpperSemicontinuousOn D f = (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      UpperSemicontinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1)) := by rfl

@[simp, grind =] theorem isSegmentUpperSemicontinuousOn_iff (D : Set X) (f : X → ℝ) :
    IsSegmentUpperSemicontinuousOn D f ↔ ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      UpperSemicontinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1) := by rfl

/-- `f` is segment continuous on `D` if `t ↦ f (t • x + (1 - t) • y)` is continuous on `[0, 1]`
for all `x, y ∈ D`. -/
def IsSegmentContinuousOn (D : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
    ContinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1)

theorem isSegmentContinuousOn_def (D : Set X) (f : X → ℝ) :
    IsSegmentContinuousOn D f = (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      ContinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1)) := by rfl

@[simp, grind =] theorem isSegmentContinuousOn_iff (D : Set X) (f : X → ℝ) :
    IsSegmentContinuousOn D f ↔ ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      ContinuousOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1) := by rfl

/-- `f` is hemiintegrable on `D` if `t ↦ f (t • x + (1 - t) • y)` is Lebesgue integrable on
`[0, 1]` for all `x, y ∈ D`. -/
def IsHemiintegrableOn (D : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
    IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1) volume

theorem isHemiintegrableOn_def (D : Set X) (f : X → ℝ) :
    IsHemiintegrableOn D f = (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1) volume) := by rfl

@[simp, grind =] theorem isHemiintegrableOn_iff (D : Set X) (f : X → ℝ) :
    IsHemiintegrableOn D f ↔ ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y)) (Icc 0 1) volume := by rfl

/-- Segment continuity implies segment upper semicontinuity. -/
theorem IsSegmentContinuousOn.isSegmentUpperSemicontinuousOn {D : Set X} {f : X → ℝ}
    (hf : IsSegmentContinuousOn D f) : IsSegmentUpperSemicontinuousOn D f :=
  fun _ hx _ hy ↦ (hf hx hy).upperSemicontinuousOn

/-- Segment continuity implies segment lower semicontinuity. -/
theorem IsSegmentContinuousOn.isSegmentLowerSemicontinuousOn {D : Set X} {f : X → ℝ}
    (hf : IsSegmentContinuousOn D f) : IsSegmentLowerSemicontinuousOn D f :=
  fun _ hx _ hy ↦ (hf hx hy).lowerSemicontinuousOn

/-- Segment continuity implies hemiintegrability. -/
theorem IsSegmentContinuousOn.isHemiintegrableOn {D : Set X} {f : X → ℝ}
    (hf : IsSegmentContinuousOn D f) : IsHemiintegrableOn D f :=
  fun _ hx _ hy ↦ (hf hx hy).integrableOn_Icc

/-- A segment upper semicontinuous function is bounded above on every closed segment in `D`. -/
theorem IsSegmentUpperSemicontinuousOn.bddAbove_segment {D : Set X} {f : X → ℝ}
    (hf : IsSegmentUpperSemicontinuousOn D f) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    BddAbove ((fun t : ℝ ↦ f (t • x + (1 - t) • y)) '' Icc 0 1) := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨t₀, _, hmax⟩ := (hf hx hy).exists_isMaxOn hne isCompact_Icc
  exact ⟨f (t₀ • x + (1 - t₀) • y), by rintro _ ⟨t, ht, rfl⟩; exact hmax ht⟩

/-- A segment lower semicontinuous function is bounded below on every closed segment in `D`. -/
theorem IsSegmentLowerSemicontinuousOn.bddBelow_segment {D : Set X} {f : X → ℝ}
    (hf : IsSegmentLowerSemicontinuousOn D f) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    BddBelow ((fun t : ℝ ↦ f (t • x + (1 - t) • y)) '' Icc 0 1) := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨t₀, _, hmin⟩ := (hf hx hy).exists_isMinOn hne isCompact_Icc
  exact ⟨f (t₀ • x + (1 - t₀) • y), by rintro _ ⟨t, ht, rfl⟩; exact hmin ht⟩

end SegmentRegularity

section LocalBoundedness

/-- `f` is locally bounded above on `D` if every `x ∈ D` admits a neighborhood `U ∈ 𝓝[D] x` on
which `f` is bounded above. -/
def IsLocallyBoundedAboveOn {E : Type*} [TopologicalSpace E] (D : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ D, ∃ U ∈ 𝓝[D] x, BddAbove (f '' U)

theorem isLocallyBoundedAboveOn_def {E : Type*} [TopologicalSpace E] (D : Set E) (f : E → ℝ) :
    IsLocallyBoundedAboveOn D f = (∀ x ∈ D, ∃ U ∈ 𝓝[D] x, BddAbove (f '' U)) := by rfl

@[simp, grind =] theorem isLocallyBoundedAboveOn_iff {E : Type*} [TopologicalSpace E]
    (D : Set E) (f : E → ℝ) :
    IsLocallyBoundedAboveOn D f ↔ ∀ x ∈ D, ∃ U ∈ 𝓝[D] x, BddAbove (f '' U) := by rfl

/-- A locally upper bounded function on a convex subset of a real topological vector space (in
particular, a seminormed real vector space) is bounded above on every closed segment in `D`. -/
theorem IsLocallyBoundedAboveOn.bddAbove_segment {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} {f : E → ℝ} (hloc : IsLocallyBoundedAboveOn D f) (hD : Convex ℝ D)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    BddAbove ((fun t : ℝ ↦ f (t • x + (1 - t) • y)) '' Icc 0 1) := by
  classical
  set γ : ℝ → E := fun t ↦ t • x + (1 - t) • y
  have hγ_cont : Continuous γ := by fun_prop
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ ∃ M : ℝ, ∀ s ∈ V ∩ Icc (0 : ℝ) 1, f (γ s) ≤ M := by
    intro t ht
    obtain ⟨U, hU, M, hM⟩ := hloc (γ t) (segment_mem_of_convex hD hx hy ht)
    obtain ⟨W, hW_open, hW_mem, hWU⟩ := mem_nhdsWithin.mp hU
    exact ⟨γ ⁻¹' W, hW_open.preimage hγ_cont, hW_mem, M, fun s hs ↦
      hM ⟨γ s, hWU ⟨hs.1, segment_mem_of_convex hD hx hy hs.2⟩, rfl⟩⟩
  choose V hV_open hV_mem M hM using fun t : Icc (0 : ℝ) 1 ↦ hopen t.val t.property
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover V hV_open
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, hV_mem ⟨t, ht⟩⟩)
  refine ⟨s.sum (fun i ↦ max (M i) 0), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hs ht)
  exact ((hM i t ⟨hti, ht⟩).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0) hi)

end LocalBoundedness

section RadialRegularity

variable {X : Type*} [SMul ℝ X]

/-- `h` is radially lower semicontinuous on `S` if `t ↦ h (t • u)` is lower semicontinuous on
`[0, 1]` for all `u ∈ S`. -/
def IsRadiallyLowerSemicontinuousOn (S : Set X) (h : X → ℝ) : Prop :=
  ∀ ⦃u : X⦄, u ∈ S → LowerSemicontinuousOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1)

theorem isRadiallyLowerSemicontinuousOn_def (S : Set X) (h : X → ℝ) :
    IsRadiallyLowerSemicontinuousOn S h =
      (∀ ⦃u : X⦄, u ∈ S → LowerSemicontinuousOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1)) := by rfl

@[simp, grind =] theorem isRadiallyLowerSemicontinuousOn_iff (S : Set X) (h : X → ℝ) :
    IsRadiallyLowerSemicontinuousOn S h ↔
      ∀ ⦃u : X⦄, u ∈ S → LowerSemicontinuousOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1) := by rfl

/-- `h` is radially upper semicontinuous on `S` if `t ↦ h (t • u)` is upper semicontinuous on
`[0, 1]` for all `u ∈ S`. -/
def IsRadiallyUpperSemicontinuousOn (S : Set X) (h : X → ℝ) : Prop :=
  ∀ ⦃u : X⦄, u ∈ S → UpperSemicontinuousOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1)

theorem isRadiallyUpperSemicontinuousOn_def (S : Set X) (h : X → ℝ) :
    IsRadiallyUpperSemicontinuousOn S h =
      (∀ ⦃u : X⦄, u ∈ S → UpperSemicontinuousOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1)) := by rfl

@[simp, grind =] theorem isRadiallyUpperSemicontinuousOn_iff (S : Set X) (h : X → ℝ) :
    IsRadiallyUpperSemicontinuousOn S h ↔
      ∀ ⦃u : X⦄, u ∈ S → UpperSemicontinuousOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1) := by rfl

/-- `h` is radially increasing on `S` if `t ↦ h (t • u)` is monotone increasing on `[0, 1]` for
all `u ∈ S`. -/
def IsRadiallyIncreasingOn (S : Set X) (h : X → ℝ) : Prop :=
  ∀ ⦃u : X⦄, u ∈ S → MonotoneOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1)

theorem isRadiallyIncreasingOn_def (S : Set X) (h : X → ℝ) :
    IsRadiallyIncreasingOn S h =
      (∀ ⦃u : X⦄, u ∈ S → MonotoneOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1)) := by rfl

@[simp, grind =] theorem isRadiallyIncreasingOn_iff (S : Set X) (h : X → ℝ) :
    IsRadiallyIncreasingOn S h ↔
      ∀ ⦃u : X⦄, u ∈ S → MonotoneOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1) := by rfl

/-- `h` is radially measurable on `S` if the domain restriction of `t ↦ h (t • u)` to `[0, 1]` is
Borel measurable for all `u ∈ S`. -/
def IsRadiallyMeasurableOn (S : Set X) (h : X → ℝ) : Prop :=
  ∀ ⦃u : X⦄, u ∈ S → Measurable ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ ↦ h (t • u))

theorem isRadiallyMeasurableOn_def (S : Set X) (h : X → ℝ) :
    IsRadiallyMeasurableOn S h =
      (∀ ⦃u : X⦄, u ∈ S → Measurable ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ ↦ h (t • u))) := by rfl

@[simp, grind =] theorem isRadiallyMeasurableOn_iff (S : Set X) (h : X → ℝ) :
    IsRadiallyMeasurableOn S h ↔
      ∀ ⦃u : X⦄, u ∈ S → Measurable ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ ↦ h (t • u)) := by rfl

/-- `h` is radially bounded on `S` if for every `u ∈ S` there exists `M` such that
`|h (t • u)| ≤ M` for all `t ∈ [0, 1]`. -/
def IsRadiallyBoundedOn (S : Set X) (h : X → ℝ) : Prop :=
  ∀ ⦃u : X⦄, u ∈ S → ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |h (t • u)| ≤ M

theorem isRadiallyBoundedOn_def (S : Set X) (h : X → ℝ) :
    IsRadiallyBoundedOn S h =
      (∀ ⦃u : X⦄, u ∈ S → ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |h (t • u)| ≤ M) := by rfl

@[simp, grind =] theorem isRadiallyBoundedOn_iff (S : Set X) (h : X → ℝ) :
    IsRadiallyBoundedOn S h ↔
      ∀ ⦃u : X⦄, u ∈ S → ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |h (t • u)| ≤ M := by rfl

/-- `h` is radially integrable on `S` if `t ↦ h (t • u)` is Lebesgue integrable on `[0, 1]` for
all `u ∈ S`. -/
def IsRadiallyIntegrableOn (S : Set X) (h : X → ℝ) : Prop :=
  ∀ ⦃u : X⦄, u ∈ S → IntegrableOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1) volume

theorem isRadiallyIntegrableOn_def (S : Set X) (h : X → ℝ) :
    IsRadiallyIntegrableOn S h =
      (∀ ⦃u : X⦄, u ∈ S → IntegrableOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1) volume) := by rfl

@[simp, grind =] theorem isRadiallyIntegrableOn_iff (S : Set X) (h : X → ℝ) :
    IsRadiallyIntegrableOn S h ↔
      ∀ ⦃u : X⦄, u ∈ S → IntegrableOn (fun t : ℝ ↦ h (t • u)) (Icc 0 1) volume := by rfl

/-- Every radially increasing function on `S` is radially bounded on `S`. -/
theorem IsRadiallyIncreasingOn.isRadiallyBoundedOn {S : Set X} {h : X → ℝ}
    (hinc : IsRadiallyIncreasingOn S h) : IsRadiallyBoundedOn S h := fun u hu ↦
  ⟨max (|h ((1 : ℝ) • u)|) (|h ((0 : ℝ) • u)|), fun _ ht ↦
    abs_le_max_abs (hinc hu ⟨le_rfl, zero_le_one⟩ ht ht.1)
      (hinc hu ht ⟨zero_le_one, le_rfl⟩ ht.2)⟩

/-- Every radially increasing function on `S` is radially measurable on `S`. -/
theorem IsRadiallyIncreasingOn.isRadiallyMeasurableOn {S : Set X} {h : X → ℝ}
    (hinc : IsRadiallyIncreasingOn S h) : IsRadiallyMeasurableOn S h :=
  fun _ hu ↦ (show Monotone ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ ↦ h (t • _)) from
    fun a b hab ↦ hinc hu a.property b.property hab).measurable

/-- A radially bounded and radially measurable function on `S` is radially integrable on `S`. -/
theorem IsRadiallyBoundedOn.isRadiallyIntegrableOn {S : Set X} {h : X → ℝ}
    (hbdd : IsRadiallyBoundedOn S h) (hmeas : IsRadiallyMeasurableOn S h) :
    IsRadiallyIntegrableOn S h := fun _ hu ↦ by
  obtain ⟨M, hM⟩ := hbdd hu
  exact integrableOn_Icc_of_aestronglyMeasurable_of_bdd
    (aestronglyMeasurable_of_domRestrict_measurable (hmeas hu)) hM

/-- Every radially increasing function on `S` is radially integrable on `S`. -/
theorem IsRadiallyIncreasingOn.isRadiallyIntegrableOn {S : Set X} {h : X → ℝ}
    (hinc : IsRadiallyIncreasingOn S h) : IsRadiallyIntegrableOn S h :=
  hinc.isRadiallyBoundedOn.isRadiallyIntegrableOn hinc.isRadiallyMeasurableOn

/-- Every radially upper semicontinuous function on `S` is radially measurable on `S`. -/
theorem IsRadiallyUpperSemicontinuousOn.isRadiallyMeasurableOn {S : Set X} {h : X → ℝ}
    (husc : IsRadiallyUpperSemicontinuousOn S h) : IsRadiallyMeasurableOn S h :=
  fun _ hu ↦ (upperSemicontinuous_restrict_iff.mpr (husc hu)).measurable

/-- Every radially lower semicontinuous function on `S` is radially measurable on `S`. -/
theorem IsRadiallyLowerSemicontinuousOn.isRadiallyMeasurableOn {S : Set X} {h : X → ℝ}
    (hlsc : IsRadiallyLowerSemicontinuousOn S h) : IsRadiallyMeasurableOn S h :=
  fun _ hu ↦ (lowerSemicontinuous_restrict_iff.mpr (hlsc hu)).measurable

end RadialRegularity

/-! ### Approximate convexity, probability/Fejér kernels, and approximate Hermite–Hadamard -/

section ProbabilityKernels

/-- `ρ : ℝ → ℝ` is a probability kernel on `[0, 1]` if it is integrable, nonnegative on `[0, 1]`,
and integrates to `1` over `[0, 1]`. -/
def IsProbabilityKernelOn (ρ : ℝ → ℝ) : Prop :=
  IntegrableOn ρ (Icc 0 1) volume ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ t) ∧
    (∫ t in Icc (0 : ℝ) 1, ρ t) = 1

theorem isProbabilityKernelOn_def (ρ : ℝ → ℝ) :
    IsProbabilityKernelOn ρ = (IntegrableOn ρ (Icc 0 1) volume ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ t) ∧ (∫ t in Icc (0 : ℝ) 1, ρ t) = 1) := by rfl

@[simp, grind =] theorem isProbabilityKernelOn_iff (ρ : ℝ → ℝ) :
    IsProbabilityKernelOn ρ ↔ IntegrableOn ρ (Icc 0 1) volume ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ t) ∧ (∫ t in Icc (0 : ℝ) 1, ρ t) = 1 := by rfl

/-- `ρ : ℝ → ℝ` is a Fejér kernel on `[0, 1]` if it is a symmetric probability kernel on `[0, 1]`,
i.e., `ρ (1 - t) = ρ t` for all `t ∈ [0, 1]`. -/
def IsFejerKernelOn (ρ : ℝ → ℝ) : Prop :=
  IsProbabilityKernelOn ρ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ρ (1 - t) = ρ t

theorem isFejerKernelOn_def (ρ : ℝ → ℝ) :
    IsFejerKernelOn ρ =
      (IsProbabilityKernelOn ρ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ρ (1 - t) = ρ t) := by rfl

@[simp, grind =] theorem isFejerKernelOn_iff (ρ : ℝ → ℝ) :
    IsFejerKernelOn ρ ↔
      IsProbabilityKernelOn ρ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ρ (1 - t) = ρ t := by rfl

/-- The constant kernel `1` is a probability kernel on `[0, 1]`. -/
theorem isProbabilityKernelOn_const_one : IsProbabilityKernelOn (fun _ : ℝ ↦ 1) := by
  refine ⟨integrableOn_const (hs := measure_Icc_lt_top.ne), fun _ _ ↦ zero_le_one, ?_⟩
  rw [setIntegral_Icc_eq_intervalIntegral]; simp

/-- The constant kernel `1` is a Fejér kernel on `[0, 1]`. -/
theorem isFejerKernelOn_const_one : IsFejerKernelOn (fun _ : ℝ ↦ 1) :=
  ⟨isProbabilityKernelOn_const_one, fun _ _ ↦ rfl⟩

/-- For a probability kernel `ρ` on `[0, 1]`, `t ↦ t * ρ t` is integrable on `[0, 1]`. -/
theorem IsProbabilityKernelOn.integrableOn_id_mul {ρ : ℝ → ℝ} (hρ : IsProbabilityKernelOn ρ) :
    IntegrableOn (fun t : ℝ ↦ t * ρ t) (Icc 0 1) volume :=
  integrableOn_Icc_mul_of_bdd (M := 1)
    continuous_id.aestronglyMeasurable (fun t ht ↦ abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hρ.1

/-- For a probability kernel `ρ` on `[0, 1]`, `t ↦ (1 - t) * ρ t` is integrable on `[0, 1]`. -/
theorem IsProbabilityKernelOn.integrableOn_one_sub_mul {ρ : ℝ → ℝ}
    (hρ : IsProbabilityKernelOn ρ) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) * ρ t) (Icc 0 1) volume := by
  rw [show (fun t : ℝ ↦ (1 - t) * ρ t) = fun t ↦ ρ t - t * ρ t by ext t; ring]
  exact hρ.1.sub hρ.integrableOn_id_mul

/-- For a probability kernel `ρ` on `[0, 1]`,
`∫ t in Icc 0 1, (1 - t) * ρ t = 1 - ∫ t in Icc 0 1, t * ρ t`. -/
theorem IsProbabilityKernelOn.setIntegral_one_sub_mul {ρ : ℝ → ℝ}
    (hρ : IsProbabilityKernelOn ρ) :
    ∫ t in Icc (0 : ℝ) 1, (1 - t) * ρ t = 1 - ∫ t in Icc (0 : ℝ) 1, t * ρ t := by
  rw [show (fun t : ℝ ↦ (1 - t) * ρ t) = fun t ↦ ρ t - t * ρ t by ext t; ring,
    integral_sub hρ.1 hρ.integrableOn_id_mul, hρ.2.2]

/-- The barycenter `∫ t in Icc 0 1, t * ρ t` of a probability kernel on `[0, 1]` lies in
`[0, 1]`. -/
theorem IsProbabilityKernelOn.barycenter_mem_Icc {ρ : ℝ → ℝ} (hρ : IsProbabilityKernelOn ρ) :
    (∫ t in Icc (0 : ℝ) 1, t * ρ t) ∈ Icc (0 : ℝ) 1 :=
  ⟨setIntegral_nonneg measurableSet_Icc fun t ht ↦ mul_nonneg ht.1 (hρ.2.1 t ht),
   (setIntegral_mono_on hρ.integrableOn_id_mul hρ.1 measurableSet_Icc fun t ht ↦
      mul_le_of_le_one_left (hρ.2.1 t ht) ht.2).trans_eq hρ.2.2⟩

/-- Every Fejér kernel on `[0, 1]` has barycenter `1 / 2`. -/
theorem IsFejerKernelOn.barycenter_eq_half {ρ : ℝ → ℝ} (hρ : IsFejerKernelOn ρ) :
    (∫ t in Icc (0 : ℝ) 1, t * ρ t) = 1 / 2 := by
  have hsymm : ∫ t in Icc (0 : ℝ) 1, t * ρ t = ∫ t in Icc (0 : ℝ) 1, (1 - t) * ρ t := by
    rw [← setIntegral_Icc_comp_one_sub (fun t : ℝ ↦ t * ρ t)]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [hρ.2 t ht]
  rw [hρ.1.setIntegral_one_sub_mul] at hsymm; linarith

private lemma integrableOn_affine_mul_kernel {ρ : ℝ → ℝ} (hρ : IsProbabilityKernelOn ρ)
    (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (a * t + b * (1 - t)) * ρ t) (Icc (0 : ℝ) 1) volume := by
  rw [show (fun t : ℝ ↦ (a * t + b * (1 - t)) * ρ t) =
    fun t ↦ a * (t * ρ t) + b * ((1 - t) * ρ t) by ext t; ring]
  exact (hρ.integrableOn_id_mul.const_mul a).add (hρ.integrableOn_one_sub_mul.const_mul b)

private lemma setIntegral_affine_mul_kernel {ρ : ℝ → ℝ} (hρ : IsProbabilityKernelOn ρ)
    (a b : ℝ) :
    ∫ t in Icc (0 : ℝ) 1, (a * t + b * (1 - t)) * ρ t =
      (∫ t in Icc (0 : ℝ) 1, t * ρ t) * a + (1 - ∫ t in Icc (0 : ℝ) 1, t * ρ t) * b := by
  rw [show (fun t : ℝ ↦ (a * t + b * (1 - t)) * ρ t) =
    fun t ↦ a * (t * ρ t) + b * ((1 - t) * ρ t) by ext t; ring,
    integral_add (hρ.integrableOn_id_mul.const_mul a) (hρ.integrableOn_one_sub_mul.const_mul b),
    integral_const_mul, integral_const_mul, hρ.setIntegral_one_sub_mul]
  ring

end ProbabilityKernels

section ApproxConvexityDefs

/-- `f` is `ε`-convex on `D` if `f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + ε` for all
`x, y ∈ D` and `t ∈ [0, 1]`. -/
def IsEpsConvexOn {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℝ) (D : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + ε

theorem isEpsConvexOn_def {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℝ) (D : Set X) (f : X → ℝ) :
    IsEpsConvexOn ε D f = (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + ε) := by rfl

@[simp, grind =] theorem isEpsConvexOn_iff {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (ε : ℝ) (D : Set X) (f : X → ℝ) :
    IsEpsConvexOn ε D f ↔ ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + ε := by rfl

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- `f` is `αJ`-Jensen convex on `D` if
`f ((1 / 2) • x + (1 / 2) • y) ≤ (f x + f y) / 2 + αJ (x - y)` for all `x, y ∈ D`. -/
def IsApproxJensenConvexOn (αJ : X → ℝ) (D : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
    f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (f x + f y) / 2 + αJ (x - y)

theorem isApproxJensenConvexOn_def (αJ : X → ℝ) (D : Set X) (f : X → ℝ) :
    IsApproxJensenConvexOn αJ D f = (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (f x + f y) / 2 + αJ (x - y)) := by rfl

@[simp, grind =] theorem isApproxJensenConvexOn_iff (αJ : X → ℝ) (D : Set X) (f : X → ℝ) :
    IsApproxJensenConvexOn αJ D f ↔ ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (f x + f y) / 2 + αJ (x - y) := by rfl

/-- Replacing `αJ` by a function agreeing on `D - D` preserves `IsApproxJensenConvexOn`. -/
theorem IsApproxJensenConvexOn.congr_error_on_sub {αJ αJ' : X → ℝ} {D : Set X} {f : X → ℝ}
    (hJ : IsApproxJensenConvexOn αJ D f) (hcongr : ∀ u ∈ D - D, αJ u = αJ' u) :
    IsApproxJensenConvexOn αJ' D f := fun x hx y hy ↦ by
  simpa only [hcongr (x - y) ⟨x, hx, y, hy, rfl⟩] using hJ hx hy

/-- `f` satisfies the approximate lower Hermite–Hadamard inequality with error `αH` on `D` if it is
hemiintegrable on `D` and
`f ((1 / 2) • x + (1 / 2) • y) ≤ (∫ t in Icc 0 1, f (t • x + (1 - t) • y)) + αH (x - y)`. -/
def SatisfiesApproxLowerHHOn (αH : X → ℝ) (D : Set X) (f : X → ℝ) : Prop :=
  IsHemiintegrableOn D f ∧ ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
    f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
      (∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y)) + αH (x - y)

theorem satisfiesApproxLowerHHOn_def (αH : X → ℝ) (D : Set X) (f : X → ℝ) :
    SatisfiesApproxLowerHHOn αH D f = (IsHemiintegrableOn D f ∧
      ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D → f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
        (∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y)) + αH (x - y)) := by rfl

@[simp, grind =] theorem satisfiesApproxLowerHHOn_iff (αH : X → ℝ) (D : Set X) (f : X → ℝ) :
    SatisfiesApproxLowerHHOn αH D f ↔ IsHemiintegrableOn D f ∧
      ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D → f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
        (∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y)) + αH (x - y) := by rfl

/-- Replacing `αH` by a function agreeing on `D - D` preserves `SatisfiesApproxLowerHHOn`. -/
theorem SatisfiesApproxLowerHHOn.congr_error_on_sub {αH αH' : X → ℝ} {D : Set X} {f : X → ℝ}
    (hL : SatisfiesApproxLowerHHOn αH D f) (hcongr : ∀ u ∈ D - D, αH u = αH' u) :
    SatisfiesApproxLowerHHOn αH' D f :=
  ⟨hL.1, fun x hx y hy ↦ by simpa only [hcongr (x - y) ⟨x, hx, y, hy, rfl⟩] using hL.2 hx hy⟩

/-- `f` satisfies the approximate upper Hermite–Hadamard inequality with weight `ρ`, barycenter `m`,
and error `αH` on `D` if `t ↦ f (t • x + (1 - t) • y) * ρ t` is integrable on `[0, 1]` and its
integral is at most `m * f x + (1 - m) * f y + αH (x - y)` for all `x, y ∈ D`. -/
def SatisfiesApproxUpperHHOn (ρ : ℝ → ℝ) (m : ℝ) (αH : X → ℝ) (D : Set X) (f : X → ℝ) : Prop :=
  (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y) * ρ t) (Icc 0 1) volume) ∧
    ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      (∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y) * ρ t) ≤
        m * f x + (1 - m) * f y + αH (x - y)

theorem satisfiesApproxUpperHHOn_def (ρ : ℝ → ℝ) (m : ℝ) (αH : X → ℝ) (D : Set X) (f : X → ℝ) :
    SatisfiesApproxUpperHHOn ρ m αH D f = ((∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
        IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y) * ρ t) (Icc 0 1) volume) ∧
      ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
        (∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y) * ρ t) ≤
          m * f x + (1 - m) * f y + αH (x - y)) := by rfl

@[simp, grind =] theorem satisfiesApproxUpperHHOn_iff (ρ : ℝ → ℝ) (m : ℝ) (αH : X → ℝ)
    (D : Set X) (f : X → ℝ) :
    SatisfiesApproxUpperHHOn ρ m αH D f ↔ (∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
        IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y) * ρ t) (Icc 0 1) volume) ∧
      ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
        (∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y) * ρ t) ≤
          m * f x + (1 - m) * f y + αH (x - y) := by rfl

/-- Replacing `αH` by a function agreeing on `D - D` preserves `SatisfiesApproxUpperHHOn`. -/
theorem SatisfiesApproxUpperHHOn.congr_error_on_sub {ρ : ℝ → ℝ} {m : ℝ} {αH αH' : X → ℝ}
    {D : Set X} {f : X → ℝ} (hU : SatisfiesApproxUpperHHOn ρ m αH D f)
    (hcongr : ∀ u ∈ D - D, αH u = αH' u) : SatisfiesApproxUpperHHOn ρ m αH' D f :=
  ⟨hU.1, fun x hx y hy ↦ by simpa only [hcongr (x - y) ⟨x, hx, y, hy, rfl⟩] using hU.2 hx hy⟩

end ApproxConvexityDefs

section NormPowerConvexity

/-- `f` is `(a, q)`-norm-power Jensen convex on `D` if it is
`IsApproxJensenConvexOn (fun u ↦ a * ‖u‖ ^ q) D f`. -/
def IsNormPowerJensenConvexOn {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (a q : ℝ) (D : Set E) (f : E → ℝ) : Prop :=
  IsApproxJensenConvexOn (fun u ↦ a * ‖u‖ ^ q) D f

theorem isNormPowerJensenConvexOn_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (a q : ℝ) (D : Set E) (f : E → ℝ) :
    IsNormPowerJensenConvexOn a q D f =
      IsApproxJensenConvexOn (fun u ↦ a * ‖u‖ ^ q) D f := by rfl

@[simp, grind =] theorem isNormPowerJensenConvexOn_iff {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] (a q : ℝ) (D : Set E) (f : E → ℝ) :
    IsNormPowerJensenConvexOn a q D f ↔ ∀ ⦃x : E⦄, x ∈ D → ∀ ⦃y : E⦄, y ∈ D →
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (f x + f y) / 2 + a * ‖x - y‖ ^ q := by rfl

end NormPowerConvexity

/-! ### Classical Hermite–Hadamard and Niculescu–Persson converses -/

section ClassicalHHAndConverses

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Every convex function on a subset of a real vector space is segment upper semicontinuous. -/
theorem _root_.ConvexOn.isSegmentUpperSemicontinuousOn {D : Set X} {f : X → ℝ}
    (hf : ConvexOn ℝ D f) : IsSegmentUpperSemicontinuousOn D f :=
  fun _ hx _ hy ↦ upperSemicontinuousOn_Icc_of_convexOn (convexOn_Icc_segment hf hx hy)

/-- Every convex function on a subset of a real vector space is hemiintegrable. -/
theorem _root_.ConvexOn.isHemiintegrableOn {D : Set X} {f : X → ℝ}
    (hf : ConvexOn ℝ D f) : IsHemiintegrableOn D f := fun _ hx _ hy ↦ by
  have hg := convexOn_Icc_segment hf hx hy
  obtain ⟨M, hM⟩ := bdd_Icc_of_convexOn hg
  exact integrableOn_Icc_of_aestronglyMeasurable_of_bdd
    (aestronglyMeasurable_Icc_of_convexOn hg) hM

/-- Every convex function on a subset of a real vector space satisfies the exact lower
Hermite–Hadamard inequality (`αH = 0`). -/
theorem _root_.ConvexOn.satisfiesApproxLowerHHOn_zero {D : Set X} {f : X → ℝ}
    (hf : ConvexOn ℝ D f) : SatisfiesApproxLowerHHOn 0 D f := by
  refine ⟨hf.isHemiintegrableOn, fun x hx y hy ↦ ?_⟩
  have hlow := (TauCeti.hermiteHadamard_bounds zero_lt_one (convexOn_Icc_segment hf hx hy)
    (hf.isHemiintegrableOn hx hy)).1
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    sub_zero, inv_one, one_mul, ← setIntegral_Icc_eq_intervalIntegral] at hlow
  simpa only [Pi.zero_apply, add_zero] using hlow

/-- Every convex function on a subset of a real vector space satisfies the exact weighted upper
Hermite–Hadamard inequality (`αH = 0`) for every probability kernel `ρ` on `[0, 1]`. -/
theorem _root_.ConvexOn.satisfiesApproxUpperHHOn_zero {D : Set X} {f : X → ℝ} {ρ : ℝ → ℝ}
    (hf : ConvexOn ℝ D f) (hρ : IsProbabilityKernelOn ρ) :
    SatisfiesApproxUpperHHOn ρ (∫ t in Icc (0 : ℝ) 1, t * ρ t) 0 D f := by
  have hint : ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y) * ρ t) (Icc 0 1) volume := by
    intro x hx y hy
    have hg := convexOn_Icc_segment hf hx hy
    obtain ⟨M, hM⟩ := bdd_Icc_of_convexOn hg
    exact integrableOn_Icc_mul_of_bdd (aestronglyMeasurable_Icc_of_convexOn hg) hM hρ.1
  refine ⟨hint, fun x hx y hy ↦ ?_⟩
  have hmono : ∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y) * ρ t ≤
      ∫ t in Icc (0 : ℝ) 1, (f x * t + f y * (1 - t)) * ρ t := by
    refine setIntegral_mono_on (hint hx hy) (integrableOn_affine_mul_kernel hρ (f x) (f y))
      measurableSet_Icc fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (hρ.2.1 t ht)
    have h := hf.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at h; linarith
  rw [setIntegral_affine_mul_kernel hρ (f x) (f y)] at hmono
  simpa only [Pi.zero_apply, add_zero] using hmono

/-- **Niculescu–Persson lower converse**: on a convex set `D` in a real vector space, a segment
upper semicontinuous function satisfying the exact lower Hermite–Hadamard inequality (`αH = 0`)
is convex. -/
theorem SatisfiesApproxLowerHHOn.convexOn_of_zero {D : Set X} {f : X → ℝ}
    (hL : SatisfiesApproxLowerHHOn 0 D f) (hD : Convex ℝ D)
    (husc : IsSegmentUpperSemicontinuousOn D f) :
    ConvexOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set g : ℝ → ℝ := fun t ↦ f (t • x + (1 - t) • y)
  set c : ℝ → ℝ := fun t ↦ g t + (-t * f x - (1 - t) * f y)
  have hc_usc : UpperSemicontinuousOn c (Icc (0 : ℝ) 1) :=
    (husc hx hy).add (Continuous.continuousOn (by fun_prop)).upperSemicontinuousOn
  have hc0 : c 0 = 0 := by simp [c, g]
  have hc1 : c 1 = 0 := by simp [c, g]
  suffices hle : ∀ u ∈ Icc (0 : ℝ) 1, c u ≤ 0 by
    have hca := hle a ⟨ha, by linarith⟩
    have hb_eq : b = 1 - a := by linarith
    simp only [c, g, smul_eq_mul, hb_eq] at hca ⊢; linarith
  by_contra! ⟨u, hu, hcu⟩
  obtain ⟨v, hv, hmax⟩ := hc_usc.exists_isMaxOn ⟨u, hu⟩ isCompact_Icc
  rw [isMaxOn_iff] at hmax
  obtain ⟨t₀, ⟨ht₀, ht₀v : c v ≤ c t₀⟩, hleast⟩ :=
    (hc_usc.isCompact_inter_preimage_Ici isCompact_Icc (c v)).exists_isLeast ⟨v, hv, le_rfl⟩
  have hM : 0 < c v := hcu.trans_le (hmax _ hu)
  have ht₀0 : 0 < t₀ := ht₀.1.lt_of_ne (by rintro rfl; linarith)
  have ht₀1 : t₀ < 1 := ht₀.2.lt_of_ne (by rintro rfl; linarith)
  set δ := min t₀ (1 - t₀)
  have hδ : 0 < δ := lt_min ht₀0 (by linarith)
  have hδl : δ ≤ t₀ := min_le_left _ _
  have hδr : δ ≤ 1 - t₀ := min_le_right _ _
  set y' := (t₀ - δ) • x + (1 - (t₀ - δ)) • y
  set x' := (t₀ + δ) • x + (1 - (t₀ + δ)) • y
  have hx' : x' ∈ D := segment_mem_of_convex hD hx hy ⟨by linarith, by linarith⟩
  have hy' : y' ∈ D := segment_mem_of_convex hD hx hy ⟨by linarith, by linarith⟩
  set φ : ℝ → ℝ := fun t ↦ t * (t₀ + δ) + (1 - t) * (t₀ - δ)
  have hseg : ∀ t : ℝ, t • x' + (1 - t) • y' = φ t • x + (1 - φ t) • y := fun t ↦
    segment_comp_affine x y (t₀ - δ) (t₀ + δ) t
  have hmid_x'y' : (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • y' = t₀ • x + (1 - t₀) • y := by
    simp only [x', y']; module
  have hhh := hL.2 hx' hy'
  simp only [Pi.zero_apply, add_zero, hseg, hmid_x'y'] at hhh
  have hgφ : IntegrableOn (fun t : ℝ ↦ g (φ t)) (Icc (0 : ℝ) 1) volume := by
    simpa only [g, φ, hseg] using hL.1 hx' hy'
  have haff : IntegrableOn (fun t : ℝ ↦ -φ t * f x - (1 - φ t) * f y) (Icc (0 : ℝ) 1) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hφ_int : IntegrableOn (fun t : ℝ ↦ c (φ t)) (Icc (0 : ℝ) 1) volume := hgφ.add haff
  have haff_eval : ∫ t in Icc (0 : ℝ) 1, (-φ t * f x - (1 - φ t) * f y) =
      -t₀ * f x - (1 - t₀) * f y := by
    rw [show (fun t : ℝ ↦ -φ t * f x - (1 - φ t) * f y) =
      fun t ↦ (2 * δ * (f y - f x)) * t + (-(t₀ - δ) * f x - (1 - (t₀ - δ)) * f y) by
        ext t; simp only [φ]; ring, setIntegral_Icc_affine]
    ring
  have hc_int_ge : c t₀ ≤ ∫ t in Icc (0 : ℝ) 1, c (φ t) := by
    have hadd := integral_add hgφ haff
    simp only [c, g] at hadd ⊢; rw [hadd, haff_eval]; linarith
  set d : ℝ → ℝ := fun t ↦ c v - c (φ t)
  have hd_int : IntegrableOn d (Icc (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hφ_int
  have hd_nn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] d := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact sub_nonneg.mpr (hmax _ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩)
  have hsupp : Ioo (0 : ℝ) (1 / 2) ⊆ Function.support d ∩ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have hφ_mem : φ t ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hφ_lt : φ t < t₀ := by simp only [φ]; nlinarith [ht.2, hδ]
    exact ⟨ne_of_gt (sub_pos.mpr (lt_of_not_ge fun hge ↦ by linarith [hleast ⟨hφ_mem, hge⟩])),
      ⟨ht.1.le, by linarith [ht.2]⟩⟩
  have hd_pos : 0 < ∫ t in Icc (0 : ℝ) 1, d t :=
    (setIntegral_pos_iff_support_of_nonneg_ae hd_nn hd_int).mpr <|
      lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num))
        (measure_mono hsupp)
  have hd_eval : ∫ t in Icc (0 : ℝ) 1, d t = c v - ∫ t in Icc (0 : ℝ) 1, c (φ t) := by
    rw [integral_sub (integrableOn_const (hs := measure_Icc_lt_top.ne)) hφ_int,
      setIntegral_Icc_eq_intervalIntegral, intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-- **Niculescu–Persson weighted upper converse**: on a convex set `D` in a real vector space, a
segment lower semicontinuous function satisfying the exact weighted upper Hermite–Hadamard
inequality (`αH = 0`) for a probability kernel `ρ` with barycenter `m` is convex. -/
theorem SatisfiesApproxUpperHHOn.convexOn_of_zero {D : Set X} {f : X → ℝ} {ρ : ℝ → ℝ} {m : ℝ}
    (hU : SatisfiesApproxUpperHHOn ρ m 0 D f) (hD : Convex ℝ D)
    (hρ : IsProbabilityKernelOn ρ) (hm : m = ∫ t in Icc (0 : ℝ) 1, t * ρ t)
    (hlsc : IsSegmentLowerSemicontinuousOn D f) :
    ConvexOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a₀ b₀ ha₀ hb₀ hab₀ ↦ ?_⟩
  set g : ℝ → ℝ := fun t ↦ f (t • x + (1 - t) • y)
  set c : ℝ → ℝ := fun t ↦ g t + (-t * f x - (1 - t) * f y)
  have hc_lsc : LowerSemicontinuousOn c (Icc (0 : ℝ) 1) :=
    (hlsc hx hy).add (Continuous.continuousOn (by fun_prop)).lowerSemicontinuousOn
  have hc0 : c 0 = 0 := by simp [c, g]
  have hc1 : c 1 = 0 := by simp [c, g]
  suffices hle : ∀ u ∈ Icc (0 : ℝ) 1, c u ≤ 0 by
    have hca := hle a₀ ⟨ha₀, by linarith⟩
    have hb_eq : b₀ = 1 - a₀ := by linarith
    simp only [c, g, smul_eq_mul, hb_eq] at hca ⊢; linarith
  by_contra! ⟨u, hu, hcu⟩
  obtain ⟨a, ⟨ha0, ha_lt⟩, hca_le, hposL⟩ := exists_left_zero_le_of_lsc hc_lsc hc0 hu hcu
  have hc'_lsc : LowerSemicontinuousOn (fun t : ℝ ↦ c (1 - t)) (Icc (0 : ℝ) 1) :=
    hc_lsc.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩)
  obtain ⟨a', ⟨ha'0, ha'_lt⟩, hca'_le, hposR⟩ := exists_left_zero_le_of_lsc hc'_lsc
    (by simpa using hc1) ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩ (by simpa using hcu)
  set b := 1 - a'
  have hb_le1 : b ≤ 1 := by linarith
  have hu_lt_b : u < b := by linarith
  have hcb_le : c b ≤ 0 := hca'_le
  have hpos_ab : ∀ t ∈ Ioo a b, 0 < c t := fun t ht ↦ by
    rcases lt_trichotomy t u with htu | rfl | hut
    · exact hposL t ⟨ht.1, htu⟩
    · exact hcu
    · simpa [sub_sub_cancel] using hposR (1 - t) ⟨by linarith [ht.2], by linarith⟩
  set x' := b • x + (1 - b) • y
  set y' := a • x + (1 - a) • y
  have hx' : x' ∈ D := segment_mem_of_convex hD hx hy ⟨hu.1.trans hu_lt_b.le, hb_le1⟩
  have hy' : y' ∈ D := segment_mem_of_convex hD hx hy ⟨ha0, ha_lt.le.trans hu.2⟩
  set φ : ℝ → ℝ := fun t ↦ t * b + (1 - t) * a
  have hseg : ∀ t : ℝ, t • x' + (1 - t) • y' = φ t • x + (1 - φ t) • y := fun t ↦
    segment_comp_affine x y a b t
  have hhh := hU.2 hx' hy'
  simp only [Pi.zero_apply, add_zero, hseg] at hhh
  have hgφ_int : IntegrableOn (fun t : ℝ ↦ g (φ t) * ρ t) (Icc (0 : ℝ) 1) volume := by
    simpa only [g, φ, hseg] using hU.1 hx' hy'
  set A := -b * f x - (1 - b) * f y
  set B := -a * f x - (1 - a) * f y
  have haff_int := integrableOn_affine_mul_kernel hρ A B
  set h : ℝ → ℝ := fun t ↦ c (φ t) * ρ t
  have hh_eq : h = fun t : ℝ ↦ g (φ t) * ρ t + (A * t + B * (1 - t)) * ρ t := by
    ext t; simp only [h, c, φ, A, B]; ring
  have hh_int : IntegrableOn h (Icc (0 : ℝ) 1) volume := by
    rw [hh_eq]; exact hgφ_int.add haff_int
  have hh_le : ∫ t in Icc (0 : ℝ) 1, h t ≤ 0 := by
    have hadd := integral_add hgφ_int haff_int
    rw [setIntegral_affine_mul_kernel hρ A B, ← hm] at hadd
    have hm_mem := hm ▸ hρ.barycenter_mem_Icc
    have hcomb : m * c b + (1 - m) * c a ≤ 0 := by nlinarith [hm_mem.1, hm_mem.2, hca_le, hcb_le]
    simp only [c, g, A, B] at hadd hcomb
    rw [hh_eq]; linarith
  have hIoo_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hφ_ab : φ t ∈ Ioo a b := by
      have hab : a < b := ha_lt.trans hu_lt_b
      exact ⟨by simp only [φ]; nlinarith [ht.1, hab], by simp only [φ]; nlinarith [ht.2, hab]⟩
    exact mul_nonneg (hpos_ab _ hφ_ab).le (hρ.2.1 t (Ioo_subset_Icc_self ht))
  have hρ_pos_meas : 0 < volume (Function.support ρ ∩ Ioo (0 : ℝ) 1) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hρ.1.mono_set Ioo_subset_Icc_self)).mp ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hρ.2.1 t (Ioo_subset_Icc_self ht)
    · rw [setIntegral_congr_set Ioo_ae_eq_Icc, hρ.2.2]; exact zero_lt_one
  have hsupp_sub : Function.support ρ ∩ Ioo (0 : ℝ) 1 ⊆ Function.support h ∩ Ioo (0 : ℝ) 1 :=
    fun t ⟨hρt, ht⟩ ↦ by
      have hab : a < b := ha_lt.trans hu_lt_b
      have hφ_ab : φ t ∈ Ioo a b :=
        ⟨by simp only [φ]; nlinarith [ht.1, hab], by simp only [φ]; nlinarith [ht.2, hab]⟩
      exact ⟨mul_ne_zero (hpos_ab _ hφ_ab).ne' hρt, ht⟩
  have hh_pos : 0 < ∫ t in Icc (0 : ℝ) 1, h t := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
    exact (setIntegral_pos_iff_support_of_nonneg_ae hIoo_nn
      (hh_int.mono_set Ioo_subset_Icc_self)).mpr
      (lt_of_lt_of_le hρ_pos_meas (measure_mono hsupp_sub))
  linarith

/-- A segment upper semicontinuous function on a convex set `D` is convex if and only if it
satisfies the exact lower Hermite–Hadamard inequality (`αH = 0`). -/
theorem convexOn_iff_satisfiesApproxLowerHHOn_zero {D : Set X} {f : X → ℝ}
    (hD : Convex ℝ D) (husc : IsSegmentUpperSemicontinuousOn D f) :
    ConvexOn ℝ D f ↔ SatisfiesApproxLowerHHOn 0 D f :=
  ⟨fun hf ↦ hf.satisfiesApproxLowerHHOn_zero, fun hL ↦ hL.convexOn_of_zero hD husc⟩

/-- A segment lower semicontinuous function on a convex set `D` is convex if and only if it
satisfies the exact weighted upper Hermite–Hadamard inequality (`αH = 0`) for a probability
kernel `ρ` with barycenter `m`. -/
theorem convexOn_iff_satisfiesApproxUpperHHOn_zero {D : Set X} {f : X → ℝ} {ρ : ℝ → ℝ} {m : ℝ}
    (hD : Convex ℝ D) (hρ : IsProbabilityKernelOn ρ)
    (hm : m = ∫ t in Icc (0 : ℝ) 1, t * ρ t) (hlsc : IsSegmentLowerSemicontinuousOn D f) :
    ConvexOn ℝ D f ↔ SatisfiesApproxUpperHHOn ρ m 0 D f :=
  ⟨fun hf ↦ hm ▸ hf.satisfiesApproxUpperHHOn_zero hρ,
   fun hU ↦ hU.convexOn_of_zero hD hρ hm hlsc⟩

end ClassicalHHAndConverses

/-! ### Segment boundedness and weighted integrability of `αJ`-Jensen convex functions -/

section ApproxJensenRegularity

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A hemiintegrable `αJ`-Jensen convex function on a convex set `D` with radially bounded `αJ`
on `D - D` is bounded above on every closed segment in `D`. -/
theorem IsApproxJensenConvexOn.bddAbove_segment_of_isHemiintegrableOn
    {αJ : X → ℝ} {D : Set X} {f : X → ℝ} (hD : Convex ℝ D)
    (hJ : IsApproxJensenConvexOn αJ D f) (hint : IsHemiintegrableOn D f)
    (hbdd : IsRadiallyBoundedOn (D - D) αJ) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    BddAbove ((fun t : ℝ ↦ f (t • x + (1 - t) • y)) '' Icc 0 1) := by
  obtain ⟨M₁, hM₁⟩ := hbdd ⟨x, hx, y, hy, rfl⟩
  obtain ⟨M₂, hM₂⟩ := hbdd ⟨y, hy, x, hx, rfl⟩
  set M := max (max M₁ M₂) 0
  refine bddAbove_Icc_of_integrableOn_of_approxMidpoint (M := M) (le_max_right _ _) (hint hx hy) ?_
  intro s hs t ht
  have hmid := hJ (segment_mem_of_convex hD hx hy hs) (segment_mem_of_convex hD hx hy ht)
  rw [segment_midpoint_eq, segment_sub_eq] at hmid
  have hα : αJ ((s - t) • (x - y)) ≤ M := by
    rcases le_total t s with hts | hst
    · exact ((le_abs_self _).trans
        (hM₁ (s - t) ⟨sub_nonneg.mpr hts, by linarith [hs.2, ht.1]⟩)).trans
        ((le_max_left M₁ M₂).trans (le_max_left _ _))
    · rw [show (s - t) • (x - y) = (t - s) • (y - x) by module]
      exact ((le_abs_self _).trans
        (hM₂ (t - s) ⟨sub_nonneg.mpr hst, by linarith [ht.2, hs.1]⟩)).trans
        ((le_max_right M₁ M₂).trans (le_max_left _ _))
  linarith

/-- An `αJ`-Jensen convex function on a convex set `D` with radially bounded `αJ` on `D - D` that is
bounded above on a closed segment in `D` is also bounded below on that segment. -/
theorem IsApproxJensenConvexOn.bddBelow_segment_of_bddAbove
    {αJ : X → ℝ} {D : Set X} {f : X → ℝ} (hD : Convex ℝ D)
    (hJ : IsApproxJensenConvexOn αJ D f) (hbdd : IsRadiallyBoundedOn (D - D) αJ)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D)
    (hup : BddAbove ((fun t : ℝ ↦ f (t • x + (1 - t) • y)) '' Icc 0 1)) :
    BddBelow ((fun t : ℝ ↦ f (t • x + (1 - t) • y)) '' Icc 0 1) := by
  obtain ⟨B, hB⟩ := hup
  obtain ⟨M, hM⟩ := hbdd ⟨x, hx, y, hy, rfl⟩
  refine ⟨2 * f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - B - 2 * M, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hu := segment_mem_of_convex hD hx hy ht
  have hv := segment_mem_of_convex hD hx hy h1t
  have hB' : f ((1 - t) • x + (1 - (1 - t)) • y) ≤ B := hB ⟨1 - t, h1t, rfl⟩
  rcases le_total (1 / 2 : ℝ) t with hge | hle
  · have hmid := hJ hu hv
    rw [segment_midpoint_eq, segment_sub_eq, show (t + (1 - t)) / 2 = 1 / 2 by ring,
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, show t - (1 - t) = 2 * t - 1 by ring] at hmid
    have hα := (le_abs_self _).trans (hM (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩)
    linarith
  · have hmid := hJ hv hu
    rw [segment_midpoint_eq, segment_sub_eq, show ((1 - t) + t) / 2 = 1 / 2 by ring,
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, show (1 - t) - t = 1 - 2 * t by ring] at hmid
    have hα := (le_abs_self _).trans (hM (1 - 2 * t) ⟨by linarith, by linarith [ht.1]⟩)
    linarith

/-- For a hemiintegrable `αJ`-Jensen convex function on a convex set `D` with radially bounded `αJ`
on `D - D`, the segment pullback multiplied by any `L¹([0, 1])` weight `ρ` is integrable. -/
theorem IsApproxJensenConvexOn.integrableOn_segment_mul_of_isHemiintegrableOn
    {αJ : X → ℝ} {D : Set X} {f : X → ℝ} {ρ : ℝ → ℝ} (hD : Convex ℝ D)
    (hJ : IsApproxJensenConvexOn αJ D f) (hint : IsHemiintegrableOn D f)
    (hbdd : IsRadiallyBoundedOn (D - D) αJ) (hρ : IntegrableOn ρ (Icc 0 1) volume)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y) * ρ t) (Icc 0 1) volume := by
  have hup := hJ.bddAbove_segment_of_isHemiintegrableOn hD hint hbdd hx hy
  obtain ⟨L, hL⟩ := hJ.bddBelow_segment_of_bddAbove hD hbdd hx hy hup
  obtain ⟨U, hU⟩ := hup
  exact integrableOn_Icc_mul_of_bdd (M := max |U| |L|) (hint hx hy).aestronglyMeasurable
    (fun t ht ↦ abs_le_max_abs (hL ⟨t, ht, rfl⟩) (hU ⟨t, ht, rfl⟩)) hρ

/-- Every segment upper semicontinuous `αJ`-Jensen convex function on a convex set `D` with
radially bounded `αJ` on `D - D` is hemiintegrable on `D`. -/
theorem IsApproxJensenConvexOn.isHemiintegrableOn_of_isSegmentUpperSemicontinuousOn
    {αJ : X → ℝ} {D : Set X} {f : X → ℝ} (hD : Convex ℝ D)
    (hJ : IsApproxJensenConvexOn αJ D f) (husc : IsSegmentUpperSemicontinuousOn D f)
    (hbdd : IsRadiallyBoundedOn (D - D) αJ) :
    IsHemiintegrableOn D f := fun x hx y hy ↦ by
  have hup := husc.bddAbove_segment hx hy
  obtain ⟨L, hL⟩ := hJ.bddBelow_segment_of_bddAbove hD hbdd hx hy hup
  obtain ⟨U, hU⟩ := hup
  have hmeas : Measurable ((Icc (0 : ℝ) 1).domRestrict fun t : ℝ ↦ f (t • x + (1 - t) • y)) :=
    (upperSemicontinuous_restrict_iff.mpr (husc hx hy)).measurable
  exact integrableOn_Icc_of_aestronglyMeasurable_of_bdd (M := max |U| |L|)
    (aestronglyMeasurable_of_domRestrict_measurable hmeas)
    (fun t ht ↦ abs_le_max_abs (hL ⟨t, ht, rfl⟩) (hU ⟨t, ht, rfl⟩))

/-- For a segment upper semicontinuous `αJ`-Jensen convex function on a convex set `D` with
radially bounded `αJ` on `D - D`, the segment pullback multiplied by any `L¹([0, 1])` weight `ρ`
is integrable. -/
theorem IsApproxJensenConvexOn.integrableOn_segment_mul_of_isSegmentUpperSemicontinuousOn
    {αJ : X → ℝ} {D : Set X} {f : X → ℝ} {ρ : ℝ → ℝ} (hD : Convex ℝ D)
    (hJ : IsApproxJensenConvexOn αJ D f) (husc : IsSegmentUpperSemicontinuousOn D f)
    (hbdd : IsRadiallyBoundedOn (D - D) αJ) (hρ : IntegrableOn ρ (Icc 0 1) volume)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y) * ρ t) (Icc 0 1) volume :=
  hJ.integrableOn_segment_mul_of_isHemiintegrableOn hD
    (hJ.isHemiintegrableOn_of_isSegmentUpperSemicontinuousOn hD husc hbdd) hbdd hρ hx hy

end ApproxJensenRegularity

/-! ### Repaired `ε`-Hermite–Hadamard implications -/

section EpsConvexHH

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Every hemiintegrable `ε`-convex function on a convex set `D` satisfies the lower
`ε`-Hermite–Hadamard inequality. -/
theorem IsEpsConvexOn.satisfiesApproxLowerHHOn {ε : ℝ} {D : Set X} {f : X → ℝ}
    (hD : Convex ℝ D) (hε : IsEpsConvexOn ε D f) (hint : IsHemiintegrableOn D f) :
    SatisfiesApproxLowerHHOn (fun _ ↦ ε) D f := by
  refine ⟨hint, fun x hx y hy ↦ ?_⟩
  set g : ℝ → ℝ := fun t ↦ f (t • x + (1 - t) • y)
  have hg1 : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * g t) (Icc (0 : ℝ) 1) volume :=
    (hint hx hy).const_mul (1 / 2 : ℝ)
  have hg2 : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * g (1 - t)) (Icc (0 : ℝ) 1) volume :=
    (integrableOn_Icc_comp_one_sub (hint hx hy)).const_mul (1 / 2 : ℝ)
  have hg12 : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * g t + (1 / 2 : ℝ) * g (1 - t))
      (Icc (0 : ℝ) 1) volume := hg1.add hg2
  have hεc : IntegrableOn (fun _ : ℝ ↦ ε) (Icc (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hmono : ∫ _ in Icc (0 : ℝ) 1, f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
      ∫ t in Icc (0 : ℝ) 1, (((1 / 2 : ℝ) * g t + (1 / 2 : ℝ) * g (1 - t)) + ε) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hg12.add hεc) measurableSet_Icc fun t ht ↦ ?_
    have hu := segment_mem_of_convex hD hx hy ht
    have hv := segment_mem_of_convex hD hx hy (t := 1 - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    have hmid := hε hu hv (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hmid_pt : (1 / 2 : ℝ) • (t • x + (1 - t) • y) +
        (1 - 1 / 2 : ℝ) • ((1 - t) • x + (1 - (1 - t)) • y) =
        (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by module
    rw [hmid_pt, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hmid
    exact hmid
  have hlhs : ∫ _ in Icc (0 : ℝ) 1, f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by rw [setIntegral_Icc_eq_intervalIntegral]; simp
  rw [hlhs, integral_add hg12 hεc, integral_add hg1 hg2, integral_const_mul, integral_const_mul,
    setIntegral_Icc_comp_one_sub g, setIntegral_Icc_eq_intervalIntegral (fun _ ↦ ε),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- Every hemiintegrable `ε`-convex function on `D` satisfies the unweighted upper
`ε`-Hermite–Hadamard inequality (`ρ = 1`, `m = 1 / 2`). -/
theorem IsEpsConvexOn.satisfiesApproxUpperHHOn {ε : ℝ} {D : Set X} {f : X → ℝ}
    (hε : IsEpsConvexOn ε D f) (hint : IsHemiintegrableOn D f) :
    SatisfiesApproxUpperHHOn (fun _ ↦ 1) (1 / 2) (fun _ ↦ ε) D f := by
  refine ⟨fun x hx y hy ↦ by simpa only [mul_one] using hint hx hy, fun x hx y hy ↦ ?_⟩
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ t * f x + (1 - t) * f y + ε) (Icc (0 : ℝ) 1) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hmono : ∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y) * 1 ≤
      ∫ t in Icc (0 : ℝ) 1, (t * f x + (1 - t) * f y + ε) :=
    setIntegral_mono_on (by simpa only [mul_one] using hint hx hy) hrhs_int measurableSet_Icc
      fun t ht ↦ by simpa only [mul_one] using hε hx hy ht
  have heval : ∫ t in Icc (0 : ℝ) 1, (t * f x + (1 - t) * f y + ε) =
      (1 / 2 : ℝ) * f x + (1 - 1 / 2) * f y + ε := by
    rw [show (fun t : ℝ ↦ t * f x + (1 - t) * f y + ε) =
      fun t ↦ (f x - f y) * t + (f y + ε) by ext t; ring, setIntegral_Icc_affine]
    ring
  rwa [heval] at hmono

/-- Every hemiintegrable `ε`-convex function on a convex set `D` satisfies the weighted upper
`ε`-Hermite–Hadamard inequality for every probability kernel `ρ` on `[0, 1]`. -/
theorem IsEpsConvexOn.satisfiesApproxUpperHHOn_kernel {ε : ℝ} {D : Set X} {f : X → ℝ} {ρ : ℝ → ℝ}
    (hD : Convex ℝ D) (hε : IsEpsConvexOn ε D f) (hint : IsHemiintegrableOn D f)
    (hρ : IsProbabilityKernelOn ρ) :
    SatisfiesApproxUpperHHOn ρ (∫ t in Icc (0 : ℝ) 1, t * ρ t) (fun _ ↦ ε) D f := by
  have hJ : IsApproxJensenConvexOn (fun _ ↦ ε) D f := fun x hx y hy ↦ by
    have h := hε hx hy (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h; linarith
  have hmul_int : ∀ ⦃x : X⦄, x ∈ D → ∀ ⦃y : X⦄, y ∈ D →
      IntegrableOn (fun t : ℝ ↦ f (t • x + (1 - t) • y) * ρ t) (Icc 0 1) volume := fun _ hx _ hy ↦
    hJ.integrableOn_segment_mul_of_isHemiintegrableOn hD hint
      (fun _ _ ↦ ⟨|ε|, fun _ _ ↦ le_rfl⟩) hρ.1 hx hy
  refine ⟨hmul_int, fun x hx y hy ↦ ?_⟩
  have haff := integrableOn_affine_mul_kernel hρ (f x) (f y)
  have hερ : IntegrableOn (fun t : ℝ ↦ ε * ρ t) (Icc (0 : ℝ) 1) volume := hρ.1.const_mul ε
  have hmono : ∫ t in Icc (0 : ℝ) 1, f (t • x + (1 - t) • y) * ρ t ≤
      ∫ t in Icc (0 : ℝ) 1, ((f x * t + f y * (1 - t)) * ρ t + ε * ρ t) := by
    refine setIntegral_mono_on (hmul_int hx hy) (haff.add hερ) measurableSet_Icc fun t ht ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hε hx hy ht) (hρ.2.1 t ht)
    linarith
  rw [integral_add haff hερ, setIntegral_affine_mul_kernel hρ (f x) (f y),
    integral_const_mul, hρ.2.2] at hmono
  linarith

end EpsConvexHH

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private lemma setIntegral_neg_one_sub_sq :
    ∫ t in Icc (0 : ℝ) 1, -((1 - t) ^ 2) = -(1 / 3 : ℝ) := by
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) 1, integral_pow]
  norm_num

/-- Positive witness: `x ↦ x ^ 2` is `0`-Jensen convex on `[0, 1]`. -/
theorem isApproxJensenConvexOn_sq_witness :
    IsApproxJensenConvexOn (0 : ℝ → ℝ) (Icc (0 : ℝ) 1) (fun x : ℝ ↦ x ^ 2) := fun x _ y _ ↦ by
  simp only [smul_eq_mul, Pi.zero_apply, add_zero]; nlinarith [sq_nonneg (x - y)]

/-- Negative witness: `x ↦ -x ^ 2` is not `0`-Jensen convex on `[0, 1]`. -/
theorem not_isApproxJensenConvexOn_neg_sq_witness :
    ¬ IsApproxJensenConvexOn (0 : ℝ → ℝ) (Icc (0 : ℝ) 1) (fun x : ℝ ↦ -(x ^ 2)) := fun h ↦ by
  have h01 := h (x := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ (y := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
  simp only [smul_eq_mul, Pi.zero_apply] at h01; norm_num at h01

/-- Positive witness: `t ↦ 2 * t` is a non-constant probability kernel on `[0, 1]`. -/
theorem isProbabilityKernelOn_two_mul_witness : IsProbabilityKernelOn (fun t : ℝ ↦ 2 * t) := by
  refine ⟨(Continuous.continuousOn (by fun_prop)).integrableOn_Icc,
    fun t ht ↦ by linarith [ht.1], ?_⟩
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Negative witness: the constant function `2` is not a probability kernel on `[0, 1]`. -/
theorem not_isProbabilityKernelOn_const_two_witness :
    ¬ IsProbabilityKernelOn (fun _ : ℝ ↦ (2 : ℝ)) := fun h ↦ by
  have hi := h.2.2
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral.integral_const, smul_eq_mul] at hi
  norm_num at hi

/-- Negative witness: `t ↦ 2 * t` is a probability kernel on `[0, 1]` that is not Fejér. -/
theorem not_isFejerKernelOn_two_mul_witness : ¬ IsFejerKernelOn (fun t : ℝ ↦ 2 * t) := fun h ↦ by
  have h0 := h.2 0 ⟨le_rfl, zero_le_one⟩; norm_num at h0

/-- Positive witness: `x ↦ x ^ 2` satisfies the exact lower Hermite–Hadamard inequality on
`[0, 1]`. -/
theorem satisfiesApproxLowerHHOn_sq_witness :
    SatisfiesApproxLowerHHOn (0 : ℝ → ℝ) (Icc (0 : ℝ) 1) (fun x : ℝ ↦ x ^ 2) :=
  ((convexOn_pow 2).subset Icc_subset_Ici_self (convex_Icc 0 1)).satisfiesApproxLowerHHOn_zero

/-- Negative witness: `x ↦ -x ^ 2` does not satisfy the exact lower Hermite–Hadamard inequality
on `[0, 1]`. -/
theorem not_satisfiesApproxLowerHHOn_neg_sq_witness :
    ¬ SatisfiesApproxLowerHHOn (0 : ℝ → ℝ) (Icc (0 : ℝ) 1) (fun x : ℝ ↦ -(x ^ 2)) := fun h ↦ by
  have h01 := h.2 (x := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ (y := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Pi.zero_apply, add_zero] at h01
  rw [setIntegral_neg_one_sub_sq] at h01; norm_num at h01

/-- Positive witness: `x ↦ x ^ 2` satisfies the exact unweighted upper Hermite–Hadamard inequality
on `[0, 1]`. -/
theorem satisfiesApproxUpperHHOn_sq_witness :
    SatisfiesApproxUpperHHOn (fun _ ↦ 1) (1 / 2) (0 : ℝ → ℝ) (Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ x ^ 2) := by
  have h := ((convexOn_pow 2).subset Icc_subset_Ici_self
    (convex_Icc 0 1)).satisfiesApproxUpperHHOn_zero isProbabilityKernelOn_const_one
  rwa [isFejerKernelOn_const_one.barycenter_eq_half] at h

/-- Negative witness: `x ↦ -x ^ 2` does not satisfy the exact unweighted upper Hermite–Hadamard
inequality on `[0, 1]`. -/
theorem not_satisfiesApproxUpperHHOn_neg_sq_witness :
    ¬ SatisfiesApproxUpperHHOn (fun _ ↦ 1) (1 / 2) (0 : ℝ → ℝ) (Icc (0 : ℝ) 1)
      (fun x : ℝ ↦ -(x ^ 2)) := fun h ↦ by
  have h01 := h.2 (x := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ (y := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Pi.zero_apply, add_zero] at h01
  rw [setIntegral_neg_one_sub_sq] at h01; norm_num at h01

end Witnesses

end Convex
