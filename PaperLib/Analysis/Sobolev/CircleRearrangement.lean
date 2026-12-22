/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Periodic Symmetric Decreasing Rearrangement on the Circle

Symmetric decreasing rearrangement on the fundamental domain $[-\pi, \pi]$, extended evenly and
$2\pi$-periodically to $\mathbb{R}$. All results are proved unconditionally under standard Lean
axioms.

## Main declarations

* `MeasureTheory.exists_mem_Icc_neg_pi_pi_sub_two_pi_mul`: reduction of any real number modulo
  $2\pi$ into $[-\pi, \pi]$.
* `MeasureTheory.even_periodic_eq_arccos_cos`: any even $2\pi$-periodic function factors through
  $x \mapsto \arccos(\cos x)$.
* `MeasureTheory.periodicSymmRearr`: periodic symmetric decreasing rearrangement on $[-\pi, \pi]$,
  extended evenly and $2\pi$-periodically to $\mathbb{R}$.
* `MeasureTheory.periodicSymmRearr_def`, `MeasureTheory.periodicSymmRearr_eq_of_mem_Icc`,
  `MeasureTheory.periodicSymmRearr_eq_of_mem_Ioo`, `MeasureTheory.periodicSymmRearr_neg`,
  `MeasureTheory.periodicSymmRearr_add_two_pi`, `MeasureTheory.periodicSymmRearr_periodic`,
  `MeasureTheory.periodicSymmRearr_antitoneOn`, `MeasureTheory.periodicSymmRearr_zero`,
  `MeasureTheory.periodicSymmRearr_pi`, `MeasureTheory.periodicSymmRearr_continuous`,
  `MeasureTheory.periodicSymmRearr_equimeasurable`, `MeasureTheory.integral_sq_periodicSymmRearr`,
  `MeasureTheory.periodicSymmRearr_eq_self_of_even_antitone`,
  `MeasureTheory.periodicSymmRearr_eq_of_approx_equimeasurable`.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Real Set Topology
open scoped ENNReal

section PeriodicReduction

private theorem zero_mem_Icc_neg_pi_pi : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
  ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

private theorem Icc_neg_pi_pi_nonempty : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
  ⟨0, zero_mem_Icc_neg_pi_pi⟩

private theorem volume_Icc_neg_pi_pi :
    volume (Set.Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]

private theorem arccos_cos_eq_abs {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.arccos (Real.cos x) = |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, Real.arccos_cos h hx.2]
  · rw [abs_of_neg h, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [hx.1])]

private theorem arccos_cos_mem_Icc (x : ℝ) :
    Real.arccos (Real.cos x) ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Every real number `x` can be shifted by an integer multiple of `2 * π` into `[-π, π]`. -/
theorem exists_mem_Icc_neg_pi_pi_sub_two_pi_mul (x : ℝ) :
    ∃ k : ℤ, x - 2 * Real.pi * k ∈ Set.Icc (-Real.pi) Real.pi := by
  set k : ℤ := round (x / (2 * Real.pi))
  refine ⟨k, abs_le.mp ?_⟩
  have htwo_pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hround := abs_sub_round (x / (2 * Real.pi))
  have hmul : |x / (2 * Real.pi) - (k : ℝ)| * (2 * Real.pi) ≤ (1 / 2) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right hround htwo_pi.le
  have hrew : |x / (2 * Real.pi) - (k : ℝ)| * (2 * Real.pi) = |x - 2 * Real.pi * k| := by
    calc |x / (2 * Real.pi) - (k : ℝ)| * (2 * Real.pi)
        = |x / (2 * Real.pi) - (k : ℝ)| * |2 * Real.pi| := by rw [abs_of_pos htwo_pi]
      _ = |(x / (2 * Real.pi) - (k : ℝ)) * (2 * Real.pi)| := (abs_mul _ _).symm
      _ = |x - 2 * Real.pi * k| := by
          rw [sub_mul, div_mul_cancel₀ _ htwo_pi.ne', mul_comm (k : ℝ)]
  linarith

/-- Any even `2π`-periodic function factors through `x ↦ arccos (cos x)`. -/
theorem even_periodic_eq_arccos_cos {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi))
    (heven : ∀ x, f (-x) = f x) (x : ℝ) :
    f x = f (Real.arccos (Real.cos x)) := by
  obtain ⟨k, hr_mem⟩ := exists_mem_Icc_neg_pi_pi_sub_two_pi_mul x
  set r := x - 2 * Real.pi * k
  have hx_eq : x = r + (k : ℝ) * (2 * Real.pi) := by
    simp only [r]
    ring
  have hfx : f x = f r := by
    rw [hx_eq]
    exact hper.int_mul k r
  have hcos : Real.cos x = Real.cos r := by
    rw [hx_eq]
    exact Real.cos_periodic.int_mul k r
  rw [hfx, hcos, arccos_cos_eq_abs hr_mem]
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, heven]

end PeriodicReduction

/-! ### Periodic symmetric decreasing rearrangement -/

section PeriodicSymmRearr

/-- The periodic symmetric decreasing rearrangement of a real-valued function on `[-π, π]`,
extended evenly and `2π`-periodically to `ℝ`. -/
def periodicSymmRearr (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {t : ℝ | sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ t ∧
    volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤
      ENNReal.ofReal (2 * Real.arccos (Real.cos x))}

/-- Unfolding formula for `periodicSymmRearr`. -/
theorem periodicSymmRearr_def (f : ℝ → ℝ) (x : ℝ) :
    periodicSymmRearr f x =
      sInf {t : ℝ | sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ t ∧
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤
          ENNReal.ofReal (2 * Real.arccos (Real.cos x))} :=
  (rfl)

/-- Explicit formula for `periodicSymmRearr` on the fundamental domain `[-π, π]`. -/
theorem periodicSymmRearr_eq_of_mem_Icc (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    periodicSymmRearr f x =
      sInf {t : ℝ | sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ t ∧
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤ ENNReal.ofReal (2 * |x|)} := by
  rw [periodicSymmRearr_def, arccos_cos_eq_abs hx]

/-- On the open interval `(-π, π)`, the lower cutoff `sInf (f '' [-π, π]) ≤ t` in
`periodicSymmRearr` is automatic whenever `f` is bounded below on `[-π, π]`. -/
theorem periodicSymmRearr_eq_of_mem_Ioo (f : ℝ → ℝ)
    (hf_bdd : BddBelow (f '' Set.Icc (-Real.pi) Real.pi))
    {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    periodicSymmRearr f x =
      sInf {t : ℝ | volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤
        ENNReal.ofReal (2 * |x|)} := by
  rw [periodicSymmRearr_eq_of_mem_Icc f (Ioo_subset_Icc_self hx)]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hvol
  by_contra ht
  push Not at ht
  have hsub : Set.Icc (-Real.pi) Real.pi ⊆ {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} := by
    intro z hz
    exact ⟨hz, lt_of_lt_of_le ht (csInf_le hf_bdd ⟨z, hz, rfl⟩)⟩
  have hle : volume (Set.Icc (-Real.pi) Real.pi) ≤ ENNReal.ofReal (2 * |x|) :=
    (measure_mono hsub).trans hvol
  rw [volume_Icc_neg_pi_pi] at hle
  have hlt : 2 * |x| < 2 * Real.pi := by
    have : |x| < Real.pi := abs_lt.mpr hx
    linarith
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  linarith

/-- `periodicSymmRearr f` is even. -/
@[simp]
theorem periodicSymmRearr_neg (f : ℝ → ℝ) (x : ℝ) :
    periodicSymmRearr f (-x) = periodicSymmRearr f x := by
  simp only [periodicSymmRearr_def, Real.cos_neg]

/-- `periodicSymmRearr f` is `2π`-periodic. -/
@[simp]
theorem periodicSymmRearr_add_two_pi (f : ℝ → ℝ) (x : ℝ) :
    periodicSymmRearr f (x + 2 * Real.pi) = periodicSymmRearr f x := by
  simp only [periodicSymmRearr_def, Real.cos_add_two_pi]

/-- Periodicity of `periodicSymmRearr f` in `Function.Periodic` form. -/
theorem periodicSymmRearr_periodic (f : ℝ → ℝ) :
    Function.Periodic (periodicSymmRearr f) (2 * Real.pi) :=
  periodicSymmRearr_add_two_pi f

private theorem rearrSet_bddBelow (f : ℝ → ℝ) (r : ℝ) :
    BddBelow {t : ℝ | sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ t ∧
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤ ENNReal.ofReal (2 * r)} :=
  ⟨sInf (f '' Set.Icc (-Real.pi) Real.pi), fun _ ht ↦ ht.1⟩

private theorem rearrSet_nonempty (f : ℝ → ℝ)
    (hf_bdd : BddBelow (f '' Set.Icc (-Real.pi) Real.pi))
    (hf_bdd_above : BddAbove (f '' Set.Icc (-Real.pi) Real.pi)) (r : ℝ) :
    {t : ℝ | sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ t ∧
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤ ENNReal.ofReal (2 * r)}.Nonempty := by
  obtain ⟨M, hM⟩ := hf_bdd_above
  refine ⟨M, ?_, ?_⟩
  · exact (csInf_le hf_bdd ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩).trans
      (hM ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩)
  · have hemp : {z ∈ Set.Icc (-Real.pi) Real.pi | M < f z} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hz
      exact hM ⟨z, hz, rfl⟩
    rw [hemp, measure_empty]
    exact zero_le

/-- `periodicSymmRearr f` is antitone on `[0, π]`. -/
theorem periodicSymmRearr_antitoneOn (f : ℝ → ℝ)
    (hf_bdd : BddBelow (f '' Set.Icc (-Real.pi) Real.pi))
    (hf_bdd_above : BddAbove (f '' Set.Icc (-Real.pi) Real.pi)) :
    AntitoneOn (periodicSymmRearr f) (Set.Icc 0 Real.pi) := by
  intro x hx y hy hxy
  rw [periodicSymmRearr_def, periodicSymmRearr_def,
    Real.arccos_cos hx.1 hx.2, Real.arccos_cos hy.1 hy.2]
  refine csInf_le_csInf (rearrSet_bddBelow f y) (rearrSet_nonempty f hf_bdd hf_bdd_above x) ?_
  intro t ht
  exact ⟨ht.1, ht.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

private theorem periodicSymmRearr_le_sSup {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    periodicSymmRearr f x ≤ sSup (f '' Set.Icc (-Real.pi) Real.pi) := by
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  rw [periodicSymmRearr_def]
  refine csInf_le (rearrSet_bddBelow f _)
    ⟨(csInf_le hcomp.bddBelow ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩).trans
      (le_csSup hcomp.bddAbove ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩), ?_⟩
  have hemp : {z ∈ Set.Icc (-Real.pi) Real.pi | sSup (f '' Set.Icc (-Real.pi) Real.pi) < f z} =
      ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hz
    exact le_csSup hcomp.bddAbove ⟨z, hz, rfl⟩
  rw [hemp, measure_empty]
  exact zero_le

private theorem sInf_le_periodicSymmRearr {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ periodicSymmRearr f x := by
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  rw [periodicSymmRearr_def]
  exact le_csInf (rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove _) (fun _ ht ↦ ht.1)

private theorem measure_superlevel_strictAntiOn {f : ℝ → ℝ} (hf : Continuous f) :
    StrictAntiOn (fun t ↦ volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z})
      (Set.Icc (sInf (f '' Set.Icc (-Real.pi) Real.pi))
        (sSup (f '' Set.Icc (-Real.pi) Real.pi))) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  have hne : (f '' Set.Icc (-Real.pi) Real.pi).Nonempty := Icc_neg_pi_pi_nonempty.image f
  obtain ⟨zmin, hzmin, hfmin⟩ := hcomp.sInf_mem hne
  obtain ⟨zmax, hzmax, hfmax⟩ := hcomp.sSup_mem hne
  let t₀ := (t₁ + t₂) / 2
  have ht₀_eq : t₀ = (t₁ + t₂) / 2 := rfl
  have ht₀_mem : t₀ ∈ Set.Icc (f zmin) (f zmax) := by
    rw [hfmin, hfmax]
    exact ⟨by linarith [ht₁.1], by linarith [ht₂.2]⟩
  obtain ⟨z₀, hz₀, hfz₀⟩ :=
    isPreconnected_Icc.intermediate_value hzmin hzmax hf.continuousOn ht₀_mem
  have hε : 0 < (t₂ - t₁) / 2 := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt ((t₂ - t₁) / 2) hε
  let a := max (-Real.pi) (z₀ - δ / 2)
  let b := min Real.pi (z₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [hz₀.2]⟩,
      ⟨by linarith [hz₀.1], by linarith⟩⟩
  set A := {z ∈ Set.Icc (-Real.pi) Real.pi | t₂ < f z}
  set B := {z ∈ Set.Icc (-Real.pi) Real.pi | t₁ < f z}
  have hAB : A ⊆ B := fun z hz ↦ ⟨hz.1, hlt.trans hz.2⟩
  have hIoo_sub : Set.Ioo a b ⊆ B \ A := by
    intro z hz
    have hzd : dist z z₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha : z₀ - δ / 2 < z := (le_max_right _ _).trans_lt hz.1
      have hb : z < z₀ + δ / 2 := hz.2.trans_le (min_le_right _ _)
      constructor <;> linarith
    have hfdist : |f z - t₀| < (t₂ - t₁) / 2 := by
      simpa [Real.dist_eq, hfz₀] using hball hzd
    rw [abs_lt] at hfdist
    have hzIcc : z ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨(le_max_left _ _).trans hz.1.le, hz.2.le.trans (min_le_left _ _)⟩
    refine ⟨⟨hzIcc, by linarith [hfdist.1, ht₀_eq]⟩, ?_⟩
    simp only [A, Set.mem_ofPred_eq, not_and, not_lt]
    intro _
    linarith [hfdist.2, ht₀_eq]
  have hA_meas : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hf.measurable)
  have hB_meas : MeasurableSet B :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hf.measurable)
  have hA_fin : volume A ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun _ hz ↦ hz.1)
  have hpos : 0 < volume (B \ A) := by
    refine lt_of_lt_of_le ?_ (measure_mono hIoo_sub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hdiff : volume B = volume A + volume (B \ A) := by
    rw [← measure_union disjoint_sdiff_self_right (hB_meas.diff hA_meas),
      Set.union_sdiff_cancel hAB]
  change volume A < volume B
  rw [hdiff]
  exact ENNReal.lt_add_right hA_fin hpos.ne'

/-- At `x = 0`, `periodicSymmRearr f` attains the maximum of `f` on `[-π, π]`. -/
theorem periodicSymmRearr_zero {f : ℝ → ℝ} (hf : Continuous f) :
    periodicSymmRearr f 0 = sSup (f '' Set.Icc (-Real.pi) Real.pi) := by
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  refine le_antisymm (periodicSymmRearr_le_sSup hf 0) ?_
  rw [periodicSymmRearr_def, Real.cos_zero, Real.arccos_one, mul_zero, ENNReal.ofReal_zero]
  refine le_csInf (by simpa using rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove 0) ?_
  intro t ht
  by_contra hlt
  push Not at hlt
  have hM : volume {z ∈ Set.Icc (-Real.pi) Real.pi |
      sSup (f '' Set.Icc (-Real.pi) Real.pi) < f z} = 0 := by
    have hemp : {z ∈ Set.Icc (-Real.pi) Real.pi |
        sSup (f '' Set.Icc (-Real.pi) Real.pi) < f z} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hz
      exact le_csSup hcomp.bddAbove ⟨z, hz, rfl⟩
    rw [hemp, measure_empty]
  have hstrict := measure_superlevel_strictAntiOn hf ⟨ht.1, hlt.le⟩
    ⟨(csInf_le hcomp.bddBelow ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩).trans
      (le_csSup hcomp.bddAbove ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩), le_rfl⟩ hlt
  dsimp only at hstrict
  rw [hM] at hstrict
  exact not_lt_of_ge ht.2 hstrict

/-- At `x = π`, `periodicSymmRearr f` attains the minimum of `f` on `[-π, π]`. -/
theorem periodicSymmRearr_pi {f : ℝ → ℝ} (hf : Continuous f) :
    periodicSymmRearr f Real.pi = sInf (f '' Set.Icc (-Real.pi) Real.pi) := by
  refine le_antisymm ?_ (sInf_le_periodicSymmRearr hf Real.pi)
  rw [periodicSymmRearr_def, Real.cos_pi, Real.arccos_neg_one]
  refine csInf_le (rearrSet_bddBelow f Real.pi) ⟨le_rfl, ?_⟩
  rw [← volume_Icc_neg_pi_pi]
  exact measure_mono fun _ hz ↦ hz.1

private theorem lt_periodicSymmRearr_iff {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ}
    (ht_lo : sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ t) (x : ℝ) :
    t < periodicSymmRearr f x ↔
      ENNReal.ofReal (2 * Real.arccos (Real.cos x)) <
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} := by
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hmem : t ∈ {s : ℝ | sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ s ∧
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | s < f z} ≤
          ENNReal.ofReal (2 * Real.arccos (Real.cos x))} := ⟨ht_lo, hle⟩
    exact not_le_of_gt hlt (csInf_le (rearrSet_bddBelow f _) hmem)
  · intro hvol
    have hunion : {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} =
        ⋃ n : ℕ, {z ∈ Set.Icc (-Real.pi) Real.pi | t + 1 / (n + 1 : ℝ) < f z} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro ⟨hz, hfz⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hfz)
        exact ⟨n, hz, by linarith⟩
      · rintro ⟨n, hz, hfz⟩
        exact ⟨hz, by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]⟩
    have hmono : Monotone fun n : ℕ ↦
        {z ∈ Set.Icc (-Real.pi) Real.pi | t + 1 / (n + 1 : ℝ) < f z} := by
      intro i j hij z ⟨hz, hfz⟩
      have hdiv : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact ⟨hz, by linarith⟩
    rw [hunion, hmono.measure_iUnion] at hvol
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hvol
    have hle : t + 1 / (n + 1 : ℝ) ≤ periodicSymmRearr f x := by
      rw [periodicSymmRearr_def]
      refine le_csInf (rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove _) ?_
      intro s hs
      by_contra hlt
      push Not at hlt
      have hsub : {z ∈ Set.Icc (-Real.pi) Real.pi | t + 1 / (n + 1 : ℝ) < f z} ⊆
          {z ∈ Set.Icc (-Real.pi) Real.pi | s < f z} :=
        fun z ⟨hz, hfz⟩ ↦ ⟨hz, hlt.trans hfz⟩
      exact not_le_of_gt hn ((measure_mono hsub).trans hs.2)
    linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]

/-- The periodic symmetric decreasing rearrangement of a continuous function is continuous. -/
theorem periodicSymmRearr_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (periodicSymmRearr f) := by
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  set m := sInf (f '' Set.Icc (-Real.pi) Real.pi)
  set M := sSup (f '' Set.Icc (-Real.pi) Real.pi)
  set g : ℝ → ℝ := fun r ↦
    sInf {t : ℝ | m ≤ t ∧ volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤
      ENNReal.ofReal (2 * r)}
  have hcomp_eq : periodicSymmRearr f = g ∘ (fun x ↦ Real.arccos (Real.cos x)) := by
    ext x
    rw [Function.comp_apply, periodicSymmRearr_def]
  rw [hcomp_eq]
  have hg_le_M : ∀ r : ℝ, g r ≤ M := by
    intro r
    refine csInf_le (rearrSet_bddBelow f r)
      ⟨(csInf_le hcomp.bddBelow ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩).trans
        (le_csSup hcomp.bddAbove ⟨0, zero_mem_Icc_neg_pi_pi, rfl⟩), ?_⟩
    have hemp : {z ∈ Set.Icc (-Real.pi) Real.pi | M < f z} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hz
      exact le_csSup hcomp.bddAbove ⟨z, hz, rfl⟩
    rw [hemp, measure_empty]
    exact zero_le
  have hg_cont : ContinuousOn g (Set.Icc 0 Real.pi) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    have hgr_ge : m ≤ g r :=
      le_csInf (rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove r) (fun _ ht ↦ ht.1)
    have hupper : ∃ δ₁ > 0, ∀ r' ∈ Set.Icc 0 Real.pi, |r' - r| < δ₁ → g r' < g r + ε := by
      by_cases hM : M < g r + ε
      · exact ⟨1, zero_lt_one, fun r' _ _ ↦ (hg_le_M r').trans_lt hM⟩
      · push Not at hM
        have hlt_half : g r < g r + ε / 2 := by linarith
        obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt
          (rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove r) hlt_half
        have hstrict := measure_superlevel_strictAntiOn hf
          ⟨ht₁.1, by linarith [hg_le_M r]⟩ ⟨by linarith, by linarith⟩ ht₁_lt
        have hlt_vol : volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r + ε / 2 < f z} <
            ENNReal.ofReal (2 * r) := lt_of_lt_of_le hstrict ht₁.2
        have hfin : volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r + ε / 2 < f z} ≠ ∞ :=
          ne_top_of_lt hlt_vol
        have hreal_lt : (volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r + ε / 2 < f z}).toReal <
            2 * r := by
          have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt_vol
          rwa [ENNReal.toReal_ofReal (by linarith [hr.1])] at this
        let δ₁ := (2 * r - (volume {z ∈ Set.Icc (-Real.pi) Real.pi |
            g r + ε / 2 < f z}).toReal) / 4
        have hδ₁_eq : δ₁ = (2 * r - (volume {z ∈ Set.Icc (-Real.pi) Real.pi |
            g r + ε / 2 < f z}).toReal) / 4 := rfl
        refine ⟨δ₁, by linarith [hδ₁_eq], fun r' _ hdist ↦ ?_⟩
        have hle_r' : volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r + ε / 2 < f z} ≤
            ENNReal.ofReal (2 * r') := by
          rw [← ENNReal.ofReal_toReal hfin]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_lt] at hdist
          linarith [hδ₁_eq]
        have hmem : g r + ε / 2 ∈ {t : ℝ | m ≤ t ∧
            volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤ ENNReal.ofReal (2 * r')} :=
          ⟨by linarith, hle_r'⟩
        exact (csInf_le (rearrSet_bddBelow f r') hmem).trans_lt (by linarith)
    have hlower : ∃ δ₂ > 0, ∀ r' ∈ Set.Icc 0 Real.pi, |r' - r| < δ₂ → g r - ε < g r' := by
      by_cases hm : g r - ε < m
      · refine ⟨1, zero_lt_one, fun r' _ _ ↦ ?_⟩
        exact hm.trans_le (le_csInf (rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove r')
          (fun _ ht ↦ ht.1))
      · push Not at hm
        have hlt_vol : ENNReal.ofReal (2 * r) <
            volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r - ε / 2 < f z} := by
          by_contra hle
          push Not at hle
          have hmem : g r - ε / 2 ∈ {t : ℝ | m ≤ t ∧
              volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤ ENNReal.ofReal (2 * r)} :=
            ⟨by linarith, hle⟩
          have := csInf_le (rearrSet_bddBelow f r) hmem
          linarith
        have hfin : volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r - ε / 2 < f z} ≠ ∞ :=
          ne_top_of_le_ne_top (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_ne_top)
            (measure_mono fun _ hz ↦ hz.1)
        have hreal_lt : 2 * r <
            (volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r - ε / 2 < f z}).toReal := by
          have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hlt_vol
          rwa [ENNReal.toReal_ofReal (by linarith [hr.1])] at this
        let δ₂ := ((volume {z ∈ Set.Icc (-Real.pi) Real.pi |
            g r - ε / 2 < f z}).toReal - 2 * r) / 4
        have hδ₂_eq : δ₂ = ((volume {z ∈ Set.Icc (-Real.pi) Real.pi |
            g r - ε / 2 < f z}).toReal - 2 * r) / 4 := rfl
        refine ⟨δ₂, by linarith [hδ₂_eq], fun r' _ hdist ↦ ?_⟩
        have hlt_r' : ENNReal.ofReal (2 * r') <
            volume {z ∈ Set.Icc (-Real.pi) Real.pi | g r - ε / 2 < f z} := by
          rw [← ENNReal.ofReal_toReal hfin]
          refine (ENNReal.ofReal_lt_ofReal_iff (by linarith [hr.1])).mpr ?_
          rw [abs_lt] at hdist
          linarith [hδ₂_eq]
        have hge : g r - ε / 2 ≤ g r' := by
          refine le_csInf (rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove r') ?_
          intro s hs
          by_contra hslt
          push Not at hslt
          have hsub : {z ∈ Set.Icc (-Real.pi) Real.pi | g r - ε / 2 < f z} ⊆
              {z ∈ Set.Icc (-Real.pi) Real.pi | s < f z} :=
            fun z ⟨hz, hfz⟩ ↦ ⟨hz, hslt.trans hfz⟩
          exact not_le_of_gt hlt_r' ((measure_mono hsub).trans hs.2)
        linarith
    obtain ⟨δ₁, hδ₁, hu⟩ := hupper
    obtain ⟨δ₂, hδ₂, hl⟩ := hlower
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r' hr' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_lt]
    exact ⟨by linarith [hl r' hr' (hdist.trans_le (min_le_right _ _))],
      by linarith [hu r' hr' (hdist.trans_le (min_le_left _ _))]⟩
  exact hg_cont.comp_continuous (Real.continuous_arccos.comp Real.continuous_cos)
    arccos_cos_mem_Icc

/-- `periodicSymmRearr f` is equimeasurable with `f` on `[-π, π]`. -/
theorem periodicSymmRearr_equimeasurable {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < periodicSymmRearr f z} =
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} := by
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  set m := sInf (f '' Set.Icc (-Real.pi) Real.pi)
  set M := sSup (f '' Set.Icc (-Real.pi) Real.pi)
  by_cases htm : t < m
  · have h1 : {z ∈ Set.Icc (-Real.pi) Real.pi | t < periodicSymmRearr f z} =
        Set.Icc (-Real.pi) Real.pi := by
      ext z
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      exact htm.trans_le (sInf_le_periodicSymmRearr hf z)
    have h2 : {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} = Set.Icc (-Real.pi) Real.pi := by
      ext z
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hz
      exact htm.trans_le (csInf_le hcomp.bddBelow ⟨z, hz, rfl⟩)
    rw [h1, h2]
  · push Not at htm
    by_cases htM : M ≤ t
    · have h1 : {z ∈ Set.Icc (-Real.pi) Real.pi | t < periodicSymmRearr f z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        exact (periodicSymmRearr_le_sSup hf z).trans htM
      have h2 : {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hz
        exact (le_csSup hcomp.bddAbove ⟨z, hz, rfl⟩).trans htM
      rw [h1, h2]
    · push Not at htM
      set V := volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z}
      have hV_le : V ≤ ENNReal.ofReal (2 * Real.pi) := by
        rw [← volume_Icc_neg_pi_pi]
        exact measure_mono fun _ hz ↦ hz.1
      have hV_fin : V ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV_le
      let L := V.toReal / 2
      have hL_def : L = V.toReal / 2 := rfl
      have hL_nonneg : 0 ≤ L := by positivity
      have hL_le : L ≤ Real.pi := by
        have := (ENNReal.toReal_le_toReal hV_fin ENNReal.ofReal_ne_top).mpr hV_le
        rw [ENNReal.toReal_ofReal (by positivity)] at this
        linarith [hL_def]
      have hset : {z ∈ Set.Icc (-Real.pi) Real.pi | t < periodicSymmRearr f z} =
          Set.Ioo (-L) L := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨hz, hlt⟩
          rw [lt_periodicSymmRearr_iff hf htm z, arccos_cos_eq_abs hz] at hlt
          have hreal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hV_fin).mpr hlt
          rw [ENNReal.toReal_ofReal (by positivity)] at hreal
          exact abs_lt.mp (by linarith [hL_def])
        · intro hz
          have hzIcc : z ∈ Set.Icc (-Real.pi) Real.pi :=
            ⟨by linarith [hz.1], by linarith [hz.2]⟩
          refine ⟨hzIcc, ?_⟩
          rw [lt_periodicSymmRearr_iff hf htm z, arccos_cos_eq_abs hzIcc]
          change ENNReal.ofReal (2 * |z|) < V
          rw [← ENNReal.ofReal_toReal hV_fin]
          have habs : |z| < L := abs_lt.mpr hz
          have hV_pos : 0 < V.toReal := by linarith [abs_nonneg z, hL_def]
          exact (ENNReal.ofReal_lt_ofReal_iff hV_pos).mpr (by linarith [hL_def])
      rw [hset, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
      have h2L : 2 * L = V.toReal := by linarith [hL_def]
      rw [h2L, ENNReal.ofReal_toReal hV_fin]

private theorem integral_eq_of_equimeasurable {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ t, volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < g z} =
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z}) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, g x = ∫ x in Set.Icc (-Real.pi) Real.pi, f x) ∧
    (∫ x in Set.Icc (-Real.pi) Real.pi, (g x) ^ 2 =
      ∫ x in Set.Icc (-Real.pi) Real.pi, (f x) ^ 2) := by
  have hcomp_f : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  have hcomp_g : IsCompact (g '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hg
  obtain ⟨mf, hmf⟩ := hcomp_f.bddBelow
  obtain ⟨mg, hmg⟩ := hcomp_g.bddBelow
  set c := max 0 (max (-mf) (-mg))
  have hf_nn : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f x + c := by
    intro x hx
    have : mf ≤ f x := hmf ⟨x, hx, rfl⟩
    have : -mf ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hg_nn : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g x + c := by
    intro x hx
    have : mg ≤ g x := hmg ⟨x, hx, rfl⟩
    have : -mg ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  set μ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hmeas_shift : ∀ t, μ {z | t < g z + c} = μ {z | t < f z + c} := by
    intro t
    simp only [μ, Measure.restrict_apply' measurableSet_Icc]
    have h1 : {z | t < g z + c} ∩ Set.Icc (-Real.pi) Real.pi =
        {z ∈ Set.Icc (-Real.pi) Real.pi | t - c < g z} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
    have h2 : {z | t < f z + c} ∩ Set.Icc (-Real.pi) Real.pi =
        {z ∈ Set.Icc (-Real.pi) Real.pi | t - c < f z} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
    rw [h1, h2, heq (t - c)]
  have hmeas_sq : ∀ (h : ℝ → ℝ), (∀ x ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ h x + c) →
      ∀ {t : ℝ}, 0 < t → μ {z | t < (h z + c) ^ 2} = μ {z | √t < h z + c} := by
    intro h hh t ht_pos
    simp only [μ, Measure.restrict_apply' measurableSet_Icc]
    congr 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_left_iff]
    intro hz
    have hnn := hh z hz
    constructor
    · intro hlt
      have hpos : 0 < h z + c := by nlinarith
      exact (Real.sqrt_lt' hpos).mpr hlt
    · intro hlt
      nlinarith [Real.sq_sqrt ht_pos.le, Real.sqrt_nonneg t]
  have hint_shift : ∫ x, (g x + c) ∂μ = ∫ x, (f x + c) ∂μ := by
    have hg_int : Integrable (fun x ↦ g x + c) μ :=
      (hg.add continuous_const).continuousOn.integrableOn_Icc
    have hf_int : Integrable (fun x ↦ f x + c) μ :=
      (hf.add continuous_const).continuousOn.integrableOn_Icc
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Icc hg_nn) hg_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Icc hf_nn) hf_int.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_lt μ
        (ae_restrict_of_forall_mem measurableSet_Icc hg_nn) hg_int.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ
        (ae_restrict_of_forall_mem measurableSet_Icc hf_nn) hf_int.aemeasurable]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hmeas_shift t
  have hint_sq_shift : ∫ x, (g x + c) ^ 2 ∂μ = ∫ x, (f x + c) ^ 2 ∂μ := by
    have hg2_int : Integrable (fun x ↦ (g x + c) ^ 2) μ :=
      ((hg.add continuous_const).pow 2).continuousOn.integrableOn_Icc
    have hf2_int : Integrable (fun x ↦ (f x + c) ^ 2) μ :=
      ((hf.add continuous_const).pow 2).continuousOn.integrableOn_Icc
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) hg2_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) hf2_int.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ sq_nonneg _) hg2_int.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ sq_nonneg _) hf2_int.aemeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hmeas_sq g hg_nn ht, hmeas_sq f hf_nn ht, hmeas_shift]
  have hf_int : Integrable f μ := hf.continuousOn.integrableOn_Icc
  have hg_int : Integrable g μ := hg.continuousOn.integrableOn_Icc
  have hc_int : Integrable (fun _ : ℝ ↦ c) μ := continuousOn_const.integrableOn_Icc
  have hint_eq : ∫ x, g x ∂μ = ∫ x, f x ∂μ := by
    rw [integral_add hg_int hc_int, integral_add hf_int hc_int] at hint_shift
    linarith
  refine ⟨hint_eq, ?_⟩
  have hexpand : ∀ (h : ℝ → ℝ), Continuous h →
      ∫ x, (h x + c) ^ 2 ∂μ =
        (∫ x, (h x) ^ 2 ∂μ) + 2 * c * (∫ x, h x ∂μ) + ∫ _ : ℝ, c ^ 2 ∂μ := by
    intro h hh
    have hh_int : Integrable h μ := hh.continuousOn.integrableOn_Icc
    have hh2_int : Integrable (fun x ↦ (h x) ^ 2) μ := (hh.pow 2).continuousOn.integrableOn_Icc
    have hc2_int : Integrable (fun _ : ℝ ↦ c ^ 2) μ := continuousOn_const.integrableOn_Icc
    have heq' : (fun x ↦ (h x + c) ^ 2) = fun x ↦ ((h x) ^ 2 + (2 * c) * h x) + c ^ 2 := by
      ext x; ring
    have hsum : Integrable (fun x ↦ (h x) ^ 2 + (2 * c) * h x) μ :=
      hh2_int.add (hh_int.const_mul (2 * c))
    rw [heq', integral_add hsum hc2_int, integral_add hh2_int (hh_int.const_mul (2 * c)),
      integral_const_mul]
  rw [hexpand g hg, hexpand f hf, hint_eq] at hint_sq_shift
  linarith

/-- `periodicSymmRearr` preserves the `L²` norm on `[-π, π]`. -/
theorem integral_sq_periodicSymmRearr {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, (periodicSymmRearr f x) ^ 2 =
      ∫ x in Set.Icc (-Real.pi) Real.pi, (f x) ^ 2 :=
  (integral_eq_of_equimeasurable hf (periodicSymmRearr_continuous hf)
    (periodicSymmRearr_equimeasurable hf)).2

/-- A continuous, `2π`-periodic, even function that is antitone on `[0, π]` equals its own
periodic symmetric decreasing rearrangement. -/
theorem periodicSymmRearr_eq_self_of_even_antitone {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (heven : ∀ x, f (-x) = f x)
    (hanti : AntitoneOn f (Set.Icc 0 Real.pi)) (x : ℝ) :
    periodicSymmRearr f x = f x := by
  rw [even_periodic_eq_arccos_cos hper heven x, periodicSymmRearr_def]
  set r := Real.arccos (Real.cos x)
  have hr : r ∈ Set.Icc 0 Real.pi := arccos_cos_mem_Icc x
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  have hm_eq : sInf (f '' Set.Icc (-Real.pi) Real.pi) = f Real.pi := by
    refine le_antisymm
      (csInf_le hcomp.bddBelow ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩)
      (le_csInf (Icc_neg_pi_pi_nonempty.image f) ?_)
    rintro _ ⟨z, _, rfl⟩
    rw [even_periodic_eq_arccos_cos hper heven z]
    exact hanti (arccos_cos_mem_Icc z) ⟨Real.pi_pos.le, le_rfl⟩ (Real.arccos_le_pi _)
  refine le_antisymm ?_ ?_
  · refine csInf_le (rearrSet_bddBelow f r) ⟨?_, ?_⟩
    · rw [hm_eq]
      exact hanti hr ⟨Real.pi_pos.le, le_rfl⟩ hr.2
    · have hsub : {z ∈ Set.Icc (-Real.pi) Real.pi | f r < f z} ⊆ Set.Ioo (-r) r := by
        intro z ⟨hz, hlt⟩
        rw [even_periodic_eq_arccos_cos hper heven z, arccos_cos_eq_abs hz] at hlt
        have habs : |z| < r := by
          by_contra hle
          push Not at hle
          exact not_le_of_gt hlt (hanti hr ⟨abs_nonneg z, abs_le.mpr hz⟩ hle)
        exact abs_lt.mp habs
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  · refine le_csInf (rearrSet_nonempty f hcomp.bddBelow hcomp.bddAbove r) ?_
    intro s hs
    by_contra hslt
    push Not at hslt
    rcases eq_or_lt_of_le hr.2 with hr_eq | hrlt
    · rw [hr_eq, ← hm_eq] at hslt
      linarith [hs.1]
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := r))
        (f r - s) (sub_pos.mpr hslt)
      set r' := min Real.pi (r + δ / 2)
      have hr'_lt : r < r' := lt_min hrlt (by linarith)
      have hr'_le : r' ≤ Real.pi := min_le_left _ _
      have hr'_dist : dist r' r < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr'_lt)]
        have : r' ≤ r + δ / 2 := min_le_right _ _
        linarith
      have hfr' : s < f r' := by
        have := hball hr'_dist
        rw [Real.dist_eq, abs_lt] at this
        linarith [this.1]
      have hsub : Set.Ioo (-r') r' ⊆ {z ∈ Set.Icc (-Real.pi) Real.pi | s < f z} := by
        intro z hz
        have hzIcc : z ∈ Set.Icc (-Real.pi) Real.pi :=
          ⟨by linarith [hz.1], by linarith [hz.2]⟩
        refine ⟨hzIcc, ?_⟩
        rw [even_periodic_eq_arccos_cos hper heven z, arccos_cos_eq_abs hzIcc]
        exact hfr'.trans_le (hanti ⟨abs_nonneg z, abs_le.mpr hzIcc⟩ ⟨by linarith [hr.1], hr'_le⟩
          (abs_lt.mpr hz).le)
      have hvol : ENNReal.ofReal (2 * r') ≤ ENNReal.ofReal (2 * r) := by
        calc ENNReal.ofReal (2 * r') = volume (Set.Ioo (-r') r') := by
              rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
          _ ≤ volume {z ∈ Set.Icc (-Real.pi) Real.pi | s < f z} := measure_mono hsub
          _ ≤ ENNReal.ofReal (2 * r) := hs.2
      have := (ENNReal.ofReal_le_ofReal_iff (by linarith [hr.1])).mp hvol
      linarith

private theorem sInf_le_of_superlevel_shift {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hvol : ∀ t, ∀ ε > 0,
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t + ε < v z} ≤
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < u z}) :
    sInf (v '' Set.Icc (-Real.pi) Real.pi) ≤ sInf (u '' Set.Icc (-Real.pi) Real.pi) := by
  have hcomp_u : IsCompact (u '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hu
  have hcomp_v : IsCompact (v '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hv
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra hlt
  push Not at hlt
  set mu := sInf (u '' Set.Icc (-Real.pi) Real.pi)
  have hfull : volume {z ∈ Set.Icc (-Real.pi) Real.pi | mu + ε < v z} =
      volume (Set.Icc (-Real.pi) Real.pi) := by
    congr 1; ext z; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hz; exact hlt.trans_le (csInf_le hcomp_v.bddBelow ⟨z, hz, rfl⟩)
  have hle := hvol (mu + ε / 2) (ε / 2) (half_pos hε)
  have hrew : mu + ε / 2 + ε / 2 = mu + ε := by ring
  rw [hrew, hfull] at hle
  have hne : (u '' Set.Icc (-Real.pi) Real.pi).Nonempty := Icc_neg_pi_pi_nonempty.image u
  obtain ⟨zmin, hzmin, humin⟩ := hcomp_u.sInf_mem hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := zmin))
    (ε / 2) (half_pos hε)
  let a := max (-Real.pi) (zmin - δ / 2)
  let b := min Real.pi (zmin + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [hzmin.2]⟩,
      ⟨by linarith [hzmin.1], by linarith⟩⟩
  set A := {z ∈ Set.Icc (-Real.pi) Real.pi | mu + ε / 2 < u z}
  have hdisj : Set.Ioo a b ⊆ Set.Icc (-Real.pi) Real.pi \ A := by
    intro z hz
    have hzIcc : z ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨(le_max_left _ _).trans hz.1.le, hz.2.le.trans (min_le_left _ _)⟩
    refine ⟨hzIcc, ?_⟩
    simp only [A, Set.mem_ofPred_eq, not_and, not_lt]
    intro _
    have hzd : dist z zmin < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha : zmin - δ / 2 < z := (le_max_right _ _).trans_lt hz.1
      have hb : z < zmin + δ / 2 := hz.2.trans_le (min_le_right _ _)
      constructor <;> linarith
    have := hball hzd
    rw [Real.dist_eq, humin, abs_lt] at this
    linarith [this.2]
  have hA_meas : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hu.measurable)
  have hA_fin : volume A ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun _ hz ↦ hz.1)
  have hpos : 0 < volume (Set.Icc (-Real.pi) Real.pi \ A) :=
    lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
      (measure_mono hdisj)
  have hsplit : volume (Set.Icc (-Real.pi) Real.pi) =
      volume A + volume (Set.Icc (-Real.pi) Real.pi \ A) := by
    rw [← measure_union disjoint_sdiff_self_right (measurableSet_Icc.diff hA_meas),
      Set.union_sdiff_cancel (fun _ (hz : _ ∈ A) ↦ hz.1)]
  exact not_lt_of_ge hle (by rw [hsplit]; exact ENNReal.lt_add_right hA_fin hpos.ne')

/-- If `g` is uniformly approximated by functions equimeasurable with `f` on `[-π, π]`, then
`periodicSymmRearr g = periodicSymmRearr f`. -/
theorem periodicSymmRearr_eq_of_approx_equimeasurable {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (happrox : ∀ ε > 0, ∃ h : ℝ → ℝ,
      (∀ t, volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < h z} =
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z}) ∧
      (∀ z, |h z - g z| < ε)) (x : ℝ) :
    periodicSymmRearr g x = periodicSymmRearr f x := by
  have hcomp_f : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  have hcomp_g : IsCompact (g '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hg
  have hvol_le1 : ∀ t, ∀ ε > 0,
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t + ε < g z} ≤
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} := by
    intro t ε hε
    obtain ⟨h, heq, hclose⟩ := happrox ε hε
    rw [← heq t]
    refine measure_mono fun z ⟨hz, hgz⟩ ↦ ⟨hz, ?_⟩
    have := abs_lt.mp (hclose z)
    linarith
  have hvol_le2 : ∀ t, ∀ ε > 0,
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t + ε < f z} ≤
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < g z} := by
    intro t ε hε
    obtain ⟨h, heq, hclose⟩ := happrox ε hε
    rw [← heq (t + ε)]
    refine measure_mono fun z ⟨hz, hhz⟩ ↦ ⟨hz, ?_⟩
    have := abs_lt.mp (hclose z)
    linarith
  have hm_eq : sInf (g '' Set.Icc (-Real.pi) Real.pi) =
      sInf (f '' Set.Icc (-Real.pi) Real.pi) :=
    le_antisymm (sInf_le_of_superlevel_shift hf hg hvol_le1)
      (sInf_le_of_superlevel_shift hg hf hvol_le2)
  refine le_antisymm ?_ ?_
  · rw [periodicSymmRearr_def f x]
    refine le_csInf (rearrSet_nonempty f hcomp_f.bddBelow hcomp_f.bddAbove _) fun t ht ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [periodicSymmRearr_def g x]
    refine csInf_le (rearrSet_bddBelow g _) ⟨?_, (hvol_le1 t ε hε).trans ht.2⟩
    rw [hm_eq]
    linarith [ht.1]
  · rw [periodicSymmRearr_def g x]
    refine le_csInf (rearrSet_nonempty g hcomp_g.bddBelow hcomp_g.bddAbove _) fun t ht ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [periodicSymmRearr_def f x]
    refine csInf_le (rearrSet_bddBelow f _) ⟨?_, (hvol_le2 t ε hε).trans ht.2⟩
    rw [← hm_eq]
    linarith [ht.1]

end PeriodicSymmRearr

end MeasureTheory
