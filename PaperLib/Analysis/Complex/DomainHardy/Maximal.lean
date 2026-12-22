/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.HardySpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.AnalyticBesov.ZeroCapacity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Hardy–Littlewood Radial Maximal Theorem on the Unit Disc

Defines the radial maximal function `Complex.diskRadialMax` on `Metric.ball (0 : ℂ) 1` and proves
the Hardy–Littlewood radial maximal inequality for all holomorphic functions in
`Complex.InHardySpace p` across the full range `0 < p < ∞` under standard Lean axioms.

## Main declarations

* `Complex.diskRadialMax`, `Complex.diskRadialMax_def`: the radial maximal function
  $M_{\mathrm{rad}} f(\theta) = \sup_{0 < r < 1} |f(r e^{i\theta})|$ taking values in `ℝ≥0∞`.
* `Complex.diskRadialMax_const`, `Complex.le_diskRadialMax`, `Complex.diskRadialMax_le_iff`,
  `Complex.diskRadialMax_mono_enorm`: basic order, monotonicity, and constant-evaluation API.
* `Complex.measurable_diskRadialMax`: Borel measurability of `diskRadialMax f` for any function `f`
  continuous on `Metric.ball (0 : ℂ) 1`.
* `Complex.lintegral_diskRadialMax_rpow_le`: strong $L^p$ maximal bound on `(0, 2π]` for all
  `0 < p < ∞` and holomorphic `f` on `Metric.ball (0 : ℂ) 1`.
* `Complex.integrableOn_diskRadialMax_rpow`, `Complex.ae_diskRadialMax_lt_top`: $L^p$-integrability
  of `(diskRadialMax f θ).toReal ^ p` and almost-everywhere finiteness of `diskRadialMax f` on
  `Set.Ioc (0 : ℝ) (2 * Real.pi)` for every holomorphic `f` in `InHardySpace p`.

## References

* Greg Markowsky, Clayton McDonald, *Complex analytic proofs of two probabilistic theorems*,
  arXiv:2511.03872 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Section 1: Radial Maximal Function and Measurability -/

/-- The radial maximal function
$M_{\mathrm{rad}} f(\theta) = \sup_{0 < r < 1} |f(r e^{i\theta})| \in [0, \infty]$
on the unit disc `Metric.ball (0 : ℂ) 1`. -/
noncomputable def diskRadialMax (f : ℂ → ℂ) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ r : Set.Ioo (0 : ℝ) 1, ‖f (circleMap 0 r.val θ)‖ₑ

/-- Definitional formula for `Complex.diskRadialMax`. -/
theorem diskRadialMax_def (f : ℂ → ℂ) (θ : ℝ) :
    diskRadialMax f θ = ⨆ r : Set.Ioo (0 : ℝ) 1, ‖f (circleMap 0 r.val θ)‖ₑ := by
  rfl

/-- The radial maximal function of a constant map equals `‖c‖ₑ`. -/
@[simp]
theorem diskRadialMax_const (c : ℂ) (θ : ℝ) :
    diskRadialMax (fun _ ↦ c) θ = ‖c‖ₑ := by
  have hne : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  rw [diskRadialMax_def, iSup_const]

/-- Lower bound on `Complex.diskRadialMax f θ` from any radius `r ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem le_diskRadialMax {f : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖f (circleMap 0 r θ)‖ₑ ≤ diskRadialMax f θ :=
  le_iSup (fun t : Set.Ioo (0 : ℝ) 1 ↦ ‖f (circleMap 0 t.val θ)‖ₑ) ⟨r, hr0, hr1⟩

/-- Upper bound characterization for `Complex.diskRadialMax`. -/
theorem diskRadialMax_le_iff {f : ℂ → ℂ} {θ : ℝ} {M : ℝ≥0∞} :
    diskRadialMax f θ ≤ M ↔ ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖f (circleMap 0 r θ)‖ₑ ≤ M := by
  rw [diskRadialMax_def, iSup_le_iff]
  exact ⟨fun h r hr ↦ h ⟨r, hr⟩, fun h r ↦ h r.val r.property⟩

/-- Pointwise extended-norm domination on `Metric.ball (0 : ℂ) 1` implies pointwise domination of
`Complex.diskRadialMax`. -/
theorem diskRadialMax_mono_enorm {f g : ℂ → ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ≤ ‖g z‖ₑ) (θ : ℝ) :
    diskRadialMax f θ ≤ diskRadialMax g θ := by
  rw [diskRadialMax_le_iff]
  intro r hr
  have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  exact (h _ hmem).trans (le_diskRadialMax hr.1 hr.2 θ)

/-- Borel measurability of `Complex.diskRadialMax f` when `f` is continuous on
`Metric.ball (0 : ℂ) 1`. -/
theorem measurable_diskRadialMax {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) : Measurable (diskRadialMax f) := by
  classical
  let g : ℚ → ℝ → ℝ≥0∞ := fun q θ ↦
    if (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then ‖f (circleMap 0 q θ)‖ₑ else 0
  have hg_meas : ∀ q : ℚ, Measurable (g q) := by
    intro q
    dsimp only [g]
    by_cases hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hq, ↓reduceIte]
      have hcont : Continuous (fun θ : ℝ ↦ f (circleMap 0 (q : ℝ) θ)) :=
        hf.comp_continuous (continuous_circleMap 0 (q : ℝ)) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hq.1]
          exact hq.2
      exact hcont.eNorm.measurable
    · simp only [hq, ↓reduceIte]
      exact measurable_const
  have heq : diskRadialMax f = fun θ ↦ ⨆ q : ℚ, g q θ := by
    ext θ
    refine le_antisymm ?_ ?_
    · rw [diskRadialMax_le_iff]
      intro r hr
      have hcont_r : ContinuousOn (fun t : ℝ ↦ ‖f (circleMap 0 t θ)‖ₑ) (Set.Ioo 0 1) := by
        have hmap : ContinuousOn (fun t : ℝ ↦ circleMap 0 t θ) (Set.Ioo 0 1) := by
          simp_rw [circleMap]
          exact continuousOn_const.add
            (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hf.comp hmap fun t ht ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos ht.1]
          exact ht.2).eNorm
      have hcat : ContinuousAt (fun t : ℝ ↦ ‖f (circleMap 0 t θ)‖ₑ) r :=
        (isOpen_Ioo.continuousOn_iff.mp hcont_r) hr
      have hrat : ∀ n : ℕ, ∃ q : ℚ,
          max (r / 2) (r - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧
            (q : ℝ) < min ((r + 1) / 2) (r + 1 / ((n : ℝ) + 1)) := fun n ↦ by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact exists_rat_btwn
          (lt_min (max_lt (by linarith [hr.2]) (by linarith [hr.2]))
            (max_lt (by linarith [hr.1]) (by linarith)))
      choose q hq_lo hq_hi using hrat
      have hq_mem : ∀ n : ℕ, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
        ⟨lt_of_le_of_lt (le_max_left _ _) (hq_lo n) |>.trans_le' (half_pos hr.1).le,
         (hq_hi n).trans_le ((min_le_left _ _).trans (by linarith [hr.2]))⟩
      have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 r) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
          (fun n ↦ (le_max_right _ _).trans (hq_lo n).le)
          (fun n ↦ (hq_hi n).le.trans (min_le_right _ _))
        · simpa using tendsto_const_nhds.sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        · simpa using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine le_of_tendsto (hcat.tendsto.comp hq_lim) (Eventually.of_forall fun n ↦ ?_)
      have hle_n : ‖f (circleMap 0 (q n : ℝ) θ)‖ₑ = g (q n) θ := by
        simp only [g, hq_mem n, ↓reduceIte]
      dsimp only [Function.comp_apply]
      rw [hle_n]
      exact le_iSup (fun q' : ℚ ↦ g q' θ) (q n)
    · refine iSup_le fun q ↦ ?_
      dsimp only [g]
      by_cases hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · simp only [hq, ↓reduceIte]
        exact le_diskRadialMax hq.1 hq.2 θ
      · simp only [hq, ↓reduceIte]
        exact bot_le
  rw [heq]
  exact Measurable.iSup hg_meas

/-! ### Section 2: L² Poisson-Integral Maximal Bound -/

private lemma setLIntegral_Ioc_add_right_eq_of_periodic {ψ : ℝ → ℝ≥0∞}
    (hper : Function.Periodic ψ (2 * Real.pi)) (a b : ℝ) :
    ∫⁻ x in Set.Ioc (a + 2 * Real.pi) (b + 2 * Real.pi), ψ x =
      ∫⁻ x in Set.Ioc a b, ψ x := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self _ (2 * Real.pi)]
  congr 1
  ext x
  simp only [Set.indicator_apply, Set.mem_Ioc, add_lt_add_iff_right,
    add_le_add_iff_right, hper x]

private lemma setLIntegral_Ioc_neg_two_pi_four_pi_eq_three_mul {ψ : ℝ → ℝ≥0∞}
    (hper : Function.Periodic ψ (2 * Real.pi)) :
    ∫⁻ x in Set.Ioc (-2 * Real.pi) (4 * Real.pi), ψ x =
      3 * ∫⁻ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ψ x := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have h1 : Set.Ioc (-2 * Real.pi) (2 * Real.pi) =
      Set.Ioc (-2 * Real.pi) 0 ∪ Set.Ioc 0 (2 * Real.pi) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have h2 : Set.Ioc (-2 * Real.pi) (4 * Real.pi) =
      Set.Ioc (-2 * Real.pi) (2 * Real.pi) ∪ Set.Ioc (2 * Real.pi) (4 * Real.pi) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have hd1 : Disjoint (Set.Ioc (-2 * Real.pi) 0) (Set.Ioc 0 (2 * Real.pi)) :=
    Set.Ioc_disjoint_Ioc_of_le (le_refl 0)
  have hd2 : Disjoint (Set.Ioc (-2 * Real.pi) (2 * Real.pi))
      (Set.Ioc (2 * Real.pi) (4 * Real.pi)) :=
    Set.Ioc_disjoint_Ioc_of_le (le_refl (2 * Real.pi))
  rw [h2, lintegral_union measurableSet_Ioc hd2, h1, lintegral_union measurableSet_Ioc hd1]
  have hl : ∫⁻ x in Set.Ioc (-2 * Real.pi) 0, ψ x =
      ∫⁻ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ψ x := by
    have h := setLIntegral_Ioc_add_right_eq_of_periodic hper (-2 * Real.pi) 0
    rw [show -2 * Real.pi + 2 * Real.pi = 0 by ring, zero_add] at h
    exact h.symm
  have hr : ∫⁻ x in Set.Ioc (2 * Real.pi) (4 * Real.pi), ψ x =
      ∫⁻ x in Set.Ioc (0 : ℝ) (2 * Real.pi), ψ x := by
    have h := setLIntegral_Ioc_add_right_eq_of_periodic hper 0 (2 * Real.pi)
    rw [zero_add, show (2 : ℝ) * Real.pi + 2 * Real.pi = 4 * Real.pi by ring] at h
    exact h
  rw [hl, hr]
  ring

private lemma norm_circleMap_one_sub_circleMap_sq (r θ φ : ℝ) :
    ‖circleMap 0 1 φ - circleMap 0 r θ‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2 := by
  have hdiff : circleMap 0 1 φ - circleMap 0 r θ =
      circleMap 0 1 θ * (circleMap 0 1 (φ - θ) - (r : ℂ)) := by
    rw [mul_sub, circleMap_zero_mul, one_mul, add_sub_cancel]
    congr 1
    simp [circleMap, mul_comm]
  rw [hdiff, norm_mul, norm_circleMap_zero, abs_one, one_mul,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, circleMap_zero_re, one_mul, ofReal_re, sub_im, circleMap_zero_im,
    ofReal_im, sub_zero, ← sq]
  have hcos : Real.cos (φ - θ) = 1 - 2 * Real.sin ((φ - θ) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' ((φ - θ) / 2)
    have h2 := Real.sin_sq_add_cos_sq ((φ - θ) / 2)
    rw [show 2 * ((φ - θ) / 2) = φ - θ by ring] at h1
    linarith
  calc (Real.cos (φ - θ) - r) ^ 2 + Real.sin (φ - θ) ^ 2
      = (Real.cos (φ - θ) ^ 2 + Real.sin (φ - θ) ^ 2) - 2 * r * Real.cos (φ - θ) + r ^ 2 := by
          ring
    _ = 1 - 2 * r * (1 - 2 * Real.sin ((φ - θ) / 2) ^ 2) + r ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, hcos]
    _ = (1 - r) ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2 := by ring

private lemma poissonKernel_circleMap_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ φ : ℝ) :
    0 ≤ poissonKernel 0 (circleMap 0 r θ) (circleMap 0 1 φ) := by
  rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow,
    norm_circleMap_zero, abs_of_pos hr0]
  exact div_nonneg (by nlinarith) (sq_nonneg _)

private lemma poissonKernel_circleMap_le_of_le_half {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (θ φ : ℝ) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 1 φ) ≤ 4 := by
  rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow,
    norm_circleMap_zero, abs_of_pos hr0]
  have hden : (1 / 2 : ℝ) ≤ ‖circleMap 0 1 φ - circleMap 0 r θ‖ := by
    have htri := norm_sub_norm_le (circleMap 0 1 φ) (circleMap 0 r θ)
    rw [norm_circleMap_zero, abs_one, norm_circleMap_zero, abs_of_pos hr0] at htri
    linarith
  have hden_sq : (1 / 4 : ℝ) ≤ ‖circleMap 0 1 φ - circleMap 0 r θ‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma poissonKernel_circleMap_le_two_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (θ φ : ℝ) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 1 φ) ≤ 2 / (1 - r) := by
  rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow,
    norm_circleMap_zero, abs_of_pos hr0, norm_circleMap_one_sub_circleMap_sq]
  have hδ : 0 < 1 - r := sub_pos.mpr hr1
  have hden : (1 - r) ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  rw [div_le_div_iff₀ (by positivity) hδ]
  nlinarith

private lemma poissonKernel_circleMap_le_annulus {r c : ℝ} (hr_half : 1 / 2 < r) (hr1 : r < 1)
    (hc : 0 < c) {θ φ : ℝ} (hpi : |φ - θ| ≤ Real.pi) (hlo : c ≤ |φ - θ|) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 1 φ) ≤
      Real.pi ^ 2 * (1 - r) / c ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hδ : 0 < 1 - r := sub_pos.mpr hr1
  rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow,
    norm_circleMap_zero, abs_of_pos hr0, norm_circleMap_one_sub_circleMap_sq]
  have hhalf_pi : |(φ - θ) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hpi two_pos.le
  have hsin_abs : c / Real.pi ≤ |Real.sin ((φ - θ) / 2)| := by
    have hmul := Real.mul_abs_le_abs_sin hhalf_pi
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hmul
    have hmul_eq : 2 / Real.pi * (|φ - θ| / 2) = |φ - θ| / Real.pi := by
      field_simp [Real.pi_pos.ne']
    rw [hmul_eq] at hmul
    exact (div_le_div_of_nonneg_right hlo Real.pi_pos.le).trans hmul
  have hsin_sq : c ^ 2 / Real.pi ^ 2 ≤ Real.sin ((φ - θ) / 2) ^ 2 := by
    rw [← div_pow, ← sq_abs (Real.sin ((φ - θ) / 2))]
    exact pow_le_pow_left₀ (div_nonneg hc.le Real.pi_pos.le) hsin_abs 2
  have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hc)]
  have hden_ge : 2 * (c ^ 2 / Real.pi ^ 2) ≤
      (1 - r) ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2 := by
    have h1 : 2 * (c ^ 2 / Real.pi ^ 2) ≤ 4 * r * (c ^ 2 / Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg c) (sq_nonneg Real.pi))
    have h2 : 4 * r * (c ^ 2 / Real.pi ^ 2) ≤ 4 * r * Real.sin ((φ - θ) / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq (by positivity)
    linarith [sq_nonneg (1 - r)]
  have hnum_le : (1 - r ^ 2) * c ^ 2 ≤ 2 * (1 - r) * c ^ 2 := by nlinarith [sq_nonneg c]
  have hrhs_ge : 2 * (1 - r) * c ^ 2 ≤
      Real.pi ^ 2 * (1 - r) * ((1 - r) ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2) := by
    calc 2 * (1 - r) * c ^ 2
        = Real.pi ^ 2 * (1 - r) * (2 * (c ^ 2 / Real.pi ^ 2)) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ Real.pi ^ 2 * (1 - r) * ((1 - r) ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  exact hnum_le.trans hrhs_ge

private lemma lintegral_truncNorm_sq_eq {h : ℂ → ℂ} :
    ∫⁻ φ : ℝ,
        (if φ ∈ Set.Ioc (-2 * Real.pi) (4 * Real.pi) then ‖h (circleMap 0 1 φ)‖ₑ else 0) ^
          (2 : ℝ) =
      3 * ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 1 φ)‖ₑ ^ (2 : ℝ) := by
  have hind : (fun φ : ℝ ↦
      (if φ ∈ Set.Ioc (-2 * Real.pi) (4 * Real.pi) then ‖h (circleMap 0 1 φ)‖ₑ else 0) ^
        (2 : ℝ)) =
      (Set.Ioc (-2 * Real.pi) (4 * Real.pi)).indicator
        (fun φ ↦ ‖h (circleMap 0 1 φ)‖ₑ ^ (2 : ℝ)) := by
    ext φ
    simp only [Set.indicator_apply]
    split_ifs <;> simp [ENNReal.zero_rpow_of_pos zero_lt_two]
  rw [hind, lintegral_indicator measurableSet_Ioc]
  refine setLIntegral_Ioc_neg_two_pi_four_pi_eq_three_mul fun φ ↦ ?_
  rw [periodic_circleMap 0 1 φ]

private lemma sum_one_div_two_pow_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
  rw [hgeom, show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma setLIntegral_mul_le_of_subset_ball {E B : Set ℝ} (hE : MeasurableSet E)
    (hB : MeasurableSet B) (hEB : E ⊆ B) (K g : ℝ → ℝ≥0∞) {C : ℝ≥0∞} (hC_top : C ≠ ⊤)
    (hC : ∀ φ ∈ E, K φ ≤ C) :
    ∫⁻ φ in E, K φ * g φ ≤ C * ∫⁻ φ in B, g φ := by
  rw [← lintegral_indicator hE, ← lintegral_indicator hB, ← lintegral_const_mul' C _ hC_top]
  refine lintegral_mono fun φ ↦ ?_
  by_cases hφ : φ ∈ E
  · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (hEB hφ)]
    exact mul_le_mul_left (hC φ hφ) (g φ)
  · rw [Set.indicator_of_notMem hφ]
    exact bot_le

private lemma enorm_circleMap_le_of_diffContOnCl {h : ℂ → ℂ}
    (hh : DiffContOnCl ℂ h (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)) :
    ‖h (circleMap 0 r θ)‖ₑ ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (16 * Real.pi + 4 + 8 * Real.pi ^ 2)) *
        TauCeti.maximalFunction volume
          (fun φ : ℝ ↦
            if φ ∈ Set.Ioc (-2 * Real.pi) (4 * Real.pi) then ‖h (circleMap 0 1 φ)‖ₑ else 0)
          θ := by
  classical
  let w : ℂ := circleMap 0 r θ
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
    exact hr1
  have hpois : Real.circleAverage (poissonKernel 0 w • h) 0 1 = h w :=
    hh.circleAverage_poissonKernel_smul hw_ball
  rw [Real.circleAverage_def] at hpois
  change (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      poissonKernel 0 w (circleMap 0 1 φ) • h (circleMap 0 1 φ) = h w at hpois
  have hnorm_w : ‖h w‖ ≤ (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 w (circleMap 0 1 φ) * ‖h (circleMap 0 1 φ)‖ := by
    calc ‖h w‖
        = ‖(2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 w (circleMap 0 1 φ) • h (circleMap 0 1 φ)‖ := by rw [hpois]
      _ = (2 * Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 w (circleMap 0 1 φ) • h (circleMap 0 1 φ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ‖poissonKernel 0 w (circleMap 0 1 φ) • h (circleMap 0 1 φ)‖ := by
          gcongr
          exact intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernel 0 w (circleMap 0 1 φ) * ‖h (circleMap 0 1 φ)‖ := by
          congr 1
          refine intervalIntegral.integral_congr fun φ _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (poissonKernel_circleMap_nonneg hr0 hr1 θ φ)]
  let Φ : ℝ → ℝ := fun φ ↦ poissonKernel 0 w (circleMap 0 1 φ) * ‖h (circleMap 0 1 φ)‖
  have hΦ_per : Function.Periodic Φ (2 * Real.pi) := fun φ ↦ by
    dsimp only [Φ]
    rw [periodic_circleMap 0 1 φ]
  have hΦ_shift : ∫ φ in (0 : ℝ)..(2 * Real.pi), Φ φ =
      ∫ φ in (θ - Real.pi)..(θ + Real.pi), Φ φ := by
    have hs := hΦ_per.intervalIntegral_add_eq (θ - Real.pi) 0
    have h1 : θ - Real.pi + 2 * Real.pi = θ + Real.pi := by ring
    have h2 : 0 + 2 * Real.pi = 2 * Real.pi := zero_add _
    rw [h1, h2] at hs
    exact hs.symm
  have hK_cont : Continuous (fun φ : ℝ ↦ poissonKernel 0 w (circleMap 0 1 φ)) := by
    simp_rw [poissonKernel_def, sub_zero]
    refine Continuous.div (by fun_prop) (by fun_prop) fun φ hsub ↦ ?_
    exact circleMap_ne_mem_ball hw_ball φ
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub)))
  have hh_map_cont : Continuous (fun φ : ℝ ↦ h (circleMap 0 1 φ)) := by
    have hsub : ∀ φ : ℝ, circleMap 0 1 φ ∈ closure (Metric.ball (0 : ℂ) 1) := fun φ ↦ by
      rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, norm_circleMap_zero, abs_one]
    exact hh.continuousOn.comp_continuous (continuous_circleMap 0 1) hsub
  have hΦ_cont : Continuous Φ := hK_cont.mul hh_map_cont.norm
  let g₀ : ℝ → ℝ≥0∞ := fun φ ↦
    if φ ∈ Set.Ioc (-2 * Real.pi) (4 * Real.pi) then ‖h (circleMap 0 1 φ)‖ₑ else 0
  have hg₀_meas : Measurable g₀ :=
    Measurable.ite measurableSet_Ioc hh_map_cont.eNorm.measurable measurable_const
  have hle_lint : ‖h w‖ₑ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi),
        ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ)) * g₀ φ := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hnorm_w.trans_eq (by rw [hΦ_shift]))).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
    refine mul_le_mul_right ?_ _
    have hle_pi : θ - Real.pi ≤ θ + Real.pi := by linarith [Real.pi_pos]
    rw [intervalIntegral.integral_of_le hle_pi, ofReal_integral_eq_lintegral_ofReal
      ((hΦ_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun φ ↦
        mul_nonneg (poissonKernel_circleMap_nonneg hr0 hr1 θ φ) (norm_nonneg _))]
    refine setLIntegral_mono' measurableSet_Ioc fun φ hφ ↦ ?_
    have hφ_big : φ ∈ Set.Ioc (-2 * Real.pi) (4 * Real.pi) :=
      ⟨by linarith [hθ.1, hφ.1, Real.pi_pos], by linarith [hθ.2, hφ.2, Real.pi_pos]⟩
    have hg₀_eq : g₀ φ = ‖h (circleMap 0 1 φ)‖ₑ := by simp only [g₀, hφ_big, ↓reduceIte]
    dsimp only [Φ]
    rw [ENNReal.ofReal_mul (poissonKernel_circleMap_nonneg hr0 hr1 θ φ), ofReal_norm, hg₀_eq]
  have hker_int : ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi),
      ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ)) * g₀ φ ≤
      ENNReal.ofReal (16 * Real.pi + 4 + 8 * Real.pi ^ 2) *
        TauCeti.maximalFunction volume g₀ θ := by
    let M : ℝ≥0∞ := TauCeti.maximalFunction volume g₀ θ
    by_cases hr_half : r ≤ 1 / 2
    · have hsub : Set.Ioc (θ - Real.pi) (θ + Real.pi) ⊆ Metric.ball θ (2 * Real.pi) :=
        fun φ hφ ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
      have hvol : volume (Metric.ball θ (2 * Real.pi)) ≠ ⊤ := by
        rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
      have hmax := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hvol (f := g₀)
      rw [Real.volume_ball] at hmax
      simp only [eNorm_eq_self] at hmax
      have hstep1 := setLIntegral_mul_le_of_subset_ball measurableSet_Ioc measurableSet_ball hsub
        (fun φ ↦ ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ))) g₀
        (C := (4 : ℝ≥0∞)) (by norm_num) fun φ _ ↦ by
          have hK4 := ENNReal.ofReal_le_ofReal
            (poissonKernel_circleMap_le_of_le_half hr0 hr_half θ φ)
          rw [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num] at hK4
          exact hK4
      calc ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi),
            ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ)) * g₀ φ
          ≤ 4 * ∫⁻ φ in Metric.ball θ (2 * Real.pi), g₀ φ := hstep1
        _ ≤ 4 * (ENNReal.ofReal (2 * (2 * Real.pi)) * M) := mul_le_mul_right hmax 4
        _ = ENNReal.ofReal (16 * Real.pi) * M := by
            rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            ring_nf
        _ ≤ ENNReal.ofReal (16 * Real.pi + 4 + 8 * Real.pi ^ 2) * M := by
            gcongr
            linarith [Real.pi_pos, sq_nonneg Real.pi]
    · push Not at hr_half
      let δ : ℝ := 1 - r
      have hδ : 0 < δ := sub_pos.mpr hr1
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Real.pi / δ) one_lt_two
      have hN_pi : Real.pi < 2 ^ N * δ := (div_lt_iff₀ hδ).mp hN
      let E₀ : Set ℝ := Set.Ioc (θ - Real.pi) (θ + Real.pi) ∩ Metric.ball θ δ
      let E : ℕ → Set ℝ := fun j ↦
        Set.Ioc (θ - Real.pi) (θ + Real.pi) ∩
          {φ : ℝ | 2 ^ j * δ ≤ |φ - θ| ∧ |φ - θ| < 2 ^ (j + 1) * δ}
      have hE₀_meas : MeasurableSet E₀ := measurableSet_Ioc.inter measurableSet_ball
      have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦
        measurableSet_Ioc.inter
          ((measurableSet_le measurable_const
            (continuous_abs.comp (continuous_id.sub continuous_const)).measurable).inter
            (measurableSet_lt
              (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
              measurable_const))
      let F : ℝ → ℝ≥0∞ := fun φ ↦
        ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ)) * g₀ φ
      have hF_meas : Measurable F :=
        (ENNReal.continuous_ofReal.comp hK_cont).measurable.mul hg₀_meas
      have hF_cov : ∀ φ : ℝ,
          (Set.Ioc (θ - Real.pi) (θ + Real.pi)).indicator F φ ≤
            E₀.indicator F φ + ∑ j ∈ Finset.range N, (E j).indicator F φ := fun φ ↦ by
        by_cases hφ : φ ∈ Set.Ioc (θ - Real.pi) (θ + Real.pi)
        · rw [Set.indicator_of_mem hφ]
          by_cases hφ0 : φ ∈ Metric.ball θ δ
          · rw [Set.indicator_of_mem (⟨hφ, hφ0⟩ : φ ∈ E₀)]
            exact le_self_add
          · have habs_ge : δ ≤ |φ - θ| := by
              rw [Metric.mem_ball, Real.dist_eq, not_lt] at hφ0
              exact hφ0
            have habs_lt : |φ - θ| < 2 ^ N * δ := by
              have hpi_le : |φ - θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
              exact hpi_le.trans_lt hN_pi
            have hN_pos : 0 < N := by
              by_contra hN0
              have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
              subst hN_eq
              simp only [pow_zero, one_mul] at habs_lt
              linarith
            let S : Finset ℕ := (Finset.range N).filter (fun j ↦ 2 ^ j * δ ≤ |φ - θ|)
            have h0S : 0 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hN_pos, by simpa using habs_ge⟩
            let j : ℕ := S.max' ⟨0, h0S⟩
            have hjS : j ∈ S := S.max'_mem ⟨0, h0S⟩
            have hj_range : j ∈ Finset.range N := (Finset.mem_filter.mp hjS).1
            have hj_lo : 2 ^ j * δ ≤ |φ - θ| := (Finset.mem_filter.mp hjS).2
            have hj_hi : |φ - θ| < 2 ^ (j + 1) * δ := by
              by_cases hj1 : j + 1 = N
              · rw [hj1]; exact habs_lt
              · have hj1_range : j + 1 ∈ Finset.range N :=
                  Finset.mem_range.mpr (lt_of_le_of_ne (Finset.mem_range.mp hj_range) hj1)
                by_contra hge
                push Not at hge
                have hj1S : j + 1 ∈ S := Finset.mem_filter.mpr ⟨hj1_range, hge⟩
                have hle := S.le_max' (j + 1) hj1S
                change j + 1 ≤ j at hle
                omega
            have hmemj : φ ∈ E j := ⟨hφ, hj_lo, hj_hi⟩
            calc F φ = (E j).indicator F φ := (Set.indicator_of_mem hmemj F).symm
              _ ≤ ∑ j' ∈ Finset.range N, (E j').indicator F φ :=
                  Finset.single_le_sum (f := fun j' ↦ (E j').indicator F φ)
                    (fun _ _ ↦ bot_le) hj_range
              _ ≤ E₀.indicator F φ + ∑ j' ∈ Finset.range N, (E j').indicator F φ := le_add_self
        · rw [Set.indicator_of_notMem hφ]
          exact bot_le
      have hE₀_le : ∫⁻ φ in E₀, F φ ≤ 4 * M := by
        have hvol0 : volume (Metric.ball θ δ) ≠ ⊤ := by
          rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
        have hmax0 := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hvol0 (f := g₀)
        rw [Real.volume_ball] at hmax0
        simp only [eNorm_eq_self] at hmax0
        have hstep0 := setLIntegral_mul_le_of_subset_ball hE₀_meas measurableSet_ball
          Set.inter_subset_right
          (fun φ ↦ ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ))) g₀
          (C := ENNReal.ofReal (2 / δ)) ENNReal.ofReal_ne_top fun φ _ ↦
            ENNReal.ofReal_le_ofReal (poissonKernel_circleMap_le_two_div hr0 hr1 θ φ)
        calc ∫⁻ φ in E₀, F φ
            ≤ ENNReal.ofReal (2 / δ) * ∫⁻ φ in Metric.ball θ δ, g₀ φ := hstep0
          _ ≤ ENNReal.ofReal (2 / δ) * (ENNReal.ofReal (2 * δ) * M) :=
              mul_le_mul_right hmax0 _
          _ = 4 * M := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg zero_le_two hδ.le)]
              have h4 : (2 / δ) * (2 * δ) = 4 := by field_simp [hδ.ne']; norm_num
              rw [h4, ENNReal.ofReal_ofNat]
      have hEj_le : ∀ j : ℕ, ∫⁻ φ in E j, F φ ≤
          ENNReal.ofReal (4 * Real.pi ^ 2 * (1 / 2 : ℝ) ^ j) * M := fun j ↦ by
        have hcj : 0 < 2 ^ j * δ := by positivity
        have hvolj : volume (Metric.ball θ (2 ^ (j + 1) * δ)) ≠ ⊤ := by
          rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
        have hmaxj := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hvolj (f := g₀)
        rw [Real.volume_ball] at hmaxj
        simp only [eNorm_eq_self] at hmaxj
        have hsub_j : E j ⊆ Metric.ball θ (2 ^ (j + 1) * δ) := fun φ hφj ↦ by
          rw [Metric.mem_ball, Real.dist_eq]
          exact hφj.2.2
        have hstepj := setLIntegral_mul_le_of_subset_ball (hE_meas j) measurableSet_ball hsub_j
          (fun φ ↦ ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ))) g₀
          (C := ENNReal.ofReal (Real.pi ^ 2 * δ / (2 ^ j * δ) ^ 2)) ENNReal.ofReal_ne_top
          fun φ hφj ↦ by
            have hpi_le : |φ - θ| ≤ Real.pi :=
              abs_le.mpr ⟨by linarith [hφj.1.1], by linarith [hφj.1.2]⟩
            exact ENNReal.ofReal_le_ofReal
              (poissonKernel_circleMap_le_annulus hr_half hr1 hcj hpi_le hφj.2.1)
        have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
        have halg : (Real.pi ^ 2 * δ / (2 ^ j * δ) ^ 2) * (2 * (2 ^ (j + 1) * δ)) =
            4 * Real.pi ^ 2 * (1 / 2 : ℝ) ^ j := by
          calc (Real.pi ^ 2 * δ / (2 ^ j * δ) ^ 2) * (2 * (2 ^ (j + 1) * δ))
              = 4 * Real.pi ^ 2 * ((2 : ℝ) ^ j / ((2 : ℝ) ^ j * (2 : ℝ) ^ j)) := by
                  rw [pow_succ]; field_simp [hδ.ne', h2j]; ring
            _ = 4 * Real.pi ^ 2 * (1 / 2 : ℝ) ^ j := by
                  rw [div_mul_cancel_left₀ h2j, one_div, inv_pow]
        calc ∫⁻ φ in E j, F φ
            ≤ ENNReal.ofReal (Real.pi ^ 2 * δ / (2 ^ j * δ) ^ 2) *
                ∫⁻ φ in Metric.ball θ (2 ^ (j + 1) * δ), g₀ φ := hstepj
          _ ≤ ENNReal.ofReal (Real.pi ^ 2 * δ / (2 ^ j * δ) ^ 2) *
                (ENNReal.ofReal (2 * (2 ^ (j + 1) * δ)) * M) :=
              mul_le_mul_right hmaxj _
          _ = ENNReal.ofReal (4 * Real.pi ^ 2 * (1 / 2 : ℝ) ^ j) * M := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), halg]
      have hsum_le : ∑ j ∈ Finset.range N, ∫⁻ φ in E j, F φ ≤
          ENNReal.ofReal (8 * Real.pi ^ 2) * M := by
        calc ∑ j ∈ Finset.range N, ∫⁻ φ in E j, F φ
            ≤ ∑ j ∈ Finset.range N,
                ENNReal.ofReal (4 * Real.pi ^ 2 * (1 / 2 : ℝ) ^ j) * M :=
              Finset.sum_le_sum fun j _ ↦ hEj_le j
          _ = (∑ j ∈ Finset.range N,
                ENNReal.ofReal (4 * Real.pi ^ 2 * (1 / 2 : ℝ) ^ j)) * M :=
              (Finset.sum_mul (Finset.range N) _ M).symm
          _ = ENNReal.ofReal (∑ j ∈ Finset.range N, 4 * Real.pi ^ 2 * (1 / 2 : ℝ) ^ j) * M := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
          _ ≤ ENNReal.ofReal (8 * Real.pi ^ 2) * M := by
              gcongr
              rw [← Finset.mul_sum]
              have hgeom := sum_one_div_two_pow_le_two N
              nlinarith [sq_nonneg Real.pi]
      have hint_cov : ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), F φ ≤
          (∫⁻ φ in E₀, F φ) + ∑ j ∈ Finset.range N, ∫⁻ φ in E j, F φ := by
        rw [← lintegral_indicator measurableSet_Ioc]
        refine (lintegral_mono hF_cov).trans ?_
        rw [lintegral_add_left (hF_meas.indicator hE₀_meas),
          lintegral_finsetSum (Finset.range N) fun j _ ↦ hF_meas.indicator (hE_meas j)]
        simp_rw [lintegral_indicator hE₀_meas, lintegral_indicator (hE_meas _)]
        exact le_rfl
      calc ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi), F φ
          ≤ 4 * M + ENNReal.ofReal (8 * Real.pi ^ 2) * M :=
            hint_cov.trans (add_le_add hE₀_le hsum_le)
        _ = ENNReal.ofReal (4 + 8 * Real.pi ^ 2) * M := by
            rw [← add_mul, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
              ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        _ ≤ ENNReal.ofReal (16 * Real.pi + 4 + 8 * Real.pi ^ 2) * M := by
            gcongr
            linarith [Real.pi_pos]
  calc ‖h w‖ₑ
      ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ φ in Set.Ioc (θ - Real.pi) (θ + Real.pi),
            ENNReal.ofReal (poissonKernel 0 w (circleMap 0 1 φ)) * g₀ φ := hle_lint
    _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal (16 * Real.pi + 4 + 8 * Real.pi ^ 2) *
            TauCeti.maximalFunction volume g₀ θ) :=
        mul_le_mul_right hker_int _
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * (16 * Real.pi + 4 + 8 * Real.pi ^ 2)) *
          TauCeti.maximalFunction volume g₀ θ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]

private noncomputable def radialMaxConst : ℝ :=
  96 * ((2 * Real.pi)⁻¹ * (16 * Real.pi + 4 + 8 * Real.pi ^ 2)) ^ 2

private lemma radialMaxConst_pos : 0 < radialMaxConst := by
  dsimp only [radialMaxConst]
  positivity

private lemma lintegral_diskRadialMax_sq_le_of_diffContOnCl {h : ℂ → ℂ}
    (hh : DiffContOnCl ℂ h (Metric.ball 0 1)) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax h θ) ^ (2 : ℝ) ≤
      ENNReal.ofReal radialMaxConst *
        ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 1 φ)‖ₑ ^ (2 : ℝ) := by
  let C₀ : ℝ := (2 * Real.pi)⁻¹ * (16 * Real.pi + 4 + 8 * Real.pi ^ 2)
  have hC₀ : 0 ≤ C₀ := by positivity
  let g₀ : ℝ → ℝ≥0∞ := fun φ ↦
    if φ ∈ Set.Ioc (-2 * Real.pi) (4 * Real.pi) then ‖h (circleMap 0 1 φ)‖ₑ else 0
  have hg₀_meas : AEMeasurable (fun θ : ℝ ↦ ‖g₀ θ‖ₑ) volume := by
    have hcont : Continuous (fun φ : ℝ ↦ h (circleMap 0 1 φ)) :=
      hh.continuousOn.comp_continuous (continuous_circleMap 0 1) fun φ ↦ by
        rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, norm_circleMap_zero, abs_one]
    exact (Measurable.ite measurableSet_Ioc
      hcont.eNorm.measurable measurable_const).eNorm.aemeasurable
  have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      (diskRadialMax h θ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C₀ ^ 2) * (TauCeti.maximalFunction volume g₀ θ) ^ (2 : ℝ) := fun θ hθ ↦ by
    have h1 : diskRadialMax h θ ≤ ENNReal.ofReal C₀ * TauCeti.maximalFunction volume g₀ θ := by
      rw [diskRadialMax_le_iff]
      intro r hr
      exact enorm_circleMap_le_of_diffContOnCl hh hr.1 hr.2 hθ
    calc (diskRadialMax h θ) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal C₀ * TauCeti.maximalFunction volume g₀ θ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 zero_le_two
      _ = (ENNReal.ofReal C₀) ^ (2 : ℝ) * (TauCeti.maximalFunction volume g₀ θ) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
      _ = ENNReal.ofReal (C₀ ^ 2) * (TauCeti.maximalFunction volume g₀ θ) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two (ENNReal.ofReal C₀), ← ENNReal.ofReal_pow hC₀ 2]
  have hmax_sq := TauCeti.lintegral_rpow_maximalFunction_le
    volume hg₀_meas (by norm_num : (1 : ℝ) < 2)
  rw [Module.finrank_self, TauCeti.maximalFunctionConst_def] at hmax_sq
  have hconst_eq :
      ENNReal.ofReal (2 * 2 * (2 : ℝ) ^ ((2 : ℝ) - 1) / ((2 : ℝ) - 1)) * 4 ^ 1 = 32 := by
    have h8 : 2 * 2 * (2 : ℝ) ^ ((2 : ℝ) - 1) / ((2 : ℝ) - 1) = 8 := by norm_num
    rw [h8, pow_one, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hconst_eq] at hmax_sq
  simp only [eNorm_eq_self] at hmax_sq
  rw [lintegral_truncNorm_sq_eq] at hmax_sq
  calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax h θ) ^ (2 : ℝ)
      ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (C₀ ^ 2) * (TauCeti.maximalFunction volume g₀ θ) ^ (2 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (C₀ ^ 2) *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (TauCeti.maximalFunction volume g₀ θ) ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₀ ^ 2) *
          ∫⁻ θ : ℝ, (TauCeti.maximalFunction volume g₀ θ) ^ (2 : ℝ) :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ ENNReal.ofReal (C₀ ^ 2) *
          (32 * (3 * ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 1 φ)‖ₑ ^ (2 : ℝ))) :=
        mul_le_mul_right hmax_sq _
    _ = ENNReal.ofReal radialMaxConst *
          ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 1 φ)‖ₑ ^ (2 : ℝ) := by
        have h96 : (32 : ℝ≥0∞) * 3 = ENNReal.ofReal 96 := by
          rw [← ENNReal.ofReal_ofNat 32, ← ENNReal.ofReal_ofNat 3,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [← mul_assoc 32 3 _, h96, ← mul_assoc, mul_comm (ENNReal.ofReal (C₀ ^ 2)),
          ← ENNReal.ofReal_mul (by norm_num)]
        rfl

/-! ### Section 3: Blaschke Division, Holomorphic Logarithm, and Exhaustion -/

private lemma card_filter_list_get_eq {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (Finset.univ.filter (fun i : Fin l.length ↦ l.get i = a)).card = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change (Finset.univ.filter (fun i : Fin (xs.length + 1) ↦ (x :: xs).get i = a)).card =
      List.count a (x :: xs)
    rw [Fin.card_filter_univ_succ', List.get_cons_zero, List.count_cons]
    simp only [beq_iff_eq]
    have hsucc :
        (Finset.univ.filter (fun i : Fin xs.length ↦ (x :: xs).get i.succ = a)).card =
          List.count a xs := by
      simpa using ih
    rw [hsucc]
    split_ifs <;> omega

private lemma exists_finiteBlaschkeProd_mul_nonvanishing {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF_diff : DifferentiableOn ℂ F (Metric.ball 0 R))
    {w₀ : ℂ} (hw₀_mem : w₀ ∈ Metric.ball (0 : ℂ) R) (hw₀ : F w₀ ≠ 0)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, F ζ ≠ 0) :
    ∃ (N : ℕ) (σ : Fin N → ℂ) (r₁ : ℝ),
      (∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) ∧
      1 < r₁ ∧ r₁ < R ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r₁) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₁, g z ≠ 0) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r₁, F z = finiteBlaschkeProd σ z * g z) := by
  classical
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 R) := hF_diff.analyticOnNhd isOpen_ball
  have hfin_closed : {z ∈ Metric.closedBall (0 : ℂ) 1 | F z = 0}.Finite :=
    hF_an.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball 0 R).isPreconnected
      hw₀_mem hw₀ (isCompact_closedBall 0 1) (Metric.closedBall_subset_ball hR)
  have hfin_ball : {z ∈ Metric.ball (0 : ℂ) 1 | F z = 0}.Finite :=
    hfin_closed.subset fun z hz ↦ ⟨ball_subset_closedBall hz.1, hz.2⟩
  let S : Finset ℂ := hfin_ball.toFinset
  have hS_iff : ∀ z : ℂ, z ∈ S ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ F z = 0 := fun z ↦ by
    simp [S]
  have hord_ne_top : ∀ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt F z ≠ ⊤ := fun z hz htop ↦ by
    have hev : ∀ᶠ w in 𝓝 z, F w = 0 := analyticOrderAt_eq_top.mp htop
    have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 := (hev.filter_mono nhdsWithin_le_nhds).frequently
    exact hw₀ (hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 R).isPreconnected (ball_subset_ball hR.le hz) hfreq hw₀_mem)
  let M : Multiset ℂ := S.val.bind (fun z ↦ Multiset.replicate (analyticOrderNatAt F z) z)
  let l : List ℂ := M.toList
  let N : ℕ := l.length
  let σ : Fin N → ℂ := fun i ↦ l.get i
  have hM_count : ∀ w : ℂ,
      M.count w = if w ∈ S then analyticOrderNatAt F w else 0 := fun w ↦ by
    dsimp only [M]
    rw [Multiset.count_bind]
    have hmap : S.val.map (fun z ↦ (Multiset.replicate (analyticOrderNatAt F z) z).count w) =
        S.val.map (fun z ↦ if w = z then analyticOrderNatAt F w else 0) := by
      refine Multiset.map_congr rfl fun z _ ↦ ?_
      rw [Multiset.count_replicate]
      by_cases hwz : w = z
      · subst hwz; simp
      · simp [hwz, Ne.symm hwz]
    rw [hmap]
    change ∑ z ∈ S, (if w = z then analyticOrderNatAt F w else 0) = _
    simp only [Finset.sum_ite_eq]
  have hcard_eq : ∀ w : ℂ,
      (Finset.univ.filter (fun i : Fin N ↦ σ i = w)).card =
        if w ∈ S then analyticOrderNatAt F w else 0 := fun w ↦ by
    rw [card_filter_list_get_eq l w, ← Multiset.coe_count, Multiset.coe_toList, hM_count w]
  have hσ_ball : ∀ i : Fin N, σ i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    have hmem_l : σ i ∈ l := List.get_mem l i
    have hmem_M : σ i ∈ M := Multiset.mem_toList.mp hmem_l
    have hpos : 0 < M.count (σ i) := Multiset.count_pos.mpr hmem_M
    rw [hM_count (σ i)] at hpos
    by_cases hmem_S : σ i ∈ S
    · exact ((hS_iff (σ i)).mp hmem_S).1
    · simp [hmem_S] at hpos
  have hord_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ((Finset.univ.filter (fun i : Fin N ↦ σ i = w)).card : ℕ∞) = analyticOrderAt F w :=
    fun w hw ↦ by
      rw [hcard_eq w]
      by_cases hFw : F w = 0
      · have hwS : w ∈ S := (hS_iff w).mpr ⟨hw, hFw⟩
        simp only [hwS, ↓reduceIte]
        exact Nat.cast_analyticOrderNatAt (hord_ne_top w hw)
      · have hwS : w ∉ S := fun h ↦ hFw ((hS_iff w).mp h).2
        simp only [hwS, ↓reduceIte, Nat.cast_zero]
        exact ((hF_an w (ball_subset_ball hR.le hw)).analyticOrderAt_eq_zero.mpr hFw).symm
  have hF_van : VanishesOnFinite σ F :=
    (vanishesOnFinite_iff_natCast_le_analyticOrderAt (hF_diff.mono (ball_subset_ball hR.le))).mpr
      fun w hw ↦ (hord_eq w hw).le
  obtain ⟨R', hR', g, hg_diff, hg_eq⟩ :=
    exists_eq_finiteBlaschkeProd_mul_of_one_lt hσ_ball hR hF_diff hF_van
  have hg_closed_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0 := fun z hz hgz ↦ by
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with hzn | hzn
    · have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hzn
      have hzR' : z ∈ Metric.ball (0 : ℂ) R' :=
        mem_ball_zero_iff.mpr (hzn.symm ▸ hR'.1)
      have hFz : F z = 0 := by rw [hg_eq z hzR', hgz, mul_zero]
      exact hsph z hzs hFz
    · have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hzn
      have hzR' : z ∈ Metric.ball (0 : ℂ) R' := ball_subset_ball hR'.1.le hzb
      have hg_an : AnalyticAt ℂ g z := (hg_diff.analyticOnNhd isOpen_ball) z hzR'
      have hB_an : AnalyticAt ℂ (finiteBlaschkeProd σ) z :=
        analyticOnNhd_finiteBlaschkeProd_closedBall hσ_ball z hz
      have hord_g_pos : (1 : ℕ∞) ≤ analyticOrderAt g z :=
        Order.one_le_iff_ne_zero.mpr (hg_an.analyticOrderAt_ne_zero.mpr hgz)
      have hev : F =ᶠ[𝓝 z] finiteBlaschkeProd σ * g :=
        eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 R', isOpen_ball.mem_nhds hzR', hg_eq⟩
      have hord_mul : analyticOrderAt F z =
          analyticOrderAt (finiteBlaschkeProd σ) z + analyticOrderAt g z := by
        rw [analyticOrderAt_congr hev, analyticOrderAt_mul hB_an hg_an]
      have hord_B : analyticOrderAt F z ≤ analyticOrderAt (finiteBlaschkeProd σ) z := by
        rw [← hord_eq z hzb]
        exact (vanishesOnFinite_iff_natCast_le_analyticOrderAt
          (differentiableOn_finiteBlaschkeProd_ball hσ_ball)).mp
          (vanishesOnFinite_finiteBlaschkeProd hσ_ball) z hzb
      cases hF : analyticOrderAt F z with
      | top => exact False.elim (hord_ne_top z hzb hF)
      | coe m =>
        rw [hF] at hord_mul hord_B
        cases hB : analyticOrderAt (finiteBlaschkeProd σ) z with
        | top =>
          rw [hB, top_add] at hord_mul
          exact ENat.natCast_ne_top m hord_mul
        | coe b =>
          cases hg : analyticOrderAt g z with
          | top =>
            rw [hB, hg, add_top] at hord_mul
            exact ENat.natCast_ne_top m hord_mul
          | coe c =>
            rw [hB] at hord_mul hord_B
            rw [hg] at hord_mul hord_g_pos
            have h1 : m ≤ b := by exact_mod_cast hord_B
            have h2 : m = b + c := by exact_mod_cast hord_mul
            have h3 : 1 ≤ c := by exact_mod_cast hord_g_pos
            omega
  let U : Set ℂ := Metric.ball (0 : ℂ) R' ∩ {z : ℂ | g z ≠ 0}
  have hU_open : IsOpen U := hg_diff.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
  have hclosed_U : Metric.closedBall (0 : ℂ) 1 ⊆ U := fun z hz ↦
    ⟨Metric.closedBall_subset_ball hR'.1 hz, hg_closed_ne z hz⟩
  obtain ⟨e, he, he_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open hclosed_U
  rw [thickening_closedBall he zero_le_one 0, add_comm e 1] at he_sub
  let r₁ : ℝ := min ((1 + R') / 2) (1 + e)
  have hr₁_gt : 1 < r₁ := lt_min (by linarith [hR'.1]) (by linarith)
  have hr₁_lt : r₁ < R := (min_le_left _ _).trans_lt (by linarith [hR'.1, hR'.2])
  have hr₁_le_R' : r₁ ≤ R' := (min_le_left _ _).trans (by linarith [hR'.1])
  have hr₁_le_e : r₁ ≤ 1 + e := min_le_right _ _
  refine ⟨N, σ, r₁, hσ_ball, hr₁_gt, hr₁_lt, g, hg_diff.mono (ball_subset_ball hr₁_le_R'),
    fun z hz ↦ (he_sub (ball_subset_ball hr₁_le_e hz)).2,
    fun z hz ↦ hg_eq z (ball_subset_ball hr₁_le_R' hz)⟩

private lemma exists_differentiableOn_exp_eq_of_ball {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r))
    (hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) r, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = g z := by
  have hld_diff : DifferentiableOn ℂ (fun z ↦ deriv g z / g z) (Metric.ball 0 r) :=
    (hg_diff.deriv isOpen_ball).div hg_diff hg_ne
  obtain ⟨L₀, hL₀⟩ := hld_diff.isExactOn_ball
  have hQ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun w ↦ g w * Complex.exp (-L₀ w)) 0 z := fun z hz ↦ by
    have hdg : HasDerivAt g (deriv g z) z :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdexp : HasDerivAt (fun w ↦ Complex.exp (-L₀ w))
        (Complex.exp (-L₀ z) * (-(deriv g z / g z))) z :=
      (hL₀ z hz).neg.cexp
    refine (hdg.mul hdexp).congr_deriv ?_
    have hgz : g z ≠ 0 := hg_ne z hz
    field_simp
    ring
  have hQ_diff : DifferentiableOn ℂ (fun w ↦ g w * Complex.exp (-L₀ w)) (Metric.ball 0 r) :=
    fun w hw ↦ (hQ_deriv w hw).differentiableAt.differentiableWithinAt
  have hQ_const : ∀ z ∈ Metric.ball (0 : ℂ) r,
      g z * Complex.exp (-L₀ z) = g 0 * Complex.exp (-L₀ 0) := fun z hz ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected hQ_diff
      (fun w hw ↦ (hQ_deriv w hw).deriv) hz (mem_ball_self hr)
  refine ⟨fun z ↦ L₀ z - L₀ 0 + Complex.log (g 0), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (((hL₀ z hz).sub_const (L₀ 0)).add_const
      (Complex.log (g 0))).differentiableAt.differentiableWithinAt
  · have h1 : g z * Complex.exp (-L₀ z) = g 0 * Complex.exp (-L₀ 0) := hQ_const z hz
    have hg0 : g 0 ≠ 0 := hg_ne 0 (mem_ball_self hr)
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log hg0]
    have h2 : g z = g 0 * Complex.exp (-L₀ 0) * Complex.exp (L₀ z) := by
      calc g z = g z * Complex.exp (-L₀ z) * Complex.exp (L₀ z) := by
            rw [mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
        _ = g 0 * Complex.exp (-L₀ 0) * Complex.exp (L₀ z) := by rw [h1]
    rw [h2, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero (L₀ 0)]

private lemma lintegral_diskRadialMax_dil_rpow_le {f : ℂ → ℂ} {p R : ℝ}
    (hp : 0 < p) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z₀ : ℂ} (hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀ : f z₀ ≠ 0)
    (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hsph_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, f ((R : ℂ) * ζ) ≠ 0) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (diskRadialMax (fun z ↦ f ((R : ℂ) * z)) θ) ^ p ≤
      ENNReal.ofReal radialMaxConst * hardyNormPow p f := by
  let fR : ℂ → ℂ := fun z ↦ f ((R : ℂ) * z)
  have hfR_diff : DifferentiableOn ℂ fR (Metric.ball 0 R⁻¹) := by
    refine hf.comp ((differentiableOn_const (R : ℂ)).mul differentiableOn_id) fun z hz ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hR.1.le]
    calc R * ‖z‖ < R * R⁻¹ := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR.1
      _ = 1 := mul_inv_cancel₀ hR.1.ne'
  have hR_inv : 1 < R⁻¹ := (one_lt_inv₀ hR.1).mpr hR.2
  let w₀ : ℂ := ((R⁻¹ : ℝ) : ℂ) * z₀
  have hw₀_mem : w₀ ∈ Metric.ball (0 : ℂ) R⁻¹ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hR.1.le)]
    calc R⁻¹ * ‖z₀‖ < R⁻¹ * 1 :=
          mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz₀_mem) (inv_pos.mpr hR.1)
      _ = R⁻¹ := mul_one _
  have hw₀ : fR w₀ ≠ 0 := by
    have hmul : (R : ℂ) * w₀ = z₀ := by
      dsimp only [w₀]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.1.ne', Complex.ofReal_one, one_mul]
    simpa [fR, hmul] using hz₀
  obtain ⟨N, σ, r₁, hσ_ball, hr₁_gt, _, g, hg_diff, hg_ne, hg_eq⟩ :=
    exists_finiteBlaschkeProd_mul_nonvanishing hR_inv hfR_diff hw₀_mem hw₀ hsph_ne
  obtain ⟨L, hL_diff, hL_eq⟩ :=
    exists_differentiableOn_exp_eq_of_ball (zero_lt_one.trans hr₁_gt) hg_diff hg_ne
  let h : ℂ → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * L z)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 r₁) :=
    ((differentiableOn_const _).mul hL_diff).cexp
  have hh_cl : DiffContOnCl ℂ h (Metric.ball 0 1) :=
    ⟨hh_diff.mono (ball_subset_ball hr₁_gt.le),
     hh_diff.continuousOn.mono
       (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr₁_gt))⟩
  have hh_sq : ∀ z ∈ Metric.ball (0 : ℂ) r₁, ‖h z‖ ^ 2 = ‖g z‖ ^ p := fun z hz ↦ by
    dsimp only [h]
    rw [← hL_eq z hz, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul,
      ← Real.exp_natCast_mul, ← Real.exp_mul]
    congr 1
    push_cast
    ring
  have hball_enorm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖fR z‖ₑ ^ p ≤ ‖h z‖ₑ ^ (2 : ℝ) := fun z hz ↦ by
    have hzr₁ : z ∈ Metric.ball (0 : ℂ) r₁ := ball_subset_ball hr₁_gt.le hz
    have hnorm_le : ‖fR z‖ ≤ ‖g z‖ := by
      rw [hg_eq z hzr₁, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_finiteBlaschkeProd_le_one hσ_ball (ball_subset_closedBall hz))
    have hrpow_le : ‖fR z‖ ^ p ≤ ‖h z‖ ^ 2 :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp.le).trans_eq (hh_sq z hzr₁).symm
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      show ‖h z‖ ^ (2 : ℝ) = ‖h z‖ ^ 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hrpow_le
  have hmax_rpow : ∀ θ : ℝ,
      (diskRadialMax fR θ) ^ p ≤ (diskRadialMax h θ) ^ (2 : ℝ) := fun θ ↦ by
    have hle_base : diskRadialMax fR θ ≤ ((diskRadialMax h θ) ^ (2 : ℝ)) ^ (1 / p) := by
      rw [diskRadialMax_le_iff]
      intro r hr
      have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
        exact hr.2
      have h1 : ‖fR (circleMap 0 r θ)‖ₑ ^ p ≤ (diskRadialMax h θ) ^ (2 : ℝ) :=
        (hball_enorm _ hmem).trans
          (ENNReal.rpow_le_rpow (le_diskRadialMax hr.1 hr.2 θ) zero_le_two)
      calc ‖fR (circleMap 0 r θ)‖ₑ
          = (‖fR (circleMap 0 r θ)‖ₑ ^ p) ^ (1 / p) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
        _ ≤ ((diskRadialMax h θ) ^ (2 : ℝ)) ^ (1 / p) :=
              ENNReal.rpow_le_rpow h1 (by positivity)
    calc (diskRadialMax fR θ) ^ p
        ≤ (((diskRadialMax h θ) ^ (2 : ℝ)) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hle_base hp.le
      _ = (diskRadialMax h θ) ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hsph_eq : ∀ φ : ℝ, ‖h (circleMap 0 1 φ)‖ₑ ^ (2 : ℝ) = ‖f (circleMap 0 R φ)‖ₑ ^ p :=
    fun φ ↦ by
      have hmem_sph : circleMap 0 1 φ ∈ Metric.sphere (0 : ℂ) 1 :=
        circleMap_mem_sphere 0 zero_le_one φ
      have hmem_r₁ : circleMap 0 1 φ ∈ Metric.ball (0 : ℂ) r₁ := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_one]
        exact hr₁_gt
      have hnorm_eq : ‖fR (circleMap 0 1 φ)‖ = ‖g (circleMap 0 1 φ)‖ := by
        rw [hg_eq _ hmem_r₁, norm_mul, norm_finiteBlaschkeProd_eq_one hσ_ball hmem_sph, one_mul]
      have hcm_eq : (R : ℂ) * circleMap 0 1 φ = circleMap 0 R φ := by
        have hmul := circleMap_zero_mul R 1 0 φ
        simp [circleMap_zero]
      have hrpow_eq : ‖h (circleMap 0 1 φ)‖ ^ 2 = ‖f (circleMap 0 R φ)‖ ^ p := by
        rw [hh_sq _ hmem_r₁, ← hnorm_eq]
        dsimp only [fR]
        rw [hcm_eq]
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        show ‖h (circleMap 0 1 φ)‖ ^ (2 : ℝ) = ‖h (circleMap 0 1 φ)‖ ^ 2 by norm_num,
        hrpow_eq]
  have hL2 := lintegral_diskRadialMax_sq_le_of_diffContOnCl hh_cl
  calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax fR θ) ^ p
      ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax h θ) ^ (2 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hmax_rpow θ
    _ ≤ ENNReal.ofReal radialMaxConst *
          ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 1 φ)‖ₑ ^ (2 : ℝ) := hL2
    _ = ENNReal.ofReal radialMaxConst *
          ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 R φ)‖ₑ ^ p := by
        congr 1
        exact setLIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ hsph_eq φ
    _ ≤ ENNReal.ofReal radialMaxConst * hardyNormPow p f := by
        rw [hardyNormPow_def]
        exact mul_le_mul_right (le_iSup (fun r : Set.Ioo (0 : ℝ) 1 ↦
          ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val φ)‖ₑ ^ p) ⟨R, hR⟩) _

private lemma diskRadialMax_dil_mono {f : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (θ : ℝ) :
    diskRadialMax (fun z ↦ f ((r₁ : ℂ) * z)) θ ≤
      diskRadialMax (fun z ↦ f ((r₂ : ℂ) * z)) θ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  rw [diskRadialMax_le_iff]
  intro s hs
  have hs0 : 0 < s := hs.1
  let s' : ℝ := (r₁ / r₂) * s
  have hs'0 : 0 < s' := by positivity
  have hs'1 : s' < 1 := by
    have hdiv : r₁ / r₂ ≤ 1 := (div_le_one hr₂).mpr hr₁₂
    calc s' = (r₁ / r₂) * s := rfl
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right hdiv hs.1.le
      _ < 1 := by simpa using hs.2
  have hcm : (r₂ : ℂ) * circleMap 0 s' θ = (r₁ : ℂ) * circleMap 0 s θ := by
    simp only [circleMap, zero_add]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      show r₂ * s' = r₁ * s by dsimp only [s']; field_simp [hr₂.ne']]
  rw [← hcm]
  exact le_diskRadialMax (f := fun z ↦ f ((r₂ : ℂ) * z)) hs'0 hs'1 θ

/-- **Hardy–Littlewood Radial Maximal Theorem on the Unit Disc**: for every `0 < p < ∞`, there is
a constant `C > 0` such that for every holomorphic function `f` on `Metric.ball (0 : ℂ) 1`,
`∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax f θ) ^ p` is at most
`ENNReal.ofReal C * hardyNormPow p f`. -/
theorem lintegral_diskRadialMax_rpow_le {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax f θ) ^ p ≤
        ENNReal.ofReal C * hardyNormPow p f := by
  refine ⟨radialMaxConst, radialMaxConst_pos, fun {f} hf ↦ ?_⟩
  by_cases hzero : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0
  · have hmax0 : ∀ θ : ℝ, diskRadialMax f θ = 0 := fun θ ↦ by
      rw [← nonpos_iff_eq_zero, diskRadialMax_le_iff]
      intro r hr
      have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
        exact hr.2
      simp [hzero _ hmem]
    simp_rw [hmax0, ENNReal.zero_rpow_of_pos hp, lintegral_zero, zero_le]
  push Not at hzero
  obtain ⟨z₀, hz₀_mem, hz₀⟩ := hzero
  have hex_R : ∀ n : ℕ, ∃ R : ℝ,
      R ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 3)) ∧
        ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, f ((R : ℂ) * ζ) ≠ 0 := fun n ↦ by
    let a : ℝ := 1 - 1 / ((n : ℝ) + 2)
    let b : ℝ := 1 - 1 / ((n : ℝ) + 3)
    have hab : a < b := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      dsimp only [a, b]
      linarith
    have hb_lt : b < 1 := sub_lt_self 1 (by positivity)
    have hZ_fin : {z ∈ Metric.closedBall (0 : ℂ) b | f z = 0}.Finite :=
      (hf.analyticOnNhd isOpen_ball).finite_setOf_mem_and_eq_zero_of_isCompact
        (convex_ball 0 1).isPreconnected hz₀_mem hz₀
        (isCompact_closedBall 0 b) (Metric.closedBall_subset_ball hb_lt)
    have hN_fin : ((fun z : ℂ ↦ ‖z‖) '' {z ∈ Metric.closedBall (0 : ℂ) b | f z = 0}).Finite :=
      hZ_fin.image _
    obtain ⟨R, hR_mem, hR_notMem⟩ := ((Set.Ioo_infinite hab).sdiff hN_fin).nonempty
    refine ⟨R, hR_mem, fun ζ hζ hf0 ↦ hR_notMem ⟨(R : ℂ) * ζ, ⟨?_, hf0⟩, ?_⟩⟩
    · rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hζ, mul_one,
        Complex.norm_of_nonneg (by
          have ha0 : (0 : ℝ) ≤ a := by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (by positivity)
            dsimp only [a]; linarith
          exact ha0.trans hR_mem.1.le)]
      exact hR_mem.2.le
    · dsimp only
      rw [norm_mul, mem_sphere_zero_iff_norm.mp hζ, mul_one, Complex.norm_of_nonneg (by
        have ha0 : (0 : ℝ) ≤ a := by
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          dsimp only [a]; linarith
        exact ha0.trans hR_mem.1.le)]
  choose R hR_Ioo hR_sph using hex_R
  have hR_mem : ∀ n : ℕ, R n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨lt_of_le_of_lt (by
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        linarith) (hR_Ioo n).1,
      (hR_Ioo n).2.trans (sub_lt_self 1 (by positivity))⟩
  have hR_mono : Monotone R := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have h1 : R n < 1 - 1 / ((n : ℝ) + 3) := (hR_Ioo n).2
    have h2 : 1 - 1 / (((n + 1 : ℕ) : ℝ) + 2) < R (n + 1) := (hR_Ioo (n + 1)).1
    have h3 : 1 - 1 / ((n : ℝ) + 3) = 1 - 1 / (((n + 1 : ℕ) : ℝ) + 2) := by
      push_cast; ring
    linarith
  have hR_lim : Tendsto R atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hR_Ioo n).1.le) (fun n ↦ (hR_mem n).2.le)
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  let F : ℕ → ℝ → ℝ≥0∞ := fun n θ ↦ (diskRadialMax (fun z ↦ f ((R n : ℂ) * z)) θ) ^ p
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ by
    have hcont : ContinuousOn (fun z : ℂ ↦ f ((R n : ℂ) * z)) (Metric.ball 0 1) := by
      refine hf.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn) fun z hz ↦ ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hR_mem n).1.le]
      calc R n * ‖z‖ < R n * 1 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (hR_mem n).1
        _ = R n := mul_one _
        _ < 1 := (hR_mem n).2
    exact (measurable_diskRadialMax hcont).pow_const p
  have hF_mono : Monotone F := fun m n hmn θ ↦
    ENNReal.rpow_le_rpow (diskRadialMax_dil_mono (hR_mem m).1 (hR_mono hmn) θ) hp.le
  have hF_sup : ∀ θ : ℝ, (diskRadialMax f θ) ^ p ≤ ⨆ n : ℕ, F n θ := fun θ ↦ by
    have hbase : diskRadialMax f θ ≤ (⨆ n : ℕ, F n θ) ^ (1 / p) := by
      rw [diskRadialMax_le_iff]
      intro r hr
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hR_lim).1 r hr.2).exists
      let s : ℝ := r / R n
      have hs0 : 0 < s := div_pos hr.1 (hR_mem n).1
      have hs1 : s < 1 := (div_lt_one (hR_mem n).1).mpr hn
      have hcm : (R n : ℂ) * circleMap 0 s θ = circleMap 0 r θ := by
        simp only [circleMap, zero_add]
        rw [← mul_assoc, ← Complex.ofReal_mul,
          show R n * s = r by dsimp only [s]; field_simp [(hR_mem n).1.ne']]
      have h1 : ‖f (circleMap 0 r θ)‖ₑ ≤ diskRadialMax (fun z ↦ f ((R n : ℂ) * z)) θ := by
        rw [← hcm]
        exact le_diskRadialMax (f := fun z ↦ f ((R n : ℂ) * z)) hs0 hs1 θ
      have h2 : diskRadialMax (fun z ↦ f ((R n : ℂ) * z)) θ ≤ (⨆ m : ℕ, F m θ) ^ (1 / p) := by
        calc diskRadialMax (fun z ↦ f ((R n : ℂ) * z)) θ
            = (F n θ) ^ (1 / p) := by
                dsimp only [F]
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
          _ ≤ (⨆ m : ℕ, F m θ) ^ (1 / p) :=
                ENNReal.rpow_le_rpow (le_iSup (fun m : ℕ ↦ F m θ) n) (by positivity)
      exact h1.trans h2
    calc (diskRadialMax f θ) ^ p
        ≤ ((⨆ n : ℕ, F n θ) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hbase hp.le
      _ = ⨆ n : ℕ, F n θ := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax f θ) ^ p
      ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ⨆ n : ℕ, F n θ :=
        setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hF_sup θ
    _ = ⨆ n : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F n θ :=
        lintegral_iSup hF_meas hF_mono
    _ ≤ ENNReal.ofReal radialMaxConst * hardyNormPow p f :=
        iSup_le fun n ↦ lintegral_diskRadialMax_dil_rpow_le hp hf hz₀_mem hz₀ (hR_mem n) (hR_sph n)

/-! ### Section 4: Integrability and Almost-Everywhere Finiteness -/

/-- For any holomorphic function `f` in `Complex.InHardySpace p` (`0 < p`), the function
`θ ↦ (diskRadialMax f θ).toReal ^ p` is Lebesgue integrable on `Set.Ioc (0 : ℝ) (2 * Real.pi)`. -/
theorem integrableOn_diskRadialMax_rpow {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hfp : InHardySpace p f) :
    IntegrableOn (fun θ : ℝ ↦ (diskRadialMax f θ).toReal ^ p)
      (Set.Ioc (0 : ℝ) (2 * Real.pi)) volume := by
  obtain ⟨C, _, hC⟩ := lintegral_diskRadialMax_rpow_le hp
  have hlt : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax f θ) ^ p < ⊤ :=
    (hC hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.hardyNormPow_lt_top)
  have hmeas : Measurable (fun θ : ℝ ↦ (diskRadialMax f θ).toReal ^ p) :=
    ((measurable_diskRadialMax hf.continuousOn).ennreal_toReal).pow_const p
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖(diskRadialMax f θ).toReal ^ p‖ₑ ≤
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax f θ) ^ p := by
    refine setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_
    have hnn : 0 ≤ (diskRadialMax f θ).toReal ^ p :=
      Real.rpow_nonneg ENNReal.toReal_nonneg p
    rw [Real.eNorm_of_nonneg hnn, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le
  exact hle.trans_lt hlt

/-- For any holomorphic function `f` in `Complex.InHardySpace p` (`0 < p`), `diskRadialMax f θ` is
finite for Lebesgue-almost every `θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)`. -/
theorem ae_diskRadialMax_lt_top {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hfp : InHardySpace p f) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))), diskRadialMax f θ < ⊤ := by
  obtain ⟨C, _, hC⟩ := lintegral_diskRadialMax_rpow_le hp
  have hlt : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (diskRadialMax f θ) ^ p < ⊤ :=
    (hC hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.hardyNormPow_lt_top)
  have hmeas : Measurable (fun θ : ℝ ↦ (diskRadialMax f θ) ^ p) :=
    (measurable_diskRadialMax hf.continuousOn).pow_const p
  filter_upwards [ae_lt_top hmeas hlt.ne] with θ hθ
  rw [lt_top_iff_ne_top] at hθ ⊢
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp] at hθ
  exact hθ rfl

end Complex
