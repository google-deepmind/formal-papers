/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.SubOne
public import PaperLib.Analysis.Complex.DiskSpace.SubOneDensity
public import PaperLib.Topology.Baire.CountableFMetric

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Localized Disc Hardy Spaces $H^p_{[A, B]}$ for $0 < p \le \infty$

This module constructs the localized disc Hardy F-spaces `Complex.LocalizedHardySpace p A B`
for `0 < p ≤ ∞` and real arc bounds `A < B` on the open unit disc `Metric.ball (0 : ℂ) 1`,
following the Fréchet–Urysohn compact-exhaustion metric architecture of
`PaperLib.Topology.Baire.CountableFMetric`:

1. **Arc means, arc suprema, and localized Hardy spaces**: `arcMean`, `arcSup`,
   `LocalizedHardySpace.SatisfiesBound`, and `LocalizedHardySpace` equipped with `FunLike`,
   `@[ext]`, `eq_zero_of_notMem`, `differentiableOn`, `analyticAt`, `continuousOn`,
   `differentiableOn_iteratedDeriv`, `hardyBound`, `mkOfDifferentiableOn`, `AddCommGroup`,
   `Module ℂ`, `Module ℝ`, and `IsScalarTower ℝ ℂ`.
2. **Canonical translation-invariant F-space metric & convergence**: `arcSemiDist`,
   `compactExhaustionDist` (together with its explicit series expansion
   `compactExhaustionDist_eq_tsum`), the translation-invariant `MetricSpace` (`dist_def`,
   `tendsto_iff`, `tendstoLocallyUniformlyOn_of_tendsto`, and `tendsto_iteratedDeriv_of_tendsto`).
   Completeness, Baireness, topological vector space structure, and embeddings/equivalences are
   developed in `PaperLib.Analysis.Complex.DiskSpace.LocalizedHardyMap`.

## Main declarations

- `Complex.arcMean`, `Complex.arcMean_def`, `Complex.arcSup`, `Complex.arcSup_def`,
  `Complex.LocalizedHardySpace.SatisfiesBound`,
  `Complex.LocalizedHardySpace.satisfiesBound_iff`, `Complex.LocalizedHardySpace`,
  `Complex.LocalizedHardySpace.ext`, `Complex.LocalizedHardySpace.eq_zero_of_notMem`,
  `Complex.LocalizedHardySpace.differentiableOn`, `Complex.LocalizedHardySpace.analyticAt`,
  `Complex.LocalizedHardySpace.continuousOn`,
  `Complex.LocalizedHardySpace.differentiableOn_iteratedDeriv`,
  `Complex.LocalizedHardySpace.hardyBound`,
  `Complex.LocalizedHardySpace.mkOfDifferentiableOn`,
  `Complex.LocalizedHardySpace.instFactZeroLtTop`,
  `Complex.LocalizedHardySpace.instFactZeroLtOfReal`
- `Complex.LocalizedHardySpace.arcSemiDist`, `Complex.LocalizedHardySpace.arcSemiDist_def`,
  `Complex.LocalizedHardySpace.compactExhaustionDist`,
  `Complex.LocalizedHardySpace.compactExhaustionDist_def`,
  `Complex.LocalizedHardySpace.compactExhaustionDist_eq_tsum`,
  `Complex.LocalizedHardySpace.instMetricSpace`, `Complex.LocalizedHardySpace.dist_def`,
  `Complex.LocalizedHardySpace.tendsto_iff`,
  `Complex.LocalizedHardySpace.tendstoLocallyUniformlyOn_of_tendsto`,
  `Complex.LocalizedHardySpace.tendsto_iteratedDeriv_of_tendsto`,
  `Complex.LocalizedHardySpace.arcSemiDist_nonneg_of_mem`,
  `Complex.LocalizedHardySpace.compactExhaustionDist_nonneg_of_mem`,
  `Complex.LocalizedHardySpace.arcSup_le_arcSemiDist_of_mem`,
  `Complex.LocalizedHardySpace.arcMean_rpow_le_arcSemiDist_of_mem`,
  `Complex.LocalizedHardySpace.arcMean_le_arcSemiDist_of_mem`,
  `Complex.LocalizedHardySpace.compactExhaustionDist_tendsto_zero_iff`,
  `Complex.LocalizedHardySpace.exists_differentiableOn_tendstoLocallyUniformlyOn_of_cauchySeq`,
  `Complex.LocalizedHardySpace.radialArcPoint_mem_ball_of_mem`,
  `Complex.LocalizedHardySpace.continuous_arcNorm_rpow_of_continuousOn`,
  `Complex.LocalizedHardySpace.arcMean_nonneg_of_le`,
  `Complex.LocalizedHardySpace.arcMean_add_le_of_pos`,
  `Complex.LocalizedHardySpace.arcSup_bddAbove_of_continuousOn`,
  `Complex.LocalizedHardySpace.arcSup_add_le_of_le`,
  `Complex.LocalizedHardySpace.compactExhaustionDist_sub_zero_eq`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Real Uniformity

/-! ### Section 1: Arc Means, Arc Suprema, and Localized Hardy Space Carrier -/

/-- The normalized arc $L^p$ mean
`(B - A)⁻¹ * ∫ θ in A..B, ‖f (r * Complex.exp (Complex.I * θ))‖ ^ p` on `[A, B]`. -/
noncomputable def arcMean (p A B : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (B - A)⁻¹ * ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p

/-- Definitional formula for `Complex.arcMean`. -/
theorem arcMean_def (p A B : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    arcMean p A B f r =
      (B - A)⁻¹ * ∫ θ in A..B, ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p :=
  rfl

/-- The arc supremum `sSup ((fun θ ↦ ‖f (r * Complex.exp (Complex.I * θ))‖) '' Set.Icc A B)`. -/
noncomputable def arcSup (A B : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) '' Set.Icc A B)

/-- Definitional formula for `Complex.arcSup`. -/
theorem arcSup_def (A B : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    arcSup A B f r =
      sSup ((fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) '' Set.Icc A B) :=
  rfl

section ArcBasics

private lemma radialArcPoint_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr.2

private lemma continuous_arcSlice {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
  hf.comp_continuous
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
    (radialArcPoint_mem_ball hr)

private lemma continuous_arcNorm_rpow {q : ℝ} (hq : 0 ≤ q) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q :=
  ((continuous_arcSlice hf hr).norm).rpow_const fun _ ↦ Or.inr hq

private lemma arcMean_nonneg {p A B : ℝ} (hAB : A ≤ B) (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ arcMean p A B f r :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hAB))
    (intervalIntegral.integral_nonneg hAB fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)

private lemma arcMean_zero {p A B : ℝ} (hp : 0 < p) (r : ℝ) : arcMean p A B 0 r = 0 := by
  simp [arcMean_def, Real.zero_rpow hp.ne']

private lemma arcMean_neg (p A B : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    arcMean p A B (fun z ↦ -f z) r = arcMean p A B f r := by
  simp [arcMean_def]

private lemma arcMean_smul (p A B : ℝ) (c : ℂ) (f : ℂ → ℂ) (r : ℝ) :
    arcMean p A B (fun z ↦ c * f z) r = ‖c‖ ^ p * arcMean p A B f r := by
  simp only [arcMean_def, norm_mul, Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _),
    intervalIntegral.integral_const_mul]
  ring

private lemma arcMean_add_le_of_le_one {p A B : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hAB : A ≤ B)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean p A B (fun z ↦ f z + g z) r ≤ arcMean p A B f r + arcMean p A B g r := by
  have hfi := (continuous_arcNorm_rpow hp.le hf hr).intervalIntegrable (μ := volume) A B
  have hgi := (continuous_arcNorm_rpow hp.le hg hr).intervalIntegrable (μ := volume) A B
  have hfgi := (continuous_arcNorm_rpow hp.le (hf.add hg) hr).intervalIntegrable (μ := volume) A B
  rw [arcMean_def, arcMean_def, arcMean_def, ← mul_add, ← intervalIntegral.integral_add hfi hgi]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_nonneg.mpr hAB))
  exact intervalIntegral.integral_mono hAB hfgi (hfi.add hgi) fun θ ↦
    (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) hp.le).trans
      (Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp.le hp1)

private lemma rpow_add_le_mul_rpow_add_rpow {q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) : (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
  lift a to NNReal using ha; lift b to NNReal using hb
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hq

private lemma arcMean_add_le_general {p A B : ℝ} (hp : 0 < p) (hAB : A ≤ B)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean p A B (fun z ↦ f z + g z) r ≤
      max 1 ((2 : ℝ) ^ (p - 1)) * (arcMean p A B f r + arcMean p A B g r) := by
  have hsum : 0 ≤ arcMean p A B f r + arcMean p A B g r :=
    add_nonneg (arcMean_nonneg hAB f r) (arcMean_nonneg hAB g r)
  rcases le_total p 1 with hp1 | hp1
  · exact (arcMean_add_le_of_le_one hp hp1 hAB hf hg hr).trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (p - 1))) hsum
  · have hfi := (continuous_arcNorm_rpow hp.le hf hr).intervalIntegrable (μ := volume) A B
    have hgi := (continuous_arcNorm_rpow hp.le hg hr).intervalIntegrable (μ := volume) A B
    have hfgi :=
      (continuous_arcNorm_rpow hp.le (hf.add hg) hr).intervalIntegrable (μ := volume) A B
    have hle : arcMean p A B (fun z ↦ f z + g z) r ≤
        (2 : ℝ) ^ (p - 1) * (arcMean p A B f r + arcMean p A B g r) := by
      rw [arcMean_def, arcMean_def, arcMean_def, ← mul_add, ← intervalIntegral.integral_add hfi hgi,
        mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_nonneg.mpr hAB))
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono hAB hfgi ((hfi.add hgi).const_mul _) fun θ ↦
        (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) hp.le).trans
          (rpow_add_le_mul_rpow_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp1)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)

private lemma arcMean_add_rpow_le {p A B : ℝ} (hp1 : 1 ≤ p) (hAB : A < B)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean p A B (fun z ↦ f z + g z) r ^ (1 / p) ≤
      arcMean p A B f r ^ (1 / p) + arcMean p A B g r ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set μ : Measure ℝ := volume.restrict (Ioc A B)
  set fu : ℝ → ℂ := fun θ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  set fv : ℝ → ℂ := fun θ ↦ g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hfu : Continuous fu := continuous_arcSlice hf hr
  have hfv : Continuous fv := continuous_arcSlice hg hr
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  have h_eLp : ∀ w : ℝ → ℂ, Continuous w →
      eLpNorm w (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ θ in A..B, ‖w θ‖ ^ p) ^ (1 / p)) :=
    fun w hw ↦ by
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        hw.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp0.le]
      have hint : Integrable (fun θ ↦ ‖w θ‖ ^ p) μ :=
        (hw.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrableOn_Ioc
      rw [show (∫⁻ θ, ‖w θ‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ θ in A..B, ‖w θ‖ ^ p) by
        rw [intervalIntegral.integral_of_le hAB.le, ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
        congr 1; funext θ
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le],
        ← ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg hAB.le fun _ _ ↦
          Real.rpow_nonneg (_root_.norm_nonneg _) p) (by positivity)]
  have hnn : ∀ w : ℝ → ℂ, 0 ≤ (∫ θ in A..B, ‖w θ‖ ^ p) ^ (1 / p) := fun _ ↦
    Real.rpow_nonneg (intervalIntegral.integral_nonneg hAB.le fun _ _ ↦
      Real.rpow_nonneg (_root_.norm_nonneg _) p) _
  have htri := eLpNorm_add_le (f := fu) (g := fv) (μ := μ) hq1
  rw [h_eLp (fu + fv) (hfu.add hfv), h_eLp fu hfu, h_eLp fv hfv,
    ← ENNReal.ofReal_add (hnn fu) (hnn fv)] at htri
  have hraw := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn fu) (hnn fv))).mp htri
  have hmul := mul_le_mul_of_nonneg_left hraw
    (Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr hAB)) (1 / p)).le
  rw [← Real.mul_rpow (inv_nonneg.mpr (sub_pos.mpr hAB).le) (intervalIntegral.integral_nonneg
      hAB.le fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p), mul_add,
    ← Real.mul_rpow (inv_nonneg.mpr (sub_pos.mpr hAB).le) (intervalIntegral.integral_nonneg
      hAB.le fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p),
    ← Real.mul_rpow (inv_nonneg.mpr (sub_pos.mpr hAB).le) (intervalIntegral.integral_nonneg
      hAB.le fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)] at hmul
  simpa only [arcMean_def, fu, fv, Pi.add_apply] using hmul

private lemma arcSup_bddAbove {A B : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    BddAbove ((fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) '' Set.Icc A B) :=
  (isCompact_Icc.image_of_continuousOn (continuous_arcSlice hf hr).norm.continuousOn).bddAbove

private lemma arcSup_nonneg {A B : ℝ} (hAB : A ≤ B) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ arcSup A B f r :=
  (_root_.norm_nonneg _).trans
    (le_csSup (arcSup_bddAbove hf hr) ⟨A, left_mem_Icc.mpr hAB, rfl⟩)

private lemma arcSup_zero (A B : ℝ) (hAB : A ≤ B) (r : ℝ) : arcSup A B 0 r = 0 := by
  rw [arcSup_def]
  have himg : ((fun θ : ℝ ↦ ‖(0 : ℂ → ℂ) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ''
      Set.Icc A B) = {(0 : ℝ)} := by ext x; simp [hAB]
  rw [himg, csSup_singleton]

private lemma arcSup_neg (A B : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    arcSup A B (fun z ↦ -f z) r = arcSup A B f r := by
  simp [arcSup_def]

private lemma arcSup_smul {A B : ℝ} (hAB : A ≤ B) (c : ℂ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcSup A B (fun z ↦ c * f z) r = ‖c‖ * arcSup A B f r := by
  have hne : ((fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) ''
      Set.Icc A B).Nonempty := (Set.nonempty_Icc.mpr hAB).image _
  rw [arcSup_def, arcSup_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hAB).image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    dsimp only; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_csSup (arcSup_bddAbove hf hr) ⟨θ, hθ, rfl⟩)
      (_root_.norm_nonneg c)
  · rcases eq_or_lt_of_le (_root_.norm_nonneg c) with hc0 | hc0
    · rw [← hc0, zero_mul]
      exact (_root_.norm_nonneg _).trans
        (le_csSup (arcSup_bddAbove (hf.const_smul c) hr) ⟨A, left_mem_Icc.mpr hAB, rfl⟩)
    · rw [← le_div_iff₀' hc0]
      refine csSup_le hne ?_
      rintro _ ⟨θ, hθ, rfl⟩
      rw [le_div_iff₀' hc0, ← norm_mul]
      exact le_csSup (arcSup_bddAbove (hf.const_smul c) hr) ⟨θ, hθ, rfl⟩

private lemma arcSup_add_le {A B : ℝ} (hAB : A ≤ B) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcSup A B (fun z ↦ f z + g z) r ≤ arcSup A B f r + arcSup A B g r := by
  rw [arcSup_def]
  refine csSup_le ((Set.nonempty_Icc.mpr hAB).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact (norm_add_le _ _).trans (add_le_add
    (le_csSup (arcSup_bddAbove hf hr) ⟨θ, hθ, rfl⟩)
    (le_csSup (arcSup_bddAbove hg hr) ⟨θ, hθ, rfl⟩))

end ArcBasics

namespace LocalizedHardySpace

/-- Uniform boundedness of the localized arc means (`p ≠ ⊤`) or arc suprema (`p = ⊤`) of
`f : ℂ → ℂ` on `[A, B]` over radii `r ∈ [0, 1)`. -/
def SatisfiesBound (p : ℝ≥0∞) (A B : ℝ) (f : ℂ → ℂ) : Prop :=
  if p = ⊤ then ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, arcSup A B f r ≤ M
  else ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, arcMean p.toReal A B f r ≤ M

/-- Definitional characterization of `LocalizedHardySpace.SatisfiesBound` for `p = ⊤`. -/
theorem satisfiesBound_top_iff (A B : ℝ) (f : ℂ → ℂ) :
    SatisfiesBound ⊤ A B f ↔ ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, arcSup A B f r ≤ M := by
  simp [SatisfiesBound]

/-- Definitional characterization of `LocalizedHardySpace.SatisfiesBound` for `p ≠ ⊤`. -/
theorem satisfiesBound_of_ne_top_iff {p : ℝ≥0∞} (hp : p ≠ ⊤) (A B : ℝ) (f : ℂ → ℂ) :
    SatisfiesBound p A B f ↔ ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, arcMean p.toReal A B f r ≤ M := by
  simp [SatisfiesBound, hp]

/-- Combined characterization of `LocalizedHardySpace.SatisfiesBound`. -/
theorem satisfiesBound_iff (p : ℝ≥0∞) (A B : ℝ) (f : ℂ → ℂ) :
    SatisfiesBound p A B f ↔
      if p = ⊤ then ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, arcSup A B f r ≤ M
      else ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, arcMean p.toReal A B f r ≤ M :=
  Iff.rfl

end LocalizedHardySpace

/-- The localized disc Hardy space $H^p_{[A, B]}$ (`0 < p ≤ ∞`, `A < B`) consisting of holomorphic
functions on `Metric.ball (0 : ℂ) 1` (canonically vanishing outside `Metric.ball (0 : ℂ) 1`)
satisfying `LocalizedHardySpace.SatisfiesBound p A B`. -/
structure LocalizedHardySpace (p : ℝ≥0∞) (A B : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Canonical normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- Uniform localized Hardy boundedness on `[A, B]` across radii `r ∈ [0, 1)`. -/
  hardyBound' : LocalizedHardySpace.SatisfiesBound p A B toFun

namespace LocalizedHardySpace

section Core

variable {p : ℝ≥0∞} {A B : ℝ}

/-- Function-like coercion evaluating `f : LocalizedHardySpace p A B` on `ℂ`. -/
instance instFunLike : FunLike (LocalizedHardySpace p A B) ℂ ℂ where
  coe := LocalizedHardySpace.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every element of `LocalizedHardySpace p A B` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (f : LocalizedHardySpace p A B) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Two elements of `LocalizedHardySpace p A B` coincide iff they agree on `Metric.ball 0 1`. -/
@[ext]
theorem ext {f g : LocalizedHardySpace p A B}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every element of `LocalizedHardySpace p A B` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : LocalizedHardySpace p A B) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `LocalizedHardySpace p A B` is analytic at every point of `Metric.ball 0 1`. -/
theorem analyticAt (f : LocalizedHardySpace p A B) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  f.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds hz)

/-- Every element of `LocalizedHardySpace p A B` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : LocalizedHardySpace p A B) : ContinuousOn f (Metric.ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every iterated derivative `iteratedDeriv n f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_iteratedDeriv (f : LocalizedHardySpace p A B) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using f.differentiableOn
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv Metric.isOpen_ball

/-- Every element of `LocalizedHardySpace p A B` satisfies `SatisfiesBound p A B`. -/
theorem hardyBound (f : LocalizedHardySpace p A B) : SatisfiesBound p A B f :=
  f.hardyBound'

private lemma satisfiesBound_congr_ball {f g : ℂ → ℂ}
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z)
    (hb : SatisfiesBound p A B f) : SatisfiesBound p A B g := by
  by_cases hp : p = ⊤
  · subst hp
    rw [satisfiesBound_top_iff] at hb ⊢
    rcases hb with ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hcongr : (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) =
        fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := funext fun θ ↦ by
      rw [heq _ (radialArcPoint_mem_ball hr θ)]
    simpa only [arcSup_def, hcongr] using hM r hr
  · rw [satisfiesBound_of_ne_top_iff hp] at hb ⊢
    rcases hb with ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hcongr : (fun θ : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p.toReal) =
        fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p.toReal :=
      funext fun θ ↦ by rw [heq _ (radialArcPoint_mem_ball hr θ)]
    simpa only [arcMean_def, hcongr] using hM r hr

/-- Construct an element of `LocalizedHardySpace p A B` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `SatisfiesBound p A B`, cutting off to `0` outside the disc. -/
noncomputable def mkOfDifferentiableOn (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesBound p A B f) : LocalizedHardySpace p A B where
  toFun z := by classical exact if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0
  eq_zero_of_notMem' z hz := by classical simp [hz]
  differentiableOn' := by classical exact hf.congr fun z hz ↦ by simp [hz]
  hardyBound' := by classical exact satisfiesBound_congr_ball (fun z hz ↦ by simp [hz]) hb

@[simp]
theorem mkOfDifferentiableOn_apply_of_mem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesBound p A B f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hb z = f z := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0) = f z
  simp [hz]

@[simp]
theorem mkOfDifferentiableOn_apply_of_notMem {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesBound p A B f) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mkOfDifferentiableOn f hf hb z = 0 := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then f z else 0) = 0
  simp [hz]

end Core

/-- Every `0 < ⊤` holds in `ℝ≥0∞`, enabling automatic metric/TVS resolution on
`LocalizedHardySpace ⊤ A B`. -/
scoped instance instFactZeroLtTop : Fact ((0 : ℝ≥0∞) < ⊤) := ⟨WithTop.top_pos⟩

/-- Positivity `0 < ENNReal.ofReal p` from `[Fact (0 < p)]`, enabling automatic metric/TVS
resolution on `LocalizedHardySpace (ENNReal.ofReal p) A B`. -/
scoped instance instFactZeroLtOfReal (p : ℝ) [hp : Fact (0 < p)] :
    Fact ((0 : ℝ≥0∞) < ENNReal.ofReal p) :=
  ⟨ENNReal.ofReal_pos.mpr hp.out⟩

section Algebraic

variable {p : ℝ≥0∞} {A B : ℝ} [Fact (0 < p)] [Fact (A < B)]

private lemma hAB_lt : A < B := Fact.out

private lemma hp_pos : (0 : ℝ≥0∞) < p := Fact.out

/-- Zero element of `LocalizedHardySpace p A B`. -/
instance instZero : Zero (LocalizedHardySpace p A B) where
  zero :=
    { toFun := 0
      eq_zero_of_notMem' := fun _ _ ↦ rfl
      differentiableOn' := differentiableOn_const 0
      hardyBound' := by
        by_cases hp : p = ⊤
        · subst hp; rw [satisfiesBound_top_iff]
          exact ⟨0, fun r _ ↦ (arcSup_zero A B hAB_lt.le r).le⟩
        · rw [satisfiesBound_of_ne_top_iff hp]
          exact ⟨0, fun r _ ↦ (arcMean_zero (ENNReal.toReal_pos hp_pos.ne' hp) r).le⟩ }

@[simp] theorem zero_apply (z : ℂ) : (0 : LocalizedHardySpace p A B) z = 0 := rfl

/-- Pointwise negation on `LocalizedHardySpace p A B`. -/
instance instNeg : Neg (LocalizedHardySpace p A B) where
  neg f :=
    { toFun := fun z ↦ -f z
      eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz]
      differentiableOn' := f.differentiableOn.neg
      hardyBound' := by
        by_cases hp : p = ⊤
        · subst hp; rw [satisfiesBound_top_iff]
          rcases (satisfiesBound_top_iff A B f).mp f.hardyBound with ⟨M, hM⟩
          exact ⟨M, fun r hr ↦ (arcSup_neg A B f r).trans_le (hM r hr)⟩
        · rw [satisfiesBound_of_ne_top_iff hp]
          rcases (satisfiesBound_of_ne_top_iff hp A B f).mp f.hardyBound with ⟨M, hM⟩
          exact ⟨M, fun r hr ↦ (arcMean_neg p.toReal A B f r).trans_le (hM r hr)⟩ }

omit [Fact (A < B)] in
@[simp] theorem neg_apply (f : LocalizedHardySpace p A B) (z : ℂ) : (-f) z = -f z := rfl

/-- Pointwise addition on `LocalizedHardySpace p A B`. -/
instance instAdd : Add (LocalizedHardySpace p A B) where
  add f g :=
    { toFun := fun z ↦ f z + g z
      eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]
      differentiableOn' := f.differentiableOn.add g.differentiableOn
      hardyBound' := by
        by_cases hp : p = ⊤
        · subst hp; rw [satisfiesBound_top_iff]
          rcases (satisfiesBound_top_iff A B f).mp f.hardyBound with ⟨Mf, hMf⟩
          rcases (satisfiesBound_top_iff A B g).mp g.hardyBound with ⟨Mg, hMg⟩
          exact ⟨Mf + Mg, fun r hr ↦ (arcSup_add_le hAB_lt.le f.continuousOn g.continuousOn
            hr).trans (add_le_add (hMf r hr) (hMg r hr))⟩
        · rw [satisfiesBound_of_ne_top_iff hp]
          have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
          rcases (satisfiesBound_of_ne_top_iff hp A B f).mp f.hardyBound with ⟨Mf, hMf⟩
          rcases (satisfiesBound_of_ne_top_iff hp A B g).mp g.hardyBound with ⟨Mg, hMg⟩
          exact ⟨max 1 ((2 : ℝ) ^ (p.toReal - 1)) * (Mf + Mg), fun r hr ↦
            (arcMean_add_le_general hpR hAB_lt.le f.continuousOn g.continuousOn hr).trans
              (mul_le_mul_of_nonneg_left (add_le_add (hMf r hr) (hMg r hr)) (by positivity))⟩ }

@[simp] theorem add_apply (f g : LocalizedHardySpace p A B) (z : ℂ) : (f + g) z = f z + g z := rfl

/-- Pointwise subtraction on `LocalizedHardySpace p A B`. -/
instance instSub : Sub (LocalizedHardySpace p A B) where
  sub f g := f + -g

@[simp] theorem sub_apply (f g : LocalizedHardySpace p A B) (z : ℂ) : (f - g) z = f z - g z :=
  (sub_eq_add_neg (f z) (g z)).symm

/-- Complex scalar multiplication on `LocalizedHardySpace p A B`. -/
instance instSMulComplex : SMul ℂ (LocalizedHardySpace p A B) where
  smul c f :=
    { toFun := fun z ↦ c * f z
      eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz]
      differentiableOn' := (differentiableOn_const c).mul f.differentiableOn
      hardyBound' := by
        by_cases hp : p = ⊤
        · subst hp; rw [satisfiesBound_top_iff]
          rcases (satisfiesBound_top_iff A B f).mp f.hardyBound with ⟨M, hM⟩
          refine ⟨‖c‖ * M, fun r hr ↦ ?_⟩
          rw [arcSup_smul hAB_lt.le c f.continuousOn hr]
          exact mul_le_mul_of_nonneg_left (hM r hr) (_root_.norm_nonneg c)
        · rw [satisfiesBound_of_ne_top_iff hp]
          rcases (satisfiesBound_of_ne_top_iff hp A B f).mp f.hardyBound with ⟨M, hM⟩
          refine ⟨‖c‖ ^ p.toReal * M, fun r hr ↦ ?_⟩
          rw [arcMean_smul]
          exact mul_le_mul_of_nonneg_left (hM r hr) (Real.rpow_nonneg (_root_.norm_nonneg c) _) }

@[simp] theorem smul_apply (c : ℂ) (f : LocalizedHardySpace p A B) (z : ℂ) : (c • f) z = c * f z :=
  rfl

/-- Additive commutative group structure on `LocalizedHardySpace p A B`. -/
instance instAddCommGroup : AddCommGroup (LocalizedHardySpace p A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext fun z _ ↦ add_assoc (f z) (g z) (h z)
  zero_add f := ext fun z _ ↦ zero_add (f z)
  add_zero f := ext fun z _ ↦ add_zero (f z)
  neg_add_cancel f := ext fun z _ ↦ neg_add_cancel (f z)
  add_comm f g := ext fun z _ ↦ add_comm (f z) (g z)
  sub_eq_add_neg _ _ := rfl

/-- Complex vector space structure on `LocalizedHardySpace p A B`. -/
instance instModuleComplex : Module ℂ (LocalizedHardySpace p A B) where
  one_smul f := ext fun z _ ↦ one_mul (f z)
  mul_smul c₁ c₂ f := ext fun z _ ↦ mul_assoc c₁ c₂ (f z)
  smul_zero c := ext fun _ _ ↦ mul_zero c
  smul_add c f g := ext fun z _ ↦ mul_add c (f z) (g z)
  add_smul c₁ c₂ f := ext fun z _ ↦ add_mul c₁ c₂ (f z)
  zero_smul f := ext fun z _ ↦ zero_mul (f z)

/-- Real vector space structure on `LocalizedHardySpace p A B` restricted from `ℂ`. -/
noncomputable instance instModuleReal : Module ℝ (LocalizedHardySpace p A B) :=
  Module.compHom (LocalizedHardySpace p A B) (algebraMap ℝ ℂ)

/-- Compatibility of the real and complex scalar actions on `LocalizedHardySpace p A B`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (LocalizedHardySpace p A B) where
  smul_assoc r c f := ext fun z _ ↦ by
    change ((r : ℂ) * c) * f z = (r : ℂ) * (c * f z)
    rw [mul_assoc]

@[simp]
theorem real_smul_apply (r : ℝ) (f : LocalizedHardySpace p A B) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z :=
  smul_apply (r : ℂ) f z

end Algebraic

/-! ### Section 2: Canonical Translation-Invariant F-Metric, Completeness, and TVS Structure -/

section FMetric

/-- The localized radial arc semidistance on `ℂ → ℂ`:
- for `p = ⊤`: `⨆ r : Set.Ico (0 : ℝ) 1, arcSup A B f r.1`,
- for `1 ≤ p < ⊤`: `⨆ r : Set.Ico (0 : ℝ) 1, (arcMean p.toReal A B f r.1) ^ (1 / p.toReal)`,
- for `0 < p < 1`: `⨆ r : Set.Ico (0 : ℝ) 1, arcMean p.toReal A B f r.1`. -/
noncomputable def arcSemiDist (p : ℝ≥0∞) (A B : ℝ) (f : ℂ → ℂ) : ℝ :=
  if p = ⊤ then ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, arcSup A B f r.val
  else if 1 ≤ p then
    ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, (arcMean p.toReal A B f r.val) ^ (1 / p.toReal)
  else ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, arcMean p.toReal A B f r.val

/-- Definitional expansion of `LocalizedHardySpace.arcSemiDist`. -/
theorem arcSemiDist_def (p : ℝ≥0∞) (A B : ℝ) (f : ℂ → ℂ) :
    arcSemiDist p A B f =
      if p = ⊤ then ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, arcSup A B f r.val
      else if 1 ≤ p then
        ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, (arcMean p.toReal A B f r.val) ^ (1 / p.toReal)
      else ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, arcMean p.toReal A B f r.val :=
  rfl

/-- Compact-exhaustion supremum metric on `ℂ → ℂ` built from
`Metric.countableSumDist` over `Metric.closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))`. -/
noncomputable def compactExhaustionDist (f g : ℂ → ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    Metric.countableSumDist
      (fun n u v ↦
        sSup ((fun z : ℂ ↦ ‖u z - v z‖) '' Metric.closedBall 0 (1 - 1 / ((n : ℝ) + 2))))
      f g

/-- Definitional expansion of `LocalizedHardySpace.compactExhaustionDist`. -/
theorem compactExhaustionDist_def (f g : ℂ → ℂ) :
    compactExhaustionDist f g =
      (1 / 2 : ℝ) *
        Metric.countableSumDist
          (fun n u v ↦
            sSup ((fun z : ℂ ↦ ‖u z - v z‖) '' Metric.closedBall 0 (1 - 1 / ((n : ℝ) + 2))))
          f g :=
  rfl

/-- Explicit Fréchet series expansion of `compactExhaustionDist`:
`∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * (d_n / (1 + d_n))`. -/
theorem compactExhaustionDist_eq_tsum (f g : ℂ → ℂ) :
    compactExhaustionDist f g =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) *
        (sSup ((fun z : ℂ ↦ ‖f z - g z‖) '' Metric.closedBall 0 (1 - 1 / ((n : ℝ) + 2))) /
          (1 + sSup ((fun z : ℂ ↦ ‖f z - g z‖) ''
            Metric.closedBall 0 (1 - 1 / ((n : ℝ) + 2))))) := by
  rw [compactExhaustionDist_def, Metric.countableSumDist_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← mul_assoc, ← pow_succ']

section CompactExhaustionHelpers

private noncomputable def exhaustRad (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma exhaustRad_nonneg (n : ℕ) : 0 ≤ exhaustRad n := by
  dsimp [exhaustRad]
  have h : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n by positivity]
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  linarith

private lemma exhaustRad_lt_one (n : ℕ) : exhaustRad n < 1 := by
  dsimp [exhaustRad]
  have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private noncomputable def compactSupDist (n : ℕ) (u v : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖u z - v z‖) '' Metric.closedBall 0 (exhaustRad n))

private lemma compactSupDist_bddAbove (n : ℕ) {u v : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1)) :
    BddAbove ((fun z : ℂ ↦ ‖u z - v z‖) '' Metric.closedBall 0 (exhaustRad n)) :=
  ((isCompact_closedBall (0 : ℂ) (exhaustRad n)).image_of_continuousOn
    (((hu.sub hv).mono (Metric.closedBall_subset_ball (exhaustRad_lt_one n))).norm)).bddAbove

private lemma compactSupDist_nonneg (n : ℕ) {u v : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1)) :
    0 ≤ compactSupDist n u v :=
  (_root_.norm_nonneg _).trans
    (le_csSup (compactSupDist_bddAbove n hu hv)
      ⟨0, mem_closedBall_self (exhaustRad_nonneg n), rfl⟩)

private lemma compactSupDist_self (n : ℕ) (u : ℂ → ℂ) : compactSupDist n u u = 0 := by
  rw [compactSupDist]
  have himg : ((fun z : ℂ ↦ ‖u z - u z‖) '' Metric.closedBall 0 (exhaustRad n)) = {(0 : ℝ)} := by
    ext x; simp only [Set.mem_image, sub_self, norm_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm,
      fun hx ↦ ⟨0, mem_closedBall_self (exhaustRad_nonneg n), hx.symm⟩⟩
  rw [himg, csSup_singleton]

private lemma compactSupDist_comm (n : ℕ) (u v : ℂ → ℂ) :
    compactSupDist n u v = compactSupDist n v u := by
  simp only [compactSupDist, norm_sub_rev]

private lemma compactSupDist_triangle (n : ℕ) {u v w : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1))
    (hw : ContinuousOn w (Metric.ball (0 : ℂ) 1)) :
    compactSupDist n u w ≤ compactSupDist n u v + compactSupDist n v w := by
  rw [compactSupDist]
  refine csSup_le ((Metric.nonempty_closedBall.mpr (exhaustRad_nonneg n)).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (u z) (v z) (w z)).trans
    (add_le_add
      (le_csSup (compactSupDist_bddAbove n hu hv) ⟨z, hz, rfl⟩)
      (le_csSup (compactSupDist_bddAbove n hv hw) ⟨z, hz, rfl⟩))

private lemma exists_exhaustRad_ge {r : ℝ} (hr : r < 1) : ∃ n : ℕ, r ≤ exhaustRad n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - r))
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 - r := by
    rw [div_le_iff₀ (by positivity)]
    have hlt := (div_lt_iff₀ h1r).mp (show (1 : ℝ) / (1 - r) < (n : ℝ) + 2 by linarith)
    linarith
  exact ⟨n, by rw [exhaustRad]; linarith⟩

private lemma compactSupDist_eq_zero_of_ball {u v : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1))
    (h : ∀ n : ℕ, compactSupDist n u v = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = v z := by
  intro z hz
  obtain ⟨n, hn⟩ := exists_exhaustRad_ge (mem_ball_zero_iff.mp hz)
  have hnorm0 : ‖u z - v z‖ ≤ 0 := by
    rw [← h n]
    exact le_csSup (compactSupDist_bddAbove n hu hv) ⟨z, mem_closedBall_zero_iff.mpr hn, rfl⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

private lemma summable_compactSupDist_half {u v : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1)) :
    Summable fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (n + 1) * (compactSupDist n u v / (1 + compactSupDist n u v)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (show Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) by
      simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ))
  · have hnn := compactSupDist_nonneg n hu hv
    exact mul_nonneg (by positivity) (div_nonneg hnn (by linarith))
  · have hnn := compactSupDist_nonneg n hu hv
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by linarith))

private lemma summable_compactSupDist_quarter {u v : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1)) :
    Summable fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (n + 2) * (compactSupDist n u v / (1 + compactSupDist n u v)) := by
  simpa only [pow_succ', ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc] using
    (summable_compactSupDist_half hu hv).mul_left (1 / 2 : ℝ)

end CompactExhaustionHelpers

section FSpaceMetricAndTopology

variable {p : ℝ≥0∞} {A B : ℝ} [Fact (0 < p)] [Fact (A < B)]

private lemma nonempty_radii : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
  ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩⟩

private lemma arcSemiDist_nonneg {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesBound p A B f) : 0 ≤ arcSemiDist p A B f := by
  let r₀ : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
  rw [arcSemiDist_def]
  split_ifs with hp hp1
  · subst hp
    rcases (satisfiesBound_top_iff A B f).mp hb with ⟨M, hM⟩
    have hbdd : BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
        arcSup A B f r.val) := ⟨M, by rintro _ ⟨r, rfl⟩; exact hM r.val r.property⟩
    exact (arcSup_nonneg hAB_lt.le hf r₀.property).trans (le_ciSup hbdd r₀)
  · rcases (satisfiesBound_of_ne_top_iff hp A B f).mp hb with ⟨M, hM⟩
    have hbdd : BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
        (arcMean p.toReal A B f r.val) ^ (1 / p.toReal)) := by
      refine ⟨(max M 0) ^ (1 / p.toReal), ?_⟩
      rintro _ ⟨r, rfl⟩
      exact Real.rpow_le_rpow (arcMean_nonneg hAB_lt.le f r.val)
        ((hM r.val r.property).trans (le_max_left M 0)) (by positivity)
    exact (Real.rpow_nonneg (arcMean_nonneg hAB_lt.le f r₀.val) _).trans (le_ciSup hbdd r₀)
  · rcases (satisfiesBound_of_ne_top_iff hp A B f).mp hb with ⟨M, hM⟩
    have hbdd : BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
        arcMean p.toReal A B f r.val) := ⟨M, by rintro _ ⟨r, rfl⟩; exact hM r.val r.property⟩
    exact (arcMean_nonneg hAB_lt.le f r₀.val).trans (le_ciSup hbdd r₀)

private lemma arcSemiDist_zero : arcSemiDist p A B (0 : ℂ → ℂ) = 0 := by
  have _ : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii
  rw [arcSemiDist_def]
  split_ifs with hp hp1
  · simp_rw [arcSup_zero A B hAB_lt.le, ciSup_const]
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    simp_rw [arcMean_zero hpR, Real.zero_rpow (one_div_ne_zero hpR.ne'), ciSup_const]
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    simp_rw [arcMean_zero hpR, ciSup_const]

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma arcSemiDist_neg (f : ℂ → ℂ) :
    arcSemiDist p A B (fun z ↦ -f z) = arcSemiDist p A B f := by
  rw [arcSemiDist_def, arcSemiDist_def]
  split_ifs <;> simp only [arcSup_neg, arcMean_neg]

omit [Fact (0 < p)] in
private lemma bddAbove_arcSemiDist_terms {q : ℝ≥0∞} {f : ℂ → ℂ} (hb : SatisfiesBound q A B f) :
    (q = ⊤ → BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
      arcSup A B f r.val)) ∧
    (q ≠ ⊤ → 1 ≤ q → BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
      (arcMean q.toReal A B f r.val) ^ (1 / q.toReal))) ∧
    (q ≠ ⊤ → ¬ 1 ≤ q → BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
      arcMean q.toReal A B f r.val)) := by
  refine ⟨fun hq ↦ ?_, fun hq _ ↦ ?_, fun hq _ ↦ ?_⟩
  · subst hq; rcases (satisfiesBound_top_iff A B f).mp hb with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨r, rfl⟩; exact hM r.val r.property⟩
  · rcases (satisfiesBound_of_ne_top_iff hq A B f).mp hb with ⟨M, hM⟩
    refine ⟨(max M 0) ^ (1 / q.toReal), ?_⟩
    rintro _ ⟨r, rfl⟩
    exact Real.rpow_le_rpow (arcMean_nonneg hAB_lt.le f r.val)
      ((hM r.val r.property).trans (le_max_left M 0)) (by positivity)
  · rcases (satisfiesBound_of_ne_top_iff hq A B f).mp hb with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨r, rfl⟩; exact hM r.val r.property⟩

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma arcSup_le_arcSemiDist {f : ℂ → ℂ} (hb : SatisfiesBound ⊤ A B f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : arcSup A B f r ≤ arcSemiDist ⊤ A B f := by
  rcases (satisfiesBound_top_iff A B f).mp hb with ⟨M, hM⟩
  have hbdd : BddAbove (Set.range fun t : {t : ℝ // t ∈ Set.Ico (0 : ℝ) 1} ↦
      arcSup A B f t.val) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t.val t.property⟩
  simpa only [arcSemiDist_def, ite_eq_left] using le_ciSup hbdd ⟨r, hr⟩

omit [Fact (0 < p)] in
private lemma arcMean_rpow_le_arcSemiDist {q : ℝ≥0∞} {f : ℂ → ℂ} (hq : q ≠ ⊤) (hq1 : 1 ≤ q)
    (hb : SatisfiesBound q A B f) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (arcMean q.toReal A B f r) ^ (1 / q.toReal) ≤ arcSemiDist q A B f := by
  have hbdd := (bddAbove_arcSemiDist_terms (A := A) (B := B) hb).2.1 hq hq1
  rw [arcSemiDist_def, ite_eq_right hq, ite_eq_left hq1]
  exact le_ciSup hbdd ⟨r, hr⟩

omit [Fact (0 < p)] in
private lemma arcMean_le_arcSemiDist {q : ℝ≥0∞} {f : ℂ → ℂ} (hq : q ≠ ⊤) (hq1 : ¬ 1 ≤ q)
    (hb : SatisfiesBound q A B f) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean q.toReal A B f r ≤ arcSemiDist q A B f := by
  have hbdd := (bddAbove_arcSemiDist_terms (A := A) (B := B) hb).2.2 hq hq1
  rw [arcSemiDist_def, ite_eq_right hq, ite_eq_right hq1]
  exact le_ciSup hbdd ⟨r, hr⟩

private lemma arcSemiDist_add_le (f g : LocalizedHardySpace p A B) :
    arcSemiDist p A B (f + g) ≤ arcSemiDist p A B f + arcSemiDist p A B g := by
  have _ : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii
  by_cases hp : p = ⊤
  · subst hp; rw [arcSemiDist_def, ite_eq_left rfl]
    refine ciSup_le fun r ↦ (arcSup_add_le hAB_lt.le f.continuousOn g.continuousOn r.property).trans
      (add_le_add (arcSup_le_arcSemiDist f.hardyBound r.property)
        (arcSup_le_arcSemiDist g.hardyBound r.property))
  · by_cases hp1 : 1 ≤ p
    · rw [arcSemiDist_def, ite_eq_right hp, ite_eq_left hp1]
      refine ciSup_le fun r ↦
        (arcMean_add_rpow_le (by simpa using ENNReal.toReal_mono hp hp1) hAB_lt
          f.continuousOn g.continuousOn r.property).trans
          (add_le_add (arcMean_rpow_le_arcSemiDist hp hp1 f.hardyBound r.property)
            (arcMean_rpow_le_arcSemiDist hp hp1 g.hardyBound r.property))
    · rw [arcSemiDist_def, ite_eq_right hp, ite_eq_right hp1]
      have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
      have hpR_le : p.toReal ≤ 1 := by
        simpa using (ENNReal.toReal_strict_mono ENNReal.one_ne_top (lt_of_not_ge hp1)).le
      refine ciSup_le fun r ↦
        (arcMean_add_le_of_le_one hpR_pos hpR_le hAB_lt.le f.continuousOn g.continuousOn
            r.property).trans
          (add_le_add (arcMean_le_arcSemiDist hp hp1 f.hardyBound r.property)
            (arcMean_le_arcSemiDist hp hp1 g.hardyBound r.property))

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma compactExhaustionDist_self (f : LocalizedHardySpace p A B) :
    compactExhaustionDist f f = 0 := by
  rw [compactExhaustionDist_def]
  change (1 / 2 : ℝ) * Metric.countableSumDist compactSupDist f f = 0
  rw [Metric.countableSumDist_self compactSupDist compactSupDist_self, mul_zero]

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma compactExhaustionDist_nonneg (f g : LocalizedHardySpace p A B) :
    0 ≤ compactExhaustionDist f g := by
  rw [compactExhaustionDist_def]
  refine mul_nonneg (by positivity) (tsum_nonneg fun n ↦ ?_)
  have hd_nn := compactSupDist_nonneg n f.continuousOn g.continuousOn
  change 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (compactSupDist n f g / (1 + compactSupDist n f g))
  exact mul_nonneg (by positivity) (div_nonneg hd_nn (by linarith))

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma compactExhaustionDist_comm (f g : LocalizedHardySpace p A B) :
    compactExhaustionDist f g = compactExhaustionDist g f := by
  rw [compactExhaustionDist_def, compactExhaustionDist_def]
  congr 1; exact Metric.countableSumDist_comm compactSupDist compactSupDist_comm f g

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma compactExhaustionDist_triangle (f g h : LocalizedHardySpace p A B) :
    compactExhaustionDist f h ≤ compactExhaustionDist f g + compactExhaustionDist g h := by
  rw [compactExhaustionDist_eq_tsum, compactExhaustionDist_eq_tsum, compactExhaustionDist_eq_tsum]
  change ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * (compactSupDist n f h / (1 + compactSupDist n f h)) ≤
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * (compactSupDist n f g / (1 + compactSupDist n f g))) +
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * (compactSupDist n g h / (1 + compactSupDist n g h))
  have hs_fg := summable_compactSupDist_quarter f.continuousOn g.continuousOn
  have hs_gh := summable_compactSupDist_quarter g.continuousOn h.continuousOn
  have hs_fh := summable_compactSupDist_quarter f.continuousOn h.continuousOn
  rw [← hs_fg.tsum_add hs_gh]
  refine hs_fh.tsum_le_tsum (fun n ↦ ?_) (hs_fg.add hs_gh)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Metric.div_one_add_le_div_one_add_add
      (compactSupDist_nonneg n f.continuousOn h.continuousOn)
      (compactSupDist_nonneg n f.continuousOn g.continuousOn)
      (compactSupDist_nonneg n g.continuousOn h.continuousOn)
      (compactSupDist_triangle n f.continuousOn g.continuousOn h.continuousOn))
    (by positivity)

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma compactExhaustionDist_eq_zero_iff {f g : LocalizedHardySpace p A B} :
    compactExhaustionDist f g = 0 ↔ f = g := by
  constructor
  · intro h
    have hs := summable_compactSupDist_quarter f.continuousOn g.continuousOn
    rw [compactExhaustionDist_eq_tsum] at h
    change ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) *
      (compactSupDist n f g / (1 + compactSupDist n f g)) = 0 at h
    refine ext (compactSupDist_eq_zero_of_ball f.continuousOn g.continuousOn fun n ↦ ?_)
    have hnn := compactSupDist_nonneg n f.continuousOn g.continuousOn
    have hterm_le : (1 / 2 : ℝ) ^ (n + 2) * (compactSupDist n f g / (1 + compactSupDist n f g)) ≤
        ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) * (compactSupDist m f g / (1 + compactSupDist m f g)) :=
      hs.le_tsum n fun m _ ↦ by
        have hmm := compactSupDist_nonneg m f.continuousOn g.continuousOn
        exact mul_nonneg (by positivity) (div_nonneg hmm (by linarith))
    have hterm0 :
        (1 / 2 : ℝ) ^ (n + 2) * (compactSupDist n f g / (1 + compactSupDist n f g)) = 0 :=
      le_antisymm (hterm_le.trans_eq h) (mul_nonneg (by positivity) (div_nonneg hnn (by linarith)))
    rcases mul_eq_zero.mp hterm0 with hpow | hdiv
    · exact absurd hpow (by positivity)
    · rcases div_eq_zero_iff.mp hdiv with hd0 | hden
      · exact hd0
      · linarith
  · rintro rfl; exact compactExhaustionDist_self f

/-- Canonical translation-invariant F-space `MetricSpace` on `LocalizedHardySpace p A B` with
metric `dist f g = arcSemiDist p A B (f - g) + compactExhaustionDist f g`. -/
noncomputable instance instMetricSpace : MetricSpace (LocalizedHardySpace p A B) where
  dist f g := arcSemiDist p A B (f - g) + compactExhaustionDist f g
  dist_self f := by
    rw [sub_self]
    have h0 : (⇑(0 : LocalizedHardySpace p A B) : ℂ → ℂ) = 0 := rfl
    change arcSemiDist p A B ⇑(0 : LocalizedHardySpace p A B) + compactExhaustionDist f f = 0
    rw [h0, arcSemiDist_zero, compactExhaustionDist_self, add_zero]
  dist_comm f g := by
    change arcSemiDist p A B ⇑(f - g) + compactExhaustionDist f g =
      arcSemiDist p A B ⇑(g - f) + compactExhaustionDist g f
    have hneg : (⇑(f - g) : ℂ → ℂ) = fun z ↦ -(g - f) z := funext fun z ↦ by
      change f z - g z = -(g z - f z); ring
    rw [hneg, arcSemiDist_neg, compactExhaustionDist_comm]
  dist_triangle f g h := by
    change arcSemiDist p A B ⇑(f - h) + compactExhaustionDist f h ≤
      (arcSemiDist p A B ⇑(f - g) + compactExhaustionDist f g) +
        (arcSemiDist p A B ⇑(g - h) + compactExhaustionDist g h)
    have hsub : (f - h : LocalizedHardySpace p A B) = (f - g) + (g - h) := by abel
    have ha : arcSemiDist p A B ⇑(f - h) ≤
        arcSemiDist p A B ⇑(f - g) + arcSemiDist p A B ⇑(g - h) := by
      rw [hsub]; exact arcSemiDist_add_le (f - g) (g - h)
    have hc := compactExhaustionDist_triangle f g h
    linarith
  eq_of_dist_eq_zero {f g} hfg := by
    change arcSemiDist p A B ⇑(f - g) + compactExhaustionDist f g = 0 at hfg
    have ha_nn : 0 ≤ arcSemiDist p A B ⇑(f - g) :=
      arcSemiDist_nonneg (f - g).continuousOn (f - g).hardyBound
    have hc_nn : 0 ≤ compactExhaustionDist f g := compactExhaustionDist_nonneg f g
    exact compactExhaustionDist_eq_zero_iff.mp (le_antisymm (by linarith) hc_nn)

/-- Definitional expansion of `dist` on `LocalizedHardySpace p A B`. -/
theorem dist_def (f g : LocalizedHardySpace p A B) :
    dist f g = arcSemiDist p A B (f - g) + compactExhaustionDist f g := rfl

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma compactExhaustionDist_add_right (f g h : LocalizedHardySpace p A B) :
    compactExhaustionDist (f + h) (g + h) = compactExhaustionDist f g := by
  rw [compactExhaustionDist_def, compactExhaustionDist_def]
  congr 1; simp [Metric.countableSumDist_def]

lemma dist_add_right (f g h : LocalizedHardySpace p A B) :
    dist (f + h) (g + h) = dist f g := by
  rw [dist_def, dist_def]
  have hsub : (⇑(f + h - (g + h)) : ℂ → ℂ) = ⇑(f - g) := funext fun z ↦ by
    change (f z + h z) - (g z + h z) = f z - g z; ring
  change arcSemiDist p A B ⇑(f + h - (g + h)) + compactExhaustionDist (f + h) (g + h) =
    arcSemiDist p A B ⇑(f - g) + compactExhaustionDist f g
  rw [hsub, compactExhaustionDist_add_right]

lemma arcSemiDist_smul_eq (c : ℂ) (f : LocalizedHardySpace p A B) :
    arcSemiDist p A B (c • f) =
      (if p = ⊤ then ‖c‖ else if 1 ≤ p then ‖c‖ else ‖c‖ ^ p.toReal) *
        arcSemiDist p A B f := by
  have _ : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii
  rw [arcSemiDist_def, arcSemiDist_def]
  split_ifs with hp hp1
  · subst hp
    have hsm : ∀ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
        arcSup A B (c • f) r.val = ‖c‖ * arcSup A B f r.val := fun r ↦
      arcSup_smul hAB_lt.le c f.continuousOn r.property
    simp_rw [hsm]; exact (Real.mul_iSup_of_nonneg (_root_.norm_nonneg c) _).symm
  · have hpR : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
    have hsm : ∀ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
        (arcMean p.toReal A B (c • f) r.val) ^ (1 / p.toReal) =
          ‖c‖ * (arcMean p.toReal A B f r.val) ^ (1 / p.toReal) := fun r ↦ by
      change (arcMean p.toReal A B (fun z ↦ c * f z) r.val) ^ (1 / p.toReal) = _
      rw [arcMean_smul, Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg c) _)
        (arcMean_nonneg hAB_lt.le f r.val), ← Real.rpow_mul (_root_.norm_nonneg c),
        mul_one_div_cancel hpR.ne', Real.rpow_one]
    simp_rw [hsm]; exact (Real.mul_iSup_of_nonneg (_root_.norm_nonneg c) _).symm
  · have hsm : ∀ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
        arcMean p.toReal A B (c • f) r.val = ‖c‖ ^ p.toReal * arcMean p.toReal A B f r.val :=
      fun r ↦ arcMean_smul p.toReal A B c f r.val
    simp_rw [hsm]
    exact (Real.mul_iSup_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg c) _) _).symm

lemma compactExhaustionDist_smul_le (c : ℂ) (f : LocalizedHardySpace p A B) :
    compactExhaustionDist (c • f) 0 ≤ max 1 ‖c‖ * compactExhaustionDist f 0 := by
  have hconst0 : ContinuousOn (0 : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) := continuousOn_const
  rw [compactExhaustionDist_eq_tsum, compactExhaustionDist_eq_tsum, ← tsum_mul_left]
  change ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) *
      (compactSupDist n (c • f) 0 / (1 + compactSupDist n (c • f) 0)) ≤
    ∑' n : ℕ, max 1 ‖c‖ * ((1 / 2 : ℝ) ^ (n + 2) *
      (compactSupDist n f 0 / (1 + compactSupDist n f 0)))
  have hs_rhs := (summable_compactSupDist_quarter f.continuousOn hconst0).mul_left (max 1 ‖c‖)
  have hs_lhs := summable_compactSupDist_quarter (c • f).continuousOn hconst0
  refine hs_lhs.tsum_le_tsum (fun n ↦ ?_) hs_rhs
  have hsup_eq : compactSupDist n (c • f) 0 = ‖c‖ * compactSupDist n f 0 := by
    have hsm : ((fun z : ℂ ↦ ‖(c • f) z - 0‖) '' Metric.closedBall 0 (exhaustRad n)) =
        (fun t : ℝ ↦ ‖c‖ * t) ''
          ((fun z : ℂ ↦ ‖f z - 0‖) '' Metric.closedBall 0 (exhaustRad n)) := by
      ext t; simp only [Set.mem_image, sub_zero]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨‖f z‖, ⟨z, hz, rfl⟩, by rw [smul_apply, norm_mul]⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by rw [smul_apply, norm_mul]⟩
    change sSup ((fun z : ℂ ↦ ‖(c • f) z - 0‖) '' Metric.closedBall 0 (exhaustRad n)) =
      ‖c‖ * sSup ((fun z : ℂ ↦ ‖f z - 0‖) '' Metric.closedBall 0 (exhaustRad n))
    rw [hsm]
    rcases eq_or_lt_of_le (_root_.norm_nonneg c) with hc0 | hc0
    · rw [← hc0, zero_mul]
      have himg0 : (fun t : ℝ ↦ (0 : ℝ) * t) ''
          ((fun z : ℂ ↦ ‖f z - 0‖) '' Metric.closedBall 0 (exhaustRad n)) = {(0 : ℝ)} := by
        ext t; simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, ht⟩ ↦ ht.symm, fun ht ↦ ⟨‖f 0‖, ⟨0, mem_closedBall_self
          (exhaustRad_nonneg n), by simp⟩, ht.symm⟩⟩
      rw [himg0, csSup_singleton]
    · have hne : ((fun z : ℂ ↦ ‖f z - 0‖) '' Metric.closedBall 0 (exhaustRad n)).Nonempty :=
        (Metric.nonempty_closedBall.mpr (exhaustRad_nonneg n)).image _
      have hbdd := compactSupDist_bddAbove n f.continuousOn hconst0
      have hbdd' := (monotone_mul_left_of_nonneg hc0.le).map_bddAbove hbdd
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ht) hc0.le
      · rw [← le_div_iff₀' hc0]
        refine csSup_le hne fun t ht ↦ ?_
        rw [le_div_iff₀' hc0]; exact le_csSup hbdd' ⟨t, ht, by simp⟩
  rw [hsup_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnn := compactSupDist_nonneg n f.continuousOn hconst0
  have hden : 0 < 1 + ‖c‖ * compactSupDist n (⇑f) (0 : ℂ → ℂ) := by positivity
  have hden' : 0 < 1 + compactSupDist n (⇑f) (0 : ℂ → ℂ) := by linarith
  rw [div_le_iff₀ hden, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hden']
  have h1 : 1 ≤ max 1 ‖c‖ := le_max_left 1 ‖c‖
  have hc : ‖c‖ ≤ max 1 ‖c‖ := le_max_right 1 ‖c‖
  nlinarith [mul_nonneg (_root_.norm_nonneg c) hnn,
    mul_le_mul_of_nonneg_right h1 hnn,
    mul_le_mul_of_nonneg_right hc hnn]

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma tendsto_compactExhaustionDist_iff_compactSupDist {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpace p A B} {f : LocalizedHardySpace p A B} :
    Tendsto (fun i ↦ compactExhaustionDist (F i) f) l (𝓝 0) ↔
      ∀ n : ℕ, Tendsto (fun i ↦ compactSupDist n (F i) f) l (𝓝 0) := by
  have hhalf : Tendsto (fun i ↦ Metric.countableSumDist compactSupDist (F i) f) l (𝓝 0) ↔
      Tendsto (fun i ↦ compactExhaustionDist (F i) f) l (𝓝 0) := by
    have heq : (fun i ↦ compactExhaustionDist (F i) f) =
        fun i ↦ (1 / 2 : ℝ) * Metric.countableSumDist compactSupDist (F i) f := rfl
    rw [heq]
    refine ⟨fun h ↦ by simpa only [mul_zero] using h.const_mul (1 / 2 : ℝ), fun h ↦ ?_⟩
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, mul_zero] using
      h.const_mul (2 : ℝ)
  rw [← hhalf]
  constructor
  · intro hc n; rw [Metric.tendsto_nhds] at hc ⊢; intro ε hε
    filter_upwards [hc _ (by positivity : 0 < (1 / 2 : ℝ) ^ (n + 1) * (ε / (1 + ε)))] with i hi
    have hnn := compactSupDist_nonneg n (F i).continuousOn f.continuousOn
    have hsum_nn : 0 ≤ Metric.countableSumDist compactSupDist (F i) f := tsum_nonneg fun m ↦ by
      have hmm := compactSupDist_nonneg m (F i).continuousOn f.continuousOn
      exact mul_nonneg (by positivity) (div_nonneg hmm (by linarith))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn, Metric.countableSumDist_def] at hi
    have hs := summable_compactSupDist_half (F i).continuousOn f.continuousOn
    have hterm := (hs.le_tsum n fun m _ ↦ by
      have hmm := compactSupDist_nonneg m (F i).continuousOn f.continuousOn
      exact mul_nonneg (by positivity) (div_nonneg hmm (by linarith))).trans_lt hi
    have hlt_div : compactSupDist n (F i) f / (1 + compactSupDist n (F i) f) < ε / (1 + ε) :=
      lt_of_mul_lt_mul_left hterm (by positivity)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hlt_div
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; nlinarith
  · intro hsup; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hfin : ∀ᶠ i in l, ∀ n ∈ Finset.range N, compactSupDist n (F i) f < ε / 2 :=
      Filter.eventually_all_finset (Finset.range N) |>.mpr fun n _ ↦ by
        filter_upwards [Metric.tendsto_nhds.mp (hsup n) (ε / 2) (half_pos hε)] with i hi
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (compactSupDist_nonneg n (F i).continuousOn f.continuousOn)] at hi
    filter_upwards [hfin] with i hi
    have hs := summable_compactSupDist_half (F i).continuousOn f.continuousOn
    have hsum_nn : 0 ≤ Metric.countableSumDist compactSupDist (F i) f := tsum_nonneg fun m ↦ by
      have hmm := compactSupDist_nonneg m (F i).continuousOn f.continuousOn
      exact mul_nonneg (by positivity) (div_nonneg hmm (by linarith))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn, Metric.countableSumDist_def,
      ← hs.sum_add_tsum_nat_add N]
    have hhead : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) *
        (compactSupDist n (F i) f / (1 + compactSupDist n (F i) f)) ≤ ε / 2 := by
      calc ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) *
            (compactSupDist n (F i) f / (1 + compactSupDist n (F i) f))
          ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * (ε / 2) :=
            Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
              ((div_le_self (compactSupDist_nonneg n (F i).continuousOn f.continuousOn) (by
                have := compactSupDist_nonneg n (F i).continuousOn f.continuousOn
                linarith)).trans (hi n hn).le) (by positivity)
        _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (ε / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
            have hs_pow : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
              simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
            refine (hs_pow.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq ?_
            simp only [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num
        _ = ε / 2 := one_mul _
    have htail : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) *
        (compactSupDist (k + N) (F i) f / (1 + compactSupDist (k + N) (F i) f)) ≤
        (1 / 2 : ℝ) ^ N := by
      have hs_pow : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) :=
        (show Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) by
          simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)).mul_left _
      calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) *
            (compactSupDist (k + N) (F i) f / (1 + compactSupDist (k + N) (F i) f))
          ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
            refine ((summable_nat_add_iff N).mpr hs).tsum_le_tsum (fun k ↦ ?_) hs_pow
            rw [show (1 / 2 : ℝ) ^ (k + N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) by
              rw [← pow_add]; congr 1; omega]
            have hnn := compactSupDist_nonneg (k + N) (F i).continuousOn f.continuousOn
            exact mul_le_of_le_one_right (by positivity)
              (div_le_one_of_le₀ (by linarith) (by linarith))
        _ = (1 / 2 : ℝ) ^ N * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := tsum_mul_left
        _ = (1 / 2 : ℝ) ^ N := by
            simp only [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num
    linarith

omit [Fact (0 < p)] [Fact (A < B)] in
private lemma tendstoLocallyUniformlyOn_ball_iff_compactSupDist {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpace p A B} {f : LocalizedHardySpace p A B} :
    TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) ↔
      ∀ n : ℕ, Tendsto (fun i ↦ compactSupDist n (F i) f) l (𝓝 0) := by
  constructor
  · intro hloc n
    have hunif : TendstoUniformlyOn (fun i z ↦ F i z) f l (Metric.closedBall 0 (exhaustRad n)) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hloc
        (Metric.closedBall 0 (exhaustRad n)) (Metric.closedBall_subset_ball (exhaustRad_lt_one n))
        (isCompact_closedBall 0 (exhaustRad n))
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hunif (ε / 2) (half_pos hε)] with i hi
    have hnn := compactSupDist_nonneg n (F i).continuousOn f.continuousOn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hle : compactSupDist n (F i) f ≤ ε / 2 := by
      refine csSup_le ((Metric.nonempty_closedBall.mpr (exhaustRad_nonneg n)).image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hdz := hi z hz
      rw [Complex.dist_eq, norm_sub_rev] at hdz
      exact hdz.le
    linarith
  · intro hsup
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
    obtain ⟨n, hn⟩ := exists_exhaustRad_ge (mem_ball_zero_iff.mp (hK_sub hz₀))
    have hK_cb : K ⊆ Metric.closedBall 0 (exhaustRad n) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff]; exact (hmax hz).trans hn
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hsup n) ε hε] with i hi z hz
    have hnn := compactSupDist_nonneg n (F i).continuousOn f.continuousOn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hi
    rw [dist_comm, Complex.dist_eq]
    exact (le_csSup (compactSupDist_bddAbove n (F i).continuousOn f.continuousOn)
      ⟨z, hK_cb hz, rfl⟩).trans_lt hi

/-- Characterization of filter convergence in `LocalizedHardySpace p A B`: `F i → f` iff
`arcSemiDist p A B (F i - f) → 0` and `F i → f` locally uniformly on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {F : ι → LocalizedHardySpace p A B}
    {f : LocalizedHardySpace p A B} :
    Tendsto F l (𝓝 f) ↔
      Tendsto (fun i ↦ arcSemiDist p A B (F i - f)) l (𝓝 0) ∧
      TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) := by
  have ha_nn : ∀ i, 0 ≤ arcSemiDist p A B (F i - f) := fun i ↦
    arcSemiDist_nonneg (F i - f).continuousOn (F i - f).hardyBound
  have hc_nn : ∀ i, 0 ≤ compactExhaustionDist (F i) f := fun i ↦
    compactExhaustionDist_nonneg (F i) f
  have hcomp_iff : Tendsto (fun i ↦ compactExhaustionDist (F i) f) l (𝓝 0) ↔
      TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) :=
    tendsto_compactExhaustionDist_iff_compactSupDist.trans
      tendstoLocallyUniformlyOn_ball_iff_compactSupDist.symm
  rw [Metric.tendsto_nhds]
  constructor
  · intro hF
    refine ⟨?_, hcomp_iff.mp ?_⟩
    · rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hF ε hε] with i hi
      rw [dist_def] at hi; rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn i)]
      linarith [hc_nn i]
    · rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hF ε hε] with i hi
      rw [dist_def] at hi; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_nn i)]
      linarith [ha_nn i]
  · rintro ⟨ha, hloc⟩ ε hε
    filter_upwards [Metric.tendsto_nhds.mp ha (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp (hcomp_iff.mpr hloc) (ε / 2) (half_pos hε)] with i hia hic
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn i)] at hia
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_nn i)] at hic
    rw [dist_def]; linarith

/-- Convergence in `LocalizedHardySpace p A B` implies locally uniform convergence on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpace p A B} {f : LocalizedHardySpace p A B}
    (hF : Tendsto F l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) :=
  (tendsto_iff.mp hF).2

/-- Convergence in `LocalizedHardySpace p A B` implies locally uniform convergence of all iterated
derivatives `iteratedDeriv n (F i)` to `iteratedDeriv n f` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_iteratedDeriv_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpace p A B} {f : LocalizedHardySpace p A B}
    (hF : Tendsto F l (𝓝 f)) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i z ↦ iteratedDeriv n (F i) z) (iteratedDeriv n f) l
      (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using tendstoLocallyUniformlyOn_of_tendsto hF
  | succ n ih =>
    have hdiff : ∀ᶠ i in l,
        DifferentiableOn ℂ (fun z ↦ iteratedDeriv n (F i) z) (Metric.ball (0 : ℂ) 1) :=
      Eventually.of_forall fun i ↦ differentiableOn_iteratedDeriv (F i) n
    have hderiv := ih.deriv hdiff Metric.isOpen_ball
    rw [show iteratedDeriv (n + 1) ⇑f = deriv (iteratedDeriv n ⇑f) from iteratedDeriv_succ]
    refine hderiv.congr fun i z _ ↦ ?_
    exact (congrFun (iteratedDeriv_succ (n := n) (f := ⇑(F i))) z).symm

/-- Nonnegativity of `arcSemiDist p A B f` for `f : LocalizedHardySpace p A B`. -/
theorem arcSemiDist_nonneg_of_mem (f : LocalizedHardySpace p A B) :
    0 ≤ arcSemiDist p A B f :=
  arcSemiDist_nonneg f.continuousOn f.hardyBound

omit [Fact (0 < p)] [Fact (A < B)] in
/-- Nonnegativity of `compactExhaustionDist f g` for `f g : LocalizedHardySpace p A B`. -/
theorem compactExhaustionDist_nonneg_of_mem (f g : LocalizedHardySpace p A B) :
    0 ≤ compactExhaustionDist f g :=
  compactExhaustionDist_nonneg f g

omit [Fact (A < B)] in
/-- Pointwise evaluation bound for `arcSup A B f r` by `arcSemiDist ⊤ A B f`. -/
theorem arcSup_le_arcSemiDist_of_mem {f : LocalizedHardySpace ⊤ A B}
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcSup A B f r ≤ arcSemiDist ⊤ A B f :=
  arcSup_le_arcSemiDist f.hardyBound hr

/-- Pointwise evaluation bound for `(arcMean p.toReal A B f r) ^ (1 / p.toReal)` by
`arcSemiDist p A B f` in the Banach regime `1 ≤ p < ⊤`. -/
theorem arcMean_rpow_le_arcSemiDist_of_mem {q : ℝ≥0∞} (hq : q ≠ ⊤) (hq1 : 1 ≤ q)
    {f : LocalizedHardySpace q A B} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (arcMean q.toReal A B f r) ^ (1 / q.toReal) ≤ arcSemiDist q A B f :=
  arcMean_rpow_le_arcSemiDist hq hq1 f.hardyBound hr

/-- Pointwise evaluation bound for `arcMean p.toReal A B f r` by `arcSemiDist p A B f` in
the sub-unit regime `0 < p < 1`. -/
theorem arcMean_le_arcSemiDist_of_mem {q : ℝ≥0∞} (hq : q ≠ ⊤) (hq1 : ¬ 1 ≤ q)
    {f : LocalizedHardySpace q A B} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean q.toReal A B f r ≤ arcSemiDist q A B f :=
  arcMean_le_arcSemiDist hq hq1 f.hardyBound hr

omit [Fact (0 < p)] [Fact (A < B)] in
/-- Equivalence between `compactExhaustionDist (F i) f → 0` and locally uniform convergence on
`Metric.ball (0 : ℂ) 1`. -/
theorem compactExhaustionDist_tendsto_zero_iff {ι : Type*} {l : Filter ι}
    {F : ι → LocalizedHardySpace p A B} {f : LocalizedHardySpace p A B} :
    Tendsto (fun i ↦ compactExhaustionDist (F i) f) l (𝓝 0) ↔
      TendstoLocallyUniformlyOn (fun i z ↦ F i z) f l (Metric.ball (0 : ℂ) 1) :=
  tendsto_compactExhaustionDist_iff_compactSupDist.trans
    tendstoLocallyUniformlyOn_ball_iff_compactSupDist.symm

/-- Every Cauchy sequence in `LocalizedHardySpace p A B` converges locally uniformly on
`Metric.ball (0 : ℂ) 1` to a holomorphic function `g`. -/
theorem exists_differentiableOn_tendstoLocallyUniformlyOn_of_cauchySeq
    {u : ℕ → LocalizedHardySpace p A B} (hu : CauchySeq u) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ u k z) g atTop (Metric.ball (0 : ℂ) 1) := by
  have hunif : ∀ n : ℕ, UniformCauchySeqOn (fun k z ↦ u k z) atTop
      (Metric.closedBall (0 : ℂ) (exhaustRad n)) := fun n ↦ by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu _
      (by positivity : 0 < (1 / 2 : ℝ) ^ (n + 2) * (ε / (1 + ε)))
    refine ⟨N, fun i hi j hj z hz ↦ ?_⟩
    have hdist := hN i hi j hj; rw [dist_def] at hdist
    have ha_nn : 0 ≤ arcSemiDist p A B (u i - u j) :=
      arcSemiDist_nonneg (u i - u j).continuousOn (u i - u j).hardyBound
    have hc : compactExhaustionDist (u i) (u j) < (1 / 2 : ℝ) ^ (n + 2) * (ε / (1 + ε)) := by
      linarith
    have hs := summable_compactSupDist_quarter (u i).continuousOn (u j).continuousOn
    rw [compactExhaustionDist_eq_tsum] at hc
    change ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) *
        (compactSupDist m (u i) (u j) / (1 + compactSupDist m (u i) (u j))) <
      (1 / 2 : ℝ) ^ (n + 2) * (ε / (1 + ε)) at hc
    have hterm := (hs.le_tsum n fun m _ ↦ by
      have hmm := compactSupDist_nonneg m (u i).continuousOn (u j).continuousOn
      exact mul_nonneg (by positivity) (div_nonneg hmm (by linarith))).trans_lt hc
    have hlt_div : compactSupDist n (u i) (u j) / (1 + compactSupDist n (u i) (u j)) <
        ε / (1 + ε) := lt_of_mul_lt_mul_left hterm (by positivity)
    have hnn := compactSupDist_nonneg n (u i).continuousOn (u j).continuousOn
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hlt_div
    have hsup_lt : compactSupDist n (u i) (u j) < ε := by nlinarith
    rw [Complex.dist_eq]
    exact (le_csSup (compactSupDist_bddAbove n (u i).continuousOn (u j).continuousOn)
      ⟨z, hz, rfl⟩).trans_lt hsup_lt
  have hex_lim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∃ w : ℂ, Tendsto (fun k ↦ u k z) atTop (𝓝 w) := fun z hz ↦ by
    obtain ⟨n, hn⟩ := exists_exhaustRad_ge (mem_ball_zero_iff.mp hz)
    exact cauchy_map_iff_exists_tendsto.mp ((hunif n).cauchy_map (mem_closedBall_zero_iff.mpr hn))
  choose! g hg_lim using hex_lim
  have hg_unif : ∀ n : ℕ, TendstoUniformlyOn (fun k z ↦ u k z) g atTop
      (Metric.closedBall (0 : ℂ) (exhaustRad n)) := fun n ↦
    (hunif n).tendstoUniformlyOn_of_tendsto fun z hz ↦
      hg_lim z (Metric.closedBall_subset_ball (exhaustRad_lt_one n) hz)
  have hg_loc : TendstoLocallyUniformlyOn (fun k z ↦ u k z) g atTop (Metric.ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
    obtain ⟨n, hn⟩ := exists_exhaustRad_ge (mem_ball_zero_iff.mp (hK_sub hz₀))
    exact (hg_unif n).mono fun z hz ↦ mem_closedBall_zero_iff.mpr ((hmax hz).trans hn)
  exact ⟨g, hg_loc.differentiableOn (Eventually.of_forall fun k ↦ (u k).differentiableOn)
    Metric.isOpen_ball, hg_loc⟩

omit [Fact (0 < p)] [Fact (A < B)] in
/-- Every point `r * exp (I * θ)` with `r ∈ [0, 1)` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem radialArcPoint_mem_ball_of_mem {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 :=
  radialArcPoint_mem_ball hr θ

omit [Fact (0 < p)] [Fact (A < B)] in
/-- Continuity of `θ ↦ ‖f (r * exp (I * θ))‖ ^ q` for `0 ≤ q`, `f` continuous on the unit disc,
and `r ∈ [0, 1)`. -/
theorem continuous_arcNorm_rpow_of_continuousOn {q : ℝ} (hq : 0 ≤ q) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ q :=
  continuous_arcNorm_rpow hq hf hr

omit [Fact (0 < p)] [Fact (A < B)] in
/-- Nonnegativity of `arcMean q A B f r` for `A ≤ B`. -/
theorem arcMean_nonneg_of_le {q : ℝ} (hAB : A ≤ B) (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ arcMean q A B f r :=
  arcMean_nonneg hAB f r

omit [Fact (0 < p)] [Fact (A < B)] in
/-- General quasi-triangle inequality for `arcMean q A B` (`0 < q`). -/
theorem arcMean_add_le_of_pos {q : ℝ} (hq : 0 < q) (hAB : A ≤ B)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcMean q A B (fun z ↦ f z + g z) r ≤
      max 1 ((2 : ℝ) ^ (q - 1)) * (arcMean q A B f r + arcMean q A B g r) :=
  arcMean_add_le_general hq hAB hf hg hr

omit [Fact (0 < p)] [Fact (A < B)] in
/-- Upper boundedness of the image `θ ↦ ‖f (r * exp (I * θ))‖` on `[A, B]`. -/
theorem arcSup_bddAbove_of_continuousOn {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    BddAbove ((fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) '' Set.Icc A B) :=
  arcSup_bddAbove hf hr

omit [Fact (0 < p)] [Fact (A < B)] in
/-- Triangle inequality for `arcSup A B` when `A ≤ B`. -/
theorem arcSup_add_le_of_le (hAB : A ≤ B) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    arcSup A B (fun z ↦ f z + g z) r ≤ arcSup A B f r + arcSup A B g r :=
  arcSup_add_le hAB hf hg hr

/-- Pointwise bound on `compactExhaustionDist f 0` via `dist f 0 - arcSemiDist p A B f`. -/
theorem compactExhaustionDist_sub_zero_eq (f : LocalizedHardySpace p A B) :
    compactExhaustionDist f 0 = dist f 0 - arcSemiDist p A B f := by
  rw [dist_def]
  have hsub0 : (⇑f - ⇑(0 : LocalizedHardySpace p A B) : ℂ → ℂ) = ⇑f := funext fun z ↦ by
    rw [Pi.sub_apply, zero_apply, sub_zero]
  have h0' : (⇑(0 : LocalizedHardySpace p A B) : ℂ → ℂ) = 0 := rfl
  rw [hsub0, h0']
  ring

end FSpaceMetricAndTopology

end FMetric

end LocalizedHardySpace

end Complex
