/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.SubOne
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Harmonic Hardy Spaces $h^p(\mathbb{D})$ ($0 < p < \infty$)

This module constructs the canonical F-space `Complex.HarmonicHardySpace p` representing the
classical harmonic Hardy space $h^p(\mathbb{D})$ of real-valued harmonic functions on the open unit
disc for the full range $0 < p < \infty$:

1. **Harmonic radial means & carrier**: `Complex.harmonicRadialMean`, its interval-integral
   representation on $[-\pi, \pi]$ (`Complex.harmonicRadialMean_eq_intervalIntegral`),
   `Complex.HarmonicHardySpace.SatisfiesBound`, `Complex.HarmonicHardySpace`,
   `Complex.HarmonicHardySpace.mkOfHarmonicOnNhd`, `AddCommGroup`, `Module ℝ`, quasi-norm `‖u‖`,
   $p$-subadditivity (`p ≤ 1`), Minkowski's inequality (`1 ≤ p`), canonical translation-invariant
   `MetricSpace` (`dist u v = if p < 1 then ‖u - v‖ ^ p else ‖u - v‖`), and `NormedAddCommGroup` /
   `NormedSpace ℝ` for `1 ≤ p`.
2. **Interior growth & completeness**: Jensen monotonicity of radial means
   `Complex.HarmonicHardySpace.harmonicRadialMean_rpow_le_of_le`, uniform compact-subset pointwise
   bound `Complex.HarmonicHardySpace.exists_norm_le_const_mul_norm` across all `0 < p < ∞`
   (combining Poisson representation for `1 ≤ p` with a dyadic mean-value / Moser iteration for
   `0 < p < 1`), locally uniform convergence `tendstoLocallyUniformlyOn_of_tendsto`, and
   completeness `instCompleteSpace`.

## Main declarations

- `Complex.harmonicRadialMean`, `Complex.harmonicRadialMean_def`,
  `Complex.harmonicRadialMean_eq_intervalIntegral`,
  `Complex.harmonicRadialMean_add_le_general`,
  `Complex.HarmonicHardySpace.SatisfiesBound`, `Complex.HarmonicHardySpace`,
  `Complex.HarmonicHardySpace.ext`, `Complex.HarmonicHardySpace.mkOfHarmonicOnNhd`
- `Complex.HarmonicHardySpace.norm_def`, `Complex.HarmonicHardySpace.norm_rpow_eq_iSup`,
  `Complex.HarmonicHardySpace.norm_add_rpow_le`, `Complex.HarmonicHardySpace.norm_add_le_of_le_one`,
  `Complex.HarmonicHardySpace.norm_add_le_of_one_le`,
  `Complex.HarmonicHardySpace.norm_add_le_general`, `Complex.HarmonicHardySpace.instMetricSpace`,
  `Complex.HarmonicHardySpace.dist_eq_rpow`, `Complex.HarmonicHardySpace.dist_eq_norm`,
  `Complex.HarmonicHardySpace.tendsto_iff_norm_sub_tendsto_zero`
- `Complex.HarmonicHardySpace.harmonicRadialMean_rpow_le_of_le`,
  `Complex.HarmonicHardySpace.exists_norm_le_const_mul_norm`,
  `Complex.HarmonicHardySpace.tendstoLocallyUniformlyOn_of_tendsto`,
  `Complex.HarmonicHardySpace.instCompleteSpace`

## References

* C. Pandis, *Some results of topological genericity*, arXiv:2309.15042 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Complex.DiskHardyFSpace

/-! ### Section 1: Harmonic Radial Means and Carrier `HarmonicHardySpace` -/

/-- The radial $p$-th power mean $\int_{\mathbb{T}} |u(r e^{2\pi i \theta})|^p \, d\theta$ of a
real-valued function `u : ℂ → ℝ` with respect to `PolydiscHardyCore.unitCircleMeasure`. -/
noncomputable def harmonicRadialMean (p : ℝ) (u : ℂ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ, |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p
    ∂PolydiscHardyCore.unitCircleMeasure

/-- Definitional expansion of `Complex.harmonicRadialMean`. -/
theorem harmonicRadialMean_def (p : ℝ) (u : ℂ → ℝ) (r : ℝ) :
    harmonicRadialMean p u r =
      ∫ θ, |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := rfl

private lemma coe_toCircle_eq_circleChar (θ : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle θ : ℂ) = PolydiscHardyCore.circleChar θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, PolydiscHardyCore.circleChar_coe_real]
    congr 1; push_cast; ring

private lemma integral_unitCircleMeasure_circleChar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (R : ℝ) :
    ∫ θ, g ((R : ℂ) * PolydiscHardyCore.circleChar θ)
      ∂PolydiscHardyCore.unitCircleMeasure = Real.circleAverage g 0 R := by
  let hfact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) g 0 R
  rw [← PolydiscHardyCore.unitCircleMeasure_def] at h
  simpa only [add_zero, coe_toCircle_eq_circleChar] using h

private lemma harmonicRadialMean_eq_circleAverage (p : ℝ) (u : ℂ → ℝ) (r : ℝ) :
    harmonicRadialMean p u r = Real.circleAverage (fun z ↦ |u z| ^ p) 0 r :=
  integral_unitCircleMeasure_circleChar (fun z ↦ |u z| ^ p) r

/-- Interval-integral formula for `harmonicRadialMean p u r` over `[-π, π]`:
`(2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, |u (r * exp (I * θ))| ^ p`. -/
theorem harmonicRadialMean_eq_intervalIntegral (p : ℝ) (u : ℂ → ℝ) (r : ℝ) :
    harmonicRadialMean p u r =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          |u ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))| ^ p := by
  let hfact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [harmonicRadialMean_def, PolydiscHardyCore.unitCircleMeasure_def,
    AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) (-(1 / 2 : ℝ))]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      |u ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)))| ^ p =
        |u ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)))| ^ p := fun t ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real,
      show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring]
  simp_rw [hcomp]
  have hint := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ |u ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))| ^ p)
    (a := -(1 / 2 : ℝ)) (b := -(1 / 2 : ℝ) + 1) (c := 2 * Real.pi) Real.two_pi_pos.ne'
  have ha : (2 * Real.pi) * -(1 / 2 : ℝ) = -Real.pi := by ring
  have hb : (2 * Real.pi) * (-(1 / 2 : ℝ) + 1) = Real.pi := by ring
  rw [ha, hb, smul_eq_mul] at hint
  exact hint

/-- Nonnegativity of `harmonicRadialMean`. -/
theorem harmonicRadialMean_nonneg (p : ℝ) (u : ℂ → ℝ) (r : ℝ) :
    0 ≤ harmonicRadialMean p u r :=
  MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- For `0 < p`, `harmonicRadialMean p 0 r = 0`. -/
theorem harmonicRadialMean_zero {p : ℝ} (hp : 0 < p) (r : ℝ) :
    harmonicRadialMean p 0 r = 0 := by
  simp [harmonicRadialMean_def, Real.zero_rpow hp.ne']

/-- Pointwise negation leaves `harmonicRadialMean` unchanged. -/
theorem harmonicRadialMean_neg (p : ℝ) (u : ℂ → ℝ) (r : ℝ) :
    harmonicRadialMean p (fun z ↦ -u z) r = harmonicRadialMean p u r := by
  simp [harmonicRadialMean_def]

/-- Real scalar multiplication scales `harmonicRadialMean p` by `|c| ^ p`. -/
theorem harmonicRadialMean_smul (p : ℝ) (c : ℝ) (u : ℂ → ℝ) (r : ℝ) :
    harmonicRadialMean p (fun z ↦ c * u z) r = |c| ^ p * harmonicRadialMean p u r := by
  simp only [harmonicRadialMean_def, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  exact MeasureTheory.integral_const_mul _ _

private lemma radialPoint_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr.2

private lemma continuous_abs_rpow_radial {p : ℝ} (hp : 0 < p) {u : ℂ → ℝ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦
      |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p :=
  ((hu.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (radialPoint_mem_ball hr)).norm).rpow_const fun _ ↦ Or.inr hp.le

private lemma integrable_abs_rpow_radial {p : ℝ} (hp : 0 < p) {u : ℂ → ℝ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦
      |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p)
      PolydiscHardyCore.unitCircleMeasure :=
  (continuous_abs_rpow_radial hp hu hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma rpow_add_le_mul_rpow_add_rpow {q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) : (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
  lift a to NNReal using ha; lift b to NNReal using hb
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hq

private lemma harmonicRadialMean_add_le_of_le_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {u v : ℂ → ℝ} (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p (fun z ↦ u z + v z) r ≤
      harmonicRadialMean p u r + harmonicRadialMean p v r := by
  have hui := integrable_abs_rpow_radial hp hu hr
  have hvi := integrable_abs_rpow_radial hp hv hr
  simp_rw [harmonicRadialMean_def]
  rw [← MeasureTheory.integral_add hui hvi]
  exact MeasureTheory.integral_mono (integrable_abs_rpow_radial hp (hu.add hv) hr)
    (hui.add hvi) fun _ ↦ (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp.le).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp.le hp1)

/-- Quasi-subadditivity of `harmonicRadialMean p` on `[0, 1)` for continuous functions on the
unit disc and `0 < p`. -/
theorem harmonicRadialMean_add_le_general {p : ℝ} (hp : 0 < p)
    {u v : ℂ → ℝ} (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hv : ContinuousOn v (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p (fun z ↦ u z + v z) r ≤
      max 1 ((2 : ℝ) ^ (p - 1)) * (harmonicRadialMean p u r + harmonicRadialMean p v r) := by
  have hsum := add_nonneg (harmonicRadialMean_nonneg p u r) (harmonicRadialMean_nonneg p v r)
  rcases le_total p 1 with hp1 | hp1
  · exact (harmonicRadialMean_add_le_of_le_one hp hp1 hu hv hr).trans <| by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (p - 1))) hsum
  · have hui := integrable_abs_rpow_radial hp hu hr
    have hvi := integrable_abs_rpow_radial hp hv hr
    have hle : harmonicRadialMean p (fun z ↦ u z + v z) r ≤
        (2 : ℝ) ^ (p - 1) * (harmonicRadialMean p u r + harmonicRadialMean p v r) := by
      simp_rw [harmonicRadialMean_def]
      rw [← MeasureTheory.integral_add hui hvi, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono (integrable_abs_rpow_radial hp (hu.add hv) hr)
        ((hui.add hvi).const_mul _) fun _ ↦
          (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp.le).trans
            (rpow_add_le_mul_rpow_add_rpow (abs_nonneg _) (abs_nonneg _) hp1)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)

namespace HarmonicHardySpace

/-- Uniform boundedness of the radial $L^p$ means of `u : ℂ → ℝ` on `[0, 1)`. -/
def SatisfiesBound (p : ℝ) (u : ℂ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, harmonicRadialMean p u r ≤ M

/-- Definitional equivalence for `Complex.HarmonicHardySpace.SatisfiesBound`. -/
theorem satisfiesBound_iff (p : ℝ) (u : ℂ → ℝ) :
    SatisfiesBound p u ↔ ∃ M : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, harmonicRadialMean p u r ≤ M :=
  Iff.rfl

end HarmonicHardySpace

/-- The harmonic Hardy space $h^p(\mathbb{D})$ ($0 < p < \infty$) of real-valued harmonic
functions on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) with
uniformly bounded radial $L^p$ means. -/
structure HarmonicHardySpace (p : ℝ) where
  /-- The underlying real-valued function on `ℂ`. -/
  toFun : ℂ → ℝ
  /-- Canonical normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0
  /-- Harmonicity on `Metric.ball (0 : ℂ) 1`. -/
  harmonicOnNhd' : InnerProductSpace.HarmonicOnNhd toFun (Metric.ball (0 : ℂ) 1)
  /-- Uniform boundedness of radial $L^p$ means on `[0, 1)`. -/
  hardyBound' : HarmonicHardySpace.SatisfiesBound p toFun

namespace HarmonicHardySpace

section Core

variable {p : ℝ}

/-- Function-like coercion evaluating `u : HarmonicHardySpace p` on `ℂ`. -/
instance instFunLike : FunLike (HarmonicHardySpace p) ℂ ℝ where
  coe := HarmonicHardySpace.toFun
  coe_injective u v h := by cases u; cases v; congr

/-- Every element of `HarmonicHardySpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_notMem (u : HarmonicHardySpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    u z = 0 := u.eq_zero_of_notMem' z hz

/-- Two elements of `HarmonicHardySpace p` coincide iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {u v : HarmonicHardySpace p} (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = v z) : u = v :=
  DFunLike.ext u v fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]

/-- Every element of `HarmonicHardySpace p` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd (u : HarmonicHardySpace p) :
    InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) := u.harmonicOnNhd'

/-- Every element of `HarmonicHardySpace p` is harmonic at each point of `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicAt (u : HarmonicHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    InnerProductSpace.HarmonicAt u z := u.harmonicOnNhd' z hz

/-- Every element of `HarmonicHardySpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (u : HarmonicHardySpace p) : ContinuousOn u (Metric.ball (0 : ℂ) 1) :=
  u.harmonicOnNhd.continuousOn

/-- Every element of `HarmonicHardySpace p` satisfies `SatisfiesBound p`. -/
theorem hardyBound (u : HarmonicHardySpace p) : SatisfiesBound p u := u.hardyBound'

/-- Construct an element of `HarmonicHardySpace p` from any harmonic function on
`Metric.ball (0 : ℂ) 1` satisfying `SatisfiesBound p`, cutting off to `0` outside the disc. -/
noncomputable def mkOfHarmonicOnNhd (u : ℂ → ℝ)
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesBound p u) : HarmonicHardySpace p where
  toFun := fun z ↦ by classical exact if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0
  eq_zero_of_notMem' z hz := by classical simp [hz]
  harmonicOnNhd' := by
    classical
    intro z hz
    have hev : (fun w ↦ if w ∈ Metric.ball (0 : ℂ) 1 then u w else 0) =ᶠ[𝓝 z] u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      simp [hw]
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hu z hz)
  hardyBound' := by
    classical
    rcases hb with ⟨M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hcongr :
        harmonicRadialMean p (fun z ↦ if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0) r =
          harmonicRadialMean p u r :=
      MeasureTheory.integral_congr_ae <| Eventually.of_forall fun θ ↦ by
        simp [radialPoint_mem_ball hr θ]
    rw [hcongr]
    exact hM r hr

@[simp]
theorem mkOfHarmonicOnNhd_apply_of_mem {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesBound p u) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mkOfHarmonicOnNhd u hu hb z = u z := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0) = u z
  simp [hz]

@[simp]
theorem mkOfHarmonicOnNhd_apply_of_notMem {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hb : SatisfiesBound p u) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mkOfHarmonicOnNhd u hu hb z = 0 := by
  classical
  change (if z ∈ Metric.ball (0 : ℂ) 1 then u z else 0) = 0
  simp [hz]

/-- Pointwise negation on `HarmonicHardySpace p`. -/
instance instNeg : Neg (HarmonicHardySpace p) where
  neg u :=
    { toFun := fun z ↦ -u z
      eq_zero_of_notMem' := fun z hz ↦ by simp [u.eq_zero_of_notMem hz]
      harmonicOnNhd' := u.harmonicOnNhd.neg
      hardyBound' := by
        rcases u.hardyBound with ⟨M, hM⟩
        exact ⟨M, fun r hr ↦ (harmonicRadialMean_neg p u r).trans_le (hM r hr)⟩ }

@[simp]
theorem neg_apply (u : HarmonicHardySpace p) (z : ℂ) : (-u) z = -u z := rfl

/-- Real scalar multiplication on `HarmonicHardySpace p`. -/
instance instSMul : SMul ℝ (HarmonicHardySpace p) where
  smul c u :=
    { toFun := fun z ↦ c * u z
      eq_zero_of_notMem' := fun z hz ↦ by simp [u.eq_zero_of_notMem hz]
      harmonicOnNhd' := u.harmonicOnNhd.const_smul
      hardyBound' := by
        rcases u.hardyBound with ⟨M, hM⟩
        refine ⟨|c| ^ p * M, fun r hr ↦ ?_⟩
        rw [harmonicRadialMean_smul]
        exact mul_le_mul_of_nonneg_left (hM r hr) (Real.rpow_nonneg (abs_nonneg c) p) }

@[simp]
theorem smul_apply (c : ℝ) (u : HarmonicHardySpace p) (z : ℂ) : (c • u) z = c * u z := rfl

/-- Canonical $h^p(\mathbb{D})$ quasi-norm (a norm when `1 ≤ p`) given by the `1 / p`-th power of
the supremum of radial $L^p$ means on `[0, 1)`. -/
noncomputable instance instNorm : Norm (HarmonicHardySpace p) where
  norm u :=
    (⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, harmonicRadialMean p u r.val) ^ (1 / p)

/-- Definitional expansion of `‖u‖` on `HarmonicHardySpace p`. -/
theorem norm_def (u : HarmonicHardySpace p) :
    ‖u‖ = (⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, harmonicRadialMean p u r.val) ^ (1 / p) := rfl

private lemma nonempty_radii : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
  ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩⟩

private lemma bddAbove_harmonicRadialMean (u : HarmonicHardySpace p) :
    BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
      harmonicRadialMean p u r.val) := by
  rcases u.hardyBound with ⟨M, hM⟩
  exact ⟨M, by rintro _ ⟨r, rfl⟩; exact hM r.val r.property⟩

private lemma iSup_harmonicRadialMean_nonneg (u : HarmonicHardySpace p) :
    0 ≤ ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, harmonicRadialMean p u r.val := by
  let r₀ : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
  exact (harmonicRadialMean_nonneg p u r₀.val).trans
    (le_ciSup (bddAbove_harmonicRadialMean u) r₀)

/-- Nonnegativity of the `HarmonicHardySpace p` quasi-norm. -/
theorem norm_nonneg (u : HarmonicHardySpace p) : 0 ≤ ‖u‖ :=
  Real.rpow_nonneg (iSup_harmonicRadialMean_nonneg u) (1 / p)

/-- Negation invariance of the `HarmonicHardySpace p` quasi-norm. -/
@[simp]
theorem norm_neg (u : HarmonicHardySpace p) : ‖-u‖ = ‖u‖ := by
  simp only [norm_def]
  congr 1; congr 1; funext r
  exact harmonicRadialMean_neg p u r.val

end Core

section AlgebraicAndQuasiNorm

variable {p : ℝ} [Fact (0 < p)]

private lemma hp_pos : (0 : ℝ) < p := Fact.out

/-- Zero element of `HarmonicHardySpace p`. -/
instance instZero : Zero (HarmonicHardySpace p) where
  zero :=
    { toFun := 0
      eq_zero_of_notMem' := fun _ _ ↦ rfl
      harmonicOnNhd' := InnerProductSpace.harmonicOnNhd_const 0
      hardyBound' := ⟨0, fun r _ ↦ (harmonicRadialMean_zero (Fact.out : 0 < p) r).le⟩ }

@[simp]
theorem zero_apply (z : ℂ) : (0 : HarmonicHardySpace p) z = 0 := rfl

/-- Pointwise addition on `HarmonicHardySpace p`. -/
instance instAdd : Add (HarmonicHardySpace p) where
  add u v :=
    { toFun := fun z ↦ u z + v z
      eq_zero_of_notMem' := fun z hz ↦ by simp [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]
      harmonicOnNhd' := u.harmonicOnNhd.add v.harmonicOnNhd
      hardyBound' := by
        rcases u.hardyBound with ⟨Mu, hMu⟩
        rcases v.hardyBound with ⟨Mv, hMv⟩
        refine ⟨max 1 ((2 : ℝ) ^ (p - 1)) * (Mu + Mv), fun r hr ↦ ?_⟩
        exact (harmonicRadialMean_add_le_general (Fact.out : 0 < p)
          u.continuousOn v.continuousOn hr).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hMu r hr) (hMv r hr)) (by positivity)) }

@[simp]
theorem add_apply (u v : HarmonicHardySpace p) (z : ℂ) : (u + v) z = u z + v z := rfl

/-- Pointwise subtraction on `HarmonicHardySpace p`. -/
instance instSub : Sub (HarmonicHardySpace p) where
  sub u v := u + -v

@[simp]
theorem sub_apply (u v : HarmonicHardySpace p) (z : ℂ) : (u - v) z = u z - v z :=
  (sub_eq_add_neg (u z) (v z)).symm

/-- Additive commutative group structure on `HarmonicHardySpace p` for `0 < p`. -/
instance instAddCommGroup : AddCommGroup (HarmonicHardySpace p) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w := ext fun z _ ↦ add_assoc (u z) (v z) (w z)
  zero_add u := ext fun z _ ↦ zero_add (u z)
  add_zero u := ext fun z _ ↦ add_zero (u z)
  neg_add_cancel u := ext fun z _ ↦ neg_add_cancel (u z)
  add_comm u v := ext fun z _ ↦ add_comm (u z) (v z)
  sub_eq_add_neg _ _ := rfl

/-- Real vector space structure on `HarmonicHardySpace p`. -/
instance instModule : Module ℝ (HarmonicHardySpace p) where
  one_smul u := ext fun z _ ↦ one_mul (u z)
  mul_smul a b u := ext fun z _ ↦ mul_assoc a b (u z)
  smul_zero a := ext fun _ _ ↦ mul_zero a
  smul_add a u v := ext fun z _ ↦ mul_add a (u z) (v z)
  add_smul a b u := ext fun z _ ↦ add_mul a b (u z)
  zero_smul u := ext fun z _ ↦ zero_mul (u z)

/-- The `p`-th power of `‖u‖` equals the `iSup` of `harmonicRadialMean p u r` over `[0, 1)`. -/
theorem norm_rpow_eq_iSup (u : HarmonicHardySpace p) :
    ‖u‖ ^ p = ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, harmonicRadialMean p u r.val := by
  rw [norm_def, ← Real.rpow_mul (iSup_harmonicRadialMean_nonneg u),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Every radial mean on `[0, 1)` is bounded by `‖u‖ ^ p`. -/
theorem harmonicRadialMean_le_norm_rpow (u : HarmonicHardySpace p) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p u r ≤ ‖u‖ ^ p := by
  rw [norm_rpow_eq_iSup]
  exact le_ciSup (bddAbove_harmonicRadialMean u) ⟨r, hr⟩

/-- A uniform radial-mean bound on `[0, 1)` yields a quasi-norm bound in `HarmonicHardySpace p`. -/
theorem norm_le_of_forall_harmonicRadialMean_le (u : HarmonicHardySpace p) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ Set.Ico (0 : ℝ) 1, harmonicRadialMean p u r ≤ M ^ p) :
    ‖u‖ ≤ M := by
  have hp0 : 0 < p := hp_pos
  have hrpow : ‖u‖ ^ p ≤ M ^ p := by
    rw [norm_rpow_eq_iSup]
    have hne_rad : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii
    exact ciSup_le fun r ↦ hM r.val r.property
  calc
    ‖u‖ = (‖u‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg u) p) hrpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM0, mul_one_div_cancel hp0.ne', Real.rpow_one]

@[simp]
theorem norm_zero : ‖(0 : HarmonicHardySpace p)‖ = 0 := by
  have hp0 : 0 < p := hp_pos
  refine le_antisymm ?_ (norm_nonneg 0)
  refine norm_le_of_forall_harmonicRadialMean_le 0 le_rfl fun r _ ↦ ?_
  change harmonicRadialMean p (0 : ℂ → ℝ) r ≤ (0 : ℝ) ^ p
  rw [Real.zero_rpow hp0.ne', harmonicRadialMean_zero hp0]

private lemma exists_radial_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ = z := by
  refine ⟨‖z‖, ⟨_root_.norm_nonneg z, mem_ball_zero_iff.mp hz⟩,
    ((Complex.arg z / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [PolydiscHardyCore.circleChar_coe_real]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) =
        (Complex.arg z : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [harg]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Definiteness of the `HarmonicHardySpace p` quasi-norm. -/
@[simp]
theorem norm_eq_zero {u : HarmonicHardySpace p} : ‖u‖ = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ext fun z hz ↦ ?_, fun h ↦ by rw [h, norm_zero]⟩
  have hp0 : 0 < p := hp_pos
  obtain ⟨r, hr, θ, rfl⟩ := exists_radial_eq hz
  have hmean0 : harmonicRadialMean p u r = 0 := by
    refine le_antisymm ?_ (harmonicRadialMean_nonneg p u r)
    calc harmonicRadialMean p u r ≤ ‖u‖ ^ p := harmonicRadialMean_le_norm_rpow u hr
      _ = 0 := by rw [h, Real.zero_rpow hp0.ne']
  let hfact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hopen_pos : Measure.IsOpenPosMeasure PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    infer_instance
  have hae : (fun φ : AddCircle (1 : ℝ) ↦
      |u ((r : ℂ) * PolydiscHardyCore.circleChar φ)| ^ p) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      (fun _ ↦ (0 : ℝ)) :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (integrable_abs_rpow_radial hp0 u.continuousOn hr)).mp hmean0
  have hfn0 : |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p = 0 :=
    congrFun (Continuous.ae_eq_iff_eq PolydiscHardyCore.unitCircleMeasure
      (continuous_abs_rpow_radial hp0 u.continuousOn hr) continuous_const |>.mp hae) θ
  have habs0 : |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| = 0 :=
    (Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hfn0
  exact abs_eq_zero.mp habs0

/-- Symmetry of the quasi-norm difference `‖u - v‖ = ‖v - u‖`. -/
theorem norm_sub_rev (u v : HarmonicHardySpace p) : ‖u - v‖ = ‖v - u‖ := by
  rw [← norm_neg (u - v), neg_sub]

@[simp]
theorem norm_smul (c : ℝ) (u : HarmonicHardySpace p) : ‖c • u‖ = |c| * ‖u‖ := by
  have hp0 : 0 < p := hp_pos
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, norm_zero, abs_zero, zero_mul]
  have hrpow : ‖c • u‖ ^ p = (|c| * ‖u‖) ^ p := by
    rw [norm_rpow_eq_iSup, Real.mul_rpow (abs_nonneg c) (norm_nonneg u), norm_rpow_eq_iSup,
      Real.mul_iSup_of_nonneg (Real.rpow_nonneg (abs_nonneg c) p)]
    exact iSup_congr fun r ↦ harmonicRadialMean_smul p c u r.val
  calc
    ‖c • u‖ = (‖c • u‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ = ((|c| * ‖u‖) ^ p) ^ (1 / p) := by rw [hrpow]
    _ = |c| * ‖u‖ := by
      rw [← Real.rpow_mul (mul_nonneg (abs_nonneg c) (norm_nonneg u)),
        mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Sharp $p$-subadditivity of the `HarmonicHardySpace p` quasi-norm for `0 < p ≤ 1`. -/
theorem norm_add_rpow_le (hp1 : p ≤ 1) (u v : HarmonicHardySpace p) :
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + ‖v‖ ^ p := by
  rw [norm_rpow_eq_iSup]
  have hne_rad : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := nonempty_radii
  refine ciSup_le fun r ↦ ?_
  exact (harmonicRadialMean_add_le_of_le_one hp_pos hp1 u.continuousOn v.continuousOn
      r.property).trans
    (add_le_add (harmonicRadialMean_le_norm_rpow u r.property)
      (harmonicRadialMean_le_norm_rpow v r.property))

/-- Sharp quasi-triangle inequality `‖u + v‖ ≤ 2 ^ (1 / p - 1) * (‖u‖ + ‖v‖)` for `0 < p ≤ 1`. -/
theorem norm_add_le_of_le_one (hp1 : p ≤ 1) (u v : HarmonicHardySpace p) :
    ‖u + v‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖u‖ + ‖v‖) := by
  have hp0 : 0 < p := hp_pos
  have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  calc
    ‖u + v‖ = (‖u + v‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (‖u‖ ^ p + ‖v‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p)
        (norm_add_rpow_le hp1 u v) (by positivity)
    _ ≤ (2 : ℝ) ^ (1 / p - 1) * ((‖u‖ ^ p) ^ (1 / p) + (‖v‖ ^ p) ^ (1 / p)) :=
      rpow_add_le_mul_rpow_add_rpow (Real.rpow_nonneg (norm_nonneg u) p)
        (Real.rpow_nonneg (norm_nonneg v) p) h1p
    _ = (2 : ℝ) ^ (1 / p - 1) * (‖u‖ + ‖v‖) := by
      rw [← Real.rpow_mul (norm_nonneg u), ← Real.rpow_mul (norm_nonneg v),
        mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]

private lemma harmonicRadialMean_add_rpow_le (hp1 : 1 ≤ p) (u v : HarmonicHardySpace p) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    harmonicRadialMean p (u + v) r ^ (1 / p) ≤
      harmonicRadialMean p u r ^ (1 / p) + harmonicRadialMean p v r ^ (1 / p) := by
  have hp0 : 0 < p := hp_pos
  set μ := PolydiscHardyCore.unitCircleMeasure
  set fu : AddCircle (1 : ℝ) → ℝ := fun θ ↦ u ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  set fv : AddCircle (1 : ℝ) → ℝ := fun θ ↦ v ((r : ℂ) * PolydiscHardyCore.circleChar θ)
  have hu_cont : Continuous fu := u.continuousOn.comp_continuous
    (continuous_const.mul PolydiscHardyCore.continuous_circleChar) (radialPoint_mem_ball hr)
  have hv_cont : Continuous fv := v.continuousOn.comp_continuous
    (continuous_const.mul PolydiscHardyCore.continuous_circleChar) (radialPoint_mem_ball hr)
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  have h_eLp : ∀ w : AddCircle (1 : ℝ) → ℝ, Continuous w →
      eLpNorm w q μ = ENNReal.ofReal ((∫ θ, |w θ| ^ p ∂μ) ^ (1 / p)) := fun w hw ↦ by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hw.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp0.le]
    have hint : Integrable (fun θ ↦ |w θ| ^ p) μ :=
      (hw.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show (∫⁻ θ, ‖w θ‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ θ, |w θ| ^ p ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      congr 1; funext θ
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le],
      ← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (by positivity)]
  have hnn : ∀ w : AddCircle (1 : ℝ) → ℝ, 0 ≤ (∫ θ, |w θ| ^ p ∂μ) ^ (1 / p) := fun _ ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  have htri := eLpNorm_add_le (f := fu) (g := fv) (μ := μ) hq1
  rw [h_eLp (fu + fv) (hu_cont.add hv_cont), h_eLp fu hu_cont, h_eLp fv hv_cont,
    ← ENNReal.ofReal_add (hnn fu) (hnn fv)] at htri
  simpa only [harmonicRadialMean_def, fu, fv, Pi.add_apply, add_apply] using
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn fu) (hnn fv))).mp htri

/-- Minkowski's triangle inequality `‖u + v‖ ≤ ‖u‖ + ‖v‖` on `HarmonicHardySpace p` for `1 ≤ p`. -/
theorem norm_add_le_of_one_le (hp1 : 1 ≤ p) (u v : HarmonicHardySpace p) :
    ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  have hp0 : 0 < p := hp_pos
  refine norm_le_of_forall_harmonicRadialMean_le (u + v)
    (add_nonneg (norm_nonneg u) (norm_nonneg v)) fun r hr ↦ ?_
  have h1 : harmonicRadialMean p (u + v) r ^ (1 / p) ≤ ‖u‖ + ‖v‖ := by
    calc harmonicRadialMean p (u + v) r ^ (1 / p)
        ≤ harmonicRadialMean p u r ^ (1 / p) + harmonicRadialMean p v r ^ (1 / p) :=
          harmonicRadialMean_add_rpow_le hp1 u v hr
      _ ≤ (‖u‖ ^ p) ^ (1 / p) + (‖v‖ ^ p) ^ (1 / p) :=
          add_le_add
            (Real.rpow_le_rpow (harmonicRadialMean_nonneg p u r)
              (harmonicRadialMean_le_norm_rpow u hr) (by positivity))
            (Real.rpow_le_rpow (harmonicRadialMean_nonneg p v r)
              (harmonicRadialMean_le_norm_rpow v hr) (by positivity))
      _ = ‖u‖ + ‖v‖ := by
          rw [← Real.rpow_mul (norm_nonneg u), ← Real.rpow_mul (norm_nonneg v),
            mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
  calc harmonicRadialMean p (u + v) r
      = (harmonicRadialMean p (u + v) r ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (harmonicRadialMean_nonneg p _ r), one_div_mul_cancel hp0.ne',
          Real.rpow_one]
    _ ≤ (‖u‖ + ‖v‖) ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg (harmonicRadialMean_nonneg p _ r) _) h1 hp0.le

/-- General quasi-triangle inequality valid for all `0 < p < ∞`. -/
theorem norm_add_le_general (u v : HarmonicHardySpace p) :
    ‖u + v‖ ≤ max 1 ((2 : ℝ) ^ (1 / p - 1)) * (‖u‖ + ‖v‖) := by
  have hsum : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg u) (norm_nonneg v)
  rcases le_total p 1 with hp1 | hp1
  · exact (norm_add_le_of_le_one hp1 u v).trans
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((2 : ℝ) ^ (1 / p - 1))) hsum)
  · exact (norm_add_le_of_one_le hp1 u v).trans <| by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ((2 : ℝ) ^ (1 / p - 1))) hsum

/-- Canonical translation-invariant F-space `MetricSpace` on `HarmonicHardySpace p` with metric
`dist u v = if p < 1 then ‖u - v‖ ^ p else ‖u - v‖`. -/
noncomputable instance instMetricSpace : MetricSpace (HarmonicHardySpace p) where
  dist u v := if p < 1 then ‖u - v‖ ^ p else ‖u - v‖
  dist_self u := by
    rw [sub_self, norm_zero]
    split_ifs
    · exact Real.zero_rpow hp_pos.ne'
    · rfl
  dist_comm u v := by rw [norm_sub_rev]
  dist_triangle u v w := by
    have hEq : u - w = (u - v) + (v - w) := by abel
    rw [hEq]
    split_ifs with hp1
    · exact norm_add_rpow_le hp1.le (u - v) (v - w)
    · exact norm_add_le_of_one_le (not_lt.mp hp1) (u - v) (v - w)
  eq_of_dist_eq_zero {u v} huv := by
    have hnorm : ‖u - v‖ = 0 := by
      split_ifs at huv
      · exact (Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp huv
      · exact huv
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Definitional expansion of `dist` on `HarmonicHardySpace p`. -/
theorem dist_def (u v : HarmonicHardySpace p) :
    dist u v = if p < 1 then ‖u - v‖ ^ p else ‖u - v‖ := rfl

/-- Explicit F-metric formula `dist u v = ‖u - v‖ ^ p` for `0 < p < 1`. -/
theorem dist_eq_rpow (hp1 : p < 1) (u v : HarmonicHardySpace p) :
    dist u v = ‖u - v‖ ^ p := ite_eq_left hp1

/-- Explicit metric formula `dist u v = ‖u - v‖` for `1 ≤ p`. -/
theorem dist_eq_norm (hp1 : 1 ≤ p) (u v : HarmonicHardySpace p) :
    dist u v = ‖u - v‖ := ite_eq_right (not_lt.mpr hp1)

/-- Filter convergence in `HarmonicHardySpace p` is equivalent to `‖u i - v‖ → 0`. -/
theorem tendsto_iff_norm_sub_tendsto_zero {ι : Type*} {l : Filter ι}
    {u : ι → HarmonicHardySpace p} {v : HarmonicHardySpace p} :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun i ↦ ‖u i - v‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  rcases lt_or_ge p 1 with hp1 | hp1
  · constructor
    · intro hu ε hε
      filter_upwards [hu (ε ^ p) (Real.rpow_pos_of_pos hε p)] with i hi
      rw [dist_eq_rpow hp1] at hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hi
        (one_div_pos.mpr (hp_pos (p := p)))
      rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
        mul_one_div_cancel (hp_pos (p := p)).ne', Real.rpow_one, Real.rpow_one] at hpow
    · intro hu ε hε
      filter_upwards [hu (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε (1 / p))] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hi
      rw [dist_eq_rpow hp1]
      have hpow := Real.rpow_lt_rpow (norm_nonneg _) hi (hp_pos (p := p))
      rwa [← Real.rpow_mul hε.le, one_div_mul_cancel (hp_pos (p := p)).ne', Real.rpow_one] at hpow
  · simp_rw [dist_eq_norm hp1, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]

end AlgebraicAndQuasiNorm

section BanachSpace

variable {p : ℝ} [Fact (1 ≤ p)]

/-- When `1 ≤ p`, `HarmonicHardySpace p` is a `NormedAddCommGroup` whose metric agrees
definitionally with `instMetricSpace`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HarmonicHardySpace p) where
  toNorm := instNorm
  toAddCommGroup := instAddCommGroup
  toMetricSpace := instMetricSpace
  dist_eq u v := by
    change (if p < 1 then ‖u - v‖ ^ p else ‖u - v‖) = ‖-u + v‖
    rw [ite_eq_right (not_lt.mpr (Fact.out : 1 ≤ p)), neg_add_eq_sub, norm_sub_rev]

/-- When `1 ≤ p`, `HarmonicHardySpace p` is a real normed vector space. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (HarmonicHardySpace p) where
  toModule := instModule
  norm_smul_le c u := by rw [norm_smul, Real.norm_eq_abs]

end BanachSpace

/-! ### Section 2: Interior Pointwise Bounds and Completeness -/

section InteriorAndCompleteness

/-- Jensen monotonicity of radial $L^p$ means: `(M_p(u, r)) ^ (1 / p) ≤ (M_q(u, r)) ^ (1 / q)`
for `0 < p ≤ q` and `u` continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicRadialMean_rpow_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {u : ℂ → ℝ} (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (harmonicRadialMean p u r) ^ (1 / p) ≤ (harmonicRadialMean q u r) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  set s : ℝ := q / p
  have hs : 1 ≤ s := (one_le_div hp).mpr hpq
  set μ := PolydiscHardyCore.unitCircleMeasure
  set g : AddCircle (1 : ℝ) → ℝ := fun θ ↦
    |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p
  have hcomp : ((fun t : ℝ ↦ t ^ s) ∘ g) = fun θ : AddCircle (1 : ℝ) ↦
      |u ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ q := funext fun θ ↦ by
    simp only [Function.comp_apply, g, ← Real.rpow_mul (abs_nonneg _), s]
    rw [mul_div_cancel₀ q hp.ne']
  have hg_int : Integrable g μ := integrable_abs_rpow_radial hp hu hr
  have hgs_int : Integrable ((fun t : ℝ ↦ t ^ s) ∘ g) μ := by
    rw [hcomp]; exact integrable_abs_rpow_radial hq hu hr
  have hjensen : (harmonicRadialMean p u r) ^ s ≤ harmonicRadialMean q u r := by
    have h := (convexOn_rpow hs).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hs))
      isClosed_Ici (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hg_int hgs_int
    exact h.trans_eq (MeasureTheory.integral_congr_ae
      (Eventually.of_forall fun θ ↦ congrFun hcomp θ))
  calc
    (harmonicRadialMean p u r) ^ (1 / p)
        = ((harmonicRadialMean p u r) ^ s) ^ (1 / q) := by
          rw [← Real.rpow_mul (harmonicRadialMean_nonneg p u r)]
          congr 1; dsimp [s]; field_simp [hp.ne', hq.ne']
    _ ≤ (harmonicRadialMean q u r) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (harmonicRadialMean_nonneg p u r) s)
            hjensen (by positivity)

private lemma norm_apply_le_of_one_le {p : ℝ} [Fact (0 < p)] (hp1 : 1 ≤ p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : HarmonicHardySpace p)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    |u z| ≤ ((1 + 3 * r) / (1 - r)) * ‖u‖ := by
  set R : ℝ := (r + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hzr.trans_lt hrR)
  have huR : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall (0 : ℂ) R) :=
    u.harmonicOnNhd.mono (Metric.closedBall_subset_ball hR1)
  have hpois := huR.circleAverage_poissonKernel_smul hz_ball
  rw [← integral_unitCircleMeasure_circleChar] at hpois
  set K : ℝ := (R + r) / (R - r)
  have hK_eq : K = (1 + 3 * r) / (1 - r) := by
    have hsub : R - r = (1 - r) / 2 := by dsimp [R]; ring
    have hadd : R + r = (1 + 3 * r) / 2 := by dsimp [R]; ring
    rw [show K = (R + r) / (R - r) from rfl, hadd, hsub]
    field_simp [(sub_pos.mpr hr1).ne']
  have hK_nn : 0 ≤ K := div_nonneg (by linarith) (sub_pos.mpr hrR).le
  have hP_bound : ∀ θ : AddCircle (1 : ℝ),
      |poissonKernel 0 z ((R : ℂ) * PolydiscHardyCore.circleChar θ) *
        u ((R : ℂ) * PolydiscHardyCore.circleChar θ)| ≤
        K * |u ((R : ℂ) * PolydiscHardyCore.circleChar θ)| := fun θ ↦ by
    set w : ℂ := (R : ℂ) * PolydiscHardyCore.circleChar θ
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) R := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
    have hPk_eq : poissonKernel 0 z w = ((w - 0 + (z - 0)) / (w - 0 - (z - 0))).re := by
      rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
    have hPk_nn : 0 ≤ poissonKernel 0 z w := by
      rw [poissonKernel_def, sub_zero, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (by
        nlinarith [mem_sphere_zero_iff_norm.mp hw_sph, mem_ball_zero_iff.mp hz_ball,
          _root_.norm_nonneg z])) (sq_nonneg _)
    have hPk_le : poissonKernel 0 z w ≤ K := by
      rw [hPk_eq]
      refine (re_herglotzRieszKernel_le hw_sph hz_ball).trans ?_
      rw [sub_zero]
      exact div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr hrR) (by linarith)
    rw [abs_mul, abs_of_nonneg hPk_nn]
    exact mul_le_mul_of_nonneg_right hPk_le (abs_nonneg _)
  have hint_P : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      poissonKernel 0 z ((R : ℂ) * PolydiscHardyCore.circleChar θ) *
        u ((R : ℂ) * PolydiscHardyCore.circleChar θ))
      PolydiscHardyCore.unitCircleMeasure := by
    have hcontP : Continuous fun θ : AddCircle (1 : ℝ) ↦
        poissonKernel 0 z ((R : ℂ) * PolydiscHardyCore.circleChar θ) := by
      simp_rw [poissonKernel_def, sub_zero]
      have hw_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
          (R : ℂ) * PolydiscHardyCore.circleChar θ :=
        continuous_const.mul PolydiscHardyCore.continuous_circleChar
      refine Continuous.div ((hw_cont.norm.pow 2).sub continuous_const)
        ((hw_cont.sub continuous_const).norm.pow 2) fun θ ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hEq ↦ ?_))
      have hn : ‖(R : ℂ) * PolydiscHardyCore.circleChar θ‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          PolydiscHardyCore.norm_circleChar, mul_one]
      rw [hEq] at hn
      exact (mem_ball_zero_iff.mp hz_ball).ne hn
    have hcontU : Continuous fun θ : AddCircle (1 : ℝ) ↦
        u ((R : ℂ) * PolydiscHardyCore.circleChar θ) :=
      u.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (radialPoint_mem_ball ⟨hR0.le, hR1⟩)
    exact (hcontP.mul hcontU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_U1 := integrable_abs_rpow_radial zero_lt_one u.continuousOn ⟨hR0.le, hR1⟩
  have hm1_le : harmonicRadialMean 1 u R ≤ ‖u‖ := by
    have hj := harmonicRadialMean_rpow_le_of_le zero_lt_one hp1 u.continuousOn ⟨hR0.le, hR1⟩
    rw [div_one, Real.rpow_one] at hj
    calc harmonicRadialMean 1 u R
        ≤ (harmonicRadialMean p u R) ^ (1 / p) := hj
      _ ≤ (‖u‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (harmonicRadialMean_nonneg p u R)
            (harmonicRadialMean_le_norm_rpow u ⟨hR0.le, hR1⟩) (by positivity)
      _ = ‖u‖ := by
          rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel (hp_pos (p := p)).ne',
            Real.rpow_one]
  rw [← hK_eq, ← hpois]
  calc |∫ θ, (poissonKernel 0 z • (u : ℂ → ℝ)) ((R : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure|
      ≤ ∫ θ, |poissonKernel 0 z ((R : ℂ) * PolydiscHardyCore.circleChar θ) *
          u ((R : ℂ) * PolydiscHardyCore.circleChar θ)|
          ∂PolydiscHardyCore.unitCircleMeasure := by
        simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] using
          norm_integral_le_integral_norm
            (fun θ : AddCircle (1 : ℝ) ↦
              (poissonKernel 0 z • (u : ℂ → ℝ)) ((R : ℂ) * PolydiscHardyCore.circleChar θ))
    _ ≤ ∫ θ, K * |u ((R : ℂ) * PolydiscHardyCore.circleChar θ)|
          ∂PolydiscHardyCore.unitCircleMeasure := by
        refine MeasureTheory.integral_mono hint_P.norm ?_ hP_bound
        simpa only [Real.rpow_one] using hint_U1.const_mul K
    _ = K * harmonicRadialMean 1 u R := by
        rw [MeasureTheory.integral_const_mul, harmonicRadialMean_def]; simp only [Real.rpow_one]
    _ ≤ K * ‖u‖ := mul_le_mul_of_nonneg_left hm1_le hK_nn

private noncomputable def circleRotLIE (t : AddCircle (1 : ℝ)) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := PolydiscHardyCore.circleChar t * z
  invFun z := PolydiscHardyCore.circleChar (-t) * z
  map_add' z w := mul_add _ z w
  map_smul' a z := by simp [Algebra.smul_def, mul_left_comm]
  left_inv z := by
    dsimp only; rw [← mul_assoc, ← PolydiscHardyCore.circleChar_add, neg_add_cancel,
      PolydiscHardyCore.circleChar_zero, one_mul]
  right_inv z := by
    dsimp only; rw [← mul_assoc, ← PolydiscHardyCore.circleChar_add, add_neg_cancel,
      PolydiscHardyCore.circleChar_zero, one_mul]
  norm_map' z := by
    change ‖PolydiscHardyCore.circleChar t * z‖ = ‖z‖
    rw [norm_mul, PolydiscHardyCore.norm_circleChar, one_mul]

private lemma integral_toSphere_abs_rpow_eq {p : ℝ} (hp : 0 < p) {u : ℂ → ℝ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1)) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∫ θ : Metric.sphere (0 : ℂ) 1, |u (s • (θ : ℂ))| ^ p ∂(volume : Measure ℂ).toSphere =
      (volume : Measure ℂ).toSphere.real univ * harmonicRadialMean p u s := by
  set σ := (volume : Measure ℂ).toSphere
  set μ := PolydiscHardyCore.unitCircleMeasure
  set F : AddCircle (1 : ℝ) × Metric.sphere (0 : ℂ) 1 → ℝ :=
    fun q ↦ |u (s • (PolydiscHardyCore.circleChar q.1 * (q.2 : ℂ)))| ^ p
  have hmem_F : ∀ q : AddCircle (1 : ℝ) × Metric.sphere (0 : ℂ) 1,
      s • (PolydiscHardyCore.circleChar q.1 * (q.2 : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := fun q ↦ by
    rw [mem_ball_zero_iff, _root_.norm_smul, norm_mul, PolydiscHardyCore.norm_circleChar,
      norm_eq_of_mem_sphere q.2, one_mul, mul_one, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hcont_F : Continuous F :=
    ((hu.comp_continuous ((continuous_const (y := s)).smul
      ((PolydiscHardyCore.continuous_circleChar.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))) hmem_F).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hint_F : Integrable F (μ.prod σ) :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrot : ∀ t : AddCircle (1 : ℝ),
      ∫ θ : Metric.sphere (0 : ℂ) 1, F (t, θ) ∂σ =
        ∫ θ : Metric.sphere (0 : ℂ) 1, |u (s • (θ : ℂ))| ^ p ∂σ := fun t ↦ by
    set gₜ : Metric.sphere (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1 :=
      Subtype.map (circleRotLIE t) fun x hx ↦ by simpa using hx
    have hgₜ : Measurable gₜ := (circleRotLIE t).continuous.measurable.subtype_map _
    have hmap_vol : (volume : Measure ℂ).map (circleRotLIE t) = volume :=
      (LinearIsometryEquiv.measurePreserving (circleRotLIE t)).map_eq
    have hmap_sph : σ.map gₜ = σ := by
      have h := LinearIsometryEquiv.map_toSphere (circleRotLIE t) (volume : Measure ℂ)
      rwa [hmap_vol] at h
    have hmeas_fn : AEStronglyMeasurable
        (fun ψ : Metric.sphere (0 : ℂ) 1 ↦ |u (s • (ψ : ℂ))| ^ p) (σ.map gₜ) := by
      rw [hmap_sph]
      exact (((hu.comp_continuous
        ((continuous_const (y := s)).smul continuous_subtypeVal) fun ψ ↦ by
          change s • (ψ : ℂ) ∈ Metric.ball (0 : ℂ) 1
          rw [mem_ball_zero_iff, _root_.norm_smul, norm_eq_of_mem_sphere ψ, mul_one,
            Real.norm_of_nonneg hs.1]
          exact hs.2).norm).rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
    have hint_map := MeasureTheory.integral_map hgₜ.aemeasurable hmeas_fn
    rw [hmap_sph] at hint_map; exact hint_map.symm
  have hslice : ∀ θ : Metric.sphere (0 : ℂ) 1,
      ∫ t : AddCircle (1 : ℝ), F (t, θ) ∂μ = harmonicRadialMean p u s := fun θ ↦ by
    have hθ_norm : ‖(θ : ℂ)‖ = 1 := norm_eq_of_mem_sphere θ
    set φ : AddCircle (1 : ℝ) := ((Complex.arg (θ : ℂ) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    have hθ_eq : PolydiscHardyCore.circleChar φ = (θ : ℂ) := by
      rw [PolydiscHardyCore.circleChar_coe_real]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg (θ : ℂ) / (2 * Real.pi) : ℝ) : ℂ) =
            (Complex.arg (θ : ℂ) : ℂ) * Complex.I := by
        push_cast; field_simp [hpi]
      rw [harg]
      simpa only [hθ_norm, Complex.ofReal_one, one_mul] using
        Complex.norm_mul_exp_arg_mul_I (θ : ℂ)
    have hF_eq : (fun t : AddCircle (1 : ℝ) ↦ F (t, θ)) =
        fun t ↦ |u ((s : ℂ) * PolydiscHardyCore.circleChar (t + φ))| ^ p := funext fun t ↦ by
      simp only [F, ← hθ_eq, ← PolydiscHardyCore.circleChar_add, Complex.real_smul]
    let hfact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hhaar : μ.IsAddHaarMeasure := by
      dsimp [μ]; rw [PolydiscHardyCore.unitCircleMeasure_def]; infer_instance
    rw [hF_eq, MeasureTheory.integral_add_right_eq_self
      (fun t ↦ |u ((s : ℂ) * PolydiscHardyCore.circleChar t)| ^ p) φ, harmonicRadialMean_def]
  calc
    ∫ θ : Metric.sphere (0 : ℂ) 1, |u (s • (θ : ℂ))| ^ p ∂σ
        = ∫ t : AddCircle (1 : ℝ),
            (∫ θ : Metric.sphere (0 : ℂ) 1, |u (s • (θ : ℂ))| ^ p ∂σ) ∂μ := by
          simp [MeasureTheory.probReal_univ]
    _ = ∫ t : AddCircle (1 : ℝ), (∫ θ : Metric.sphere (0 : ℂ) 1, F (t, θ) ∂σ) ∂μ := by
          simp_rw [hrot]
    _ = ∫ θ : Metric.sphere (0 : ℂ) 1, (∫ t : AddCircle (1 : ℝ), F (t, θ) ∂μ) ∂σ := by
          rw [← MeasureTheory.integral_prod F hint_F, MeasureTheory.integral_prod_symm F hint_F]
    _ = ∫ _ : Metric.sphere (0 : ℂ) 1, harmonicRadialMean p u s ∂σ := by
          simp_rw [hslice]
    _ = σ.real univ * harmonicRadialMean p u s := by simp

private lemma setIntegral_ball_abs_rpow_le {p : ℝ} [Fact (0 < p)] (u : HarmonicHardySpace p)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∫ z in Metric.ball (0 : ℂ) R, |u z| ^ p ≤
      R * (volume : Measure ℂ).toSphere.real univ * ‖u‖ ^ p := by
  have hp0 : 0 < p := hp_pos
  have hf_cont : ContinuousOn (fun z : ℂ ↦ |u z| ^ p) (Metric.closedBall (0 : ℂ) R) :=
    ((u.continuousOn.mono (Metric.closedBall_subset_ball hR1)).norm).rpow_const
      fun _ _ ↦ Or.inr hp0.le
  have hf_int : IntegrableOn (fun z : ℂ ↦ |u z| ^ p) (Metric.ball (0 : ℂ) R) :=
    (hf_cont.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf_int]
  set S₁ : ℝ := (volume : Measure ℂ).toSphere.real univ
  have hS₁ : 0 ≤ S₁ := measureReal_nonneg
  have hinner_cont : ContinuousOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ ℂ - 1) •
      ∫ θ : Metric.sphere (0 : ℂ) 1, |u (s • (θ : ℂ))| ^ p ∂(volume : Measure ℂ).toSphere)
      (Set.Icc 0 R) :=
    (continuousOn_pow _).smul hf_cont.integral_toSphere_smul
  have hinner_int : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ ℂ - 1) •
      ∫ θ : Metric.sphere (0 : ℂ) 1, |u (s • (θ : ℂ))| ^ p ∂(volume : Measure ℂ).toSphere)
      (Set.Ioo 0 R) :=
    (hinner_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc
    ∫ s in Set.Ioo 0 R, s ^ (Module.finrank ℝ ℂ - 1) •
        ∫ θ : Metric.sphere (0 : ℂ) 1, |u (s • (θ : ℂ))| ^ p ∂(volume : Measure ℂ).toSphere
        ≤ ∫ _ in Set.Ioo 0 R, (S₁ * ‖u‖ ^ p) := by
          refine MeasureTheory.setIntegral_mono_on hinner_int
            (integrableOn_const (by simp)) measurableSet_Ioo fun s hs ↦ ?_
          rw [Complex.finrank_real_complex, show 2 - 1 = 1 from rfl, pow_one, smul_eq_mul,
            integral_toSphere_abs_rpow_eq hp0 u.continuousOn ⟨hs.1.le, hs.2.trans hR1⟩]
          have hs1 : s ≤ 1 := (hs.2.trans hR1).le
          calc s * (S₁ * harmonicRadialMean p u s)
              ≤ 1 * (S₁ * harmonicRadialMean p u s) :=
                mul_le_mul_of_nonneg_right hs1
                  (mul_nonneg hS₁ (harmonicRadialMean_nonneg p u s))
            _ ≤ 1 * (S₁ * ‖u‖ ^ p) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (harmonicRadialMean_le_norm_rpow u ⟨hs.1.le, hs.2.trans hR1⟩) hS₁)
                  zero_le_one
            _ = S₁ * ‖u‖ ^ p := one_mul _
    _ = R * S₁ * ‖u‖ ^ p := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hR0.le,
          smul_eq_mul]
        ring

private lemma sum_geometric_half_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have hsum := geom_sum_mul_neg (1 / 2 : ℝ) N
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma moser_one_step {p : ℝ} [Fact (0 < p)] (hp1 : p < 1)
    (u : HarmonicHardySpace p) {R ρ₁ ρ₂ : ℝ}
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂R : ρ₂ ≤ R) (hR1 : R < 1) {η : ℝ} (hη : 0 < η) :
    sSup ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) ρ₁) ≤
      η * sSup ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) ρ₂) +
        ((η⁻¹) ^ (1 - p) * (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) *
          ∫ z in Metric.ball (0 : ℂ) R, |u z| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := hp_pos
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hρ₂0 : 0 < ρ₂ := hρ₁0.trans_lt hρ₁₂
  have hR0 : 0 < R := hρ₂0.trans_le hρ₂R
  set M₂ : ℝ := sSup ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) ρ₂)
  set J : ℝ := ∫ z in Metric.ball (0 : ℂ) R, |u z| ^ p
  have hJ_nn : 0 ≤ J := MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hu_bdd₂ : BddAbove ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) ρ₂) :=
    ((isCompact_closedBall (0 : ℂ) ρ₂).image_of_continuousOn
      ((u.continuousOn.mono (Metric.closedBall_subset_ball (hρ₂R.trans_lt hR1))).norm)).bddAbove
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg (u 0)).trans (le_csSup hu_bdd₂ ⟨0, mem_closedBall_self hρ₂0.le, rfl⟩)
  set δ : ℝ := (ρ₂ - ρ₁) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hρ₁₂)
  have hvol_δ : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) δ) =
      Real.pi * (ρ₂ - ρ₁) ^ 2 / 4 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hδ.le,
      ENNReal.toReal_ofReal (pow_nonneg hδ.le 2), ENNReal.coe_toReal, NNReal.coe_real_pi]
    dsimp [δ]; ring
  have hu_int_R : IntegrableOn (fun z : ℂ ↦ |u z| ^ p) (Metric.ball (0 : ℂ) R) :=
    ((((u.continuousOn.mono (Metric.closedBall_subset_ball hR1)).norm).rpow_const
      fun _ _ ↦ Or.inr hp0.le).integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have hu_int₂ : IntegrableOn u (Metric.ball (0 : ℂ) ρ₂) :=
    ((u.continuousOn.mono (Metric.closedBall_subset_ball (hρ₂R.trans_lt hR1))).integrableOn_compact
      (isCompact_closedBall 0 ρ₂)).mono_set Metric.ball_subset_closedBall
  have hL1_le : ∫ z in Metric.ball (0 : ℂ) ρ₂, ‖u z‖ ≤ M₂ ^ (1 - p) * J := by
    calc ∫ z in Metric.ball (0 : ℂ) ρ₂, ‖u z‖
        ≤ ∫ z in Metric.ball (0 : ℂ) ρ₂, M₂ ^ (1 - p) * |u z| ^ p := by
          refine MeasureTheory.setIntegral_mono_on hu_int₂.norm
            ((hu_int_R.mono_set (Metric.ball_subset_ball hρ₂R)).const_mul _)
            measurableSet_ball fun z hz ↦ ?_
          rw [Real.norm_eq_abs]
          rcases eq_or_ne (u z) 0 with huz | huz
          · rw [huz, abs_zero, Real.zero_rpow hp0.ne', mul_zero]
          · have habs_pos : 0 < |u z| := abs_pos.mpr huz
            have hz_le : |u z| ≤ M₂ :=
              le_csSup hu_bdd₂ ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
            calc |u z| = |u z| ^ ((1 - p) + p) := by rw [sub_add_cancel, Real.rpow_one]
              _ = |u z| ^ (1 - p) * |u z| ^ p := Real.rpow_add habs_pos (1 - p) p
              _ ≤ M₂ ^ (1 - p) * |u z| ^ p :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow habs_pos.le hz_le h1p_pos.le)
                  (Real.rpow_nonneg habs_pos.le p)
      _ = M₂ ^ (1 - p) * ∫ z in Metric.ball (0 : ℂ) ρ₂, |u z| ^ p :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ M₂ ^ (1 - p) * J :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_mono_set hu_int_R
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
              (Eventually.of_forall (Metric.ball_subset_ball hρ₂R)))
            (Real.rpow_nonneg hM₂_nn _)
  have hM₁_prod : sSup ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) ρ₁) ≤
      (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * M₂ ^ (1 - p) * J := by
    refine csSup_le ((Metric.nonempty_closedBall.mpr hρ₁0).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hsub : Metric.closedBall w δ ⊆ Metric.ball (0 : ℂ) ρ₂ := fun y hy ↦ by
      rw [mem_ball_zero_iff]
      have hyw : ‖y - w‖ ≤ δ := mem_closedBall_iff_norm.mp hy
      have hw0 : ‖w‖ ≤ ρ₁ := mem_closedBall_zero_iff.mp hw
      have htri := norm_le_norm_sub_add y w
      dsimp [δ] at hyw
      linarith
    have hmv := (u.harmonicOnNhd.mono
      (Metric.ball_subset_ball (hρ₂R.trans hR1.le))).norm_le_inv_measureReal_mul_integral_norm
      hu_int₂ hδ hsub
    rw [Real.norm_eq_abs, hvol_δ, inv_div] at hmv
    calc |u w|
        ≤ (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * ∫ z in Metric.ball (0 : ℂ) ρ₂, ‖u z‖ := hmv
      _ ≤ (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * (M₂ ^ (1 - p) * J) :=
          mul_le_mul_of_nonneg_left hL1_le (by positivity)
      _ = (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * M₂ ^ (1 - p) * J := by ring
  set a : ℝ := η * M₂
  set b : ℝ := ((η⁻¹) ^ (1 - p) * (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * J) ^ (1 / p)
  have ha_nn : 0 ≤ a := mul_nonneg hη.le hM₂_nn
  have hbase_nn : 0 ≤ (η⁻¹) ^ (1 - p) * (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * J :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hη.le) _)
      (div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (sq_nonneg _)))) hJ_nn
  have hb_nn : 0 ≤ b := Real.rpow_nonneg hbase_nn _
  have hprod_eq : (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * M₂ ^ (1 - p) * J = a ^ (1 - p) * b ^ p := by
    dsimp [a, b]
    rw [Real.mul_rpow hη.le hM₂_nn, ← Real.rpow_mul hbase_nn, one_div_mul_cancel hp0.ne',
      Real.rpow_one, show η ^ (1 - p) * M₂ ^ (1 - p) *
        ((η⁻¹) ^ (1 - p) * (4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * J) =
        (η * η⁻¹) ^ (1 - p) * ((4 / (Real.pi * (ρ₂ - ρ₁) ^ 2)) * M₂ ^ (1 - p) * J) by
        rw [Real.mul_rpow hη.le (inv_nonneg.mpr hη.le)]; ring,
      mul_inv_cancel₀ hη.ne', Real.one_rpow, one_mul]
  have hyoung := Real.geom_mean_le_arith_mean2_weighted h1p_pos.le hp0.le ha_nn hb_nn
    (sub_add_cancel 1 p)
  calc sSup ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) ρ₁)
      ≤ a ^ (1 - p) * b ^ p := hM₁_prod.trans_eq hprod_eq
    _ ≤ (1 - p) * a + p * b := hyoung
    _ ≤ 1 * a + 1 * b := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) ha_nn)
        (mul_le_mul_of_nonneg_right hp1.le hb_nn)
    _ = a + b := by ring

/-- **Interior compact-subset pointwise bound on `HarmonicHardySpace p` (`0 < p < ∞`)**: for every
`0 ≤ r < 1`, there exists `C ≥ 0` depending only on `p` and `r` such that
`|u z| ≤ C * ‖u‖` for all `u : HarmonicHardySpace p` and all `z ∈ Metric.closedBall (0 : ℂ) r`. -/
theorem exists_norm_le_const_mul_norm (p : ℝ) [Fact (0 < p)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : HarmonicHardySpace p),
      ∀ z ∈ Metric.closedBall (0 : ℂ) r, |u z| ≤ C * ‖u‖ := by
  rcases le_or_gt 1 p with hp1 | hp1
  · refine ⟨(1 + 3 * r) / (1 - r), div_nonneg (by linarith) (sub_pos.mpr hr1).le,
      fun u z hz ↦ norm_apply_le_of_one_le hp1 hr0 hr1 u hz⟩
  · have hp0 : 0 < p := hp_pos
    set R₀ : ℝ := (r + 1) / 2
    set R : ℝ := (R₀ + 1) / 2
    have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
    have hrR₀ : r < R₀ := by dsimp [R₀]; linarith
    have hR₀R : R₀ < R := by dsimp [R, R₀]; linarith
    have hR1 : R < 1 := by dsimp [R, R₀]; linarith
    have hR_pos : 0 < R := hR₀_pos.trans hR₀R
    set γ : ℝ := (4 : ℝ) ^ (1 / p)
    have hγ_ge_one : 1 ≤ γ := Real.one_le_rpow (by norm_num) (by positivity)
    have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ_ge_one
    set η : ℝ := (2 * γ)⁻¹
    have hη_pos : 0 < η := inv_pos.mpr (by positivity)
    have hη_le_half : η ≤ 1 / 2 := by
      dsimp [η]
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith)
    have hηγ : η * γ = 1 / 2 := by dsimp [η]; field_simp [hγ_pos.ne']
    set S₁ : ℝ := (volume : Measure ℂ).toSphere.real univ
    set A₀ : ℝ := R * S₁
    have hA₀_nn : 0 ≤ A₀ := mul_nonneg hR_pos.le measureReal_nonneg
    set K₀ : ℝ := (η⁻¹) ^ (1 - p) * (16 / (Real.pi * (R - R₀) ^ 2))
    have hK₀_nn : 0 ≤ K₀ := mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hη_pos.le) _)
      (div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (sq_nonneg _)))
    set C : ℝ := 2 * K₀ ^ (1 / p) * A₀ ^ (1 / p)
    refine ⟨C, by positivity, fun u z hz ↦ ?_⟩
    set J : ℝ := ∫ w in Metric.ball (0 : ℂ) R, |u w| ^ p
    have hJ_nn : 0 ≤ J := MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hJ_le : J ≤ A₀ * ‖u‖ ^ p := setIntegral_ball_abs_rpow_le u hR_pos hR1
    set ρ : ℕ → ℝ := fun k ↦ R - (R - R₀) / (2 : ℝ) ^ k
    set M : ℕ → ℝ := fun k ↦ sSup ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) (ρ k))
    have hρ_0 : ρ 0 = R₀ := by simp [ρ]
    have hρ_nonneg : ∀ k, 0 ≤ ρ k := fun k ↦ by
      dsimp [ρ]
      have hdiv : (R - R₀) / (2 : ℝ) ^ k ≤ R - R₀ :=
        div_le_self (sub_pos.mpr hR₀R).le (one_le_pow₀ (by norm_num))
      linarith
    have hρ_lt : ∀ k, ρ k < ρ (k + 1) := fun k ↦ by
      dsimp [ρ]
      have hsub : 0 < R - R₀ := sub_pos.mpr hR₀R
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiff : (R - R₀) / (2 : ℝ) ^ (k + 1) < (R - R₀) / (2 : ℝ) ^ k := by
        rw [pow_succ, div_mul_eq_div_div]; linarith [div_pos hsub hpow]
      linarith
    have hρ_le_R : ∀ k, ρ k ≤ R := fun k ↦ by
      dsimp [ρ]
      linarith [div_pos (sub_pos.mpr hR₀R) (pow_pos (two_pos) k)]
    have hstep : ∀ k, M k ≤ η * M (k + 1) + K₀ ^ (1 / p) * J ^ (1 / p) * γ ^ k := fun k ↦ by
      have hm := moser_one_step hp1 u (hρ_nonneg k) (hρ_lt k) (hρ_le_R (k + 1)) hR1 hη_pos
      have hdiff_sq : 4 / (Real.pi * (ρ (k + 1) - ρ k) ^ 2) =
          (16 / (Real.pi * (R - R₀) ^ 2)) * (4 : ℝ) ^ k := by
        have hdiff : ρ (k + 1) - ρ k = (R - R₀) / ((2 : ℝ) * (2 : ℝ) ^ k) := by
          dsimp [ρ]; rw [pow_succ]; field_simp; ring
        rw [hdiff]
        have hne1 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hne2 : R - R₀ ≠ 0 := (sub_pos.mpr hR₀R).ne'
        have hpow4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        field_simp [hne1, hne2]
        rw [hpow4]
        ring
      have hrhs : ((η⁻¹) ^ (1 - p) * (4 / (Real.pi * (ρ (k + 1) - ρ k) ^ 2)) * J) ^ (1 / p) =
          K₀ ^ (1 / p) * J ^ (1 / p) * γ ^ k := by
        rw [hdiff_sq, show (η⁻¹) ^ (1 - p) * ((16 / (Real.pi * (R - R₀) ^ 2)) * (4 : ℝ) ^ k) * J =
          (K₀ * J) * (4 : ℝ) ^ k by dsimp [K₀]; ring,
          Real.mul_rpow (mul_nonneg hK₀_nn hJ_nn) (by positivity),
          Real.mul_rpow hK₀_nn hJ_nn, ← Real.rpow_natCast (4 : ℝ) k,
          ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) (1 / p),
          Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact hm.trans_eq (by rw [hrhs])
    have htelescope : ∀ N : ℕ, M 0 ≤ η ^ N * M N +
        K₀ ^ (1 / p) * J ^ (1 / p) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        calc M 0
            ≤ η ^ N * M N +
                K₀ ^ (1 / p) * J ^ (1 / p) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := ih
          _ ≤ η ^ N * (η * M (N + 1) + K₀ ^ (1 / p) * J ^ (1 / p) * γ ^ N) +
                K₀ ^ (1 / p) * J ^ (1 / p) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k :=
              add_le_add (mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hη_pos.le N)) le_rfl
          _ = η ^ (N + 1) * M (N + 1) +
                K₀ ^ (1 / p) * J ^ (1 / p) *
                  ((∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) + (η * γ) ^ N) := by
              rw [pow_succ', mul_pow]; ring
          _ = η ^ (N + 1) * M (N + 1) +
                K₀ ^ (1 / p) * J ^ (1 / p) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
              rw [hηγ, Finset.sum_range_succ]
    set MR : ℝ := sSup ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) R)
    have hMR_bdd : BddAbove ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) R) :=
      ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
        ((u.continuousOn.mono (Metric.closedBall_subset_ball hR1)).norm)).bddAbove
    have hMR_nn : 0 ≤ MR :=
      (abs_nonneg (u 0)).trans (le_csSup hMR_bdd ⟨0, mem_closedBall_self hR_pos.le, rfl⟩)
    have hMN_le : ∀ N : ℕ, M N ≤ MR := fun N ↦
      csSup_le_csSup hMR_bdd ((Metric.nonempty_closedBall.mpr (hρ_nonneg N)).image _)
        (Set.image_mono (Metric.closedBall_subset_closedBall (hρ_le_R N)))
    have hM0_for_all : ∀ N : ℕ, M 0 ≤ (1 / 2 : ℝ) ^ N * MR +
        2 * K₀ ^ (1 / p) * J ^ (1 / p) := fun N ↦ by
      calc M 0
          ≤ η ^ N * M N + K₀ ^ (1 / p) * J ^ (1 / p) *
              ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := htelescope N
        _ ≤ (1 / 2 : ℝ) ^ N * MR + K₀ ^ (1 / p) * J ^ (1 / p) * 2 :=
            add_le_add
              (mul_le_mul (pow_le_pow_left₀ hη_pos.le hη_le_half N) (hMN_le N)
                ((abs_nonneg (u 0)).trans
                  (le_csSup (hMR_bdd.mono (Set.image_mono
                    (Metric.closedBall_subset_closedBall (hρ_le_R N))))
                    ⟨0, mem_closedBall_self (hρ_nonneg N), rfl⟩))
                (by positivity))
              (mul_le_mul_of_nonneg_left (sum_geometric_half_le_two N)
                (mul_nonneg (Real.rpow_nonneg hK₀_nn _) (Real.rpow_nonneg hJ_nn _)))
        _ = (1 / 2 : ℝ) ^ N * MR + 2 * K₀ ^ (1 / p) * J ^ (1 / p) := by ring
    have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * MR + 2 * K₀ ^ (1 / p) * J ^ (1 / p))
        atTop (𝓝 (0 * MR + 2 * K₀ ^ (1 / p) * J ^ (1 / p))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const MR).add
        tendsto_const_nhds
    have hM0_le : M 0 ≤ 2 * K₀ ^ (1 / p) * J ^ (1 / p) := by
      simpa only [zero_mul, zero_add] using ge_of_tendsto htend (Eventually.of_forall hM0_for_all)
    have hM0_bdd : BddAbove ((fun w : ℂ ↦ |u w|) '' Metric.closedBall (0 : ℂ) (ρ 0)) :=
      hMR_bdd.mono (Set.image_mono (Metric.closedBall_subset_closedBall (hρ_le_R 0)))
    have hz_mem0 : z ∈ Metric.closedBall (0 : ℂ) (ρ 0) := by
      rw [hρ_0]; exact Metric.closedBall_subset_closedBall hrR₀.le hz
    calc |u z|
        ≤ M 0 := le_csSup hM0_bdd ⟨z, hz_mem0, rfl⟩
      _ ≤ 2 * K₀ ^ (1 / p) * J ^ (1 / p) := hM0_le
      _ ≤ 2 * K₀ ^ (1 / p) * (A₀ * ‖u‖ ^ p) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hJ_nn hJ_le (by positivity))
            (mul_nonneg zero_le_two (Real.rpow_nonneg hK₀_nn _))
      _ = C * ‖u‖ := by
          rw [Real.mul_rpow hA₀_nn (Real.rpow_nonneg (norm_nonneg u) p),
            ← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hp0.ne', Real.rpow_one]
          dsimp [C]; ring

/-- Convergence in `HarmonicHardySpace p` implies locally uniform convergence on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {p : ℝ} [Fact (0 < p)] {ι : Type*} {l : Filter ι}
    {U : ι → HarmonicHardySpace p} {u : HarmonicHardySpace p} (hU : Tendsto U l (𝓝 u)) :
    TendstoLocallyUniformlyOn (fun i z ↦ U i z) u l (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hz₀_lt : ‖z₀‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz₀]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz₀]
  have hr0 : 0 ≤ r := le_trans (_root_.norm_nonneg z₀) hz₀_lt.le
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_const_mul_norm p hr0 hr1
  refine ⟨Metric.ball (0 : ℂ) r,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_lt)), ?_⟩
  have hnorm : Tendsto (fun i ↦ ‖U i - u‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hU
  filter_upwards [(Metric.tendsto_nhds.mp hnorm) (ε / (C + 1)) (div_pos hε (by linarith))]
    with i hi z hz
  have hlt : ‖U i - u‖ < ε / (C + 1) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hi
  rw [Real.dist_eq, ← sub_apply]
  calc |((u - U i) z)|
      ≤ C * ‖u - U i‖ := hC (u - U i) z (Metric.ball_subset_closedBall hz)
    _ ≤ (C + 1) * ‖U i - u‖ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma cauchySeq_norm_sub_tendsto_zero {p : ℝ} [Fact (0 < p)]
    {u : ℕ → HarmonicHardySpace p} (hu : CauchySeq u) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ ≤ ε := by
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  rcases lt_or_ge p 1 with hp1 | hp1
  · obtain ⟨N, hN⟩ := hu (ε ^ p) (Real.rpow_pos_of_pos hε p)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := (hN m hm n hn).le
    rw [dist_eq_rpow hp1] at hlt
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hlt
      (one_div_nonneg.mpr (hp_pos (p := p)).le)
    rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hε.le,
      mul_one_div_cancel (hp_pos (p := p)).ne', Real.rpow_one, Real.rpow_one] at hpow
  · obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := (hN m hm n hn).le
    rwa [dist_eq_norm hp1] at hlt

/-- `HarmonicHardySpace p` is a complete metric space for every `0 < p < ∞`. -/
instance instCompleteSpace (p : ℝ) [Fact (0 < p)] : CompleteSpace (HarmonicHardySpace p) := by
  have hp0 : 0 < p := hp_pos
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_norm := cauchySeq_norm_sub_tendsto_zero hu
  choose G hG_anal hG_re using fun n : ℕ ↦
    (u n).harmonicOnNhd.exists_analyticOnNhd_ball_re_eq
  set F : ℕ → ℂ → ℂ := fun n z ↦ G n z - ((G n 0).im : ℂ) * Complex.I
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) 1) := fun n ↦
    ((hG_anal n).differentiableOn).sub (differentiableOn_const _)
  have hF_re : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, (F n z).re = u n z := fun n z hz ↦ by
    simp [F, hG_re n hz]
  have hF_im0 : ∀ n : ℕ, (F n 0).im = 0 := fun n ↦ by simp [F]
  have hF_uc : ∀ r : ℝ, 0 ≤ r → r < 1 →
      UniformCauchySeqOn F atTop (Metric.closedBall (0 : ℂ) r) := fun r hr0 hr1 ↦ by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set R : ℝ := (r + 1) / 2
    have hrR : r < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hR0 : 0 ≤ R := le_trans hr0 hrR.le
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_const_mul_norm p hR0 hR1
    set B : ℝ := ((R + r) / (R - r)) * C + 1
    have hB_pos : 0 < B := by
      dsimp [B]
      have h1 : 0 ≤ ((R + r) / (R - r)) * C :=
        mul_nonneg (div_nonneg (by linarith) (sub_pos.mpr hrR).le) hC0
      linarith
    obtain ⟨N, hN⟩ := hcauchy_norm (ε / (2 * B)) (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hre_bd : ∀ w ∈ Metric.ball (0 : ℂ) R,
        |((F m w - F n w)).re| ≤ C * ‖u m - u n‖ := fun w hw ↦ by
      have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1.le hw
      rw [Complex.sub_re, hF_re m w hw1, hF_re n w hw1, ← sub_apply]
      exact hC (u m - u n) w (Metric.ball_subset_closedBall hw)
    have hbc := Complex.norm_le_borelCaratheodory_abs_re_im hr0 hrR
      (((hF_diff m).sub (hF_diff n)).mono (Metric.ball_subset_ball hR1.le)) hre_bd hz
    have him0 : |((F m - F n) 0).im| = 0 := by simp [hF_im0]
    rw [him0, add_zero, Pi.sub_apply] at hbc
    rw [_root_.dist_eq_norm]
    calc ‖F m z - F n z‖
        ≤ ((R + r) / (R - r)) * C * ‖u m - u n‖ := by linarith
      _ ≤ B * ‖u m - u n‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
      _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left (hN m hm n hn) hB_pos.le
      _ = ε / 2 := by field_simp [hB_pos.ne']
      _ < ε := half_lt_self hε
  choose! F_lim hF_lim using fun z (hz : z ∈ Metric.ball (0 : ℂ) 1) ↦
    cauchy_map_iff_exists_tendsto.mp
      ((hF_uc ‖z‖ (_root_.norm_nonneg z) (mem_ball_zero_iff.mp hz)).cauchy_map
        (mem_closedBall_zero_iff.mpr le_rfl))
  have hF_unif_closed : ∀ r : ℝ, 0 ≤ r → r < 1 →
      TendstoUniformlyOn F F_lim atTop (Metric.closedBall (0 : ℂ) r) := fun r hr0 hr1 ↦
    (hF_uc r hr0 hr1).tendstoUniformlyOn_of_tendsto fun z hz ↦
      hF_lim z (Metric.closedBall_subset_ball hr1 hz)
  have hF_loc : TendstoLocallyUniformlyOn F F_lim atTop (Metric.ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz₀)
    exact (hF_unif_closed ‖z₀‖ (_root_.norm_nonneg z₀) hz₀_lt).mono
      fun z hz ↦ mem_closedBall_zero_iff.mpr (hmax hz)
  have hF_lim_diff : DifferentiableOn ℂ F_lim (Metric.ball (0 : ℂ) 1) :=
    hF_loc.differentiableOn (Eventually.of_forall hF_diff) Metric.isOpen_ball
  set v : ℂ → ℝ := fun z ↦ (F_lim z).re
  have hv_harm : InnerProductSpace.HarmonicOnNhd v (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hF_lim_diff.analyticAt (Metric.isOpen_ball.mem_nhds hz)).harmonicAt_re
  have hu_unif_closed : ∀ r : ℝ, 0 ≤ r → r < 1 →
      TendstoUniformlyOn (fun n z ↦ u n z) v atTop (Metric.closedBall (0 : ℂ) r) :=
    fun r hr0 hr1 ↦ by
      have hre := Complex.uniformContinuous_re.comp_tendstoUniformlyOn (hF_unif_closed r hr0 hr1)
      exact hre.congr (Eventually.of_forall fun n z hz ↦
        hF_re n z (Metric.closedBall_subset_ball hr1 hz))
  have hmean_sub : ∀ {ε : ℝ}, 0 < ε → ∀ {N : ℕ},
      (∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ ≤ ε) →
      ∀ m ≥ N, ∀ r ∈ Set.Ico (0 : ℝ) 1,
        harmonicRadialMean p (fun z ↦ u m z - v z) r ≤ ε ^ p := by
    intro ε hε N hN m hm r hr
    set gm : ℕ → AddCircle (1 : ℝ) → ℝ := fun n θ ↦
      |(u m - u n) ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p
    set g_lim : AddCircle (1 : ℝ) → ℝ := fun θ ↦
      |u m ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
        v ((r : ℂ) * PolydiscHardyCore.circleChar θ)| ^ p
    obtain ⟨M_unif, hM_unif⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hu_unif_closed r hr.1 hr.2) 1 zero_lt_one)
    set M₀ : ℕ := max N M_unif
    obtain ⟨C_v, hCv⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      (((u m).continuousOn.sub hv_harm.continuousOn).mono
        (Metric.closedBall_subset_ball hr.2))
    have htend_pt : ∀ θ : AddCircle (1 : ℝ),
        Tendsto (fun k : ℕ ↦ gm (k + M₀) θ) atTop (𝓝 (g_lim θ)) := fun θ ↦ by
      have hu_pt : Tendsto (fun k : ℕ ↦ u (k + M₀) ((r : ℂ) * PolydiscHardyCore.circleChar θ))
          atTop (𝓝 (v ((r : ℂ) * PolydiscHardyCore.circleChar θ))) :=
        ((hu_unif_closed r hr.1 hr.2).tendsto_at
          (by rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr.1, PolydiscHardyCore.norm_circleChar, mul_one])).comp
          (tendsto_add_atTop_nat M₀)
      exact (((tendsto_const_nhds.sub hu_pt).abs).rpow_const (Or.inr hp0.le)).congr fun k ↦ by
        simp [gm]
    have hdom : ∀ k : ℕ, ∀ θ : AddCircle (1 : ℝ),
        ‖gm (k + M₀) θ‖ ≤ (|C_v| + 1) ^ p := fun k θ ↦ by
      set z : ℂ := (r : ℂ) * PolydiscHardyCore.circleChar θ
      have hmem_cb : z ∈ Metric.closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]
      have hkM : k + M₀ ≥ M_unif :=
        (le_max_right N M_unif).trans (Nat.le_add_left M₀ k)
      have hdist_v : |v z - u (k + M₀) z| < 1 := by
        simpa only [Real.dist_eq] using hM_unif (k + M₀) hkM z hmem_cb
      have hbd_v0 : |u m z - v z| ≤ C_v := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hCv z hmem_cb
      have hbd_v : |u m z - v z| ≤ |C_v| := hbd_v0.trans (le_abs_self C_v)
      have htri_z : |(u m - u (k + M₀)) z| ≤ |C_v| + 1 := by
        rw [sub_apply, show u m z - u (k + M₀) z = (u m z - v z) + (v z - u (k + M₀) z) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact Real.rpow_le_rpow (abs_nonneg _) htri_z hp0.le
    have htend_int : Tendsto
        (fun k : ℕ ↦ ∫ θ, gm (k + M₀) θ ∂PolydiscHardyCore.unitCircleMeasure)
        atTop (𝓝 (∫ θ, g_lim θ ∂PolydiscHardyCore.unitCircleMeasure)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : AddCircle (1 : ℝ) ↦ (|C_v| + 1) ^ p)
        (fun k ↦ (continuous_abs_rpow_radial hp0 (u m - u (k + M₀)).continuousOn
          hr).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Eventually.of_forall (hdom k))
        (Eventually.of_forall htend_pt)
    refine le_of_tendsto htend_int (Eventually.of_forall fun k ↦ ?_)
    have hkN : k + M₀ ≥ N := (le_max_left N M_unif).trans (Nat.le_add_left M₀ k)
    exact (harmonicRadialMean_le_norm_rpow (u m - u (k + M₀)) hr).trans
      (Real.rpow_le_rpow (norm_nonneg _) (hN m hm (k + M₀) hkN) hp0.le)
  obtain ⟨N₁, hN₁⟩ := hcauchy_norm 1 zero_lt_one
  have hv_bound : SatisfiesBound p v := by
    refine ⟨max 1 ((2 : ℝ) ^ (p - 1)) * (‖u N₁‖ ^ p + 1), fun r hr ↦ ?_⟩
    have hsub1 : harmonicRadialMean p (fun z ↦ v z - u N₁ z) r ≤ 1 := by
      have hneg := harmonicRadialMean_neg p (fun z ↦ u N₁ z - v z) r
      simp only [neg_sub] at hneg; rw [hneg]
      simpa only [Real.one_rpow] using hmean_sub zero_lt_one hN₁ N₁ le_rfl r hr
    rw [show v = fun z ↦ u N₁ z + (v z - u N₁ z) from funext fun z ↦ by ring]
    exact (harmonicRadialMean_add_le_general hp0 (u N₁).continuousOn
      (hv_harm.continuousOn.sub (u N₁).continuousOn) hr).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (harmonicRadialMean_le_norm_rpow (u N₁) hr) hsub1) (by positivity))
  set v_space : HarmonicHardySpace p := mkOfHarmonicOnNhd v hv_harm hv_bound
  refine ⟨v_space, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := hcauchy_norm (ε / 2) (half_pos hε)
  filter_upwards [Filter.eventually_ge_atTop N] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖u m - v_space‖ ≤ ε / 2 := by
    refine norm_le_of_forall_harmonicRadialMean_le (u m - v_space) (half_pos hε).le fun r hr ↦ ?_
    have hcongr : harmonicRadialMean p (⇑(u m - v_space)) r =
        harmonicRadialMean p (fun z ↦ u m z - v z) r :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ ↦ by
        simp [v_space, radialPoint_mem_ball hr θ])
    rw [hcongr]; exact hmean_sub (half_pos hε) hN m hm r hr
  exact hle.trans_lt (half_lt_self hε)

end InteriorAndCompleteness
end HarmonicHardySpace
end Complex
