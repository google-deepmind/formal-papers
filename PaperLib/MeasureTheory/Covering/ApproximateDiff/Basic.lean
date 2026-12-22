/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Covering.ApproximateContinuity
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Function.Lusin

import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Approximate Differentiability: Definitions, Characterization, and Whitney Jets

This module develops the foundational theory of approximate differentiability on finite-dimensional
spaces and Euclidean space `EuclideanSpace ℝ (Fin n)` with values in a normed space `F`:

1. **Definitions and basic calculus**: `MeasureTheory.HasApproxDiffAtOn`,
   `MeasureTheory.HasApproxDiffAt`, `MeasureTheory.approxDeriv`, uniqueness at Lebesgue density
   points (`MeasureTheory.HasApproxDiffAtOn.unique`), and approximate continuity
   (`MeasureTheory.HasApproxDiffAtOn.isApproxContinuousAt`).
2. **Characterization and Agreement**:
   `MeasureTheory.hasApproxDiffAtOn_iff_exists_essentialInterior_tendsto`,
   `MeasureTheory.ae_hasApproxDiffAtOn_of_eqOn`, and `MeasureTheory.ae_approxDeriv_eq_of_eqOn`.
3. **Measurability and compact Whitney jets**:
   `MeasureTheory.aestronglyMeasurable_approxDeriv` and
   `MeasureTheory.exists_isCompact_whitneyJet_of_ae_hasApproxDiffAtOn`.

## Main declarations

* `MeasureTheory.HasApproxDiffAtOn`, `MeasureTheory.HasApproxDiffAt`, `MeasureTheory.approxDeriv`
* `MeasureTheory.hasApproxDiffAtOn_iff_exists_essentialInterior_tendsto`
* `MeasureTheory.ae_hasApproxDiffAtOn_of_eqOn`, `MeasureTheory.ae_approxDeriv_eq_of_eqOn`
* `MeasureTheory.aestronglyMeasurable_approxDeriv`
* `MeasureTheory.exists_isCompact_whitneyJet_of_ae_hasApproxDiffAtOn`

## References

* Paweł Goldstein, Zofia Grochulska, Piotr Hajłasz, *Constructing diffeomorphisms and
  homeomorphisms with prescribed derivative*, arXiv:2312.13078 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology MeasureTheory.Measure
open scoped ENNReal NNReal

namespace MeasureTheory

section ApproxDiffDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `f : E → F` is **approximately differentiable** on `s` at `x` with approximate
derivative `L : E →L[ℝ] F` if for every `ε > 0`, `x` is a Lebesgue density point
(`TauCeti.essentialInterior volume`) of `{y ∈ s | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖}`. -/
def HasApproxDiffAtOn (f : E → F) (s : Set E) (x : E) (L : E →L[ℝ] F) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    x ∈ TauCeti.essentialInterior volume {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖}

/-- Definitional unfolding of `MeasureTheory.HasApproxDiffAtOn`. -/
theorem hasApproxDiffAtOn_def (f : E → F) (s : Set E) (x : E) (L : E →L[ℝ] F) :
    HasApproxDiffAtOn f s x L = (∀ ε : ℝ, 0 < ε →
      x ∈ TauCeti.essentialInterior volume {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖}) :=
  rfl

/-- Equivalence unfolding of `MeasureTheory.HasApproxDiffAtOn`. -/
@[simp, grind =]
theorem hasApproxDiffAtOn_iff {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F} :
    HasApproxDiffAtOn f s x L ↔ ∀ ε : ℝ, 0 < ε →
      x ∈ TauCeti.essentialInterior volume {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖} :=
  Iff.rfl

/-- A map `f : E → F` is **approximately differentiable** at `x` with approximate derivative `L`
when it is approximately differentiable on `Set.univ` at `x`. -/
def HasApproxDiffAt (f : E → F) (x : E) (L : E →L[ℝ] F) : Prop :=
  HasApproxDiffAtOn f univ x L

/-- Definitional unfolding of `MeasureTheory.HasApproxDiffAt`. -/
theorem hasApproxDiffAt_def (f : E → F) (x : E) (L : E →L[ℝ] F) :
    HasApproxDiffAt f x L = HasApproxDiffAtOn f univ x L := rfl

/-- Equivalence unfolding of `MeasureTheory.HasApproxDiffAt`. -/
@[simp, grind =]
theorem hasApproxDiffAt_iff {f : E → F} {x : E} {L : E →L[ℝ] F} :
    HasApproxDiffAt f x L ↔ HasApproxDiffAtOn f univ x L := Iff.rfl

/-- The **approximate derivative** of `f : E → F` on `s` at `x`, chosen via `Classical.choose` when
`∃ L, HasApproxDiffAtOn f s x L` and defaulted to `0` otherwise. -/
noncomputable def approxDeriv (f : E → F) (s : Set E) (x : E) : E →L[ℝ] F := by
  classical
  exact if h : ∃ L, HasApproxDiffAtOn f s x L then h.choose else 0

/-- Definitional unfolding of `MeasureTheory.approxDeriv`. -/
theorem approxDeriv_def (f : E → F) (s : Set E) (x : E) :
    approxDeriv f s x = (by classical exact if h : ∃ L, HasApproxDiffAtOn f s x L then
      h.choose else 0) := rfl

/-- If `f` is approximately differentiable on `s` at `x`, then `approxDeriv f s x` witnesses
approximate differentiability there. -/
theorem HasApproxDiffAtOn.hasApproxDiffAtOn_approxDeriv {f : E → F} {s : Set E} {x : E}
    {L : E →L[ℝ] F} (h : HasApproxDiffAtOn f s x L) :
    HasApproxDiffAtOn f s x (approxDeriv f s x) := by
  classical
  rw [approxDeriv_def]
  split_ifs with hex
  · exact hex.choose_spec
  · exact (hex ⟨L, h⟩).elim

/-- Strict-inequality characterization of `HasApproxDiffAtOn` valid in all dimensions
(including `dim = 0`): `y ≠ x → ‖f y - f x - L (y - x)‖ < ε * ‖y - x‖`. -/
theorem hasApproxDiffAtOn_iff_ne_imp_lt {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F} :
    HasApproxDiffAtOn f s x L ↔ ∀ ε : ℝ, 0 < ε → x ∈ TauCeti.essentialInterior volume
      {y ∈ s | y ≠ x → ‖f y - f x - L (y - x)‖ < ε * ‖y - x‖} := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · refine TauCeti.essentialInterior_mono (fun y hy ↦ ?_) (h (ε / 2) (half_pos hε))
    refine ⟨hy.1, fun hne ↦ ?_⟩
    have hnorm : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    exact hy.2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hnorm)
  · refine TauCeti.essentialInterior_mono (fun y hy ↦ ?_) (h ε hε)
    refine ⟨hy.1, ?_⟩
    by_cases hne : y = x
    · subst hne; simp
    · exact (hy.2 hne).le

/-- Monotonicity of `HasApproxDiffAtOn` in the domain `s`. -/
theorem HasApproxDiffAtOn.mono {f : E → F} {s t : Set E} {x : E} {L : E →L[ℝ] F}
    (h : HasApproxDiffAtOn f s x L) (hst : s ⊆ t) : HasApproxDiffAtOn f t x L := by
  intro ε hε
  refine TauCeti.essentialInterior_mono ?_ (h ε hε)
  exact fun _ hy ↦ ⟨hst hy.1, hy.2⟩

/-- Any approximate derivative on `s` at `x` puts `x` in the essential interior of `s`. -/
theorem HasApproxDiffAtOn.mem_essentialInterior {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F}
    (h : HasApproxDiffAtOn f s x L) : x ∈ TauCeti.essentialInterior volume s :=
  TauCeti.essentialInterior_mono
    (s := {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ 1 * ‖y - x‖}) (fun _ hy ↦ hy.1) (h 1 one_pos)

/-- Every point of Fréchet differentiability with `x ∈ essentialInterior volume s` is
approximately differentiable on `s` with the same derivative. -/
theorem _root_.HasFDerivAt.hasApproxDiffAtOn {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F}
    [OpensMeasurableSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure]
    (hf : HasFDerivAt f L x) (hx : x ∈ TauCeti.essentialInterior volume s) :
    HasApproxDiffAtOn f s x L := by
  intro ε hε
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound hε)
  have hsub : ball x r ∩ s ⊆ {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖} := by
    intro y ⟨hyB, hys⟩
    refine ⟨hys, ?_⟩
    have := hr_sub hyB
    simpa only [mem_ofPred_eq] using this
  refine TauCeti.essentialInterior_mono hsub ?_
  have hball : NullMeasurableSet (ball x r) volume := isOpen_ball.measurableSet.nullMeasurableSet
  rw [TauCeti.essentialInterior_inter hball]
  refine ⟨TauCeti.interior_subset_essentialInterior ?_, hx⟩
  rw [isOpen_ball.interior_eq]
  exact mem_ball_self hr

/-- Every point of Fréchet differentiability is approximately differentiable at `x`. -/
theorem _root_.HasFDerivAt.hasApproxDiffAt {f : E → F} {x : E} {L : E →L[ℝ] F}
    [OpensMeasurableSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure]
    (hf : HasFDerivAt f L x) : HasApproxDiffAt f x L := by
  refine hf.hasApproxDiffAtOn (TauCeti.interior_subset_essentialInterior ?_)
  rw [interior_univ]; exact mem_univ x

end ApproxDiffDefs

private lemma measure_diff_ae_eq_zero {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set X} (hU : MeasurableSet U) {f g : X → Y} (hfg : ∀ᵐ x ∂(μ.restrict U), f x = g x) :
    μ {y ∈ U | f y ≠ g y} = 0 := by
  have heq : {y ∈ U | f y ≠ g y} = {y | f y ≠ g y} ∩ U := by ext y; simp [and_comm]
  rw [heq, ← Measure.restrict_apply₀' hU.nullMeasurableSet]; exact ae_iff.1 hfg

section ApproxDiffCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma measure_ball_sdiff_lt_of_mul_lt {S : Set E} (hS : NullMeasurableSet S volume)
    {x : E} {r : ℝ} {c : ℝ≥0∞} (hc : c ≤ 1)
    (hgt : (1 - c) * volume (ball x r) < volume (S ∩ ball x r)) :
    volume (ball x r \ S) < c * volume (ball x r) := by
  have hfin : volume (S ∩ ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  rw [show ball x r \ S = ball x r \ (S ∩ ball x r) by ext y; simp,
    measure_sdiff inter_subset_right (hS.inter measurableSet_ball.nullMeasurableSet) hfin]
  refine ENNReal.sub_lt_of_lt_add (measure_mono inter_subset_right) ?_
  have hsum : c * volume (ball x r) + (1 - c) * volume (ball x r) = volume (ball x r) := by
    rw [← add_mul, add_comm, tsub_add_cancel_of_le hc, one_mul]
  conv_lhs => rw [← hsum]
  exact ENNReal.add_lt_add_left
    (ENNReal.mul_ne_top (hc.trans_lt ENNReal.one_lt_top).ne measure_ball_lt_top.ne) hgt

private lemma measure_inter_ball_gt_of_sdiff_lt {S : Set E} (hS : NullMeasurableSet S volume)
    {x : E} {r : ℝ} {c : ℝ≥0∞} (hc : c ≤ 1)
    (hlt : volume (ball x r \ S) < c * volume (ball x r)) :
    (1 - c) * volume (ball x r) < volume (S ∩ ball x r) := by
  have hfin : volume (S ∩ ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have hmeas_eq := measure_sdiff inter_subset_right
    (hS.inter measurableSet_ball.nullMeasurableSet) hfin
  rw [← show ball x r \ S = ball x r \ (S ∩ ball x r) by ext y; simp] at hmeas_eq
  have hsum : volume (S ∩ ball x r) + volume (ball x r \ S) = volume (ball x r) := by
    rw [hmeas_eq, add_tsub_cancel_of_le (measure_mono inter_subset_right)]
  have hsum2 : (1 - c) * volume (ball x r) + c * volume (ball x r) = volume (ball x r) := by
    rw [← add_mul, tsub_add_cancel_of_le hc, one_mul]
  have hne_top : (1 - c) * volume (ball x r) ≠ ⊤ := ENNReal.mul_ne_top
    ((tsub_le_self : 1 - c ≤ 1).trans_lt ENNReal.one_lt_top).ne measure_ball_lt_top.ne
  by_contra hle; push Not at hle
  have hcontra : volume (ball x r) < volume (ball x r) := by
    calc volume (ball x r) = volume (S ∩ ball x r) + volume (ball x r \ S) := hsum.symm
      _ ≤ (1 - c) * volume (ball x r) + volume (ball x r \ S) := add_le_add_left hle _
      _ < (1 - c) * volume (ball x r) + c * volume (ball x r) := ENNReal.add_lt_add_left hne_top hlt
      _ = volume (ball x r) := hsum2
  exact hcontra.false

private lemma measure_inter_ball_gt_of_mem_essentialInterior {S : Set E} {x : E}
    (hx : x ∈ TauCeti.essentialInterior volume S) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ioo 0 δ, a * volume (ball x r) < volume (S ∩ ball x r) := by
  have hdens := TauCeti.hasDensityAt_iff.1 (TauCeti.mem_essentialInterior.1 hx)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.1 ((tendsto_order.1 hdens).1 a ha)
  refine ⟨δ, hδ, fun r ⟨hr0, hrδ⟩ ↦ ?_⟩
  have hratio := hδ_spec ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg hr0.le]; exact hrδ, hr0⟩
  have hball_ae := volume.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr0.ne'
  have h1 := (ENNReal.lt_div_iff_mul_lt (Or.inl (measure_closedBall_pos volume x hr0).ne')
    (Or.inl measure_closedBall_lt_top.ne)).1 hratio
  rwa [hball_ae.measure_eq, measure_congr (EventuallyEqSet.rfl.inter hball_ae)] at h1

/-- In a nontrivial finite-dimensional space with an additive Haar `volume`, strict `<` for `y ≠ x`
coincides with `HasApproxDiffAtOn` since singletons are null. -/
theorem hasApproxDiffAtOn_iff_lt [Nontrivial E] {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F} :
    HasApproxDiffAtOn f s x L ↔ ∀ ε : ℝ, 0 < ε → x ∈ TauCeti.essentialInterior volume
      {y ∈ s | y ≠ x ∧ ‖f y - f x - L (y - x)‖ < ε * ‖y - x‖} := by
  rw [hasApproxDiffAtOn_iff_ne_imp_lt]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [TauCeti.essentialInterior_congr_ae ?_]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)] with y hy
  exact ⟨fun ⟨hys, h2⟩ ↦ ⟨hys, hy, h2 hy⟩, fun ⟨hys, _, h2⟩ ↦ ⟨hys, fun _ ↦ h2⟩⟩

omit [(volume : Measure E).IsAddHaarMeasure] in
private lemma nullMeasurableSet_approxDiffSet {f : E → F} {s : Set E}
    (hs : NullMeasurableSet s volume) (hf : AEStronglyMeasurable f (volume.restrict s))
    (x : E) (L : E →L[ℝ] F) (ε : ℝ) :
    NullMeasurableSet {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖} volume := by
  have hsm : StronglyMeasurable fun y ↦ hf.mk f y - f x - L (y - x) :=
    (hf.stronglyMeasurable_mk.sub stronglyMeasurable_const).sub
      (L.continuous.comp (continuous_id.sub continuous_const)).stronglyMeasurable
  have hgm : MeasurableSet {y : E | ‖hf.mk f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖} :=
    measurableSet_le hsm.norm.measurable
      (measurable_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)
  refine (hs.inter hgm.nullMeasurableSet).congr ?_
  filter_upwards [(ae_restrict_iff'₀ hs).1 hf.ae_eq_mk] with y hy
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hys, _⟩ ↦ ⟨hys, by rwa [hy hys]⟩,
    fun ⟨hys, _⟩ ↦ ⟨hys, by rwa [← hy hys]⟩⟩

/-- Approximate differentiability on a null-measurable set `s` for an a.e. strongly measurable map
implies approximate continuity at `x`. -/
theorem HasApproxDiffAtOn.isApproxContinuousAt {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F}
    (hs : NullMeasurableSet s volume) (hf : AEStronglyMeasurable f (volume.restrict s))
    (h : HasApproxDiffAtOn f s x L) : IsApproxContinuousAt volume f x := by
  intro V hV
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  let r := δ / (2 * (‖L‖ + 1))
  have hr : 0 < r := by positivity
  have hball : NullMeasurableSet (ball x r) volume := isOpen_ball.measurableSet.nullMeasurableSet
  let A := {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ 1 * ‖y - x‖}
  have hx_int : x ∈ TauCeti.essentialInterior volume (ball x r ∩ A) := by
    rw [TauCeti.essentialInterior_inter hball]
    exact ⟨TauCeti.interior_subset_essentialInterior (by
      rw [isOpen_ball.interior_eq]; exact mem_ball_self hr), h 1 one_pos⟩
  have hBA := hball.inter (nullMeasurableSet_approxDiffSet hs hf x L 1)
  have hsub : {z : E | f z ∉ V} ⊆ (ball x r ∩ A)ᶜ := fun z hz ⟨hzB, _, hzdiff⟩ ↦
    hz (hδV (mem_ball_iff_norm.2 (by
      have hpos : (0 : ℝ) < ‖L‖ + 1 := by positivity
      calc ‖f z - f x‖ = ‖(f z - f x - L (z - x)) + L (z - x)‖ := by abel_nf
        _ ≤ ‖f z - f x - L (z - x)‖ + ‖L (z - x)‖ := norm_add_le _ _
        _ ≤ (‖L‖ + 1) * ‖z - x‖ := by linarith [L.le_opNorm (z - x)]
        _ ≤ (‖L‖ + 1) * r := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hzB).le hpos.le
        _ = δ / 2 := by dsimp [r]; field_simp [hpos.ne']
        _ < δ := half_lt_self hδ)))
  exact TauCeti.essentialExterior_anti hsub
    ((TauCeti.essentialExterior_compl (μ := volume) hBA).symm ▸ hx_int)

/-- Sector / half-ball operator-norm bound: if `A ∩ ball x r` covers strictly more than
`1 - 4⁻¹ ^ dim E` of `ball x r` and `‖L (y - x)‖ ≤ c * ‖y - x‖` there, then `‖L‖ ≤ 6 * c`. -/
private lemma opNorm_le_of_measure_inter_ball_gt {L : E →L[ℝ] F} {A : Set E}
    {x : E} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hA_le : ∀ y ∈ A ∩ ball x r, ‖L (y - x)‖ ≤ c * ‖y - x‖)
    (hmeas : (1 - (4⁻¹ : ℝ≥0∞) ^ Module.finrank ℝ E) * volume (ball x r) <
      volume (A ∩ ball x r)) : ‖L‖ ≤ 6 * c := by
  by_contra hgt; push Not at hgt
  obtain ⟨v, hv1, hvL⟩ : ∃ v : E, ‖v‖ = 1 ∧ (3 / 4 : ℝ) * ‖L‖ < ‖L v‖ := by
    by_contra hle; push Not at hle
    have hw : ∀ w : E, ‖L w‖ ≤ (3 / 4 : ℝ) * ‖L‖ * ‖w‖ := fun w ↦ by
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have := hle (‖w‖⁻¹ • w) (by simp [norm_smul, inv_mul_cancel₀ hwn.ne'])
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn.le),
          inv_mul_le_iff₀ hwn] at this
        linarith
    linarith [ContinuousLinearMap.opNorm_le_bound L (by positivity) hw]
  have : Nontrivial E := ⟨⟨v, 0, fun h ↦ by simp [h] at hv1⟩⟩
  let B' := ball (x + (r / 2) • v) (r / 4)
  have hv_norm : ‖(r / 2) • v‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hv1, mul_one]
  have hB'_sub : B' ⊆ ball x r := fun y hy ↦ by
    rw [mem_ball_iff_norm] at hy ⊢
    calc ‖y - x‖ ≤ ‖y - (x + (r / 2) • v)‖ + ‖(r / 2) • v‖ := by
          simpa [sub_eq_add_neg, add_assoc] using norm_add_le (y - (x + (r / 2) • v)) ((r / 2) • v)
      _ < r := by linarith
  have hvol_B' : volume B' = (4⁻¹ : ℝ≥0∞) ^ Module.finrank ℝ E * volume (ball x r) := by
    rw [Measure.addHaar_ball volume (x + (r / 2) • v) (by positivity : 0 ≤ r / 4),
      Measure.addHaar_ball volume x hr.le, div_eq_inv_mul, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (by positivity) _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]; ring
  have hB'_inter : (A ∩ B').Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have hsub : A ∩ ball x r ⊆ ball x r \ B' := fun y ⟨hyA, hyB⟩ ↦
      ⟨hyB, fun hyB' ↦ (hempty ▸ ⟨hyA, hyB'⟩ : y ∈ (∅ : Set E))⟩
    exact hmeas.not_ge ((measure_mono hsub).trans (by
      rw [measure_sdiff hB'_sub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        hvol_B', ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne), one_mul]))
  obtain ⟨y, hyA, hyB'⟩ := hB'_inter
  have hyB : y ∈ ball x r := hB'_sub hyB'
  rw [mem_ball_iff_norm] at hyB'
  have hynorm : ‖y - x‖ < 3 * r / 4 := by
    have := norm_add_le (y - (x + (r / 2) • v)) ((r / 2) • v)
    rw [show y - (x + (r / 2) • v) + (r / 2) • v = y - x by abel] at this; linarith
  have hlow : (r / 8) * ‖L‖ < ‖L (y - x)‖ := by
    have h1 : ‖L ((r / 2) • v)‖ ≤ ‖L (y - x)‖ + ‖L (y - (x + (r / 2) • v))‖ := by
      rw [show L ((r / 2) • v) = L (y - x) - L (y - (x + (r / 2) • v)) by rw [← map_sub]; abel_nf]
      exact norm_sub_le _ _
    have h2 : (3 * r / 8) * ‖L‖ < ‖L ((r / 2) • v)‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
    have h3 : ‖L (y - (x + (r / 2) • v))‖ ≤ (r / 4) * ‖L‖ :=
      (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hyB'.le (norm_nonneg _)).trans_eq
        (mul_comm _ _))
    linarith
  have hup := (hA_le y ⟨hyA, hyB⟩).trans (mul_le_mul_of_nonneg_left hynorm.le hc)
  have hmul : (r / 8) * ‖L‖ < (r / 8) * (6 * c) := by linarith
  exact ((mul_lt_mul_iff_of_pos_left (by positivity : 0 < r / 8)).1 hmul).not_gt hgt |>.elim

/-- **Uniqueness of the approximate derivative.** If `s` is null-measurable and `f` is a.e.
strongly measurable on `s`, then `f` has at most one approximate derivative on `s` at `x`. -/
theorem HasApproxDiffAtOn.unique {f : E → F} {s : Set E} {x : E} {L₁ L₂ : E →L[ℝ] F}
    (hs : NullMeasurableSet s volume) (hf : AEStronglyMeasurable f (volume.restrict s))
    (h₁ : HasApproxDiffAtOn f s x L₁) (h₂ : HasApproxDiffAtOn f s x L₂) : L₁ = L₂ := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  let ε' := ε / 12
  let A₁ := {y ∈ s | ‖f y - f x - L₁ (y - x)‖ ≤ ε' * ‖y - x‖}
  let A₂ := {y ∈ s | ‖f y - f x - L₂ (y - x)‖ ≤ ε' * ‖y - x‖}
  have hx_int : x ∈ TauCeti.essentialInterior volume (A₁ ∩ A₂) := by
    rw [TauCeti.essentialInterior_inter (nullMeasurableSet_approxDiffSet hs hf x L₁ ε')]
    exact ⟨h₁ ε' (by positivity), h₂ ε' (by positivity)⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := measure_inter_ball_gt_of_mem_essentialInterior hx_int
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (pow_ne_zero (Module.finrank ℝ E) (by norm_num : (4⁻¹ : ℝ≥0∞) ≠ 0)))
  have hle : ∀ y ∈ (A₁ ∩ A₂) ∩ ball x (δ / 2), ‖(L₁ - L₂) (y - x)‖ ≤ (2 * ε') * ‖y - x‖ := by
    intro y ⟨⟨hy₁, hy₂⟩, _⟩
    calc ‖(L₁ - L₂) (y - x)‖
        = ‖(f y - f x - L₂ (y - x)) - (f y - f x - L₁ (y - x))‖ := by
          rw [_root_.sub_apply]; congr 1; abel
      _ ≤ ‖f y - f x - L₂ (y - x)‖ + ‖f y - f x - L₁ (y - x)‖ := norm_sub_le _ _
      _ ≤ (2 * ε') * ‖y - x‖ := by linarith [hy₁.2, hy₂.2]
  exact (opNorm_le_of_measure_inter_ball_gt (half_pos hδ) (by positivity) hle
    (hδ_spec (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩)).trans_eq (by dsimp [ε']; ring)

/-- If `HasApproxDiffAtOn f s x L` for null-measurable `s` and a.e. strongly measurable `f`,
then `approxDeriv f s x = L`. -/
theorem HasApproxDiffAtOn.approxDeriv_eq {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F}
    (hs : NullMeasurableSet s volume) (hf : AEStronglyMeasurable f (volume.restrict s))
    (h : HasApproxDiffAtOn f s x L) : approxDeriv f s x = L :=
  h.hasApproxDiffAtOn_approxDeriv.unique hs hf h

/-- At a density point `x` of a null-measurable set `s` where `f` is Fréchet differentiable with
derivative `L` and a.e. strongly measurable on `s`, `approxDeriv f s x = L`. -/
theorem _root_.HasFDerivAt.approxDeriv_eq {f : E → F} {s : Set E} {x : E} {L : E →L[ℝ] F}
    (hs : NullMeasurableSet s volume) (hf : AEStronglyMeasurable f (volume.restrict s))
    (hfd : HasFDerivAt f L x) (hx : x ∈ TauCeti.essentialInterior volume s) :
    approxDeriv f s x = L :=
  HasApproxDiffAtOn.approxDeriv_eq hs hf (hfd.hasApproxDiffAtOn hx)

/-- **Characterization Lemma.** When `s` is null-measurable and `f` is a.e. strongly
measurable on `s`, `f` is approximately differentiable on `s` at `x` with derivative `L` iff
there exists `Eₓ ⊆ s` with `x ∈ TauCeti.essentialInterior volume Eₓ` along which
`‖f y - f x - L (y - x)‖ / ‖y - x‖ → 0` as `y → x` in `Eₓ \ {x}`. -/
theorem hasApproxDiffAtOn_iff_exists_essentialInterior_tendsto {f : E → F} {s : Set E} {x : E}
    {L : E →L[ℝ] F} (hs : NullMeasurableSet s volume)
    (hf : AEStronglyMeasurable f (volume.restrict s)) :
    HasApproxDiffAtOn f s x L ↔ ∃ Eₓ ⊆ s, x ∈ TauCeti.essentialInterior volume Eₓ ∧
      Tendsto (fun y ↦ ‖f y - f x - L (y - x)‖ / ‖y - x‖) (𝓝[Eₓ \ {x}] x) (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨Eₓ, hEs, hxE, htend⟩ ε hε ↦ ?_⟩
  · rcases subsingleton_or_nontrivial E with hE | hE
    · refine ⟨s, Subset.rfl, h.mem_essentialInterior, ?_⟩
      rw [show s \ {x} = ∅ from eq_empty_iff_forall_notMem.2 fun y hy ↦
        hy.2 (Subsingleton.elim y x), nhdsWithin_empty]
      exact tendsto_bot
    · set d := Module.finrank ℝ E
      have hd : 0 < d := Module.finrank_pos
      let A : ℕ → Set E := fun k ↦ {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ (1 / (k + 1 : ℝ)) * ‖y - x‖}
      have hA_meas : ∀ k, NullMeasurableSet (A k) volume :=
        fun k ↦ nullMeasurableSet_approxDiffSet hs hf x L (1 / (k + 1 : ℝ))
      have hδ : ∀ k : ℕ, ∃ δ > (0 : ℝ), ∀ ρ ∈ Ioo 0 δ,
          volume ((A k)ᶜ ∩ closedBall x ρ) / volume (closedBall x ρ) <
            (2⁻¹ : ℝ≥0∞) ^ (k + 2) := fun k ↦ by
        have hext : x ∈ TauCeti.essentialExterior volume (A k)ᶜ :=
          (TauCeti.essentialExterior_compl (hA_meas k)).symm ▸ h (1 / (k + 1 : ℝ)) (by positivity)
        obtain ⟨δ, hδ0, hδr⟩ := Metric.mem_nhdsWithin_iff.1 ((TauCeti.hasDensityAt_iff.1
          (TauCeti.mem_essentialExterior.1 hext))
            (Iio_mem_nhds (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) (k + 2))))
        exact ⟨δ, hδ0, fun ρ hρ ↦
          hδr ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg hρ.1.le]; exact hρ.2, hρ.1⟩⟩
      choose δ hδ_pos hδ_spec using hδ
      let r : ℕ → ℝ := Nat.rec (min 1 (δ 0 / 2)) fun k rk ↦ min (rk / (k + 2 : ℝ)) (δ (k + 1) / 2)
      have hr_pos : ∀ k, 0 < r k := fun k ↦ by
        induction k with
        | zero => exact lt_min one_pos (half_pos (hδ_pos 0))
        | succ k ih => exact lt_min (div_pos ih (by positivity)) (half_pos (hδ_pos (k + 1)))
      have hr_lt_δ : ∀ k, r k < δ k := fun k ↦ by
        cases k <;> exact (min_le_right _ _).trans_lt (half_lt_self (hδ_pos _))
      have hr_step : ∀ k, r (k + 1) ≤ r k / (k + 2 : ℝ) := fun k ↦ min_le_left _ _
      have hr_anti : StrictAnti r := strictAnti_nat_of_succ_lt fun k ↦
        (hr_step k).trans_lt (div_lt_self (hr_pos k) (by norm_cast; omega))
      have hr_tend : Tendsto r atTop (𝓝 0) := by
        have hle : ∀ k, r k ≤ (1 / 2 : ℝ) ^ k * r 0 := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            calc r (k + 1) ≤ r k / (k + 2 : ℝ) := hr_step k
              _ ≤ r k / 2 :=
                div_le_div_of_nonneg_left (hr_pos k).le (by norm_num) (by norm_cast; omega)
              _ ≤ (1 / 2 : ℝ) ^ (k + 1) * r 0 := by rw [pow_succ']; linarith
        exact squeeze_zero (fun k ↦ (hr_pos k).le) hle (by simpa using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r 0)))
      let Eₓ : Set E := ⋃ k : ℕ, A k ∩ (closedBall x (r k) \ closedBall x (r (k + 1)))
      have hE_meas : NullMeasurableSet Eₓ volume := .iUnion fun k ↦ (hA_meas k).inter
        (isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet).nullMeasurableSet
      refine ⟨Eₓ, iUnion_subset fun k ↦ inter_subset_left.trans (fun _ hy ↦ hy.1), ?_, ?_⟩
      · rw [← TauCeti.essentialExterior_compl hE_meas, TauCeti.mem_essentialExterior,
          TauCeti.hasDensityAt_iff, ENNReal.tendsto_nhds_zero]
        intro η hη
        have htail : ∃ M : ℕ, (2⁻¹ : ℝ≥0∞) ^ (M + 2) + (2⁻¹ : ℝ≥0∞) ^ (M + 3) +
            ENNReal.ofReal ((1 / (M + 3 : ℝ)) ^ d) ≤ η := by
          have hb2 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)
          have hb_s : ∀ s : ℕ, Tendsto (fun M : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (M + s)) atTop (𝓝 0) :=
            fun s ↦ by simp_rw [pow_add]; simpa [zero_mul] using
              ENNReal.Tendsto.mul_const hb2 (Or.inr (by simp))
          have h3 : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((1 / (M + 3 : ℝ)) ^ d)) atTop (𝓝 0) :=
            ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (by simpa [zero_pow hd.ne'] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow d)
          exact ((tendsto_order.1 (by simpa using ((hb_s 2).add (hb_s 3)).add h3)).2 η
            hη).exists.imp fun _ hM ↦ hM.le
        obtain ⟨M, hM⟩ := htail
        filter_upwards [Ioo_mem_nhdsGT (hr_pos M)] with ρ ⟨hρ0, hρM⟩
        have hex : ∃ k : ℕ, r (k + 1) < ρ := ((tendsto_order.1 hr_tend).2 ρ hρ0).exists.imp
          fun k hk ↦ (hr_anti (Nat.lt_succ_self k)).trans hk
        classical
        let k := Nat.find hex
        have hMk : M ≤ k := by
          by_contra hlt; push Not at hlt
          linarith [hr_anti.antitone (Nat.succ_le_iff.2 hlt), Nat.find_spec hex]
        have hkp : r (k + 1) < ρ := Nat.find_spec hex
        have hkr : ρ ≤ r k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · exact hk0 ▸ hρM.le.trans (hr_anti.antitone (Nat.zero_le M))
          · exact le_of_not_gt fun hgt ↦ Nat.find_min hex (Nat.sub_one_lt_of_lt hk0)
              (by rwa [Nat.sub_add_cancel hk0])
        have hsub_compl : Eₓᶜ ∩ closedBall x ρ ⊆ ((A k)ᶜ ∩ closedBall x ρ) ∪
            ((A (k + 1))ᶜ ∩ closedBall x (r (k + 1))) ∪ closedBall x (r (k + 2)) :=
          fun y ⟨hyE, hyB⟩ ↦ by
            by_cases hy2 : y ∈ closedBall x (r (k + 2))
            · exact Or.inr hy2
            · by_cases hy1 : y ∈ closedBall x (r (k + 1))
              · exact Or.inl (Or.inr ⟨fun hyA1 ↦ hyE (mem_iUnion.2 ⟨k + 1, hyA1, hy1, hy2⟩), hy1⟩)
              · exact Or.inl (Or.inl ⟨fun hyA0 ↦ hyE (mem_iUnion.2 ⟨k, hyA0,
                  closedBall_subset_closedBall hkr hyB, hy1⟩), hyB⟩)
        have hden : volume (closedBall x (r (k + 1))) ≤ volume (closedBall x ρ) :=
          measure_mono (closedBall_subset_closedBall hkp.le)
        have h1 := hδ_spec k ρ ⟨hρ0, hkr.trans_lt (hr_lt_δ k)⟩
        have h2 : volume ((A (k + 1))ᶜ ∩ closedBall x (r (k + 1))) / volume (closedBall x ρ) ≤
            (2⁻¹ : ℝ≥0∞) ^ (k + 3) :=
          (ENNReal.div_le_div_left hden _).trans (hδ_spec (k + 1) (r (k + 1))
            ⟨hr_pos (k + 1), hr_lt_δ (k + 1)⟩).le
        have h3 : volume (closedBall x (r (k + 2))) / volume (closedBall x ρ) ≤
            ENNReal.ofReal ((1 / (k + 3 : ℝ)) ^ d) := by
          refine (ENNReal.div_le_div_left hden _).trans ?_
          rw [Measure.addHaar_closedBall volume x (hr_pos (k + 2)).le,
            Measure.addHaar_closedBall volume x (hr_pos (k + 1)).le,
            mul_comm _ (volume (ball 0 1)), mul_comm _ (volume (ball 0 1)),
            ENNReal.mul_div_mul_left _ _ (measure_ball_pos volume 0 zero_lt_one).ne'
              measure_ball_lt_top.ne,
            ← ENNReal.ofReal_div_of_pos (pow_pos (hr_pos (k + 1)) _), ← div_pow]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
            (div_nonneg (hr_pos (k + 2)).le (hr_pos (k + 1)).le) ?_ d)
          rw [div_le_iff₀ (hr_pos (k + 1))]
          have hstep := hr_step (k + 1)
          rw [div_eq_mul_inv, mul_comm] at hstep
          push_cast at hstep; norm_num [add_assoc] at hstep
          simpa [one_div, mul_comm] using hstep
        have hmu_union : volume (Eₓᶜ ∩ closedBall x ρ) ≤ volume ((A k)ᶜ ∩ closedBall x ρ) +
            volume ((A (k + 1))ᶜ ∩ closedBall x (r (k + 1))) + volume (closedBall x (r (k + 2))) :=
          (measure_mono hsub_compl).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
        calc volume (Eₓᶜ ∩ closedBall x ρ) / volume (closedBall x ρ)
            ≤ (volume ((A k)ᶜ ∩ closedBall x ρ) + volume ((A (k + 1))ᶜ ∩ closedBall x (r (k + 1))) +
                volume (closedBall x (r (k + 2)))) / volume (closedBall x ρ) :=
              ENNReal.div_le_div_right hmu_union _
          _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 2) + (2⁻¹ : ℝ≥0∞) ^ (k + 3) +
                ENNReal.ofReal ((1 / (k + 3 : ℝ)) ^ d) := by
              rw [ENNReal.add_div, ENNReal.add_div]; exact add_le_add (add_le_add h1.le h2) h3
          _ ≤ (2⁻¹ : ℝ≥0∞) ^ (M + 2) + (2⁻¹ : ℝ≥0∞) ^ (M + 3) +
                ENNReal.ofReal ((1 / (M + 3 : ℝ)) ^ d) := add_le_add (add_le_add
              (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
              (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)))
              (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
                (one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)) d))
          _ ≤ η := hM
      · rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        refine ⟨r K, hr_pos K, fun {y} ⟨hyE, hyne⟩ _ ↦ ?_⟩
        obtain ⟨k, ⟨hyAk, _, hy_out⟩⟩ := mem_iUnion.1 hyE
        have hKk : K ≤ k := by
          by_contra hlt; push Not at hlt
          rw [mem_closedBall, not_le] at hy_out
          linarith [hr_anti.antitone (Nat.succ_le_iff.2 hlt)]
        have hnorm : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyne)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hnorm.le),
          div_lt_iff₀ hnorm]
        have hle' : (1 / (k + 1 : ℝ)) ≤ (1 / (K + 1 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
        calc ‖f y - f x - L (y - x)‖ ≤ (1 / (K + 1 : ℝ)) * ‖y - x‖ :=
              hyAk.2.trans (mul_le_mul_of_nonneg_right hle' hnorm.le)
          _ < ε * ‖y - x‖ := mul_lt_mul_of_pos_right hK hnorm
  · obtain ⟨U, hU_open, hxU, hU_sub⟩ := mem_nhdsWithin.1 (htend (Iio_mem_nhds hε))
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (hU_open.mem_nhds hxU)
    have hsub : ball x δ ∩ Eₓ ⊆ {y ∈ s | ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖} := by
      intro y ⟨hyB, hyE⟩
      refine ⟨hEs hyE, ?_⟩
      by_cases hne : y = x
      · subst hne; simp
      · have hlt := hU_sub ⟨hδU hyB, hyE, hne⟩
        rw [mem_preimage, mem_Iio, div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))] at hlt
        exact hlt.le
    refine TauCeti.essentialInterior_mono hsub ?_
    rw [TauCeti.essentialInterior_inter isOpen_ball.measurableSet.nullMeasurableSet]
    exact ⟨TauCeti.interior_subset_essentialInterior (by
      rw [isOpen_ball.interior_eq]; exact mem_ball_self hδ), hxE⟩

/-- **Agreement Lemma.** If `f` is approximately differentiable a.e. on `U` and `f = g`
on a null-measurable subset `E₀ ⊆ U`, then `g` is approximately differentiable on `E₀` at almost
every point of `E₀`, with `approxDeriv g E₀ x = approxDeriv f U x`. -/
theorem ae_hasApproxDiffAtOn_of_eqOn {f g : E → F} {U E₀ : Set E}
    (hE : NullMeasurableSet E₀ volume) (hEU : E₀ ⊆ U)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L) (hfg : EqOn f g E₀) :
    ∀ᵐ x ∂(volume.restrict E₀), HasApproxDiffAtOn g E₀ x (approxDeriv f U x) ∧
      approxDeriv g E₀ x = approxDeriv f U x := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict E₀) :=
    (hf_meas.mono_measure (Measure.restrict_mono hEU le_rfl)).congr
      ((ae_restrict_iff'₀ hE).2 (ae_of_all _ fun x hx ↦ hfg hx))
  have hdens : ∀ᵐ x ∂(volume.restrict E₀), x ∈ TauCeti.essentialInterior volume E₀ :=
    (ae_restrict_iff'₀ hE).2 ((eventuallyEqSet_iff.1
      (TauCeti.essentialInterior_ae_eq hE)).mono fun _ hx ↦ hx.2)
  filter_upwards [ae_mono (Measure.restrict_mono hEU le_rfl) hf, hdens, ae_restrict_mem₀ hE]
    with x ⟨_, hL⟩ hxE₀ hx_mem
  have hLg : HasApproxDiffAtOn g E₀ x (approxDeriv f U x) := fun ε hε ↦ by
    have heq : {y ∈ E₀ | ‖g y - g x - approxDeriv f U x (y - x)‖ ≤ ε * ‖y - x‖} =
        E₀ ∩ {y ∈ U | ‖f y - f x - approxDeriv f U x (y - x)‖ ≤ ε * ‖y - x‖} := by
      ext y; simp only [mem_ofPred_eq, mem_inter_iff]
      refine ⟨fun ⟨hyE, hy⟩ ↦ ⟨hyE, hEU hyE, by rwa [hfg hyE, hfg hx_mem]⟩,
        fun ⟨hyE, _, hy⟩ ↦ ⟨hyE, by rwa [← hfg hyE, ← hfg hx_mem]⟩⟩
    rw [heq, TauCeti.essentialInterior_inter hE]
    exact ⟨hxE₀, hL.hasApproxDiffAtOn_approxDeriv ε hε⟩
  exact ⟨hLg, HasApproxDiffAtOn.approxDeriv_eq hE hg_meas hLg⟩

/-- Corollary of Agreement Lemma for `approxDeriv` on `U` when `g` is a.e. strongly
measurable on `U` and `U` is null-measurable. -/
theorem ae_approxDeriv_eq_of_eqOn {f g : E → F} {U E₀ : Set E}
    (hU : NullMeasurableSet U volume) (hE : NullMeasurableSet E₀ volume) (hEU : E₀ ⊆ U)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hg_meas : AEStronglyMeasurable g (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L) (hfg : EqOn f g E₀) :
    ∀ᵐ x ∂(volume.restrict E₀), HasApproxDiffAtOn g U x (approxDeriv f U x) ∧
      approxDeriv g U x = approxDeriv f U x := by
  filter_upwards [ae_hasApproxDiffAtOn_of_eqOn hE hEU hf_meas hf hfg] with x ⟨hgE, _⟩
  exact ⟨hgE.mono hEU, HasApproxDiffAtOn.approxDeriv_eq hU hg_meas (hgE.mono hEU)⟩

end ApproxDiffCalculus

section WhitneyApproximation

/-- For an a.e. strongly measurable map `f : EuclideanSpace ℝ (Fin n) → F` into a finite-dimensional
space `F` that is a.e. approximately differentiable on an open set `U`, `approxDeriv f U` is
a.e. strongly measurable on `U`. -/
theorem aestronglyMeasurable_approxDeriv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L) :
    AEStronglyMeasurable (approxDeriv f U) (volume.restrict U) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : approxDeriv f U = fun _ ↦ approxDeriv f U 0 := by
      ext x; rw [Subsingleton.elim x (0 : EuclideanSpace ℝ (Fin 0))]
    rw [hconst]; exact aestronglyMeasurable_const
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨D, hD_dense⟩ := TopologicalSpace.exists_dense_seq (E →L[ℝ] F)
  let g := hf_meas.mk f
  let r : ℕ → ℝ := fun j ↦ 1 / (j + 1 : ℝ)
  let c₀ : ℝ≥0∞ := (4⁻¹ : ℝ≥0∞) ^ Module.finrank ℝ E / 2
  have hc₀_le : c₀ ≤ 1 :=
    (ENNReal.div_le_div_right (pow_le_one₀ (by positivity) (by norm_num)) 2).trans
      ENNReal.half_le_self
  have hc₀_pos : (0 : ℝ≥0∞) < c₀ := ENNReal.div_pos (pow_ne_zero _ (by norm_num)) (by norm_num)
  have hc₁_lt : 1 - c₀ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc₀_pos.ne'
  let thresh : ℕ → ℝ≥0∞ := fun j ↦ (1 - c₀) * volume (ball (0 : E) (r j))
  let Aset : ℕ → (E →L[ℝ] F) → Set (E × E) := fun k A ↦
    {p : E × E | p.2 ∈ U ∧ ‖g p.2 - g p.1 - A (p.2 - p.1)‖ ≤ (1 / (k + 1 : ℝ)) * ‖p.2 - p.1‖}
  have hA_meas : ∀ k A, MeasurableSet (Aset k A) := fun k A ↦ by
    have hsub : StronglyMeasurable fun p : E × E ↦ g p.2 - g p.1 - A (p.2 - p.1) :=
      ((hf_meas.stronglyMeasurable_mk.comp_measurable measurable_snd).sub
        (hf_meas.stronglyMeasurable_mk.comp_measurable measurable_fst)).sub
        (A.continuous.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
    exact (hU.measurableSet.preimage measurable_snd).inter (measurableSet_le hsub.norm.measurable
      (measurable_const.mul (continuous_norm.comp (continuous_snd.sub continuous_fst)).measurable))
  let Bset : ℕ → Set (E × E) := fun j ↦ {p : E × E | dist p.2 p.1 < r j}
  let S : ℕ → ℕ → Set E := fun k p ↦
    {x : E | ∀ j ≥ p.unpair.2, thresh j < volume {y : E | (x, y) ∈ Aset k (D p.unpair.1) ∩ Bset j}}
  have hS_meas : ∀ k p, MeasurableSet (S k p) := fun k p ↦ by
    have hBm : ∀ j, MeasurableSet (Bset j) := fun j ↦
      measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const
    rw [show S k p = ⋂ j ≥ p.unpair.2,
        {x : E | thresh j < volume (Prod.mk x ⁻¹' (Aset k (D p.unpair.1) ∩ Bset j))} by
      ext x; simp only [S, mem_ofPred_eq, mem_iInter]; rfl]
    exact .iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt measurable_const
      (measurable_measure_prodMk_left ((hA_meas k (D p.unpair.1)).inter (hBm j)))
  let piece : ℕ → ℕ → Set E := fun k p ↦ S k p \ ⋃ q ∈ Finset.range p, S k q
  let Lseq : ℕ → E → (E →L[ℝ] F) := fun k x ↦
    if h : ∃ p, x ∈ S k p then D (Nat.find h).unpair.1 else 0
  have hLseq_meas : ∀ k, StronglyMeasurable (Lseq k) := fun k ↦ by
    refine Measurable.stronglyMeasurable fun s _ ↦ ?_
    have heq : Lseq k ⁻¹' s = (⋃ p ∈ {p : ℕ | D p.unpair.1 ∈ s}, piece k p) ∪
        (if (0 : E →L[ℝ] F) ∈ s then (⋃ p, S k p)ᶜ else ∅) := by
      ext x; by_cases hx : ∃ p, x ∈ S k p
      · have hp_mem : x ∈ piece k (Nat.find hx) := ⟨Nat.find_spec hx, fun h ↦ by
          obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 h
          exact Nat.find_min hx (Finset.mem_range.1 hq) hxq⟩
        have hp_uniq : ∀ p, x ∈ piece k p → p = Nat.find hx := fun p hp ↦
          le_antisymm (le_of_not_gt fun hgt ↦ hp.2 (mem_biUnion (Finset.mem_range.2 hgt)
            (Nat.find_spec hx))) (Nat.find_le hp.1)
        refine ⟨fun h ↦ Or.inl (mem_biUnion ?_ hp_mem), ?_⟩
        · simpa [Lseq, dite_eq_left hx] using h
        · rintro (h | h)
          · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 h
            simpa [Lseq, dite_eq_left hx, ← hp_uniq p hxp] using hp
          · split_ifs at h with h0
            · exact (h (mem_iUnion.2 ⟨Nat.find hx, Nat.find_spec hx⟩)).elim
            · exact h.elim
      · refine ⟨fun h ↦ Or.inr ?_, ?_⟩
        · have h0 : (0 : E →L[ℝ] F) ∈ s := by simpa [Lseq, dite_eq_right hx] using h
          rw [ite_eq_left h0]; exact fun hU' ↦ hx (mem_iUnion.1 hU')
        · rintro (h | h)
          · obtain ⟨p, _, hxp⟩ := mem_iUnion₂.1 h; exact (hx ⟨p, hxp.1⟩).elim
          · split_ifs at h with h0
            · simpa [Lseq, dite_eq_right hx] using h0
            · exact h.elim
    rw [heq]
    refine (MeasurableSet.biUnion (to_countable _) fun p _ ↦
      (hS_meas k p).diff (Finset.measurableSet_biUnion _ fun q _ ↦ hS_meas k q)).union ?_
    by_cases h0 : (0 : E →L[ℝ] F) ∈ s
    · rw [ite_eq_left h0]; exact (MeasurableSet.iUnion (hS_meas k)).compl
    · rw [ite_eq_right h0]; exact MeasurableSet.empty
  have hfg := hf_meas.ae_eq_mk
  have hfg_vol := measure_diff_ae_eq_zero hU.measurableSet hfg
  have hL_lim : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun k ↦ Lseq k x) atTop (𝓝 (approxDeriv f U x)) := by
    filter_upwards [hf, hfg] with x ⟨_, hL0⟩ hfx
    have hL : HasApproxDiffAtOn f U x (approxDeriv f U x) := hL0.hasApproxDiffAtOn_approxDeriv
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / 12 by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    let η : ℝ := 1 / (k + 1 : ℝ)
    have hη : 0 < η := by positivity
    obtain ⟨_, ⟨m, rfl⟩, hb_dist⟩ := Metric.mem_closure_iff.1
      (hD_dense.closure_eq ▸ mem_univ (approxDeriv f U x)) (η / 2) (half_pos hη)
    have hm : ‖approxDeriv f U x - D m‖ < η / 2 := by rwa [dist_eq_norm] at hb_dist
    have hm_eq : ∃ J, x ∈ S k (Nat.pair m J) := by
      let B := {y ∈ U | ‖f y - f x - approxDeriv f U x (y - x)‖ ≤ (η / 2) * ‖y - x‖}
      obtain ⟨δ, hδ0, hδ_spec⟩ :=
        measure_inter_ball_gt_of_mem_essentialInterior (hL (η / 2) (half_pos hη)) hc₁_lt
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hδ0
      refine ⟨J, fun j hj ↦ ?_⟩
      simp only [Nat.unpair_pair] at hj ⊢
      have hrj : 0 < r j := by dsimp [r]; positivity
      have hlt_ball : thresh j < volume (B ∩ ball x (r j)) := by
        calc thresh j = (1 - c₀) * volume (ball x (r j)) := by
              dsimp only [thresh]; rw [← Measure.addHaar_ball_center volume x (r j)]
          _ < volume (B ∩ ball x (r j)) := hδ_spec (r j) ⟨hrj,
              (one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)).trans_lt hJ⟩
      refine hlt_ball.trans_le ?_
      rw [← measure_sdiff_null hfg_vol (s := B ∩ ball x (r j))]
      refine measure_mono fun y ⟨⟨⟨hyU, hyB⟩, hyball⟩, hyfg⟩ ↦ ?_
      have hy_eq : f y = g y := by by_contra hne; exact hyfg ⟨hyU, hne⟩
      refine ⟨⟨hyU, ?_⟩, hyball⟩
      calc ‖g y - g x - D m (y - x)‖
          = ‖(f y - f x - approxDeriv f U x (y - x)) + (approxDeriv f U x - D m) (y - x)‖ := by
            rw [hy_eq, hfx, _root_.sub_apply]; congr 1; abel
        _ ≤ (η / 2) * ‖y - x‖ + ‖approxDeriv f U x - D m‖ * ‖y - x‖ :=
            (norm_add_le _ _).trans (add_le_add hyB ((approxDeriv f U x - D m).le_opNorm _))
        _ ≤ (η / 2) * ‖y - x‖ + (η / 2) * ‖y - x‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hm.le (norm_nonneg _))
        _ = η * ‖y - x‖ := by ring
    have hex : ∃ p, x ∈ S k p := ⟨Nat.pair m hm_eq.choose, hm_eq.choose_spec⟩
    let p := Nat.find hex
    rw [show Lseq k x = D p.unpair.1 by dsimp [Lseq]; rw [dite_eq_left hex], dist_eq_norm]
    let B_L := {y ∈ U | ‖f y - f x - approxDeriv f U x (y - x)‖ ≤ η * ‖y - x‖}
    obtain ⟨δ, hδ0, hδ_spec⟩ := measure_inter_ball_gt_of_mem_essentialInterior (hL η hη) hc₁_lt
    obtain ⟨J₁, hJ₁⟩ := exists_nat_one_div_lt hδ0
    let j := max p.unpair.2 J₁
    have hrj : 0 < r j := by dsimp [r]; positivity
    have hB_gt : (1 - c₀) * volume (ball x (r j)) < volume (B_L ∩ ball x (r j)) :=
      hδ_spec (r j) ⟨hrj, (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1)).trans_lt hJ₁⟩
    have hA_gt : (1 - c₀) * volume (ball x (r j)) < volume ({y ∈ U |
        ‖f y - f x - D p.unpair.1 (y - x)‖ ≤ η * ‖y - x‖} ∩ ball x (r j)) := by
      have h1 := Nat.find_spec hex j (le_max_left _ _)
      dsimp only [thresh] at h1; rw [← Measure.addHaar_ball_center volume x (r j)] at h1
      refine h1.trans_le ?_
      rw [← measure_sdiff_null hfg_vol (s := {y : E | (x, y) ∈ Aset k (D p.unpair.1) ∩ Bset j})]
      refine measure_mono fun y ⟨⟨⟨hyU, hyA⟩, hyB⟩, hyfg⟩ ↦ ?_
      have hy_eq : f y = g y := by by_contra hne; exact hyfg ⟨hyU, hne⟩
      exact ⟨⟨hyU, by rwa [hy_eq, hfx]⟩, hyB⟩
    let A_D := {y ∈ U | ‖f y - f x - D p.unpair.1 (y - x)‖ ≤ η * ‖y - x‖}
    have hA_meas' := nullMeasurableSet_approxDiffSet hU.measurableSet.nullMeasurableSet hf_meas
      x (D p.unpair.1) η
    have hB_meas' := nullMeasurableSet_approxDiffSet hU.measurableSet.nullMeasurableSet hf_meas
      x (approxDeriv f U x) η
    have hcompl_lt : volume (ball x (r j) \ (A_D ∩ B_L)) <
        (4⁻¹ : ℝ≥0∞) ^ Module.finrank ℝ E * volume (ball x (r j)) := by
      have hsum : c₀ * volume (ball x (r j)) + c₀ * volume (ball x (r j)) =
          (4⁻¹ : ℝ≥0∞) ^ Module.finrank ℝ E * volume (ball x (r j)) := by
        dsimp [c₀]; rw [← add_mul, ENNReal.add_halves]
      refine (measure_mono (fun y hy ↦ by
        simp only [Set.mem_sdiff, mem_inter_iff, mem_union, not_and] at hy ⊢; tauto)).trans_lt
          ((measure_union_le _ _).trans_lt (hsum ▸ ENNReal.add_lt_add
            (measure_ball_sdiff_lt_of_mul_lt hA_meas' hc₀_le hA_gt)
            (measure_ball_sdiff_lt_of_mul_lt hB_meas' hc₀_le hB_gt)))
    have hbound : ‖D p.unpair.1 - approxDeriv f U x‖ ≤ 12 * η := by
      refine (opNorm_le_of_measure_inter_ball_gt hrj (by positivity)
        (c := 2 * η) (fun y hy ↦ ?_) (measure_inter_ball_gt_of_sdiff_lt (hA_meas'.inter hB_meas')
          (pow_le_one₀ (by positivity) (by norm_num)) hcompl_lt)).trans_eq (by ring)
      calc ‖(D p.unpair.1 - approxDeriv f U x) (y - x)‖
          = ‖(f y - f x - approxDeriv f U x (y - x)) - (f y - f x - D p.unpair.1 (y - x))‖ := by
            rw [_root_.sub_apply]; congr 1; abel
        _ ≤ ‖f y - f x - approxDeriv f U x (y - x)‖ + ‖f y - f x - D p.unpair.1 (y - x)‖ :=
            norm_sub_le _ _
        _ ≤ (2 * η) * ‖y - x‖ := by linarith [hy.1.2.2, hy.1.1.2]
    have hK_le : η ≤ 1 / (K + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
    linarith
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hLseq_meas k).aestronglyMeasurable) hL_lim

/-- On a finite-measure open set `U ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), an a.e. approximately
differentiable map admits a compact `K ⊆ U` with `volume (U \ K) < η` on which `f` and
`approxDeriv f U` are continuous and satisfy the uniform Whitney `C¹` jet condition. -/
theorem exists_isCompact_whitneyJet_of_ae_hasApproxDiffAtOn {n : ℕ} (hn : 0 < n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hU_fin : volume U < ⊤)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K ⊆ U, IsCompact K ∧ volume (U \ K) < η ∧ ContinuousOn f K ∧
      ContinuousOn (approxDeriv f U) K ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K,
        ‖x - y‖ < δ → ‖f y - f x - approxDeriv f U x (y - x)‖ ≤ ε * ‖y - x‖ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    simpa using congr_fun (congr_arg (⇑) h) ⟨0, hn⟩⟩⟩
  have hL_meas := aestronglyMeasurable_approxDeriv hU hf_meas hf
  let g := hf_meas.mk f; let Lmk := hL_meas.mk (approxDeriv f U)
  let r : ℕ → ℝ := fun j ↦ 1 / (j + 1 : ℝ)
  let A_of : ℕ → E → Set E := fun k w ↦
    {z ∈ U | ‖g z - g w - Lmk w (z - w)‖ ≤ (1 / (k + 1 : ℝ)) * ‖z - w‖}
  let Φ : ℕ → ℕ → E → ℝ := fun k j x ↦
    (volume (A_of k x ∩ ball x (r j)) / volume (ball (0 : E) (r j))).toReal
  let Sset : ℕ → ℕ → Set (E × E) := fun k j ↦ {p : E × E | (p.2 ∈ U ∧
      ‖g p.2 - g p.1 - Lmk p.1 (p.2 - p.1)‖ ≤ (1 / (k + 1 : ℝ)) * ‖p.2 - p.1‖) ∧ dist p.2 p.1 < r j}
  have hS_meas : ∀ k j, MeasurableSet (Sset k j) := fun k j ↦ by
    have hL_eval : StronglyMeasurable fun p : E × E ↦ Lmk p.1 (p.2 - p.1) :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        ((hL_meas.stronglyMeasurable_mk.comp_measurable measurable_fst).prodMk
          (continuous_snd.sub continuous_fst).stronglyMeasurable)
    have hsub : StronglyMeasurable fun p : E × E ↦ g p.2 - g p.1 - Lmk p.1 (p.2 - p.1) :=
      ((hf_meas.stronglyMeasurable_mk.comp_measurable measurable_snd).sub
        (hf_meas.stronglyMeasurable_mk.comp_measurable measurable_fst)).sub hL_eval
    exact ((hU.measurableSet.preimage measurable_snd).inter (measurableSet_le hsub.norm.measurable
      (measurable_const.mul (continuous_norm.comp
        (continuous_snd.sub continuous_fst)).measurable))).inter
      (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const)
  have hA_of_meas : ∀ k w, MeasurableSet (A_of k w) := fun k w ↦ by
    have hsm : StronglyMeasurable fun z ↦ g z - g w - Lmk w (z - w) :=
      (hf_meas.stronglyMeasurable_mk.sub stronglyMeasurable_const).sub
        ((Lmk w).continuous.comp (continuous_id.sub continuous_const)).stronglyMeasurable
    exact hU.measurableSet.inter (measurableSet_le hsm.norm.measurable
      (measurable_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))
  have hΦ_meas : ∀ k j, StronglyMeasurable (Φ k j) := fun k j ↦ by
    have heq : Φ k j = fun x ↦
        (volume (Prod.mk x ⁻¹' Sset k j) / volume (ball (0 : E) (r j))).toReal := by
      ext x; dsimp only [Φ]
      rw [show A_of k x ∩ ball x (r j) = Prod.mk x ⁻¹' Sset k j by
        ext y; simp [A_of, Sset, dist_eq_norm]]
    rw [heq]
    exact (((measurable_measure_prodMk_left (hS_meas k j)).div_const
      _).ennreal_toReal).stronglyMeasurable
  have hfg := hf_meas.ae_eq_mk; have hLL := hL_meas.ae_eq_mk
  have hfg_vol := measure_diff_ae_eq_zero hU.measurableSet hfg
  have hLL_vol := measure_diff_ae_eq_zero hU.measurableSet hLL
  have hΦ_tend : ∀ k, ∀ᵐ x ∂volume, x ∈ U → Tendsto (fun j ↦ Φ k j x) atTop (𝓝 (1 : ℝ)) := by
    intro k
    have hae : ∀ᵐ x ∂volume, x ∈ U →
        (∃ L, HasApproxDiffAtOn f U x L) ∧ f x = g x ∧ approxDeriv f U x = Lmk x := by
      rw [← ae_restrict_iff' hU.measurableSet]; exact hf.and (hfg.and hLL)
    filter_upwards [hae] with x hx hxU
    obtain ⟨⟨_, hL0⟩, hfx, hLx⟩ := hx hxU
    let A := {y ∈ U | ‖f y - f x - approxDeriv f U x (y - x)‖ ≤ (1 / (k + 1 : ℝ)) * ‖y - x‖}
    have hdens := TauCeti.hasDensityAt_iff.1 (TauCeti.mem_essentialInterior.1
      (hL0.hasApproxDiffAtOn_approxDeriv (1 / (k + 1 : ℝ)) (by positivity)))
    have ht_ev := hdens.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun j ↦ show 0 < r j by dsimp [r]; positivity))
    have ht_toReal : Tendsto (fun j ↦ (volume (A ∩ closedBall x (r j)) /
        volume (closedBall x (r j))).toReal) atTop (𝓝 1) :=
      ENNReal.toReal_one ▸ (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht_ev
    refine ht_toReal.congr fun j ↦ ?_
    have hrj : 0 < r j := by dsimp [r]; positivity
    have hball_ae := volume.addHaar_closedBall_ae_eq_ball_of_ne_zero x (r j) hrj.ne'
    have hA_eq : volume (A ∩ closedBall x (r j)) = volume (A_of k x ∩ ball x (r j)) := by
      rw [measure_congr (EventuallyEqSet.rfl.inter hball_ae)]
      refine le_antisymm ?_ ?_
      · rw [← measure_sdiff_null hfg_vol (s := A ∩ ball x (r j))]
        refine measure_mono fun y ⟨⟨⟨hyU, hyA⟩, hyB⟩, hyfg⟩ ↦ ?_
        have hy_eq : f y = g y := by by_contra hne; exact hyfg ⟨hyU, hne⟩
        exact ⟨⟨hyU, by rwa [← hy_eq, ← hfx, ← hLx]⟩, hyB⟩
      · rw [← measure_sdiff_null hfg_vol (s := A_of k x ∩ ball x (r j))]
        refine measure_mono fun y ⟨⟨⟨hyU, hyA⟩, hyB⟩, hyfg⟩ ↦ ?_
        have hy_eq : f y = g y := by by_contra hne; exact hyfg ⟨hyU, hne⟩
        exact ⟨⟨hyU, by rwa [hy_eq, hfx, hLx]⟩, hyB⟩
    dsimp only [Φ]; rw [hA_eq, hball_ae.measure_eq, Measure.addHaar_ball_center]
  let δ₀ : ℝ≥0∞ := min 1 η / 4
  have hδ₀_pos : 0 < δ₀ := ENNReal.div_pos (lt_min one_pos hη).ne' (by norm_num)
  have hδ₀_ne_top : δ₀ ≠ ⊤ :=
    ENNReal.div_ne_top ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne (by norm_num)
  have hT_ex : ∀ k : ℕ, ∃ T ⊆ U, MeasurableSet T ∧ volume T ≤ δ₀ / 2 ^ (k + 1) ∧
      TendstoUniformlyOn (Φ k) 1 atTop (U \ T) := fun k ↦
    tendstoUniformlyOn_of_ae_tendsto (hΦ_meas k) stronglyMeasurable_const
      hU.measurableSet hU_fin.ne (hΦ_tend k) (ENNReal.div_pos hδ₀_pos.ne' (by norm_num))
  choose T hTU hTm hTvol hT_unif using hT_ex
  obtain ⟨F₁, hF₁U, hF₁_cl, hF₁_vol, hF₁_cont⟩ :=
    ((aestronglyMeasurable_indicator_iff hU.measurableSet).2
      hf_meas).exists_isClosed_measure_sdiff_lt_continuousOn
      hU.measurableSet.nullMeasurableSet hU_fin.ne hδ₀_pos.ne'
  obtain ⟨F₂, hF₂U, hF₂_cl, hF₂_vol, hF₂_cont⟩ :=
    ((aestronglyMeasurable_indicator_iff hU.measurableSet).2
      hL_meas).exists_isClosed_measure_sdiff_lt_continuousOn
      hU.measurableSet.nullMeasurableSet hU_fin.ne hδ₀_pos.ne'
  let N_null := toMeasurable volume ({x ∈ U | f x ≠ g x} ∪ {x ∈ U | approxDeriv f U x ≠ Lmk x})
  have hN_null_vol : volume N_null = 0 := by
    rw [measure_toMeasurable]; exact measure_union_null hfg_vol hLL_vol
  let S₀ := ((F₁ ∩ F₂) \ (⋃ k : ℕ, T k)) \ N_null
  have hS₀_meas : MeasurableSet S₀ :=
    ((hF₁_cl.measurableSet.inter hF₂_cl.measurableSet).diff (MeasurableSet.iUnion hTm)).diff
      (measurableSet_toMeasurable volume _)
  have hS₀_sub : S₀ ⊆ U := sdiff_subset.trans (sdiff_subset.trans (inter_subset_left.trans hF₁U))
  have hS₀_vol : volume (U \ S₀) < 3 * δ₀ := by
    have hsub : U \ S₀ ⊆ (U \ F₁) ∪ (U \ F₂) ∪ (⋃ k, T k) ∪ N_null := fun x hx ↦ by
      by_cases h1 : x ∈ F₁
      · by_cases h2 : x ∈ F₂
        · by_cases h3 : ∃ k, x ∈ T k
          · exact Or.inl (Or.inr (mem_iUnion.2 h3))
          · by_cases hN : x ∈ N_null
            · exact Or.inr hN
            · exact (hx.2 ⟨⟨⟨h1, h2⟩, fun hm ↦ h3 (mem_iUnion.1 hm)⟩, hN⟩).elim
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h2⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hx.1, h1⟩))
    have hT_sum : volume (⋃ k, T k) ≤ δ₀ := by
      have hgeo : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)) = 1 := by
        simp_rw [pow_succ']
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      calc volume (⋃ k, T k) ≤ ∑' k : ℕ, volume (T k) := measure_iUnion_le T
        _ ≤ ∑' k : ℕ, δ₀ * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := tsum_le_tsum fun k ↦
            (hTvol k).trans_eq (by rw [div_eq_mul_inv, ENNReal.inv_pow])
        _ = δ₀ := by rw [ENNReal.tsum_mul_left, hgeo, mul_one]
    have hsum_lt := (ENNReal.add_lt_add hF₁_vol hF₂_vol).trans_eq (two_mul δ₀).symm
    calc volume (U \ S₀) ≤ volume ((U \ F₁) ∪ (U \ F₂) ∪ (⋃ k, T k) ∪ N_null) := measure_mono hsub
      _ ≤ volume (U \ F₁) + volume (U \ F₂) + volume (⋃ k, T k) + volume N_null :=
          (measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _)) _)
      _ ≤ volume (U \ F₁) + volume (U \ F₂) + δ₀ := by
          rw [hN_null_vol, add_zero]; exact add_le_add_right hT_sum _
      _ < 3 * δ₀ := by
          calc volume (U \ F₁) + volume (U \ F₂) + δ₀ < 2 * δ₀ + δ₀ :=
              ENNReal.add_lt_add_right hδ₀_ne_top hsum_lt
            _ = 3 * δ₀ := by ring
  obtain ⟨K, hKS₀, hK_comp, hK_vol⟩ := hS₀_meas.exists_isCompact_sdiff_lt
    (ne_top_of_le_ne_top hU_fin.ne (measure_mono hS₀_sub)) hδ₀_pos.ne'
  have hKU : K ⊆ U := hKS₀.trans hS₀_sub
  have hK_eq : ∀ z ∈ K, f z = g z ∧ approxDeriv f U z = Lmk z := fun z hzK ↦ by
    have hz_not_u : z ∉ ({y ∈ U | f y ≠ g y} ∪ {y ∈ U | approxDeriv f U y ≠ Lmk y}) :=
      fun h ↦ (hKS₀ hzK).2 (subset_toMeasurable volume _ h)
    exact ⟨by_contra fun hne ↦ hz_not_u (Or.inl ⟨hKU hzK, hne⟩),
      by_contra fun hne ↦ hz_not_u (Or.inr ⟨hKU hzK, hne⟩)⟩
  have hUK_vol : volume (U \ K) < η := by
    have hsub : U \ K ⊆ (U \ S₀) ∪ (S₀ \ K) := fun x hx ↦ by
      by_cases hxS : x ∈ S₀ <;> simp_all [Set.mem_sdiff]
    calc volume (U \ K) ≤ volume (U \ S₀) + volume (S₀ \ K) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ < 3 * δ₀ + δ₀ := ENNReal.add_lt_add hS₀_vol hK_vol
      _ = min 1 η := by
          dsimp [δ₀]
          rw [show (3 : ℝ≥0∞) * (min 1 η / 4) + min 1 η / 4 = 4 * (min 1 η / 4) by ring,
            ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ η := min_le_right _ _
  have hf_cont : ContinuousOn f K :=
    (hF₁_cont.mono (hKS₀.trans (sdiff_subset.trans (sdiff_subset.trans inter_subset_left)))).congr
      fun x hx ↦ by rw [indicator_of_mem (hKU hx)]
  have hL_cont : ContinuousOn (approxDeriv f U) K :=
    (hF₂_cont.mono (hKS₀.trans (sdiff_subset.trans (sdiff_subset.trans inter_subset_right)))).congr
      fun x hx ↦ by rw [indicator_of_mem (hKU hx)]
  refine ⟨K, hKU, hK_comp, hUK_vol, hf_cont, hL_cont, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  have hratio_unif := (hT_unif k).mono fun x hx ↦
    ⟨hKU hx, fun hxT ↦ (hKS₀ hx).1.2 (mem_iUnion.2 ⟨k, hxT⟩)⟩
  have hpow2 : Tendsto (fun j : ℕ ↦ ((j + 2 : ℝ) / (j + 1 : ℝ)) ^ n) atTop (𝓝 1) := by
    have hbase : Tendsto (fun j : ℕ ↦ (j + 2 : ℝ) / (j + 1 : ℝ)) atTop (𝓝 1) := by
      rw [show (fun j : ℕ ↦ (j + 2 : ℝ) / (j + 1 : ℝ)) = fun j : ℕ ↦ 1 + (1 : ℝ) / (j + 1 : ℝ) by
        ext j; field_simp [show (j + 1 : ℝ) ≠ 0 by positivity]; ring]
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using hbase.pow n
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 hratio_unif) (2⁻¹ ^ (n + 3)) (by positivity))
  obtain ⟨J₂, hJ₂⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hpow2).2 2 (by norm_num))
  let J := max J₁ J₂
  obtain ⟨δL, hδL, hδL_spec⟩ := Metric.uniformContinuousOn_iff.1
    (hK_comp.uniformContinuousOn_of_continuous hL_cont) (ε / 3) (by positivity)
  refine ⟨min (1 / (J + 1 : ℝ)) δL, lt_min (by positivity) hδL, fun x hxK y hyK hxy ↦ ?_⟩
  by_cases hxy_eq : x = y
  · subst hxy_eq; simp
  have hrpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy_eq)
  have hr_lt_J : ‖x - y‖ < 1 / (J + 1 : ℝ) := hxy.trans_le (min_le_left _ _)
  have hLx_Ly : ‖approxDeriv f U x - approxDeriv f U y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδL_spec x hxK y hyK (hxy.trans_le (min_le_right _ _))
  have hex : ∃ m : ℕ, 1 / (m + 1 : ℝ) ≤ ‖x - y‖ :=
    (exists_nat_one_div_lt hrpos).imp fun _ hm ↦ hm.le
  let m := Nat.find hex
  have hm_le : 1 / (m + 1 : ℝ) ≤ ‖x - y‖ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := Nat.le_zero.1 (not_lt.1 h0)
    have hle1 : 1 / (J + 1 : ℝ) ≤ 1 :=
      div_le_self zero_le_one (by exact_mod_cast Nat.le_add_left 1 J)
    rw [hm0] at hm_le; norm_num at hm_le; linarith
  let j := m - 1
  have hjJ : J ≤ j := by
    by_contra hlt; push Not at hlt
    have : 1 / (J + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
    linarith
  have hj_le : r (j + 1) ≤ ‖x - y‖ := by
    dsimp [r, j]; rw [Nat.sub_add_cancel hm_pos]; exact hm_le
  have hj_lt : ‖x - y‖ < r j :=
    lt_of_not_ge fun hge ↦ Nat.find_min hex (Nat.sub_one_lt_of_lt hm_pos)
      (show 1 / (((m - 1 : ℕ) : ℝ) + 1) ≤ ‖x - y‖ from hge)
  have hrj_pos : 0 < r j := by dsimp [r]; positivity
  have hball_ratio : volume (ball (0 : E) (r j)) ≤ 2 * volume (ball x ‖x - y‖) := by
    rw [Measure.addHaar_ball volume (0 : E) hrj_pos.le,
      Measure.addHaar_ball volume x hrpos.le, finrank_euclideanSpace_fin]
    have hle_pow : (r j / ‖x - y‖) ^ n ≤ 2 := by
      have h1 : r j / ‖x - y‖ ≤ (j + 2 : ℝ) / (j + 1 : ℝ) := by
        dsimp [r]; rw [div_le_iff₀ hrpos]
        have h1' : 1 ≤ (j + 2 : ℝ) * ‖x - y‖ := by
          have h2 : 1 / (j + 2 : ℝ) ≤ ‖x - y‖ := by
            dsimp [r] at hj_le; push_cast at hj_le; norm_num [add_assoc] at hj_le
            rw [one_div]; exact hj_le
          rwa [div_le_iff₀ (by positivity), mul_comm] at h2
        calc 1 / (j + 1 : ℝ) ≤ ((j + 2 : ℝ) * ‖x - y‖) / (j + 1 : ℝ) :=
              div_le_div_of_nonneg_right h1' (by positivity)
          _ = (j + 2 : ℝ) / (j + 1 : ℝ) * ‖x - y‖ := by ring
      exact (pow_le_pow_left₀ (div_nonneg hrj_pos.le hrpos.le) h1 n).trans
        (hJ₂ j (hjJ.trans' (le_max_right _ _))).le
    have hofReal : ENNReal.ofReal ((r j) ^ n) ≤ 2 * ENNReal.ofReal (‖x - y‖ ^ n) := by
      calc ENNReal.ofReal (r j ^ n) ≤ ENNReal.ofReal (2 * ‖x - y‖ ^ n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_pow, div_le_iff₀ (pow_pos hrpos n)] at hle_pow; exact hle_pow
        _ = 2 * ENNReal.ofReal (‖x - y‖ ^ n) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    calc ENNReal.ofReal (r j ^ n) * volume (ball (0 : E) 1)
        ≤ (2 * ENNReal.ofReal (‖x - y‖ ^ n)) * volume (ball (0 : E) 1) := by gcongr
      _ = 2 * (ENNReal.ofReal (‖x - y‖ ^ n) * volume (ball (0 : E) 1)) := by ring
  have hcompl_bound : ∀ z ∈ K,
      volume (ball z ‖x - y‖ \ A_of k z) < (2⁻¹ : ℝ≥0∞) ^ (n + 2) * volume (ball x ‖x - y‖) := by
    intro z hzK
    have hgt : 1 - (2⁻¹ : ℝ) ^ (n + 3) < Φ k j z := by
      have hdist := hJ₁ j (hjJ.trans' (le_max_left _ _)) z hzK
      rw [Pi.one_apply, Real.dist_eq, abs_lt] at hdist; linarith [hdist.1]
    have hratio_ne_top : volume (A_of k z ∩ ball z (r j)) / volume (ball (0 : E) (r j)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← Measure.addHaar_ball_center volume z (r j)]
      exact (ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans
        ENNReal.div_self_le_one
    have henn_lt : 1 - (2⁻¹ : ℝ≥0∞) ^ (n + 3) <
        volume (A_of k z ∩ ball z (r j)) / volume (ball (0 : E) (r j)) := by
      have hreal_nonneg : 0 ≤ 1 - (2⁻¹ : ℝ) ^ (n + 3) := by
        have : (2⁻¹ : ℝ) ^ (n + 3) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num); linarith
      rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hreal_nonneg,
        ENNReal.ofReal_toReal hratio_ne_top] at hgt
      have h1 : 1 - (2⁻¹ : ℝ≥0∞) ^ (n + 3) = ENNReal.ofReal (1 - (2⁻¹ : ℝ) ^ (n + 3)) := by
        rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_ofNat]
      exact h1 ▸ hgt
    have hmul_lt : (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 3)) * volume (ball z (r j)) <
        volume (A_of k z ∩ ball z (r j)) := by
      rw [Measure.addHaar_ball_center volume z (r j)]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl (measure_ball_pos volume 0 hrj_pos).ne')
        (Or.inl measure_ball_lt_top.ne)).1 henn_lt
    calc volume (ball z ‖x - y‖ \ A_of k z)
        ≤ volume (ball z (r j) \ A_of k z) :=
          measure_mono (sdiff_subset_sdiff_left (ball_subset_ball hj_lt.le))
      _ < (2⁻¹ : ℝ≥0∞) ^ (n + 3) * volume (ball z (r j)) :=
          measure_ball_sdiff_lt_of_mul_lt (hA_of_meas k z).nullMeasurableSet
            (pow_le_one₀ (by positivity) (by norm_num)) hmul_lt
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 3) * (2 * volume (ball x ‖x - y‖)) := by
          rw [Measure.addHaar_ball_center volume z (r j)]; gcongr
      _ = (2⁻¹ : ℝ≥0∞) ^ (n + 2) * volume (ball x ‖x - y‖) := by
          rw [pow_succ, mul_assoc, ← mul_assoc (2⁻¹ : ℝ≥0∞) 2, ENNReal.inv_mul_cancel
            (by norm_num) (by norm_num), one_mul]
  let m' : E := (1 / 2 : ℝ) • (x + y)
  let B_mid : Set E := ball m' (‖x - y‖ / 2)
  have hBm_x : B_mid ⊆ ball x ‖x - y‖ := fun z hz ↦ by
    rw [mem_ball_iff_norm] at hz ⊢
    have hmx : ‖m' - x‖ = ‖x - y‖ / 2 := by
      rw [show m' - x = (1 / 2 : ℝ) • (y - x) by dsimp [m']; module,
        norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]; ring
    calc ‖z - x‖ ≤ ‖z - m'‖ + ‖m' - x‖ := by
          simpa [sub_eq_add_neg, add_assoc] using norm_add_le (z - m') (m' - x)
      _ < ‖x - y‖ := by linarith
  have hBm_y : B_mid ⊆ ball y ‖x - y‖ := fun z hz ↦ by
    rw [mem_ball_iff_norm] at hz ⊢
    have hmy : ‖m' - y‖ = ‖x - y‖ / 2 := by
      rw [show m' - y = (1 / 2 : ℝ) • (x - y) by dsimp [m']; module,
        norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    calc ‖z - y‖ ≤ ‖z - m'‖ + ‖m' - y‖ := by
          simpa [sub_eq_add_neg, add_assoc] using norm_add_le (z - m') (m' - y)
      _ < ‖x - y‖ := by linarith
  have hBm_vol : volume B_mid = (2⁻¹ : ℝ≥0∞) ^ n * volume (ball x ‖x - y‖) := by
    dsimp [B_mid]
    rw [Measure.addHaar_ball volume m' (by positivity : 0 ≤ ‖x - y‖ / 2),
      Measure.addHaar_ball volume x hrpos.le, finrank_euclideanSpace_fin, div_eq_inv_mul, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (by positivity) _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
    ring
  have hBm_nonempty : (B_mid ∩ (A_of k x ∩ A_of k y)).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have hsub : B_mid ⊆ (ball x ‖x - y‖ \ A_of k x) ∪ (ball y ‖x - y‖ \ A_of k y) := fun z hz ↦ by
      by_cases hzx : z ∈ A_of k x
      · exact Or.inr ⟨hBm_y hz, fun hzy ↦ (hempty ▸ ⟨hz, hzx, hzy⟩ : z ∈ (∅ : Set E))⟩
      · exact Or.inl ⟨hBm_x hz, hzx⟩
    have hle : volume B_mid ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) * volume (ball x ‖x - y‖) := by
      have hlt := (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_add (hcompl_bound x hxK) (hcompl_bound y hyK)))
      refine hlt.le.trans_eq ?_
      rw [← two_mul, ← mul_assoc, pow_succ', ← mul_assoc (2 : ℝ≥0∞) 2⁻¹,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hBm_vol] at hle
    have hpow_le : (2⁻¹ : ℝ≥0∞) ^ n ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume x hrpos).ne'
        measure_ball_lt_top.ne).1 hle
    have hstrict : (2⁻¹ : ℝ≥0∞) ^ (n + 1) < (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_lt_ofReal_iff (pow_pos (by positivity) n)]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self n)
    exact hstrict.not_ge hpow_le
  obtain ⟨z, hzB, hzx, hzy⟩ := hBm_nonempty
  have hzx_norm : ‖z - x‖ < ‖x - y‖ := mem_ball_iff_norm.1 (hBm_x hzB)
  have hzy_norm : ‖z - y‖ < ‖x - y‖ := mem_ball_iff_norm.1 (hBm_y hzB)
  obtain ⟨hfx, hLx⟩ := hK_eq x hxK; obtain ⟨hfy, hLy⟩ := hK_eq y hyK
  have h1 : ‖g z - f x - approxDeriv f U x (z - x)‖ ≤ (1 / (k + 1 : ℝ)) * ‖z - x‖ := by
    simpa only [← hfx, ← hLx] using hzx.2
  have h2 : ‖g z - f y - approxDeriv f U y (z - y)‖ ≤ (1 / (k + 1 : ℝ)) * ‖z - y‖ := by
    simpa only [← hfy, ← hLy] using hzy.2
  have hid : f y - f x - approxDeriv f U x (y - x) =
      (g z - f x - approxDeriv f U x (z - x)) - (g z - f y - approxDeriv f U y (z - y)) +
        (approxDeriv f U x - approxDeriv f U y) (z - y) := by
    rw [_root_.sub_apply]; simp only [map_sub]; abel
  calc ‖f y - f x - approxDeriv f U x (y - x)‖
      ≤ ‖g z - f x - approxDeriv f U x (z - x)‖ + ‖g z - f y - approxDeriv f U y (z - y)‖ +
          ‖(approxDeriv f U x - approxDeriv f U y) (z - y)‖ := by
        rw [hid]; exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (1 / (k + 1 : ℝ)) * ‖z - x‖ + (1 / (k + 1 : ℝ)) * ‖z - y‖ +
          ‖approxDeriv f U x - approxDeriv f U y‖ * ‖z - y‖ :=
        add_le_add (add_le_add h1 h2) ((approxDeriv f U x - approxDeriv f U y).le_opNorm _)
    _ ≤ (ε / 3) * ‖x - y‖ + (ε / 3) * ‖x - y‖ + (ε / 3) * ‖x - y‖ :=
        add_le_add (add_le_add (mul_le_mul hk.le hzx_norm.le (norm_nonneg _) (by positivity))
          (mul_le_mul hk.le hzy_norm.le (norm_nonneg _) (by positivity)))
          (mul_le_mul hLx_Ly.le hzy_norm.le (norm_nonneg _) (by positivity))
    _ = ε * ‖y - x‖ := by rw [norm_sub_rev]; ring

end WhitneyApproximation

end MeasureTheory
