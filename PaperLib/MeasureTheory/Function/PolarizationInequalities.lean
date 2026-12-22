/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.Polarization

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Hardy–Littlewood Inequalities and Rigidity for Polarization and Schwarz Rearrangement

Two-point polarization (`MeasureTheory.polarizeLeft`, `MeasureTheory.polarizeRight`,
`MeasureTheory.polarizeZero`) and the real-valued Schwarz symmetric decreasing rearrangement
(`MeasureTheory.realSchwarzRearr`) increase inner products of nonnegative functions on `ℝ`. Under
product integrability of the rearranged pair, equality holds if and only if the strict
order-inversion locus has measure zero on `MeasureTheory.polarHalfLine b` or in `ℝ × ℝ`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `MeasureTheory.polarHalfLine`: open half-line determined by an axis `b : ℝ` containing `0` when
  `b ≠ 0` (`∅` at `b = 0`).
* `MeasureTheory.polarizeDisagreementLeft`, `MeasureTheory.polarizeDisagreementRight`,
  `MeasureTheory.polarizeDisagreementZero`: half-line strict reflection-inversion sets across `b`.
* `MeasureTheory.schwarzDisagreementSet`: planar strict order-inversion locus in `ℝ × ℝ`.

## Main results

* `MeasureTheory.lintegral_mul_le_polarizeLeft`, `MeasureTheory.lintegral_mul_le_polarizeRight`,
  `MeasureTheory.lintegral_mul_le_polarizeZero`: `ℝ≥0∞` two-point Hardy–Littlewood inequalities.
* `MeasureTheory.Integrable.mul_of_polarizeZero_mul`,
  `MeasureTheory.Integrable.polarizeZero_mul_of_bdd`,
  `MeasureTheory.Integrable.mul_polarizeZero_of_bdd`: product integrability transfer for
  `polarizeZero`.
* `MeasureTheory.integral_mul_le_polarizeZero`, `MeasureTheory.integral_mul_eq_polarizeZero_iff`:
  real Bochner Hardy–Littlewood inequality and equality characterization for `polarizeZero`.
* `MeasureTheory.Integrable.mul_of_realSchwarzRearr_mul`,
  `MeasureTheory.Integrable.realSchwarzRearr_mul_of_bdd`,
  `MeasureTheory.integral_mul_le_realSchwarzRearr`,
  `MeasureTheory.integral_mul_eq_realSchwarzRearr_iff`: real Bochner Hardy–Littlewood inequality
  and planar null-inversion rigidity for `realSchwarzRearr`.
* `MeasureTheory.exists_polarizeZero_mul_lt`,
  `MeasureTheory.exists_polarizeZero_mul_not_integrable_disagreement_pos`,
  `MeasureTheory.exists_realSchwarzRearr_mul_not_integrable_disagreement_pos`: strict-inequality
  and singular `L¹` sharpness counterexamples showing that product integrability cannot be omitted.

## References

* A. Baernstein, *Symmetrization in Analysis*, Cambridge University Press, 2019, Chapter 2,
  Theorems 2.9 and 2.15, `doi:10.1017/9781139020244`.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, American
  Mathematical Society, Providence, RI, 2001, Chapter 3, `doi:10.1090/gsm/014`,
  `ISBN 0-8218-2783-9`.
* Christos Papadimitriou, *Integral means of solutions of the one-dimensional Poisson equation
  with Robin boundary conditions*, arXiv:2312.12535 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- Open half-line determined by `b : ℝ` containing `0` whenever `b ≠ 0` (`∅` at `b = 0`). -/
def polarHalfLine (b : ℝ) : Set ℝ :=
  if 0 < b then Iio b else if b < 0 then Ioi b else ∅

/-- Definitional unfolding of `polarHalfLine`. -/
theorem polarHalfLine_def (b : ℝ) :
    polarHalfLine b = if 0 < b then Iio b else if b < 0 then Ioi b else ∅ := by rfl

/-- For `0 < b`, `polarHalfLine b` is the left half-line `(-∞, b)`. -/
@[simp, grind =]
theorem polarHalfLine_of_pos {b : ℝ} (hb : 0 < b) : polarHalfLine b = Iio b := by
  simp [polarHalfLine_def, hb]

/-- For `b < 0`, `polarHalfLine b` is the right half-line `(b, ∞)`. -/
@[simp, grind =]
theorem polarHalfLine_of_neg {b : ℝ} (hb : b < 0) : polarHalfLine b = Ioi b := by
  simp [polarHalfLine_def, hb, hb.not_gt]

/-- At the degenerate axis `b = 0`, `polarHalfLine 0` is empty. -/
@[simp, grind =]
theorem polarHalfLine_zero : polarHalfLine 0 = ∅ := by
  simp [polarHalfLine_def]

/-- For every nonzero axis `b ≠ 0`, the origin belongs to `polarHalfLine b`. -/
theorem zero_mem_polarHalfLine {b : ℝ} (hb : b ≠ 0) : (0 : ℝ) ∈ polarHalfLine b := by
  rcases hb.lt_or_gt with h | h <;> simp [h]

/-- `polarHalfLine b` is an open subset of `ℝ` for every `b : ℝ`. -/
theorem isOpen_polarHalfLine (b : ℝ) : IsOpen (polarHalfLine b) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simpa [hb] using isOpen_Ioi
  · simp
  · simpa [hb] using isOpen_Iio

/-- `polarHalfLine b` is Borel measurable for every `b : ℝ`. -/
@[measurability]
theorem measurableSet_polarHalfLine (b : ℝ) : MeasurableSet (polarHalfLine b) :=
  (isOpen_polarHalfLine b).measurableSet

/-- Left half-line reflection-inversion set across `b : ℝ`. -/
def polarizeDisagreementLeft {α β : Type*} [LT α] [LT β] (b : ℝ) (f : ℝ → α) (g : ℝ → β) :
    Set ℝ :=
  {y ∈ Iio b | (f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
    (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))}

/-- Definitional unfolding of `polarizeDisagreementLeft`. -/
theorem polarizeDisagreementLeft_def {α β : Type*} [LT α] [LT β] (b : ℝ) (f : ℝ → α) (g : ℝ → β) :
    polarizeDisagreementLeft b f g = {y ∈ Iio b |
      (f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
        (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))} := by rfl

/-- Membership characterization for `polarizeDisagreementLeft`. -/
@[simp, grind =]
theorem mem_polarizeDisagreementLeft_iff {α β : Type*} [LT α] [LT β] {b y : ℝ}
    {f : ℝ → α} {g : ℝ → β} :
    y ∈ polarizeDisagreementLeft b f g ↔ y < b ∧
      ((f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
        (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))) := Iff.rfl

/-- Right half-line reflection-inversion set across `b : ℝ`. -/
def polarizeDisagreementRight {α β : Type*} [LT α] [LT β] (b : ℝ) (f : ℝ → α) (g : ℝ → β) :
    Set ℝ :=
  {y ∈ Ioi b | (f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
    (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))}

/-- Definitional unfolding of `polarizeDisagreementRight`. -/
theorem polarizeDisagreementRight_def {α β : Type*} [LT α] [LT β] (b : ℝ) (f : ℝ → α)
    (g : ℝ → β) :
    polarizeDisagreementRight b f g = {y ∈ Ioi b |
      (f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
        (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))} := by rfl

/-- Membership characterization for `polarizeDisagreementRight`. -/
@[simp, grind =]
theorem mem_polarizeDisagreementRight_iff {α β : Type*} [LT α] [LT β] {b y : ℝ}
    {f : ℝ → α} {g : ℝ → β} :
    y ∈ polarizeDisagreementRight b f g ↔ b < y ∧
      ((f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
        (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))) := Iff.rfl

/-- Origin-directed reflection-inversion set across `b : ℝ` on `polarHalfLine b`. -/
def polarizeDisagreementZero {α β : Type*} [LT α] [LT β] (b : ℝ) (f : ℝ → α) (g : ℝ → β) :
    Set ℝ :=
  {y ∈ polarHalfLine b | (f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
    (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))}

/-- Definitional unfolding of `polarizeDisagreementZero`. -/
theorem polarizeDisagreementZero_def {α β : Type*} [LT α] [LT β] (b : ℝ) (f : ℝ → α) (g : ℝ → β) :
    polarizeDisagreementZero b f g = {y ∈ polarHalfLine b |
      (f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
        (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))} := by rfl

/-- Membership characterization for `polarizeDisagreementZero`. -/
@[simp, grind =]
theorem mem_polarizeDisagreementZero_iff {α β : Type*} [LT α] [LT β] {b y : ℝ}
    {f : ℝ → α} {g : ℝ → β} :
    y ∈ polarizeDisagreementZero b f g ↔ y ∈ polarHalfLine b ∧
      ((f y < f (reflectAt b y) ∧ g (reflectAt b y) < g y) ∨
        (f (reflectAt b y) < f y ∧ g y < g (reflectAt b y))) := Iff.rfl

/-- For `0 < b`, `polarizeDisagreementZero` coincides with `polarizeDisagreementLeft`. -/
@[simp, grind =]
theorem polarizeDisagreementZero_of_pos {α β : Type*} [LT α] [LT β] {b : ℝ}
    (hb : 0 < b) (f : ℝ → α) (g : ℝ → β) :
    polarizeDisagreementZero b f g = polarizeDisagreementLeft b f g := by
  ext y
  simp [hb]

/-- For `b < 0`, `polarizeDisagreementZero` coincides with `polarizeDisagreementRight`. -/
@[simp, grind =]
theorem polarizeDisagreementZero_of_neg {α β : Type*} [LT α] [LT β] {b : ℝ}
    (hb : b < 0) (f : ℝ → α) (g : ℝ → β) :
    polarizeDisagreementZero b f g = polarizeDisagreementRight b f g := by
  ext y
  simp [hb]

/-- At the degenerate axis `b = 0`, `polarizeDisagreementZero` is empty. -/
@[simp, grind =]
theorem polarizeDisagreementZero_zero {α β : Type*} [LT α] [LT β] (f : ℝ → α) (g : ℝ → β) :
    polarizeDisagreementZero 0 f g = ∅ := by
  ext y
  simp

/-- Symmetry of `polarizeDisagreementZero` upon exchanging `f` and `g`. -/
theorem polarizeDisagreementZero_comm {α β : Type*} [LT α] [LT β] (b : ℝ) (f : ℝ → α)
    (g : ℝ → β) : polarizeDisagreementZero b f g = polarizeDisagreementZero b g f := by
  ext y
  simp only [mem_polarizeDisagreementZero_iff]
  tauto

private lemma ennreal_cross_le {u₁ u₂ v₁ v₂ : ℝ≥0∞} (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) :
    u₁ * v₁ + u₂ * v₂ ≤ u₂ * v₁ + u₁ * v₂ := by
  obtain ⟨a, rfl⟩ := exists_add_of_le hu
  obtain ⟨b, rfl⟩ := exists_add_of_le hv
  calc
    u₁ * (v₂ + b) + (u₁ + a) * v₂ = (u₁ * (v₂ + b) + a * v₂) + u₁ * v₂ := by
      simp only [mul_add, add_mul]
      ac_rfl
    _ ≤ (u₁ * (v₂ + b) + a * v₂ + a * b) + u₁ * v₂ := add_le_add le_self_add le_rfl
    _ = (u₁ + a) * (v₂ + b) + u₁ * v₂ := by
      simp only [mul_add, add_mul]
      ac_rfl

private lemma ennreal_two_point_rearr (u₁ u₂ v₁ v₂ : ℝ≥0∞) :
    u₁ * v₁ + u₂ * v₂ ≤ max u₁ u₂ * max v₁ v₂ + min u₁ u₂ * min v₁ v₂ := by
  rcases le_total u₁ u₂ with hu | hu <;> rcases le_total v₁ v₂ with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, min_eq_left hu, min_eq_left hv, add_comm]
  · rw [max_eq_right hu, max_eq_left hv, min_eq_left hu, min_eq_right hv]
    exact ennreal_cross_le hu hv
  · rw [max_eq_left hu, max_eq_right hv, min_eq_right hu, min_eq_left hv, add_comm (u₁ * v₁)]
    exact ennreal_cross_le hu hv
  · rw [max_eq_left hu, max_eq_left hv, min_eq_right hu, min_eq_right hv]

private lemma indicator_Ioi_eq_reflectAt {α : Type*} [Zero α] (b : ℝ) (q : ℝ → α) :
    (Ioi b).indicator q =
      fun y ↦ (Iio b).indicator (fun z ↦ q (reflectAt b z)) (reflectAt b y) := by
  ext y
  by_cases hy : b < y
  · simp [hy, reflectAt_lt_self_iff.2 hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem (fun hr ↦ hy (reflectAt_lt_self_iff.1 hr))]

private lemma lintegral_eq_setLIntegral_Iio_add_reflectAt (b : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h volume) : (∫⁻ y, h y) = ∫⁻ y in Iio b, (h y + h (reflectAt b y)) := by
  have hrev : (∫⁻ y in Ioi b, h y) = ∫⁻ y in Iio b, h (reflectAt b y) := by
    rw [← lintegral_indicator measurableSet_Ioi, indicator_Ioi_eq_reflectAt b h,
      (measurePreserving_reflectAt b).lintegral_comp_emb (measurableEmbedding_reflectAt b),
      lintegral_indicator measurableSet_Iio]
  rw [← lintegral_add_compl h measurableSet_Iio, compl_Iio,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, hrev, lintegral_add_left' hh.restrict]

/-- **Two-point Hardy–Littlewood inequality for `polarizeLeft`** in `ℝ≥0∞`. -/
theorem lintegral_mul_le_polarizeLeft (b : ℝ) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) :
    (∫⁻ y, f y * g y) ≤ ∫⁻ y, polarizeLeft b f y * polarizeLeft b g y := by
  rw [lintegral_eq_setLIntegral_Iio_add_reflectAt b (h := fun y ↦ f y * g y) (hf.mul hg),
    lintegral_eq_setLIntegral_Iio_add_reflectAt b
      (h := fun y ↦ polarizeLeft b f y * polarizeLeft b g y)
      ((AEMeasurable.polarizeLeft hf b).mul (AEMeasurable.polarizeLeft hg b))]
  refine setLIntegral_mono' measurableSet_Iio fun y hy ↦ ?_
  have hy' : b < reflectAt b y := self_lt_reflectAt_iff.2 hy
  rw [polarizeLeft_of_lt f hy, polarizeLeft_of_lt g hy, polarizeLeft_of_gt f hy',
    polarizeLeft_of_gt g hy', reflectAt_involutive, min_comm (f _), min_comm (g _)]
  exact ennreal_two_point_rearr _ _ _ _

/-- **Two-point Hardy–Littlewood inequality for `polarizeRight`** in `ℝ≥0∞`. -/
theorem lintegral_mul_le_polarizeRight (b : ℝ) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) :
    (∫⁻ y, f y * g y) ≤ ∫⁻ y, polarizeRight b f y * polarizeRight b g y := by
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  simp only [polarizeRight_eq_polarizeLeft_neg]
  rw [hneg.lintegral_comp_emb hemb
      (fun y ↦ polarizeLeft (-b) (fun z ↦ f (-z)) y * polarizeLeft (-b) (fun z ↦ g (-z)) y),
    ← hneg.lintegral_comp_emb hemb (fun y ↦ f y * g y)]
  exact lintegral_mul_le_polarizeLeft (-b)
    (hf.comp_quasiMeasurePreserving hneg.quasiMeasurePreserving)
    (hg.comp_quasiMeasurePreserving hneg.quasiMeasurePreserving)

/-- **Two-point Hardy–Littlewood inequality for `polarizeZero`** in `ℝ≥0∞`. -/
theorem lintegral_mul_le_polarizeZero (b : ℝ) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hg : AEMeasurable g volume) :
    (∫⁻ y, f y * g y) ≤ ∫⁻ y, polarizeZero b f y * polarizeZero b g y := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp only [polarizeZero_of_neg hb]
    exact lintegral_mul_le_polarizeRight b hf hg
  · simp
  · simp only [polarizeZero_of_pos hb]
    exact lintegral_mul_le_polarizeLeft b hf hg

/-- Product integrability transfers from `polarizeZero b f * polarizeZero b g` to `f * g`. -/
theorem Integrable.mul_of_polarizeZero_mul {b : ℝ} {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hfg : Integrable (fun y ↦
      MeasureTheory.polarizeZero b f y * MeasureTheory.polarizeZero b g y) volume) :
    Integrable (fun y ↦ f y * g y) volume := by
  refine ⟨hf.mul hg, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  have hL : (fun y ↦ ‖f y * g y‖ₑ) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (f y) * ENNReal.ofReal (g y) := by
    filter_upwards [hf_nn, hg_nn] with y hyf hyg
    rw [Real.eNorm_eq_ofReal (mul_nonneg hyf hyg), ENNReal.ofReal_mul hyf]
  refine (lintegral_congr_ae hL).trans_lt <| (lintegral_mul_le_polarizeZero b
    hf.aemeasurable.ennreal_ofReal hg.aemeasurable.ennreal_ofReal).trans_lt <|
    (lintegral_mono fun y ↦ ?_).trans_lt hfg.2
  rw [← ENNReal.ofReal_polarizeZero, ← ENNReal.ofReal_polarizeZero]
  by_cases hu : 0 ≤ MeasureTheory.polarizeZero b f y
  · rw [← ENNReal.ofReal_mul hu]
    exact Real.ofReal_le_eNorm _
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hu)]

/-- If `f ∈ L¹(ℝ)` and `‖g‖ ≤ M` a.e., `polarizeZero b f * polarizeZero b g` is integrable. -/
theorem Integrable.polarizeZero_mul_of_bdd (b : ℝ) {f g : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f volume) (hg : AEStronglyMeasurable g volume)
    (hg_bdd : ∀ᵐ y ∂volume, ‖g y‖ ≤ M) :
    Integrable (fun y ↦ MeasureTheory.polarizeZero b f y *
      MeasureTheory.polarizeZero b g y) volume := by
  have hpbdd : ∀ᵐ y ∂volume, ‖MeasureTheory.polarizeZero b g y‖ ≤ M := by
    filter_upwards [hg_bdd, (measurePreserving_reflectAt b).quasiMeasurePreserving.ae hg_bdd]
      with y hy hyr
    have h1 : ‖max (g y) (g (reflectAt b y))‖ ≤ M := by
      rcases max_choice (g y) (g (reflectAt b y)) with h | h <;> rwa [h]
    have h2 : ‖min (g y) (g (reflectAt b y))‖ ≤ M := by
      rcases min_choice (g y) (g (reflectAt b y)) with h | h <;> rwa [h]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [polarizeZero_of_neg hb, polarizeRight_def]
      split_ifs <;> assumption
    · simpa using hy
    · rw [polarizeZero_of_pos hb, polarizeLeft_def]
      split_ifs <;> assumption
  simpa only [mul_comm] using (hf.polarizeZero b).bdd_mul (hg.polarizeZero b) hpbdd

/-- Symmetric companion to `Integrable.polarizeZero_mul_of_bdd` with bounded factor first. -/
theorem Integrable.mul_polarizeZero_of_bdd (b : ℝ) {f g : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f volume) (hg : AEStronglyMeasurable g volume)
    (hg_bdd : ∀ᵐ y ∂volume, ‖g y‖ ≤ M) :
    Integrable (fun y ↦ MeasureTheory.polarizeZero b g y *
      MeasureTheory.polarizeZero b f y) volume := by
  simpa only [mul_comm] using Integrable.polarizeZero_mul_of_bdd b hf hg hg_bdd

private lemma two_point_diff_eq_max (u₁ u₂ v₁ v₂ : ℝ) :
    (max u₁ u₂ * max v₁ v₂ + min u₁ u₂ * min v₁ v₂) - (u₁ * v₁ + u₂ * v₂) =
      max 0 (-(u₁ - u₂) * (v₁ - v₂)) := by
  rcases le_total u₁ u₂ with hu | hu <;> rcases le_total v₁ v₂ with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, min_eq_left hu, min_eq_left hv,
      max_eq_left (by nlinarith)]
    ring
  · rw [max_eq_right hu, max_eq_left hv, min_eq_left hu, min_eq_right hv,
      max_eq_right (by nlinarith)]
    ring
  · rw [max_eq_left hu, max_eq_right hv, min_eq_right hu, min_eq_left hv,
      max_eq_right (by nlinarith)]
    ring
  · rw [max_eq_left hu, max_eq_left hv, min_eq_right hu, min_eq_right hv,
      max_eq_left (by nlinarith)]
    ring

private lemma max_zero_neg_sub_mul_ne_zero_iff (u₁ u₂ v₁ v₂ : ℝ) :
    max 0 (-(u₁ - u₂) * (v₁ - v₂)) ≠ 0 ↔ (u₁ < u₂ ∧ v₂ < v₁) ∨ (u₂ < u₁ ∧ v₁ < v₂) := by
  rw [ne_comm, ne_iff_lt_iff_le.2 (le_max_left 0 _), lt_max_iff]
  simp only [lt_irrefl, false_or, show -(u₁ - u₂) * (v₁ - v₂) = (u₂ - u₁) * (v₁ - v₂) by ring,
    mul_pos_iff, sub_pos, sub_neg]

private lemma integral_eq_setIntegral_polarHalfLine_add_reflectAt {b : ℝ} (hb : b ≠ 0)
    {h : ℝ → ℝ} (hh : Integrable h volume) :
    (∫ y, h y) = ∫ y in polarHalfLine b, (h y + h (reflectAt b y)) := by
  have hrev_Ioi : ∀ q : ℝ → ℝ, (∫ y in Ioi b, q y) = ∫ y in Iio b, q (reflectAt b y) := fun q ↦ by
    rw [← integral_indicator measurableSet_Ioi, indicator_Ioi_eq_reflectAt b q,
      (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b),
      integral_indicator measurableSet_Iio]
  have href : Integrable (fun y ↦ h (reflectAt b y)) volume :=
    ((measurePreserving_reflectAt b).integrable_comp_emb (measurableEmbedding_reflectAt b)).2 hh
  rcases hb.lt_or_gt with hbneg | hbpos
  · have hrev : (∫ y in Iio b, h y) = ∫ y in Ioi b, h (reflectAt b y) := by
      simpa only [reflectAt_involutive] using (hrev_Ioi (fun y ↦ h (reflectAt b y))).symm
    rw [polarHalfLine_of_neg hbneg, ← integral_add_compl measurableSet_Ioi hh, compl_Ioi,
      Measure.restrict_congr_set Iio_ae_eq_Iic.symm, hrev,
      integral_add hh.integrableOn href.integrableOn]
  · rw [polarHalfLine_of_pos hbpos, ← integral_add_compl measurableSet_Iio hh, compl_Iio,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, hrev_Ioi h,
      integral_add hh.integrableOn href.integrableOn]

private lemma polarizeZero_pair_diff_on_polarHalfLine {b y : ℝ} (hy : y ∈ polarHalfLine b)
    (f g : ℝ → ℝ) :
    (polarizeZero b f y * polarizeZero b g y - f y * g y) +
      (polarizeZero b f (reflectAt b y) * polarizeZero b g (reflectAt b y) -
        f (reflectAt b y) * g (reflectAt b y)) =
      max 0 (-(f y - f (reflectAt b y)) * (g y - g (reflectAt b y))) := by
  have hp : ∀ k : ℝ → ℝ, polarizeZero b k y = max (k y) (k (reflectAt b y)) ∧
      polarizeZero b k (reflectAt b y) = min (k y) (k (reflectAt b y)) := fun k ↦ by
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [polarHalfLine_of_neg hb, mem_Ioi] at hy
      simp [hb, hy, reflectAt_lt_self_iff.2 hy, min_comm]
    · simp at hy
    · rw [polarHalfLine_of_pos hb, mem_Iio] at hy
      simp [hb, hy, self_lt_reflectAt_iff.2 hy, min_comm]
  rw [(hp f).1, (hp f).2, (hp g).1, (hp g).2, ← two_point_diff_eq_max]
  ring

/-- **Real Bochner Hardy–Littlewood inequality for `polarizeZero`**. -/
theorem integral_mul_le_polarizeZero (b : ℝ) {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hfg : Integrable (fun y ↦ polarizeZero b f y * polarizeZero b g y) volume) :
    ∫ y, f y * g y ≤ ∫ y, polarizeZero b f y * polarizeZero b g y := by
  by_cases hb : b = 0
  · subst hb
    simp
  have hfg₀ := Integrable.mul_of_polarizeZero_mul hf_nn hg_nn hf hg hfg
  rw [← sub_nonneg, ← integral_sub hfg hfg₀,
    integral_eq_setIntegral_polarHalfLine_add_reflectAt hb
      (h := fun y ↦ polarizeZero b f y * polarizeZero b g y - f y * g y) (hfg.sub hfg₀)]
  refine setIntegral_nonneg (measurableSet_polarHalfLine b) fun y hy ↦ ?_
  rw [polarizeZero_pair_diff_on_polarHalfLine hy f g]
  exact le_max_left 0 _

/-- **Equality characterization for two-point polarization**. -/
theorem integral_mul_eq_polarizeZero_iff (b : ℝ) {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hfg : Integrable (fun y ↦ polarizeZero b f y * polarizeZero b g y) volume) :
    (∫ y, f y * g y = ∫ y, polarizeZero b f y * polarizeZero b g y) ↔
      volume (polarizeDisagreementZero b f g) = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp
  -- Step 1: Fold the integral difference onto `polarHalfLine b` with nonnegative integrand `D`.
  have hfg₀ := Integrable.mul_of_polarizeZero_mul hf_nn hg_nn hf hg hfg
  let d : ℝ → ℝ := fun y ↦ polarizeZero b f y * polarizeZero b g y - f y * g y
  let D : ℝ → ℝ := fun y ↦ d y + d (reflectAt b y)
  have hd : Integrable d volume := hfg.sub hfg₀
  have hD : Integrable D volume := hd.add
    (((measurePreserving_reflectAt b).integrable_comp_emb (measurableEmbedding_reflectAt b)).2 hd)
  have hD_nn : 0 ≤ᵐ[volume.restrict (polarHalfLine b)] D :=
    (ae_restrict_iff' (measurableSet_polarHalfLine b)).2 (Eventually.of_forall fun y hy ↦ by
      dsimp only [D, d]
      rw [polarizeZero_pair_diff_on_polarHalfLine hy f g]
      exact le_max_left 0 _)
  -- Step 2: Identify the nonvanishing locus of `D` on `polarHalfLine b` with the disagreement set.
  have hset : {y | ¬ (y ∈ polarHalfLine b → D y = 0)} = polarizeDisagreementZero b f g := by
    ext y
    simp only [mem_ofPred_eq, not_imp, mem_polarizeDisagreementZero_iff]
    refine ⟨fun ⟨hy, hne⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hdis⟩ ↦ ⟨hy, ?_⟩⟩
    · dsimp only [D, d] at hne
      rw [polarizeZero_pair_diff_on_polarHalfLine hy f g] at hne
      exact (max_zero_neg_sub_mul_ne_zero_iff _ _ _ _).1 hne
    · dsimp only [D, d]
      rw [polarizeZero_pair_diff_on_polarHalfLine hy f g]
      exact (max_zero_neg_sub_mul_ne_zero_iff _ _ _ _).2 hdis
  rw [eq_comm, ← sub_eq_zero, ← integral_sub hfg hfg₀,
    integral_eq_setIntegral_polarHalfLine_add_reflectAt hb (h := d) hd,
    setIntegral_eq_zero_iff_of_nonneg_ae hD_nn hD.integrableOn, Filter.EventuallyEq]
  simp only [Pi.zero_apply, ae_restrict_iff' (measurableSet_polarHalfLine b), ae_iff, hset]

/-- Planar strict-inversion locus of `f : ℝ → α` and `g : ℝ → β` in `ℝ × ℝ`. -/
def schwarzDisagreementSet {α β : Type*} [LT α] [LT β] (f : ℝ → α) (g : ℝ → β) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | f p.1 < f p.2 ∧ g p.2 < g p.1}

/-- Definitional unfolding of `schwarzDisagreementSet`. -/
theorem schwarzDisagreementSet_def {α β : Type*} [LT α] [LT β] (f : ℝ → α) (g : ℝ → β) :
    schwarzDisagreementSet f g = {p : ℝ × ℝ | f p.1 < f p.2 ∧ g p.2 < g p.1} := by rfl

/-- Membership characterization for `schwarzDisagreementSet`. -/
@[simp, grind =]
theorem mem_schwarzDisagreementSet_iff {α β : Type*} [LT α] [LT β] {p : ℝ × ℝ}
    {f : ℝ → α} {g : ℝ → β} :
    p ∈ schwarzDisagreementSet f g ↔ f p.1 < f p.2 ∧ g p.2 < g p.1 := Iff.rfl

private lemma ofReal_realSchwarzRearr_mul_ae {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    (fun y ↦ ENNReal.ofReal (realSchwarzRearr f y * realSchwarzRearr g y)) =ᵐ[volume]
      fun y ↦ TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) y *
        TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) y := by
  filter_upwards [ENNReal.ofReal_realSchwarzRearr_ae hf,
    ENNReal.ofReal_realSchwarzRearr_ae hg] with y hyf hyg
  rw [ENNReal.ofReal_mul (realSchwarzRearr_nonneg f y), hyf, hyg]

private lemma lintegral_ofReal_mul_le_realSchwarzRearr {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫⁻ y, ENNReal.ofReal (f y * g y)) ≤
      ∫⁻ y, ENNReal.ofReal (realSchwarzRearr f y * realSchwarzRearr g y) := by
  rw [lintegral_congr_ae (hf_nn.mono fun _ hyf ↦ ENNReal.ofReal_mul hyf),
    lintegral_congr_ae (ofReal_realSchwarzRearr_mul_ae hf hg)]
  exact TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul volume
    hf.aemeasurable.ennreal_ofReal hg.aemeasurable.ennreal_ofReal

/-- Product integrability transfers from `realSchwarzRearr f * realSchwarzRearr g` to `f * g`. -/
theorem Integrable.mul_of_realSchwarzRearr_mul {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume)
    (hfg : Integrable (fun y ↦ MeasureTheory.realSchwarzRearr f y *
      MeasureTheory.realSchwarzRearr g y) volume) :
    Integrable (fun y ↦ f y * g y) volume := by
  refine ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  have hL : (fun y ↦ ‖f y * g y‖ₑ) =ᵐ[volume] fun y ↦ ENNReal.ofReal (f y * g y) := by
    filter_upwards [hf_nn, hg_nn] with y hyf hyg
    exact Real.eNorm_eq_ofReal (mul_nonneg hyf hyg)
  exact (lintegral_congr_ae hL).trans_lt <|
    (lintegral_ofReal_mul_le_realSchwarzRearr hf_nn hf hg).trans_lt hfg.lintegral_lt_top

/-- If `f ∈ L¹(ℝ)` and `|g| ≤ M` a.e., `realSchwarzRearr f * realSchwarzRearr g` is integrable. -/
theorem Integrable.realSchwarzRearr_mul_of_bdd {f g : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f volume) (hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ M) :
    Integrable (fun y ↦ MeasureTheory.realSchwarzRearr f y *
      MeasureTheory.realSchwarzRearr g y) volume := by
  obtain ⟨y₀, hy₀⟩ := hg_bdd.exists
  have h_ess : essSup (fun y ↦ ENNReal.ofReal (g y)) volume ≤ ENNReal.ofReal M :=
    essSup_le_of_ae_le _
      (hg_bdd.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hy))
  have hpbdd : ∀ᵐ y ∂volume, ‖MeasureTheory.realSchwarzRearr g y‖ ≤ M :=
    Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (realSchwarzRearr_nonneg g y), realSchwarzRearr_def,
        ← ENNReal.toReal_ofReal ((abs_nonneg (g y₀)).trans hy₀)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((TauCeti.schwarzRearrangement_le_essSup volume _ y).trans h_ess)
  simpa only [mul_comm] using
    hf.realSchwarzRearr.bdd_mul (measurable_realSchwarzRearr g).aestronglyMeasurable hpbdd

/-- **Real Bochner Hardy–Littlewood inequality for `realSchwarzRearr`**. -/
theorem integral_mul_le_realSchwarzRearr {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume)
    (hfg : Integrable (fun y ↦ realSchwarzRearr f y * realSchwarzRearr g y) volume) :
    ∫ y, f y * g y ≤ ∫ y, realSchwarzRearr f y * realSchwarzRearr g y := by
  have hfg₀ := Integrable.mul_of_realSchwarzRearr_mul hf_nn hg_nn hf hg hfg
  rw [integral_eq_lintegral_of_nonneg_ae
      (hf_nn.mp (hg_nn.mono fun _ hyg hyf ↦ mul_nonneg hyf hyg)) hfg₀.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦
      mul_nonneg (realSchwarzRearr_nonneg f y) (realSchwarzRearr_nonneg g y))
      hfg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfg.lintegral_lt_top.ne
    (lintegral_ofReal_mul_le_realSchwarzRearr hf_nn hf hg)

private lemma ennreal_add_eq_left {a b : ℝ≥0∞} (ha : a ≠ ⊤) : a + b = a ↔ b = 0 := by
  simpa using ENNReal.add_right_inj ha (b := b) (c := 0)

private lemma measure_inter_eq_min_iff_sdiff_mul_eq_zero {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAfin : volume A ≠ ⊤) :
    volume (A ∩ B) = min (volume A) (volume B) ↔ volume (B \ A) * volume (A \ B) = 0 := by
  have hAB : volume (A ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
  rw [(measure_inter_add_sdiff A hB).symm, inter_comm A B, (measure_inter_add_sdiff B hA).symm,
    inter_comm B A, ← Monotone.map_min fun _ _ h ↦ add_le_add_right h _, eq_comm,
    ennreal_add_eq_left hAB, mul_eq_zero]
  rcases min_choice (volume (A \ B)) (volume (B \ A)) with hm | hm
  · rw [hm]
    exact ⟨Or.inr, fun h ↦
      h.elim (fun h0 ↦ le_bot_iff.1 ((hm ▸ min_le_right _ _).trans_eq h0)) id⟩
  · rw [hm]
    exact ⟨Or.inl, fun h ↦
      h.elim id (fun h0 ↦ le_bot_iff.1 ((hm ▸ min_le_left _ _).trans_eq h0))⟩

private lemma restrict_Ioi_zero_Ico {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (volume.restrict (Ioi (0 : ℝ))) (Ico a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ico]
  exact le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_Ico)
    (Real.volume_Ioo.symm.trans_le (measure_mono fun _ hz ↦ ⟨⟨hz.1.le, hz.2⟩, ha.trans_lt hz.1⟩))

private lemma lintegral_eq_iff_ae_eq_of_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {u v : Ω → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) (huv : ∀ ω, u ω ≤ v ω)
    (hfin : (∫⁻ ω, v ω ∂ν) ≠ ⊤) :
    (∫⁻ ω, u ω ∂ν = ∫⁻ ω, v ω ∂ν) ↔ ∀ᵐ ω ∂ν, u ω = v ω := by
  have hv_split : (∫⁻ ω, v ω ∂ν) = (∫⁻ ω, u ω ∂ν) + ∫⁻ ω, (v ω - u ω) ∂ν :=
    (lintegral_congr fun ω ↦ (add_tsub_cancel_of_le (huv ω)).symm).trans (lintegral_add_left hu _)
  rw [hv_split, eq_comm, ennreal_add_eq_left (ne_top_of_le_ne_top hfin (lintegral_mono huv)),
    lintegral_eq_zero_iff (f := fun ω ↦ v ω - u ω) (hv.sub hu)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hω ↦ by simp [hω]⟩
  filter_upwards [h, (ae_lt_top hv hfin).mono fun _ h ↦ h.ne] with ω hω _
  exact le_antisymm (huv ω) (tsub_eq_zero_iff_le.1 hω)

private lemma exists_measurable_nonneg_ae_eq {u : ℝ → ℝ} (hu_nn : 0 ≤ᵐ[volume] u)
    (hu : Integrable u volume) :
    ∃ u₀ : ℝ → ℝ, Measurable u₀ ∧ (∀ x, 0 ≤ u₀ x) ∧ u =ᵐ[volume] u₀ ∧ Integrable u₀ volume := by
  have heq : u =ᵐ[volume] fun x ↦ max 0 (hu.aemeasurable.mk u x) := by
    filter_upwards [hu_nn, hu.aemeasurable.ae_eq_mk] with x hnn hmk
    simp only [Pi.zero_apply] at hnn
    simp [← hmk, max_eq_right hnn]
  exact ⟨_, measurable_const.max hu.aemeasurable.measurable_mk, fun _ ↦ le_max_left 0 _,
    heq, hu.congr heq⟩

private lemma volume_schwarzDisagreementSet_congr_ae {f f₀ g g₀ : ℝ → ℝ}
    (hf : f =ᵐ[volume] f₀) (hg : g =ᵐ[volume] g₀) :
    (volume.prod volume) (schwarzDisagreementSet f g) =
      (volume.prod volume) (schwarzDisagreementSet f₀ g₀) := by
  refine measure_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hf,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hg,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hg] with p hfx hfy hgx hgy
  simp only [Function.comp_apply] at hfx hfy hgx hgy
  simp only [mem_schwarzDisagreementSet_iff, hfx, hfy, hgx, hgy]

private lemma measurable_volume_inter_superlevel {F G : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun q : ℝ × ℝ ↦
      volume ({x | ENNReal.ofReal q.2 < F x} ∩ {x | ENNReal.ofReal q.1 < G x})) := by
  let U : Set ((ℝ × ℝ) × ℝ) :=
    {w | ENNReal.ofReal w.1.2 < F w.2} ∩ {w | ENNReal.ofReal w.1.1 < G w.2}
  have hind : Measurable (fun q : ℝ × ℝ ↦ ∫⁻ x : ℝ, U.indicator 1 (q, x)) :=
    (measurable_one.indicator ((measurableSet_lt measurable_fst.snd.ennreal_ofReal
      (hF.comp measurable_snd)).inter (measurableSet_lt
      measurable_fst.fst.ennreal_ofReal (hG.comp measurable_snd)))).lintegral_prod_right'
  rwa [show (fun q : ℝ × ℝ ↦
      volume ({x | ENNReal.ofReal q.2 < F x} ∩ {x | ENNReal.ofReal q.1 < G x})) =
      fun q : ℝ × ℝ ↦ ∫⁻ x : ℝ, U.indicator 1 (q, x) from
    funext fun q ↦ (lintegral_indicator_one
      ((measurableSet_lt measurable_const hF).inter
        (measurableSet_lt measurable_const hG))).symm]

private lemma volume_superlevel_ne_top_of_integrable {f₀ : ℝ → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_int : Integrable f₀ volume) {t : ℝ} (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < ENNReal.ofReal (f₀ x)} ≠ ⊤ := fun htop ↦
  (((setLIntegral_const _ (ENNReal.ofReal t)).symm.trans_le <|
    (setLIntegral_mono' (measurableSet_lt measurable_const hf₀_meas.ennreal_ofReal)
      fun _ hx ↦ le_of_lt hx).trans (setLIntegral_le_lintegral _ _)).trans_lt
    ((lintegral_mono fun x ↦ Real.ofReal_le_eNorm (f₀ x)).trans_lt hf₀_int.2)).ne
    (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne'])

private lemma lintegral_ofReal_sub_mul_eq_zero_iff {f₀ g₀ : ℝ → ℝ}
    (hf₀_meas : Measurable f₀) (hg₀_meas : Measurable g₀) :
    (∫⁻ p, (ENNReal.ofReal (g₀ p.1 - g₀ p.2) * ENNReal.ofReal (f₀ p.2 - f₀ p.1))
      ∂(volume.prod volume)) = 0 ↔ (volume.prod volume) (schwarzDisagreementSet f₀ g₀) = 0 := by
  have hmeas_rhs : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (g₀ p.1 - g₀ p.2) * ENNReal.ofReal (f₀ p.2 - f₀ p.1)) :=
    ((hg₀_meas.comp measurable_fst).sub (hg₀_meas.comp measurable_snd)).ennreal_ofReal.mul
      ((hf₀_meas.comp measurable_snd).sub (hf₀_meas.comp measurable_fst)).ennreal_ofReal
  have hset : {p : ℝ × ℝ |
      ENNReal.ofReal (g₀ p.1 - g₀ p.2) * ENNReal.ofReal (f₀ p.2 - f₀ p.1) ≠ 0} =
      schwarzDisagreementSet f₀ g₀ := by
    ext p
    simp only [mem_ofPred_eq, ne_eq, mul_eq_zero, not_or, ENNReal.ofReal_eq_zero, not_le,
      sub_pos, mem_schwarzDisagreementSet_iff, and_comm]
  rw [lintegral_eq_zero_iff hmeas_rhs, Filter.EventuallyEq]
  simp only [Pi.zero_apply, ae_iff, hset]

/-- **Equality characterization for the real Schwarz rearrangement**. -/
theorem integral_mul_eq_realSchwarzRearr_iff {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume)
    (hfg : Integrable (fun y ↦ realSchwarzRearr f y * realSchwarzRearr g y) volume) :
    (∫ y, f y * g y = ∫ y, realSchwarzRearr f y * realSchwarzRearr g y) ↔
      (volume.prod volume) (schwarzDisagreementSet f g) = 0 := by
  -- Step 1: Pass to Borel measurable nonnegative representatives and `ℝ≥0∞` lower integrals.
  obtain ⟨f₀, hf₀_meas, hf₀_nn, hf_eq, hf₀_int⟩ := exists_measurable_nonneg_ae_eq hf_nn hf
  obtain ⟨g₀, hg₀_meas, hg₀_nn, hg_eq, hg₀_int⟩ := exists_measurable_nonneg_ae_eq hg_nn hg
  have hfg₀_int : Integrable (fun y ↦ realSchwarzRearr f₀ y * realSchwarzRearr g₀ y) volume := by
    rwa [← realSchwarzRearr_congr_ae hf_eq, ← realSchwarzRearr_congr_ae hg_eq]
  have hmul₀_int := Integrable.mul_of_realSchwarzRearr_mul (Eventually.of_forall hf₀_nn)
    (Eventually.of_forall hg₀_nn) hf₀_int hg₀_int hfg₀_int
  let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f₀ x)
  let G : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g₀ x)
  have hR_fin : (∫⁻ y, TauCeti.schwarzRearrangement volume F y *
      TauCeti.schwarzRearrangement volume G y) ≠ ⊤ := by
    rw [← lintegral_congr_ae (ofReal_realSchwarzRearr_mul_ae hf₀_int hg₀_int)]
    exact hfg₀_int.lintegral_lt_top.ne
  have hL_fin := ne_top_of_le_ne_top hR_fin
    (TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul volume
      hf₀_meas.ennreal_ofReal.aemeasurable hg₀_meas.ennreal_ofReal.aemeasurable)
  rw [integral_congr_ae (hf_eq.fun_mul hg_eq), realSchwarzRearr_congr_ae hf_eq,
    realSchwarzRearr_congr_ae hg_eq, volume_schwarzDisagreementSet_congr_ae hf_eq hg_eq,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦
      mul_nonneg (hf₀_nn y) (hg₀_nn y)) hmul₀_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦
      mul_nonneg (realSchwarzRearr_nonneg f₀ y) (realSchwarzRearr_nonneg g₀ y))
      hfg₀_int.aestronglyMeasurable,
    lintegral_congr fun y ↦ ENNReal.ofReal_mul (hf₀_nn y),
    lintegral_congr_ae (ofReal_realSchwarzRearr_mul_ae hf₀_int hg₀_int),
    ENNReal.toReal_eq_toReal_iff' hL_fin hR_fin]
  -- Step 2: Express both sides via the product layer-cake representation on `(0, ∞) × (0, ∞)`.
  let μ₁ := volume.restrict (Ioi (0 : ℝ))
  let E : ℝ → Set ℝ := fun t ↦ {x | ENNReal.ofReal t < F x}
  let H : ℝ → Set ℝ := fun s ↦ {x | ENNReal.ofReal s < G x}
  have hE_eq : ∀ {t : ℝ}, 0 < t → E t = {x | t < f₀ x} :=
    fun ht ↦ Set.ext fun _ ↦ ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
  have hH_eq : ∀ {s : ℝ}, 0 < s → H s = {x | s < g₀ x} :=
    fun hs ↦ Set.ext fun _ ↦ ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le
  have hE_meas : ∀ t, MeasurableSet (E t) :=
    fun _ ↦ measurableSet_lt measurable_const hf₀_meas.ennreal_ofReal
  have hH_meas : ∀ s, MeasurableSet (H s) :=
    fun _ ↦ measurableSet_lt measurable_const hg₀_meas.ennreal_ofReal
  have h_inter_meas : Measurable (fun q : ℝ × ℝ ↦ volume (E q.2 ∩ H q.1)) :=
    measurable_volume_inter_superlevel hf₀_meas.ennreal_ofReal hg₀_meas.ennreal_ofReal
  have h_min_meas : Measurable (fun q : ℝ × ℝ ↦ min (volume (E q.2)) (volume (H q.1))) :=
    ((Measure.measurable_measure_ofReal_lt volume F).comp measurable_snd).min
      ((Measure.measurable_measure_ofReal_lt volume G).comp measurable_fst)
  have hL_prod : (∫⁻ y, F y * G y) = ∫⁻ q, volume (E q.2 ∩ H q.1) ∂(μ₁.prod μ₁) := by
    rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter volume
      hf₀_meas.ennreal_ofReal.aemeasurable hg₀_meas.ennreal_ofReal.aemeasurable,
      lintegral_prod _ h_inter_meas.aemeasurable]
  have hR_prod : (∫⁻ y, TauCeti.schwarzRearrangement volume F y *
      TauCeti.schwarzRearrangement volume G y) =
      ∫⁻ q, min (volume (E q.2)) (volume (H q.1)) ∂(μ₁.prod μ₁) := by
    rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter volume
      (TauCeti.measurable_schwarzRearrangement volume F).aemeasurable
      (TauCeti.measurable_schwarzRearrangement volume G).aemeasurable]
    simp_rw [TauCeti.addHaar_inter_setOf_lt_schwarzRearrangement]
    exact (lintegral_prod _ h_min_meas.aemeasurable).symm
  -- Step 3: Evaluate the two slices of the 4-variable order-inversion indicator kernel `K`.
  let W : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {w | f₀ w.1.1 ≤ w.2.2} ∩ {w | w.2.2 < f₀ w.1.2} ∩
    {w | g₀ w.1.2 ≤ w.2.1} ∩ {w | w.2.1 < g₀ w.1.1}
  let K : ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun p q ↦ W.indicator 1 (p, q)
  have hK_meas : Measurable (uncurry K) := measurable_one.indicator <|
    (((measurableSet_le (hf₀_meas.comp measurable_fst.fst) measurable_snd.snd).inter
      (measurableSet_lt measurable_snd.snd (hf₀_meas.comp measurable_fst.snd))).inter
      (measurableSet_le (hg₀_meas.comp measurable_fst.snd) measurable_snd.fst)).inter
      (measurableSet_lt measurable_snd.fst (hg₀_meas.comp measurable_fst.fst))
  have hK_xy : ∀ {q : ℝ × ℝ}, 0 < q.1 → 0 < q.2 →
      (∫⁻ p, K p q ∂(volume.prod volume)) = volume (H q.1 \ E q.2) * volume (E q.2 \ H q.1) := by
    intro q hq₁ hq₂
    have hslice : (fun p ↦ K p q) = ((H q.1 \ E q.2) ×ˢ (E q.2 \ H q.1)).indicator 1 := by
      ext p
      simp only [K, W, indicator_apply, hE_eq hq₂, hH_eq hq₁, mem_inter_iff, mem_ofPred_eq,
        mem_prod, Set.mem_sdiff, not_lt]
      split_ifs <;> tauto
    rw [hslice, lintegral_indicator_one (((hH_meas q.1).diff (hE_meas q.2)).prod
      ((hE_meas q.2).diff (hH_meas q.1))), Measure.prod_prod]
  have hK_st : ∀ p : ℝ × ℝ, (∫⁻ q, K p q ∂(μ₁.prod μ₁)) =
      ENNReal.ofReal (g₀ p.1 - g₀ p.2) * ENNReal.ofReal (f₀ p.2 - f₀ p.1) := fun p ↦ by
    have hslice : (fun q ↦ K p q) =
        (Ico (g₀ p.2) (g₀ p.1) ×ˢ Ico (f₀ p.1) (f₀ p.2)).indicator 1 := by
      ext q
      simp only [K, W, indicator_apply, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ico]
      split_ifs <;> tauto
    rw [hslice, lintegral_indicator_one (measurableSet_Ico.prod measurableSet_Ico),
      Measure.prod_prod, restrict_Ioi_zero_Ico (hg₀_nn p.2), restrict_Ioi_zero_Ico (hf₀_nn p.1)]
  -- Step 4: Chain a.e. superlevel nesting with Tonelli's theorem to reach `schwarzDisagreementSet`.
  have hae_iff : ∀ᵐ q : ℝ × ℝ ∂(μ₁.prod μ₁),
      (volume (E q.2 ∩ H q.1) = min (volume (E q.2)) (volume (H q.1))) ↔
        (∫⁻ p, K p q ∂(volume.prod volume)) = 0 :=
    ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))).mono
      fun q ⟨hq₁, hq₂⟩ ↦ by
        rw [hK_xy hq₁ hq₂]
        exact measure_inter_eq_min_iff_sdiff_mul_eq_zero (hE_meas q.2) (hH_meas q.1)
          (volume_superlevel_ne_top_of_integrable hf₀_meas hf₀_int hq₂)
  rw [hL_prod, hR_prod, lintegral_eq_iff_ae_eq_of_le h_inter_meas h_min_meas
      (fun _ ↦ le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right))
      (hR_prod ▸ hR_fin),
    eventually_congr hae_iff, ← lintegral_ofReal_sub_mul_eq_zero_iff hf₀_meas hg₀_meas,
    ← (lintegral_lintegral_swap hK_meas.aemeasurable).symm.trans (lintegral_congr hK_st),
    lintegral_eq_zero_iff (f := fun q ↦ ∫⁻ p, K p q ∂(volume.prod volume))
      hK_meas.lintegral_prod_left']
  rfl

private lemma integrable_indicator_Ioo_one (a b : ℝ) :
    Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) volume :=
  (integrableOn_const (hs := by simp [Real.volume_Ioo])).integrable_indicator measurableSet_Ioo

/-- Explicit bounded nonnegative integrable step functions witnessing strict inequality in
`integral_mul_le_polarizeZero`. -/
theorem exists_polarizeZero_mul_lt :
    ∃ (b : ℝ) (f g : ℝ → ℝ),
      (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, f y ≤ 1) ∧ (∀ y, g y ≤ 1) ∧
      Integrable f volume ∧ Integrable g volume ∧
      Integrable (fun y ↦ polarizeZero b f y * polarizeZero b g y) volume ∧
      (∫ y, f y * g y) < ∫ y, polarizeZero b f y * polarizeZero b g y := by
  let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator 1
  let g : ℝ → ℝ := (Ioo (1 : ℝ) 2).indicator 1
  have hf_nn : ∀ y, 0 ≤ f y := indicator_nonneg fun _ _ ↦ zero_le_one
  have hg_nn : ∀ y, 0 ≤ g y := indicator_nonneg fun _ _ ↦ zero_le_one
  have hg_le : ∀ y, g y ≤ 1 := indicator_le_self' fun _ _ ↦ zero_le_one
  have hf_int := integrable_indicator_Ioo_one 0 1
  have hg_int := integrable_indicator_Ioo_one 1 2
  have hfg_int : Integrable (fun y ↦ polarizeZero 1 f y * polarizeZero 1 g y) volume :=
    Integrable.polarizeZero_mul_of_bdd 1 hf_int hg_int.aestronglyMeasurable (Eventually.of_forall
      fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]
        exact hg_le y)
  have hsub : Ioo (0 : ℝ) 1 ⊆ polarizeDisagreementZero 1 f g := fun y hy ↦ by
    have href_g : reflectAt 1 y ∈ Ioo (1 : ℝ) 2 := by
      rw [reflectAt_def]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [mem_polarizeDisagreementZero_iff, polarHalfLine_of_pos zero_lt_one]
    exact ⟨hy.2, Or.inr ⟨by simp [f, hy, show reflectAt 1 y ∉ Ioo (0 : ℝ) 1 from
        fun hm ↦ by linarith [href_g.1, hm.2]],
      by simp [g, href_g, show y ∉ Ioo (1 : ℝ) 2 from fun hm ↦ by linarith [hy.2, hm.1]]⟩⟩
  have hne : (∫ y, f y * g y) ≠ ∫ y, polarizeZero 1 f y * polarizeZero 1 g y := by
    rw [ne_eq, integral_mul_eq_polarizeZero_iff 1 (Eventually.of_forall hf_nn)
      (Eventually.of_forall hg_nn) hf_int.aestronglyMeasurable
      hg_int.aestronglyMeasurable hfg_int]
    exact ((by norm_num [Real.volume_Ioo] : 0 < volume (Ioo (0 : ℝ) 1)).trans_le
      (measure_mono hsub)).ne'
  exact ⟨1, f, g, hf_nn, hg_nn, indicator_le_self' fun _ _ ↦ zero_le_one, hg_le, hf_int, hg_int,
    hfg_int, lt_of_le_of_ne (integral_mul_le_polarizeZero 1 (Eventually.of_forall hf_nn)
      (Eventually.of_forall hg_nn) hf_int.aestronglyMeasurable
      hg_int.aestronglyMeasurable hfg_int) hne⟩

private def singularBenchCore : ℝ → ℝ :=
  (Ioo (0 : ℝ) (1 / 2)).indicator fun y ↦ y ^ (-(2 / 3 : ℝ))

private def singularBenchF : ℝ → ℝ :=
  fun y ↦ singularBenchCore y + (Ioo (2 : ℝ) 3).indicator 1 y

private def singularBenchG : ℝ → ℝ :=
  fun y ↦ singularBenchCore y + (Ioo (-1 : ℝ) 0).indicator 1 y

private lemma singularBench_eval {y : ℝ} :
    (y ∈ Ioo (-1 : ℝ) 0 → singularBenchF y = 0 ∧ singularBenchG y = 1) ∧
      (y ∈ Ioo (2 : ℝ) 3 → singularBenchF y = 1 ∧ singularBenchG y = 0) := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩ <;> dsimp [singularBenchF, singularBenchG, singularBenchCore]
  · rw [indicator_of_notMem (fun hm ↦ by linarith [hy.2, hm.1]),
      indicator_of_notMem (fun hm ↦ by linarith [hy.2, hm.1]), indicator_of_mem hy]
    norm_num
  · rw [indicator_of_notMem (fun hm ↦ by linarith [hy.1, hm.2]), indicator_of_mem hy,
      indicator_of_notMem (fun hm ↦ by linarith [hy.1, hm.2])]
    norm_num

private lemma singularBench_props :
    (∀ y, 0 ≤ singularBenchF y) ∧ (∀ y, 0 ≤ singularBenchG y) ∧
      Integrable singularBenchF volume ∧ Integrable singularBenchG volume ∧
      (∫⁻ y, ENNReal.ofReal (singularBenchF y * singularBenchG y)) = ⊤ := by
  have hcore_nn : ∀ y, 0 ≤ singularBenchCore y :=
    indicator_nonneg fun _ (hz : _ ∈ Ioo (0 : ℝ) (1 / 2)) ↦ Real.rpow_nonneg hz.1.le _
  have hf_nn : ∀ y, 0 ≤ singularBenchF y := fun y ↦
    add_nonneg (hcore_nn y) (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hg_nn : ∀ y, 0 ≤ singularBenchG y := fun y ↦
    add_nonneg (hcore_nn y) (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hcore_int : Integrable singularBenchCore volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).2
      (by norm_num)).integrable_indicator measurableSet_Ioo
  have hdiv : (∫⁻ y, ENNReal.ofReal (singularBenchF y * singularBenchG y)) = ⊤ := by
    by_contra hne
    have hnot : ¬ IntegrableOn (fun y : ℝ ↦ y ^ (-(4 / 3 : ℝ))) (Ioo (0 : ℝ) (1 / 2)) volume := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    have hsq_eq : ((Ioo (0 : ℝ) (1 / 2)).indicator fun y : ℝ ↦ y ^ (-(4 / 3 : ℝ))) =
        fun y ↦ singularBenchCore y * singularBenchCore y := by
      ext y
      by_cases hy : y ∈ Ioo (0 : ℝ) (1 / 2)
      · simp only [singularBenchCore, indicator_of_mem hy, ← Real.rpow_add hy.1]
        norm_num
      · dsimp only [singularBenchCore]
        rw [indicator_of_notMem hy, indicator_of_notMem hy]
        ring
    refine hnot ((integrable_indicator_iff measurableSet_Ioo).1 (hsq_eq ▸
      ⟨hcore_int.1.mul hcore_int.1, hasFiniteIntegral_iff_eNorm.2 ?_⟩))
    refine (lintegral_mono fun y ↦ ?_).trans_lt (lt_top_iff_ne_top.2 hne)
    rw [Real.eNorm_eq_ofReal (mul_nonneg (hcore_nn y) (hcore_nn y))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul
      (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) y))
      (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) y))
      (hcore_nn y) (hf_nn y))
  exact ⟨hf_nn, hg_nn, hcore_int.add (integrable_indicator_Ioo_one 2 3),
    hcore_int.add (integrable_indicator_Ioo_one (-1) 0), hdiv⟩

/-- **Sharpness of product integrability in `integral_mul_eq_polarizeZero_iff`**. -/
theorem exists_polarizeZero_mul_not_integrable_disagreement_pos :
    ∃ b : ℝ, 0 < b ∧ ∃ f g : ℝ → ℝ,
      (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧ Integrable f volume ∧ Integrable g volume ∧
      ¬ Integrable (fun y ↦ polarizeZero b f y * polarizeZero b g y) volume ∧
      (∫⁻ y, ENNReal.ofReal (f y * g y)) = ⊤ ∧
      (∫⁻ y, ENNReal.ofReal (polarizeZero b f y * polarizeZero b g y)) = ⊤ ∧
      0 < volume (polarizeDisagreementZero b f g) := by
  obtain ⟨hf_nn, hg_nn, hf_int, hg_int, hdiv⟩ := singularBench_props
  have hpdiv : (∫⁻ y, ENNReal.ofReal
      (polarizeZero 1 singularBenchF y * polarizeZero 1 singularBenchG y)) = ⊤ :=
    top_unique (hdiv ▸ (lintegral_congr fun y ↦ ENNReal.ofReal_mul (hf_nn y)).trans_le
      ((lintegral_mul_le_polarizeZero 1 hf_int.aemeasurable.ennreal_ofReal
        hg_int.aemeasurable.ennreal_ofReal).trans_eq (lintegral_congr fun y ↦ by
          rw [← ENNReal.ofReal_polarizeZero, ← ENNReal.ofReal_polarizeZero,
            ← ENNReal.ofReal_mul (polarizeZero_nonneg hf_nn 1 y)])))
  have hsub : Ioo (-1 : ℝ) 0 ⊆ polarizeDisagreementZero 1 singularBenchF singularBenchG :=
    fun y hy ↦ by
      have href : reflectAt 1 y ∈ Ioo (2 : ℝ) 3 := by
        rw [reflectAt_def]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      obtain ⟨hfy, hgy⟩ := singularBench_eval.1 hy
      obtain ⟨hfr, hgr⟩ := singularBench_eval.2 href
      rw [mem_polarizeDisagreementZero_iff, polarHalfLine_of_pos zero_lt_one, mem_Iio]
      exact ⟨by linarith [hy.2], Or.inl ⟨by linarith [hfy, hfr], by linarith [hgy, hgr]⟩⟩
  exact ⟨1, zero_lt_one, singularBenchF, singularBenchG,
    hf_nn, hg_nn, hf_int, hg_int, fun h ↦ h.lintegral_lt_top.ne hpdiv, hdiv, hpdiv,
    (by norm_num [Real.volume_Ioo] : 0 < volume (Ioo (-1 : ℝ) 0)).trans_le (measure_mono hsub)⟩

/-- **Sharpness of product integrability in `integral_mul_eq_realSchwarzRearr_iff`**. -/
theorem exists_realSchwarzRearr_mul_not_integrable_disagreement_pos :
    ∃ f g : ℝ → ℝ,
      (∀ y, 0 ≤ f y) ∧ (∀ y, 0 ≤ g y) ∧ Integrable f volume ∧ Integrable g volume ∧
      ¬ Integrable (fun y ↦ realSchwarzRearr f y * realSchwarzRearr g y) volume ∧
      (∫⁻ y, ENNReal.ofReal (f y * g y)) = ⊤ ∧
      (∫⁻ y, ENNReal.ofReal (realSchwarzRearr f y * realSchwarzRearr g y)) = ⊤ ∧
      0 < (volume.prod volume) (schwarzDisagreementSet f g) := by
  obtain ⟨hf_nn, hg_nn, hf_int, hg_int, hdiv⟩ := singularBench_props
  have hsdiv : (∫⁻ y, ENNReal.ofReal
      (realSchwarzRearr singularBenchF y * realSchwarzRearr singularBenchG y)) = ⊤ :=
    top_unique (hdiv ▸ (lintegral_ofReal_mul_le_realSchwarzRearr
      (Eventually.of_forall hf_nn) hf_int hg_int))
  have hsub : Ioo (-1 : ℝ) 0 ×ˢ Ioo (2 : ℝ) 3 ⊆
      schwarzDisagreementSet singularBenchF singularBenchG := fun _ ⟨hx, hy⟩ ↦ by
    obtain ⟨hfx, hgx⟩ := singularBench_eval.1 hx
    obtain ⟨hfy, hgy⟩ := singularBench_eval.2 hy
    exact ⟨by linarith [hfx, hfy], by linarith [hgx, hgy]⟩
  have hpos : 0 < (volume.prod volume) (Ioo (-1 : ℝ) 0 ×ˢ Ioo (2 : ℝ) 3) := by
    rw [Measure.prod_prod]
    norm_num [Real.volume_Ioo]
  exact ⟨singularBenchF, singularBenchG, hf_nn, hg_nn, hf_int, hg_int,
    fun h ↦ h.lintegral_lt_top.ne hsdiv, hdiv, hsdiv, hpos.trans_le (measure_mono hsub)⟩

end MeasureTheory
