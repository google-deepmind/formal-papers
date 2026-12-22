/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.Choquet.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Domination Bounds and Dominated Convergence for the Choquet Integral

This module establishes majorant integrability, modulus and nested-indicator estimates, and the
dominated convergence theorem for the asymmetric Choquet integral with respect to monotone,
subadditive set capacities on measurable spaces. All declarations are proved under standard Lean
axioms.

We establish:
1. subadditive majorant integrability (`IsChoquetIntegrable.of_abs_le`), the modulus bound
   `|choquetIntegral ν h| ≤ choquetIntegral ν g`, and the nested-indicator difference estimate
   `|choquetIntegral ν (D.indicator h) - choquetIntegral ν (A.indicator h)| ≤
   2 * choquetIntegral ν ((D \ A).indicator g)`;
2. vanishing along decreasing measurable sequences shrinking to `∅` for monotone capacities
   continuous from above (`tendsto_choquetIntegral_indicator_antitone_empty`) and the dominated
   convergence theorem `tendsto_choquetIntegral_of_dominated` for monotone, subadditive capacities
   that are continuous from above, proved via monotone tail envelopes.

## Main declarations

- `MeasureTheory.IsChoquetIntegrable.of_abs_le`, `MeasureTheory.abs_choquetIntegral_le_of_le`,
  `MeasureTheory.IsChoquetIntegrable.of_abs`,
  `MeasureTheory.abs_choquetIntegral_le_choquetIntegral_abs`,
  `MeasureTheory.isChoquetIntegrableOn_of_abs_le_on`,
  `MeasureTheory.isChoquetIntegrableOn_sdiff_of_le`,
  `MeasureTheory.abs_choquetIntegral_indicator_sub_indicator_le`: subadditive majorant and
  nested-indicator bounds.
- `MeasureTheory.tendsto_choquetIntegral_indicator_antitone_empty`,
  `MeasureTheory.isChoquetIntegrable_of_dominated_tendsto`,
  `MeasureTheory.tendsto_choquetIntegral_of_dominated`: vanishing along decreasing sets and
  dominated convergence for monotone and subadditive capacities.

## References

* Youcef Askoura, *The Dunford-Choquet integral*, arXiv:2606.15170 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Private Real-Integral and Profile Helpers -/

section Helpers

private lemma indicator_Ioi_comp_neg (f : ℝ → ℝ) :
    (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (-t)) =
      (Set.Iio (0 : ℝ)).indicator (fun t ↦ f (-t)) := by
  ext t; by_cases ht : t < 0 <;> simp [ht]

private lemma setIntegral_Iio_comp_neg (f : ℝ → ℝ) :
    (∫ t in Set.Iio (0 : ℝ), f (-t)) = ∫ t in Set.Ioi (0 : ℝ), f t := by
  rw [← integral_indicator measurableSet_Iio, ← indicator_Ioi_comp_neg,
    integral_neg_eq_self _ volume, integral_indicator measurableSet_Ioi]

private lemma integrableOn_Iio_comp_neg_iff (f : ℝ → ℝ) :
    IntegrableOn (fun t ↦ f (-t)) (Set.Iio (0 : ℝ)) volume ↔
      IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_indicator_iff measurableSet_Iio, ← indicator_Ioi_comp_neg,
    ← integrable_indicator_iff measurableSet_Ioi]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.comp_neg, fun h ↦ h.comp_neg⟩

private lemma isChoquetIntegrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {f g : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg : IsChoquetIntegrable ν g) (hle : ∀ ω, f ω ≤ g ω) :
    IsChoquetIntegrable ν f := by
  rw [isChoquetIntegrable_iff_of_nonneg hf0]
  refine ⟨hf, hg.integrableOn_upper.mono'
    (measurable_choquetUpperProfile hν hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)⟩
  rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν hf t)]
  exact hν.mono (measurableSet_lt measurable_const hf)
    (measurableSet_lt measurable_const hg.measurable) fun _ hω ↦ hω.trans_le (hle _)

private lemma integrableOn_level_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {g : Ω → ℝ}
    (hg : IsChoquetIntegrable ν g) :
    IntegrableOn (fun t : ℝ ↦ ν {ω | t ≤ g ω}) (Set.Ioi (0 : ℝ)) volume :=
  hg.integrableOn_upper.congr_fun_ae
    (ae_restrict_of_ae (choquetUpperProfile_ae_eq_level_le hν hg.measurable))

private lemma integrableOn_level_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {g : Ω → ℝ}
    (hg : IsChoquetIntegrable ν g) :
    IntegrableOn (fun t : ℝ ↦ ν {ω | -t ≤ g ω}) (Set.Iio (0 : ℝ)) volume :=
  (integrableOn_Iio_comp_neg_iff (fun t : ℝ ↦ ν {ω | t ≤ g ω})).mpr
    (integrableOn_level_le_of_nonneg hν hg)

private lemma setIntegral_level_le_eq {Ω : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {g : Ω → ℝ}
    (hg : IsChoquetIntegrable ν g) (hg0 : ∀ ω, 0 ≤ g ω) :
    (∫ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ g ω}) = choquetIntegral ν g := by
  rw [choquetIntegral_of_nonneg hν hg.measurable hg0]
  exact setIntegral_congr_ae measurableSet_Ioi
    ((choquetUpperProfile_ae_eq_level_le hν hg.measurable).mono fun _ ht _ ↦ ht.symm)

end Helpers

/-! ### Subadditive Domination and Nested-Indicator Difference Bound -/

section Domination

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} {h g : Ω → ℝ} {A D : Set Ω}

/-- If `ν` is monotone and subadditive, `h` is measurable, `g` is Choquet integrable, and
`|h ω| ≤ g ω` everywhere, then `h` is Choquet integrable. -/
theorem IsChoquetIntegrable.of_abs_le (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hh : Measurable h) (hg : IsChoquetIntegrable ν g)
    (hle : ∀ ω, |h ω| ≤ g ω) : IsChoquetIntegrable ν h := by
  have hup_meas := measurable_choquetUpperProfile hν hh
  have hlow_meas := measurable_choquetLowerProfile hν hh
  have hup_int : IntegrableOn (choquetUpperProfile ν h) (Set.Ioi (0 : ℝ)) volume := by
    refine hg.integrableOn_upper.mono' hup_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν hh t)]
    exact hν.mono (measurableSet_lt measurable_const hh)
      (measurableSet_lt measurable_const hg.measurable)
      fun ω hω ↦ hω.trans_le ((le_abs_self (h ω)).trans (hle ω))
  have hlow_int : IntegrableOn (choquetLowerProfile ν h) (Set.Iio (0 : ℝ)) volume := by
    refine (integrableOn_level_neg_le hν hg).mono' hlow_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (choquetLowerProfile_nonpos hν hh t),
      choquetLowerProfile_apply]
    have hA : MeasurableSet {ω | t < h ω} := measurableSet_lt measurable_const hh
    have huniv : {ω | t < h ω} ∪ {ω | t < h ω}ᶜ = Set.univ := union_compl_self _
    have hsum := hsub hA hA.compl disjoint_compl_right
    rw [huniv] at hsum
    have hle_c : {ω | t < h ω}ᶜ ⊆ {ω | -t ≤ g ω} := fun ω hω ↦ by
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      exact (neg_le_neg hω).trans ((neg_le_abs (h ω)).trans (hle ω))
    have hmono := hν.mono hA.compl (measurableSet_le measurable_const hg.measurable) hle_c
    linarith
  exact ⟨hh, hup_int, hlow_int⟩

/-- Subadditive modulus bound: if `ν` is monotone and subadditive, `h` is measurable, `g` is
Choquet integrable, and `|h ω| ≤ g ω` everywhere, then
`|choquetIntegral ν h| ≤ choquetIntegral ν g`. -/
theorem abs_choquetIntegral_le_of_le (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hh : Measurable h) (hg : IsChoquetIntegrable ν g)
    (hle : ∀ ω, |h ω| ≤ g ω) : |choquetIntegral ν h| ≤ choquetIntegral ν g := by
  have hh_int := IsChoquetIntegrable.of_abs_le hν hsub hh hg hle
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ (abs_nonneg (h ω)).trans (hle ω)
  have hup_le : ∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν h t ≤ choquetIntegral ν g := by
    rw [choquetIntegral_of_nonneg hν hg.measurable hg0]
    refine setIntegral_mono hh_int.integrableOn_upper hg.integrableOn_upper fun t ↦ ?_
    exact hν.mono (measurableSet_lt measurable_const hh)
      (measurableSet_lt measurable_const hg.measurable)
      fun ω hω ↦ hω.trans_le ((le_abs_self (h ω)).trans (hle ω))
  have hup_nonneg : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν h t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ choquetUpperProfile_nonneg hν hh t
  have hlow_nonpos : ∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν h t ≤ 0 :=
    setIntegral_nonpos measurableSet_Iio fun t _ ↦ choquetLowerProfile_nonpos hν hh t
  have hneg_low_le :
      -(∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν h t) ≤ choquetIntegral ν g := by
    rw [← integral_neg]
    have h_le_neg :
        (∫ t in Set.Iio (0 : ℝ), -choquetLowerProfile ν h t) ≤
          ∫ t in Set.Iio (0 : ℝ), ν {ω | -t ≤ g ω} := by
      refine setIntegral_mono hh_int.integrableOn_lower.neg (integrableOn_level_neg_le hν hg)
        fun t ↦ ?_
      have hA : MeasurableSet {ω | t < h ω} := measurableSet_lt measurable_const hh
      have hsum := hsub hA hA.compl disjoint_compl_right
      rw [union_compl_self] at hsum
      have hle_c : {ω | t < h ω}ᶜ ⊆ {ω | -t ≤ g ω} := fun ω hω ↦ by
        simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
        exact (neg_le_neg hω).trans ((neg_le_abs (h ω)).trans (hle ω))
      have hmono := hν.mono hA.compl (measurableSet_le measurable_const hg.measurable) hle_c
      rw [choquetLowerProfile_apply]; linarith
    refine h_le_neg.trans_eq ?_
    rw [setIntegral_Iio_comp_neg (fun s : ℝ ↦ ν {ω | s ≤ g ω}),
      setIntegral_level_le_eq hν hg hg0]
  rw [choquetIntegral_eq_add_profiles hν hh]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If `ν` is monotone and subadditive, `h` is measurable, and `|h|` is Choquet integrable, then
`h` is Choquet integrable. -/
theorem IsChoquetIntegrable.of_abs (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hh : Measurable h)
    (habs : IsChoquetIntegrable ν (fun ω ↦ |h ω|)) : IsChoquetIntegrable ν h :=
  IsChoquetIntegrable.of_abs_le hν hsub hh habs fun _ ↦ le_rfl

/-- If `ν` is monotone and subadditive, `h` is measurable, and `|h|` is Choquet integrable, then
`|choquetIntegral ν h| ≤ choquetIntegral ν (fun ω ↦ |h ω|)`. -/
theorem abs_choquetIntegral_le_choquetIntegral_abs (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hh : Measurable h)
    (habs : IsChoquetIntegrable ν (fun ω ↦ |h ω|)) :
    |choquetIntegral ν h| ≤ choquetIntegral ν (fun ω ↦ |h ω|) :=
  abs_choquetIntegral_le_of_le hν hsub hh habs fun _ ↦ le_rfl

/-- If `ν` is monotone and subadditive, `A` is measurable, `A ⊆ D`, `h` is measurable, `g` is
Choquet integrable on `D`, and `|h ω| ≤ g ω` everywhere, then `h` is Choquet integrable on `A`. -/
theorem isChoquetIntegrableOn_of_abs_le_on (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hA : MeasurableSet A)
    (hAD : A ⊆ D) (hh : Measurable h) (hg : IsChoquetIntegrableOn ν g D)
    (hle : ∀ ω, |h ω| ≤ g ω) : IsChoquetIntegrableOn ν h A := by
  rw [isChoquetIntegrableOn_iff] at hg ⊢
  refine IsChoquetIntegrable.of_abs_le hν hsub (hh.indicator hA) hg fun ω ↦ ?_
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω, indicator_of_mem (hAD hω)]; exact hle ω
  · rw [indicator_of_notMem hω, abs_zero]
    exact indicator_nonneg (fun ω' _ ↦ (abs_nonneg (h ω')).trans (hle ω')) ω

/-- If `ν` is monotone, `A` is measurable, `g ≥ 0`, and `g` is Choquet integrable on `D`,
then `g` is Choquet integrable on `D \ A`. -/
theorem isChoquetIntegrableOn_sdiff_of_le (hν : SetCapacity.IsMonotone ν)
    (hA : MeasurableSet A) (hg0 : ∀ ω, 0 ≤ g ω)
    (hg : IsChoquetIntegrableOn ν g D) : IsChoquetIntegrableOn ν g (D \ A) := by
  rw [isChoquetIntegrableOn_iff] at hg ⊢
  have heq : (D \ A).indicator g = Aᶜ.indicator (D.indicator g) := by
    ext ω; by_cases hωA : ω ∈ A <;> by_cases hωD : ω ∈ D <;> simp [hωA, hωD]
  rw [heq]
  refine isChoquetIntegrable_of_nonneg_le hν (hg.measurable.indicator hA.compl)
    (fun ω ↦ indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun ω' _ ↦ hg0 ω') _) ω) hg
    fun ω ↦ ?_
  by_cases hω : ω ∈ Aᶜ
  · rw [indicator_of_mem hω]
  · rw [indicator_of_notMem hω]
    exact indicator_nonneg (fun ω' _ ↦ hg0 ω') ω

/-- Nested-indicator difference bound: for measurable `A ⊆ D`, measurable `h`, Choquet integrable
`g` on `D` with `|h| ≤ g`, and a monotone subadditive capacity `ν`,
`|choquetIntegral ν (D.indicator h) - choquetIntegral ν (A.indicator h)| ≤
2 * choquetIntegral ν ((D \ A).indicator g)`. -/
theorem abs_choquetIntegral_indicator_sub_indicator_le (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hAD : A ⊆ D) (hh : Measurable h) (hg : IsChoquetIntegrableOn ν g D)
    (hle : ∀ ω, |h ω| ≤ g ω) :
    |choquetIntegral ν (D.indicator h) - choquetIntegral ν (A.indicator h)| ≤
      2 * choquetIntegral ν ((D \ A).indicator g) := by
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ (abs_nonneg (h ω)).trans (hle ω)
  have hhD := isChoquetIntegrableOn_of_abs_le_on hν hsub hD Subset.rfl hh hg hle
  have hhA := isChoquetIntegrableOn_of_abs_le_on hν hsub hA hAD hh hg hle
  have hgs := isChoquetIntegrableOn_sdiff_of_le hν hA hg0 hg
  rw [isChoquetIntegrableOn_iff] at hhD hhA hgs
  have hup_bound : ∀ t : ℝ, 0 < t →
      |choquetUpperProfile ν (D.indicator h) t - choquetUpperProfile ν (A.indicator h) t| ≤
        choquetUpperProfile ν ((D \ A).indicator g) t := fun t ht ↦ by
    have hmD : MeasurableSet {ω | t < D.indicator h ω} :=
      measurableSet_lt (measurable_const : Measurable fun _ : Ω ↦ t) hhD.measurable
    have hmA : MeasurableSet {ω | t < A.indicator h ω} :=
      measurableSet_lt (measurable_const : Measurable fun _ : Ω ↦ t) hhA.measurable
    have hle_sd := hν.abs_sub_le_symmDiff hsub hmD hmA
    rw [choquetUpperProfile_apply, choquetUpperProfile_apply, choquetUpperProfile_apply]
    refine hle_sd.trans (hν.mono (hmD.symmDiff hmA)
      (measurableSet_lt (measurable_const : Measurable fun _ : Ω ↦ t) hgs.measurable)
      fun ω hω ↦ ?_)
    have hω_da : ω ∈ D \ A := by
      by_contra hnot
      have heq_ind : D.indicator h ω = A.indicator h ω := by
        by_cases hωA : ω ∈ A
        · rw [indicator_of_mem hωA, indicator_of_mem (hAD hωA)]
        · have hωD : ω ∉ D := fun hD' ↦ hnot ⟨hD', hωA⟩
          rw [indicator_of_notMem hωD, indicator_of_notMem hωA]
      simp only [mem_symmDiff, Set.mem_ofPred_eq, heq_ind, and_not_self, or_self] at hω
    have hA_ind : A.indicator h ω = 0 := indicator_of_notMem hω_da.2 h
    have hlt_D : t < D.indicator h ω := by
      rcases hω with ⟨hD_lt, _⟩ | ⟨hA_lt, _⟩
      · exact hD_lt
      · simp only [Set.mem_ofPred_eq, hA_ind] at hA_lt; exact absurd hA_lt ht.not_gt
    rw [indicator_of_mem hω_da.1] at hlt_D
    simp only [Set.mem_ofPred_eq, indicator_of_mem hω_da]
    exact hlt_D.trans_le ((le_abs_self (h ω)).trans (hle ω))
  have hlow_bound : ∀ t : ℝ, t < 0 →
      |choquetLowerProfile ν (D.indicator h) t - choquetLowerProfile ν (A.indicator h) t| ≤
        ν {ω | -t ≤ (D \ A).indicator g ω} := fun t ht ↦ by
    have hdiff :
        choquetLowerProfile ν (D.indicator h) t - choquetLowerProfile ν (A.indicator h) t =
          ν {ω | t < D.indicator h ω} - ν {ω | t < A.indicator h ω} := by
      simp only [choquetLowerProfile_apply]; ring
    rw [hdiff]
    have hmD : MeasurableSet {ω | t < D.indicator h ω} :=
      measurableSet_lt (measurable_const : Measurable fun _ : Ω ↦ t) hhD.measurable
    have hmA : MeasurableSet {ω | t < A.indicator h ω} :=
      measurableSet_lt (measurable_const : Measurable fun _ : Ω ↦ t) hhA.measurable
    have hle_sd := hν.abs_sub_le_symmDiff hsub hmD hmA
    refine hle_sd.trans (hν.mono (hmD.symmDiff hmA)
      (measurableSet_le (measurable_const : Measurable fun _ : Ω ↦ -t) hgs.measurable)
      fun ω hω ↦ ?_)
    have hω_da : ω ∈ D \ A := by
      by_contra hnot
      have heq_ind : D.indicator h ω = A.indicator h ω := by
        by_cases hωA : ω ∈ A
        · rw [indicator_of_mem hωA, indicator_of_mem (hAD hωA)]
        · have hωD : ω ∉ D := fun hD' ↦ hnot ⟨hD', hωA⟩
          rw [indicator_of_notMem hωD, indicator_of_notMem hωA]
      simp only [mem_symmDiff, Set.mem_ofPred_eq, heq_ind, and_not_self, or_self] at hω
    have hA_ind : A.indicator h ω = 0 := indicator_of_notMem hω_da.2 h
    have hle_D : D.indicator h ω ≤ t := by
      rcases hω with ⟨_, hA_nlt⟩ | ⟨_, hD_nlt⟩
      · simp only [Set.mem_ofPred_eq, hA_ind, not_lt] at hA_nlt
        exact absurd ht hA_nlt.not_gt
      · simpa only [Set.mem_ofPred_eq, not_lt] using hD_nlt
    rw [indicator_of_mem hω_da.1] at hle_D
    simp only [Set.mem_ofPred_eq, indicator_of_mem hω_da]
    exact (neg_le_neg hle_D).trans ((neg_le_abs (h ω)).trans (hle ω))
  have hup_int :
      |∫ t in Set.Ioi (0 : ℝ),
          (choquetUpperProfile ν (D.indicator h) t - choquetUpperProfile ν (A.indicator h) t)| ≤
        choquetIntegral ν ((D \ A).indicator g) := by
    rw [choquetIntegral_of_nonneg hν hgs.measurable
      fun ω ↦ indicator_nonneg (fun ω' _ ↦ hg0 ω') ω]
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (fun t ↦ choquetUpperProfile ν (D.indicator h) t - choquetUpperProfile ν (A.indicator h) t)
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (setIntegral_mono_on
      (hhD.integrableOn_upper.sub hhA.integrableOn_upper).norm hgs.integrableOn_upper
      measurableSet_Ioi fun t ht ↦ hup_bound t ht)
  have hlow_int :
      |∫ t in Set.Iio (0 : ℝ),
          (choquetLowerProfile ν (D.indicator h) t - choquetLowerProfile ν (A.indicator h) t)| ≤
        choquetIntegral ν ((D \ A).indicator g) := by
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Iio (0 : ℝ)))
      (fun t ↦ choquetLowerProfile ν (D.indicator h) t - choquetLowerProfile ν (A.indicator h) t)
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hmono := setIntegral_mono_on
      (hhD.integrableOn_lower.sub hhA.integrableOn_lower).norm
      (integrableOn_level_neg_le hν hgs) measurableSet_Iio fun t ht ↦ hlow_bound t ht
    refine hmono.trans_eq ?_
    rw [setIntegral_Iio_comp_neg (fun s : ℝ ↦ ν {ω | s ≤ (D \ A).indicator g ω}),
      setIntegral_level_le_eq hν hgs fun ω ↦ indicator_nonneg (fun ω' _ ↦ hg0 ω') ω]
  have hsplit : choquetIntegral ν (D.indicator h) - choquetIntegral ν (A.indicator h) =
      (∫ t in Set.Ioi (0 : ℝ),
          (choquetUpperProfile ν (D.indicator h) t - choquetUpperProfile ν (A.indicator h) t)) +
        ∫ t in Set.Iio (0 : ℝ),
          (choquetLowerProfile ν (D.indicator h) t - choquetLowerProfile ν (A.indicator h) t) := by
    rw [choquetIntegral_eq_add_profiles hν hhD.measurable,
      choquetIntegral_eq_add_profiles hν hhA.measurable,
      integral_sub hhD.integrableOn_upper hhA.integrableOn_upper,
      integral_sub hhD.integrableOn_lower hhA.integrableOn_lower]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end Domination

/-! ### Vanishing Along Decreasing Sets and Dominated Convergence -/

section DominatedConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}

/-- For a monotone capacity continuous from above, if `g ≥ 0` is Choquet integrable on `B 0` and
`(B n)` is a decreasing sequence of measurable sets with empty intersection, then `g` is Choquet
integrable on every `B n` and `choquetIntegral ν ((B n).indicator g) → 0`. -/
theorem tendsto_choquetIntegral_indicator_antitone_empty (hν : SetCapacity.IsMonotone ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν)
    {B : ℕ → Set Ω} (hBm : ∀ n, MeasurableSet (B n)) (hBant : Antitone B)
    (hBempty : (⋂ n, B n) = ∅) {g : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω)
    (hg : IsChoquetIntegrableOn ν g (B 0)) :
    (∀ n, IsChoquetIntegrableOn ν g (B n)) ∧
      Tendsto (fun n ↦ choquetIntegral ν ((B n).indicator g)) atTop (𝓝 0) := by
  rw [isChoquetIntegrableOn_iff] at hg
  have h_eq : ∀ n, (B n).indicator g = (B n).indicator ((B 0).indicator g) := fun n ↦ by
    rw [indicator_indicator, inter_eq_left.mpr (hBant (Nat.zero_le n))]
  have hg_int : ∀ n, IsChoquetIntegrableOn ν g (B n) := fun n ↦ by
    rw [isChoquetIntegrableOn_iff, h_eq n]
    refine isChoquetIntegrable_of_nonneg_le hν (hg.measurable.indicator (hBm n))
      (fun ω ↦ indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun ω' _ ↦ hg0 ω') _) ω) hg
      fun ω ↦ ?_
    by_cases hω : ω ∈ B n
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω]
      exact indicator_nonneg (fun ω' _ ↦ hg0 ω') ω
  refine ⟨hg_int, ?_⟩
  have heq_int : ∀ n, choquetIntegral ν ((B n).indicator g) =
      ∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν ((B n).indicator g) t := fun n ↦
    choquetIntegral_of_nonneg hν (isChoquetIntegrableOn_iff.mp (hg_int n)).measurable
      fun ω ↦ indicator_nonneg (fun ω' _ ↦ hg0 ω') ω
  simp_rw [heq_int]
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun n t ↦ choquetUpperProfile ν ((B n).indicator g) t) (f := fun _ ↦ 0)
    (bound := choquetUpperProfile ν ((B 0).indicator g))
    (fun n ↦ (measurable_choquetUpperProfile hν (hg_int n).measurable).aestronglyMeasurable)
    hg.integrableOn_upper
    (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν (hg_int n).measurable t)]
      exact hν.mono (measurableSet_lt measurable_const (hg_int n).measurable)
        (measurableSet_lt measurable_const hg.measurable) fun ω hω ↦ by
          rw [Set.mem_ofPred_eq, h_eq n] at hω
          rw [Set.mem_ofPred_eq]
          by_cases hωB : ω ∈ B n
          · rwa [indicator_of_mem hωB] at hω
          · rw [indicator_of_notMem hωB] at hω
            exact hω.trans_le (indicator_nonneg (fun ω' _ ↦ hg0 ω') ω))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hA_eq : ∀ n, {ω | t < (B n).indicator g ω} = {ω | t < (B 0).indicator g ω} ∩ B n :=
        fun n ↦ by
          rw [h_eq n]; ext ω; by_cases hω : ω ∈ B n
          · simp [hω]
          · simp [hω, (mem_Ioi.mp ht).not_gt]
      have hA_meas : ∀ n, MeasurableSet {ω | t < (B n).indicator g ω} := fun n ↦
        measurableSet_lt measurable_const (hg_int n).measurable
      have hA_anti : Antitone fun n ↦ {ω | t < (B n).indicator g ω} := fun m n hmn ↦ by
        dsimp only; rw [hA_eq m, hA_eq n]; exact inter_subset_inter_right _ (hBant hmn)
      have hA_empty : (⋂ n, {ω | t < (B n).indicator g ω}) = ∅ := by
        rw [iInter_congr hA_eq, ← inter_iInter, hBempty, inter_empty]
      have hten := hcont.tendsto hA_meas hA_anti
      rwa [hA_empty, hν.empty] at hten)
  simpa only [integral_zero] using hlim

/-- If a sequence of measurable functions converges pointwise to `h` and is uniformly dominated in
absolute value by a Choquet-integrable function `g` with respect to a monotone subadditive
capacity, then `h` is Choquet integrable. -/
theorem isChoquetIntegrable_of_dominated_tendsto (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {h_seq : ℕ → Ω → ℝ} {h : Ω → ℝ}
    (hmeas : ∀ n, Measurable (h_seq n))
    (htend : ∀ ω, Tendsto (fun n ↦ h_seq n ω) atTop (𝓝 (h ω))) {g : Ω → ℝ}
    (hg : IsChoquetIntegrable ν g) (hle : ∀ n ω, |h_seq n ω| ≤ g ω) :
    IsChoquetIntegrable ν h := by
  have hh_meas : Measurable h := measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr htend)
  have hh_le : ∀ ω, |h ω| ≤ g ω := fun ω ↦
    le_of_tendsto (htend ω).abs (Filter.Eventually.of_forall fun n ↦ hle n ω)
  exact IsChoquetIntegrable.of_abs_le hν hsub hh_meas hg hh_le

/-- Dominated convergence theorem for the Choquet integral with respect to a monotone,
subadditive capacity that is continuous from above. -/
theorem tendsto_choquetIntegral_of_dominated (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {h_seq : ℕ → Ω → ℝ} {h : Ω → ℝ} (hmeas : ∀ n, Measurable (h_seq n))
    (htend : ∀ ω, Tendsto (fun n ↦ h_seq n ω) atTop (𝓝 (h ω))) {g : Ω → ℝ}
    (hg : IsChoquetIntegrable ν g) (hle : ∀ n ω, |h_seq n ω| ≤ g ω) :
    (∀ n, IsChoquetIntegrable ν (h_seq n)) ∧ IsChoquetIntegrable ν h ∧
      Tendsto (fun n ↦ choquetIntegral ν (h_seq n)) atTop (𝓝 (choquetIntegral ν h)) := by
  have hcont_below := hν.isContinuousFromBelow_of_isSubadditive_of_isContinuousFromAbove hsub hcont
  have hh_int : IsChoquetIntegrable ν h :=
    isChoquetIntegrable_of_dominated_tendsto hν hsub hmeas htend hg hle
  have hseq_int : ∀ n, IsChoquetIntegrable ν (h_seq n) := fun n ↦
    IsChoquetIntegrable.of_abs_le hν hsub (hmeas n) hg (hle n)
  let u : ℕ → Ω → ℝ := fun n ω ↦ ⨆ k : {k : ℕ // n ≤ k}, h_seq k.val ω
  let l : ℕ → Ω → ℝ := fun n ω ↦ ⨅ k : {k : ℕ // n ≤ k}, h_seq k.val ω
  have hu_bdd : ∀ n ω, BddAbove (Set.range fun k : {k : ℕ // n ≤ k} ↦ h_seq k.val ω) :=
    fun _ ω ↦ ⟨g ω, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hle k.val ω)).2⟩
  have hl_bdd : ∀ n ω, BddBelow (Set.range fun k : {k : ℕ // n ≤ k} ↦ h_seq k.val ω) :=
    fun _ ω ↦ ⟨-g ω, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hle k.val ω)).1⟩
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦ Measurable.iSup fun k ↦ hmeas k.val
  have hl_meas : ∀ n, Measurable (l n) := fun n ↦ Measurable.iInf fun k ↦ hmeas k.val
  have : ∀ n : ℕ, Nonempty {k : ℕ // n ≤ k} := fun n ↦ ⟨⟨n, le_rfl⟩⟩
  have hu_anti : ∀ ω, Antitone (fun n ↦ u n ω) := fun ω _ _ hmn ↦
    ciSup_le fun k ↦ le_ciSup (hu_bdd _ ω) ⟨k.val, hmn.trans k.property⟩
  have hl_mono : ∀ ω, Monotone (fun n ↦ l n ω) := fun ω _ _ hmn ↦
    le_ciInf fun k ↦ ciInf_le (hl_bdd _ ω) ⟨k.val, hmn.trans k.property⟩
  have h_le_u : ∀ n ω, h_seq n ω ≤ u n ω := fun n ω ↦
    le_ciSup (hu_bdd n ω) ⟨n, le_rfl⟩
  have hl_le : ∀ n ω, l n ω ≤ h_seq n ω := fun n ω ↦
    ciInf_le (hl_bdd n ω) ⟨n, le_rfl⟩
  have hu_abs : ∀ n ω, |u n ω| ≤ g ω := fun n ω ↦ abs_le.mpr
    ⟨((abs_le.mp (hle n ω)).1).trans (h_le_u n ω),
      ciSup_le fun k ↦ (abs_le.mp (hle k.val ω)).2⟩
  have hl_abs : ∀ n ω, |l n ω| ≤ g ω := fun n ω ↦ abs_le.mpr
    ⟨le_ciInf fun k ↦ (abs_le.mp (hle k.val ω)).1,
      (hl_le n ω).trans (abs_le.mp (hle n ω)).2⟩
  have hu_int : ∀ n, IsChoquetIntegrable ν (u n) := fun n ↦
    IsChoquetIntegrable.of_abs_le hν hsub (hu_meas n) hg (hu_abs n)
  have hl_int : ∀ n, IsChoquetIntegrable ν (l n) := fun n ↦
    IsChoquetIntegrable.of_abs_le hν hsub (hl_meas n) hg (hl_abs n)
  have hu_tend : ∀ ω, Tendsto (fun n ↦ u n ω) atTop (𝓝 (h ω)) := fun ω ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (htend ω)) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlow : h ω - ε / 2 < u n ω := by
      have h1 := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using hN n hn)).2
      linarith [h_le_u n ω]
    have hup : u n ω ≤ h ω + ε / 2 := ciSup_le fun k ↦ by
      have h1 := (abs_sub_lt_iff.mp
        (by simpa only [Real.dist_eq] using hN k.val (hn.trans k.property))).1
      linarith
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  have hl_tend : ∀ ω, Tendsto (fun n ↦ l n ω) atTop (𝓝 (h ω)) := fun ω ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (htend ω)) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlow : h ω - ε / 2 ≤ l n ω := le_ciInf fun k ↦ by
      have h1 := (abs_sub_lt_iff.mp
        (by simpa only [Real.dist_eq] using hN k.val (hn.trans k.property))).2
      linarith
    have hup : l n ω < h ω + ε / 2 := by
      have h1 := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using hN n hn)).1
      linarith [hl_le n ω]
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  have hh_le_u : ∀ n ω, h ω ≤ u n ω := fun n ω ↦
    le_of_tendsto (hu_tend ω) (eventually_atTop.mpr ⟨n, fun m hm ↦ hu_anti ω hm⟩)
  have hl_le_h : ∀ n ω, l n ω ≤ h ω := fun n ω ↦
    ge_of_tendsto (hl_tend ω) (eventually_atTop.mpr ⟨n, fun m hm ↦ hl_mono ω hm⟩)
  have hlow_bound_fn : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, |f ω| ≤ g ω) →
      ∀ t, |choquetLowerProfile ν f t| ≤ ν {ω | -t ≤ g ω} := fun {f} hf_m hf_le t ↦ by
    rw [abs_of_nonpos (choquetLowerProfile_nonpos hν hf_m t), choquetLowerProfile_apply]
    have hA : MeasurableSet {ω | t < f ω} := measurableSet_lt measurable_const hf_m
    have hsum := hsub hA hA.compl disjoint_compl_right
    rw [union_compl_self] at hsum
    have hle_c : {ω | t < f ω}ᶜ ⊆ {ω | -t ≤ g ω} := fun ω hω ↦ by
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      exact (neg_le_neg hω).trans ((neg_le_abs (f ω)).trans (hf_le ω))
    have hmono := hν.mono hA.compl (measurableSet_le measurable_const hg.measurable) hle_c
    linarith
  have hu_lim_le : ∀ ε > 0, ∀ᶠ n in atTop,
      choquetIntegral ν (h_seq n) < choquetIntegral ν h + ε := fun ε hε ↦ by
    let δ : ℝ := ε / (2 * (ν Set.univ + 1))
    have hδ_pos : 0 < δ := by
      have hv : 0 ≤ ν Set.univ := hν.nonneg MeasurableSet.univ
      positivity
    have hδ_mul : δ * ν Set.univ ≤ ε / 2 := by
      have hv : 0 ≤ ν Set.univ := hν.nonneg MeasurableSet.univ
      have h1 : ν Set.univ ≤ ν Set.univ + 1 := le_add_of_nonneg_right zero_le_one
      calc δ * ν Set.univ ≤ δ * (ν Set.univ + 1) := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        _ = ε / 2 := by dsimp only [δ]; field_simp
    let A : ℝ → Set Ω := fun t ↦ ⋂ n, {ω | t < u n ω}
    have hA_tend : ∀ t : ℝ,
        Tendsto (fun n ↦ ν {ω | t < u n ω}) atTop (𝓝 (ν (A t))) := fun t ↦
      hcont.tendsto (fun n ↦ measurableSet_lt measurable_const (hu_meas n))
        fun _ _ hmn _ hω ↦ hω.trans_le (hu_anti _ hmn)
    have hA_sub : ∀ t : ℝ, A t ⊆ {ω | t < h ω + δ} := fun t ω hω ↦ by
      have hle_t : t ≤ h ω := ge_of_tendsto (hu_tend ω) (Filter.Eventually.of_forall fun n ↦
        (Set.mem_ofPred_eq.mp (mem_iInter.mp hω n)).le)
      rw [Set.mem_ofPred_eq]
      linarith [hδ_pos]
    have hA_meas : ∀ t : ℝ, MeasurableSet (A t) := fun t ↦
      MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (hu_meas n)
    have hA_anti : Antitone (fun t ↦ ν (A t)) := fun _ _ hst ↦
      hν.mono (hA_meas _) (hA_meas _) (iInter_mono fun n _ hω ↦ hst.trans_lt hω)
    have hup_lim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun n t ↦ choquetUpperProfile ν (u n) t) (f := fun t ↦ ν (A t))
      (bound := choquetUpperProfile ν g)
      (fun n ↦ (measurable_choquetUpperProfile hν (hu_meas n)).aestronglyMeasurable)
      hg.integrableOn_upper
      (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν (hu_meas n) t)]
        exact hν.mono (measurableSet_lt measurable_const (hu_meas n))
          (measurableSet_lt measurable_const hg.measurable)
          fun ω hω ↦ hω.trans_le ((le_abs_self _).trans (hu_abs n ω)))
      (Filter.Eventually.of_forall fun t ↦ hA_tend t)
    have hlow_lim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Iio (0 : ℝ)))
      (F := fun n t ↦ choquetLowerProfile ν (u n) t) (f := fun t ↦ ν (A t) - ν Set.univ)
      (bound := fun t ↦ ν {ω | -t ≤ g ω})
      (fun n ↦ (measurable_choquetLowerProfile hν (hu_meas n)).aestronglyMeasurable)
      (integrableOn_level_neg_le hν hg)
      (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact hlow_bound_fn (hu_meas n) (hu_abs n) t)
      (Filter.Eventually.of_forall fun t ↦ by
        simpa only [choquetLowerProfile_apply] using (hA_tend t).sub tendsto_const_nhds)
    have hA_up_int : IntegrableOn (fun t ↦ ν (A t)) (Set.Ioi (0 : ℝ)) volume :=
      (hh_int.add_const hν δ).integrableOn_upper.mono'
        hA_anti.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hν.nonneg (hA_meas t))]
          exact hν.mono (hA_meas t)
            (measurableSet_lt measurable_const (hh_int.measurable.add_const δ)) (hA_sub t))
    have hA_low_int :
        IntegrableOn (fun t ↦ ν (A t) - ν Set.univ) (Set.Iio (0 : ℝ)) volume :=
      (integrableOn_level_neg_le hν hg).mono'
        (hA_anti.measurable.sub measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by
          have hnonpos : ν (A t) - ν Set.univ ≤ 0 :=
            sub_nonpos.mpr (hν.mono (hA_meas t) MeasurableSet.univ (subset_univ _))
          rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
          have hsum := hsub (hA_meas t) (hA_meas t).compl disjoint_compl_right
          rw [union_compl_self] at hsum
          have hle_c : (A t)ᶜ ⊆ {ω | -t ≤ g ω} := fun ω hω ↦ by
            have hnot_h : ¬ t < h ω := fun hlt ↦
              hω (mem_iInter.mpr fun n ↦ hlt.trans_le (hh_le_u n ω))
            exact (neg_le_neg (not_lt.mp hnot_h)).trans
              ((neg_le_abs (h ω)).trans (le_of_tendsto (htend ω).abs
                (Filter.Eventually.of_forall fun n ↦ hle n ω)))
          have hmono := hν.mono (hA_meas t).compl (measurableSet_le measurable_const hg.measurable)
            hle_c
          linarith)
    have h_lim_le :
        (∫ t in Set.Ioi (0 : ℝ), ν (A t)) + (∫ t in Set.Iio (0 : ℝ), (ν (A t) - ν Set.univ)) ≤
          choquetIntegral ν h + ε / 2 := by
      have h1 := setIntegral_mono hA_up_int (hh_int.add_const hν δ).integrableOn_upper
        fun t ↦ hν.mono (hA_meas t)
          (measurableSet_lt measurable_const (hh_int.measurable.add_const δ)) (hA_sub t)
      have h2 := setIntegral_mono hA_low_int (hh_int.add_const hν δ).integrableOn_lower
        fun t ↦ sub_le_sub_right (hν.mono (hA_meas t)
          (measurableSet_lt measurable_const (hh_int.measurable.add_const δ)) (hA_sub t)) _
      have hconst := hh_int.choquetIntegral_add_const hν δ
      rw [choquetIntegral_eq_add_profiles hν (hh_int.measurable.add_const δ)] at hconst
      linarith
    have hu_tend_lim := hup_lim.add hlow_lim
    have hu_lt := hu_tend_lim.eventually (gt_mem_nhds (by linarith :
      (∫ t in Set.Ioi (0 : ℝ), ν (A t)) + (∫ t in Set.Iio (0 : ℝ), (ν (A t) - ν Set.univ)) <
        choquetIntegral ν h + ε))
    filter_upwards [hu_lt] with n hn
    have hmono := (hseq_int n).choquetIntegral_mono hν (hu_int n) (h_le_u n)
    rw [← choquetIntegral_eq_add_profiles hν (hu_meas n)] at hn
    exact hmono.trans_lt hn
  have hl_lim_ge : ∀ ε > 0, ∀ᶠ n in atTop,
      choquetIntegral ν h - ε < choquetIntegral ν (h_seq n) := fun ε hε ↦ by
    have hl_set_tend : ∀ t : ℝ,
        Tendsto (fun n ↦ ν {ω | t < l n ω}) atTop (𝓝 (choquetUpperProfile ν h t)) := fun t ↦ by
      have hU : (⋃ n, {ω | t < l n ω}) = {ω | t < h ω} := by
        ext ω; simp only [mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun ⟨n, hn⟩ ↦ hn.trans_le (hl_le_h n ω),
          fun hlt ↦ ((hl_tend ω).eventually (lt_mem_nhds hlt)).exists⟩
      rw [choquetUpperProfile_apply, ← hU]
      exact hcont_below.tendsto (fun n ↦ measurableSet_lt measurable_const (hl_meas n))
        fun _ _ hmn _ hω ↦ hω.trans_le (hl_mono _ hmn)
    have hup_lim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun n t ↦ choquetUpperProfile ν (l n) t) (f := choquetUpperProfile ν h)
      (bound := choquetUpperProfile ν g)
      (fun n ↦ (measurable_choquetUpperProfile hν (hl_meas n)).aestronglyMeasurable)
      hg.integrableOn_upper
      (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν (hl_meas n) t)]
        exact hν.mono (measurableSet_lt measurable_const (hl_meas n))
          (measurableSet_lt measurable_const hg.measurable)
          fun ω hω ↦ hω.trans_le ((le_abs_self _).trans (hl_abs n ω)))
      (Filter.Eventually.of_forall fun t ↦ hl_set_tend t)
    have hlow_lim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Iio (0 : ℝ)))
      (F := fun n t ↦ choquetLowerProfile ν (l n) t) (f := choquetLowerProfile ν h)
      (bound := fun t ↦ ν {ω | -t ≤ g ω})
      (fun n ↦ (measurable_choquetLowerProfile hν (hl_meas n)).aestronglyMeasurable)
      (integrableOn_level_neg_le hν hg)
      (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact hlow_bound_fn (hl_meas n) (hl_abs n) t)
      (Filter.Eventually.of_forall fun t ↦ by
        change Tendsto (fun n ↦ ν {ω | t < l n ω} - ν Set.univ) atTop
          (𝓝 (choquetUpperProfile ν h t - ν Set.univ))
        exact (hl_set_tend t).sub tendsto_const_nhds)
    have hl_tend_lim : Tendsto (fun n ↦ choquetIntegral ν (l n)) atTop
        (𝓝 (choquetIntegral ν h)) := by
      have hsum := hup_lim.add hlow_lim
      simp_rw [← choquetIntegral_eq_add_profiles hν (hl_meas _),
        ← choquetIntegral_eq_add_profiles hν hh_int.measurable] at hsum
      exact hsum
    filter_upwards [hl_tend_lim.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
    exact hn.trans_le ((hl_int n).choquetIntegral_mono hν (hseq_int n) (hl_le n))
  refine ⟨hseq_int, hh_int, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [hu_lim_le ε hε, hl_lim_ge ε hε] with n hn_up hn_low
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end DominatedConvergence

end MeasureTheory
