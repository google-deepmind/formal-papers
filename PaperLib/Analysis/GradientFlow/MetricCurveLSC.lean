/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.GradientFlow.UpperGradient
public import TauCeti.MeasureTheory.Function.CurveAction.Basic
public import TauCeti.Topology.MetricSpace.Arclength.Basic

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine

/-!
# Metric Curve Reparameterization, Upper Gradients, and Action Lower Semicontinuity

This module develops three reusable metric-curve results in the Ambrosio–Gigli–Savaré (AGS)
framework on top of `TauCeti`:

1. **Monotone AC change of variables and constant-speed `AC²` reparameterization**:
   pushing forward the speed-weighted Lebesgue measure `(volume.restrict (Ioc a b)).withDensity
   (metricDerivative γ)` along cumulative variation `variationOnFromTo γ (Icc a b) a` yields
   `volume.restrict (Ioc 0 L)`, giving an exact change-of-variables formula along
   `naturalParameterization` (`TauCeti.lintegral_comp_naturalParameterization` and
   `LowerSemicontinuous.lintegral_comp_naturalParameterization`) as well as constant-speed `AC²`
   reparameterization of arbitrary `AC` curves on `[0, 1]`
   (`TauCeti.exists_absolutelyContinuousOnInterval_curveAction_two_ne_top_of_ac`).
2. **Strong upper gradients from global slope bounds**:
   a lower semicontinuous function `g : X → ℝ≥0∞` satisfying a global quadratic-error slope
   inequality for a lower semicontinuous energy `φ : X → EReal` with `φ ≠ ⊥` is a strong
   upper gradient (`TauCeti.isStrongUpperGradient_of_global_slope_le`).
3. **Weak-topology lower semicontinuity of `curveAction` for `1 < p`**:
   both absolute continuity (`TauCeti.absolutelyContinuousOnInterval_of_edist_le_liminf`) and
   lower semicontinuity of the `p`-action (`TauCeti.curveAction_le_liminf_of_edist_le_liminf`)
   persist under mere `edist ≤ liminf edist` domination (covering weak/narrow topology limits).

## Main declarations

* `TauCeti.map_variationOnFromTo_withDensity_metricDerivative`
* `TauCeti.lintegral_comp_naturalParameterization`
* `LowerSemicontinuous.lintegral_comp_naturalParameterization`
* `TauCeti.exists_absolutelyContinuousOnInterval_curveAction_two_ne_top_of_ac`
* `TauCeti.isStrongUpperGradient_of_global_slope_le`
* `TauCeti.absolutelyContinuousOnInterval_of_edist_le_liminf`
* `TauCeti.curveAction_le_liminf_of_edist_le_liminf`

## References

* Léonard Monsaingeon, Luca Tamanini, Dmitry Vorotnikov, *The dynamical Schr\"odinger problem in
  abstract metric spaces*, arXiv:2012.12005 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace TauCeti

section ArclengthChangeOfVariables

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

private lemma continuousOn_variationOnFromTo_Icc (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hab : a ≤ b) :
    ContinuousOn (variationOnFromTo γ (Icc a b) a) (Icc a b) := by
  have hs := hγ.absolutelyContinuousOnInterval_variationOnFromTo
  rw [uIcc_of_le hab] at hs
  exact uIcc_of_le hab ▸ hs.continuousOn'

private lemma image_variationOnFromTo_Icc_pseudo (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hab : a ≤ b) :
    variationOnFromTo γ (Icc a b) a '' Icc a b = Icc 0 (eVariationOn γ (Icc a b)).toReal := by
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hs := continuousOn_variationOnFromTo_Icc hγ hab
  rw [hs.image_Icc_of_monotoneOn hab
      (variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn ha),
    variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab, inter_self]

private lemma lipschitzOnWith_naturalParameterization (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hab : a ≤ b) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  rw [← image_variationOnFromTo_Icc_pseudo hγ hab]
  exact (has_unit_speed_naturalParameterization γ hBV.locallyBoundedVariationOn
    (left_mem_Icc.2 hab)).lipschitzOnWith

private lemma withDensity_metricDerivative_Ioc (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hab : a ≤ b) {t₁ t₂ : ℝ} (ha : a ≤ t₁) (ht : t₁ ≤ t₂) (hb : t₂ ≤ b) :
    ((volume.restrict (Ioc a b)).withDensity (metricDerivative γ)) (Ioc t₁ t₂) =
      ENNReal.ofReal (variationOnFromTo γ (Icc a b) a t₂ -
        variationOnFromTo γ (Icc a b) a t₁) := by
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  have ht₁ : t₁ ∈ Icc a b := ⟨ha, ht.trans hb⟩
  have ht₂ : t₂ ∈ Icc a b := ⟨ha.trans ht, hb⟩
  have hsub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc ha hb
  have hsub_u : uIcc t₁ t₂ ⊆ uIcc a b := by simpa [uIcc_of_le ht, uIcc_of_le hab] using hsub
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc ha hb),
    ← uIoc_of_le ht, ← (hγ.mono hsub_u).eVariationOn_eq_lintegral_metricDerivative,
    uIcc_of_le ht,
    variationOnFromTo.sub_right hBV.locallyBoundedVariationOn (left_mem_Icc.2 hab) ht₂ ht₁,
    variationOnFromTo.eq_of_le _ _ ht, inter_eq_right.2 hsub,
    ENNReal.ofReal_toReal (hBV.mono hsub)]

private lemma exists_sSup_preimage_le_of_continuousOn_monotoneOn {s : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hs_cont : ContinuousOn s (Icc a b)) (hs_mono : MonotoneOn s (Icc a b))
    (hsa : s a ≤ c) (hcb : c ≤ s b) :
    ∃ t ∈ Icc a b, s t = c ∧ ∀ u ∈ Icc a b, s u ≤ c ↔ u ≤ t := by
  let A : Set ℝ := {u ∈ Icc a b | s u ≤ c}
  have hA_ne : A.Nonempty := ⟨a, left_mem_Icc.2 hab, hsa⟩
  have hA_bdd : BddAbove A := ⟨b, fun _ hu ↦ hu.1.2⟩
  let t : ℝ := sSup A
  have hat : a ≤ t := le_csSup hA_bdd ⟨left_mem_Icc.2 hab, hsa⟩
  have htb : t ≤ b := csSup_le hA_ne fun _ hu ↦ hu.1.2
  have ht_mem : t ∈ Icc a b := ⟨hat, htb⟩
  have ht_cl : t ∈ closure A := csSup_mem_closure hA_ne hA_bdd
  have hA_closed : IsClosed A := hs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have htA : t ∈ A := hA_closed.closure_eq ▸ ht_cl
  have hst_le : s t ≤ c := htA.2
  have hst_ge : c ≤ s t := by
    by_cases htb_eq : t = b
    · exact htb_eq ▸ hcb
    · have htb_lt : t < b := lt_of_le_of_ne htb htb_eq
      have hgt : ∀ u ∈ Ioc t b, c < s u := fun u hu ↦ by
        by_contra! hle
        exact hu.1.not_ge (le_csSup hA_bdd ⟨⟨hat.trans hu.1.le, hu.2⟩, hle⟩)
      have htend : Tendsto s (𝓝[Ioc t b] t) (𝓝 (s t)) :=
        (hs_cont t ht_mem).mono_left (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_left hat)))
      rw [nhdsWithin_Ioc_eq_nhdsGT htb_lt] at htend
      exact ge_of_tendsto htend
        (eventually_of_mem (Ioc_mem_nhdsGT htb_lt) fun u hu ↦ (hgt u hu).le)
  have hst : s t = c := le_antisymm hst_le hst_ge
  refine ⟨t, ht_mem, hst, fun u hu ↦
    ⟨fun hsu ↦ le_csSup hA_bdd ⟨hu, hsu⟩,
      fun hut ↦ (hs_mono hu ht_mem hut).trans_eq hst⟩⟩

/-- The pushforward of the speed-weighted Lebesgue measure `(volume.restrict (Ioc a b)).withDensity
(metricDerivative γ)` under `variationOnFromTo γ (Icc a b) a` is the Lebesgue measure restricted
to `(0, L]`, where `L = (eVariationOn γ (Icc a b)).toReal`. -/
theorem map_variationOnFromTo_withDensity_metricDerivative
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    Measure.map (variationOnFromTo γ (Icc a b) a)
        ((volume.restrict (Ioc a b)).withDensity (metricDerivative γ)) =
      volume.restrict (Ioc 0 (eVariationOn γ (Icc a b)).toReal) := by
  let s := variationOnFromTo γ (Icc a b) a
  let L := (eVariationOn γ (Icc a b)).toReal
  let μ : Measure ℝ := (volume.restrict (Ioc a b)).withDensity (metricDerivative γ)
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  have hs_cont : ContinuousOn s (Icc a b) := continuousOn_variationOnFromTo_Icc hγ hab
  have hs_mono : MonotoneOn s (Icc a b) :=
    variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn (left_mem_Icc.2 hab)
  have hsa : s a = 0 := variationOnFromTo.self _ _ _
  have hsb : s b = L := by
    dsimp [s, L]
    rw [variationOnFromTo.eq_of_le _ _ hab, inter_self]
  have hμ_Ioc {t₁ t₂ : ℝ} (ha : a ≤ t₁) (ht : t₁ ≤ t₂) (hb : t₂ ≤ b) :
      μ (Ioc t₁ t₂) = ENNReal.ofReal (s t₂ - s t₁) :=
    withDensity_metricDerivative_Ioc hγ hab ha ht hb
  have hs_ae : AEMeasurable s μ :=
    ((hs_cont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hμ_compl : μ (Ioc a b)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioc.compl,
      Measure.restrict_restrict measurableSet_Ioc.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  symm
  refine Measure.ext_of_Ioc _ _ fun c d hcd ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hs_ae measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, Set.inter_comm, Ioc_inter_Ioc, Real.volume_Ioc]
  have hμ_eq : μ (s ⁻¹' Ioc c d) = μ (s ⁻¹' Ioc c d ∩ Ioc a b) := by
    have hdiff : μ (s ⁻¹' Ioc c d \ Ioc a b) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hμ_compl
    rw [← measure_inter_add_sdiff (s ⁻¹' Ioc c d) measurableSet_Ioc, hdiff, add_zero]
  rw [hμ_eq, Set.inter_comm]
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  by_cases hd0 : d ≤ 0
  · obtain ⟨t₀, ht₀, hst₀, hle₀⟩ :=
      exists_sSup_preimage_le_of_continuousOn_monotoneOn hab hs_cont hs_mono (hsa ▸ le_rfl)
        (hsb ▸ hL0)
    have hsub : Ioc a b ∩ s ⁻¹' Ioc c d ⊆ Ioc a t₀ := fun t ⟨ht, hst⟩ ↦
      ⟨ht.1, (hle₀ t (Ioc_subset_Icc_self ht)).1 (hst.2.trans hd0)⟩
    have hμ₀ : μ (Ioc a t₀) = 0 := by
      rw [hμ_Ioc le_rfl ht₀.1 ht₀.2, hsa, hst₀, sub_self, ENNReal.ofReal_zero]
    have hle : min L d ≤ max 0 c := (min_le_right _ _).trans (hd0.trans (le_max_left _ _))
    rw [measure_mono_null hsub hμ₀, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hle)]
  push Not at hd0
  by_cases hLc : L ≤ c
  · have hempty : Ioc a b ∩ s ⁻¹' Ioc c d = ∅ := by
      ext t
      refine ⟨fun ⟨ht, hst⟩ ↦ ?_, fun ht ↦ ht.elim⟩
      have hL : s t ≤ s b := hs_mono (Ioc_subset_Icc_self ht) (right_mem_Icc.2 hab) ht.2
      exact absurd hst.1 (not_lt.2 (hL.trans (hsb ▸ hLc)))
    have hle : min L d ≤ max 0 c := (min_le_left _ _).trans (hLc.trans (le_max_right _ _))
    rw [hempty, measure_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hle)]
  push Not at hLc
  let c' := max 0 c
  let d' := min L d
  have hc'L : c' ≤ L := max_le hL0 hLc.le
  have hd'0 : 0 ≤ d' := le_min hL0 hd0.le
  by_cases hcd' : d' ≤ c'
  · have hL_eq : L = 0 := by
      rcases min_cases L d with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
        rcases max_cases (0 : ℝ) c with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
        linarith
    have hμ_ab : μ (Ioc a b) = 0 := by
      rw [hμ_Ioc le_rfl hab le_rfl, hsa, hsb, hL_eq, sub_zero, ENNReal.ofReal_zero]
    rw [measure_mono_null inter_subset_left hμ_ab, ENNReal.ofReal_of_nonpos (sub_nonpos.2 hcd')]
  push Not at hcd'
  obtain ⟨t₁, ht₁, hst₁, hle₁⟩ :=
    exists_sSup_preimage_le_of_continuousOn_monotoneOn hab hs_cont hs_mono
      (hsa ▸ le_max_left _ _) (hsb ▸ hc'L)
  obtain ⟨t₂, ht₂, hst₂, hle₂⟩ :=
    exists_sSup_preimage_le_of_continuousOn_monotoneOn hab hs_cont hs_mono
      (hsa ▸ hd'0) (hsb ▸ min_le_left _ _)
  have ht₁₂ : t₁ ≤ t₂ := (hle₂ t₁ ht₁).1 (hst₁.symm ▸ hcd'.le)
  have hμ₂ : μ (Ioc t₁ t₂) = ENNReal.ofReal (d' - c') := by
    rw [hμ_Ioc ht₁.1 ht₁₂ ht₂.2, hst₁, hst₂]
  rcases lt_or_ge c 0 with hc0 | hc0
  · have hc' : c' = 0 := max_eq_left hc0.le
    have hset : Ioc a b ∩ s ⁻¹' Ioc c d = Ioc a t₂ := by
      ext t
      refine ⟨fun ⟨ht, hst⟩ ↦ ⟨ht.1, (hle₂ t (Ioc_subset_Icc_self ht)).1 ?_⟩, ?_⟩
      · exact le_min (hsb ▸ hs_mono (Ioc_subset_Icc_self ht) (right_mem_Icc.2 hab) ht.2) hst.2
      · intro ht
        have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans ht₂.2⟩
        refine ⟨⟨ht.1, ht.2.trans ht₂.2⟩,
          ⟨hc0.trans_le (hsa ▸ hs_mono (left_mem_Icc.2 hab) htI ht.1.le),
            ((hle₂ t htI).2 ht.2).trans (min_le_right _ _)⟩⟩
    have hμ₁ : μ (Ioc a t₁) = 0 := by
      rw [hμ_Ioc le_rfl ht₁.1 ht₁.2, hsa, hst₁, hc', sub_self, ENNReal.ofReal_zero]
    rw [hset, ← Ioc_union_Ioc_eq_Ioc ht₁.1 ht₁₂,
      measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hμ₁, zero_add, hμ₂]
  · have hc' : c' = c := max_eq_right hc0
    have hset : Ioc a b ∩ s ⁻¹' Ioc c d = Ioc t₁ t₂ := by
      ext t
      refine ⟨fun ⟨ht, hst⟩ ↦ ?_, fun ht ↦ ?_⟩
      · have htI := Ioc_subset_Icc_self ht
        have hlt : t₁ < t := by
          by_contra! hle
          exact hst.1.not_ge (((hle₁ t htI).2 hle).trans_eq hc')
        exact ⟨hlt, (hle₂ t htI).1
          (le_min (hsb ▸ hs_mono htI (right_mem_Icc.2 hab) ht.2) hst.2)⟩
      · have htI : t ∈ Icc a b := ⟨ht₁.1.trans ht.1.le, ht.2.trans ht₂.2⟩
        refine ⟨⟨ht₁.1.trans_lt ht.1, ht.2.trans ht₂.2⟩, ⟨?_, ?_⟩⟩
        · by_contra! hle
          exact ht.1.not_ge ((hle₁ t htI).1 (hc' ▸ hle))
        · exact ((hle₂ t htI).2 ht.2).trans (min_le_right _ _)
    rw [hset, hμ₂]

private lemma aemeasurable_restrict_Ioc_of_lowerSemicontinuousOn
    {f : ℝ → ℝ≥0∞} {c d : ℝ} (hf : LowerSemicontinuousOn f (Icc c d)) :
    AEMeasurable f (volume.restrict (Ioc c d)) := by
  have hmeas : Measurable ((Ioc c d).indicator f) := by
    refine measurable_of_Ioi fun y ↦ ?_
    obtain ⟨u, hu_open, hu_eq⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hf y
    have hpre : (Ioc c d).indicator f ⁻¹' Ioi y = Ioc c d ∩ u := by
      ext t
      by_cases ht : t ∈ Ioc c d
      · have hti : t ∈ Icc c d := Ioc_subset_Icc_self ht
        have hiff : f t ∈ Ioi y ↔ t ∈ u := by
          simpa [ht, hti] using congrArg (t ∈ ·) hu_eq
        simp [ht, hiff]
      · simp [ht]
    rw [hpre]
    exact measurableSet_Ioc.inter hu_open.measurableSet
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [ht]

private lemma lintegral_comp_naturalParameterization_aux
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) {g : X → ℝ≥0∞}
    (hg_ae : AEMeasurable (g ∘ naturalParameterization γ (Icc a b) a)
      (volume.restrict (Ioc 0 (eVariationOn γ (Icc a b)).toReal)))
    (hg_eq : ∀ t ∈ Ioc a b,
      g (naturalParameterization γ (Icc a b) a (variationOnFromTo γ (Icc a b) a t)) = g (γ t)) :
    ∫⁻ σ in Ioc 0 (eVariationOn γ (Icc a b)).toReal,
        g (naturalParameterization γ (Icc a b) a σ) =
      ∫⁻ t in Ioc a b, g (γ t) * metricDerivative γ t := by
  let s := variationOnFromTo γ (Icc a b) a
  let η := naturalParameterization γ (Icc a b) a
  let L := (eVariationOn γ (Icc a b)).toReal
  let μ : Measure ℝ := (volume.restrict (Ioc a b)).withDensity (metricDerivative γ)
  have hmap : Measure.map s μ = volume.restrict (Ioc 0 L) :=
    map_variationOnFromTo_withDensity_metricDerivative hγ hab
  have hs_ae : AEMeasurable s μ :=
    (((continuousOn_variationOnFromTo_Icc hγ hab).mono Ioc_subset_Icc_self).aemeasurable
      measurableSet_Ioc).mono_ac (withDensity_absolutelyContinuous _ _)
  have hm_ae : AEMeasurable (metricDerivative γ) (volume.restrict (Ioc a b)) := by
    simpa [uIoc_of_le hab] using hγ.aemeasurable_metricDerivative
  have hm_fin : ∀ᵐ t ∂volume.restrict (Ioc a b), metricDerivative γ t < ∞ := by
    refine ae_lt_top' hm_ae ?_
    simpa [uIoc_of_le hab] using hγ.lintegral_metricDerivative_lt_top.ne
  calc
    ∫⁻ σ in Ioc 0 L, g (η σ) = ∫⁻ σ, g (η σ) ∂Measure.map s μ := by rw [hmap]
    _ = ∫⁻ t, g (η (s t)) ∂μ := lintegral_map' (hmap ▸ hg_ae) hs_ae
    _ = ∫⁻ t in Ioc a b, metricDerivative γ t * g (η (s t)) :=
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hm_ae hm_fin _
    _ = ∫⁻ t in Ioc a b, g (γ t) * metricDerivative γ t :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hg_eq t ht, mul_comm]

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- Change of variables along `naturalParameterization` for an `AEMeasurable` integrand on
`(0, L]`. -/
theorem lintegral_comp_naturalParameterization_of_aemeasurable
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) {g : X → ℝ≥0∞}
    (hg : AEMeasurable (g ∘ naturalParameterization γ (Icc a b) a)
      (volume.restrict (Ioc 0 (eVariationOn γ (Icc a b)).toReal))) :
    ∫⁻ σ in Ioc 0 (eVariationOn γ (Icc a b)).toReal,
        g (naturalParameterization γ (Icc a b) a σ) =
      ∫⁻ t in Ioc a b, g (γ t) * metricDerivative γ t := by
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  refine lintegral_comp_naturalParameterization_aux hγ hab hg fun t ht ↦ ?_
  rw [hBV.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
    (left_mem_Icc.2 hab) (Ioc_subset_Icc_self ht)]

/-- Change of variables along `naturalParameterization` for a measurable composition `g ∘ η`. -/
theorem lintegral_comp_naturalParameterization
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) {g : X → ℝ≥0∞}
    (hg : Measurable (g ∘ naturalParameterization γ (Icc a b) a)) :
    ∫⁻ σ in Ioc 0 (eVariationOn γ (Icc a b)).toReal,
        g (naturalParameterization γ (Icc a b) a σ) =
      ∫⁻ t in Ioc a b, g (γ t) * metricDerivative γ t :=
  lintegral_comp_naturalParameterization_of_aemeasurable hγ hab hg.aemeasurable

end MetricSpace

section LowerSemicontinuousChangeOfVariables

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

private lemma eq_of_lowerSemicontinuous_of_edist_eq_zero {g : X → ℝ≥0∞}
    (hg : LowerSemicontinuous g) {x y : X} (hxy : edist x y = 0) : g x = g y := by
  have hle (u v : X) (huv : edist u v = 0) : g u ≤ g v := by
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hg.isOpen_preimage b).mem_nhds hb)
    have hdist : dist v u = 0 := by rw [dist_comm, dist_edist, huv, ENNReal.toReal_zero]
    exact hball (by simpa [Metric.mem_ball, hdist] using hr)
  exact le_antisymm (hle x y hxy) (hle y x (edist_comm x y ▸ hxy))

/-- Change of variables along `naturalParameterization` for any lower semicontinuous integrand
`g : X → ℝ≥0∞` on a pseudometric space. -/
theorem _root_.LowerSemicontinuous.lintegral_comp_naturalParameterization
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    ∫⁻ σ in Ioc 0 (eVariationOn γ (Icc a b)).toReal,
        g (naturalParameterization γ (Icc a b) a σ) =
      ∫⁻ t in Ioc a b, g (γ t) * metricDerivative γ t := by
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  have hη_cont : ContinuousOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
    (lipschitzOnWith_naturalParameterization hγ hab).continuousOn
  refine lintegral_comp_naturalParameterization_aux hγ hab
    (aemeasurable_restrict_Ioc_of_lowerSemicontinuousOn
      ((hg.lowerSemicontinuousOn univ).comp hη_cont (mapsTo_univ _ _))) fun t ht ↦ ?_
  exact eq_of_lowerSemicontinuous_of_edist_eq_zero hg
    (edist_naturalParameterization_eq_zero hBV.locallyBoundedVariationOn
      (left_mem_Icc.2 hab) (Ioc_subset_Icc_self ht))

end LowerSemicontinuousChangeOfVariables

section ConstantSpeedReparameterization

variable {X : Type*} [PseudoMetricSpace X]

/-- Every absolutely continuous curve `γ` on `[0, 1]` admits a constant-speed reparameterization
`γ'` with the same endpoints `γ' 0 = γ 0`, `γ' 1 = γ 1`,
`AbsolutelyContinuousOnInterval γ' 0 1`, and
`curveAction 2 γ' 0 1 ≤ eVariationOn γ (Icc 0 1) ^ 2`. -/
theorem exists_absolutelyContinuousOnInterval_curveAction_two_le_eVariationOn_sq
    {γ : ℝ → X} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∃ γ' : ℝ → X, γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧
      AbsolutelyContinuousOnInterval γ' 0 1 ∧
      curveAction 2 γ' 0 1 ≤ eVariationOn γ (Icc 0 1) ^ 2 := by
  let L : ℝ := (eVariationOn γ (Icc 0 1)).toReal
  let η : ℝ → X := naturalParameterization γ (Icc 0 1) 0
  let γ' : ℝ → X := fun t ↦ if t = 0 then γ 0 else if t = 1 then γ 1 else η (L * t)
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le zero_le_one] at hBV
  have hed : ∀ t, edist (γ' t) (η (L * t)) = 0 := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [γ', ↓reduceIte, mul_zero]
      rw [edist_comm]
      simpa [variationOnFromTo.self] using edist_naturalParameterization_eq_zero
        hBV.locallyBoundedVariationOn (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [γ', ht0, ↓reduceIte, mul_one]
        rw [edist_comm]
        have hvar : variationOnFromTo γ (Icc 0 1) 0 1 = L := by
          dsimp [L]
          rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
        simpa [hvar] using edist_naturalParameterization_eq_zero hBV.locallyBoundedVariationOn
          (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      · simp [γ', ht0, ht1]
  have hed_eq (s t : ℝ) : edist (γ' s) (γ' t) = edist (η (L * s)) (η (L * t)) :=
    le_antisymm
      ((edist_triangle4 (γ' s) (η (L * s)) (η (L * t)) (γ' t)).trans_eq
        (by rw [hed s, edist_comm (η (L * t)), hed t, zero_add, add_zero]))
      ((edist_triangle4 (η (L * s)) (γ' s) (γ' t) (η (L * t))).trans_eq
        (by rw [edist_comm (η (L * s)), hed s, hed t, zero_add, add_zero]))
  have hη_lip := lipschitzOnWith_naturalParameterization hγ zero_le_one
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  let K : ℝ≥0 := ⟨L, hL_nn⟩
  have hγ'_lip : LipschitzOnWith K γ' (Icc 0 1) := by
    intro s hs t ht
    have hsL : L * s ∈ Icc 0 L := ⟨mul_nonneg hL_nn hs.1, mul_le_of_le_one_right hL_nn hs.2⟩
    have htL : L * t ∈ Icc 0 L := ⟨mul_nonneg hL_nn ht.1, mul_le_of_le_one_right hL_nn ht.2⟩
    rw [hed_eq s t]
    calc edist (η (L * s)) (η (L * t)) ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist (L * s) (L * t) :=
          hη_lip hsL htL
      _ = (K : ℝ≥0∞) * edist s t := by
        simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg hL_nn, ENNReal.ofReal_mul hL_nn, ENNReal.ofReal_eq_coe_nnreal hL_nn]
        rfl
  have hγ'_ac : AbsolutelyContinuousOnInterval γ' 0 1 := by
    rw [← uIcc_of_le zero_le_one] at hγ'_lip
    exact hγ'_lip.absolutelyContinuousOnInterval
  refine ⟨γ', by simp [γ'], by simp [γ'], hγ'_ac, ?_⟩
  have hae : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), metricDerivative γ' t ≤ K := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ hγ'_lip.metricDerivative_le (Icc_mem_nhds ht.1 ht.2)
  calc curveAction 2 γ' 0 1 = ∫⁻ t in Ioc 0 1, metricDerivative γ' t ^ (2 : ℝ) := by
        rw [curveAction_def, uIoc_of_le zero_le_one]
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (K : ℝ≥0∞) ^ (2 : ℝ) :=
        lintegral_mono_ae (hae.mono fun t ht ↦ ENNReal.rpow_le_rpow ht (by norm_num))
    _ = (K : ℝ≥0∞) ^ (2 : ℝ) := by simp [Real.volume_Ioc]
    _ = eVariationOn γ (Icc 0 1) ^ 2 := by
        rw [ENNReal.rpow_two,
          show (K : ℝ≥0∞) = ENNReal.ofReal L from (ENNReal.ofReal_eq_coe_nnreal hL_nn).symm,
          ENNReal.ofReal_toReal hBV]

/-- Every absolutely continuous curve `γ` on `[0, 1]` admits an `AC²` reparameterization `γ'`
with the same endpoints `γ' 0 = γ 0` and `γ' 1 = γ 1`. -/
theorem exists_absolutelyContinuousOnInterval_curveAction_two_ne_top_of_ac
    {γ : ℝ → X} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∃ γ' : ℝ → X, γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧
      AbsolutelyContinuousOnInterval γ' 0 1 ∧ curveAction 2 γ' 0 1 ≠ ∞ := by
  obtain ⟨γ', h0, h1, hAC, hle⟩ :=
    exists_absolutelyContinuousOnInterval_curveAction_two_le_eVariationOn_sq hγ
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le zero_le_one] at hBV
  exact ⟨γ', h0, h1, hAC, ne_top_of_le_ne_top (ENNReal.pow_ne_top hBV) hle⟩

end ConstantSpeedReparameterization

end ArclengthChangeOfVariables

section StrongUpperGradientGlobalSlope

variable {X : Type*} [MetricSpace X]

private lemma setLIntegral_Ioc_eq_sum_translate {f : ℝ → ℝ≥0∞} {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N)
    (hf : ∀ k ∈ Finset.range N,
      AEMeasurable (fun τ ↦ f (τ + k * (L / N))) (volume.restrict (Ioc 0 (L / N)))) :
    ∫⁻ τ in Ioc 0 (L / N), ∑ k ∈ Finset.range N, f (τ + k * (L / N)) =
      ∫⁻ σ in Ioc 0 L, f σ := by
  have hh : 0 < L / N := div_pos hL (Nat.cast_pos.2 hN)
  have hsum_int :
      ∫⁻ τ in Ioc 0 (L / N), ∑ k ∈ Finset.range N, f (τ + k * (L / N)) =
        ∑ k ∈ Finset.range N, ∫⁻ τ in Ioc 0 (L / N), f (τ + k * (L / N)) :=
    lintegral_finsetSum' _ hf
  have hcell (k : ℕ) :
      ∫⁻ τ in Ioc 0 (L / N), f (τ + k * (L / N)) =
        ∫⁻ σ in Ioc (k * (L / N)) ((k + 1) * (L / N)), f σ := by
    have heq := setLIntegral_comp_mul_add_uIoc f (c := 1) one_ne_zero (k * (L / N)) 0 (L / N)
    simp only [one_mul, abs_one, inv_one, ENNReal.ofReal_one, zero_add,
      uIoc_of_le hh.le] at heq
    rw [uIoc_of_le (by linarith : (k : ℝ) * (L / N) ≤ L / N + k * (L / N))] at heq
    rwa [show L / N + (k : ℝ) * (L / N) = ((k : ℝ) + 1) * (L / N) by ring] at heq
  have hcollapse (n : ℕ) :
      ∑ k ∈ Finset.range n, ∫⁻ σ in Ioc (k * (L / N)) ((k + 1) * (L / N)), f σ =
        ∫⁻ σ in Ioc 0 (n * (L / N)), f σ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc
          (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc (mul_nonneg (Nat.cast_nonneg n) hh.le)
          (by linarith : (n : ℝ) * (L / N) ≤ (n + 1) * (L / N)),
        Nat.cast_succ]
  rw [hsum_int]
  simp_rw [hcell]
  rw [hcollapse N]
  have hNL : (N : ℝ) * (L / N) = L := mul_div_cancel₀ L (Nat.cast_pos.2 hN).ne'
  rw [hNL]

private lemma exists_grid_shift_lintegral_lt {f : ℝ → ℝ≥0∞} {L I : ℝ≥0∞} {N : ℕ}
    (hL0 : 0 < L) (hLtop : L ≠ ∞) (hI : I ≠ ∞) (hN : 0 < N)
    (hint : ∫⁻ τ in Ioc 0 (L.toReal / N),
      ∑ k ∈ Finset.range N, f (τ + k * (L.toReal / N)) = I) :
    ∃ τ ∈ Ioc 0 (L.toReal / N),
      ENNReal.ofReal (L.toReal / N) * ∑ k ∈ Finset.range N, f (τ + k * (L.toReal / N)) <
        I + (N : ℝ≥0∞)⁻¹ := by
  let h : ℝ := L.toReal / N
  let H : ℝ≥0∞ := ENNReal.ofReal h
  let F : ℝ → ℝ≥0∞ := fun τ ↦ H * ∑ k ∈ Finset.range N, f (τ + k * h)
  have hL_pos : 0 < L.toReal := ENNReal.toReal_pos hL0.ne' hLtop
  have hh : 0 < h := div_pos hL_pos (Nat.cast_pos.2 hN)
  have hH0 : 0 < H := ENNReal.ofReal_pos.2 hh
  have hHtop : H ≠ ∞ := ENNReal.ofReal_ne_top
  have hF_int : ∫⁻ τ in Ioc 0 h, F τ = H * I := by
    simp only [F]
    rw [lintegral_const_mul' _ _ hHtop, hint]
  by_contra! hge
  have h_le : H * (I + (N : ℝ≥0∞)⁻¹) ≤ H * I := by
    calc H * (I + (N : ℝ≥0∞)⁻¹) = ∫⁻ _ in Ioc 0 h, (I + (N : ℝ≥0∞)⁻¹) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ τ in Ioc 0 h, F τ :=
          setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦ hge τ hτ
      _ = H * I := hF_int
  have h_lt : H * I < H * (I + (N : ℝ≥0∞)⁻¹) := by
    rw [mul_add]
    refine ENNReal.lt_add_right (ENNReal.mul_ne_top hHtop hI) ?_
    exact (ENNReal.mul_pos hH0.ne' (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N))).ne'
  exact (h_lt.trans_le h_le).false

private lemma isStrongUpperGradient_grid_step {φ : X → EReal} {g : X → ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (hbot : ∀ x, φ x ≠ ⊥) (hg : LowerSemicontinuous g)
    (hdom : ∀ x, g x ≠ ∞ → φ x ≠ ⊤)
    (hglobal : ∀ x y : X, g x ≠ ∞ → φ y ≠ ⊤ →
      (φ x).toReal - (φ y).toReal ≤ (g x).toReal * dist x y + C * dist x y ^ 2)
    {η : ℝ → X} {L : ℝ} {I : ℝ≥0∞} {N : ℕ}
    (hL_pos : 0 < L) (hI : I ≠ ∞) (hN : 0 < N)
    (hη_lip : LipschitzOnWith 1 η (Icc 0 L)) (hηL_top : φ (η L) ≠ ⊤)
    (hI_nat : ∫⁻ σ in Ioc 0 L, (g ∘ η) σ = I) :
    ∃ τ ∈ Ioc 0 (L / N), φ (η τ) ≤ φ (η L) + (I : EReal) +
      (((N : ℝ)⁻¹ + C * L * (L / N) : ℝ) : EReal) := by
  let h : ℝ := L / N
  have hh : 0 < h := div_pos hL_pos (Nat.cast_pos.2 hN)
  have hNL : (N : ℝ) * h = L := mul_div_cancel₀ L (Nat.cast_pos.2 hN).ne'
  have h_lsc_η : LowerSemicontinuousOn (g ∘ η) (Icc 0 L) :=
    (hg.lowerSemicontinuousOn univ).comp hη_lip.continuousOn (mapsTo_univ _ _)
  have hmaps_shift {k : ℕ} (hk : k < N) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτh : τ ≤ h) :
      τ + k * h ∈ Icc 0 L := by
    refine ⟨add_nonneg hτ₀ (mul_nonneg (Nat.cast_nonneg k) hh.le), ?_⟩
    have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    nlinarith
  have hae_k : ∀ k ∈ Finset.range N,
      AEMeasurable (fun τ ↦ (g ∘ η) (τ + k * h)) (volume.restrict (Ioc 0 h)) := fun k hk ↦
    aemeasurable_restrict_Ioc_of_lowerSemicontinuousOn
      (h_lsc_η.comp (continuous_id.add continuous_const).continuousOn
        fun τ hτ ↦ hmaps_shift (Finset.mem_range.1 hk) hτ.1 hτ.2)
  have hsum_I : ∫⁻ τ in Ioc 0 h, ∑ k ∈ Finset.range N, (g ∘ η) (τ + k * h) = I := by
    rw [setLIntegral_Ioc_eq_sum_translate hL_pos hN hae_k, hI_nat]
  obtain ⟨τ, hτ, hF_lt⟩ := exists_grid_shift_lintegral_lt (f := g ∘ η)
    (L := ENNReal.ofReal L) (I := I) (ENNReal.ofReal_pos.2 hL_pos) ENNReal.ofReal_ne_top hI hN
    (by simpa [ENNReal.toReal_ofReal hL_pos.le] using hsum_I)
  rw [ENNReal.toReal_ofReal hL_pos.le] at hτ hF_lt
  have hg_ne_top : ∀ k ∈ Finset.range N, g (η (τ + k * h)) ≠ ∞ := fun k hk htop ↦ by
    have hF_ne_top : ENNReal.ofReal h * ∑ j ∈ Finset.range N, g (η (τ + j * h)) ≠ ∞ :=
      (lt_trans hF_lt (ENNReal.add_lt_top.2
        ⟨lt_top_iff_ne_top.2 hI, ENNReal.inv_lt_top.2 (Nat.cast_pos.2 hN)⟩)).ne
    exact hF_ne_top (by
      rw [ENNReal.sum_eq_top.2 ⟨k, hk, htop⟩, ENNReal.mul_top (ENNReal.ofReal_pos.2 hh).ne'])
  let p : ℕ → ℝ := fun k ↦ if k < N then τ + k * h else L
  have hp_mem : ∀ k ≤ N, p k ∈ Icc 0 L := fun k hk ↦ by
    by_cases hkn : k < N
    · simpa [p, hkn] using hmaps_shift hkn hτ.1.le hτ.2
    · simpa [p, hkn] using right_mem_Icc.2 hL_pos.le
  have hp_dist : ∀ k ∈ Finset.range N, dist (η (p k)) (η (p (k + 1))) ≤ h := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.1 hk
    have hed := hη_lip (hp_mem k hk_lt.le) (hp_mem (k + 1) hk_lt)
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq] at hed
    refine ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 hed).trans ?_
    by_cases hk1 : k + 1 < N
    · simp only [p, hk_lt, hk1, ↓reduceIte, Nat.cast_succ]
      rw [show τ + k * h - (τ + (k + 1) * h) = -h by ring, abs_neg, abs_of_pos hh]
    · have hkN : (k : ℝ) + 1 = N := by exact_mod_cast le_antisymm hk_lt (Nat.le_of_not_lt hk1)
      simp only [p, hk_lt, hk1, ↓reduceIte]
      have hsub : L - (τ + k * h) = h - τ := by rw [← hNL, ← hkN]; ring
      rw [abs_sub_comm, hsub, abs_of_nonneg (by linarith [hτ.2])]
      linarith [hτ.1]
  have hp_top : ∀ k ≤ N, φ (η (p k)) ≠ ⊤ := fun k hk ↦ by
    by_cases hkn : k < N
    · simpa [p, hkn] using hdom _ (hg_ne_top k (Finset.mem_range.2 hkn))
    · simpa [p, hkn] using hηL_top
  have htele : (φ (η (p 0))).toReal - (φ (η (p N))).toReal ≤
      ∑ k ∈ Finset.range N, ((g (η (p k))).toReal * h + C * h ^ 2) := by
    calc (φ (η (p 0))).toReal - (φ (η (p N))).toReal
        = ∑ k ∈ Finset.range N, ((φ (η (p k))).toReal - (φ (η (p (k + 1)))).toReal) := by
          rw [Finset.sum_range_sub' (fun k ↦ (φ (η (p k))).toReal) N]
      _ ≤ ∑ k ∈ Finset.range N, ((g (η (p k))).toReal * dist (η (p k)) (η (p (k + 1))) +
            C * dist (η (p k)) (η (p (k + 1))) ^ 2) :=
          Finset.sum_le_sum fun k hk ↦
            hglobal _ _ (by simpa [p, Finset.mem_range.1 hk] using hg_ne_top k hk)
              (hp_top (k + 1) (Finset.mem_range.1 hk))
      _ ≤ ∑ k ∈ Finset.range N, ((g (η (p k))).toReal * h + C * h ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ by have hd := hp_dist k hk; gcongr
  have hF_real : (ENNReal.ofReal h * ∑ k ∈ Finset.range N, g (η (τ + k * h))).toReal ≤
      I.toReal + (N : ℝ)⁻¹ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hI, (ENNReal.inv_lt_top.2 (Nat.cast_pos.2 hN)).ne⟩) hF_lt.le
    rwa [ENNReal.toReal_add hI (ENNReal.inv_lt_top.2 (Nat.cast_pos.2 hN)).ne,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN),
      ENNReal.toReal_ofReal (inv_nonneg.2 (Nat.cast_nonneg N))] at h1
  have hsum_g : ∑ k ∈ Finset.range N, (g (η (p k))).toReal * h =
      (ENNReal.ofReal h * ∑ k ∈ Finset.range N, g (η (τ + k * h))).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le, ENNReal.toReal_sum hg_ne_top,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [p, Finset.mem_range.1 hk, ↓reduceIte]
    ring
  have hC_term : ∑ _k ∈ Finset.range N, C * h ^ 2 = C * L * h := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (N : ℝ) * (C * h ^ 2) = C * ((N : ℝ) * h) * h := by ring
      _ = C * L * h := by rw [hNL]
  have hreal_ineq : (φ (η τ)).toReal ≤
      (φ (η L)).toReal + I.toReal + ((N : ℝ)⁻¹ + C * L * (L / N)) := by
    have hp0 : p 0 = τ := by simp [p, hN]
    have hpN : p N = L := by simp [p]
    rw [Finset.sum_add_distrib, hsum_g, hC_term] at htele
    rw [hp0, hpN] at htele
    linarith
  refine ⟨τ, hτ, ?_⟩
  have hτ_top : φ (η τ) ≠ ⊤ := (show p 0 = τ by simp [p, hN]) ▸ hp_top 0 hN.le
  rw [← EReal.coe_toReal hτ_top (hbot _), ← EReal.coe_toReal hηL_top (hbot _),
    ← EReal.coe_ennreal_toReal hI, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal_ineq

/-- If `φ : X → EReal` and `g : X → ℝ≥0∞` are lower semicontinuous, `φ` never takes
`⊥`, `φ` is finite wherever `g` is finite, and for some `C ≥ 0` the global slope inequality
`(φ x).toReal - (φ y).toReal ≤ (g x).toReal * dist x y + C * dist x y ^ 2` holds whenever
`g x ≠ ∞` and `φ y ≠ ⊤`, then `g` is a strong upper gradient of `φ`. -/
theorem isStrongUpperGradient_of_global_slope_le {φ : X → EReal} {g : X → ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (hφ : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    (hg : LowerSemicontinuous g) (hdom : ∀ x, g x ≠ ∞ → φ x ≠ ⊤)
    (hglobal : ∀ x y : X, g x ≠ ∞ → φ y ≠ ⊤ →
      (φ x).toReal - (φ y).toReal ≤ (g x).toReal * dist x y + C * dist x y ^ 2) :
    IsStrongUpperGradient φ g := by
  rw [isStrongUpperGradient_iff]
  intro γ a b hγ
  wlog hab : a ≤ b generalizing γ a b
  · have hγ_rev : AbsolutelyContinuousOnInterval γ (-1 * -a + 0) (-1 * -b + 0) := by
      simpa using hγ
    have hneg := this (a := -a) (b := -b) (γ := fun t ↦ γ (-t))
      (by simpa using hγ_rev.comp_mul_add) (by linarith)
    have heq := setLIntegral_comp_mul_add_uIoc (fun t ↦ g (γ t) * metricDerivative γ t)
      (c := -1) (by norm_num) 0 (-a) (-b)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, add_zero,
      one_mul, neg_neg] at heq
    have hmd : (fun t ↦ g (γ (-t)) * metricDerivative (fun s ↦ γ (-s)) t) =
        fun t ↦ g (γ (-t)) * metricDerivative γ (-t) := by
      ext t
      have := metricDerivative_comp_mul_add γ (-1) 0 t
      simp only [neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, add_zero, one_mul] at this
      rw [this]
    simpa only [neg_neg, hmd, heq, uIoc_comm a b] using hneg
  set I := ∫⁻ r in Ι a b, g (γ r) * metricDerivative γ r
  by_cases hI : I = ∞
  · rw [hI, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hbot _)]
    exact le_top
  by_cases hb_top : φ (γ b) = ⊤
  · rw [hb_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top
  let L : ℝ := (eVariationOn γ (Icc a b)).toReal
  let η : ℝ → X := naturalParameterization γ (Icc a b) a
  have hBV := hγ.boundedVariationOn'
  rw [uIcc_of_le hab] at hBV
  have hη0 : η 0 = γ a :=
    hBV.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.2 hab)
  have hηL : η L = γ b := hBV.naturalParameterization_toReal_eVariationOn hab
  by_cases hL0 : L = 0
  · have h_eq : γ a = γ b := by rw [← hη0, ← hηL, hL0]
    rw [h_eq]
    exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  have hL_pos : 0 < L := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hL0)
  have hη_lip : LipschitzOnWith 1 η (Icc 0 L) := lipschitzOnWith_naturalParameterization hγ hab
  have hI_nat : ∫⁻ σ in Ioc 0 L, (g ∘ η) σ = I := by
    simpa [I, uIoc_of_le hab] using hg.lintegral_comp_naturalParameterization hγ hab
  choose τ hτ_mem hτ_le using fun n : ℕ ↦
    isStrongUpperGradient_grid_step hC hbot hg hdom hglobal hL_pos hI (Nat.succ_pos n)
      hη_lip (hηL.symm ▸ hb_top) hI_nat
  have hτ_tendsto : Tendsto τ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      (fun n ↦ (hτ_mem n).1.le) (fun n ↦ (hτ_mem n).2)
  have hτ_nhds : Tendsto τ atTop (𝓝[Icc 0 L] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tendsto <|
      Eventually.of_forall fun n ↦ ⟨(hτ_mem n).1.le, (hτ_mem n).2.trans
        (div_le_self hL_pos.le (by exact_mod_cast Nat.succ_pos n))⟩
  have hη_tendsto : Tendsto (fun n ↦ η (τ n)) atTop (𝓝 (γ a)) := by
    rw [← hη0]
    exact (hη_lip.continuousOn 0 (left_mem_Icc.2 hL_pos.le)).tendsto.comp hτ_nhds
  have hlsc_lim : φ (γ a) ≤ liminf (fun n ↦ φ (η (τ n))) atTop :=
    (hφ.le_liminf (γ a)).trans (liminf_le_liminf_of_le hη_tendsto)
  have h_err_tendsto : Tendsto (fun n : ℕ ↦ φ (γ b) + (I : EReal) +
      ((((n + 1 : ℕ) : ℝ)⁻¹ + C * L * (L / ((n + 1 : ℕ) : ℝ)) : ℝ) : EReal))
      atTop (𝓝 (φ (γ b) + (I : EReal))) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hdiv : Tendsto (fun n : ℕ ↦ C * L * (L / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C * L)).mul
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hcoe := (continuous_coe_real_ereal.tendsto ((φ (γ b)).toReal + I.toReal)).comp
      (by simpa using tendsto_const_nhds.add (hinv.add hdiv))
    rw [← EReal.coe_toReal hb_top (hbot _), ← EReal.coe_ennreal_toReal hI, ← EReal.coe_add]
    refine hcoe.congr fun n ↦ ?_
    simp [← EReal.coe_add, add_assoc]
  exact hlsc_lim.trans
    ((liminf_le_liminf (Eventually.of_forall fun n ↦ by simpa [hηL] using hτ_le n)).trans_eq
      h_err_tendsto.liminf_eq)

end StrongUpperGradientGlobalSlope

section WeakTopologyCurveActionLSC

variable {X : Type*} [PseudoMetricSpace X] {p : ℝ} {γ : ℝ → X} {a b : ℝ} {ι : Type*}
  {l : Filter ι} {γs : ι → ℝ → X}

private lemma ennreal_le_liminf_add {α : Type*} (l : Filter α) (u v : α → ℝ≥0∞) :
    liminf u l + liminf v l ≤ liminf (fun i ↦ u i + v i) l := by
  have hu : Nonempty {a : ℝ≥0∞ // ∀ᶠ i in l, a ≤ u i} :=
    ⟨⟨0, Eventually.of_forall fun _ ↦ zero_le⟩⟩
  have hv : Nonempty {b : ℝ≥0∞ // ∀ᶠ i in l, b ≤ v i} :=
    ⟨⟨0, Eventually.of_forall fun _ ↦ zero_le⟩⟩
  rw [liminf_eq, liminf_eq, sSup_eq_iSup', sSup_eq_iSup', ENNReal.iSup_add]
  refine iSup_le fun a ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun b ↦ ?_
  exact le_liminf_of_le (by isBoundedDefault)
    ((a.property.and b.property).mono fun _ h ↦ add_le_add h.1 h.2)

private lemma sum_liminf_le_liminf_sum {α : Type*} (l : Filter α) {ι : Type*} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) :
    ∑ j ∈ s, liminf (fun i ↦ f j i) l ≤ liminf (fun i ↦ ∑ j ∈ s, f j i) l := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    calc liminf (fun i ↦ f j i) l + ∑ k ∈ s, liminf (fun i ↦ f k i) l
        ≤ liminf (fun i ↦ f j i) l + liminf (fun i ↦ ∑ k ∈ s, f k i) l :=
          add_le_add_right ih _
      _ ≤ liminf (fun i ↦ f j i + ∑ k ∈ s, f k i) l := ennreal_le_liminf_add l _ _
      _ = liminf (fun i ↦ ∑ k ∈ insert j s, f k i) l := by
          simp_rw [Finset.sum_insert hjs]

private lemma rpow_liminf_le_liminf_rpow {α : Type*} (l : Filter α) (f : α → ℝ≥0∞)
    (hp : 0 ≤ p) :
    liminf f l ^ p ≤ liminf (fun i ↦ f i ^ p) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  · exact (Monotone.map_liminf_of_continuousAt (fun _ _ h ↦ ENNReal.rpow_le_rpow h hp) f
      ENNReal.continuous_rpow_const.continuousAt).le

/-- Weak-topology absolute continuity criterion for `1 < p`: if curves `γs i` are eventually
absolutely continuous on `[a, b]` with `liminf A_p(γs i) < ∞`, and `γ` is dominated pairwise in
distance by `edist (γ s) (γ t) ≤ liminf (edist (γs i s) (γs i t))`, then `γ` is absolutely
continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_edist_le_liminf (hp : 1 < p)
    (hγs : ∀ᶠ i in l, AbsolutelyContinuousOnInterval (γs i) a b)
    (hedist : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      edist (γ s) (γ t) ≤ liminf (fun i ↦ edist (γs i s) (γs i t)) l)
    (hA : liminf (fun i ↦ curveAction p (γs i) a b) l ≠ ∞) :
    AbsolutelyContinuousOnInterval γ a b := by
  obtain ⟨C, hAC, hC⟩ := exists_between (lt_top_iff_ne_top.2 hA)
  have hfreq : ∃ᶠ i in l, curveAction p (γs i) a b < C :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hAC
  let l' : Filter ι := l ⊓ 𝓟 {i | AbsolutelyContinuousOnInterval (γs i) a b ∧
    curveAction p (γs i) a b < C}
  have hl'_neBot : l'.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    exact fun U hU ↦ (hfreq.and_eventually (hγs.and hU)).exists.elim fun i hi ↦
      ⟨i, hi.2.2, ⟨hi.2.1, hi.1⟩⟩
  have hl'_le : l' ≤ l := inf_le_left
  refine absolutelyContinuousOnInterval_of_sum_edist_rpow_le hp hC.ne ?_
  rintro ⟨k, I⟩ hE
  have hsum_le : ∑ j ∈ Finset.range k, edist (γ (I j).1) (γ (I j).2) ≤
      liminf (fun i ↦ ∑ j ∈ Finset.range k, edist (γs i (I j).1) (γs i (I j).2)) l' := by
    calc ∑ j ∈ Finset.range k, edist (γ (I j).1) (γ (I j).2)
        ≤ ∑ j ∈ Finset.range k, liminf (fun i ↦ edist (γs i (I j).1) (γs i (I j).2)) l :=
          Finset.sum_le_sum fun j hj ↦ hedist _ (hE.1 j hj).1 _ (hE.1 j hj).2
      _ ≤ ∑ j ∈ Finset.range k, liminf (fun i ↦ edist (γs i (I j).1) (γs i (I j).2)) l' :=
          Finset.sum_le_sum fun j _ ↦ liminf_le_liminf_of_le hl'_le
      _ ≤ liminf (fun i ↦ ∑ j ∈ Finset.range k, edist (γs i (I j).1) (γs i (I j).2)) l' :=
          sum_liminf_le_liminf_sum l' (Finset.range k) _
  calc (∑ j ∈ Finset.range k, edist (γ (I j).1) (γ (I j).2)) ^ p
      ≤ (liminf (fun i ↦
            ∑ j ∈ Finset.range k, edist (γs i (I j).1) (γs i (I j).2)) l') ^ p :=
        ENNReal.rpow_le_rpow hsum_le (by linarith)
    _ ≤ liminf (fun i ↦
          (∑ j ∈ Finset.range k, edist (γs i (I j).1) (γs i (I j).2)) ^ p) l' :=
        rpow_liminf_le_liminf_rpow l' _ (by linarith)
    _ ≤ volume (⋃ j ∈ Finset.range k, Ι (I j).1 (I j).2) ^ (p - 1) * C := by
        refine liminf_le_of_frequently_le' ?_
        have hev : ∀ᶠ i in l',
            AbsolutelyContinuousOnInterval (γs i) a b ∧ curveAction p (γs i) a b < C :=
          mem_inf_of_right (mem_principal_self _)
        refine (hev.mono fun i hi ↦ ?_).frequently
        have hbound : (∑ j ∈ Finset.range k, edist (γs i (I j).1) (γs i (I j).2)) ^ p ≤
            volume (⋃ j ∈ Finset.range k, Ι (I j).1 (I j).2) ^ (p - 1) *
              curveAction p (γs i) a b := by
          set U := ⋃ j ∈ Finset.range k, Ι (I j).1 (I j).2
          calc (∑ j ∈ Finset.range k, edist (γs i (I j).1) (γs i (I j).2)) ^ p
              ≤ (∑ j ∈ Finset.range k, ∫⁻ r in Ι (I j).1 (I j).2,
                  metricDerivative (γs i) r) ^ p :=
                ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j hj ↦
                  hi.1.edist_le_lintegral_metricDerivative (hE.1 j hj).1 (hE.1 j hj).2)
                  (by linarith)
            _ = (∫⁻ r in U, metricDerivative (γs i) r) ^ p := by
                rw [lintegral_biUnion_finset hE.2 fun _ _ ↦ measurableSet_uIoc]
            _ ≤ (volume.restrict U) univ ^ (p - 1) *
                  ∫⁻ r in U, metricDerivative (γs i) r ^ p :=
                rpow_lintegral_le_measure_univ_rpow_mul hp.le
            _ ≤ volume U ^ (p - 1) * curveAction p (γs i) a b := by
                rw [Measure.restrict_apply_univ, curveAction_def]
                gcongr
                exact AbsolutelyContinuousOnInterval.biUnion_uIoc_subset_of_mem_disjWithin hE
        exact hbound.trans (by gcongr; exact hi.2.le)

/-- **Weak-topology lower semicontinuity of the `p`-action** for `1 < p`: along any countably
generated filter `l`, if curves `γs i` are eventually absolutely continuous on `[a, b]` and
`edist (γ s) (γ t) ≤ liminf (edist (γs i s) (γs i t))` for all `s, t ∈ [a, b]`, then
`curveAction p γ a b ≤ liminf (curveAction p (γs i) a b)`. -/
theorem curveAction_le_liminf_of_edist_le_liminf [l.IsCountablyGenerated] (hp : 1 < p)
    (hγs : ∀ᶠ i in l, AbsolutelyContinuousOnInterval (γs i) a b)
    (hedist : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      edist (γ s) (γ t) ≤ liminf (fun i ↦ edist (γs i s) (γs i t)) l) :
    curveAction p γ a b ≤ liminf (fun i ↦ curveAction p (γs i) a b) l := by
  wlog hab : a ≤ b generalizing a b
  · simp_rw [curveAction_comm p _ a b]
    exact this (hγs.mono fun _ hi ↦ hi.symm) (by rwa [uIcc_comm]) (le_of_not_ge hab)
  by_cases hA : liminf (fun i ↦ curveAction p (γs i) a b) l = ∞
  · rw [hA]
    exact le_top
  have hγ : AbsolutelyContinuousOnInterval γ a b :=
    absolutelyContinuousOnInterval_of_edist_le_liminf hp hγs hedist hA
  rcases l.eq_or_neBot with rfl | hl
  · simp
  classical
  set γs' : ι → ℝ → X :=
    fun i ↦ if AbsolutelyContinuousOnInterval (γs i) a b then γs i else γ
  have heq : ∀ᶠ i in l, γs' i = γs i := hγs.mono fun i hi ↦ by simp [γs', hi]
  have hγs' (i : ι) : AbsolutelyContinuousOnInterval (γs' i) a b := by
    by_cases hi : AbsolutelyContinuousOnInterval (γs i) a b
    · simp [γs', hi]
    · simpa [γs', hi] using hγ
  have hedist' (s : ℝ) (hs : s ∈ uIcc a b) (t : ℝ) (ht : t ∈ uIcc a b) :
      edist (γ s) (γ t) ≤ liminf (fun i ↦ edist (γs' i s) (γs' i t)) l := by
    refine (hedist s hs t ht).trans_eq (liminf_congr (heq.mono fun i hi ↦ by rw [hi]))
  rw [← liminf_congr (f := l) (u := fun i ↦ curveAction p (γs' i) a b)
    (heq.mono fun i hi ↦ by rw [hi])]
  refine le_of_tendsto (hγ.tendsto_lintegral_edist_div_rpow hp.le hab) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hmem (t : ℝ) (ht : t ∈ Ioc a (b - h)) : t ∈ uIcc a b ∧ t + h ∈ uIcc a b :=
    ⟨mem_uIcc.2 (Or.inl ⟨ht.1.le, by linarith [ht.2]⟩),
      mem_uIcc.2 (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
  have h_ae (i : ι) : AEMeasurable
      (fun t ↦ (edist (γs' i t) (γs' i (t + h)) / ENNReal.ofReal h) ^ p)
      (volume.restrict (Ioc a (b - h))) := by
    have hc : ContinuousOn (fun t ↦ edist (γs' i t) (γs' i (t + h))) (Ioc a (b - h)) :=
      continuous_edist.comp_continuousOn
        (((hγs' i).continuousOn'.mono fun t ht ↦ (hmem t ht).1).prodMk
          ((hγs' i).continuousOn'.comp (continuous_id.add continuous_const).continuousOn
            fun t ht ↦ (hmem t ht).2))
    refine (by fun_prop : Measurable fun e : ℝ≥0∞ ↦
      (e / ENNReal.ofReal h) ^ p).comp_aemeasurable (hc.aemeasurable measurableSet_Ioc)
  calc ∫⁻ t in Ioc a (b - h), (edist (γ t) (γ (t + h)) / ENNReal.ofReal h) ^ p
      ≤ ∫⁻ t in Ioc a (b - h),
          liminf (fun i ↦ (edist (γs' i t) (γs' i (t + h)) / ENNReal.ofReal h) ^ p) l := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        obtain ⟨hta, htb⟩ := hmem t ht
        have hd : edist (γ t) (γ (t + h)) / ENNReal.ofReal h ≤
            liminf (fun i ↦ edist (γs' i t) (γs' i (t + h)) / ENNReal.ofReal h) l := by
          calc edist (γ t) (γ (t + h)) / ENNReal.ofReal h
              ≤ liminf (fun i ↦ edist (γs' i t) (γs' i (t + h))) l / ENNReal.ofReal h :=
                ENNReal.div_le_div_right (hedist' t hta (t + h) htb) _
            _ ≤ liminf (fun i ↦ edist (γs' i t) (γs' i (t + h)) / ENNReal.ofReal h) l := by
                rw [ENNReal.div_eq_inv_mul,
                  ← ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.2
                    (ENNReal.ofReal_pos.2 hh).ne')]
                refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
                rw [ENNReal.div_eq_inv_mul]
        exact (ENNReal.rpow_le_rpow hd (by linarith)).trans
          (rpow_liminf_le_liminf_rpow l _ (by linarith))
    _ ≤ liminf (fun i ↦ ∫⁻ t in Ioc a (b - h),
          (edist (γs' i t) (γs' i (t + h)) / ENNReal.ofReal h) ^ p) l :=
        lintegral_liminf_le' h_ae
    _ ≤ liminf (fun i ↦ curveAction p (γs' i) a b) l :=
        liminf_le_liminf (Eventually.of_forall fun i ↦
          (hγs' i).lintegral_edist_div_rpow_le_curveAction hp.le hh)

end WeakTopologyCurveActionLSC

section Witnesses

/-- Non-vacuity witness for `isStrongUpperGradient_of_global_slope_le`: on `ℝ`, `‖x‖ₑ` is a
strong upper gradient of `x ↦ (x ^ 2 / 2 : EReal)` (with `C = 0`). -/
theorem isStrongUpperGradient_half_sq_enorm :
    IsStrongUpperGradient (fun x : ℝ ↦ ((x ^ 2 / 2 : ℝ) : EReal))
      (fun x : ℝ ↦ ‖x‖ₑ) := by
  refine isStrongUpperGradient_of_global_slope_le (C := 0) le_rfl
    ((EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous)
    (fun _ ↦ EReal.coe_ne_bot _) (continuous_eNorm.lowerSemicontinuous)
    (fun _ _ ↦ EReal.coe_ne_top _) fun x y _ _ ↦ ?_
  have h1 : x ^ 2 / 2 - y ^ 2 / 2 = x * (x - y) - (x - y) ^ 2 / 2 := by ring
  have h2 : x * (x - y) ≤ |x| * |x - y| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h3 : (‖x‖ₑ).toReal = |x| := by simp
  rw [EReal.toReal_coe, EReal.toReal_coe, h3, Real.dist_eq, zero_mul, add_zero, h1]
  linarith [sq_nonneg (x - y)]

/-- Non-vacuity witness for `exists_absolutelyContinuousOnInterval_curveAction_two_ne_top_of_ac` on
the identity curve `id : ℝ → ℝ`. -/
theorem exists_curveAction_two_ne_top_id_witness :
    ∃ γ' : ℝ → ℝ, γ' 0 = 0 ∧ γ' 1 = 1 ∧ AbsolutelyContinuousOnInterval γ' 0 1 ∧
      curveAction 2 γ' 0 1 ≠ ∞ :=
  exists_absolutelyContinuousOnInterval_curveAction_two_ne_top_of_ac
    ((LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval)

/-- Non-vacuity witness for `curveAction_le_liminf_of_edist_le_liminf` on the approximating
linear curves `t ↦ (1 + (n + 1)⁻¹) * t` on `[0, 1]`. -/
theorem curveAction_two_le_liminf_witness :
    curveAction 2 (fun t : ℝ ↦ t) 0 1 ≤
      liminf (fun n : ℕ ↦
          curveAction 2 (fun t : ℝ ↦ (1 + ((n + 1 : ℕ) : ℝ)⁻¹) * t) 0 1)
        atTop := by
  refine curveAction_le_liminf_of_edist_le_liminf (p := 2) one_lt_two ?_ fun s _ t _ ↦ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    let c : ℝ≥0 := ⟨1 + ((n + 1 : ℕ) : ℝ)⁻¹, by positivity⟩
    have hlip : LipschitzWith c (fun t : ℝ ↦ (1 + ((n + 1 : ℕ) : ℝ)⁻¹) * t) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg c.val_nonneg]
        rfl
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  · have hlim : Tendsto (fun n : ℕ ↦
        edist ((1 + ((n + 1 : ℕ) : ℝ)⁻¹) * s) ((1 + ((n + 1 : ℕ) : ℝ)⁻¹) * t))
        atTop (𝓝 (edist s t)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      have hs : Tendsto (fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ)⁻¹) * s) atTop (𝓝 s) := by
        simpa using h0.mul_const s
      have ht : Tendsto (fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ)⁻¹) * t) atTop (𝓝 t) := by
        simpa using h0.mul_const t
      exact hs.edist ht
    exact hlim.liminf_eq.ge

end Witnesses

end TauCeti
