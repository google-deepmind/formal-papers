/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.SpiralCalculus

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slit-Plane Contour Deformation for Hyperelliptic $A$-Periods

Building on `PaperLib.Analysis.HyperellipticPeriod.SpiralCalculus`, this module establishes the
global Cauchy and Green telescoping identities `slitPlane_cauchy_telescoping` and
`slitPlane_green_telescoping` on the spiral-slit hyperelliptic plane `ℂ \ spiralSlit r`,
proves radial branch-radii splitting helpers, establishes interval integrability of the even-cut
period integrand, and proves the exact contour-deformation identity
`periodA c r i m = -∑ j ≤ m, evenCutPeriod c r i j`.

## Main declarations

- `Hyperelliptic.slitPlane_cauchy_telescoping`, `Hyperelliptic.slitPlane_green_telescoping`:
  global slit-plane Cauchy and Green telescoping identities for bounded holomorphic functions.
- `Hyperelliptic.integral_Ioi_split_branchRadii`, `Hyperelliptic.sum_fin_two_mul`,
  `Hyperelliptic.integral_Ioo_branch_eq_unit`: radial branch-radii decomposition helpers.
- `Hyperelliptic.intervalIntegrable_evenCutPeriod`,
  `Hyperelliptic.periodA_eq_neg_sum_evenCutPeriod`: integrability of even-cut periods and exact
  contour deformation `periodA c r i m = -∑ j ≤ m, evenCutPeriod c r i j`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Global slit-plane Cauchy and Green telescoping identities -/

section SlitPlaneTelescoping

private lemma exists_pos_min_finset {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 < f i) (c : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ c ∧ ∀ i ∈ S, δ ≤ f i := by
  by_cases hS : S.Nonempty
  · refine ⟨min c (S.inf' hS f), lt_min hc ((Finset.lt_inf'_iff hS).mpr fun i hi ↦ hf i hi),
      min_le_left _ _, fun i hi ↦ (min_le_right _ _).trans (Finset.inf'_le f hi)⟩
  · exact ⟨c, hc, le_rfl, fun i hi ↦ absurd ⟨i, hi⟩ hS⟩

private lemma ae_eq_of_subset_sdiff_null {s t : Set ℝ} (hst : t ⊆ s)
    (hnull : volume (s \ t) = 0) : s =ᵐ[volume] t :=
  ae_eq_set.mpr ⟨hnull, measure_mono_null (Set.sdiff_eq_empty.mpr hst).subset (by simp)⟩

private lemma tendsto_intervalIntegral_shrink {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) (2 * Real.pi)) volume) :
    Tendsto (fun n : ℕ ↦ ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), f φ)
      atTop (𝓝 (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ)) := by
  have hle : ∀ n : ℕ, ((n + 1 : ℝ)⁻¹) ≤ 2 * Real.pi - (n + 1 : ℝ)⁻¹ := fun n ↦ by
    have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [Real.two_le_pi]
  have hsub : ∀ n : ℕ, Ioc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹) ⊆ Ioo 0 (2 * Real.pi) :=
    fun n x hx ↦ ⟨lt_trans (by positivity) hx.1, lt_of_le_of_lt hx.2 (by
      have hp : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      linarith)⟩
  have hrew : (fun n : ℕ ↦ ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), f φ) =
      fun n : ℕ ↦ ∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        (Ioc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹)).indicator f φ := funext fun n ↦ by
    rw [intervalIntegral.integral_of_le (hle n), ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioo, Set.indicator_indicator,
      Set.inter_eq_right.mpr (hsub n)]
  rw [hrew, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun φ ↦ ‖f φ‖)
    (fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
    (fun n ↦ Eventually.of_forall fun φ ↦ by
      by_cases h : φ ∈ Ioc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹)
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  obtain ⟨N, hN⟩ := exists_nat_gt (max φ⁻¹ (2 * Real.pi - φ)⁻¹)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hlt1 : (n + 1 : ℝ)⁻¹ < φ := by
    rw [inv_lt_comm₀ hpos hφ.1]
    exact (le_max_left _ _).trans_lt (hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1)))
  have hlt2 : (n + 1 : ℝ)⁻¹ < 2 * Real.pi - φ := by
    rw [inv_lt_comm₀ hpos (sub_pos.mpr hφ.2)]
    exact (le_max_right _ _).trans_lt (hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1)))
  have hmem : φ ∈ Ioc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹) := ⟨hlt1, by linarith⟩
  exact (Set.indicator_of_mem hmem f).symm

private lemma tendsto_inv_nat_nhdsGT :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity))

private lemma integral_Ioi_eq_of_telescoping {I J : ℝ → ℂ}
    (hJ : IntegrableOn J (Ioi (0 : ℝ)) volume)
    (htel : ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ ρ₂ → I ρ₂ - I ρ₁ = ∫ s in ρ₁..ρ₂, J s)
    (h0 : Tendsto I (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto I atTop (𝓝 0)) :
    (∀ ρ > 0, I ρ = ∫ s in Ioo (0 : ℝ) ρ, J s) ∧ (∫ s in Ioi (0 : ℝ), J s) = 0 := by
  have hleft : ∀ ρ > 0, I ρ = ∫ s in Ioo (0 : ℝ) ρ, J s := fun ρ hρ ↦ by
    have h1 : Tendsto (fun ρ₁ : ℝ ↦ I ρ - I ρ₁) (𝓝[>] 0) (𝓝 (I ρ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun ρ₁ : ℝ ↦ ∫ s in ρ₁..ρ, J s)
        (𝓝[>] 0) (𝓝 (∫ s in Ioo (0 : ℝ) ρ, J s)) := by
      rw [← integral_Ioc_eq_integral_Ioo]
      have hJ_Ioc : IntegrableOn J (Ioc 0 ρ) volume := hJ.mono_set Ioc_subset_Ioi_self
      have hrew : (fun ρ₁ : ℝ ↦ ∫ s in ρ₁..ρ, J s) =ᶠ[𝓝[>] 0]
          fun ρ₁ : ℝ ↦ ∫ s in Ioc 0 ρ, (Ioc ρ₁ ρ).indicator J s := by
        filter_upwards [Ioo_mem_nhdsGT hρ] with ρ₁ hρ₁
        rw [intervalIntegral.integral_of_le hρ₁.2.le, ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Ioc, Set.indicator_indicator,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hρ₁.1.le)]
      refine (tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖J s‖)
        (Eventually.of_forall fun _ ↦ hJ_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun ρ₁ ↦ Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Ioc ρ₁ ρ <;> simp [hs]) hJ_Ioc.norm ?_).congr' hrew.symm
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hs.1 hρ)] with ρ₁ hρ₁
      have hmem : s ∈ Ioc ρ₁ ρ := ⟨(lt_min_iff.mp hρ₁.2).1, hs.2⟩
      exact (Set.indicator_of_mem hmem J).symm
    exact tendsto_nhds_unique (h1.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hρ] with ρ₁ hρ₁; exact htel ρ₁ ρ hρ₁.1 hρ₁.2.le)) h2
  have h2 : Tendsto (fun ρ : ℝ ↦ ∫ s in Ioo (0 : ℝ) ρ, J s)
      atTop (𝓝 (∫ s in Ioi (0 : ℝ), J s)) := by
    have hrew : (fun ρ : ℝ ↦ ∫ s in Ioo (0 : ℝ) ρ, J s) =ᶠ[atTop]
        fun ρ : ℝ ↦ ∫ s in (0 : ℝ)..ρ, J s := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ hρ
      rw [intervalIntegral.integral_of_le (le_of_lt hρ), integral_Ioc_eq_integral_Ioo]
    exact (intervalIntegral_tendsto_integral_Ioi 0 hJ tendsto_id).congr' hrew.symm
  exact ⟨hleft, tendsto_nhds_unique (h2.congr' (by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with ρ hρ; exact (hleft ρ hρ).symm)) hinf⟩

private lemma differentiableOn_abelForm {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g) :
    DifferentiableOn ℂ (fun x : ℂ ↦ x ^ j.val / spiralSqrt c r x) (Set.univ \ spiralSlit r) :=
  fun x hx ↦ by
    have hnot : x ∉ spiralBranchCuts r := fun h ↦ hx.2 (spiralBranchCuts_subset_spiralSlit hr h)
    exact ((differentiableAt_id.pow j.val).div (differentiableAt_spiralSqrt c r hnot)
      (spiralSqrt_ne_zero hc hr hnot)).differentiableWithinAt

private lemma ae_Ioi_avoid_branch_norm {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 < s ∧ ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := by
  have hnull : volume (Set.range fun k : Fin (2 * g + 1) ↦ ‖r k‖) = 0 :=
    (Set.finite_range _).measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with s hs hnot
  exact ⟨hs, fun k hk ↦ hnot ⟨k, hk⟩⟩

private lemma slit_jump_seq_props {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Set.univ \ spiralSlit r))
    {M : ℝ} (hM : 0 ≤ M) (hF_bdd : ∀ x ∉ spiralSlit r, ‖F x‖ ≤ M)
    {FPlus FMinus : ℝ → ℂ}
    (hFPlus : ∀ ρ > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) →
      Tendsto (fun ε : ℝ ↦ F (spiralPolar r ρ ε)) (𝓝[>] 0) (𝓝 (FPlus ρ)))
    (hFMinus : ∀ ρ > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) →
      Tendsto (fun ε : ℝ ↦ F (spiralPolar r ρ (2 * Real.pi - ε))) (𝓝[>] 0) (𝓝 (FMinus ρ)))
    (B : ℝ → ℝ)
    (hB_in : ∀ s > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) → ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖(spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ) *
        spiralPolarRadDeriv r s φ‖ ≤ B s)
    (hB_bd : ∀ s > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) →
      ‖(spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0‖ ≤ B s ∧
      ‖(spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0‖ ≤ B s) :
    let seq : ℕ → ℝ → ℂ := fun n s ↦
      F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
        ((spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) ^ j.val /
          spiralSqrt c r (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
          spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) -
      F (spiralPolar r s (n + 1 : ℝ)⁻¹) *
        ((spiralPolar r s (n + 1 : ℝ)⁻¹) ^ j.val /
          spiralSqrt c r (spiralPolar r s (n + 1 : ℝ)⁻¹) *
          spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹)
    let J : ℝ → ℂ := fun s ↦
      FMinus s * ((spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s *
          spiralPolarRadDeriv r s 0) -
        FPlus s * ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
          spiralPolarRadDeriv r s 0)
    (∀ s > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) → Tendsto (fun n ↦ seq n s) atTop (𝓝 (J s))) ∧
    (∀ n : ℕ, AEStronglyMeasurable (seq n) (volume.restrict (Ioi 0))) ∧
    (∀ (n : ℕ) {s : ℝ}, 0 < s → (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) → ‖seq n s‖ ≤ 2 * M * B s) ∧
    (∀ {s : ℝ}, 0 < s → (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) → ‖J s‖ ≤ 2 * M * B s) := by
  intro seq J
  let ω : ℂ → ℂ := fun x ↦ x ^ j.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := differentiableOn_abelForm hc hr j
  have hn1 : ∀ n : ℕ, (n + 1 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun n ↦
    ⟨by positivity, lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith))
      (by linarith [Real.two_le_pi])⟩
  have hn2 : ∀ n : ℕ, 2 * Real.pi - (n + 1 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun n ↦
    ⟨by linarith [(hn1 n).2], by linarith [(hn1 n).1]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs hav
    have ht := tendsto_inv_nat_nhdsGT
    have hcont_p : Continuous fun ε : ℝ ↦ spiralPolar r s ε :=
      (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
    have hcont_pr : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s ε :=
      continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.add continuous_id))).cexp)
    have hpr0 : Tendsto (fun n : ℕ ↦ spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹) atTop
        (𝓝 (spiralPolarRadDeriv r s 0)) :=
      (hcont_pr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp ht
    have hpr2 : Tendsto (fun n : ℕ ↦ spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) atTop
        (𝓝 (spiralPolarRadDeriv r s 0)) := by
      have hc2 : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε) :=
        hcont_pr.comp (continuous_const.sub continuous_id)
      have hlim2 : Tendsto (fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε)) (𝓝[>] 0)
          (𝓝 (spiralPolarRadDeriv r s 0)) := by
        simpa only [sub_zero, spiralPolarRadDeriv_two_pi] using
          (hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hlim2.comp ht
    have hp0 : Tendsto (fun n : ℕ ↦ (spiralPolar r s (n + 1 : ℝ)⁻¹) ^ j.val) atTop
        (𝓝 ((spiralPolar r s 0) ^ j.val)) :=
      (((hcont_p.pow j.val).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).comp ht
    have hp2 : Tendsto (fun n : ℕ ↦ (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) ^ j.val) atTop
        (𝓝 ((spiralPolar r s 0) ^ j.val)) := by
      have hc2 : Continuous fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ j.val :=
        (hcont_p.pow j.val).comp (continuous_const.sub continuous_id)
      have hlim2 : Tendsto (fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ j.val) (𝓝[>] 0)
          (𝓝 ((spiralPolar r s 0) ^ j.val)) := by
        simpa only [sub_zero, spiralPolar_two_pi] using
          (hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hlim2.comp ht
    have h1 := ((hFMinus s hs hav).comp ht).mul
      ((hp2.div ((tendsto_spiralSqrt_spiralSqrtMinus hc hr hs hav).comp ht)
        (spiralSqrtMinus_ne_zero hc hr hs)).mul hpr2)
    have h2 := ((hFPlus s hs hav).comp ht).mul
      ((hp0.div ((tendsto_spiralSqrt_spiralSqrtPlus hc hr hs hav).comp ht)
        (spiralSqrtPlus_ne_zero hc hr hs)).mul hpr0)
    exact h1.sub h2
  · intro n
    have hmeas_rad : Measurable (fun s : ℝ ↦ spiralAngleDeriv r s) :=
      Finset.measurable_sum _ fun k _ ↦
        Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const
    have hmeas_pr : ∀ φ : ℝ, Measurable (fun s : ℝ ↦ spiralPolarRadDeriv r s φ) := fun φ ↦
      (measurable_const.add ((measurable_const.mul Complex.continuous_ofReal.measurable).mul
        (Complex.continuous_ofReal.measurable.comp hmeas_rad))).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((continuous_spiralAngle r).measurable.add measurable_const))))
    have hcm : ∀ {φ : ℝ}, φ ∈ Ioo (0 : ℝ) (2 * Real.pi) →
        ContinuousOn (fun s ↦ F (spiralPolar r s φ) * ω (spiralPolar r s φ)) (Ioi 0) :=
      fun {φ} hφ ↦ (hF.continuousOn.mul hω.continuousOn).comp
        ((continuous_spiralPolar r).comp (continuous_id.prodMk continuous_const)).continuousOn
        fun s hs ↦ (bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs, hφ⟩
    have hres : AEStronglyMeasurable (fun s ↦
        (F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
          ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹))) *
          spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹) -
        (F (spiralPolar r s (n + 1 : ℝ)⁻¹) * ω (spiralPolar r s (n + 1 : ℝ)⁻¹)) *
          spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹) (volume.restrict (Ioi 0)) :=
      (((hcm (hn2 n)).aestronglyMeasurable measurableSet_Ioi).mul
        (hmeas_pr (2 * Real.pi - (n + 1 : ℝ)⁻¹)).aestronglyMeasurable).sub
        (((hcm (hn1 n)).aestronglyMeasurable measurableSet_Ioi).mul
          (hmeas_pr (n + 1 : ℝ)⁻¹).aestronglyMeasurable)
    simpa only [seq, ω, mul_assoc] using hres
  · intro n s hs0 hsav
    have hF1 := hF_bdd _ ((bijOn_spiralPolar r).mapsTo (x := (s, (n + 1 : ℝ)⁻¹)) ⟨hs0, hn1 n⟩).2
    have hF2 := hF_bdd _ ((bijOn_spiralPolar r).mapsTo
      (x := (s, 2 * Real.pi - (n + 1 : ℝ)⁻¹)) ⟨hs0, hn2 n⟩).2
    have hb1 := hB_in s hs0 hsav _ (hn1 n)
    have hb2 := hB_in s hs0 hsav _ (hn2 n)
    calc ‖seq n s‖ ≤ ‖F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹))‖ *
            ‖(spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) ^ j.val /
              spiralSqrt c r (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
              spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)‖ +
          ‖F (spiralPolar r s (n + 1 : ℝ)⁻¹)‖ *
            ‖(spiralPolar r s (n + 1 : ℝ)⁻¹) ^ j.val /
              spiralSqrt c r (spiralPolar r s (n + 1 : ℝ)⁻¹) *
              spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * B s + M * B s := add_le_add (mul_le_mul hF2 hb2 (norm_nonneg _) hM)
          (mul_le_mul hF1 hb1 (norm_nonneg _) hM)
      _ = 2 * M * B s := by ring
  · intro s hs hav
    have hFm : ‖FMinus s‖ ≤ M := le_of_tendsto (hFMinus s hs hav).norm (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
      exact hF_bdd _ ((bijOn_spiralPolar r).mapsTo
        (x := (s, 2 * Real.pi - ε)) ⟨hs, by linarith [hε.2], by linarith [hε.1]⟩).2)
    have hFp : ‖FPlus s‖ ≤ M := le_of_tendsto (hFPlus s hs hav).norm (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
      exact hF_bdd _ ((bijOn_spiralPolar r).mapsTo (x := (s, ε)) ⟨hs, hε⟩).2)
    have hbd := hB_bd s hs hav
    calc ‖J s‖ ≤ ‖FMinus s‖ * ‖(spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s *
            spiralPolarRadDeriv r s 0‖ +
          ‖FPlus s‖ * ‖(spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
            spiralPolarRadDeriv r s 0‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * B s + M * B s := add_le_add
          (mul_le_mul hFm hbd.2 (norm_nonneg _) hM) (mul_le_mul hFp hbd.1 (norm_nonneg _) hM)
      _ = 2 * M * B s := by ring

/-- **Global slit-plane Cauchy telescoping identity**: for any holomorphic bounded function `F` on
`ℂ \ spiralSlit r` having finite boundary limits `FPlus ρ` (`φ → 0⁺`) and `FMinus ρ` (`φ → 2π⁻`)
away from branch-point moduli, the circle integral of `F(x) x^j / y(x)` at any radius `ρ > 0`
equals the cumulative slit-jump integral over `(0, ρ)`, and the total jump integral over `(0, ∞)`
vanishes. -/
theorem slitPlane_cauchy_telescoping {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Set.univ \ spiralSlit r))
    {M : ℝ} (hM : 0 ≤ M) (hF_bdd : ∀ x ∉ spiralSlit r, ‖F x‖ ≤ M)
    {FPlus FMinus : ℝ → ℂ}
    (hFPlus : ∀ ρ > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) →
      Tendsto (fun ε : ℝ ↦ F (spiralPolar r ρ ε)) (𝓝[>] 0) (𝓝 (FPlus ρ)))
    (hFMinus : ∀ ρ > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) →
      Tendsto (fun ε : ℝ ↦ F (spiralPolar r ρ (2 * Real.pi - ε))) (𝓝[>] 0) (𝓝 (FMinus ρ))) :
    let J : ℝ → ℂ := fun s ↦
      (FMinus s * ((spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s) -
        FPlus s * ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s)) *
        spiralPolarRadDeriv r s 0
    IntegrableOn J (Ioi (0 : ℝ)) volume ∧
    (∀ ρ > 0, (∮ x in C(0, ρ), F x * (x ^ j.val / spiralSqrt c r x)) =
      ∫ s in Ioo (0 : ℝ) ρ, J s) ∧
    (∫ s in Ioi (0 : ℝ), J s) = 0 := by
  intro J
  let ω : ℂ → ℂ := fun x ↦ x ^ j.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := differentiableOn_abelForm hc hr j
  obtain ⟨B, hB_int, _, hB_in, hB_bd⟩ := exists_radial_dominator hc hr j
  obtain ⟨hlim_P, hmeas_seq, hseq_bd, hJ_bd⟩ :=
    slit_jump_seq_props hc hr j hF hM hF_bdd hFPlus hFMinus B hB_in hB_bd
  have hae_av := ae_Ioi_avoid_branch_norm r
  have hJ_meas : AEStronglyMeasurable J (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_seq
      (by filter_upwards [hae_av] with s ⟨hs, hav⟩
          simpa only [J, sub_mul, mul_assoc] using hlim_P s hs hav)
  have hJ_int : IntegrableOn J (Ioi 0) volume := by
    refine (hB_int.const_mul (2 * M)).mono' hJ_meas ?_
    filter_upwards [hae_av] with s ⟨hs, hav⟩
    simpa only [J, sub_mul, mul_assoc] using hJ_bd hs hav
  let H : ℂ → ℂ := fun x ↦ F x * ω x * (Complex.I * x)
  have hH_circ := circleIntegral_continuous_and_limits hc hr j (H := H)
    ((hF.continuousOn.mul hω.continuousOn).mul (continuousOn_const.mul continuousOn_id)) hM
    fun x hx ↦ by
      rw [show ‖H x‖ = ‖F x‖ * ‖x‖ ^ (j.val + 1) / ‖spiralSqrt c r x‖ by
        simp [H, ω, pow_succ, mul_div_assoc]; ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hF_bdd x hx) (pow_nonneg (norm_nonneg x) _)) (norm_nonneg _)
  have hI_eq : ∀ ρ : ℝ, (∮ x in C(0, ρ), F x * ω x) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ) := fun ρ ↦ by
    simpa [H, ω, mul_assoc] using
      circleIntegral_eq_spiralPolar_integral r ρ (fun x ↦ F x * ω x)
  have htel := telescoping_strip_integral (r := r)
    (I := fun ρ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ))
    hH_circ.1 hJ_int fun a b ha hab hav ρ₁ ρ₂ hρ₁ hρ hρ₂ ↦ by
    have hstrip_n : ∀ n : ℕ,
        ((∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₂ φ)) -
          ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₁ φ)) =
        ∫ s in ρ₁..ρ₂,
          (F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
            ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
            spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹) -
          F (spiralPolar r s (n + 1 : ℝ)⁻¹) * ω (spiralPolar r s (n + 1 : ℝ)⁻¹) *
            spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹) := fun n ↦ by
      have h1 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have h2 : (n + 1 : ℝ)⁻¹ ≤ 2 * Real.pi - (n + 1 : ℝ)⁻¹ := by
        have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n + 1 by linarith); linarith [Real.two_le_pi]
      exact sub_eq_zero.mp (rect_cauchy_green hr ha hρ₁ hρ hρ₂ h1 h2 (by linarith) hav hF hω).1
    have hH_int : ∀ ρ ∈ Ioo a b,
        IntegrableOn (fun φ ↦ H (spiralPolar r ρ φ)) (Ioo 0 (2 * Real.pi)) :=
      fun ρ hρm ↦ by
        have hρ_pos : 0 < ρ := ha.trans_lt hρm.1
        have hne : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ := fun k h ↦ hav k (h ▸ hρm)
        obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_pos_min_finset Finset.univ
          (fun k ↦ |ρ - ‖r k‖|) (fun k _ ↦ abs_pos.mpr (sub_ne_zero.mpr (hne k).symm)) 1 one_pos
        have hH_cont : ContinuousOn (fun φ ↦ H (spiralPolar r ρ φ)) (Ioo 0 (2 * Real.pi)) :=
          ((hF.continuousOn.mul hω.continuousOn).mul
            ((continuousOn_const (c := Complex.I)).mul continuousOn_id)).comp
            ((continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)).continuousOn
            fun φ hφ ↦ (bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ_pos, hφ⟩
        refine (integrableOn_const measure_Ioo_lt_top.ne : IntegrableOn (fun _ : ℝ ↦
            M * ρ ^ (j.val + 1) / Real.sqrt (‖c‖ * δ ^ (2 * g + 1))) (Ioo 0 (2 * Real.pi))).mono'
          (hH_cont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
        have hnot := ((bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ_pos, hφ⟩).2
        have hsq : ‖c‖ * δ ^ (2 * g + 1) ≤ ‖spiralSqrt c r (spiralPolar r ρ φ)‖ ^ 2 := by
          rw [← norm_pow, spiralSqrt_sq c hr
              (fun h ↦ hnot (spiralBranchCuts_subset_spiralSlit hr h)),
            norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ ↦ δ)
              (g := fun k ↦ ‖spiralPolar r ρ φ - r k‖) (fun _ _ ↦ hδ_pos.le) fun k _ ↦ by
                have h1 := abs_norm_sub_norm_le (spiralPolar r ρ φ) (r k)
                rw [norm_spiralPolar r hρ_pos.le φ] at h1
                exact (hδ k (Finset.mem_univ k)).trans h1
        have hbd : ‖H (spiralPolar r ρ φ)‖ ≤
            M * ρ ^ (j.val + 1) / ‖spiralSqrt c r (spiralPolar r ρ φ)‖ := by
          rw [show ‖H (spiralPolar r ρ φ)‖ = ‖F (spiralPolar r ρ φ)‖ * ρ ^ (j.val + 1) /
              ‖spiralSqrt c r (spiralPolar r ρ φ)‖ by
            simp [H, ω, norm_spiralPolar r hρ_pos.le φ, pow_succ, mul_div_assoc]; ring]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hF_bdd _ hnot) (pow_nonneg hρ_pos.le _)) (norm_nonneg _)
        exact hbd.trans (div_le_div_of_nonneg_left (by positivity)
          (Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr hc) (pow_pos hδ_pos _)))
          ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))))
    have hL : Tendsto (fun n : ℕ ↦
        (∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₂ φ)) -
        ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₁ φ)) atTop
        (𝓝 ((∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ₂ φ)) -
          ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ₁ φ))) :=
      (tendsto_intervalIntegral_shrink (hH_int ρ₂ ⟨hρ₁.trans_le hρ, hρ₂⟩)).sub
        (tendsto_intervalIntegral_shrink (hH_int ρ₁ ⟨hρ₁, hρ.trans_lt hρ₂⟩))
    have hR : Tendsto (fun n : ℕ ↦ ∫ s in ρ₁..ρ₂,
        (F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
          ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
          spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹) -
        F (spiralPolar r s (n + 1 : ℝ)⁻¹) * ω (spiralPolar r s (n + 1 : ℝ)⁻¹) *
          spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹)) atTop (𝓝 (∫ s in ρ₁..ρ₂, J s)) := by
      have hBM : IntegrableOn (fun s ↦ 2 * M * B s) (Ioi 0) volume := hB_int.const_mul (2 * M)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ 2 * M * B s) (Eventually.of_forall fun n ↦ by
          simpa only [ω, mul_assoc] using (hmeas_seq n).mono_measure
            (Measure.restrict_mono (s := Set.uIoc ρ₁ ρ₂) (by
              rw [Set.uIoc_of_le hρ]; exact fun s hs ↦ (ha.trans_lt hρ₁).trans hs.1) le_rfl))
        (Eventually.of_forall fun n ↦ ?_)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).mpr
          (hBM.mono_set fun s hs ↦ (ha.trans_lt hρ₁).trans hs.1)) ?_
      · filter_upwards with s hs
        rw [Set.uIoc_of_le hρ] at hs
        have hsm : s ∈ Ioo a b := ⟨hρ₁.trans hs.1, hs.2.trans_lt hρ₂⟩
        simpa only [mul_assoc] using
          hseq_bd n (ha.trans_lt hsm.1) (fun k h ↦ hav k (h ▸ hsm))
      · filter_upwards with s hs
        rw [Set.uIoc_of_le hρ] at hs
        have hsm : s ∈ Ioo a b := ⟨hρ₁.trans hs.1, hs.2.trans_lt hρ₂⟩
        simpa only [J, sub_mul, mul_assoc] using
          hlim_P s (ha.trans_lt hsm.1) (fun k h ↦ hav k (h ▸ hsm))
    exact tendsto_nhds_unique (hL.congr hstrip_n) hR
  obtain ⟨hleft, htot⟩ := integral_Ioi_eq_of_telescoping hJ_int htel hH_circ.2.1 hH_circ.2.2
  exact ⟨hJ_int, fun ρ hρ ↦ by rw [hI_eq ρ]; exact hleft ρ hρ, htot⟩

/-- **Global slit-plane Green telescoping identity**: for any holomorphic bounded function `F` on
`ℂ \ spiralSlit r` with boundary limits `FPlus, FMinus` and locally bounded derivative away from
branch radii, pairing `F` against the anti-holomorphic form `conj(ω_j)` equates the area integral
of `deriv F * conj(ω_j)` to the negated slit-jump integral. -/
theorem slitPlane_green_telescoping {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Set.univ \ spiralSlit r))
    {M : ℝ} (hM : 0 ≤ M) (hF_bdd : ∀ x ∉ spiralSlit r, ‖F x‖ ≤ M)
    {FPlus FMinus : ℝ → ℂ}
    (hFPlus : ∀ ρ > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) →
      Tendsto (fun ε : ℝ ↦ F (spiralPolar r ρ ε)) (𝓝[>] 0) (𝓝 (FPlus ρ)))
    (hFMinus : ∀ ρ > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) →
      Tendsto (fun ε : ℝ ↦ F (spiralPolar r ρ (2 * Real.pi - ε))) (𝓝[>] 0) (𝓝 (FMinus ρ)))
    (hF'_bdd : ∀ a b : ℝ, 0 < a → a ≤ b → (∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Icc a b) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc a b, ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi),
        ‖deriv F (spiralPolar r s φ)‖ ≤ K)
    (harea_int : IntegrableOn (fun s : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * deriv F (spiralPolar r s φ) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ)))
      (Ioi (0 : ℝ)) volume) :
    let J_slit : ℝ → ℂ := fun s ↦
      FMinus s * conj ((spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s *
          spiralPolarRadDeriv r s 0) -
        FPlus s * conj ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
          spiralPolarRadDeriv r s 0)
    IntegrableOn J_slit (Ioi (0 : ℝ)) volume ∧
    (-2 * Complex.I) * (∫ s in Ioi (0 : ℝ), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * deriv F (spiralPolar r s φ) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ))) =
      -(∫ s in Ioi (0 : ℝ), J_slit s) := by
  intro J_slit
  let ω : ℂ → ℂ := fun x ↦ x ^ j.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := differentiableOn_abelForm hc hr j
  obtain ⟨B, hB_int, _, hB_in, hB_bd⟩ := exists_radial_dominator hc hr j
  have hae_av := ae_Ioi_avoid_branch_norm r
  have hlim_P : ∀ s > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) →
      Tendsto (fun n : ℕ ↦
        F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
          conj (ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
            spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) -
        F (spiralPolar r s (n + 1 : ℝ)⁻¹) *
          conj (ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹))
        atTop (𝓝 (J_slit s)) := fun s hs hav ↦ by
    have ht := tendsto_inv_nat_nhdsGT
    have hcont_p : Continuous fun ε : ℝ ↦ spiralPolar r s ε :=
      (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
    have hcont_pr : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s ε :=
      continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.add continuous_id))).cexp)
    have hpr0 : Tendsto (fun n : ℕ ↦ spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹) atTop
        (𝓝 (spiralPolarRadDeriv r s 0)) :=
      (hcont_pr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp ht
    have hpr2 : Tendsto (fun n : ℕ ↦ spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) atTop
        (𝓝 (spiralPolarRadDeriv r s 0)) := by
      have hc2 : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε) :=
        hcont_pr.comp (continuous_const.sub continuous_id)
      simpa only [Function.comp_def, sub_zero, spiralPolarRadDeriv_two_pi] using
        ((hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).comp ht
    have hp0 : Tendsto (fun n : ℕ ↦ (spiralPolar r s (n + 1 : ℝ)⁻¹) ^ j.val) atTop
        (𝓝 ((spiralPolar r s 0) ^ j.val)) :=
      (((hcont_p.pow j.val).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).comp ht
    have hp2 : Tendsto (fun n : ℕ ↦ (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) ^ j.val) atTop
        (𝓝 ((spiralPolar r s 0) ^ j.val)) := by
      have hc2 : Continuous fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ j.val :=
        (hcont_p.pow j.val).comp (continuous_const.sub continuous_id)
      simpa only [Function.comp_def, sub_zero, spiralPolar_two_pi] using
        ((hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).comp ht
    have hconj := Complex.conjCLE.continuous
    have h1 := ((hFMinus s hs hav).comp ht).mul (hconj.continuousAt.tendsto.comp
      ((hp2.div ((tendsto_spiralSqrt_spiralSqrtMinus hc hr hs hav).comp ht)
        (spiralSqrtMinus_ne_zero hc hr hs)).mul hpr2))
    have h2 := ((hFPlus s hs hav).comp ht).mul (hconj.continuousAt.tendsto.comp
      ((hp0.div ((tendsto_spiralSqrt_spiralSqrtPlus hc hr hs hav).comp ht)
        (spiralSqrtPlus_ne_zero hc hr hs)).mul hpr0))
    exact h1.sub h2
  have hmeas_rad : Measurable (fun s : ℝ ↦ spiralAngleDeriv r s) :=
    Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const
  have hmeas_pr : ∀ φ : ℝ, Measurable (fun s : ℝ ↦ spiralPolarRadDeriv r s φ) := fun φ ↦
    (measurable_const.add ((measurable_const.mul Complex.continuous_ofReal.measurable).mul
      (Complex.continuous_ofReal.measurable.comp hmeas_rad))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_spiralAngle r).measurable.add measurable_const))))
  have hmeas_seq : ∀ n : ℕ, AEStronglyMeasurable (fun s : ℝ ↦
      F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
        conj (ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
          spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) -
      F (spiralPolar r s (n + 1 : ℝ)⁻¹) *
        conj (ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹))
      (volume.restrict (Ioi 0)) := fun n ↦ by
    have h1 : (n + 1 : ℝ)⁻¹ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨by positivity, lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith))
        (by linarith [Real.two_le_pi])⟩
    have h2 : 2 * Real.pi - (n + 1 : ℝ)⁻¹ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hcm : ∀ {φ : ℝ}, φ ∈ Ioo 0 (2 * Real.pi) →
        ContinuousOn (fun s ↦ F (spiralPolar r s φ)) (Ioi 0) ∧
        ContinuousOn (fun s ↦ ω (spiralPolar r s φ)) (Ioi 0) := fun {φ} hφ ↦
      ⟨hF.continuousOn.comp ((continuous_spiralPolar r).comp
          (continuous_id.prodMk continuous_const)).continuousOn
          fun s hs ↦ (bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs, hφ⟩,
        hω.continuousOn.comp ((continuous_spiralPolar r).comp
          (continuous_id.prodMk continuous_const)).continuousOn
          fun s hs ↦ (bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs, hφ⟩⟩
    exact (((hcm h2).1.aestronglyMeasurable measurableSet_Ioi).mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (((hcm h2).2.aestronglyMeasurable measurableSet_Ioi).mul
          (hmeas_pr _).aestronglyMeasurable))).sub
      (((hcm h1).1.aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (((hcm h1).2.aestronglyMeasurable measurableSet_Ioi).mul
            (hmeas_pr _).aestronglyMeasurable)))
  have hJ_int : IntegrableOn J_slit (Ioi 0) volume := by
    refine (hB_int.const_mul (2 * M)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas_seq
        (by filter_upwards [hae_av] with s ⟨hs, hav⟩; exact hlim_P s hs hav)) ?_
    filter_upwards [hae_av] with s ⟨hs, hav⟩
    have hFm : ‖FMinus s‖ ≤ M := le_of_tendsto (hFMinus s hs hav).norm (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
      exact hF_bdd _ ((bijOn_spiralPolar r).mapsTo
        (x := (s, 2 * Real.pi - ε)) ⟨hs, by linarith [hε.2], by linarith [hε.1]⟩).2)
    have hFp : ‖FPlus s‖ ≤ M := le_of_tendsto (hFPlus s hs hav).norm (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
      exact hF_bdd _ ((bijOn_spiralPolar r).mapsTo (x := (s, ε)) ⟨hs, hε⟩).2)
    have hbd := hB_bd s hs hav
    let a_s := FMinus s * conj ((spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s *
      spiralPolarRadDeriv r s 0)
    let b_s := FPlus s * conj ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
      spiralPolarRadDeriv r s 0)
    calc ‖J_slit s‖ ≤ ‖a_s‖ + ‖b_s‖ := norm_sub_le a_s b_s
      _ ≤ M * B s + M * B s := by
          dsimp only [a_s, b_s]
          rw [norm_mul (FMinus s), RCLike.norm_conj, norm_mul (FPlus s), RCLike.norm_conj]
          exact add_le_add
            (mul_le_mul hFm hbd.2 (norm_nonneg _) hM) (mul_le_mul hFp hbd.1 (norm_nonneg _) hM)
      _ = 2 * M * B s := by ring
  let H : ℂ → ℂ := fun x ↦ F x * conj (ω x * (Complex.I * x))
  have hH_circ := circleIntegral_continuous_and_limits hc hr j (H := H)
    (hF.continuousOn.mul (Complex.conjCLE.continuous.comp_continuousOn
      (hω.continuousOn.mul (continuousOn_const.mul continuousOn_id)))) hM
    fun x hx ↦ by
      rw [show ‖H x‖ = ‖F x‖ * ‖x‖ ^ (j.val + 1) / ‖spiralSqrt c r x‖ by
        simp only [H, ω, norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
          RCLike.norm_conj, pow_succ]
        ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hF_bdd x hx) (pow_nonneg (norm_nonneg x) _)) (norm_nonneg _)
  let J_tot : ℝ → ℂ := fun s ↦ J_slit s + (-2 * Complex.I) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ))
  have hJ_tot_int : IntegrableOn J_tot (Ioi 0) volume := hJ_int.add (harea_int.const_mul _)
  have htel := telescoping_strip_integral (r := r)
    (I := fun ρ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ))
    hH_circ.1 hJ_tot_int fun a b ha hab hav ρ₁ ρ₂ hρ₁ hρ hρ₂ ↦ by
    have hρ₁_pos : 0 < ρ₁ := ha.trans_lt hρ₁
    have hIcc_av : ∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Icc ρ₁ ρ₂ := fun k hk ↦
      hav k ⟨hρ₁.trans_le hk.1, hk.2.trans_lt hρ₂⟩
    obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_pos_min_finset Finset.univ
      (fun k ↦ min |ρ₁ - ‖r k‖| |ρ₂ - ‖r k‖|) (fun k _ ↦ lt_min
        (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hIcc_av k ⟨h ▸ le_rfl, h ▸ hρ⟩))
        (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hIcc_av k ⟨h ▸ hρ, h ▸ le_rfl⟩))) 1 one_pos
    have hdist_s : ∀ s ∈ Icc ρ₁ ρ₂, ∀ k : Fin (2 * g + 1), δ ≤ |s - ‖r k‖| := fun s hs k ↦ by
      have hk := hδ k (Finset.mem_univ k)
      rcases le_or_gt ‖r k‖ ρ₁ with hle | hgt
      · have : ρ₁ - ‖r k‖ ≤ s - ‖r k‖ := by linarith [hs.1]
        have h1 : |ρ₁ - ‖r k‖| = ρ₁ - ‖r k‖ := abs_of_nonneg (by linarith)
        have h2 : |s - ‖r k‖| = s - ‖r k‖ := abs_of_nonneg (by linarith)
        linarith [min_le_left |ρ₁ - ‖r k‖| |ρ₂ - ‖r k‖|]
      · have hgt2 : ρ₂ < ‖r k‖ := lt_of_not_ge fun hle2 ↦ hIcc_av k ⟨hgt.le, hle2⟩
        have h1 : |ρ₂ - ‖r k‖| = ‖r k‖ - ρ₂ := by rw [abs_sub_comm, abs_of_pos (by linarith)]
        have h2 : |s - ‖r k‖| = ‖r k‖ - s := by
          rw [abs_sub_comm, abs_of_pos (by linarith [hs.2, hgt2])]
        linarith [hs.2, min_le_right |ρ₁ - ‖r k‖| |ρ₂ - ‖r k‖|]
    have hω_bd : ∀ s ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi),
        ‖ω (spiralPolar r s φ)‖ ≤ ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1)) :=
      fun s hs φ hφ ↦ by
      have hs0 : 0 < s := hρ₁_pos.trans_le hs.1
      have hsq : ‖c‖ * δ ^ (2 * g + 1) ≤ ‖spiralSqrt c r (spiralPolar r s φ)‖ ^ 2 := by
        rw [← norm_pow, spiralSqrt_sq c hr
            (fun h ↦ ((bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs0, hφ⟩).2
              (spiralBranchCuts_subset_spiralSlit hr h)),
          norm_mul, norm_prod]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ ↦ δ)
            (g := fun k ↦ ‖spiralPolar r s φ - r k‖) (fun _ _ ↦ hδ_pos.le) fun k _ ↦ by
              have h1 := abs_norm_sub_norm_le (spiralPolar r s φ) (r k)
              rw [norm_spiralPolar r hs0.le φ] at h1
              exact (hdist_s s hs k).trans h1
      have hω_eq : ‖ω (spiralPolar r s φ)‖ = s ^ j.val / ‖spiralSqrt c r (spiralPolar r s φ)‖ := by
        simp [ω, norm_spiralPolar r hs0.le φ]
      rw [hω_eq]
      have hden_pos : 0 < Real.sqrt (‖c‖ * δ ^ (2 * g + 1)) :=
        Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr hc) (pow_pos hδ_pos _))
      have hden_le : Real.sqrt (‖c‖ * δ ^ (2 * g + 1)) ≤ ‖spiralSqrt c r (spiralPolar r s φ)‖ :=
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
      have hnum_le : s ^ j.val ≤ ρ₂ ^ j.val := pow_le_pow_left₀ hs0.le hs.2 _
      calc s ^ j.val / ‖spiralSqrt c r (spiralPolar r s φ)‖
        _ ≤ ρ₂ ^ j.val / ‖spiralSqrt c r (spiralPolar r s φ)‖ :=
            div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
        _ ≤ ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1)) :=
            div_le_div_of_nonneg_left (pow_nonneg (hρ₁_pos.trans_le hρ).le _) hden_pos hden_le
    obtain ⟨K_F', hK_nn, hK_bd⟩ := hF'_bdd ρ₁ ρ₂ hρ₁_pos hρ hIcc_av
    have hH_int : ∀ ρ ∈ Icc ρ₁ ρ₂,
        IntegrableOn (fun φ ↦ H (spiralPolar r ρ φ)) (Ioo 0 (2 * Real.pi)) :=
      fun ρ hρm ↦ by
        have hH_cont : ContinuousOn (fun φ ↦ H (spiralPolar r ρ φ)) (Ioo 0 (2 * Real.pi)) :=
          (hF.continuousOn.mul (Complex.conjCLE.continuous.comp_continuousOn
            (hω.continuousOn.mul ((continuousOn_const (c := Complex.I)).mul continuousOn_id)))).comp
            ((continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)).continuousOn
            fun φ hφ ↦ (bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ₁_pos.trans_le hρm.1, hφ⟩
        refine (integrableOn_const measure_Ioo_lt_top.ne : IntegrableOn (fun _ : ℝ ↦
            M * (ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1)) * ρ₂)) (Ioo 0 (2 * Real.pi))).mono'
          (hH_cont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
        have hρ0 : 0 < ρ := hρ₁_pos.trans_le hρm.1
        have hnot := ((bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ0, hφ⟩).2
        have hω_nn : 0 ≤ ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1)) :=
          div_nonneg (pow_nonneg (hρ₁_pos.trans_le hρ).le _) (Real.sqrt_nonneg _)
        simpa [H, norm_spiralPolar r hρ0.le φ] using mul_le_mul (hF_bdd _ hnot)
          (mul_le_mul (hω_bd ρ hρm φ hφ) hρm.2 hρ0.le hω_nn)
          (mul_nonneg (norm_nonneg _) hρ0.le) hM
    have hstrip_n : ∀ n : ℕ,
        ((∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₂ φ)) -
          ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₁ φ)) =
        (∫ s in ρ₁..ρ₂,
          (F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
            conj (ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
              spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) -
          F (spiralPolar r s (n + 1 : ℝ)⁻¹) *
            conj (ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹))) +
        (-2 * Complex.I) * ∫ s in ρ₁..ρ₂,
          ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹),
            (s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ)) := fun n ↦ by
      have h1 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have h2 : (n + 1 : ℝ)⁻¹ ≤ 2 * Real.pi - (n + 1 : ℝ)⁻¹ := by
        have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n + 1 by linarith)
        linarith [Real.two_le_pi]
      exact sub_eq_iff_eq_add'.mp
        (rect_cauchy_green hr ha hρ₁ hρ hρ₂ h1 h2 (by linarith) hav hF hω).2
    have hL : Tendsto (fun n : ℕ ↦
        (∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₂ φ)) -
        ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹), H (spiralPolar r ρ₁ φ)) atTop
        (𝓝 ((∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ₂ φ)) -
          ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ₁ φ))) :=
      (tendsto_intervalIntegral_shrink (hH_int ρ₂ ⟨hρ, le_rfl⟩)).sub
        (tendsto_intervalIntegral_shrink (hH_int ρ₁ ⟨le_rfl, hρ⟩))
    have hR1 : Tendsto (fun n : ℕ ↦ ∫ s in ρ₁..ρ₂,
        (F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
          conj (ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
            spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) -
        F (spiralPolar r s (n + 1 : ℝ)⁻¹) *
          conj (ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹)))
        atTop (𝓝 (∫ s in ρ₁..ρ₂, J_slit s)) := by
      have hBM : IntegrableOn (fun s ↦ 2 * M * B s) (Ioi 0) volume := hB_int.const_mul (2 * M)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ 2 * M * B s) (Eventually.of_forall fun n ↦ (hmeas_seq n).mono_measure
          (Measure.restrict_mono (s := Set.uIoc ρ₁ ρ₂) (by
            rw [Set.uIoc_of_le hρ]; exact fun s hs ↦ hρ₁_pos.trans hs.1) le_rfl))
        (Eventually.of_forall fun n ↦ ?_)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).mpr
          (hBM.mono_set fun s hs ↦ hρ₁_pos.trans hs.1)) ?_
      · filter_upwards with s hs
        rw [Set.uIoc_of_le hρ] at hs
        have hsm : s ∈ Ioo a b := ⟨hρ₁.trans hs.1, hs.2.trans_lt hρ₂⟩
        have hs0 : 0 < s := ha.trans_lt hsm.1
        have hsav : ∀ k, ‖r k‖ ≠ s := fun k h ↦ hav k (h ▸ hsm)
        have h1 : (n + 1 : ℝ)⁻¹ ∈ Ioo 0 (2 * Real.pi) :=
          ⟨by positivity, lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith))
            (by linarith [Real.two_le_pi])⟩
        have h2 : 2 * Real.pi - (n + 1 : ℝ)⁻¹ ∈ Ioo 0 (2 * Real.pi) :=
          ⟨by linarith [h1.2], by linarith [h1.1]⟩
        calc ‖F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
              conj (ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
                spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) -
            F (spiralPolar r s (n + 1 : ℝ)⁻¹) *
              conj (ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹)‖
            ≤ ‖F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹))‖ *
                ‖ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
                  spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)‖ +
              ‖F (spiralPolar r s (n + 1 : ℝ)⁻¹)‖ *
                ‖ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹‖ := by
              have hns := norm_sub_le
                (F (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
                  conj (ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
                    spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)))
                (F (spiralPolar r s (n + 1 : ℝ)⁻¹) *
                  conj (ω (spiralPolar r s (n + 1 : ℝ)⁻¹) *
                    spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹))
              rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj] at hns
              exact hns
          _ ≤ M * B s + M * B s := add_le_add
              (mul_le_mul (hF_bdd _ ((bijOn_spiralPolar r).mapsTo
                (x := (s, 2 * Real.pi - (n + 1 : ℝ)⁻¹)) ⟨hs0, h2⟩).2)
                (hB_in s hs0 hsav _ h2) (norm_nonneg _) hM)
              (mul_le_mul (hF_bdd _ ((bijOn_spiralPolar r).mapsTo
                (x := (s, (n + 1 : ℝ)⁻¹)) ⟨hs0, h1⟩).2)
                (hB_in s hs0 hsav _ h1) (norm_nonneg _) hM)
          _ = 2 * M * B s := by ring
      · filter_upwards with s hs
        rw [Set.uIoc_of_le hρ] at hs
        have hsm : s ∈ Ioo a b := ⟨hρ₁.trans hs.1, hs.2.trans_lt hρ₂⟩
        exact hlim_P s (ha.trans_lt hsm.1) fun k h ↦ hav k (h ▸ hsm)
    set C_area : ℝ := (2 * Real.pi) * (ρ₂ * K_F' * (ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1))))
    have hR2 : Tendsto (fun n : ℕ ↦ ∫ s in ρ₁..ρ₂,
        ∫ φ in ((n + 1 : ℝ)⁻¹)..(2 * Real.pi - (n + 1 : ℝ)⁻¹),
          (s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ))) atTop
        (𝓝 (∫ s in ρ₁..ρ₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_area)
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
        intervalIntegrable_const ?_
      · have hle : (n + 1 : ℝ)⁻¹ ≤ 2 * Real.pi - (n + 1 : ℝ)⁻¹ := by
          have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n + 1 by linarith)
          linarith [Real.two_le_pi]
        have hopen := isOpen_compl_spiralSlit r
        have hmaps_p : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹),
            spiralPolar r p.1 p.2 ∈ Set.univ \ spiralSlit r := fun p hp ↦
          (bijOn_spiralPolar r).mapsTo ⟨hρ₁_pos.trans_le hp.1.1,
            lt_of_lt_of_le (by positivity) hp.2.1,
            lt_of_le_of_lt hp.2.2 (by
              have hp0 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
              linarith)⟩
        have hcont_g : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * deriv F (spiralPolar r p.1 p.2) *
            conj (ω (spiralPolar r p.1 p.2)))
            (Icc ρ₁ ρ₂ ×ˢ Icc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹)) :=
          (((Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
            (((DifferentiableOn.deriv hF hopen).continuousOn).comp
              (continuous_spiralPolar r).continuousOn hmaps_p)).mul
            (Complex.conjCLE.continuous.comp_continuousOn (hω.continuousOn.comp
              (continuous_spiralPolar r).continuousOn hmaps_p))
        have hi : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * deriv F (spiralPolar r p.1 p.2) *
            conj (ω (spiralPolar r p.1 p.2)))
            ((volume.restrict (Ioc ρ₁ ρ₂)).prod
              (volume.restrict (Ioc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹)))) := by
          rw [Measure.prod_restrict]
          exact (hcont_g.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        rw [Set.uIoc_of_le hρ]
        simpa only [intervalIntegral.integral_of_le hle] using
          hi.integral_prod_left.aestronglyMeasurable
      · filter_upwards with s hs
        rw [Set.uIoc_of_le hρ] at hs
        have hle : (n + 1 : ℝ)⁻¹ ≤ 2 * Real.pi - (n + 1 : ℝ)⁻¹ := by
          have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n + 1 by linarith)
          linarith [Real.two_le_pi]
        have hbd_in : ∀ φ ∈ Ioc ((n + 1 : ℝ)⁻¹) (2 * Real.pi - (n + 1 : ℝ)⁻¹),
            ‖(s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ))‖ ≤
              ρ₂ * K_F' * (ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1))) := fun φ hφ ↦ by
          have hφm : φ ∈ Ioo 0 (2 * Real.pi) :=
            ⟨lt_trans (by positivity) hφ.1,
              lt_of_le_of_lt hφ.2 (by
                have hp0 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
                linarith)⟩
          have hs0 : 0 < s := hρ₁_pos.trans hs.1
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
            RCLike.norm_conj]
          exact mul_le_mul (mul_le_mul hs.2 (hK_bd s ⟨hs.1.le, hs.2⟩ φ hφm) (norm_nonneg _)
            (hρ₁_pos.trans_le hρ).le) (hω_bd s ⟨hs.1.le, hs.2⟩ φ hφm) (norm_nonneg _)
            (mul_nonneg (hρ₁_pos.trans_le hρ).le hK_nn)
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦
          hbd_in φ (by rwa [Set.uIoc_of_le hle] at hφ)
        have hlen : |2 * Real.pi - (n + 1 : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹| ≤ 2 * Real.pi := by
          rw [abs_of_nonneg (by linarith)]
          have hp0 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
          linarith
        have hω_nn : 0 ≤ ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1)) :=
          div_nonneg (pow_nonneg (hρ₁_pos.trans_le hρ).le _) (Real.sqrt_nonneg _)
        exact h1.trans (by
          dsimp only [C_area]; rw [mul_comm (2 * Real.pi)]
          exact mul_le_mul_of_nonneg_left hlen
            (mul_nonneg (mul_nonneg (hρ₁_pos.trans_le hρ).le hK_nn) hω_nn))
      · filter_upwards with s hs
        rw [Set.uIoc_of_le hρ] at hs
        have hsm : s ∈ Icc ρ₁ ρ₂ := ⟨hs.1.le, hs.2⟩
        have hs0 : 0 < s := hρ₁_pos.trans hs.1
        have hopen := isOpen_compl_spiralSlit r
        have hg_cont : ContinuousOn (fun φ ↦
            (s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ)))
            (Ioo 0 (2 * Real.pi)) :=
          ((continuousOn_const (c := (s : ℂ))).mul
            (((DifferentiableOn.deriv hF hopen).continuousOn).comp
              ((continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)).continuousOn
              fun φ hφ ↦ (bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs0, hφ⟩)).mul
            (Complex.conjCLE.continuous.comp_continuousOn (hω.continuousOn.comp
              ((continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)).continuousOn
              fun φ hφ ↦ (bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs0, hφ⟩))
        have hg_int : IntegrableOn (fun φ ↦
            (s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ)))
            (Ioo 0 (2 * Real.pi)) volume := by
          refine (integrableOn_const measure_Ioo_lt_top.ne : IntegrableOn (fun _ : ℝ ↦
              ρ₂ * K_F' * (ρ₂ ^ j.val / Real.sqrt (‖c‖ * δ ^ (2 * g + 1))))
              (Ioo 0 (2 * Real.pi))).mono'
            (hg_cont.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
            RCLike.norm_conj]
          exact mul_le_mul (mul_le_mul hs.2 (hK_bd s hsm φ hφ) (norm_nonneg _)
            (hρ₁_pos.trans_le hρ).le) (hω_bd s hsm φ hφ) (norm_nonneg _)
            (mul_nonneg (hρ₁_pos.trans_le hρ).le hK_nn)
        exact tendsto_intervalIntegral_shrink hg_int
    have hR := hR1.add (hR2.const_mul (-2 * Complex.I))
    have hEq := tendsto_nhds_unique (hL.congr hstrip_n) hR
    have harea_m : IntegrableOn (fun s : ℝ ↦ (-2 * Complex.I) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (s : ℂ) * deriv F (spiralPolar r s φ) * conj (ω (spiralPolar r s φ)))
        (Ioi 0) volume := harea_int.const_mul (-2 * Complex.I)
    rw [hEq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).mpr
        (hJ_int.mono_set fun s hs ↦ hρ₁_pos.trans hs.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).mpr
        (harea_m.mono_set fun s hs ↦ hρ₁_pos.trans hs.1))]
  have hzero := (integral_Ioi_eq_of_telescoping hJ_tot_int htel hH_circ.2.1 hH_circ.2.2).2
  rw [integral_add hJ_int (harea_int.const_mul _), integral_const_mul] at hzero
  exact ⟨hJ_int, eq_neg_of_add_eq_zero_right hzero⟩

end SlitPlaneTelescoping

/-! ### 2. Radial branch-radii splitting and contour deformation for `periodA` -/

section ContourDeformation

/-- Decomposing an integral over `(0, ∞)` at the ordered branch-point moduli
`‖r 0‖ < … < ‖r (2g)‖`. -/
theorem integral_Ioi_split_branchRadii {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    (∫ s in Ioi (0 : ℝ), f s) =
      (∫ s in Ioo (0 : ℝ) ‖r 0‖, f s) +
      (∑ k : Fin (2 * g), ∫ s in Ioo ‖r k.castSucc‖ ‖r k.succ‖, f s) +
      (∫ s in Ioi ‖r (Fin.last (2 * g))‖, f s) := by
  have hsplit_pt : ∀ {a : ℝ}, 0 ≤ a →
      (∫ s in Ioi (0 : ℝ), f s) = (∫ s in Ioo (0 : ℝ) a, f s) + ∫ s in Ioi a, f s := fun {a} ha ↦ by
    rcases ha.eq_or_lt with rfl | hpos
    · simp
    · have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo 0 a ∪ Ioi a : Set ℝ) :=
        ae_eq_of_subset_sdiff_null (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ hpos.trans h))
          (measure_mono_null (fun s hs ↦ by
            rcases lt_trichotomy s a with h | rfl | h
            · exact absurd (Or.inl ⟨hs.1, h⟩) hs.2
            · rfl
            · exact absurd (Or.inr h) hs.2) (measure_singleton a))
      rw [setIntegral_congr_set hae, setIntegral_union
        (Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm (mem_Ioo.mp h1).2 (mem_Ioi.mp h2))
        measurableSet_Ioi
        (hf.mono_set fun _ h ↦ (mem_Ioo.mp h).1) (hf.mono_set fun _ h ↦ hpos.trans (mem_Ioi.mp h))]
  have hstep : ∀ (n : ℕ) (hn : n ≤ 2 * g),
      (∫ s in Ioi ‖r 0‖, f s) =
        (∑ k : Fin (2 * g) with k.val < n, ∫ s in Ioo ‖r k.castSucc‖ ‖r k.succ‖, f s) +
        (∫ s in Ioi ‖r ⟨n, by omega⟩‖, f s) := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      let kn : Fin (2 * g) := ⟨n, hn⟩
      have hfilt : (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val < n + 1) =
          insert kn (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val < n) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kn]; omega
      have hnot : kn ∉ Finset.univ.filter fun k : Fin (2 * g) ↦ k.val < n := by simp [kn]
      have hlt : ‖r kn.castSucc‖ < ‖r kn.succ‖ := hr Fin.castSucc_lt_succ
      have hae : (Ioi ‖r kn.castSucc‖ : Set ℝ) =ᵐ[volume]
          (Ioo ‖r kn.castSucc‖ ‖r kn.succ‖ ∪ Ioi ‖r kn.succ‖ : Set ℝ) :=
        ae_eq_of_subset_sdiff_null (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ hlt.trans h))
          (measure_mono_null (fun s hs ↦ by
            rcases lt_trichotomy s ‖r kn.succ‖ with h | rfl | h
            · exact absurd (Or.inl ⟨hs.1, h⟩) hs.2
            · rfl
            · exact absurd (Or.inr h) hs.2) (measure_singleton _))
      have htail : (∫ s in Ioi ‖r ⟨n, by omega⟩‖, f s) =
          (∫ s in Ioo ‖r kn.castSucc‖ ‖r kn.succ‖, f s) +
          ∫ s in Ioi ‖r ⟨n + 1, by omega⟩‖, f s := by
        change (∫ s in Ioi ‖r kn.castSucc‖, f s) =
          (∫ s in Ioo ‖r kn.castSucc‖ ‖r kn.succ‖, f s) + ∫ s in Ioi ‖r kn.succ‖, f s
        rw [setIntegral_congr_set hae, setIntegral_union
          (Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm (mem_Ioo.mp h1).2 (mem_Ioi.mp h2))
          measurableSet_Ioi
          (hf.mono_set fun _ h ↦ (norm_nonneg _).trans_lt (mem_Ioo.mp h).1)
          (hf.mono_set fun _ h ↦ (norm_nonneg _).trans_lt (hlt.trans (mem_Ioi.mp h)))]
      rw [ih (by omega), htail, hfilt, Finset.sum_insert hnot]; ring
  have hall : (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val < 2 * g) = Finset.univ := by
    ext k; simp
  have h1 := hstep (2 * g) le_rfl
  have hlast : (⟨2 * g, by omega⟩ : Fin (2 * g + 1)) = Fin.last (2 * g) := Fin.ext rfl
  rw [hall] at h1
  rw [hsplit_pt (norm_nonneg (r 0)), h1, hlast]; ring

/-- Splitting a sum over `Fin (2 * g)` into even indices `2m` and odd indices `2m + 1`. -/
theorem sum_fin_two_mul {g : ℕ} (F : Fin (2 * g) → ℂ) :
    (∑ k : Fin (2 * g), F k) =
      (∑ m : Fin g, F ⟨2 * m.val, by omega⟩) + (∑ m : Fin g, F ⟨2 * m.val + 1, by omega⟩) := by
  have hsplit : (Finset.univ : Finset (Fin (2 * g))) =
      (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val % 2 = 0) ∪
      (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val % 2 = 1) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val % 2 = 0)
      (Finset.univ.filter fun k : Fin (2 * g) ↦ k.val % 2 = 1) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj]; congr 1
  · refine (Finset.sum_bij (fun m _ ↦ (⟨2 * m.val, by omega⟩ : Fin (2 * g)))
      (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k hk ↦ ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by
        have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)).symm
  · refine (Finset.sum_bij (fun m _ ↦ (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g)))
      (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k hk ↦ ⟨⟨k.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by
        have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)).symm

/-- Linear change of variable from `Ioo ‖r k.castSucc‖ ‖r k.succ‖` to `[0, 1]`. -/
theorem integral_Ioo_branch_eq_unit {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    (k : Fin (2 * g)) (f : ℝ → ℂ) :
    (∫ s in Ioo ‖r k.castSucc‖ ‖r k.succ‖, f s) =
      ((‖r k.succ‖ - ‖r k.castSucc‖ : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, f ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖) := by
  have hΔ : 0 < ‖r k.succ‖ - ‖r k.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hr Fin.castSucc_lt_succ).le]
  have hcomp := intervalIntegral.integral_comp_mul_add f hΔ.ne' ‖r k.castSucc‖ (a := 0) (b := 1)
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hcomp
  have hsmul : ((‖r k.succ‖ - ‖r k.castSucc‖ : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..1, f ((‖r k.succ‖ - ‖r k.castSucc‖) * t + ‖r k.castSucc‖) =
      ∫ s in ‖r k.castSucc‖..‖r k.succ‖, f s := by
    rw [← Complex.real_smul, hcomp, smul_smul, mul_inv_cancel₀ hΔ.ne', one_smul]
  rw [← hsmul]; congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring

/-- Integrability of the `evenCutPeriod` integrand on `[0, 1]`. -/
theorem intervalIntegrable_evenCutPeriod {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g) :
    IntervalIntegrable (fun t : ℝ ↦ (spiralSeg r ⟨2 * m.val, by omega⟩ t) ^ i.val /
        spiralSqrtPlus c r ‖spiralSeg r ⟨2 * m.val, by omega⟩ t‖ *
        spiralSegDeriv r ⟨2 * m.val, by omega⟩ t) volume 0 1 := by
  let k : Fin (2 * g) := ⟨2 * m.val, by omega⟩
  have hΔ : 0 < ‖r k.succ‖ - ‖r k.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
  have hJ := (slitPlane_cauchy_telescoping hc hr i (F := fun _ ↦ (1 : ℂ))
    (differentiableOn_const 1) zero_le_one (fun _ _ ↦ by simp)
    (FPlus := fun _ ↦ 1) (FMinus := fun _ ↦ 1)
    (fun _ _ _ ↦ tendsto_const_nhds) (fun _ _ _ ↦ tendsto_const_nhds)).1
  have hIoo : IntegrableOn (fun s : ℝ ↦
      ((spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s) * spiralPolarRadDeriv r s 0)
      (Ioo ‖r k.castSucc‖ ‖r k.succ‖) volume := by
    have hJ_sub : IntegrableOn
        (fun s : ℝ ↦ (-(1 / 2 : ℂ)) * (((1 : ℂ) * ((spiralPolar r s 0) ^ i.val /
          spiralSqrtMinus c r s) - (1 : ℂ) * ((spiralPolar r s 0) ^ i.val /
          spiralSqrtPlus c r s)) * spiralPolarRadDeriv r s 0))
        (Ioo ‖r k.castSucc‖ ‖r k.succ‖) volume :=
      (hJ.mono_set fun s hs ↦ (norm_nonneg _).trans_lt (mem_Ioo.mp hs).1).const_mul (-(1 / 2 : ℂ))
    refine hJ_sub.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_even hc hr m hs]
    ring
  have hint_s : IntervalIntegrable (fun s : ℝ ↦
      ((spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s) * spiralPolarRadDeriv r s 0)
      volume ‖r k.castSucc‖ ‖r k.succ‖ := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (hr Fin.castSucc_lt_succ).le]
  have hcomp : IntervalIntegrable (fun t : ℝ ↦
      ((spiralPolar r ((‖r k.succ‖ - ‖r k.castSucc‖) * t + ‖r k.castSucc‖) 0) ^ i.val /
        spiralSqrtPlus c r ((‖r k.succ‖ - ‖r k.castSucc‖) * t + ‖r k.castSucc‖)) *
        spiralPolarRadDeriv r ((‖r k.succ‖ - ‖r k.castSucc‖) * t + ‖r k.castSucc‖) 0)
      volume 0 1 := by
    have := (hint_s.comp_add_right ‖r k.castSucc‖).comp_mul_left (c := ‖r k.succ‖ - ‖r k.castSucc‖)
    rwa [sub_self, zero_div, div_self hΔ.ne'] at this
  have hmul := hcomp.mul_const ((‖r k.succ‖ - ‖r k.castSucc‖ : ℝ) : ℂ)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hmul ⊢
  refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hlin : (‖r k.succ‖ - ‖r k.castSucc‖) * t + ‖r k.castSucc‖ =
      (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ := by ring
  simp only [hlin]
  rw [spiralPolar_seg_eq hr k (Ioo_subset_Icc_self ht),
    norm_spiralSeg_eq r k (Ioo_subset_Icc_self ht), mul_assoc, spiralPolarRadDeriv_seg_eq hr k ht]

/-- **Contour-deformation identity on the spiral-slit plane**: for every `i m : Fin g`, the
canonical $A$-period `periodA c r i m` equals the negated cumulative sum of the even branch-cut
periods `evenCutPeriod c r i j` for `j ≤ m`. -/
theorem periodA_eq_neg_sum_evenCutPeriod {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g) :
    periodA c r i m = -∑ j : Fin g with j ≤ m, evenCutPeriod c r i j := by
  have htel := slitPlane_cauchy_telescoping hc hr i (F := fun _ ↦ (1 : ℂ))
    (differentiableOn_const 1) zero_le_one (fun _ _ ↦ by simp)
    (FPlus := fun _ ↦ 1) (FMinus := fun _ ↦ 1)
    (fun _ _ _ ↦ tendsto_const_nhds) (fun _ _ _ ↦ tendsto_const_nhds)
  let J : ℝ → ℂ := fun s ↦
    ((1 : ℂ) * ((spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s) -
      (1 : ℂ) * ((spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s)) *
      spiralPolarRadDeriv r s 0
  have hR_mem := midRadius_mem_Ioo hr m
  have hR_pos : 0 < midRadius r m := (norm_nonneg _).trans_lt hR_mem.1
  have hA : periodA c r i m = ∫ s in Ioo (0 : ℝ) (midRadius r m), J s := by
    simpa only [periodA_apply, one_mul, J] using htel.2.1 (midRadius r m) hR_pos
  have hsub_ioi : Ioo (0 : ℝ) (midRadius r m) ⊆ Ioi 0 := fun _ h ↦ h.1
  rw [hA, ← Set.inter_eq_right.mpr hsub_ioi, ← setIntegral_indicator measurableSet_Ioo]
  rw [integral_Ioi_split_branchRadii hr (htel.1.indicator measurableSet_Ioo)]
  have h0_zero : (∫ s in Ioo (0 : ℝ) ‖r 0‖, (Ioo 0 (midRadius r m)).indicator J s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    by_cases hsm : s ∈ Ioo 0 (midRadius r m)
    · rw [Set.indicator_of_mem hsm]
      have hav : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := fun k hk ↦ by
        linarith [hr.monotone (Fin.zero_le k), hs.2]
      have hnot := notMem_spiralBranchCuts_of_lt_first hr
        (by rw [norm_spiralPolar r hs.1.le 0]; exact hs.2)
      have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs.1 hav hnot
      simp [J, hbd.1, hbd.2]
    · exact Set.indicator_of_notMem hsm _
  have htail_zero : (∫ s in Ioi ‖r (Fin.last (2 * g))‖,
      (Ioo 0 (midRadius r m)).indicator J s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
    have hle := hr.monotone (Fin.le_last (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)))
    linarith [h.2, hR_mem.2, mem_Ioi.mp hs]
  rw [h0_zero, htail_zero, zero_add, add_zero, sum_fin_two_mul]
  have hodd_zero : (∑ j : Fin g, ∫ s in Ioo ‖r (⟨2 * j.val + 1, by omega⟩ : Fin (2 * g)).castSucc‖
      ‖r (⟨2 * j.val + 1, by omega⟩ : Fin (2 * g)).succ‖,
      (Ioo 0 (midRadius r m)).indicator J s) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    by_cases hsm : s ∈ Ioo 0 (midRadius r m)
    · rw [Set.indicator_of_mem hsm]
      have hs_odd : s ∈ Ioo ‖r ⟨2 * j.val + 1, by omega⟩‖ ‖r ⟨2 * j.val + 2, by omega⟩‖ := hs
      have hs0 : 0 < s := (norm_nonneg _).trans_lt hs_odd.1
      have hav : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := fun k hk ↦ by
        by_cases hle : k.val ≤ 2 * j.val + 1
        · linarith [hr.monotone (show k ≤ ⟨2 * j.val + 1, by omega⟩ from hle), hs_odd.1]
        · linarith [hr.monotone (show ⟨2 * j.val + 2, by omega⟩ ≤ k from by
            change 2 * j.val + 2 ≤ k.val; omega), hs_odd.2]
      have hnot := notMem_spiralBranchCuts_of_norm_mem_Ioo hr j
        (by rw [norm_spiralPolar r hs0.le 0]; exact hs_odd)
      have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs0 hav hnot
      simp [J, hbd.1, hbd.2]
    · exact Set.indicator_of_notMem hsm _
  rw [hodd_zero, add_zero, ← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let k : Fin (2 * g) := ⟨2 * j.val, by omega⟩
  by_cases hjm : j ≤ m
  · simp only [hjm, ↓reduceIte]
    have hsub : Ioo ‖r k.castSucc‖ ‖r k.succ‖ ⊆ Ioo 0 (midRadius r m) := fun s hs ↦ by
      have hle := hr.monotone (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * g + 1)) ≤
        ⟨2 * m.val + 1, by omega⟩ from by change 2 * j.val + 1 ≤ 2 * m.val + 1; omega)
      exact ⟨(norm_nonneg _).trans_lt hs.1, hs.2.trans (hle.trans_lt hR_mem.1)⟩
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ Set.indicator_of_mem (hsub hs) J,
      integral_Ioo_branch_eq_unit hr k, evenCutPeriod_apply,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hρm0 : (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ ∈ Ioo ‖r k.castSucc‖ ‖r k.succ‖ := by
      have hlt : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hρm : (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ ∈
        Ioo ‖r ⟨2 * j.val, by omega⟩‖ ‖r ⟨2 * j.val + 1, by omega⟩‖ := hρm0
    dsimp only [J]
    rw [spiralPolar_seg_eq hr k (Ioo_subset_Icc_self ht),
      norm_spiralSeg_eq r k (Ioo_subset_Icc_self ht),
      spiralSqrtMinus_eq_neg_spiralSqrtPlus_even hc hr j hρm]
    have hseg := spiralPolarRadDeriv_seg_eq hr k ht
    linear_combination (-(2 * ((spiralSeg r k t) ^ i.val /
      spiralSqrtPlus c r ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖)))) * hseg
  · simp only [hjm, ↓reduceIte]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
    have hge := hr.monotone (show (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)) ≤
      k.castSucc from by
        change 2 * m.val + 2 ≤ 2 * j.val
        have : m.val < j.val := not_le.mp hjm; omega)
    linarith [hs.1, h.2, hR_mem.2]

end ContourDeformation


end Hyperelliptic

end
