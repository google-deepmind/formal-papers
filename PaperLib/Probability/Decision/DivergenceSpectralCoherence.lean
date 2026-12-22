/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.SpectralRiskMeasure

import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Quantile

/-!
# General Coherence of Spectral Risk Measures on $L^\infty(P)$ and $L^1(P)$

This module establishes the general coherence theorem for spectral risk measures
$\rho_\sigma(P_f) = \int_0^1 \sigma(u)\,F_f^{-1}(u)\,du$ on arbitrary probability spaces
$(\Omega, P)$:

* `ProbabilityTheory.spectralRiskMeasure_map_add_le` and
  `ProbabilityTheory.isCoherentRiskMeasure_lp_spectralRiskMeasure`: general subadditivity under
  quantile integrability and $L^p$-coherence ($1 \le p \le \infty$) via dyadic step-spectrum
  approximation, finite Kusuoka $\mathrm{CVaR}$ decomposition, and dominated convergence.
* `ProbabilityTheory.lInftySpectralRiskMeasure` and
  `ProbabilityTheory.isCoherentRiskMeasure_lInftySpectralRiskMeasure`: coherence of every spectral
  risk measure with `IsRiskSpectrum σ` (including unbounded $L^1$ spectra) on `Lp ℝ ∞ P`.
* `ProbabilityTheory.l1SpectralRiskMeasure` and
  `ProbabilityTheory.isCoherentRiskMeasure_l1SpectralRiskMeasure`: coherence on `Lp ℝ 1 P` for
  bounded risk spectra, with `ProbabilityTheory.l1SpectralRiskMeasure_cvarSpectrum` identifying
  the $\mathrm{CVaR}$ spectrum with `ProbabilityTheory.l1ExpectedShortfall`.

## Main declarations

* `ProbabilityTheory.spectralRiskMeasure_map_add_le`
* `ProbabilityTheory.isCoherentRiskMeasure_lp_spectralRiskMeasure`
* `ProbabilityTheory.lInftySpectralRiskMeasure`
* `ProbabilityTheory.isCoherentRiskMeasure_lInftySpectralRiskMeasure`
* `ProbabilityTheory.l1SpectralRiskMeasure`
* `ProbabilityTheory.isCoherentRiskMeasure_l1SpectralRiskMeasure`
* `ProbabilityTheory.l1SpectralRiskMeasure_cvarSpectrum`

## References

* Rui Ding, *f-Betas and Portfolio Optimization with f-Divergence induced Risk Measures*,
  arXiv:2302.00452 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section SpectralCoherence

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def dyadicBreakpoints (n : ℕ) : Fin (n + 2) → ℝ :=
  fun k ↦ ((k : ℕ) : ℝ) / ((n : ℝ) + 1)

private lemma dyadicBreakpoints_strictMono (n : ℕ) : StrictMono (dyadicBreakpoints n) := by
  intro i j hij
  dsimp only [dyadicBreakpoints]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

private lemma dyadicBreakpoints_zero (n : ℕ) : dyadicBreakpoints n 0 = 0 := by
  simp [dyadicBreakpoints]

private lemma dyadicBreakpoints_last (n : ℕ) :
    dyadicBreakpoints n (Fin.last (n + 1)) = 1 := by
  dsimp only [dyadicBreakpoints, Fin.val_last]
  push_cast
  exact div_self (by positivity)

private lemma exists_mem_dyadic_interval {n : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ico (dyadicBreakpoints n 0) (dyadicBreakpoints n (Fin.last (n + 1)))) :
    ∃ i : Fin (n + 1),
      u ∈ Set.Ico (dyadicBreakpoints n i.castSucc) (dyadicBreakpoints n i.succ) := by
  classical
  let s := Finset.univ.filter fun i : Fin (n + 1) ↦ dyadicBreakpoints n i.castSucc ≤ u
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩⟩
  let i := s.max' hs
  refine ⟨i, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
  by_cases hlast : i = Fin.last n
  · rw [hlast, Fin.succ_last]; exact hu.2
  · have hlt : i.val + 1 < n + 1 := by
      have hne : i.val ≠ n := fun h ↦ hlast (Fin.ext h); omega
    let i' : Fin (n + 1) := ⟨i.val + 1, hlt⟩
    have hi'_not : i' ∉ s := fun hmem ↦ by
      have hle : i' ≤ i := s.le_max' i' hmem
      simp only [Fin.le_def, i'] at hle; omega
    have hgt : u < dyadicBreakpoints n i'.castSucc := by simpa [s] using hi'_not
    rwa [show i'.castSucc = i.succ from Fin.ext rfl] at hgt

private lemma dyadicStep_le_self {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ stepSpectrum (dyadicBreakpoints n) (fun i ↦ σ (dyadicBreakpoints n i.castSucc)) u ∧
      stepSpectrum (dyadicBreakpoints n) (fun i ↦ σ (dyadicBreakpoints n i.castSucc)) u ≤ σ u := by
  have ht := dyadicBreakpoints_strictMono n
  have ht0 := dyadicBreakpoints_zero n
  have ht1 := dyadicBreakpoints_last n
  have hu' :
      u ∈ Set.Ico (dyadicBreakpoints n 0) (dyadicBreakpoints n (Fin.last (n + 1))) := by
    rw [ht0, ht1]; exact ⟨hu.1.le, hu.2⟩
  obtain ⟨i, hi⟩ := exists_mem_dyadic_interval hu'
  rw [stepSpectrum_eq_of_mem_Ico ht ht1 _ hi]
  have hti_mem : dyadicBreakpoints n i.castSucc ∈ Set.Ico (0 : ℝ) 1 := by
    rw [← ht0, ← ht1]
    exact ⟨ht.monotone (Fin.zero_le _), ht (Fin.castSucc_lt_last i)⟩
  exact ⟨hσ.nonneg _ hti_mem, hσ.monotoneOn hti_mem ⟨hu.1.le, hu.2⟩ hi.1⟩

private lemma dyadicStep_tendsto_ae {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun n ↦
        stepSpectrum (dyadicBreakpoints n) (fun i ↦ σ (dyadicBreakpoints n i.castSucc)) u)
        atTop (𝓝 (σ u)) := by
  have hcount : Set.Countable {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧
      ¬ ContinuousWithinAt σ (Set.Ico (0 : ℝ) 1) u} :=
    hσ.monotoneOn.countable_not_continuousWithinAt
  have hzero : volume {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧
      ¬ ContinuousWithinAt σ (Set.Ico (0 : ℝ) 1) u} = 0 := hcount.measure_zero volume
  have hae_cont : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ContinuousAt σ u := by
    have hae : ∀ᵐ u ∂volume,
        u ∈ Set.Ico (0 : ℝ) 1 → ContinuousWithinAt σ (Set.Ico (0 : ℝ) 1) u :=
      ae_iff.mpr (by simpa only [not_imp] using hzero)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with u hu hcw
    exact (hcw ⟨hu.1.le, hu.2⟩).continuousAt
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ico_self, isOpen_Ioo, hu⟩)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_cont] with u hu hcont
  have hseq (n : ℕ) : ∃ i : Fin (n + 1),
      u ∈ Set.Ico (dyadicBreakpoints n i.castSucc) (dyadicBreakpoints n i.succ) := by
    apply exists_mem_dyadic_interval
    rw [dyadicBreakpoints_zero, dyadicBreakpoints_last]
    exact ⟨hu.1.le, hu.2⟩
  choose idx hidx using hseq
  have heq : (fun n ↦
      stepSpectrum (dyadicBreakpoints n) (fun i ↦ σ (dyadicBreakpoints n i.castSucc)) u) =
      fun n ↦ σ (dyadicBreakpoints n (idx n).castSucc) := funext fun n ↦
    stepSpectrum_eq_of_mem_Ico (dyadicBreakpoints_strictMono n) (dyadicBreakpoints_last n) _
      (hidx n)
  rw [heq]
  have hdiff (n : ℕ) : dyadicBreakpoints n (idx n).succ - dyadicBreakpoints n (idx n).castSucc =
      1 / ((n : ℝ) + 1) := by
    dsimp only [dyadicBreakpoints, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hlim_pt : Tendsto (fun n ↦ dyadicBreakpoints n (idx n).castSucc) atTop (𝓝 u) := by
    have hlo : Tendsto (fun n : ℕ ↦ u - 1 / ((n : ℝ) + 1)) atTop (𝓝 u) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := u)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ (hidx n).1)
    linarith [(hidx n).2, hdiff n]
  exact hcont.tendsto.comp hlim_pt

private lemma spectralRiskMeasure_map_mono {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {f g : Ω → ℝ}
    (hf_ae : AEMeasurable f P) (hg_ae : AEMeasurable g P)
    (hf_srm : IntegrableOn (fun u ↦ σ u * (P.map f).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hg_srm : IntegrableOn (fun u ↦ σ u * (P.map g).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hfg : f ≤ᵐ[P] g) :
    spectralRiskMeasure σ (P.map f) ≤ spectralRiskMeasure σ (P.map g) := by
  refine spectralRiskMeasure_mono_of_cdf_le (fun _ ht ↦ hσ.nonneg_of_mem_Ioo ht)
    hf_srm hg_srm fun x ↦ ?_
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hg_ae measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hf_ae measurableSet_Iic]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hfg] with ω hω hg_le
  exact hω.trans hg_le

/-- **General subadditivity of `spectralRiskMeasure`**: for every risk spectrum `σ` and integrable
random variables `f, g, h` on a probability space `(Ω, P)` with `h =ᵐ[P] f + g` such that
`σ * quantile` is integrable on `(0, 1)` for `f`, `g`, and `h`,
`spectralRiskMeasure σ (P.map h) ≤`
`spectralRiskMeasure σ (P.map f) + spectralRiskMeasure σ (P.map g)`. -/
theorem spectralRiskMeasure_map_add_le {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {f g h : Ω → ℝ}
    (hf_int : Integrable f P) (hg_int : Integrable g P) (hh_int : Integrable h P)
    (hh_ae : h =ᵐ[P] f + g)
    (hf_srm : IntegrableOn (fun u ↦ σ u * (P.map f).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hg_srm : IntegrableOn (fun u ↦ σ u * (P.map g).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hh_srm : IntegrableOn (fun u ↦ σ u * (P.map h).quantile u) (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure σ (P.map h) ≤
      spectralRiskMeasure σ (P.map f) + spectralRiskMeasure σ (P.map g) := by
  have hstep_lim : ∀ {k : Ω → ℝ},
      IntegrableOn (fun u ↦ σ u * (P.map k).quantile u) (Set.Ioo (0 : ℝ) 1) →
      Tendsto (fun n ↦ spectralRiskMeasure (dyadicBreakpoints n |> fun t ↦
          stepSpectrum t (fun i ↦ σ (t i.castSucc))) (P.map k))
        atTop (𝓝 (spectralRiskMeasure σ (P.map k))) := by
    intro k hk_srm
    simp_rw [spectralRiskMeasure_apply]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖σ u * (P.map k).quantile u‖)
      (fun n ↦ ?_) hk_srm.norm (fun n ↦ ?_) ?_
    · have hsm : Measurable (stepSpectrum (dyadicBreakpoints n)
          (fun i ↦ σ (dyadicBreakpoints n i.castSucc))) := by
        rw [stepSpectrum_def]
        refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
        exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator measurableSet_Ico
      exact (hsm.mul (Measure.measurable_quantile _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨h0, hle⟩ := dyadicStep_le_self hσ n hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0,
        abs_of_nonneg (hσ.nonneg_of_mem_Ioo hu)]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · filter_upwards [dyadicStep_tendsto_ae hσ] with u hu
      exact hu.mul_const ((P.map k).quantile u)
  have hstep_sub (n : ℕ) :
      spectralRiskMeasure (stepSpectrum (dyadicBreakpoints n)
        (fun i ↦ σ (dyadicBreakpoints n i.castSucc))) (P.map h) ≤
      spectralRiskMeasure (stepSpectrum (dyadicBreakpoints n)
        (fun i ↦ σ (dyadicBreakpoints n i.castSucc))) (P.map f) +
      spectralRiskMeasure (stepSpectrum (dyadicBreakpoints n)
        (fun i ↦ σ (dyadicBreakpoints n i.castSucc))) (P.map g) := by
    let t := dyadicBreakpoints n
    let s : Fin (n + 1) → ℝ := fun i ↦ σ (t i.castSucc)
    have ht := dyadicBreakpoints_strictMono n
    have ht0 := dyadicBreakpoints_zero n
    have ht1 := dyadicBreakpoints_last n
    have hq_int : ∀ {k : Ω → ℝ}, Integrable k P →
        IntegrableOn (P.map k).quantile (Set.Ioo (0 : ℝ) 1) := fun {k} hk ↦
      (Measure.integrableOn_quantile_iff (P.map k)).mpr
        ((integrable_map_measure aestronglyMeasurable_id hk.aemeasurable).mpr hk)
    rw [spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht ht0 ht1 s (hq_int hh_int),
      spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht ht0 ht1 s (hq_int hf_int),
      spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht ht0 ht1 s (hq_int hg_int),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_add]
    have ht_lt : ∀ k : Fin (n + 1), t k.castSucc < 1 := fun k ↦ ht1 ▸ ht (Fin.castSucc_lt_last k)
    have hs_nn : ∀ i, 0 ≤ s i := fun i ↦
      hσ.nonneg _ ⟨ht0 ▸ ht.monotone (Fin.zero_le _), ht_lt i⟩
    have hs_mono : Monotone s := fun i₁ i₂ hii ↦ hσ.monotoneOn
      ⟨ht0 ▸ ht.monotone (Fin.zero_le _), ht_lt i₁⟩
      ⟨ht0 ▸ ht.monotone (Fin.zero_le _), ht_lt i₂⟩
      (ht.monotone (Fin.castSucc_le_castSucc_iff.mpr hii))
    refine mul_le_mul_of_nonneg_left ?_ (kusuokaWeight_nonneg ht_lt hs_nn hs_mono j)
    rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
    · have ht_val : dyadicBreakpoints n j.castSucc = 0 := by simp [dyadicBreakpoints, hj0]
      have : IsProbabilityMeasure (P.map h) :=
        (Measure.isProbabilityMeasure_map_iff hh_int.aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (P.map f) :=
        (Measure.isProbabilityMeasure_map_iff hf_int.aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (P.map g) :=
        (Measure.isProbabilityMeasure_map_iff hg_int.aemeasurable).mpr inferInstance
      have hid_h : AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map h) :=
        continuous_id.aestronglyMeasurable
      have hid_f : AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map f) :=
        continuous_id.aestronglyMeasurable
      have hid_g : AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map g) :=
        continuous_id.aestronglyMeasurable
      rw [ht_val, expectedShortfall_zero, expectedShortfall_zero, expectedShortfall_zero,
        integral_map hh_int.aemeasurable hid_h,
        integral_map hf_int.aemeasurable hid_f,
        integral_map hg_int.aemeasurable hid_g,
        integral_congr_ae hh_ae]
      simp only [Pi.add_apply]
      rw [integral_add hf_int hg_int]
    · have hmem : dyadicBreakpoints n j.castSucc ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (Nat.cast_pos.mpr hj_pos) (by positivity), ht_lt j⟩
      rw [← rvExpectedShortfall_apply, ← rvExpectedShortfall_apply, ← rvExpectedShortfall_apply,
        rvExpectedShortfall_congr_ae hh_ae]
      exact rvExpectedShortfall_add_le hmem hf_int hg_int
  exact le_of_tendsto_of_tendsto (hstep_lim hh_srm) ((hstep_lim hf_srm).add (hstep_lim hg_srm))
    (Eventually.of_forall hstep_sub)

/-- **General $L^p$-coherence of spectral risk measures**: for any `1 ≤ p ≤ ∞` and risk
spectrum `σ`, if `σ * (P.map f).quantile` is integrable on `(0, 1)` for every `f : Lp ℝ p P`,
then `fun f : Lp ℝ p P ↦ spectralRiskMeasure σ (P.map f)` is a coherent risk measure on
`Lp ℝ p P` relative to `Lp.const p P (1 : ℝ)`. -/
theorem isCoherentRiskMeasure_lp_spectralRiskMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    (h_srm : ∀ f : Lp ℝ p P,
      IntegrableOn (fun u ↦ σ u * (P.map f).quantile u) (Set.Ioo (0 : ℝ) 1)) :
    IsCoherentRiskMeasure (Lp.const p P (1 : ℝ))
      (fun f : Lp ℝ p P ↦ spectralRiskMeasure σ (P.map f)) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · exact spectralRiskMeasure_map_mono hσ (Lp.aestronglyMeasurable f).aemeasurable
      (Lp.aestronglyMeasurable g).aemeasurable (h_srm f) (h_srm g) ((Lp.coeFn_le f g).mpr hfg)
  · have hae : ((f + c • Lp.const p P (1 : ℝ) : Lp ℝ p P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const p P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const p P (1 : ℝ)), Lp.coeFn_const p P (1 : ℝ)]
        with ω hadd hsmul hconst
      simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
        smul_eq_mul, mul_one]
    have : IsProbabilityMeasure (P.map f) :=
      (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable f).aemeasurable).mpr
        inferInstance
    have hadd_m : Measurable (fun x : ℝ ↦ x + c) := measurable_id.add measurable_const
    have hmap : Measure.map (fun ω ↦ f ω + c) P = (P.map f).map (· + c) :=
      (AEMeasurable.map_map_of_aemeasurable hadd_m.aemeasurable
        (Lp.aestronglyMeasurable f).aemeasurable).symm
    rw [Measure.map_congr hae, hmap]
    exact spectralRiskMeasure_map_add_const hσ.setIntegral_eq_one (h_srm f) c
  · have : IsProbabilityMeasure (P.map f) :=
      (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable f).aemeasurable).mpr
        inferInstance
    have hmul_m : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
    have hmap : Measure.map (fun ω ↦ c * f ω) P = (P.map f).map (c * ·) :=
      (AEMeasurable.map_map_of_aemeasurable hmul_m.aemeasurable
        (Lp.aestronglyMeasurable f).aemeasurable).symm
    have hsmul_ae : (c • (f : Ω → ℝ)) =ᵐ[P] fun ω ↦ c * f ω := ae_of_all _ fun _ ↦ rfl
    rw [Measure.map_congr ((Lp.coeFn_smul c f).trans hsmul_ae), hmap]
    exact spectralRiskMeasure_map_const_mul σ (P.map f) hc
  · exact spectralRiskMeasure_map_add_le hσ ((Lp.memLp f).integrable Fact.out)
      ((Lp.memLp g).integrable Fact.out) ((Lp.memLp (f + g)).integrable Fact.out)
      (Lp.coeFn_add f g) (h_srm f) (h_srm g) (h_srm (f + g))

private lemma lInfty_quantile_bdd {P : Measure Ω} [IsProbabilityMeasure P] (f : Lp ℝ ∞ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1, |(P.map f).quantile u| ≤ M := by
  have hmem := Lp.memLp f
  have hlt : eLpNormEssSup (f : Ω → ℝ) P < ⊤ := by
    have he := hmem.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at he
  rw [eLpNormEssSup_lt_top_iff_isBoundedUnder] at hlt
  rcases hlt with ⟨C, hC⟩
  have hIcc_P : ∀ᵐ ω ∂P, (f : Ω → ℝ) ω ∈ Set.Icc (-(C : ℝ)) (C : ℝ) := by
    filter_upwards [eventually_map.mp hC] with ω hω
    have h1 : |f ω| ≤ (C : ℝ) := by
      simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hω
    exact abs_le.mp h1
  have hIcc_map : ∀ᵐ x ∂(P.map f), x ∈ Set.Icc (-(C : ℝ)) (C : ℝ) :=
    (ae_map_iff (Lp.aestronglyMeasurable f).aemeasurable measurableSet_Icc).mpr hIcc_P
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff
      (Lp.aestronglyMeasurable f).aemeasurable).mpr inferInstance
  refine ⟨(C : ℝ), C.coe_nonneg, fun u hu ↦ abs_le.mpr ?_⟩
  exact ordConnected_Icc.quantile_mem hIcc_map hu.1 hu.2

private lemma lInfty_srm_integrableOn {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) (f : Lp ℝ ∞ P) :
    IntegrableOn (fun u ↦ σ u * (P.map f).quantile u) (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨M, _, hM⟩ := lInfty_quantile_bdd f
  have hm_σ := hσ.integrableOn.aestronglyMeasurable
  have hm_q : AEStronglyMeasurable (fun u ↦ (P.map f).quantile u)
      (volume.restrict (Set.Ioo 0 1)) :=
    (Measure.measurable_quantile _).aestronglyMeasurable
  refine (hσ.integrableOn.const_mul M).mono' (hm_σ.mul hm_q) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ.nonneg_of_mem_Ioo hu), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM u hu) (hσ.nonneg_of_mem_Ioo hu)

/-- Bundled spectral risk measure on `Lp ℝ ∞ P` for risk spectrum `σ`. -/
@[expose] noncomputable def lInftySpectralRiskMeasure (P : Measure Ω) (σ : ℝ → ℝ)
    (f : Lp ℝ ∞ P) : ℝ :=
  spectralRiskMeasure σ (P.map f)

/-- Definitional equality for `ProbabilityTheory.lInftySpectralRiskMeasure`. -/
lemma lInftySpectralRiskMeasure_def (P : Measure Ω) (σ : ℝ → ℝ) :
    lInftySpectralRiskMeasure P σ = fun f : Lp ℝ ∞ P ↦ spectralRiskMeasure σ (P.map f) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lInftySpectralRiskMeasure`. -/
@[simp, grind =]
lemma lInftySpectralRiskMeasure_apply (P : Measure Ω) (σ : ℝ → ℝ) (f : Lp ℝ ∞ P) :
    lInftySpectralRiskMeasure P σ f = spectralRiskMeasure σ (P.map f) := rfl

/-- **Coherence of spectral risk measures on $L^\infty(P)$**: for every valid risk spectrum `σ`
(including unbounded $L^1$ spectra) and every probability measure `P`,
`lInftySpectralRiskMeasure P σ` is a coherent risk measure on `Lp ℝ ∞ P` relative to
`Lp.const ∞ P 1`. -/
theorem isCoherentRiskMeasure_lInftySpectralRiskMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    IsCoherentRiskMeasure (Lp.const ∞ P (1 : ℝ)) (lInftySpectralRiskMeasure P σ) :=
  isCoherentRiskMeasure_lp_spectralRiskMeasure hσ (lInfty_srm_integrableOn hσ)

private lemma l1_srm_integrableOn {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ → ℝ}
    (hσ : IsRiskSpectrum σ) {C : ℝ} (hσ_bdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, σ t ≤ C)
    (f : Lp ℝ 1 P) :
    IntegrableOn (fun u ↦ σ u * (P.map f).quantile u) (Set.Ioo (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff
      (Lp.aestronglyMeasurable f).aemeasurable).mpr inferInstance
  have hq : IntegrableOn (P.map f).quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff (P.map f)).mpr
      ((integrable_map_measure aestronglyMeasurable_id
        (Lp.aestronglyMeasurable f).aemeasurable).mpr (L1.integrable_coeFn f))
  refine (hq.abs.const_mul C).mono'
    (hσ.integrableOn.aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ.nonneg_of_mem_Ioo hu)]
  exact mul_le_mul_of_nonneg_right (hσ_bdd u ⟨hu.1.le, hu.2⟩) (abs_nonneg _)

/-- Bundled spectral risk measure on `Lp ℝ 1 P` for risk spectrum `σ`. -/
@[expose] noncomputable def l1SpectralRiskMeasure (P : Measure Ω) (σ : ℝ → ℝ)
    (f : Lp ℝ 1 P) : ℝ :=
  spectralRiskMeasure σ (P.map f)

/-- Definitional equality for `ProbabilityTheory.l1SpectralRiskMeasure`. -/
lemma l1SpectralRiskMeasure_def (P : Measure Ω) (σ : ℝ → ℝ) :
    l1SpectralRiskMeasure P σ = fun f : Lp ℝ 1 P ↦ spectralRiskMeasure σ (P.map f) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.l1SpectralRiskMeasure`. -/
@[simp, grind =]
lemma l1SpectralRiskMeasure_apply (P : Measure Ω) (σ : ℝ → ℝ) (f : Lp ℝ 1 P) :
    l1SpectralRiskMeasure P σ f = spectralRiskMeasure σ (P.map f) := rfl

/-- **Coherence of bounded spectral risk measures on $L^1(P)$**: if `σ` is a bounded risk spectrum
(`∀ t ∈ Ico 0 1, σ t ≤ C`), then `l1SpectralRiskMeasure P σ` is a coherent risk measure on
`Lp ℝ 1 P` relative to `Lp.const 1 P 1`. -/
theorem isCoherentRiskMeasure_l1SpectralRiskMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {C : ℝ} (hσ_bdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, σ t ≤ C) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1SpectralRiskMeasure P σ) :=
  isCoherentRiskMeasure_lp_spectralRiskMeasure hσ (l1_srm_integrableOn hσ hσ_bdd)

/-- At the $\mathrm{CVaR}$ spectrum `cvarSpectrum α` (`α ∈ Ioo 0 1`), `l1SpectralRiskMeasure`
equals `l1ExpectedShortfall`. -/
theorem l1SpectralRiskMeasure_cvarSpectrum (P : Measure Ω) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (f : Lp ℝ 1 P) :
    l1SpectralRiskMeasure P (cvarSpectrum α) f = l1ExpectedShortfall P α f := by
  rw [l1SpectralRiskMeasure_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply,
    spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall ⟨hα.1.le, hα.2⟩]

end SpectralCoherence

end ProbabilityTheory
