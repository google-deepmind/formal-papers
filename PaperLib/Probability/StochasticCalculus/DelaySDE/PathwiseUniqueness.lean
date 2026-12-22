module

public import PaperLib.Probability.StochasticCalculus.DelaySDE.Basic
public import Mathlib.Probability.Process.Stopping

import PaperLib.Probability.StochasticCalculus.DelaySupremumL2
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.Stopping

/-!
# Stopped Local and Global Pathwise Uniqueness for Lipschitz Delay SDEs

This module proves stopped local pathwise uniqueness and global pathwise uniqueness for strong
solutions of multidimensional Brownian stochastic differential delay equations (SDDEs) without any
initial moment assumption on `ξ`, via null-augmentation continuous modifications, ball-exit
stopping localization, and iterated Doob `L²` maximal Grönwall bounds.

## Main declarations

* `ProbabilityTheory.isMultiBrownianDelaySDESolution_stopped_indist_of_eqOn`
* `ProbabilityTheory.isMultiBrownianDelaySDESolution_indist_of_lipschitz`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section DelaySDESolutionsUniqueness

private lemma integral_Iic_eq_Ioc_delay_uniq {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma brownianIntegrable_of_isStronglyPredictable_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ}
    (hφ : IsStronglyPredictable ℱ φ) (M : ℝ) (hbd : ∀ s ω, ‖φ s ω‖ ≤ M) :
    BrownianIntegrable ℱ P φ := by
  refine ⟨hφ, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hφ.mono ℱ.predictable_le_prod).aestronglyMeasurable M
    (.of_forall fun p ↦ hbd p.1 p.2)

private lemma norm_le_of_le_hittingAfter_ball {E Ω : Type*} [NormedAddCommGroup E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : Continuous (fun t ↦ X t ω)) {r : ℝ}
    (h0 : ‖X 0 ω‖ ≤ r) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ Function.hittingAfter (X · ω) (Metric.ball 0 r)ᶜ 0) :
    ‖X s ω‖ ≤ r := by
  have hset : (Metric.ball (0 : E) r)ᶜ = norm ⁻¹' Set.Ici r := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  rw [hset, ← Function.hittingAfter_comp] at hs
  exact hc.norm.le_of_le_hittingAfter_Ici (X := fun t ω ↦ ‖X t ω‖) zero_le h0 hs

private lemma gated_delay_coeff_brownianIntegrable {d Ω : Type*} [Fintype d]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {φ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → ℝ}
    (hφ_cont : Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ φ p.1 p.2))
    {R : ℕ} {τR : Ω → WithTop ℝ≥0} (hτR : IsStoppingTime ℱ τR)
    {M_R : ℝ} (hM_R_nn : 0 ≤ M_R)
    (hφ_bd : ∀ x y, ‖x‖ ≤ (R : ℝ) + 1 → ‖y‖ ≤ (R : ℝ) + 1 → ‖φ x y‖ ≤ M_R)
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hW_ad : Adapted ℱ W)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_tau : ∀ ω (s : ℝ≥0), ((0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω) →
      ‖ξ ω‖ ≤ (R : ℝ) + 1 ∧ ∀ u ≤ s, ‖W u ω‖ ≤ (R : ℝ) + 1) :
    BrownianIntegrable ℱ P (fun s ω ↦
      if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
        φ (predictableLeftSample W s ω) (delayPredictableSample τf ξ W s ω)
      else 0) := by
  have hpredW := isStronglyPredictable_predictableLeftSample fun t ↦ (hW_ad t).stronglyMeasurable
  have hpredD := isStronglyPredictable_delayPredictableSample hτf_meas hτf_nonneg hξ_meas hW_ad
  have hcomp : IsStronglyPredictable ℱ (fun s ω ↦
      φ (predictableLeftSample W s ω) (delayPredictableSample τf ξ W s ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hφ_cont.stronglyMeasurable.comp_measurable (hpredW.measurable.prodMk hpredD.measurable)
  refine brownianIntegrable_of_isStronglyPredictable_bdd
    (hcomp.ite_Ioc (isStoppingTime_const ℱ 0) hτR) M_R fun s ω ↦ ?_
  by_cases hg : (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω
  · rw [ite_eq_left hg]
    obtain ⟨hξ_bd, hW_bd⟩ := hW_tau ω s hg
    refine hφ_bd _ _ ?_ ?_
    · rw [predictableLeftSample_eq_of_continuous (hcW ω) s]; exact hW_bd s le_rfl
    · rw [delayPredictableSample_eq_of_continuous (hcW ω) s]
      exact norm_extendedDelayPath_le hξ_bd hW_bd (sub_le_self _ (hτf_nonneg s))
  · rw [ite_eq_right hg, norm_zero]; exact hM_R_nn

private lemma stoppedProcess_delaySDESol_eq_gated {d κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    {bW b₂ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σW σ₂ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    {W W' : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hW : IsMultiBrownianDelaySDESolution hB τf ξ bW σW W)
    (hcW' : ∀ ω, Continuous (fun t ↦ W' t ω)) (hW'_ind : W' ≡ᵐ[P] W)
    {τR : Ω → WithTop ℝ≥0} (hτR : IsStoppingTime (ℱ.ambientNullAugmentation P) τR)
    (hb_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τR ω →
      bW (W s ω) (extendedDelayPath (ξ ω) (fun u ↦ W u ω) ((s : ℝ) - τf s)) =
        b₂ (W s ω) (extendedDelayPath (ξ ω) (fun u ↦ W u ω) ((s : ℝ) - τf s)))
    (hσ_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τR ω →
      σW (predictableLeftSample W s ω) (delayPredictableSample τf ξ W s ω) =
        σ₂ (predictableLeftSample W s ω) (delayPredictableSample τf ξ W s ω))
    (j : d)
    (hβW_bi : BrownianIntegrable (ℱ.ambientNullAugmentation P) P (fun s ω ↦
      if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
        (b₂ (predictableLeftSample W' s ω) (delayPredictableSample τf ξ W' s ω)).ofLp j
      else 0))
    (hγW_bi : ∀ k, BrownianIntegrable (ℱ.ambientNullAugmentation P) P (fun s ω ↦
      if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
        (σ₂ (predictableLeftSample W' s ω) (delayPredictableSample τf ξ W' s ω) k).ofLp j
      else 0)) :
    (fun s ω ↦ (MeasureTheory.stoppedProcess W' τR s ω).ofLp j) ≡ᵐ[P] fun s ω ↦
      (ξ ω (clampDelayTime τ 0)).ofLp j +
        (∫ u in Set.Ioc 0 s,
          (if (0 : WithTop ℝ≥0) < u ∧ (u : WithTop ℝ≥0) ≤ τR ω then
            (b₂ (predictableLeftSample W' u ω) (delayPredictableSample τf ξ W' u ω)).ofLp j
          else 0) ∂nnvolume) +
        indepMultiIto hB.ambientNullAugmentation (fun k s ω ↦
          if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
            (σ₂ (predictableLeftSample W' s ω) (delayPredictableSample τf ξ W' s ω) k).ofLp j
          else 0) s ω := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hle : ℱ ≤ 𝒢 := (Filtration.ambientNullAugmentation P).le_closure ℱ
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  let σW_j : κ → ℝ≥0 → Ω → ℝ := fun k s ω ↦
    (σW (predictableLeftSample W s ω) (delayPredictableSample τf ξ W s ω) k).ofLp j
  let βW (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
      (b₂ (predictableLeftSample W' s ω) (delayPredictableSample τf ξ W' s ω)).ofLp j
    else 0
  let γW (k : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
      (σ₂ (predictableLeftSample W' s ω) (delayPredictableSample τf ξ W' s ω) k).ofLp j
    else 0
  have h_lhs_cont : ∀ᵐ ω ∂P,
      Continuous (fun s ↦ (MeasureTheory.stoppedProcess W' τR s ω).ofLp j) :=
    .of_forall fun ω ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp
      (continuous_stoppedProcess (hcW' ω) τR)
  have h_rhs_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ (ξ ω (clampDelayTime τ 0)).ofLp j +
      (∫ u in Set.Ioc 0 s, βW u ω ∂nnvolume) + indepMultiIto hB' γW s ω) := by
    filter_upwards [hB'.ae_continuous_indepMultiIto hcB hγW_bi,
      hβW_bi.locallyBrownianIntegrable.ae_integrableOn] with ω hcI hint
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hint)).add hcI
  rw [indist_iff_forall_ae_eq h_lhs_cont h_rhs_cont]
  intro t
  have hloc_aug (k : κ) :
      (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (σW_j k) ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σW_j k) :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
      (hcB k) (hW.locallyBrownianIntegrable k j)
  have hstop_ito :
      MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' σW_j) τR ≡ᵐ[P]
        multiLocalItoIntegral hB'
          (fun k (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τR ω then σW_j k s ω else 0) :=
    hB'.stoppedProcess_multiLocalItoIntegral_indist hcB
      (fun k ↦ locallyBrownianIntegrable_mono hle (hW.locallyBrownianIntegrable k j)) hτR
  have hloc_eq (k : κ) : ∀ᵐ ω ∂P,
      (∀ s ∈ Set.Ioc 0 t,
        (if (s : WithTop ℝ≥0) ≤ τR ω then σW_j k s ω else 0) = γW k s ω) →
      (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τR ω then σW_j k s ω else 0) t ω =
        (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (γW k) t ω :=
    (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_on_event_ae
      (hcB k) ((locallyBrownianIntegrable_mono hle (hW.locallyBrownianIntegrable k j)).ite_le hτR)
      (hγW_bi k) t
  filter_upwards [hW'_ind, hW.ae_eq_decomp j, ae_all_iff.mpr hloc_aug, hstop_ito,
    ae_all_iff.mpr hloc_eq, hb_eq, hσ_eq]
    with ω hW'ω hdecω haugω hstopω hlocω hbω hσω
  have hmin_r : ∃ r : ℝ≥0, r ≤ t ∧ (r : WithTop ℝ≥0) ≤ τR ω ∧
      min (t : WithTop ℝ≥0) (τR ω) = r := by
    cases hτ : τR ω with
    | top => exact ⟨t, le_rfl, le_top, min_eq_left le_top⟩
    | coe u =>
        exact ⟨min t u, min_le_left _ _, WithTop.coe_le_coe.mpr (min_le_right _ _), by simp⟩
  obtain ⟨r, hrt, hrτ, hmin⟩ := hmin_r
  have hcWω : Continuous (fun u ↦ W u ω) := (hcW' ω).congr fun u ↦ hW'ω u
  have hpl_eq (s : ℝ≥0) : predictableLeftSample W s ω = predictableLeftSample W' s ω := by
    rw [predictableLeftSample_eq_of_continuous hcWω,
      predictableLeftSample_eq_of_continuous (hcW' ω), hW'ω s]
  have hdl_eq (s : ℝ≥0) :
      delayPredictableSample τf ξ W s ω = delayPredictableSample τf ξ W' s ω := by
    rw [delayPredictableSample_eq_of_continuous hcWω,
      delayPredictableSample_eq_of_continuous (hcW' ω)]
    simp_rw [extendedDelayPath_def, hW'ω]
  have hst_eq : MeasureTheory.stoppedProcess W' τR t ω = W r ω := by
    dsimp only [stoppedProcess]; rw [hmin]; exact hW'ω r
  have hI_stop : multiLocalItoIntegral hB σW_j r ω = multiLocalItoIntegral hB' σW_j r ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (haugω k r).symm
  have hI_eq : multiLocalItoIntegral hB' σW_j r ω = indepMultiIto hB' γW t ω := by
    have hs1 : stoppedProcess (multiLocalItoIntegral hB' σW_j) τR t ω =
        multiLocalItoIntegral hB' σW_j r ω := by
      dsimp only [stoppedProcess]; rw [hmin]; rfl
    rw [← hs1, hstopω t]
    simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
    refine Finset.sum_congr rfl fun k _ ↦ hlocω k fun s hs ↦ ?_
    by_cases hsτ : (s : WithTop ℝ≥0) ≤ τR ω
    · have hσ12 := hσω s hs.1 hsτ
      have hg : (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω :=
        ⟨WithTop.coe_lt_coe.mpr hs.1, hsτ⟩
      simp only [σW_j, γW, ite_eq_left hsτ, ite_eq_left hg, ← hpl_eq s, ← hdl_eq s, hσ12]
    · have hg : ¬ ((0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω) := fun h ↦ hsτ h.2
      simp only [γW, ite_eq_right hsτ, ite_eq_right hg]
  have hdrift_eq : ∫ s in Set.Iic r,
      (bW (W s ω) (extendedDelayPath (ξ ω) (fun u ↦ W u ω) ((s : ℝ) - τf s))).ofLp j ∂nnvolume =
      ∫ s in Set.Ioc 0 t, βW s ω ∂nnvolume := by
    rw [integral_Iic_eq_Ioc_delay_uniq]
    have hind_eq : (Set.Ioc 0 r).indicator (fun s ↦
        (bW (W s ω) (extendedDelayPath (ξ ω) (fun u ↦ W u ω) ((s : ℝ) - τf s))).ofLp j) =
        (Set.Ioc 0 t).indicator (fun s ↦ βW s ω) := by
      ext s
      by_cases hst : s ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hst]
        by_cases hsτ : (s : WithTop ℝ≥0) ≤ τR ω
        · have hsr : s ≤ r := by
            rw [← WithTop.coe_le_coe, ← hmin]; exact le_min (WithTop.coe_le_coe.mpr hst.2) hsτ
          rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 r from ⟨hst.1, hsr⟩)]
          have hb12 := hbω s hst.1 hsτ
          have hpx : W s ω = predictableLeftSample W' s ω := by
            rw [predictableLeftSample_eq_of_continuous (hcW' ω), hW'ω s]
          have hdx : extendedDelayPath (ξ ω) (fun u ↦ W u ω) ((s : ℝ) - τf s) =
              delayPredictableSample τf ξ W' s ω := by
            rw [← hdl_eq s, delayPredictableSample_eq_of_continuous hcWω]
          have hg : (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω :=
            ⟨WithTop.coe_lt_coe.mpr hst.1, hsτ⟩
          simp only [βW, ite_eq_left hg]
          rw [hb12, hpx, hdx]
        · have hnr : s ∉ Set.Ioc 0 r := fun hr' ↦
            hsτ ((WithTop.coe_le_coe.mpr hr'.2).trans hrτ)
          have hg : ¬ ((0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω) := fun h ↦ hsτ h.2
          rw [Set.indicator_of_notMem hnr]; simp only [βW, ite_eq_right hg]
      · have hnr : s ∉ Set.Ioc 0 r := fun hr' ↦ hst ⟨hr'.1, hr'.2.trans hrt⟩
        rw [Set.indicator_of_notMem hst, Set.indicator_of_notMem hnr]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, hind_eq]
  dsimp only [σW_j] at hI_stop
  dsimp only [γW] at hI_eq
  dsimp only [βW] at hdrift_eq
  rw [hst_eq, hdecω r, hI_stop, hI_eq, hdrift_eq, add_right_comm]

private lemma stopped_delay_diff_lip_bound {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_nonneg : ∀ s, 0 ≤ τf s)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    {L : ℝ} {b₂ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ₂ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hlip : IsMultiLipschitzDelaySDECoeff L b₂ σ₂)
    {X' Y' : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hcX' : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hcY' : ∀ ω, Continuous (fun t ↦ Y' t ω))
    (τR : Ω → WithTop ℝ≥0) (ω : Ω) (s : ℝ≥0) :
    (∑ i : d,
      ((if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
          (b₂ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω)).ofLp i else 0) -
       (if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
          (b₂ (predictableLeftSample Y' s ω) (delayPredictableSample τf ξ Y' s ω)).ofLp i else 0)) ^
        2 ≤
      4 * L ^ 2 * ∑ i : d, runningSupDelay (fun v ω' ↦
        (MeasureTheory.stoppedProcess X' τR v ω' -
          MeasureTheory.stoppedProcess Y' τR v ω').ofLp i) s ω ^ 2) ∧
    (∑ i : d, ∑ k : κ,
      ((if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
          (σ₂ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω) k).ofLp i
        else 0) -
       (if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
          (σ₂ (predictableLeftSample Y' s ω) (delayPredictableSample τf ξ Y' s ω) k).ofLp i
        else 0)) ^ 2 ≤
      4 * L ^ 2 * ∑ i : d, runningSupDelay (fun v ω' ↦
        (MeasureTheory.stoppedProcess X' τR v ω' -
          MeasureTheory.stoppedProcess Y' τR v ω').ofLp i) s ω ^ 2) := by
  have ⟨_, hlip_b, hlip_σ⟩ := isMultiLipschitzDelaySDECoeff_iff.mp hlip
  by_cases hg : (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω
  · have hsam_eq {W' : ℝ≥0 → Ω → EuclideanSpace ℝ d} (hcW' : Continuous (fun t ↦ W' t ω)) :
        predictableLeftSample W' s ω =
          predictableLeftSample (MeasureTheory.stoppedProcess W' τR) s ω ∧
        delayPredictableSample τf ξ W' s ω =
          delayPredictableSample τf ξ (MeasureTheory.stoppedProcess W' τR) s ω := by
      have hcWst := continuous_stoppedProcess hcW' τR
      refine ⟨?_, ?_⟩
      · rw [predictableLeftSample_eq_of_continuous hcW',
          predictableLeftSample_eq_of_continuous hcWst]
        exact (stoppedProcess_eq_of_le hg.2).symm
      · by_cases hs0 : (s : ℝ) - τf s ≤ 0
        · simp only [delayPredictableSample_apply, hs0, ↓reduceIte]
        · have hr_le : ((s : ℝ) - τf s).toNNReal ≤ s :=
            Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s])
          simp only [delayPredictableSample_apply, hs0, ↓reduceIte]
          rw [predictableLeftSample_eq_of_continuous hcW',
            predictableLeftSample_eq_of_continuous hcWst]
          exact (stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans hg.2)).symm
    obtain ⟨hpx, hdx⟩ := hsam_eq (hcX' ω)
    obtain ⟨hpy, hdy⟩ := hsam_eq (hcY' ω)
    have hdel := delay_diff_sq_sum_le hτf_nonneg ξ
      (continuous_stoppedProcess (hcX' ω) τR) (continuous_stoppedProcess (hcY' ω) τR) s
    refine ⟨?_, ?_⟩
    · have h1 : ∑ i : d,
          ((if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
              (b₂ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω)).ofLp i
            else 0) -
           (if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
              (b₂ (predictableLeftSample Y' s ω) (delayPredictableSample τf ξ Y' s ω)).ofLp i
            else 0)) ^ 2 =
          ‖b₂ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω) -
            b₂ (predictableLeftSample Y' s ω)
              (delayPredictableSample τf ξ Y' s ω)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs, ite_eq_left hg, ite_eq_left hg]; rfl
      have hlb := pow_le_pow_left₀ (norm_nonneg _)
        (hlip_b (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω)
          (predictableLeftSample Y' s ω) (delayPredictableSample τf ξ Y' s ω)) 2
      rw [mul_pow, hpx, hpy, hdx, hdy] at hlb
      rw [h1, hpx, hpy, hdx, hdy]
      refine (hlb.trans (mul_le_mul_of_nonneg_left hdel (sq_nonneg L))).trans_eq ?_
      ring
    · have h1 : ∑ i : d, ∑ k : κ,
          ((if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
              (σ₂ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω) k).ofLp i
            else 0) -
           (if (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR ω then
              (σ₂ (predictableLeftSample Y' s ω) (delayPredictableSample τf ξ Y' s ω) k).ofLp i
            else 0)) ^ 2 =
          ∑ k : κ, ‖σ₂ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω) k -
            σ₂ (predictableLeftSample Y' s ω)
              (delayPredictableSample τf ξ Y' s ω) k‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, ite_eq_left hg, ite_eq_left hg]; rfl
      have hls := hlip_σ (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω)
        (predictableLeftSample Y' s ω) (delayPredictableSample τf ξ Y' s ω)
      rw [mul_pow, hpx, hpy, hdx, hdy] at hls
      rw [h1, hpx, hpy, hdx, hdy]
      refine (hls.trans (mul_le_mul_of_nonneg_left hdel (sq_nonneg L))).trans_eq ?_
      ring
  · have hnn : 0 ≤ 4 * L ^ 2 * ∑ i : d, runningSupDelay (fun v ω' ↦
        (MeasureTheory.stoppedProcess X' τR v ω' -
          MeasureTheory.stoppedProcess Y' τR v ω').ofLp i) s ω ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg L))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [ite_eq_right hg, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact ⟨hnn, hnn⟩

/-- **Stopped local pathwise uniqueness for globally Lipschitz delay SDEs**: if `X` solves the
SDDE for `(b₁, σ₁)` and `Y` solves the SDDE for globally `L`-Lipschitz `(b₂, σ₂)` with the same
`ℱ 0`-measurable initial data `ξ`, and if `b₁ = b₂`, `σ₁ = σ₂` on a set `U` containing `ξ` and
`X` up to stopping time `τstop` (whenever `0 < τstop ω`), then `stoppedProcess X τstop ≡ᵐ[P]
stoppedProcess Y τstop` (with no initial moment assumption on `ξ`). -/
theorem isMultiBrownianDelaySDESolution_stopped_indist_of_eqOn
    {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {b₁ b₂ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ₁ σ₂ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    {L : ℝ} (hlip : IsMultiLipschitzDelaySDECoeff L b₂ σ₂)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX : IsMultiBrownianDelaySDESolution hB τf ξ b₁ σ₁ X)
    (hY : IsMultiBrownianDelaySDESolution hB τf ξ b₂ σ₂ Y)
    {U : Set (EuclideanSpace ℝ d)}
    (heq_b : ∀ x ∈ U, ∀ y ∈ U, b₁ x y = b₂ x y)
    (heq_σ : ∀ x ∈ U, ∀ y ∈ U, σ₁ x y = σ₂ x y)
    {τstop : Ω → WithTop ℝ≥0} (hτstop : IsStoppingTime ℱ τstop)
    (hξ_in : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τstop ω → ∀ r : Set.Icc (-(τ : ℝ)) 0, ξ ω r ∈ U)
    (hX_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (0 : WithTop ℝ≥0) < τstop ω → (t : WithTop ℝ≥0) ≤ τstop ω → X t ω ∈ U) :
    MeasureTheory.stoppedProcess X τstop ≡ᵐ[P] MeasureTheory.stoppedProcess Y τstop := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hle : ℱ ≤ 𝒢 := (Filtration.ambientNullAugmentation P).le_closure ℱ
  have hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  obtain ⟨X', hX'_ad, hX'_cont, hX'_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hX.adapted hX.ae_continuous
  obtain ⟨Y', hY'_ad, hY'_cont, hY'_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hY.adapted hY.ae_continuous
  have hτstop' : IsStoppingTime 𝒢 τstop := hτstop.mono_filtration hle
  have hξ_meas' : StronglyMeasurable[𝒢 0] ξ := hξ_meas.mono (hle 0)
  have hξ0_sm : StronglyMeasurable[𝒢 0] (fun ω ↦ ξ ω (clampDelayTime τ 0)) :=
    ((ContinuousMap.measurable_eval (clampDelayTime τ 0)).comp
      hξ_meas'.measurable).stronglyMeasurable
  let τX (R : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦
    Function.hittingAfter (X' · ω) (Metric.ball (0 : EuclideanSpace ℝ d) ((R : ℝ) + 1))ᶜ 0
  let τY (R : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦
    Function.hittingAfter (Y' · ω) (Metric.ball (0 : EuclideanSpace ℝ d) ((R : ℝ) + 1))ᶜ 0
  have hτX (R : ℕ) : IsStoppingTime 𝒢 (τX R) :=
    hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0
  have hτY (R : ℕ) : IsStoppingTime 𝒢 (τY R) :=
    hY'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hY'_cont Metric.isOpen_ball 0
  let A (R : ℕ) : Set Ω := {ω | ‖ξ ω‖ < (R : ℝ) + 1 ∧
    X' 0 ω = ξ ω (clampDelayTime τ 0) ∧ Y' 0 ω = ξ ω (clampDelayTime τ 0)}
  have hA (R : ℕ) : MeasurableSet[𝒢 0] (A R) := by
    let _ : MeasurableSpace Ω := 𝒢 0
    have hm1 : MeasurableSet {ω | ‖ξ ω‖ < (R : ℝ) + 1} :=
      (continuous_norm.measurable.comp hξ_meas'.measurable) measurableSet_Iio
    have hm_eq {W : Ω → EuclideanSpace ℝ d} (hW : StronglyMeasurable[𝒢 0] W) :
        MeasurableSet {ω | W ω = ξ ω (clampDelayTime τ 0)} := by
      rw [show {ω | W ω = ξ ω (clampDelayTime τ 0)} =
          (fun ω ↦ W ω - ξ ω (clampDelayTime τ 0)) ⁻¹' {0} by ext ω; simp [sub_eq_zero]]
      exact (hW.sub hξ0_sm).measurable (measurableSet_singleton 0)
    exact hm1.inter ((hm_eq (hX'_ad 0).stronglyMeasurable).inter
      (hm_eq (hY'_ad 0).stronglyMeasurable))
  let σR (R : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (τstop ω) (min (τX R ω) (τY R ω))
  have hσR (R : ℕ) : IsStoppingTime 𝒢 (σR R) := hτstop'.min ((hτX R).min (hτY R))
  let τR (R : ℕ) (ω : Ω) : WithTop ℝ≥0 := if ω ∈ A R then σR R ω else 0
  have hτR (R : ℕ) : IsStoppingTime 𝒢 (τR R) := fun t ↦ by
    have heq : {ω | τR R ω ≤ t} = (A R ∩ {ω | σR R ω ≤ t}) ∪ (A R)ᶜ := by
      ext ω
      by_cases hω : ω ∈ A R
      · have hτ_eq : τR R ω = σR R ω := ite_eq_left hω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        exact ⟨fun h ↦ Or.inl ⟨hω, hτ_eq ▸ h⟩,
          fun h ↦ h.elim (fun h1 ↦ hτ_eq.symm ▸ h1.2) (fun h2 ↦ absurd hω h2)⟩
      · have hτ_eq : τR R ω = 0 := ite_eq_right hω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        exact iff_of_true (hτ_eq ▸ WithTop.coe_le_coe.mpr zero_le) (Or.inr hω)
    rw [heq]
    exact ((𝒢.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hA R)).inter (hσR R t)).union
      (𝒢.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hA R)).compl
  have hstopped_R (R : ℕ) :
      MeasureTheory.stoppedProcess X' (τR R) ≡ᵐ[P] MeasureTheory.stoppedProcess Y' (τR R) := by
    have ⟨hL, hlip_b, hlip_σ⟩ := isMultiLipschitzDelaySDECoeff_iff.mp hlip
    let Xst := MeasureTheory.stoppedProcess X' (τR R)
    let Yst := MeasureTheory.stoppedProcess Y' (τR R)
    let Z : ℝ≥0 → Ω → EuclideanSpace ℝ d := fun t ω ↦ Xst t ω - Yst t ω
    have hXst_ad : Adapted 𝒢 Xst :=
      ((stronglyAdapted_iff_adapted.mpr hX'_ad).isStronglyProgressive_of_isRightContinuous
        (fun ω t ↦ (hX'_cont ω).continuousAt.continuousWithinAt)).stronglyAdapted_stoppedProcess
          (hτR R) |>.adapted
    have hYst_ad : Adapted 𝒢 Yst :=
      ((stronglyAdapted_iff_adapted.mpr hY'_ad).isStronglyProgressive_of_isRightContinuous
        (fun ω t ↦ (hY'_cont ω).continuousAt.continuousWithinAt)).stronglyAdapted_stoppedProcess
          (hτR R) |>.adapted
    have hZ_sa : StronglyAdapted 𝒢 Z := fun t ↦
      (hXst_ad t).stronglyMeasurable.sub (hYst_ad t).stronglyMeasurable
    have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := .of_forall fun ω ↦
      (continuous_stoppedProcess (hX'_cont ω) _).sub (continuous_stoppedProcess (hY'_cont ω) _)
    let M_R : ℝ := ‖b₂ 0 0‖ + (∑ k : κ, ‖σ₂ 0 0 k‖) + 2 * L * ((R : ℝ) + 1)
    have hM_R_nn : 0 ≤ M_R := by
      have h00 : (0 : ℝ) ≤ ‖b₂ 0 0‖ := norm_nonneg _
      have h01 : (0 : ℝ) ≤ ∑ k : κ, ‖σ₂ 0 0 k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h02 : (0 : ℝ) ≤ 2 * L * ((R : ℝ) + 1) := by nlinarith [hL]
      dsimp [M_R]; linarith
    let gate (s : ℝ≥0) (ω : Ω) : Prop := (0 : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ τR R ω
    let βX (j : d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if gate s ω then (b₂ (predictableLeftSample X' s ω)
        (delayPredictableSample τf ξ X' s ω)).ofLp j else 0
    let γX (k : κ) (j : d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if gate s ω then (σ₂ (predictableLeftSample X' s ω)
        (delayPredictableSample τf ξ X' s ω) k).ofLp j else 0
    let βY (j : d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if gate s ω then (b₂ (predictableLeftSample Y' s ω)
        (delayPredictableSample τf ξ Y' s ω)).ofLp j else 0
    let γY (k : κ) (j : d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if gate s ω then (σ₂ (predictableLeftSample Y' s ω)
        (delayPredictableSample τf ξ Y' s ω) k).ofLp j else 0
    have hmem_A (ω : Ω) (s : ℝ≥0) (hg : gate s ω) : ω ∈ A R := by
      by_contra hnot
      have h0 : τR R ω = 0 := by dsimp only [τR]; exact ite_eq_right hnot
      exact not_lt_of_ge (h0 ▸ hg.2) hg.1
    have hX'_tau (ω : Ω) (s : ℝ≥0) (hg : gate s ω) :
        ‖ξ ω‖ ≤ (R : ℝ) + 1 ∧ ∀ u ≤ s, ‖X' u ω‖ ≤ (R : ℝ) + 1 := by
      have hωA := hmem_A ω s hg
      refine ⟨hωA.1.le, fun u hu ↦ norm_le_of_le_hittingAfter_ball (hX'_cont ω)
        (by rw [hωA.2.1]; exact (ξ ω).norm_coe_le_norm _ |>.trans hωA.1.le) ?_⟩
      have hs' := (WithTop.coe_le_coe.mpr hu).trans hg.2
      dsimp only [τR] at hs'; rw [ite_eq_left hωA] at hs'
      exact hs'.trans (inf_le_right.trans inf_le_left)
    have hY'_tau (ω : Ω) (s : ℝ≥0) (hg : gate s ω) :
        ‖ξ ω‖ ≤ (R : ℝ) + 1 ∧ ∀ u ≤ s, ‖Y' u ω‖ ≤ (R : ℝ) + 1 := by
      have hωA := hmem_A ω s hg
      refine ⟨hωA.1.le, fun u hu ↦ norm_le_of_le_hittingAfter_ball (hY'_cont ω)
        (by rw [hωA.2.2]; exact (ξ ω).norm_coe_le_norm _ |>.trans hωA.1.le) ?_⟩
      have hs' := (WithTop.coe_le_coe.mpr hu).trans hg.2
      dsimp only [τR] at hs'; rw [ite_eq_left hωA] at hs'
      exact hs'.trans (inf_le_right.trans inf_le_right)
    have hb_coeff_bd (j : d) (x y : EuclideanSpace ℝ d)
        (hx : ‖x‖ ≤ (R : ℝ) + 1) (hy : ‖y‖ ≤ (R : ℝ) + 1) : ‖(b₂ x y).ofLp j‖ ≤ M_R := by
      have h1 : ‖b₂ x y‖ ≤ ‖b₂ 0 0‖ + L * (‖x‖ + ‖y‖) := by
        calc ‖b₂ x y‖ = ‖(b₂ x y - b₂ 0 0) + b₂ 0 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖b₂ x y - b₂ 0 0‖ + ‖b₂ 0 0‖ := norm_add_le _ _
          _ ≤ L * (‖x - 0‖ + ‖y - 0‖) + ‖b₂ 0 0‖ := add_le_add (hlip_b x y 0 0) le_rfl
          _ = ‖b₂ 0 0‖ + L * (‖x‖ + ‖y‖) := by simp [add_comm]
      have h2 : L * (‖x‖ + ‖y‖) ≤ 2 * L * ((R : ℝ) + 1) := by nlinarith [hL]
      have h3 : (0 : ℝ) ≤ ∑ k : κ, ‖σ₂ 0 0 k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      exact (PiLp.norm_apply_le _ j).trans (by dsimp [M_R]; linarith)
    have hσ_coeff_bd (k : κ) (j : d) (x y : EuclideanSpace ℝ d)
        (hx : ‖x‖ ≤ (R : ℝ) + 1) (hy : ‖y‖ ≤ (R : ℝ) + 1) : ‖(σ₂ x y k).ofLp j‖ ≤ M_R := by
      have hsq : ‖σ₂ x y k - σ₂ 0 0 k‖ ^ 2 ≤ (L * (‖x‖ + ‖y‖)) ^ 2 := by
        simpa using (Finset.single_le_sum (f := fun k' ↦ ‖σ₂ x y k' - σ₂ 0 0 k'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hlip_σ x y 0 0)
      have hdif : ‖σ₂ x y k - σ₂ 0 0 k‖ ≤ L * (‖x‖ + ‖y‖) := by
        rw [← abs_of_nonneg (norm_nonneg _),
          ← abs_of_nonneg (mul_nonneg hL (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact sq_le_sq.mp hsq
      have h1 : ‖σ₂ x y k‖ ≤ ‖σ₂ 0 0 k‖ + L * (‖x‖ + ‖y‖) := by
        calc ‖σ₂ x y k‖ = ‖(σ₂ x y k - σ₂ 0 0 k) + σ₂ 0 0 k‖ := by rw [sub_add_cancel]
          _ ≤ ‖σ₂ x y k - σ₂ 0 0 k‖ + ‖σ₂ 0 0 k‖ := norm_add_le _ _
          _ ≤ L * (‖x‖ + ‖y‖) + ‖σ₂ 0 0 k‖ := add_le_add hdif le_rfl
          _ = ‖σ₂ 0 0 k‖ + L * (‖x‖ + ‖y‖) := add_comm _ _
      have h0k : ‖σ₂ 0 0 k‖ ≤ ∑ k' : κ, ‖σ₂ 0 0 k'‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
      have h2 : L * (‖x‖ + ‖y‖) ≤ 2 * L * ((R : ℝ) + 1) := by nlinarith [hL]
      exact (PiLp.norm_apply_le _ j).trans (by dsimp [M_R]; linarith [norm_nonneg (b₂ 0 0)])
    have hβX (j : d) : BrownianIntegrable 𝒢 P (βX j) :=
      gated_delay_coeff_brownianIntegrable hτf_meas hτf_nonneg hξ_meas'
        ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hlip.continuous_drift)
        (hτR R) hM_R_nn (hb_coeff_bd j) hX'_ad hX'_cont hX'_tau
    have hγX (k : κ) (j : d) : BrownianIntegrable 𝒢 P (γX k j) :=
      gated_delay_coeff_brownianIntegrable hτf_meas hτf_nonneg hξ_meas'
        ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hlip.continuous_diffusion k))
        (hτR R) hM_R_nn (hσ_coeff_bd k j) hX'_ad hX'_cont hX'_tau
    have hβY (j : d) : BrownianIntegrable 𝒢 P (βY j) :=
      gated_delay_coeff_brownianIntegrable hτf_meas hτf_nonneg hξ_meas'
        ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hlip.continuous_drift)
        (hτR R) hM_R_nn (hb_coeff_bd j) hY'_ad hY'_cont hY'_tau
    have hγY (k : κ) (j : d) : BrownianIntegrable 𝒢 P (γY k j) :=
      gated_delay_coeff_brownianIntegrable hτf_meas hτf_nonneg hξ_meas'
        ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hlip.continuous_diffusion k))
        (hτR R) hM_R_nn (hσ_coeff_bd k j) hY'_ad hY'_cont hY'_tau
    have hX_in_U : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τR R ω →
        X s ω ∈ U ∧ extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s) ∈ U ∧
          predictableLeftSample X s ω ∈ U ∧ delayPredictableSample τf ξ X s ω ∈ U := by
      filter_upwards [hX'_ind, hξ_in, hX_in] with ω hX'ω hξU hXU s hs hsτ
      have hcXω : Continuous (fun u ↦ X u ω) := (hX'_cont ω).congr fun u ↦ hX'ω u
      have hωA := hmem_A ω s ⟨WithTop.coe_lt_coe.mpr hs, hsτ⟩
      have hs_stop : (s : WithTop ℝ≥0) ≤ τstop ω := by
        dsimp only [τR] at hsτ; rw [ite_eq_left hωA] at hsτ
        exact hsτ.trans inf_le_left
      have hτs_pos : (0 : WithTop ℝ≥0) < τstop ω :=
        (WithTop.coe_lt_coe.mpr hs).trans_le hs_stop
      have hXsU : X s ω ∈ U := hXU s hτs_pos hs_stop
      have hXdelU : extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s) ∈ U := by
        by_cases hs0 : (s : ℝ) - τf s ≤ 0
        · rw [extendedDelayPath_of_nonpos _ _ hs0]; exact hξU hτs_pos _
        · rw [extendedDelayPath_of_pos _ _ (lt_of_not_ge hs0)]
          have hr_le : ((s : ℝ) - τf s).toNNReal ≤ s :=
            Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s])
          exact hXU _ hτs_pos ((WithTop.coe_le_coe.mpr hr_le).trans hs_stop)
      refine ⟨hXsU, hXdelU, ?_, ?_⟩
      · rwa [predictableLeftSample_eq_of_continuous hcXω]
      · rwa [delayPredictableSample_eq_of_continuous hcXω]
    have hZ_eq (j : d) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        (Z s ω).ofLp j = (∫ u in Set.Ioc 0 s, (βX j u ω - βY j u ω) ∂nnvolume) +
          indepMultiIto hB' (fun k ↦ γX k j - γY k j) s ω := by
      have hXst_ind := stoppedProcess_delaySDESol_eq_gated hcB hX hX'_cont hX'_ind
        (hτR R)
        (hX_in_U.mono fun ω h s hs hsτ ↦ heq_b _ (h s hs hsτ).1 _ (h s hs hsτ).2.1)
        (hX_in_U.mono fun ω h s hs hsτ ↦ heq_σ _ (h s hs hsτ).2.2.1 _ (h s hs hsτ).2.2.2)
        j (hβX j) (fun k ↦ hγX k j)
      have hYst_ind := stoppedProcess_delaySDESol_eq_gated hcB hY hY'_cont hY'_ind
        (hτR R) (.of_forall fun _ _ _ _ ↦ rfl) (.of_forall fun _ _ _ _ ↦ rfl)
        j (hβY j) (fun k ↦ hγY k j)
      have hind_sub := hB'.indepMultiIto_sub_indist_delay hcB (fun k ↦ hγX k j) (fun k ↦ hγY k j)
      filter_upwards [hXst_ind, hYst_ind, hind_sub,
        (hβX j).locallyBrownianIntegrable.ae_integrableOn,
        (hβY j).locallyBrownianIntegrable.ae_integrableOn] with ω hXω hYω hIω hintX hintY s
      have hsub_ito := hIω s
      simp only [Pi.sub_apply] at hsub_ito
      have hsub_drift := (integral_sub (hintX s) (hintY s)).symm
      change (Xst s ω).ofLp j - (Yst s ω).ofLp j = _
      rw [hXω s, hYω s, hsub_ito, ← hsub_drift]
      ring
    have hZ_lp (t : ℝ≥0) (j : d) :
        MemLp (fun ω ↦ runningSupDelay (fun u ω' ↦ (Z u ω').ofLp j) t ω) 2 P :=
      (memLp_and_integral_sq_runningSupDelay_ito_le hB' hcB
        (fun s ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp_stronglyMeasurable (hZ_sa s))
        (hZ_cont.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc)
        ((hβX j).sub (hβY j)) (fun k ↦ (hγX k j).sub (hγY k j)) (hZ_eq j) t).1
    have hzero_T (T : ℝ≥0) (j : d) :
        ∫ ω, runningSupDelay (fun u ω' ↦ (Z u ω').ofLp j) T ω ^ 2 ∂P = 0 := by
      let Φ (_ : ℕ) (r : ℝ) : ℝ :=
        ∑ i : d, ∫ ω, runningSupDelay (fun u ω' ↦ (Z u ω').ofLp i) r.toNNReal ω ^ 2 ∂P
      let C_T : ℝ := (8 * (T : ℝ) + 32) * L ^ 2
      let B_T : ℝ := Φ 0 (T : ℝ)
      have h0_bd (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) : Φ 0 r ≤ B_T := by
        dsimp only [B_T, Φ]
        rw [Real.toNNReal_coe]
        refine Finset.sum_le_sum fun i _ ↦ integral_mono_ae
          (hZ_lp r.toNNReal i).integrable_sq (hZ_lp T i).integrable_sq
          (hZ_cont.mono fun ω hcZ ↦ ?_)
        have hc_i : Continuous (fun u ↦ (Z u ω).ofLp i) :=
          (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) i).comp hcZ
        have hle : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
        exact pow_le_pow_left₀
          (runningSupDelay_nonneg (Z := fun u ω' ↦ (Z u ω').ofLp i) hc_i)
          (runningSupDelay_mono (Z := fun u ω' ↦ (Z u ω').ofLp i) hc_i hle) 2
      have hstep (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
          Φ (n + 1) r ≤ C_T * ∫ s in Set.Ioc (0 : ℝ) r, Φ n s := by
        let u := r.toNNReal
        have huT : u ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have hpair (ω : Ω) (s : ℝ≥0) :=
          stopped_delay_diff_lip_bound hτf_nonneg ξ hlip hX'_cont hY'_cont (τR R) ω s
        have hvec := (memLp_and_integral_sq_sum_runningSupDelay_le hB' hcB huT
          hZ_sa hZ_cont (hZ_lp u) hZ_sa hZ_cont (fun i ↦ (hβX i).sub (hβY i))
          (fun k i ↦ (hγX k i).sub (hγY k i)) hZ_eq
          (.of_forall fun ω s _ ↦ (hpair ω s).1) (.of_forall fun ω s _ ↦ (hpair ω s).2)).2
        dsimp only [Φ, C_T]
        rw [Real.coe_toNNReal r hr.1] at hvec
        exact hvec
      have hiter := iterated_integral_bound_delay (f := Φ) (T := (T : ℝ)) (C := C_T) (B := B_T)
        (by positivity)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        h0_bd hstep
      have hB_le : B_T ≤ 0 := by
        have ht0 : Tendsto (fun n ↦ (C_T * (T : ℝ)) ^ n / (n.factorial : ℝ) * B_T)
            atTop (𝓝 0) := by
          simpa using
            (Real.summable_pow_div_factorial (C_T * (T : ℝ))).tendsto_atTop_zero.mul_const B_T
        refine ge_of_tendsto' ht0 fun n ↦ ?_
        exact hiter n (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
      have hB_eq : B_T = 0 := le_antisymm hB_le
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      dsimp only [B_T, Φ] at hB_eq
      rw [Real.toNNReal_coe] at hB_eq
      exact le_antisymm
        ((Finset.single_le_sum (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (Finset.mem_univ j)).trans_eq hB_eq)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [indist_iff_forall_ae_eq (.of_forall fun ω ↦ continuous_stoppedProcess (hX'_cont ω) (τR R))
      (.of_forall fun ω ↦ continuous_stoppedProcess (hY'_cont ω) (τR R))]
    intro T
    have hcoord (j : d) : ∀ᵐ ω ∂P, (Xst T ω).ofLp j = (Yst T ω).ofLp j := by
      have hint_eq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hZ_lp T j).integrable_sq).mp (hzero_T T j)
      filter_upwards [hint_eq, hZ_cont] with ω hω hcZ
      have hsq0 : runningSupDelay (fun u ω' ↦ (Z u ω').ofLp j) T ω = 0 := sq_eq_zero_iff.mp hω
      have habs0 : |(Z T ω).ofLp j| ≤ 0 :=
        (abs_le_runningSupDelay (Z := fun u ω' ↦ (Z u ω').ofLp j)
          ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hcZ) le_rfl).trans_eq hsq0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    ext j; exact hω j
  filter_upwards [hX'_ind, hY'_ind, hX.zero_ae_eq, hY.zero_ae_eq,
    ae_all_iff.mpr hstopped_R] with ω hX'ω hY'ω hX0 hY0 hstop_all
  intro t
  let B_ball (R : ℕ) : Set (EuclideanSpace ℝ d) := Metric.ball 0 ((R : ℝ) + 1)
  have hB_mono : Monotone B_ball := fun m n hmn x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hcov (W : ℝ≥0 → EuclideanSpace ℝ d) (s : ℝ≥0) : ∃ R, W s ∈ B_ball R := by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖W s‖
    exact ⟨R, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ‖ξ ω‖
  have hevX := (hX'_cont ω).eventually_lt_hittingAfter_compl (fun _ ↦ Metric.isOpen_ball) hB_mono
    (hcov (X' · ω)) t
  have hevY := (hY'_cont ω).eventually_lt_hittingAfter_compl (fun _ ↦ Metric.isOpen_ball) hB_mono
    (hcov (Y' · ω)) t
  obtain ⟨R, hR⟩ := ((eventually_ge_atTop R₀).and (hevX.and hevY)).exists
  have hωA : ω ∈ A R := ⟨by linarith [show (R₀ : ℝ) ≤ (R : ℝ) from Nat.cast_le.mpr hR.1],
    (hX'ω 0).trans hX0, (hY'ω 0).trans hY0⟩
  have hmin_eq : min (t : WithTop ℝ≥0) (τR R ω) = min (t : WithTop ℝ≥0) (τstop ω) := by
    simp only [τR, ite_eq_left hωA, σR, τX, τY]
    rcases le_total (τstop ω) (t : WithTop ℝ≥0) with hst | hts
    · rw [min_eq_right (inf_le_left.trans hst),
        min_eq_right hst, min_eq_left (hst.trans_lt (lt_min hR.2.1 hR.2.2) |>.le)]
    · rw [min_eq_left (le_min hts (le_min hR.2.1.le hR.2.2.le)), min_eq_left hts]
  simpa only [stoppedProcess, hmin_eq, hX'ω, hY'ω] using hstop_all R t

/-- **Global pathwise uniqueness for globally Lipschitz delay SDEs**: any two strong solutions
`X` and `Y` for the same globally `L`-Lipschitz coefficients `(b, σ)`, measurable nonnegative
delay `τf`, and `ℱ 0`-strongly measurable initial path `ξ` are `P`-indistinguishable (with no
initial moment assumption on `ξ`). -/
theorem isMultiBrownianDelaySDESolution_indist_of_lipschitz
    {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    {L : ℝ} (hlip : IsMultiLipschitzDelaySDECoeff L b σ)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX : IsMultiBrownianDelaySDESolution hB τf ξ b σ X)
    (hY : IsMultiBrownianDelaySDESolution hB τf ξ b σ Y) :
    X ≡ᵐ[P] Y := by
  have hstop := isMultiBrownianDelaySDESolution_stopped_indist_of_eqOn hcB hτf_meas hτf_nonneg
    hξ_meas hlip hX hY (U := Set.univ) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (τstop := fun _ ↦ ⊤) (fun _ ↦ by simp)
    (.of_forall fun _ _ _ ↦ Set.mem_univ _) (.of_forall fun _ _ _ _ ↦ Set.mem_univ _)
  filter_upwards [hstop] with ω hω t
  have ht := hω t
  dsimp only [stoppedProcess] at ht
  rwa [min_eq_left (le_top : (t : WithTop ℝ≥0) ≤ ⊤)] at ht

end DelaySDESolutionsUniqueness

end ProbabilityTheory

end
end
