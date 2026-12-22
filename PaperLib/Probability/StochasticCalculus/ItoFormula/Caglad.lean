module

public import PaperLib.Probability.StochasticCalculus.CagladVariation
public import PaperLib.Probability.StochasticCalculus.ItoFormula.CagladBackward
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticProcess.Modification
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeAverage

/-!
# Itô Formula for Continuous Itô Processes Plus Càglàd Bounded-Variation Paths

This module proves the global $C^2$ Itô formula for processes of the form $X_t = Y_t + \xi_t$,
where $Y$ is a one-dimensional continuous Brownian Itô process (`ProbabilityTheory.IsItoProcess`)
and $\xi$ is an adapted process with càglàd locally-bounded-variation sample paths vanishing at
zero (`ProbabilityTheory.IsCagladBVZero`), together with its right-limit evaluation at $X_{T+}$
and supporting cutoff, local Itô $L^2$ subsequence, and drift/diffusion integrability lemmas,
proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsItoProcess.comp_contDiff_add_caglad_indist`,
  `ProbabilityTheory.IsItoProcess.comp_contDiff_add_caglad_rightLim_indist`: global $C^2$ Itô
  formula for $Y + \xi$ and its right-limit form.
- `ProbabilityTheory.exists_cutoff_contDiff_eqOn`,
  `ProbabilityTheory.exists_subseq_tendsto_localItoIntegral`,
  `ProbabilityTheory.caglad_ito_rightLim_of_indist`,
  `ProbabilityTheory.caglad_ito_lift_from_cutoff`: reusable cutoff, local stochastic-integral
  subsequence, and right-limit lifting infrastructure.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section ItoFormulaContDiff

private lemma measurable_of_isStronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) (ω : Ω) :
    Measurable (fun s ↦ f s ω) :=
  (hf.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)

private lemma isLeftContinuous_comp_sub_const {f : ℝ≥0 → ℝ} (hf : IsLeftContinuous f)
    (ε : ℝ≥0) : IsLeftContinuous (fun t : ℝ≥0 ↦ f (t - ε)) := by
  intro t; rcases le_or_gt t ε with hte | het
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < t) ↦ by
      dsimp only; rw [tsub_eq_zero_of_le (hs.le.trans hte), tsub_eq_zero_of_le hte])
  · refine (hf (t - ε)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.sub continuous_const : Continuous fun s : ℝ≥0 ↦ s - ε).tendsto
          t).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem (Ioo_mem_nhdsLT het) fun s hs ↦
          tsub_lt_tsub_right_of_le hs.1.le hs.2⟩)

private lemma isRightContinuous_rightLim_of_isCaglad {f : ℝ≥0 → ℝ} (hf : IsCaglad f) :
    IsRightContinuous (Function.rightLim f) := by
  intro t; change Tendsto (Function.rightLim f) (𝓝[>] t) (𝓝 (Function.rightLim f t))
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hf.tendsto_nhdsGT_rightLim t) (δ / 2) (half_pos hδ)
  refine ⟨η, hη_pos, fun {s} hts hs_dist ↦ ?_⟩
  have hst_lt : (s : ℝ) < (t : ℝ) + η := by
    have := NNReal.dist_eq s t ▸ hs_dist
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts.le))] at this; linarith
  have hmem : ∀ᶠ u in 𝓝[>] s, u ∈ Metric.closedBall s ((η - ((s : ℝ) - (t : ℝ))) / 2) := by
    rw [eventually_nhdsWithin_iff]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds s (by linarith)) fun u hu _ ↦
      (Metric.mem_ball.mp hu).le
  have hmem_ball : ∀ᶠ u in 𝓝[>] s, f u ∈ Metric.closedBall (Function.rightLim f t) (δ / 2) := by
    filter_upwards [self_mem_nhdsWithin, hmem] with u hsu hu
    have hdu : dist u t < η := by
      rw [NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hts.trans hsu).le))]
      have hsu_d := Metric.mem_closedBall.mp hu
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu.le))] at hsu_d
      linarith
    exact Metric.mem_closedBall.mpr (hη (hts.trans hsu) hdu).le
  exact (Metric.mem_closedBall.mp
    (Metric.isClosed_closedBall.mem_of_tendsto (hf.tendsto_nhdsGT_rightLim s) hmem_ball)).trans_lt
    (half_lt_self hδ)

private lemma isItoProcess_add_cagladBackwardAvg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ W P Y μ σ) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω)) {ε : ℝ≥0} (hε : 0 < ε) :
    IsItoProcess ℱ W P (fun t ω ↦ Y t ω + cagladBackwardAvg (fun u ↦ ξ u ω) ε t)
      (fun t ω ↦ μ t ω + (ξ t ω - ξ (t - ε) ω) / (ε : ℝ)) σ := by
  have hW := hY.isFilteredPreBrownian; have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hξ_pred : IsStronglyPredictable ℱ ξ :=
    hξ_adapt.isStronglyPredictable_of_isLeftContinuous fun ω ↦ (hξ_bv ω).isCaglad.isLeftContinuous
  have hξS_pred : IsStronglyPredictable ℱ (fun t ω ↦ ξ (t - ε) ω) :=
    StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
      (fun t ↦ (hξ_adapt (t - ε)).mono (ℱ.mono tsub_le_self))
      fun ω ↦ isLeftContinuous_comp_sub_const (hξ_bv ω).isCaglad.isLeftContinuous ε
  have hAvg_pred : IsStronglyPredictable ℱ (fun t ω ↦ cagladBackwardAvg (fun u ↦ ξ u ω) ε t) := by
    have h0 := hξ_pred.isStronglyProgressive.isStronglyPredictable_backwardAverage
      (fun ω ↦ by simpa only [tsub_zero] using locallyIntegrable_toNNReal_sub (hξ_bv ω) 0) ε
    rwa [show (fun (t : ℝ≥0) ω ↦ (ε : ℝ)⁻¹ • ((∫ s in (0 : ℝ)..(t : ℝ), ξ s.toNNReal ω) -
        ∫ s in (0 : ℝ)..((t - ε : ℝ≥0) : ℝ), ξ s.toNNReal ω)) =
        fun t ω ↦ cagladBackwardAvg (fun u ↦ ξ u ω) ε t from
      funext fun t ↦ funext fun ω ↦ by rw [smul_eq_mul, cagladBackwardAvg_eq_sub (hξ_bv ω) ε t]]
      at h0
  have hdiff_pred : IsStronglyPredictable ℱ (fun t ω ↦ (ξ t ω - ξ (t - ε) ω) / (ε : ℝ)) := by
    rw [show (fun t ω ↦ (ξ t ω - ξ (t - ε) ω) / (ε : ℝ)) =
      fun t ω ↦ (ε : ℝ)⁻¹ * (ξ t ω - ξ (t - ε) ω) from
      funext fun _ ↦ funext fun _ ↦ div_eq_inv_mul _ _]
    exact (hξ_pred.sub hξS_pred).const_mul (ε : ℝ)⁻¹
  have hξ_ito : IsItoProcess ℱ W P (fun t ω ↦ cagladBackwardAvg (fun u ↦ ξ u ω) ε t)
      (fun t ω ↦ (ξ t ω - ξ (t - ε) ω) / (ε : ℝ)) 0 := by
    refine ⟨hW, hY.ae_continuous_W, hAvg_pred,
      .of_forall fun ω ↦ continuous_cagladBackwardAvg (hξ_bv ω) ε, hdiff_pred,
      .of_forall fun ω T ↦ integrableOn_cagladBackwardDiff (hξ_bv ω) hε T,
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.localItoIntegral_zero_indist hY.ae_continuous_W] with ω h0 t
    simp only [cagladBackwardAvg_zero, zero_add, h0 t, Pi.zero_apply, add_zero]
    exact cagladBackwardAvg_eq_integral_Ioc_diff (hξ_bv ω) hε t
  have hsum := hY.add hξ_ito
  rwa [show (σ + 0 : ℝ≥0 → Ω → ℝ) = σ from funext fun _ ↦ funext fun _ ↦ add_zero _] at hsum

/-- Every path $t \mapsto Y_t(\omega) + \xi_t(\omega)$ and its right limits are bounded on
every compact interval $[0, T]$ when $Y$ has continuous paths and $\xi$ has càglàd BV paths. -/
lemma ae_bdd_abs_add_caglad {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y ξ : ℝ≥0 → Ω → ℝ} (hYc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hξ : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 T,
      |Y s ω + ξ s ω| ≤ B ∧ |Y s ω + Function.rightLim (fun u ↦ ξ u ω) s| ≤ B := by
  filter_upwards [hYc] with ω hcY T
  obtain ⟨By, hBy⟩ := (isCompact_Icc.image (continuous_abs.comp hcY)).bddAbove
  refine ⟨max By 0 + cagladTotalVar (fun u ↦ ξ u ω) (T + 1),
    add_nonneg (le_max_right _ _) (cagladTotalVar_nonneg _ _), fun s hs ↦ ?_⟩
  have hys : |Y s ω| ≤ max By 0 := (hBy ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  exact ⟨(abs_add_le _ _).trans (add_le_add hys
      ((hξ ω).abs_le_cagladTotalVar (hs.2.trans le_self_add))),
    (abs_add_le _ _).trans (add_le_add hys ((hξ ω).abs_rightLim_le_cagladTotalVar hs.2))⟩

/-- Composing $Y + \xi$ with a continuous function $g$ and multiplying by $\sigma$ is locally
Brownian-integrable. -/
lemma locallyBrownianIntegrable_comp_add_caglad_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Y σ ξ : ℝ≥0 → Ω → ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hYp : IsStronglyPredictable ℱ Y) (hYc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ g (Y s ω + ξ s ω) * σ s ω) := by
  have hp : IsStronglyPredictable ℱ (fun s ω ↦ g (Y s ω + ξ s ω)) :=
    hg.comp_stronglyMeasurable (hYp.add (hξ_adapt.isStronglyPredictable_of_isLeftContinuous
      fun ω ↦ (hξ_bv ω).isCaglad.isLeftContinuous))
  simpa only [mul_comm] using hσ.mul_of_locally_bounded hp
    ((ae_bdd_abs_add_caglad hYc hξ_bv).mono fun _ hB T ↦
      let ⟨B, _, hBbd⟩ := hB T; let ⟨C, _, hC⟩ := exists_bound_abs_Icc hg B
      ⟨C, fun s hs ↦ hC _ (abs_le.mp (hBbd s ⟨zero_le, hs⟩).1)⟩)

/-- Almost-everywhere local `nnvolume`-integrability of the drift and quadratic-variation
integrand $g_1(Y + \xi)\mu + \frac{1}{2} g_2(Y + \xi)\sigma^2$. -/
lemma ae_integrableOn_add_caglad_drift
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hYp : IsStronglyPredictable ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hμi : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume)
    (hσ : LocallyBrownianIntegrable ℱ P σ) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂m : Measurable g₂)
    (hg₂b : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, |g₂ x| ≤ C) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦
      g₁ (Y s ω + ξ s ω) * μ s ω + (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2)
      (Ioc 0 T) nnvolume := by
  have hξp := hξ_adapt.isStronglyPredictable_of_isLeftContinuous
    fun ω ↦ (hξ_bv ω).isCaglad.isLeftContinuous
  have hg₁p : IsStronglyPredictable ℱ (fun s ω ↦ g₁ (Y s ω + ξ s ω)) :=
    hg₁.comp_stronglyMeasurable (hYp.add hξp)
  have hg₂p : IsStronglyPredictable ℱ (fun s ω ↦ g₂ (Y s ω + ξ s ω)) :=
    (hg₂m.comp (hYp.add hξp).measurable).stronglyMeasurable
  filter_upwards [ae_bdd_abs_add_caglad hYc hξ_bv, hμi, hσ.ae_integrableOn_sq] with ω hB hμω hσω T
  obtain ⟨B, -, hBbd⟩ := hB T; obtain ⟨C₁, _, hC₁⟩ := exists_bound_abs_Icc hg₁ B
  obtain ⟨C₂, hC₂⟩ := hg₂b B
  refine ((integrableOn_bdd_mul_Ioc
    (measurable_of_isStronglyPredictable hg₁p ω).aestronglyMeasurable
    (fun s hs ↦ hC₁ _ (abs_le.mp (hBbd s ⟨zero_le, hs.2⟩).1)) (hμω T)).add
    (integrableOn_bdd_mul_Ioc
      (measurable_of_isStronglyPredictable (hg₂p.const_mul (1 / 2)) ω).aestronglyMeasurable
      (fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left
          ((hC₂ _ (abs_le.mp (hBbd s ⟨zero_le, hs.2⟩).1)).trans (le_max_left _ 0)) (by norm_num))
      (hσω T))).congr_fun (fun s _ ↦ by dsimp only [Pi.add_apply]) measurableSet_Ioc

private lemma continuous_setIntegral_stieltjes {g : ℝ≥0 → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s| ≤ C)
    (L : StieltjesFunction ℝ≥0) (hL : Continuous L) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, g s ∂L.measure) := by
  have hnull := nullSingletonClass_of_continuous_stieltjes L hL
  rw [continuous_iff_continuousAt]; intro t; obtain ⟨C, hC⟩ := hg_bdd (t + 1)
  have hfin : L.measure (Ioc 0 (t + 1)) < ⊤ := (measure_mono Ioc_subset_Icc_self).trans_lt
    (by rw [StieltjesFunction.measure_Icc]; exact ENNReal.ofReal_lt_top)
  have hlim : Tendsto (fun u : ℝ≥0 ↦
        ∫ s in Ioc 0 (t + 1), (Ioc 0 u).indicator g s ∂L.measure) (𝓝 t)
      (𝓝 (∫ s in Ioc 0 (t + 1), (Ioc 0 t).indicator g s ∂L.measure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
      (Filter.eventually_of_mem (Iio_mem_nhds (lt_add_one t)) fun u _ ↦
        (hg_meas.indicator measurableSet_Ioc).aestronglyMeasurable)
      (Filter.eventually_of_mem (Iio_mem_nhds (lt_add_one t)) fun u _ ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs]; by_cases hsu : s ∈ Ioc 0 u
          · rw [indicator_of_mem hsu]; exact (hC s hs).trans (le_max_left _ _)
          · rw [indicator_of_notMem hsu, abs_zero]; exact le_max_right _ _)
      (integrableOn_const (hs := hfin.ne)) ?_
    have hnet : ∀ᵐ s ∂(L.measure.restrict (Ioc 0 (t + 1))), s ≠ t := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      simp only [ne_eq, not_not]; exact measure_mono_null inter_subset_left (measure_singleton t)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hnet] with s hs hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun u hu ↦ by
        dsimp only; rw [indicator_of_mem (⟨hs.1, hlt.le⟩ : s ∈ Ioc 0 t),
          indicator_of_mem (⟨hs.1, hu.le⟩ : s ∈ Ioc 0 u)])
    · exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Iio_mem_nhds hgt)
        fun u (hu : u < s) ↦ by
          dsimp only; rw [indicator_of_notMem (s := Ioc 0 t) (fun h ↦ hgt.not_ge h.2),
            indicator_of_notMem (s := Ioc 0 u) (fun h ↦ hu.not_ge h.2)])
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_right le_self_add)] at hlim
  exact hlim.congr' (Filter.eventually_of_mem (Iio_mem_nhds (lt_add_one t))
    fun u (hu : u < t + 1) ↦ by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right hu.le)])

private lemma continuous_cagladCont_stieltjes_diff {y f : ℝ≥0 → ℝ} (hy : Continuous y)
    (hf : IsCagladBVZero f) {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) :
    Continuous (fun t : ℝ≥0 ↦
      (∫ s in Ioc 0 t, deriv w (y s + f s) ∂(cagladContPosStieltjes f hf).measure) -
        (∫ s in Ioc 0 t, deriv w (y s + f s) ∂(cagladContNegStieltjes f hf).measure)) := by
  have hm := (hw₁.continuous_deriv le_rfl).measurable.comp
    (hy.measurable.add (measurable_of_isCagladBVZero hf))
  have hbd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |deriv w (y s + f s)| ≤ C := fun T ↦ by
    obtain ⟨By, hBy⟩ := (isCompact_Icc.image (continuous_abs.comp hy)).bddAbove
    obtain ⟨C, _, hC⟩ :=
      exists_bound_abs_Icc (hw₁.continuous_deriv le_rfl) (max By 0 + cagladTotalVar f T)
    exact ⟨C, fun s hs ↦ hC _ (abs_le.mp ((abs_add_le _ _).trans (add_le_add
      ((hBy ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_left _ _))
      (hf.abs_le_cagladTotalVar hs.2))))⟩
  exact (continuous_setIntegral_stieltjes hm hbd (cagladContPosStieltjes f hf)
      ((continuous_cagladContPos hf).congr fun s ↦
        (cagladContPosStieltjes_apply f hf s).symm)).sub
    (continuous_setIntegral_stieltjes hm hbd (cagladContNegStieltjes f hf)
      ((continuous_cagladContNeg hf).congr fun s ↦ (cagladContNegStieltjes_apply f hf s).symm))

private lemma summable_ite_le_abs_diff_caglad {f y : ℝ≥0 → ℝ} (hf : IsCagladBVZero f)
    (hy : Continuous y) {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (T : ℝ≥0) :
    Summable (fun s : ℝ≥0 ↦
      if s ≤ T then |w (y s + Function.rightLim f s) - w (y s + f s)| else 0) := by
  obtain ⟨By, hBy⟩ := (isCompact_Icc.image (continuous_abs.comp hy)).bddAbove
  let B : ℝ := max By 0 + cagladTotalVar f (T + 1)
  obtain ⟨C, _, hC⟩ := exists_bound_abs_Icc (hw₁.continuous_deriv le_rfl) B
  refine ((summable_ite_le_abs_cagladJump hf T).mul_left C).of_nonneg_of_le
    (fun s ↦ by split_ifs <;> positivity) fun s ↦ ?_
  by_cases hs : s ≤ T
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hys : |y s| ≤ max By 0 := (hBy ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)
    have hmv := (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hw₁.differentiable one_ne_zero x) (fun x hx ↦ hC x hx)
      (abs_le.mp ((abs_add_le _ _).trans
        (add_le_add hys (hf.abs_le_cagladTotalVar (hs.trans le_self_add)))))
      (abs_le.mp ((abs_add_le _ _).trans (add_le_add hys (hf.abs_rightLim_le_cagladTotalVar hs))))
    simpa only [Real.norm_eq_abs, show (y s + Function.rightLim f s) - (y s + f s) =
      cagladJump f s by rw [cagladJump_apply]; ring] using hmv
  · simp [hs]

private lemma tendsto_tsum_ite_dom {Δ : ℝ≥0 → ℝ}
    (hsum : ∀ T : ℝ≥0, Summable (fun s : ℝ≥0 ↦ if s ≤ T then |Δ s| else 0))
    {p q : ℝ≥0 → ℝ≥0 → Prop} [DecidableRel p] [DecidableRel q] {t₀ T₀ : ℝ≥0} {l : Filter ℝ≥0}
    (hl : ∀ᶠ u in l, ∀ s, p s u → s ≤ T₀) (hp : ∀ s, q s t₀ → ∀ᶠ u in l, p s u)
    (hq : ∀ s, ¬ q s t₀ → ∀ᶠ u in l, ¬ p s u) :
    Tendsto (fun u ↦ ∑' s : ℝ≥0, if p s u then Δ s else 0) l
      (𝓝 (∑' s : ℝ≥0, if q s t₀ then Δ s else 0)) := by
  refine tendsto_tsum_of_dominated_convergence (hsum T₀) (fun s ↦ ?_) (hl.mono fun u hu s ↦ ?_)
  · by_cases hs : q s t₀
    · simpa [hs] using tendsto_const_nhds.congr' ((hp s hs).mono fun u hpu ↦ by simp [hpu])
    · simpa [hs] using tendsto_const_nhds.congr' ((hq s hs).mono fun u hpu ↦ by simp [hpu])
  · rw [Real.norm_eq_abs]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hu s h1) h2
    · simp
    · simp

private noncomputable def cagladItoGenRHS (p : ℝ≥0 → ℝ≥0 → Prop) [DecidableRel p]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (Y μ σ ξ : ℝ≥0 → Ω → ℝ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    (w g₂ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  w (Y 0 ω) +
    (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
      (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
    ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
        ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
      (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
        ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
    (∑' s : ℝ≥0, if p s t then
      w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
    hW.localItoIntegral (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω

private lemma tendsto_cagladItoGenRHS_of_tendsto_tsum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : IsFilteredPreBrownianReal ℱ W P} {Y μ σ ξ : ℝ≥0 → Ω → ℝ}
    (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω)) {w g₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w)
    {p q : ℝ≥0 → ℝ≥0 → Prop} [DecidableRel p] [DecidableRel q] {ω : Ω}
    (hcY : Continuous (fun t ↦ Y t ω))
    (hdw : ∀ T : ℝ≥0, IntegrableOn (fun s ↦
      deriv w (Y s ω + ξ s ω) * μ s ω + (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2)
      (Ioc 0 T) nnvolume)
    (hcI : Continuous (fun t ↦
      hW.localItoIntegral (fun s ω' ↦ deriv w (Y s ω' + ξ s ω') * σ s ω') t ω))
    {α : Type*} {l : Filter α} {u : α → ℝ≥0} {t₀ : ℝ≥0} (hu : Tendsto u l (𝓝 t₀))
    (htsum : Tendsto (fun x ↦ ∑' s : ℝ≥0, if p s (u x) then
      w (Y s ω + Function.rightLim (fun r ↦ ξ r ω) s) - w (Y s ω + ξ s ω) else 0) l
      (𝓝 (∑' s : ℝ≥0, if q s t₀ then
        w (Y s ω + Function.rightLim (fun r ↦ ξ r ω) s) - w (Y s ω + ξ s ω) else 0))) :
    Tendsto (fun x ↦ cagladItoGenRHS p hW Y μ σ ξ hξ_bv w g₂ (u x) ω) l
      (𝓝 (cagladItoGenRHS q hW Y μ σ ξ hξ_bv w g₂ t₀ ω)) :=
  ((((tendsto_const_nhds.add ((continuous_integral_Ioc_of_forall_integrable
      hdw).continuousAt.tendsto.comp hu)).add
    ((continuous_cagladCont_stieltjes_diff hcY (hξ_bv ω) hw₁).continuousAt.tendsto.comp
      hu)).add htsum).add (hcI.continuousAt.tendsto.comp hu))

private lemma ae_isLeftContinuous_caglad_itoRHS
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w g₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (hg₂m : Measurable g₂)
    (hg₂b : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, |g₂ x| ≤ C)
    (hloc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω)) :
    (∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ w (Y t ω + ξ t ω))) ∧
    ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦
      cagladItoGenRHS (· < ·) hY.isFilteredPreBrownian Y μ σ ξ hξ_bv w g₂ t ω) := by
  have hW := hY.isFilteredPreBrownian
  have hdr := ae_integrableOn_add_caglad_drift hY.isStronglyPredictable_X hY.ae_continuous_X
    hY.ae_integrableOn_drift hY.locallyBrownianIntegrable_diff
    hξ_adapt hξ_bv (hw₁.continuous_deriv le_rfl) hg₂m hg₂b
  refine ⟨hY.ae_continuous_X.mono fun ω hcY t ↦ hw₁.continuous.continuousAt.tendsto.comp
    ((hcY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hξ_bv ω).isCaglad.isLeftContinuous t)), ?_⟩
  filter_upwards [hY.ae_continuous_X, hdr,
    hW.ae_continuous_localItoIntegral hY.ae_continuous_W hloc] with ω hcY hdw hcI t
  exact tendsto_cagladItoGenRHS_of_tendsto_tsum hξ_bv hw₁ hcY hdw hcI
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_tsum_ite_dom (p := (· < ·)) (q := (· < ·))
      (fun T ↦ summable_ite_le_abs_diff_caglad (hξ_bv ω) hcY hw₁ T)
      (eventually_nhdsWithin_of_forall fun _ hu _ h ↦ (h.trans hu).le)
      (fun _ hs ↦ Filter.mem_of_superset (Ioo_mem_nhdsLT hs) fun _ hu ↦ hu.1)
      (fun _ hs ↦ eventually_nhdsWithin_of_forall fun _ hu h ↦ hs (h.trans hu)))

/-- Right-limit upgrade of an Itô–càglàd indistinguishability identity from $X_t$ ($s < t$) to
$X_{T+}$ ($s \le T$). -/
lemma caglad_ito_rightLim_of_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω)) {w g₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w)
    (hdr : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦
      deriv w (Y s ω + ξ s ω) * μ s ω + (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2)
      (Ioc 0 T) nnvolume)
    (hloc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω))
    (hindist : (fun t ω ↦ w (Y t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s < t then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω) :
    (fun T ω ↦ w (Y T ω + Function.rightLim (fun u ↦ ξ u ω) T)) ≡ᵐ[P] fun T ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 T, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s ≤ T then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) T ω := by
  have hW := hY.isFilteredPreBrownian
  change (fun t ω ↦ w (Y t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
    cagladItoGenRHS (· < ·) hW Y μ σ ξ hξ_bv w g₂ t ω at hindist
  change (fun T ω ↦ w (Y T ω + Function.rightLim (fun u ↦ ξ u ω) T)) ≡ᵐ[P] fun T ω ↦
    cagladItoGenRHS (· ≤ ·) hW Y μ σ ξ hξ_bv w g₂ T ω
  have hrc_L : ∀ᵐ ω ∂P, IsRightContinuous
      (fun T ↦ w (Y T ω + Function.rightLim (fun u ↦ ξ u ω) T)) :=
    hY.ae_continuous_X.mono fun ω hcY T ↦ hw₁.continuous.continuousAt.tendsto.comp
      ((hcY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
        (isRightContinuous_rightLim_of_isCaglad (hξ_bv ω).isCaglad T))
  have hrc_R : ∀ᵐ ω ∂P, IsRightContinuous (fun T ↦
      cagladItoGenRHS (· ≤ ·) hW Y μ σ ξ hξ_bv w g₂ T ω) := by
    filter_upwards [hY.ae_continuous_X, hdr,
      hW.ae_continuous_localItoIntegral hY.ae_continuous_W hloc] with ω hcY hdw hcI T
    exact tendsto_cagladItoGenRHS_of_tendsto_tsum hξ_bv hw₁ hcY hdw hcI
      (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_tsum_ite_dom (p := (· ≤ ·)) (q := (· ≤ ·))
        (fun T' ↦ summable_ite_le_abs_diff_caglad (hξ_bv ω) hcY hw₁ T')
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_add_one T)) fun _ hu _ h ↦ h.trans hu.2.le)
        (fun _ hs ↦ eventually_nhdsWithin_of_forall fun _ hu ↦ hs.trans hu.le)
        (fun _ hs ↦ Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_of_not_ge hs)) fun _ hu h ↦
          hu.2.not_ge h))
  refine IsModification.indistinguishable_of_isRightContinuous (fun T ↦ ?_) hrc_L hrc_R
  let tseq : ℕ → ℝ≥0 := fun n ↦ T + ((n : ℝ≥0) + 1)⁻¹
  have htseq_lim : Tendsto tseq atTop (𝓝 T) := NNReal.tendsto_coe.mp (by
    simpa [tseq, one_div] using
      (tendsto_const_nhds (x := (T : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have htseq : Tendsto tseq atTop (𝓝[>] T) := tendsto_nhdsWithin_iff.mpr
    ⟨htseq_lim, Filter.Eventually.of_forall fun n ↦
      lt_add_of_pos_right T (inv_pos.mpr (add_pos_of_nonneg_of_pos n.cast_nonneg one_pos))⟩
  filter_upwards [hY.ae_continuous_X, hdr,
    hW.ae_continuous_localItoIntegral hY.ae_continuous_W hloc,
    ae_all_iff.mpr fun n ↦ hindist.ae_eq_eval (tseq n)] with ω hcY hdw hcI heq
  have hlim_L := (hw₁.continuous.continuousAt.tendsto).comp
    (((hcY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hξ_bv ω).isCaglad.tendsto_nhdsGT_rightLim T)).comp htseq)
  have hdom : Tendsto (fun u ↦ ∑' s : ℝ≥0, if s < u then
        w (Y s ω + Function.rightLim (fun r ↦ ξ r ω) s) - w (Y s ω + ξ s ω) else 0)
      (𝓝[>] T) (𝓝 (∑' s : ℝ≥0, if s ≤ T then
        w (Y s ω + Function.rightLim (fun r ↦ ξ r ω) s) - w (Y s ω + ξ s ω) else 0)) :=
    tendsto_tsum_ite_dom (p := (· < ·)) (q := (· ≤ ·)) (l := 𝓝[>] T)
      (fun T' ↦ summable_ite_le_abs_diff_caglad (hξ_bv ω) hcY hw₁ T')
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_add_one T)) fun _ hu _ h ↦ h.le.trans hu.2.le)
      (fun _ hs ↦ eventually_nhdsWithin_of_forall fun _ hu ↦ hs.trans_lt hu)
      (fun _ hs ↦ Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_of_not_ge hs)) fun _ hu h ↦
        hu.2.not_gt h)
  have hlim_R := tendsto_cagladItoGenRHS_of_tendsto_tsum hξ_bv hw₁ hcY hdw hcI htseq_lim
    (hdom.comp htseq)
  exact tendsto_nhds_unique (hlim_L.congr fun n ↦ heq n) hlim_R

/-- Smooth compactly supported cutoff agreeing with a piecewise-$C^2$ function
$w \in C^1(\mathbb{R}) \cap C^2(\mathbb{R} \setminus S)$ on $[-R, R]$, preserving global bounds
on $w_R$, $w_R'$, and $w_R''$ on $\mathbb{R} \setminus S$. -/
lemma exists_cutoff_contDiff_eqOn {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w)
    (S : Finset ℝ) (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ)
    (hw₂_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (S : Set ℝ) → |deriv (deriv w) x| ≤ C)
    (R : ℕ) :
    ∃ wR : ℝ → ℝ, ContDiff ℝ 1 wR ∧ ContDiffOn ℝ 2 wR (S : Set ℝ)ᶜ ∧ HasCompactSupport wR ∧
      (∃ M : ℝ, 0 ≤ M ∧ (∀ x, |wR x| ≤ M ∧ |deriv wR x| ≤ M) ∧
        ∀ x, x ∉ (S : Set ℝ) → |deriv (deriv wR) x| ≤ M) ∧
      ∀ x ∈ Icc (-(R : ℝ)) R,
        wR x = w x ∧ deriv wR x = deriv w x ∧ deriv (deriv wR) x = deriv (deriv w) x := by
  obtain ⟨η, hη_cd, -, hη_zero, hη_one⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2)
    (isClosed_le continuous_const continuous_abs : IsClosed {x : ℝ | (R : ℝ) + 2 ≤ |x|})
    (isClosed_le continuous_abs continuous_const : IsClosed {x : ℝ | |x| ≤ (R : ℝ) + 1})
    (Set.disjoint_left.mpr fun x hxs hxt ↦ by dsimp at hxs hxt; linarith)
  let wR : ℝ → ℝ := fun x ↦ η x * w x
  have hwR_z : ∀ x, (R : ℝ) + 2 < |x| → wR =ᶠ[𝓝 x] 0 := fun x hx ↦
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hx) fun y hy ↦ by
      simp [wR, (hη_zero y).mp hy.le]
  let K : Set ℝ := Icc (-((R : ℝ) + 3)) ((R : ℝ) + 3)
  have hnotK : ∀ x ∉ K, (R : ℝ) + 2 < |x| := fun x hxK ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hxK
    rcases hxK with h | h <;> linarith [neg_abs_le x, le_abs_self x]
  have hwR_1 : ContDiff ℝ 1 wR := (hη_cd.of_le (by norm_num)).mul hw₁
  obtain ⟨M₀, hM₀, bM₀⟩ := exists_bound_abs_Icc hwR_1.continuous ((R : ℝ) + 3)
  obtain ⟨M₁, _, bM₁⟩ := exists_bound_abs_Icc (hwR_1.continuous_deriv le_rfl) ((R : ℝ) + 3)
  obtain ⟨Cη, hCη, bη⟩ := exists_bound_abs_Icc hη_cd.continuous ((R : ℝ) + 3)
  obtain ⟨Cη', hCη', bη'⟩ :=
    exists_bound_abs_Icc (hη_cd.continuous_deriv (by norm_num)) ((R : ℝ) + 3)
  obtain ⟨Cη'', hCη'', bη''⟩ :=
    exists_bound_abs_Icc (hη_cd.deriv' (n := 1)).continuous_deriv_one ((R : ℝ) + 3)
  obtain ⟨Cw, _, bw⟩ := exists_bound_abs_Icc hw₁.continuous ((R : ℝ) + 3)
  obtain ⟨Cw', _, bw'⟩ := exists_bound_abs_Icc (hw₁.continuous_deriv le_rfl) ((R : ℝ) + 3)
  obtain ⟨Cw'', hCw''⟩ := hw₂_bdd ((R : ℝ) + 3)
  let M : ℝ := max (max M₀ M₁) (Cη'' * Cw + 2 * (Cη' * Cw') + Cη * max Cw'' 0)
  have hM0 : 0 ≤ M := le_max_of_le_left (le_max_of_le_left hM₀)
  have hS_open : IsOpen (S : Set ℝ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  refine ⟨wR, hwR_1, hη_cd.contDiffOn.mul hw₂, HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (fun x hx ↦ by_contra fun hnot ↦ hx (hwR_z x (hnotK x hnot)).self_of_nhds),
    ⟨M, hM0, fun x ↦ ?_, fun x hxS ↦ ?_⟩, fun x hx ↦ ?_⟩
  · by_cases hxK : x ∈ K
    · exact ⟨(bM₀ x hxK).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (bM₁ x hxK).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · rw [(hwR_z x (hnotK x hxK)).self_of_nhds, Pi.zero_apply, abs_zero,
        (hwR_z x (hnotK x hxK)).deriv_eq, show deriv (0 : ℝ → ℝ) x = 0 from deriv_const x 0,
        abs_zero]
      exact ⟨hM0, hM0⟩
  · by_cases hxK : x ∈ K
    · have hdwR : deriv wR = fun y ↦ deriv η y * w y + η y * deriv w y := funext fun y ↦
        deriv_fun_mul (hη_cd.differentiable (by norm_num) y) (hw₁.differentiable one_ne_zero y)
      have hη_d2 := (hη_cd.deriv' (n := 1)).differentiable one_ne_zero x
      have hw_d2 := (((contDiffOn_succ_iff_deriv_of_isOpen hS_open).mp hw₂).2.2.differentiableOn
        one_ne_zero).differentiableAt (hS_open.mem_nhds hxS)
      rw [hdwR, deriv_fun_add (hη_d2.fun_mul (hw₁.differentiable one_ne_zero x))
        ((hη_cd.differentiable (by norm_num) x).fun_mul hw_d2),
        deriv_fun_mul hη_d2 (hw₁.differentiable one_ne_zero x),
        deriv_fun_mul (hη_cd.differentiable (by norm_num) x) hw_d2]
      have h1 : |deriv (deriv η) x * w x + deriv η x * deriv w x +
          (deriv η x * deriv w x + η x * deriv (deriv w) x)| ≤
          |deriv (deriv η) x| * |w x| + |deriv η x| * |deriv w x| +
            (|deriv η x| * |deriv w x| + |η x| * |deriv (deriv w) x|) := calc
        |deriv (deriv η) x * w x + deriv η x * deriv w x +
            (deriv η x * deriv w x + η x * deriv (deriv w) x)| ≤
          |deriv (deriv η) x * w x + deriv η x * deriv w x| +
            |deriv η x * deriv w x + η x * deriv (deriv w) x| := abs_add_le _ _
        _ ≤ (|deriv (deriv η) x * w x| + |deriv η x * deriv w x|) +
            (|deriv η x * deriv w x| + |η x * deriv (deriv w) x|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = _ := by simp only [abs_mul]
      have h2 : |deriv (deriv η) x| * |w x| + |deriv η x| * |deriv w x| +
          (|deriv η x| * |deriv w x| + |η x| * |deriv (deriv w) x|) ≤
          Cη'' * Cw + 2 * (Cη' * Cw') + Cη * max Cw'' (0 : ℝ) := by
        linarith [mul_le_mul (bη'' x hxK) (bw x hxK) (abs_nonneg _) hCη'',
          mul_le_mul (bη' x hxK) (bw' x hxK) (abs_nonneg _) hCη',
          mul_le_mul (bη x hxK) ((hCw'' x hxK hxS).trans (le_max_left Cw'' (0 : ℝ)))
            (abs_nonneg _) hCη]
      exact (h1.trans h2).trans (le_max_right _ _)
    · have hdz : deriv wR =ᶠ[𝓝 x] 0 := Filter.mem_of_superset
        ((isOpen_lt continuous_const continuous_abs).mem_nhds (hnotK x hxK)) fun y hy ↦ by
          simpa using (hwR_z y hy).deriv_eq
      rw [show deriv (deriv wR) x = 0 by simpa using hdz.deriv_eq, abs_zero]; exact hM0
  · rw [mem_Icc] at hx
    have hxI : x ∈ Ioo (-((R : ℝ) + 1)) ((R : ℝ) + 1) := ⟨by linarith, by linarith⟩
    have hev : wR =ᶠ[𝓝 x] w := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxI) fun y hy ↦ by
      simp [wR, (hη_one y).mp (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)]
    have hev' : deriv wR =ᶠ[𝓝 x] deriv w := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxI)
      fun y hy ↦ Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy)
        fun z hz ↦ by simp [wR, (hη_one z).mp (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)])
    exact ⟨hev.self_of_nhds, hev.deriv_eq, hev'.deriv_eq⟩

/-- Subsequence $P$-a.s. convergence of local Brownian Itô integrals on $\{t \le \tau\}$
for uniformly bounded predictable integrands converging pointwise. -/
lemma exists_subseq_tendsto_localItoIntegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) (τ : Ω → WithTop ℝ≥0)
    (hτ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then σ t ω else 0))
    {gk : ℕ → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ}
    (hgk_pred : ∀ k, IsStronglyPredictable ℱ (gk k)) (hg_pred : IsStronglyPredictable ℱ g)
    {M : ℝ} (hM : 0 ≤ M) (hgk_bd : ∀ k s ω, |gk k s ω| ≤ M) (hg_bd : ∀ s ω, |g s ω| ≤ M)
    (hlim : ∀ s ω, Tendsto (fun k ↦ gk k s ω) atTop (𝓝 (g s ω))) (t : ℝ≥0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      Tendsto (fun j ↦ hW.localItoIntegral (fun s ω' ↦ gk (φ j) s ω' * σ s ω') t ω)
        atTop (𝓝 (hW.localItoIntegral (fun s ω' ↦ g s ω' * σ s ω') t ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σm : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then σ s ω else 0
  have hbi {z : ℝ≥0 → Ω → ℝ} (hz : IsStronglyPredictable ℱ z) (hb : ∀ s ω, |z s ω| ≤ M) :
      BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then z s ω * σm s ω else 0) := by
    have hp := ((hz.mul hτ.isStronglyPredictable).mono (le_refl ℱ.predictable)
      |>.measurable).isStronglyPredictable_ite_zero (measurableSet_Iic (a := t))
    refine ⟨hp, fun T ↦ ((hτ.memLp T).const_mul M).mono
      (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    dsimp only [Function.uncurry, σm]; split_ifs
    · simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM] using
        mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)
    · simp only [mul_zero, norm_zero, le_refl]
    · simp only [norm_zero]; exact norm_nonneg _
    · simp only [mul_zero, norm_zero, le_refl]
  let Hmk (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if s ≤ t then gk k s ω * σm s ω else 0
  let Hm (s : ℝ≥0) (ω : Ω) : ℝ := if s ≤ t then g s ω * σm s ω else 0
  have hHmk (k : ℕ) := hbi (hgk_pred k) (hgk_bd k); have hHm := hbi hg_pred hg_bd
  have hL2_int :
      Tendsto (fun k ↦ ∫ ω, (hW.itoIntegral (Hmk k) t ω - hW.itoIntegral Hm t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
    have heq_sq (k : ℕ) : ∫ ω, (hW.itoIntegral (Hmk k) t ω - hW.itoIntegral Hm t ω) ^ 2 ∂P =
        ∫ p, (Hmk k p.1 p.2 - Hm p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
      rw [integral_congr_ae (((hW.itoIntegral_sub_indist hcW (hHmk k) hHm).ae_eq_eval t).mono
        fun ω hω ↦ by dsimp only [Pi.sub_apply] at hω; rw [← hω])]
      exact hW.integral_sq_itoIntegral hcW ((hHmk k).sub hHm) t
    simp_rw [heq_sq]; rw [← integral_zero (G := ℝ) (μ := (timeMeasure t).prod P)]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ 4 * M ^ 2 * (σm p.1 p.2) ^ 2)
      (fun k ↦ by simpa only [Function.uncurry, Pi.sub_apply] using
        (((hHmk k).sub hHm).memLp_timeMeasure t).integrable_sq.aestronglyMeasurable)
      (by simpa only [Function.uncurry, σm] using
        (hτ.memLp_timeMeasure t).integrable_sq.const_mul (4 * M ^ 2))
      (fun k ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Hmk, Hm]; split_ifs
      · rw [← sub_mul, mul_pow]
        have ha : |gk k p.1 p.2 - g p.1 p.2| ≤ 2 * M :=
          (abs_sub _ _).trans ((add_le_add (hgk_bd k _ _) (hg_bd _ _)).trans_eq (two_mul _).symm)
        exact mul_le_mul_of_nonneg_right
          ((sq_abs (gk k p.1 p.2 - g p.1 p.2) ▸ pow_le_pow_left₀ (abs_nonneg _) ha 2).trans_eq
            (by ring)) (sq_nonneg _)
      · rw [sub_self, zero_pow two_ne_zero]; positivity
    · dsimp only [Hmk, Hm]; split_ifs
      · simpa only [sub_self, zero_mul, zero_pow two_ne_zero, sub_mul] using
          (((hlim p.1 p.2).sub (tendsto_const_nhds (x := g p.1 p.2))).mul_const
            (σm p.1 p.2)).pow 2
      · simp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun k ↦ (hW.memLp_itoIntegral hcW (hHmk k) t).sub (hW.memLp_itoIntegral hcW hHm t))
      hL2_int)).exists_seq_tendsto_ae
  refine ⟨φ, hφ_mono, ?_⟩
  have hloc_k (k : ℕ) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ gk k s ω * σ s ω) := by
    simpa only [mul_comm] using hσ.mul_of_locally_bounded (hgk_pred k)
      (.of_forall fun _ _ ↦ ⟨M, fun s _ ↦ hgk_bd k s _⟩)
  have hloc_g : LocallyBrownianIntegrable ℱ P (fun s ω ↦ g s ω * σ s ω) := by
    simpa only [mul_comm] using hσ.mul_of_locally_bounded hg_pred
      (.of_forall fun _ _ ↦ ⟨M, fun s _ ↦ hg_bd s _⟩)
  filter_upwards [hφ_ae,
    ae_all_iff.mpr fun k ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae hcW
      (hloc_k k) (hHmk k) t,
    hW.localItoIntegral_eq_itoIntegral_on_event_ae hcW hloc_g hHm t]
    with ω hito_ae hloc_eq_k hloc_eq hm_le
  have h1 (j : ℕ) : hW.localItoIntegral (fun s ω' ↦ gk (φ j) s ω' * σ s ω') t ω =
      hW.itoIntegral (Hmk (φ j)) t ω :=
    hloc_eq_k (φ j) fun s hs ↦ by
      simp only [σm, hs.2, ↓reduceIte, WithTop.coe_le_coe.mpr hs.2 |>.trans hm_le]
  have h2 : hW.localItoIntegral (fun s ω' ↦ g s ω' * σ s ω') t ω = hW.itoIntegral Hm t ω :=
    hloc_eq fun s hs ↦ by
      simp only [σm, hs.2, ↓reduceIte, WithTop.coe_le_coe.mpr hs.2 |>.trans hm_le]
  simpa only [h1, h2] using hito_ae

private lemma comp_contDiff_add_caglad_of_bdd_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {M : ℝ} (hM : 0 ≤ M)
    (hw' : ∀ x, |deriv w x| ≤ M) (hw'' : ∀ x, |deriv (deriv w) x| ≤ M) (t : ℝ≥0) :
    (fun ω ↦ w (Y t ω + ξ t ω)) =ᵐ[P] fun ω ↦
      cagladItoGenRHS (· < ·) hY.isFilteredPreBrownian Y μ σ ξ hξ_bv w (deriv (deriv w)) t ω := by
  have hW := hY.isFilteredPreBrownian; have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ε : ℕ → ℝ≥0 := fun k ↦ 1 / ((k : ℝ≥0) + 1)
  have hε_pos (k : ℕ) : 0 < ε k :=
    div_pos one_pos (add_pos_of_nonneg_of_pos k.cast_nonneg one_pos)
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨NNReal.tendsto_coe.mp
        (by simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
      Filter.Eventually.of_forall hε_pos⟩
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ :=
    hY.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
  let Xk (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := Y s ω + cagladBackwardAvg (fun u ↦ ξ u ω) (ε k) s
  have hXk_ito (k : ℕ) := isItoProcess_add_cagladBackwardAvg hY hξ_adapt hξ_bv (hε_pos k)
  have hw'_cont : Continuous (deriv w) := hw.continuous_deriv (by norm_num)
  have hw''_cont : Continuous (deriv (deriv w)) := (hw.deriv' (n := 1)).continuous_deriv_one
  have hξp := hξ_adapt.isStronglyPredictable_of_isLeftContinuous
    fun ω ↦ (hξ_bv ω).isCaglad.isLeftContinuous
  have hm_step (m : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ m ω →
      w (Y t ω + ξ t ω) =
        cagladItoGenRHS (· < ·) hW Y μ σ ξ hξ_bv w (deriv (deriv w)) t ω := by
    obtain ⟨φ, hφ_mono, hφ_ito⟩ := exists_subseq_tendsto_localItoIntegral hW hY.ae_continuous_W
      hY.locallyBrownianIntegrable_diff (τ m) (hτ_bi m)
      (gk := fun k s ω ↦ deriv w (Xk k s ω)) (g := fun s ω ↦ deriv w (Y s ω + ξ s ω))
      (fun k ↦ hw'_cont.comp_stronglyMeasurable (hXk_ito k).isStronglyPredictable_X)
      (hw'_cont.comp_stronglyMeasurable (hY.isStronglyPredictable_X.add hξp))
      hM (fun k s ω ↦ hw' _) (fun s ω ↦ hw' _)
      (fun s ω ↦ hw'_cont.continuousAt.tendsto.comp
        (tendsto_const_nhds.add ((tendsto_cagladBackwardAvg (hξ_bv ω) s).comp hε_gt))) t
    filter_upwards [hY.ae_continuous_X, hY.ae_integrableOn_drift,
      hY.locallyBrownianIntegrable_diff.ae_integrableOn_sq, hφ_ito,
      ae_all_iff.mpr fun k ↦ ((hXk_ito k).comp_contDiff hw).eq_indist.ae_eq_eval t]
      with ω hcY hμω hσω hito_seq heq_k hm_le
    have hc_avg (e : ℝ≥0) : Continuous (fun s ↦ Y s ω + cagladBackwardAvg (fun u ↦ ξ u ω) e s) :=
      hcY.fun_add (continuous_cagladBackwardAvg (hξ_bv ω) e)
    have hX_lim (s : ℝ≥0) : Tendsto (fun j ↦ Xk (φ j) s ω) atTop (𝓝 (Y s ω + ξ s ω)) :=
      tendsto_const_nhds.add ((tendsto_cagladBackwardAvg (hξ_bv ω) s).comp
        (hε_gt.comp hφ_mono.tendsto_atTop))
    have hL_seq : Tendsto (fun j ↦ w (Xk (φ j) t ω)) atTop (𝓝 (w (Y t ω + ξ t ω))) :=
      hw.continuous.continuousAt.tendsto.comp (hX_lim t)
    have hI_dr (e : ℝ≥0) : IntegrableOn (fun s ↦
        deriv w (Y s ω + cagladBackwardAvg (fun u ↦ ξ u ω) e s) * μ s ω +
        (1 / 2) * deriv (deriv w) (Y s ω + cagladBackwardAvg (fun u ↦ ξ u ω) e s) *
          (σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
      (integrableOn_bdd_mul_Ioc (hw'_cont.comp (hc_avg e)).aestronglyMeasurable
        (fun s _ ↦ hw' _) (hμω t)).add (integrableOn_bdd_mul_Ioc
          (continuous_const.fun_mul (hw''_cont.comp (hc_avg e))).aestronglyMeasurable
          (fun s _ ↦ by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact mul_le_mul_of_nonneg_left (hw'' _) (by norm_num)) (hσω t))
    have hμσ_seq := tendsto_integral_of_dominated_convergence
      (fun s ↦ M * |μ s ω| + (1 / 2) * M * (σ s ω) ^ 2)
      (fun j ↦ (hI_dr (ε (φ j))).aestronglyMeasurable)
      (((hμω t).norm.const_mul M).add ((hσω t).const_mul ((1 / 2) * M)))
      (fun j ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
        rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw' _) (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg (σ s ω))]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw'' _) (by norm_num))
            (sq_nonneg _))
      (.of_forall fun s ↦ ((hw'_cont.continuousAt.tendsto.comp (hX_lim s)).mul_const (μ s ω)).add
        (((hw''_cont.continuousAt.tendsto.comp (hX_lim s)).const_mul (1 / 2)).mul_const _))
    have hξ_seq := (tendsto_integral_deriv_mul_cagladBackwardDiff (hξ_bv ω) hcY
      (hw.of_le (by norm_num)) t).comp (hε_gt.comp hφ_mono.tendsto_atTop)
    have heq_j (j : ℕ) : (∫ s in Ioc 0 t, (deriv w (Xk (φ j) s ω) * (μ s ω +
          (ξ s ω - ξ (s - ε (φ j)) ω) / (ε (φ j) : ℝ)) +
          (1 / 2) * deriv (deriv w) (Xk (φ j) s ω) * (σ s ω) ^ 2) ∂nnvolume) =
        (∫ s in Ioc 0 t, (deriv w (Xk (φ j) s ω) * μ s ω +
          (1 / 2) * deriv (deriv w) (Xk (φ j) s ω) * (σ s ω) ^ 2) ∂nnvolume) +
          ∫ s in Ioc 0 t, deriv w (Xk (φ j) s ω) *
            ((ξ s ω - ξ (s - ε (φ j)) ω) / (ε (φ j) : ℝ)) ∂nnvolume := by
      have hI3 := integrableOn_bdd_mul_Ioc
        (hw'_cont.comp (hc_avg (ε (φ j)))).aestronglyMeasurable
        (fun s _ ↦ hw' _) (integrableOn_cagladBackwardDiff (hξ_bv ω) (hε_pos (φ j)) t)
      have hpt : (fun s ↦ deriv w (Xk (φ j) s ω) *
            (μ s ω + (ξ s ω - ξ (s - ε (φ j)) ω) / (ε (φ j) : ℝ)) +
            (1 / 2) * deriv (deriv w) (Xk (φ j) s ω) * (σ s ω) ^ 2) =
          fun s ↦ (deriv w (Xk (φ j) s ω) * μ s ω +
            (1 / 2) * deriv (deriv w) (Xk (φ j) s ω) * (σ s ω) ^ 2) +
            deriv w (Xk (φ j) s ω) * ((ξ s ω - ξ (s - ε (φ j)) ω) / (ε (φ j) : ℝ)) := by
        ext s; ring
      have h2 := integral_add (hI_dr (ε (φ j))) hI3
      dsimp only [Pi.add_apply, Xk, Function.comp_def] at hpt h2 ⊢; rw [hpt, h2]
    have htot := ((tendsto_const_nhds (x := w (Y 0 ω)).add
      (hμσ_seq.add hξ_seq)).add (hito_seq hm_le))
    have hlim_eq : w (Y 0 ω) +
        ((∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
            (1 / 2) * deriv (deriv w) (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
          ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
              ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure -
            ∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
              ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) +
            ∑' s : ℝ≥0, if s < t then
              w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0)) +
        hW.localItoIntegral (fun s ω' ↦ deriv w (Y s ω' + ξ s ω') * σ s ω') t ω =
      cagladItoGenRHS (· < ·) hW Y μ σ ξ hξ_bv w (deriv (deriv w)) t ω := by
      dsimp only [cagladItoGenRHS]; ring
    rw [hlim_eq] at htot
    refine tendsto_nhds_unique (hL_seq.congr fun j ↦ heq_k (φ j)) (htot.congr fun j ↦ ?_)
    have hj := heq_j j
    dsimp only [Xk, Function.comp_def] at hj ⊢
    rw [cagladBackwardAvg_zero, add_zero, hj]
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hm_step] with ω htop hm_all
  obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  exact hm_all m hm.le

/-- Localization cutoff lifting for $Y + \xi$ from compactly supported $C^1$ approximations
$(w_R, g_{2,R})$ agreeing with $(w, g_2)$ on $[-R, R]$. -/
lemma caglad_ito_lift_from_cutoff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w g₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (hg₂m : Measurable g₂)
    (hg₂b : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc (-R) R, |g₂ x| ≤ C)
    (hcut : ∀ R : ℕ, ∃ wR g₂R : ℝ → ℝ, ContDiff ℝ 1 wR ∧
      (∀ x ∈ Icc (-(R : ℝ)) R, wR x = w x ∧ deriv wR x = deriv w x ∧ g₂R x = g₂ x) ∧
      ∀ t : ℝ≥0, (fun ω ↦ wR (Y t ω + ξ t ω)) =ᵐ[P] fun ω ↦
        wR (Y 0 ω) +
          (∫ s in Ioc 0 t, (deriv wR (Y s ω + ξ s ω) * μ s ω +
            (1 / 2) * g₂R (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
          ((∫ s in Ioc 0 t, deriv wR (Y s ω + ξ s ω)
              ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
            (∫ s in Ioc 0 t, deriv wR (Y s ω + ξ s ω)
              ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
          (∑' s : ℝ≥0, if s < t then
            wR (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - wR (Y s ω + ξ s ω) else 0) +
          hY.isFilteredPreBrownian.localItoIntegral
            (fun s ω ↦ deriv wR (Y s ω + ξ s ω) * σ s ω) t ω) :
    (fun t ω ↦ w (Y t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s < t then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω := by
  have hW := hY.isFilteredPreBrownian
  change (fun t ω ↦ w (Y t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
    cagladItoGenRHS (· < ·) hW Y μ σ ξ hξ_bv w g₂ t ω
  have hloc := locallyBrownianIntegrable_comp_add_caglad_mul (hw₁.continuous_deriv le_rfl)
    hY.isStronglyPredictable_X hY.ae_continuous_X hξ_adapt hξ_bv hY.locallyBrownianIntegrable_diff
  obtain ⟨hL, hR⟩ := ae_isLeftContinuous_caglad_itoRHS hY hξ_adapt hξ_bv hw₁ hg₂m hg₂b hloc
  refine IsModification.indistinguishable_of_isLeftContinuous (fun t ↦ ?_) hL hR
  choose wR g₂R hwR₁ hwR_eq hwR_ae using hcut
  have hlocR (R : ℕ) := locallyBrownianIntegrable_comp_add_caglad_mul
    ((hwR₁ R).continuous_deriv le_rfl) hY.isStronglyPredictable_X hY.ae_continuous_X
    hξ_adapt hξ_bv hY.locallyBrownianIntegrable_diff
  have hdiff_ae (R : ℕ) : ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t,
      deriv (wR R) (Y s ω + ξ s ω) * σ s ω - deriv w (Y s ω + ξ s ω) * σ s ω = 0) →
      hW.localItoIntegral (fun s ω ↦ deriv (wR R) (Y s ω + ξ s ω) * σ s ω) t ω =
        hW.localItoIntegral (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω := by
    filter_upwards [hW.localItoIntegral_eq_zero_on_event_ae hY.ae_continuous_W
      ((hlocR R).sub hloc) t,
      (hW.localItoIntegral_sub_indist hY.ae_continuous_W (hlocR R) hloc).ae_eq_eval t]
      with ω hz hsub h0
    dsimp only [Pi.sub_apply] at hsub; exact sub_eq_zero.mp (by rw [← hsub]; exact hz h0)
  filter_upwards [ae_bdd_abs_add_caglad hY.ae_continuous_X hξ_bv,
    ae_all_iff.mpr fun R ↦ hwR_ae R t, ae_all_iff.mpr hdiff_ae] with ω hB haeR hlocR_eq
  obtain ⟨B, -, hBbd⟩ := hB t; obtain ⟨R, hBR⟩ := exists_nat_ge B
  have hmem (s : ℝ≥0) (hs : s ∈ Icc 0 t) :
      Y s ω + ξ s ω ∈ Icc (-(R : ℝ)) R ∧
        Y s ω + Function.rightLim (fun u ↦ ξ u ω) s ∈ Icc (-(R : ℝ)) R :=
    ⟨abs_le.mp ((hBbd s hs).1.trans hBR), abs_le.mp ((hBbd s hs).2.trans hBR)⟩
  have heq := haeR R; dsimp only [cagladItoGenRHS] at heq ⊢
  have heq_0 := (hwR_eq R _ (hmem 0 ⟨zero_le, zero_le⟩).1).1
  rw [(hξ_bv ω).apply_zero, add_zero] at heq_0
  have heq_dr : (∫ s in Ioc 0 t, (deriv (wR R) (Y s ω + ξ s ω) * μ s ω +
      (1 / 2) * g₂R R (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) =
      ∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
        (1 / 2) * g₂ (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hs' := hwR_eq R _ (hmem s ⟨hs.1.le, hs.2⟩).1; rw [hs'.2.1, hs'.2.2]
  have heq_stieltjes (L : StieltjesFunction ℝ≥0) :
      (∫ s in Ioc 0 t, deriv (wR R) (Y s ω + ξ s ω) ∂L.measure) =
        ∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω) ∂L.measure :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hwR_eq R _ (hmem s ⟨hs.1.le, hs.2⟩).1).2.1
  have heq_jmp : (∑' s : ℝ≥0, if s < t then
        wR R (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - wR R (Y s ω + ξ s ω) else 0) =
      ∑' s : ℝ≥0, if s < t then
        w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0 := by
    congr 1 with s; split_ifs with hst
    · rw [(hwR_eq R _ (hmem s ⟨zero_le, hst.le⟩).2).1,
        (hwR_eq R _ (hmem s ⟨zero_le, hst.le⟩).1).1]
    · rfl
  have heq_ito := hlocR_eq R fun s hs ↦ by
    rw [(hwR_eq R _ (hmem s ⟨hs.1.le, hs.2⟩).1).2.1, sub_self]
  rwa [(hwR_eq R _ (hmem t ⟨zero_le, le_rfl⟩).1).1, heq_0, heq_dr, heq_stieltjes _,
    heq_stieltjes _, heq_jmp, heq_ito] at heq

/-- **$C^2$ Itô formula for $X = Y + \xi$**: for a continuous Brownian Itô process $Y$, an
adapted càglàd locally-bounded-variation process $\xi$ with $\xi_0 = 0$, and
$w \in C^2(\mathbb{R})$, $w(X_t)$ equals $w(Y_0)$ plus the drift/quadratic-variation Lebesgue
integral, the continuous Stieltjes integral wrt $d\xi^{\mathrm{c}}$, the jump sum over $s < t$,
and the local Itô integral of $w'(X_s)\sigma_s$, up to indistinguishability. -/
theorem IsItoProcess.comp_contDiff_add_caglad_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    (fun t ω ↦ w (Y t ω + ξ t ω)) ≡ᵐ[P] fun t ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 t, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * deriv (deriv w) (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 t, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s < t then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) t ω := by
  have hw₁ : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw₂_cont : Continuous (deriv (deriv w)) := (hw.deriv' (n := 1)).continuous_deriv_one
  refine caglad_ito_lift_from_cutoff hY hξ_adapt hξ_bv hw₁ hw₂_cont.measurable (fun R ↦
    let ⟨C, _, hC⟩ := exists_bound_abs_Icc hw₂_cont R; ⟨C, hC⟩) fun R ↦ ?_
  obtain ⟨wR, hwR₁, hwR₂, -, ⟨M, hM, hwR_b01, hwR_b2⟩, hwR_eq⟩ :=
    exists_cutoff_contDiff_eqOn hw₁ ∅ hw.contDiffOn (fun R' ↦
      let ⟨C, _, hC⟩ := exists_bound_abs_Icc hw₂_cont R'; ⟨C, fun x hx _ ↦ hC x hx⟩) R
  have hwR_cd : ContDiff ℝ 2 wR := by
    simpa only [Finset.coe_empty, compl_empty, contDiffOn_univ] using hwR₂
  exact ⟨wR, deriv (deriv wR), hwR₁, hwR_eq, fun t ↦ comp_contDiff_add_caglad_of_bdd_ae
    hY hξ_adapt hξ_bv hwR_cd hM (fun x ↦ (hwR_b01 x).2) (fun x ↦ hwR_b2 x (by simp)) t⟩

/-- **Right-limit $C^2$ Itô formula for $X = Y + \xi$**: evaluating at $X_{T+}$ includes the jump
at $T$ ($s \le T$). -/
theorem IsItoProcess.comp_contDiff_add_caglad_rightLim_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {Y μ σ ξ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_bv : ∀ ω, IsCagladBVZero (fun t ↦ ξ t ω))
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    (fun T ω ↦ w (Y T ω + Function.rightLim (fun u ↦ ξ u ω) T)) ≡ᵐ[P] fun T ω ↦
      w (Y 0 ω) +
        (∫ s in Ioc 0 T, (deriv w (Y s ω + ξ s ω) * μ s ω +
          (1 / 2) * deriv (deriv w) (Y s ω + ξ s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        ((∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure) -
          (∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
            ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hξ_bv ω)).measure)) +
        (∑' s : ℝ≥0, if s ≤ T then
          w (Y s ω + Function.rightLim (fun u ↦ ξ u ω) s) - w (Y s ω + ξ s ω) else 0) +
        hY.isFilteredPreBrownian.localItoIntegral
          (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ s ω) T ω := by
  have hw₁ : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw₂_cont : Continuous (deriv (deriv w)) := (hw.deriv' (n := 1)).continuous_deriv_one
  refine caglad_ito_rightLim_of_indist hY hξ_bv hw₁ (ae_integrableOn_add_caglad_drift
    hY.isStronglyPredictable_X hY.ae_continuous_X
    hY.ae_integrableOn_drift hY.locallyBrownianIntegrable_diff hξ_adapt hξ_bv
    (hw₁.continuous_deriv le_rfl) hw₂_cont.measurable fun R ↦
      let ⟨C, _, hC⟩ := exists_bound_abs_Icc hw₂_cont R; ⟨C, hC⟩)
    (locallyBrownianIntegrable_comp_add_caglad_mul (hw₁.continuous_deriv le_rfl)
      hY.isStronglyPredictable_X hY.ae_continuous_X hξ_adapt hξ_bv
      hY.locallyBrownianIntegrable_diff)
    (hY.comp_contDiff_add_caglad_indist hξ_adapt hξ_bv hw)

end ItoFormulaContDiff

end ProbabilityTheory

end
end
