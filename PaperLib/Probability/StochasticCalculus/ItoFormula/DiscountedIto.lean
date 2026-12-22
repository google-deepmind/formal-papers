module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.HittingTime
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppedValue

/-!
# Discounted Itô Expectation Identities and Geometric Brownian Motion

Discounted Dynkin-type Itô expectation identities for bounded Itô processes and stopped `C²`
transforms on open sets, together with the `IsItoProcess` representation of
`TauCeti.Probability.geometricBrownianMotion` and a Wiener-space witness.

## Main declarations

* `ProbabilityTheory.integral_exp_neg_mul_itoProcess_sub`: discounted expectation identity
  `E[e^{-α T} Y_T] - E[Y_0] = E[∫_{(0, T]} e^{-α s} (μY_s - α Y_s) ds]` for uniformly bounded
  continuous Brownian Itô processes.
* `ProbabilityTheory.integral_exp_neg_mul_stoppedProcess_eq`,
  `ProbabilityTheory.integral_exp_neg_mul_stoppedProcess_le`: discounted Dynkin identity and
  superharmonic upper bound for stopped `C²` transforms `F(X_{τ ∧ T})` remaining in an open
  set `U`.
* `ProbabilityTheory.isItoProcess_geometricBrownianMotion`: representation of
  `TauCeti.Probability.geometricBrownianMotion x μ₀ σ W` as an `IsItoProcess`.
* `ProbabilityTheory.exists_discounted_ito_gbm_witness`: non-vacuity witness on Wiener space
  instantiating `isItoProcess_geometricBrownianMotion` and
  `integral_exp_neg_mul_stoppedProcess_eq`.

## Formalization notes

None.

## References

* Shuqing Jiang, Zongxia Liang, Weiming Wu, *Stock loan with Automatic termination clause, cap
  and margin*, arXiv:1005.1357 (2010) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Discounted Itô Expectation Formula -/

section DiscountedIto

private lemma integral_Ioc_coe_nnvolume {u v : ℝ≥0} (huv : u ≤ v) (f : ℝ → ℝ) :
    ∫ s in Ioc u v, f (s : ℝ) ∂nnvolume = ∫ s in (u : ℝ)..(v : ℝ), f s := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (u : ℝ) v = Ioc u v := by
    ext s; simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  have hm := (NNReal.isClosedEmbedding_coe.measurableEmbedding).integral_map
    (μ := nnvolume.restrict (Ioc u v)) (g := f)
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict_of_subset
      (fun (_ : ℝ) (hx : _ ∈ Ioc (u : ℝ) v) ↦ u.coe_nonneg.trans hx.1.le)] at hm
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv), hm, hpre]

private lemma integral_Ioc_neg_mul_exp {u v : ℝ≥0} (huv : u ≤ v) (α : ℝ) :
    ∫ s in Ioc u v, (-α) * Real.exp (-α * (s : ℝ)) ∂nnvolume =
      Real.exp (-α * (v : ℝ)) - Real.exp (-α * (u : ℝ)) := by
  rw [integral_Ioc_coe_nnvolume huv (fun s ↦ (-α) * Real.exp (-α * s))]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ Real.exp (-α * s)) (f' := fun s : ℝ ↦ (-α) * Real.exp (-α * s))
    (fun s _ ↦ ?_) ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _)
  have hd := (Real.hasDerivAt_exp (-α * s)).comp s ((hasDerivAt_id s).const_mul (-α))
  simp only [mul_one] at hd; rwa [mul_comm] at hd

private lemma exp_neg_mul_bound {α : ℝ} {T s : ℝ≥0} (hs : s ≤ T) :
    Real.exp (-α * (s : ℝ)) ≤ max 1 (Real.exp (-α * (T : ℝ))) := by
  rcases le_total (-α * (s : ℝ)) 0 with hle | hge
  · exact (Real.exp_le_one_iff.mpr hle).trans (le_max_left _ _)
  · rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hspos
    · rw [← hs0, mul_zero, Real.exp_zero]; exact le_max_left _ _
    · have hα0 : α ≤ 0 := by nlinarith
      exact (Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr hs])).trans (le_max_right _ _)

private lemma integrableOn_Ioc_cont {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Ioc 0 T) nnvolume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma integrableOn_exp_mul {α : ℝ} {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) nnvolume) :
    IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * f s) (Ioc 0 T) nnvolume := by
  have hm : Measurable (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ))) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable
  refine (hf.norm.const_mul (max 1 (Real.exp (-α * (T : ℝ))))).mono'
    (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (exp_neg_mul_bound hs.2) (abs_nonneg _)

private lemma pathwise_discounted_drift_identity {α : ℝ} {T : ℝ≥0} {Y₀ : ℝ}
    {Y μ M : ℝ≥0 → ℝ} (hμ : IntegrableOn μ (Ioc 0 T) nnvolume)
    (hY_cont : Continuous Y) (hM_cont : Continuous M)
    (hY_eq : ∀ t : ℝ≥0, t ≤ T → Y t = Y₀ + (∫ s in Ioc 0 t, μ s ∂nnvolume) + M t) :
    ∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * (μ s - α * Y s) ∂nnvolume =
      Real.exp (-α * (T : ℝ)) * Y T - Y₀ - Real.exp (-α * (T : ℝ)) * M T -
        ∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * M s ∂nnvolume := by
  let ν : Measure ℝ≥0 := nnvolume.restrict (Ioc 0 T)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let A (t : ℝ≥0) : ℝ := ∫ s in Ioc 0 t, μ s ∂nnvolume
  let g (p : ℝ≥0 × ℝ≥0) : ℝ :=
    if p.2 ≤ p.1 then α * Real.exp (-α * (p.1 : ℝ)) * μ p.2 else 0
  have hg_int : Integrable g (ν.prod ν) := by
    have hm1 : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ α * Real.exp (-α * (p.1 : ℝ))) :=
      measurable_const.mul (((Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe)).measurable).comp measurable_fst)
    have haesm : AEStronglyMeasurable g (ν.prod ν) :=
      ((hm1.aestronglyMeasurable.mul hμ.aestronglyMeasurable.comp_snd).indicator
        (isClosed_le continuous_snd continuous_fst).measurableSet).congr (.of_forall fun p ↦ by
          simp only [indicator_apply, mem_ofPred_eq, Pi.mul_apply, g])
    refine ((hμ.norm.comp_snd (μ := ν)).const_mul
      (|α| * max 1 (Real.exp (-α * (T : ℝ))))).mono' haesm ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioc)] with ⟨s, u⟩ hs
    simp only [Real.norm_eq_abs, g]; split_ifs
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_neg_mul_bound hs.2) (abs_nonneg _)) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
        (abs_nonneg _)
  have hLHS_swap : ∫ s, (∫ u, g (s, u) ∂ν) ∂ν =
      ∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * A s ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinter : Ioc (0 : ℝ≥0) T ∩ Iic s = Ioc 0 s := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [show (fun u ↦ g (s, u)) = (Iic s).indicator (fun u ↦ α * Real.exp (-α * (s : ℝ)) * μ u)
        from funext fun u ↦ by simp only [g, indicator_apply, mem_Iic],
      setIntegral_indicator measurableSet_Iic, hinter, integral_const_mul]
  have hRHS_swap : ∫ u, (∫ s, g (s, u) ∂ν) ∂ν =
      (∫ u in Ioc 0 T, Real.exp (-α * (u : ℝ)) * μ u ∂nnvolume) -
        Real.exp (-α * (T : ℝ)) * A T := by
    have hpt : ∀ u ∈ Ioc (0 : ℝ≥0) T, (∫ s, g (s, u) ∂ν) =
        Real.exp (-α * (u : ℝ)) * μ u - Real.exp (-α * (T : ℝ)) * μ u := fun u hu ↦ by
      have hinter : Ioc (0 : ℝ≥0) T ∩ Ici u = Icc u T := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩⟩
      rw [show (fun s ↦ g (s, u)) = (Ici u).indicator (fun s ↦ α * Real.exp (-α * (s : ℝ)) * μ u)
          from funext fun s ↦ by simp only [g, indicator_apply, mem_Ici],
        setIntegral_indicator measurableSet_Ici, hinter, integral_Icc_eq_integral_Ioc,
        integral_mul_const,
        show (∫ s in Ioc u T, α * Real.exp (-α * (s : ℝ)) ∂nnvolume) =
            -(∫ s in Ioc u T, (-α) * Real.exp (-α * (s : ℝ)) ∂nnvolume) by
          rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring,
        integral_Ioc_neg_mul_exp hu.2 α]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hpt,
      integral_sub (integrableOn_exp_mul hμ) (hμ.const_mul _), integral_const_mul]
  have hFub : ∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * μ s ∂nnvolume =
      Real.exp (-α * (T : ℝ)) * A T +
        ∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * A s ∂nnvolume := by
    linarith [MeasureTheory.integral_integral_swap (f := fun s u ↦ g (s, u)) hg_int,
      hLHS_swap, hRHS_swap]
  have hA_eq : ∀ s ≤ T, A s = Y s - Y₀ - M s := fun s hs ↦ by
    have := hY_eq s hs; dsimp [A]; linarith
  have hY_int : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * (α * Y s))
      (Ioc 0 T) nnvolume :=
    ((integrableOn_exp_mul (integrableOn_Ioc_cont hY_cont T)).const_mul α).congr
      (.of_forall fun s ↦ by dsimp only; ring)
  have hM_int : IntegrableOn (fun s : ℝ≥0 ↦ α * Real.exp (-α * (s : ℝ)) * M s)
      (Ioc 0 T) nnvolume :=
    ((integrableOn_exp_mul (integrableOn_Ioc_cont hM_cont T)).const_mul α).congr
      (.of_forall fun s ↦ by dsimp only; ring)
  have hY0_int : IntegrableOn (fun s : ℝ≥0 ↦ α * Real.exp (-α * (s : ℝ)) * Y₀)
      (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_cont ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).mul continuous_const) T
  have hY0_val : ∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * Y₀ ∂nnvolume =
      (1 - Real.exp (-α * (T : ℝ))) * Y₀ := by
    rw [integral_mul_const,
      show (∫ s in Ioc (0 : ℝ≥0) T, α * Real.exp (-α * (s : ℝ)) ∂nnvolume) =
          -(∫ s in Ioc (0 : ℝ≥0) T, (-α) * Real.exp (-α * (s : ℝ)) ∂nnvolume) by
        rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring,
      integral_Ioc_neg_mul_exp (zero_le : 0 ≤ T) α, NNReal.coe_zero, mul_zero, Real.exp_zero]
    ring
  have hAM_eq : ∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * A s ∂nnvolume =
      (∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * (α * Y s) ∂nnvolume) -
        (1 - Real.exp (-α * (T : ℝ))) * Y₀ -
        ∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * M s ∂nnvolume := by
    have h12 := integral_sub hY_int hY0_int
    have h123 := integral_sub (hY_int.sub hY0_int) hM_int
    dsimp only [Pi.sub_apply] at h12 h123
    rw [show (∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * A s ∂nnvolume) =
        ∫ s in Ioc 0 T, (Real.exp (-α * (s : ℝ)) * (α * Y s) -
          α * Real.exp (-α * (s : ℝ)) * Y₀) - α * Real.exp (-α * (s : ℝ)) * M s ∂nnvolume from
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hA_eq s hs.2]; ring,
      h123, h12, hY0_val]
  rw [show (∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * (μ s - α * Y s) ∂nnvolume) =
      (∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * μ s ∂nnvolume) -
        ∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * (α * Y s) ∂nnvolume by
    rw [← integral_sub (integrableOn_exp_mul hμ) hY_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring, hFub, hAM_eq, hA_eq T le_rfl]
  ring

private lemma brownianIntegrable_cutoff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {σY : ℝ≥0 → Ω → ℝ}
    (hσ_loc : LocallyBrownianIntegrable ℱ P σY) (T : ℝ≥0) {Cσ : ℝ}
    (hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |σY t ω| ≤ Cσ) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then σY t ω else 0) := by
  have hloc := hσ_loc.ite_le_const T
  refine ⟨hloc.isStronglyPredictable, fun T' ↦ (memLp_const (max Cσ 0)).mono
    (hloc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_⟩
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hσ_bdd] with p hp
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right Cσ 0), Function.uncurry]
  split_ifs with hle
  · exact (hp p.1 hle).trans (le_max_left Cσ 0)
  · rw [abs_zero]; exact le_max_right Cσ 0

private lemma integrable_prod_exp_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (α : ℝ) (T : ℝ≥0) {Cσ : ℝ}
    (hH_bdd : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), |H p.1 p.2| ≤ Cσ) :
    Integrable (fun p : ℝ≥0 × Ω ↦
      α * Real.exp (-α * (p.1 : ℝ)) * hW.itoIntegral H p.1 p.2)
      ((nnvolume.restrict (Ioc 0 T)).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ : Measure ℝ≥0 := nnvolume.restrict (Ioc 0 T)
  have hμ_eq : μ = timeMeasure T := by simp [μ, timeMeasure_def, nnvolume_def]
  let M := hW.itoIntegral H
  have haesm : AEStronglyMeasurable (Function.uncurry M) (μ.prod P) :=
    ((hW.isStronglyPredictable_itoIntegral hc hH).mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hsq_lin : ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal ((M p.1 p.2) ^ 2) ∂(μ.prod P) < ⊤ := by
    rw [MeasureTheory.lintegral_prod (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((M p.1 p.2) ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable (haesm.pow 2).aemeasurable)]
    have hpt : ∀ s ∈ Ioc (0 : ℝ≥0) T,
        ∫⁻ ω : Ω, ENNReal.ofReal ((M s ω) ^ 2) ∂P ≤ ENNReal.ofReal ((max Cσ 0) ^ 2 * (T : ℝ)) := by
      intro s hs
      rw [← ofReal_integral_eq_lintegral_ofReal (hW.memLp_itoIntegral hc hH s).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hW.integral_sq_itoIntegral hc hH s]
      have hle_m : (timeMeasure s).prod P ≤ (timeMeasure T).prod P := by
        simp only [timeMeasure_def]
        exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) le_rfl
      refine (integral_mono_ae (hH.memLp_timeMeasure s).integrable_sq
        (integrable_const ((max Cσ 0) ^ 2)) ?_).trans ?_
      · filter_upwards [ae_mono hle_m hH_bdd] with p hp
        have hle : |H p.1 p.2| ≤ max Cσ 0 := hp.trans (le_max_left _ _)
        dsimp only [Function.uncurry]
        nlinarith [sq_abs (H p.1 p.2), abs_nonneg (H p.1 p.2), le_max_right Cσ 0]
      · rw [integral_const, Measure.real_def, ← univ_prod_univ, Measure.prod_prod, timeMeasure_univ,
          measure_univ, mul_one, ENNReal.coe_toReal, smul_eq_mul, mul_comm (s : ℝ)]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) (sq_nonneg _)
    calc ∫⁻ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal ((M s ω) ^ 2) ∂P ∂μ
        ≤ ∫⁻ _ : ℝ≥0, ENNReal.ofReal ((max Cσ 0) ^ 2 * (T : ℝ)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hpt s hs
      _ < ⊤ := by
          rw [lintegral_const, hμ_eq, timeMeasure_univ]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  have hM_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (M p.1 p.2) ^ 2) (μ.prod P) := by
    refine ⟨haesm.pow 2, ?_⟩
    rw [HasFiniteIntegral]; simp only [Real.eNorm_eq_ofReal_abs, abs_sq]; exact hsq_lin
  have hM_int : Integrable (Function.uncurry M) (μ.prod P) := by
    have : IsFiniteMeasure (μ.prod P) := by rw [hμ_eq]; infer_instance
    refine ((integrable_const (1 : ℝ)).add hM_sq_int).mono' haesm (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, Pi.add_apply]
    nlinarith [sq_nonneg (|M p.1 p.2| - 1), sq_abs (M p.1 p.2)]
  have hm_exp : Measurable (fun p : ℝ≥0 × Ω ↦ α * Real.exp (-α * (p.1 : ℝ))) :=
    measurable_const.mul (((Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe)).measurable).comp measurable_fst)
  refine (hM_int.norm.const_mul (|α| * max 1 (Real.exp (-α * (T : ℝ))))).mono'
    (hm_exp.aestronglyMeasurable.mul haesm) ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_restrict_mem measurableSet_Ioc)] with ⟨s, ω⟩ hs
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Function.uncurry, M]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_neg_mul_bound hs.2) (abs_nonneg _)) (abs_nonneg _)

private lemma discounted_ito_rhs_identity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {Y μY σY : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ W P Y μY σY) (α : ℝ) (T : ℝ≥0) {CY Cσ : ℝ}
    (hY_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |Y t ω| ≤ CY)
    (hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |σY t ω| ≤ Cσ) :
    let hW := hY.isFilteredPreBrownian
    let σT : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then σY t ω else 0
    let M := hW.itoIntegral σT
    Integrable (fun ω ↦ Real.exp (-α * (T : ℝ)) * Y T ω) P ∧
      Integrable (fun ω ↦ Y 0 ω) P ∧
      Integrable (fun ω ↦ Real.exp (-α * (T : ℝ)) * M T ω) P ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ α * Real.exp (-α * (p.1 : ℝ)) * M p.1 p.2)
        ((nnvolume.restrict (Ioc 0 T)).prod P) ∧
      ((fun ω ↦ ∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω) ∂nnvolume) =ᵐ[P]
        fun ω ↦ Real.exp (-α * (T : ℝ)) * Y T ω - Y 0 ω - Real.exp (-α * (T : ℝ)) * M T ω -
          ∫ s in Ioc 0 T, α * Real.exp (-α * (s : ℝ)) * M s ω ∂nnvolume) := by
  intro hW σT M
  let hσT_bi := brownianIntegrable_cutoff hY.locallyBrownianIntegrable_diff T hσ_bdd
  have hM_loc : stoppedProcess (hW.localItoIntegral σY) (fun _ ↦ (T : WithTop ℝ≥0)) ≡ᵐ[P] M := by
    have h1 := hW.stoppedProcess_localItoIntegral_indist hY.ae_continuous_W
      hY.locallyBrownianIntegrable_diff (isStoppingTime_const ℱ T)
    simp_rw [WithTop.coe_le_coe] at h1
    exact h1.trans (hW.localItoIntegral_eq_itoIntegral_indist hY.ae_continuous_W hσT_bi)
  have hσT_bdd : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), |σT p.1 p.2| ≤ max Cσ 0 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hσ_bdd] with p hp
    dsimp only [σT]; split_ifs with hle
    · exact (hp p.1 hle).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hYT_int : Integrable (fun ω ↦ Real.exp (-α * (T : ℝ)) * Y T ω) P := by
    refine (integrable_const (Real.exp (-α * (T : ℝ)) * max CY 0)).mono'
      (((hY.isStronglyPredictable_X.stronglyAdapted T).mono (ℱ.le T)).const_mul
        _).aestronglyMeasurable ?_
    filter_upwards [hY_bdd] with ω hω
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((hω T le_rfl).trans (le_max_left _ _)) (Real.exp_pos _).le
  have hY0_int : Integrable (fun ω ↦ Y 0 ω) P := by
    refine (integrable_const (max CY 0)).mono'
      ((hY.isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable ?_
    filter_upwards [hY_bdd] with ω hω
    simp only [Real.norm_eq_abs]
    exact (hω 0 zero_le).trans (le_max_left _ _)
  refine ⟨hYT_int, hY0_int,
    ((hW.memLp_itoIntegral hY.ae_continuous_W hσT_bi T).integrable one_le_two).const_mul _,
    integrable_prod_exp_itoIntegral hW hY.ae_continuous_W hσT_bi α T hσT_bdd, ?_⟩
  filter_upwards [hY.ae_integrableOn_drift, hY.ae_continuous_X, hY.eq_indist, hM_loc,
    hW.ae_continuous_itoIntegral hY.ae_continuous_W hσT_bi] with ω hμ hYc heq hMl hMc
  refine pathwise_discounted_drift_identity (hμ T) hYc hMc fun t ht ↦ ?_
  have hlt := heq t; have hmlt := hMl t
  rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr ht)] at hmlt
  rw [hlt, hmlt]

/-- **Discounted Dynkin-type expectation formula for bounded Itô processes**: for any continuous
Brownian Itô process `Y` with drift `μY` and diffusion `σY` uniformly bounded on `[0, T]`, and any
discount rate `α : ℝ`,
`E[e^{-α T} Y_T] - E[Y_0] = E[∫_{(0, T]} e^{-α s} (μY_s - α Y_s) ds]`. -/
theorem integral_exp_neg_mul_itoProcess_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y μY σY : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ W P Y μY σY) (α : ℝ) (T : ℝ≥0) {CY Cσ : ℝ}
    (hY_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |Y t ω| ≤ CY)
    (hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |σY t ω| ≤ Cσ) :
    (∫ ω, Real.exp (-α * (T : ℝ)) * Y T ω ∂P) - ∫ ω, Y 0 ω ∂P =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) T,
        Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω) ∂nnvolume) ∂P := by
  have hW := hY.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σT : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then σY t ω else 0
  let hσT_bi := brownianIntegrable_cutoff hY.locallyBrownianIntegrable_diff T hσ_bdd
  let M := hW.itoIntegral σT
  obtain ⟨hYT_int, hY0_int, hMT_int, hM_prod_int, hae_rhs⟩ :=
    discounted_ito_rhs_identity hY α T hY_bdd hσ_bdd
  have hM_swap : ∫ ω, (∫ s in Ioc 0 T,
      α * Real.exp (-α * (s : ℝ)) * M s ω ∂nnvolume) ∂P = 0 := by
    rw [MeasureTheory.integral_integral_swap (f := fun (ω : Ω) (s : ℝ≥0) ↦
      α * Real.exp (-α * (s : ℝ)) * M s ω) hM_prod_int.swap]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    rw [integral_const_mul, hW.integral_itoIntegral_eq_zero hY.ae_continuous_W hσT_bi s, mul_zero]
  have hM_int_r : Integrable (fun ω ↦ ∫ s in Ioc 0 T,
      α * Real.exp (-α * (s : ℝ)) * M s ω ∂nnvolume) P := hM_prod_int.integral_prod_right
  have h1 := integral_sub hYT_int hY0_int
  have h2 := integral_sub (hYT_int.sub hY0_int) hMT_int
  have h3 := integral_sub ((hYT_int.sub hY0_int).sub hMT_int) hM_int_r
  dsimp only [Pi.sub_apply] at h1 h2 h3
  rw [integral_congr_ae hae_rhs, h3, h2, h1,
    integral_const_mul (Real.exp (-α * (T : ℝ))) (fun ω ↦ M T ω),
    hW.integral_itoIntegral_eq_zero hY.ae_continuous_W hσT_bi T, mul_zero, sub_zero, hM_swap,
    sub_zero]

private lemma discounted_stoppedProcess_aux
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μX σX : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μX σX) (α : ℝ) (T : ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → X t ω ∈ U)
    {CF Cσ : ℝ}
    (hF_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → |F (X t ω)| ≤ CF)
    (hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → |deriv F (X t ω) * σX t ω| ≤ Cσ) :
    let υ : Ω → ℝ≥0 := fun ω ↦ (min (τ ω) (T : WithTop ℝ≥0)).untopD 0
    let L_F : ℝ≥0 → Ω → ℝ := fun s ω ↦
      deriv F (X s ω) * μX s ω + (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * (σX s ω) ^ 2 -
        α * F (X s ω)
    Integrable (fun ω ↦ Real.exp (-α * (υ ω : ℝ)) * F (X (υ ω) ω)) P ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) (υ ω),
        Real.exp (-α * (s : ℝ)) * L_F s ω ∂nnvolume) P ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * L_F s ω)
        (Set.Ioc 0 (υ ω)) nnvolume) ∧
      ((∫ ω, Real.exp (-α * (υ ω : ℝ)) * F (X (υ ω) ω) ∂P) - ∫ ω, F (X 0 ω) ∂P =
        ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) (υ ω),
          Real.exp (-α * (s : ℝ)) * L_F s ω ∂nnvolume) ∂P) := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)
  let υ : Ω → ℝ≥0 := fun ω ↦ (σ ω).untopD 0
  have hσ_st : IsStoppingTime ℱ σ := hτ.min (isStoppingTime_const ℱ T)
  have hσ_le : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0) := fun ω ↦ min_le_right _ _
  have hσ_eq : ∀ ω, σ ω = (υ ω : WithTop ℝ≥0) := fun ω ↦ by
    cases h : σ ω with
    | top => exact False.elim (WithTop.not_top_le_coe T (h ▸ hσ_le ω))
    | coe u => dsimp only [υ]; rw [h]; rfl
  have hυ_le : ∀ ω, υ ω ≤ T := fun ω ↦ WithTop.coe_le_coe.mp (hσ_eq ω ▸ hσ_le ω)
  let Y := MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) σ
  let μY : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then
    deriv F (X t ω) * μX t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σX t ω) ^ 2 else 0
  let σY : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then
    deriv F (X t ω) * σX t ω else 0
  have hstop : IsItoProcess ℱ W P Y μY σY :=
    hX.stoppedProcess_comp_contDiffOn hσ_st hU hF hF_meas hXU
  have hY_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |Y t ω| ≤ max CF 0 := by
    filter_upwards [hF_bdd] with ω hω t _
    by_cases hle : (t : WithTop ℝ≥0) ≤ σ ω
    · change |MeasureTheory.stoppedProcess (fun s ω' ↦ F (X s ω')) σ t ω| ≤ _
      rw [stoppedProcess_eq_of_le hle]; exact (hω t hle).trans (le_max_left _ _)
    · change |MeasureTheory.stoppedProcess (fun s ω' ↦ F (X s ω')) σ t ω| ≤ _
      rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
        show (σ ω).untopA = υ ω by rw [hσ_eq ω]; rfl]
      exact (hω (υ ω) ((hσ_eq ω).symm ▸ le_rfl)).trans (le_max_left _ _)
  have hσY_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |σY t ω| ≤ max Cσ 0 := by
    filter_upwards [hσ_bdd] with ω hω t _
    dsimp only [σY]; split_ifs with hle
    · exact (hω t hle).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hdyn := integral_exp_neg_mul_itoProcess_sub hstop α T hY_bdd hσY_bdd
  have hYT_eq : ∀ ω, Y T ω = F (X (υ ω) ω) := fun ω ↦ by
    dsimp [Y]; rw [stoppedProcess_eq_of_ge (hσ_le ω),
      show (σ ω).untopA = υ ω by rw [hσ_eq ω]; rfl]
  have hY0_eq : ∀ ω, Y 0 ω = F (X 0 ω) := fun ω ↦
    stoppedProcess_eq_of_le (u := fun t ω ↦ F (X t ω))
      (bot_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω)
  simp_rw [hYT_eq, hY0_eq] at hdyn
  let L_F (s : ℝ≥0) (ω : Ω) : ℝ :=
    deriv F (X s ω) * μX s ω + (1 / 2) * deriv (deriv F) (X s ω) * (σX s ω) ^ 2 - α * F (X s ω)
  let tail (ω : Ω) : ℝ := (Real.exp (-α * (T : ℝ)) - Real.exp (-α * (υ ω : ℝ))) * F (X (υ ω) ω)
  have hL_intOn : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * L_F s ω)
      (Ioc 0 (υ ω)) nnvolume := by
    filter_upwards [hstop.ae_integrableOn_drift, hstop.ae_continuous_X] with ω hμω hYcω
    have hint_all : IntegrableOn
        (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω)) (Ioc 0 T) nnvolume :=
      (integrableOn_exp_mul ((hμω T).sub ((integrableOn_Ioc_cont hYcω T).const_mul α))).congr
        (.of_forall fun _ ↦ rfl)
    refine (hint_all.mono_set (Ioc_subset_Ioc_right (hυ_le ω))).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioc
    have hsle : (s : WithTop ℝ≥0) ≤ σ ω := hσ_eq ω ▸ WithTop.coe_le_coe.mpr hs.2
    dsimp only [Y, μY, L_F]
    rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle]
  have hsplit_ae : (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T, Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω)
        ∂nnvolume) =ᵐ[P]
      fun ω ↦ (∫ s in Ioc (0 : ℝ≥0) (υ ω), Real.exp (-α * (s : ℝ)) * L_F s ω ∂nnvolume) +
        tail ω := by
    filter_upwards [hstop.ae_integrableOn_drift, hstop.ae_continuous_X] with ω hμω hYcω
    have hint_all : IntegrableOn
        (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω)) (Ioc 0 T) nnvolume :=
      (integrableOn_exp_mul ((hμω T).sub ((integrableOn_Ioc_cont hYcω T).const_mul α))).congr
        (.of_forall fun _ ↦ rfl)
    have hunion := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_all.mono_set (Ioc_subset_Ioc_right (hυ_le ω)))
      (hint_all.mono_set (Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ υ ω) le_rfl))
    rw [Ioc_union_Ioc_eq_Ioc zero_le (hυ_le ω)] at hunion
    have h1 : ∫ s in Ioc 0 (υ ω), Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω) ∂nnvolume =
        ∫ s in Ioc 0 (υ ω), Real.exp (-α * (s : ℝ)) * L_F s ω ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsle : (s : WithTop ℝ≥0) ≤ σ ω := hσ_eq ω ▸ WithTop.coe_le_coe.mpr hs.2
      dsimp only [Y, μY, L_F]
      rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle]
    have h2 : ∫ s in Ioc (υ ω) T, Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω) ∂nnvolume =
        tail ω := by
      have heq : EqOn (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω))
          (fun s : ℝ≥0 ↦ ((-α) * Real.exp (-α * (s : ℝ))) * F (X (υ ω) ω)) (Ioc (υ ω) T) := by
        intro s hs
        have hlt : σ ω < (s : WithTop ℝ≥0) := hσ_eq ω ▸ WithTop.coe_lt_coe.mpr hs.1
        have hYs : Y s ω = F (X (υ ω) ω) := by
          dsimp only [Y]; rw [stoppedProcess_eq_of_ge hlt.le,
            show (σ ω).untopA = υ ω by rw [hσ_eq ω]; rfl]
        have hμYs : μY s ω = 0 := by
          dsimp only [μY]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)
        dsimp only; rw [hYs, hμYs]; ring
      rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_mul_const,
        integral_Ioc_neg_mul_exp (hυ_le ω) α]
    rw [hunion, h1, h2]
  have hυ_meas : Measurable υ := measurable_of_Iic fun t ↦ by
    rw [show υ ⁻¹' Iic t = {ω | σ ω ≤ (t : WithTop ℝ≥0)} by
      ext ω; simp only [mem_preimage, mem_Iic, mem_ofPred_eq, hσ_eq ω, WithTop.coe_le_coe]]
    exact ℱ.le t _ (hσ_st t)
  have hYT_sm : StronglyMeasurable (fun ω ↦ F (X (υ ω) ω)) := by
    rw [show (fun ω ↦ F (X (υ ω) ω)) = Y T from funext fun ω ↦ (hYT_eq ω).symm]
    exact (hstop.isStronglyPredictable_X.stronglyAdapted T).mono (ℱ.le T)
  have htail_int : Integrable tail P := by
    refine (integrable_const ((Real.exp (-α * (T : ℝ)) +
        max 1 (Real.exp (-α * (T : ℝ)))) * max CF 0)).mono'
      ((((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        hυ_meas).const_sub (Real.exp (-α * (T : ℝ)))).aestronglyMeasurable.mul
        hYT_sm.aestronglyMeasurable) ?_
    filter_upwards [hF_bdd] with ω hω
    simp only [Real.norm_eq_abs, abs_mul, tail]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_pos (Real.exp_pos _)))
        ((abs_of_pos (Real.exp_pos _)).le.trans (exp_neg_mul_bound (hυ_le ω)))))
      ((hω (υ ω) (hσ_eq ω ▸ le_rfl)).trans (le_max_left _ _)) (abs_nonneg _)
      (add_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _)))
  have hLHS_int : Integrable (fun ω ↦ Real.exp (-α * (υ ω : ℝ)) * F (X (υ ω) ω)) P := by
    refine (integrable_const (max 1 (Real.exp (-α * (T : ℝ))) * max CF 0)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        hυ_meas).aestronglyMeasurable.mul hYT_sm.aestronglyMeasurable) ?_
    filter_upwards [hF_bdd] with ω hω
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (exp_neg_mul_bound (hυ_le ω))
      ((hω (υ ω) (hσ_eq ω ▸ le_rfl)).trans (le_max_left _ _)) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))
  obtain ⟨hYT_int, hY0_int, hMT_int, hM_prod_int, hae_rhs⟩ :=
    discounted_ito_rhs_identity hstop α T hY_bdd hσY_bdd
  have hRHS_int : Integrable
      (fun ω ↦ ∫ s in Ioc 0 T, Real.exp (-α * (s : ℝ)) * (μY s ω - α * Y s ω) ∂nnvolume) P :=
    (((hYT_int.sub hY0_int).sub hMT_int).sub hM_prod_int.integral_prod_right).congr hae_rhs.symm
  have hA_int : Integrable (fun ω ↦ ∫ s in Ioc 0 (υ ω), Real.exp (-α * (s : ℝ)) * L_F s ω
      ∂nnvolume) P :=
    (hRHS_int.sub htail_int).congr
      (hsplit_ae.mono fun ω hω ↦ show _ - tail ω = _ from by rw [hω]; ring)
  have hYexp_int : Integrable (fun ω ↦ Real.exp (-α * (T : ℝ)) * F (X (υ ω) ω)) P := by
    simpa only [hYT_eq] using hYT_int
  rw [integral_congr_ae hsplit_ae, integral_add hA_int htail_int] at hdyn
  have hsub_tail : (∫ ω, Real.exp (-α * (T : ℝ)) * F (X (υ ω) ω) ∂P) - ∫ ω, tail ω ∂P =
      ∫ ω, Real.exp (-α * (υ ω : ℝ)) * F (X (υ ω) ω) ∂P := by
    rw [← integral_sub hYexp_int htail_int]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp [tail]; ring)
  refine ⟨hLHS_int, hA_int, hL_intOn, ?_⟩
  linarith

/-- **Discounted Dynkin-type expectation identity for stopped `C²` transforms**: if `X` is a
continuous Brownian Itô process with drift `μX` and diffusion `σX`, `τ` is an `ℱ`-stopping time,
`F` is measurable and `C²` on an open set `U` containing `X_t` for `t ≤ min τ T` almost surely,
and `F(X_t)` and `F'(X_t) σX_t` are uniformly bounded for `t ≤ min τ T`, then
`E[e^{-α (τ ∧ T)} F(X_{τ ∧ T})] - E[F(X_0)] =`
`E[∫_{(0, τ ∧ T]} e^{-α s} (L_F(X_s) - α F(X_s)) ds]`. -/
theorem integral_exp_neg_mul_stoppedProcess_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μX σX : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μX σX) (α : ℝ) (T : ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → X t ω ∈ U)
    {CF Cσ : ℝ}
    (hF_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → |F (X t ω)| ≤ CF)
    (hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → |deriv F (X t ω) * σX t ω| ≤ Cσ) :
    (∫ ω, Real.exp (-α * (((min (τ ω) (T : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) *
        F (X ((min (τ ω) (T : WithTop ℝ≥0)).untopD 0) ω) ∂P) -
      ∫ ω, F (X 0 ω) ∂P =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) ((min (τ ω) (T : WithTop ℝ≥0)).untopD 0),
        Real.exp (-α * (s : ℝ)) *
          (deriv F (X s ω) * μX s ω +
            (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * (σX s ω) ^ 2 - α * F (X s ω)) ∂nnvolume)
        ∂P :=
  (discounted_stoppedProcess_aux hX α T hτ hU hF hF_meas hXU hF_bdd hσ_bdd).2.2.2

/-- **Discounted Dynkin expectation bound for stopped `C²` transforms**: under the hypotheses of
`integral_exp_neg_mul_stoppedProcess_eq`, if the generator integrand is bounded above by `K ≥ 0`
for `s ≤ min τ T`, then `e^{-α (τ ∧ T)} F(X_{τ ∧ T})` is integrable and
`E[e^{-α (τ ∧ T)} F(X_{τ ∧ T})] - E[F(X_0)] ≤ K * T * max 1 (e^{-α T})`. -/
theorem integral_exp_neg_mul_stoppedProcess_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μX σX : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μX σX) (α : ℝ) (T : ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → X t ω ∈ U)
    {CF Cσ : ℝ}
    (hF_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → |F (X t ω)| ≤ CF)
    (hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) → |deriv F (X t ω) * σX t ω| ≤ Cσ)
    {K : ℝ} (hK : 0 ≤ K)
    (hL_le : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ min (τ ω) (T : WithTop ℝ≥0) →
      deriv F (X s ω) * μX s ω + (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * (σX s ω) ^ 2 -
        α * F (X s ω) ≤ K) :
    Integrable (fun ω ↦ Real.exp (-α * (((min (τ ω) (T : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) *
        F (X ((min (τ ω) (T : WithTop ℝ≥0)).untopD 0) ω)) P ∧
      (∫ ω, Real.exp (-α * (((min (τ ω) (T : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) *
          F (X ((min (τ ω) (T : WithTop ℝ≥0)).untopD 0) ω) ∂P) -
        ∫ ω, F (X 0 ω) ∂P ≤ K * (T : ℝ) * max 1 (Real.exp (-α * (T : ℝ))) := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hLHS_int, hA_int, hL_intOn, heq⟩ :=
    discounted_stoppedProcess_aux hX α T hτ hU hF hF_meas hXU hF_bdd hσ_bdd
  refine ⟨hLHS_int, ?_⟩
  rw [heq]
  have hbd : ∀ᵐ ω ∂P, (∫ s in Ioc (0 : ℝ≥0) ((min (τ ω) (T : WithTop ℝ≥0)).untopD 0),
      Real.exp (-α * (s : ℝ)) *
        (deriv F (X s ω) * μX s ω + (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * (σX s ω) ^ 2 -
          α * F (X s ω)) ∂nnvolume) ≤
      K * (T : ℝ) * max 1 (Real.exp (-α * (T : ℝ))) := by
    filter_upwards [hL_intOn, hL_le] with ω hω_int hω_le
    let σ := min (τ ω) (T : WithTop ℝ≥0)
    let υ := σ.untopD 0
    have hσ_le : σ ≤ (T : WithTop ℝ≥0) := min_le_right _ _
    have hσ_eq : σ = (υ : WithTop ℝ≥0) := by
      cases h : σ with
      | top => exact False.elim (WithTop.not_top_le_coe T (h ▸ hσ_le))
      | coe u => dsimp only [υ]; rw [h]; rfl
    have hυ_le : υ ≤ T := WithTop.coe_le_coe.mp (hσ_eq ▸ hσ_le)
    have h_const_int : IntegrableOn (fun _ : ℝ≥0 ↦ max 1 (Real.exp (-α * (T : ℝ))) * K)
        (Ioc 0 υ) nnvolume := integrableOn_const (hs := by simp)
    have hmono := setIntegral_mono_on hω_int h_const_int measurableSet_Ioc fun s hs ↦ by
      have hs_le_σ : (s : WithTop ℝ≥0) ≤ σ := hσ_eq ▸ WithTop.coe_le_coe.mpr hs.2
      have h1 : Real.exp (-α * (s : ℝ)) *
          (deriv F (X s ω) * μX s ω + (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * (σX s ω) ^ 2 -
            α * F (X s ω)) ≤ Real.exp (-α * (s : ℝ)) * K :=
        mul_le_mul_of_nonneg_left (hω_le s hs_le_σ) (Real.exp_pos _).le
      exact h1.trans (mul_le_mul_of_nonneg_right (exp_neg_mul_bound (hs.2.trans hυ_le)) hK)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal] at hmono
    refine hmono.trans ?_
    have hnonneg : 0 ≤ max 1 (Real.exp (-α * (T : ℝ))) * K :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hK
    calc (υ : ℝ) * (max 1 (Real.exp (-α * (T : ℝ))) * K)
        ≤ (T : ℝ) * (max 1 (Real.exp (-α * (T : ℝ))) * K) :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hυ_le) hnonneg
      _ = K * (T : ℝ) * max 1 (Real.exp (-α * (T : ℝ))) := by ring
  exact (integral_mono_ae hA_int (integrable_const _) hbd).trans (by simp)

end DiscountedIto

/-! ### 2. Geometric Brownian Motion as an Itô Process -/

section GeometricBrownianIto

/-- **Geometric Brownian motion as a continuous Itô process**: for any `x μ₀ σ : ℝ` and any
strongly predictable a.s. continuous filtered Brownian motion `(ℱ, W, P)`,
`geometricBrownianMotion x μ₀ σ W` is an `IsItoProcess` with drift `μ₀ * S` and diffusion
`σ * S`. -/
theorem isItoProcess_geometricBrownianMotion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (x μ₀ σ : ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) :
    IsItoProcess ℱ W P (geometricBrownianMotion x μ₀ σ W)
      (fun t ω ↦ μ₀ * geometricBrownianMotion x μ₀ σ W t ω)
      (fun t ω ↦ σ * geometricBrownianMotion x μ₀ σ W t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := μ₀ - σ ^ 2 / 2
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ c * (t : ℝ) + σ * W t ω
  have hlin_ad : StronglyAdapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ)) := fun _ ↦
    stronglyMeasurable_const
  have hlin_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ)) :=
    hlin_ad.isStronglyPredictable_of_continuous fun _ ↦ continuous_const.mul NNReal.continuous_coe
  have hZ_ito : IsItoProcess ℱ W P Z (fun _ _ ↦ c) (fun _ _ ↦ σ) := by
    refine ⟨hW, hc, hlin_pred.add (hWp.const_mul σ), ?_, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_const (hs := by simp),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    · filter_upwards [hc] with ω hω
      exact (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hω)
    · filter_upwards [hW.eval_zero_ae_eq_zero, hW.localItoIntegral_const_indist hc
        (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ σ))] with ω h0 hloc t
      have hloc_t := hloc t
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal] at *
      dsimp only [Z] at hloc_t ⊢; rw [hloc_t, h0]; simp [c]; ring
  let F : ℝ → ℝ := fun z ↦ x * Real.exp z
  have hF_d1 : deriv F = F := funext fun z ↦ ((Real.hasDerivAt_exp z).const_mul x).deriv
  have hcomp := hZ_ito.comp_contDiff (contDiff_const.mul Real.contDiff_exp : ContDiff ℝ 2 F)
  have hX_eq : (fun t ω ↦ F (Z t ω)) = geometricBrownianMotion x μ₀ σ W := by
    ext t ω; rw [geometricBrownianMotion_def]
  have hμ_eq : (fun t ω ↦ deriv F (Z t ω) * c +
      (1 / 2) * deriv (deriv F) (Z t ω) * σ ^ 2) =
      fun t ω ↦ μ₀ * geometricBrownianMotion x μ₀ σ W t ω := by
    ext t ω; rw [hF_d1, hF_d1, show F (Z t ω) = geometricBrownianMotion x μ₀ σ W t ω by
      rw [geometricBrownianMotion_def]]
    dsimp [c]; ring
  have hσ_eq : (fun t ω ↦ deriv F (Z t ω) * σ) =
      fun t ω ↦ σ * geometricBrownianMotion x μ₀ σ W t ω := by
    ext t ω; rw [hF_d1, show F (Z t ω) = geometricBrownianMotion x μ₀ σ W t ω by
      rw [geometricBrownianMotion_def]]; ring
  rwa [hX_eq, hμ_eq, hσ_eq] at hcomp

/-- **Wiener-space witness**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, the
geometric Brownian motion `S_t = geometricBrownianMotion 1 0 1 gluedWienerProcess t` is an
`IsItoProcess` and satisfies the discounted stopped identity of
`integral_exp_neg_mul_stoppedProcess_eq` on the interval `[1/2, 2]` with `F = id` and `α = 1`. -/
theorem exists_discounted_ito_gbm_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧
      let S := geometricBrownianMotion 1 0 1 W
      IsItoProcess ℱ W P S (fun _ _ ↦ 0) (fun t ω ↦ S t ω) ∧
      let τ : Ω → WithTop ℝ≥0 := fun ω ↦
        min (Function.hittingAfter (S · ω) (Iic (1 / 2)) 0)
          (Function.hittingAfter (S · ω) (Ici 2) 0)
      (∫ ω, Real.exp (-(((min (τ ω) (1 : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) *
          S ((min (τ ω) (1 : WithTop ℝ≥0)).untopD 0) ω ∂P) - 1 =
        ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) ((min (τ ω) (1 : WithTop ℝ≥0)).untopD 0),
          Real.exp (-(s : ℝ)) * (-S s ω) ∂nnvolume) ∂P := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW := continuous_gluedWienerProcess
  have hpred : IsStronglyPredictable ℱ gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  have hS_ito := isItoProcess_geometricBrownianMotion 1 0 1 hW (.of_forall hcW) hpred
  have hS_ad : Adapted ℱ (geometricBrownianMotion 1 0 1 gluedWienerProcess) :=
    (hW.adapted.stronglyAdapted_geometricBrownianMotion 1 0 1).adapted
  have hS_cont : ∀ ω, Continuous (geometricBrownianMotion 1 0 1 gluedWienerProcess · ω) :=
    fun ω ↦ by
      simp_rw [geometricBrownianMotion_def]
      exact continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.mul NNReal.continuous_coe).add
          (continuous_const.mul (hcW ω)))))
  let S := geometricBrownianMotion 1 0 1 gluedWienerProcess
  let τ : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 := fun ω ↦
    min (Function.hittingAfter (S · ω) (Iic (1 / 2)) 0)
      (Function.hittingAfter (S · ω) (Ici 2) 0)
  have hτ : IsStoppingTime ℱ τ :=
    (hS_ad.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Iic 0).min
      (hS_ad.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Ici 0)
  have hXU : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) (1 : WithTop ℝ≥0) → S t ω ∈ Ioo (1 / 4 : ℝ) 3 := by
    filter_upwards with ω t ht
    have ht1 : (t : WithTop ℝ≥0) ≤ Function.hittingAfter (S · ω) (Iic (1 / 2)) 0 :=
      ht.trans ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : (t : WithTop ℝ≥0) ≤ Function.hittingAfter (S · ω) (Ici 2) 0 :=
      ht.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hS0 : S 0 ω = 1 := by
      simp [S, geometricBrownianMotion_def, gluedWienerProcess_zero]
    have hlo : 1 / 2 ≤ S t ω := by
      by_contra hlt
      let y : ℝ := (1 / 2 + S t ω) / 2
      have hyt : S t ω < y := by dsimp [y]; linarith
      have hyl : y < 1 / 2 := by dsimp [y]; linarith
      obtain ⟨u, hu, huy⟩ := intermediate_value_Icc' (f := fun r : ℝ≥0 ↦ S r ω)
        (zero_le : (0 : ℝ≥0) ≤ t) (hS_cont ω).continuousOn
        (by rw [hS0]; exact ⟨hyt.le, by linarith⟩)
      have hut : u < t := hu.2.lt_of_ne (fun h ↦ by subst h; dsimp only at huy; linarith)
      have hhit : Function.hittingAfter (S · ω) (Iic (1 / 2)) 0 < (t : WithTop ℝ≥0) :=
        (Function.hittingAfter_le_of_mem hu.1
          (show S u ω ≤ 1 / 2 by dsimp only at huy; linarith)).trans_lt
          (WithTop.coe_lt_coe.mpr hut)
      exact hhit.not_ge ht1
    have hhi : S t ω ≤ 2 := by
      by_contra hgt
      let y : ℝ := (2 + S t ω) / 2
      have hyl : 2 < y := by dsimp [y]; linarith
      have hyt : y < S t ω := by dsimp [y]; linarith
      obtain ⟨u, hu, huy⟩ := intermediate_value_Icc (f := fun r : ℝ≥0 ↦ S r ω)
        (zero_le : (0 : ℝ≥0) ≤ t) (hS_cont ω).continuousOn
        (by rw [hS0]; exact ⟨by linarith, hyt.le⟩)
      have hut : u < t := hu.2.lt_of_ne (fun h ↦ by subst h; dsimp only at huy; linarith)
      have hhit : Function.hittingAfter (S · ω) (Ici 2) 0 < (t : WithTop ℝ≥0) :=
        (Function.hittingAfter_le_of_mem hu.1
          (show 2 ≤ S u ω by dsimp only at huy; linarith)).trans_lt
          (WithTop.coe_lt_coe.mpr hut)
      exact hhit.not_ge ht2
    exact ⟨by linarith, by linarith⟩
  have hbdd : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) ((1 : ℝ≥0) : WithTop ℝ≥0) →
        |geometricBrownianMotion 1 0 1 gluedWienerProcess t ω| ≤ 3 :=
    hXU.mono fun ω hω t ht ↦ abs_le.mpr ⟨by linarith [(hω t ht).1], (hω t ht).2.le⟩
  have hσ_bdd : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ min (τ ω) ((1 : ℝ≥0) : WithTop ℝ≥0) →
        |deriv id (geometricBrownianMotion 1 0 1 gluedWienerProcess t ω) *
          (1 * geometricBrownianMotion 1 0 1 gluedWienerProcess t ω)| ≤ 3 := by
    have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun z ↦ (hasDerivAt_id z).deriv
    filter_upwards [hbdd] with ω hω t ht
    rw [hd1, one_mul, one_mul]
    exact hω t ht
  have hid := integral_exp_neg_mul_stoppedProcess_eq hS_ito 1 (1 : ℝ≥0) hτ isOpen_Ioo
    (contDiffOn_id : ContDiffOn ℝ 2 id (Ioo (1 / 4 : ℝ) 3)) measurable_id hXU
    (CF := 3) (by simpa only [id_eq] using hbdd) (Cσ := 3) hσ_bdd
  have hS0_int : ∫ ω, geometricBrownianMotion 1 0 1 gluedWienerProcess 0 ω
      ∂stdWienerInfinitePi = 1 := by
    have hpt : (fun ω ↦ geometricBrownianMotion 1 0 1 gluedWienerProcess 0 ω) =
        fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      simp [geometricBrownianMotion_def, gluedWienerProcess_zero]
    rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun z ↦ (hasDerivAt_id z).deriv
  have hid' : (∫ ω, Real.exp (-(((min (τ ω) ((1 : ℝ≥0) : WithTop ℝ≥0)).untopD 0 : ℝ≥0) : ℝ)) *
        S ((min (τ ω) ((1 : ℝ≥0) : WithTop ℝ≥0)).untopD 0) ω ∂stdWienerInfinitePi) - 1 =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0)
          ((min (τ ω) ((1 : ℝ≥0) : WithTop ℝ≥0)).untopD 0),
        Real.exp (-(s : ℝ)) * (-S s ω) ∂nnvolume) ∂stdWienerInfinitePi := by
    dsimp only [S]
    simp only [id_eq, hd1, deriv_const', mul_zero, zero_mul, zero_add, zero_sub, one_mul,
      neg_one_mul, hS0_int] at hid
    exact hid
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hW, ?_, hid'⟩
  simpa only [zero_mul, one_mul] using hS_ito

end GeometricBrownianIto

end ProbabilityTheory

end
end
