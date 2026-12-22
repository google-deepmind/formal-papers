module

public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import PaperLib.Probability.FiltrationEnlargement.Basic
public import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoMoments
import PaperLib.Probability.StochasticCalculus.NaturalExpDensity
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.HittingTime

/-!
# Stable Martingale Central Limit Theorem for Continuous Brownian Local Martingales

This module develops the $\mathcal{F}^W_T$-stable central limit theorem for continuous univariate
Brownian local martingales (Jacod–Shiryaev / Revuz–Yor) under pure standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building on
`PaperLib.Probability.StochasticCalculus.NaturalExpDensity`.

## Main declarations

* `ProbabilityTheory.tendstoStablyKernel_localItoIntegral_of_quadVar_covariation_tendsto`,
  `ProbabilityTheory.tendstoStablyKernel_itoIntegral_of_quadVar_covariation_tendsto`

## References

* David Nualart, Bhargobjyoti Saikia, *Error Distribution Of The Euler Approximation Scheme For
  Stochastic Volterra Integral Equations*, arXiv:2203.02460 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Hitting-time localization and finite-sum Itô integral helpers -/

section LocalizationHelpers

private lemma isFilteredIndepPreBrownian_unit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ W) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨this, fun _ ↦ hW.toIsPreBrownianReal, fun _ ↦ hW.adapted, fun s t hst ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [iIndepFun_iff]
    intro s₀ f _
    rcases s₀.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hs₀ : s₀ = {()} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y _ ↦ Subsingleton.elim y x⟩
      subst hs₀
      rw [Finset.set_biInter_singleton, Finset.prod_singleton]
  · refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    rw [show (fun ω (_ : Unit) ↦ W t ω - W s ω) = (fun r (_ : Unit) ↦ r) ∘ (W t - W s) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_id).comap_le

private lemma exists_isStoppingTime_itoQuadVar_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) {R : ℝ} (hR : 0 < R) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P,
        itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then H t ω' else 0) T ω ≤ R) ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P, itoQuadVar H T ω < R → (T : WithTop ℝ≥0) < τ ω) ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P,
        itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then H t ω' else 0) T ω =
          min (itoQuadVar H T ω) R) := by
  classical
  let E : ℝ≥0 → Ω → ℝ≥0∞ := nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H)
  have hcont_b (ω : Ω) :
      Continuous (fun t ↦ (ENNReal.orderIsoUnitIntervalBirational (E t ω) : ℝ)) :=
    (continuous_subtypeVal.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous
      ).comp (nnvolume.continuous_accumulatedEnergy_finiteEnergyCutoff H ω)
  let R_enn : ℝ≥0∞ := ENNReal.ofReal R
  let birat : ℝ≥0 → Ω → ℝ := fun t ω ↦ ENNReal.orderIsoUnitIntervalBirational (E t ω)
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦
    Function.hittingAfter (birat · ω)
      (Set.Ici (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ)) 0
  have hτ_stop : IsStoppingTime ℱ τ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed
      (fun t ↦ (continuous_subtypeVal.comp
        ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous).measurable.comp
        (((hH.isStronglyPredictable.finiteEnergyCutoff nnvolume).isStronglyProgressive
          |>.isStronglyPredictable_accumulatedEnergy nnvolume).stronglyAdapted.adapted t))
      hcont_b isClosed_Ici 0
  have hle_at_hit {ω : Ω} {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ τ ω) : E u ω ≤ R_enn := by
    have h0 : birat 0 ω ≤ (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) := by
      rw [Subtype.coe_le_coe, OrderIso.le_iff_le]
      simp [E]
    have hlim := (hcont_b ω).le_of_le_hittingAfter_Ici (ι := ℝ≥0) bot_le h0 hu
    rwa [Subtype.coe_le_coe, OrderIso.le_iff_le] at hlim
  have hE_eq_Q (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ u ≤ T,
      E u ω = ENNReal.ofReal (itoQuadVar H u ω) := by
    filter_upwards [hH.ae_integrableOn_sq] with ω hsq u huT
    have hfinT : nnvolume.accumulatedEnergy H T ω < ∞ := by
      rw [Measure.accumulatedEnergy_def]; dsimp only
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, NNReal.bot_eq_zero]
      simpa only [← eNorm_pow] using hasFiniteIntegral_iff_eNorm.mp (hsq T).2
    dsimp only [E]
    rw [Measure.accumulatedEnergy_def]; dsimp only
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, NNReal.bot_eq_zero, itoQuadVar_apply,
      ofReal_integral_eq_lintegral_ofReal (hsq u) (.of_forall fun _ ↦ sq_nonneg _)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hfeq : nnvolume.finiteEnergyCutoff H s ω = H s ω :=
        nnvolume.finiteEnergyCutoff_eqOn hfinT (hs.2.trans huT)
      rw [hfeq, ← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]
  have hstop_ind := stoppedProcess_multiItoQuadVar_indist (fun _ : Unit ↦ hH) τ
  have hle_min : ∀ T : ℝ≥0, ∀ᵐ ω ∂P,
      itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then H t ω' else 0) T ω =
        min (itoQuadVar H T ω) R := by
    intro T
    filter_upwards [hE_eq_Q T, hstop_ind.ae_eq_eval T, hH.ae_integrableOn_sq]
      with ω hEQ hstopQ hsq
    have hstop' : stoppedProcess (itoQuadVar H) τ T ω =
        itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then H t ω' else 0) T ω := by
      simpa [stoppedProcess, multiItoQuadVar_apply] using hstopQ
    rw [← hstop']
    by_cases hT : (T : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hT]
      have hQT : itoQuadVar H T ω ≤ R :=
        (ENNReal.ofReal_le_ofReal_iff hR.le).mp ((hEQ T le_rfl).symm.trans_le (hle_at_hit hT))
      exact (min_eq_left hQT).symm
    · have hlt := lt_of_not_ge hT
      obtain ⟨u, hu_eq, _, hu_mem⟩ :=
        isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
          (hcont_b ω).isRightContinuous hlt.ne_top
      have hu_eq' : τ ω = u := hu_eq
      have huT : u ≤ T := WithTop.coe_le_coe.mp (hu_eq' ▸ hlt.le)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hu_eq']; rfl]
      change (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) ≤ birat u ω at hu_mem
      rw [Subtype.coe_le_coe, OrderIso.le_iff_le] at hu_mem
      have hEu_eq : E u ω = R_enn := le_antisymm (hle_at_hit hu_eq'.symm.le) hu_mem
      have hQu : itoQuadVar H u ω = R := by
        have heq := (hEQ u huT).symm.trans hEu_eq
        exact (ENNReal.ofReal_eq_ofReal_iff (itoQuadVar_nonneg H u ω) hR.le).mp heq
      have hQT_ge : R ≤ itoQuadVar H T ω := by
        rw [← hQu, itoQuadVar_apply, itoQuadVar_apply]
        exact setIntegral_mono_set (hsq T) (.of_forall fun _ ↦ sq_nonneg _)
          (.of_forall fun _ hs ↦ Set.Ioc_subset_Ioc_right huT hs)
      rw [hQu]; exact (min_eq_right hQT_ge).symm
  refine ⟨τ, hτ_stop, fun T ↦ (hle_min T).mono fun _ hω ↦ hω ▸ min_le_right _ _,
    fun T ↦ ?_, hle_min⟩
  filter_upwards [hE_eq_Q T] with ω hEQ hltR
  by_contra hge
  obtain ⟨u, hu_mem, hb_ge⟩ :=
    (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
      (hcont_b ω).isRightContinuous).mp (le_of_not_gt hge)
  change (ENNReal.orderIsoUnitIntervalBirational R_enn : ℝ) ≤ birat u ω at hb_ge
  rw [Subtype.coe_le_coe, OrderIso.le_iff_le] at hb_ge
  exact ((hb_ge.trans (nnvolume.monotone_accumulatedEnergy _ ω hu_mem.2)).trans_eq
    (hEQ T le_rfl)).not_gt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hltR)

private lemma brownianIntegrable_finset_sum {ι' Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι')
    (H : ι' → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (brownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        ⟨stronglyMeasurable_const, MemLp.zero⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma locallyBrownianIntegrable_finset_sum {ι' Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι') (H : ι' → ℝ≥0 → Ω → ℝ)
    (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma itoIntegral_finset_sum_indist {ι' Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ι') (H : ι' → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    hW.itoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.itoIntegral (H i) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_def] using hW.itoIntegral_zero_indist hc
  | insert a s ha ih =>
    have ha_bi := hH a (Finset.mem_insert_self a s)
    have hs_bi := brownianIntegrable_finset_sum s H fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hadd := hW.itoIntegral_add_indist hc ha_bi hs_bi
    filter_upwards [hadd, ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω haddω hihω t
    simp only [Finset.sum_insert ha]
    exact (haddω t).trans (by dsimp only [Pi.add_apply]; rw [hihω t])

private lemma localItoIntegral_finset_sum_indist {ι' Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ι') (H : ι' → ℝ≥0 → Ω → ℝ)
    (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.localItoIntegral (H i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_def] using hW.localItoIntegral_zero_indist hc
  | insert a s ha ih =>
    have ha_loc := hH a (Finset.mem_insert_self a s)
    have hs_loc :=
      locallyBrownianIntegrable_finset_sum s H fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hadd := hW.localItoIntegral_add_indist hc ha_loc hs_loc
    filter_upwards [hadd, ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω haddω hihω t
    simp only [Finset.sum_insert ha]
    exact (haddω t).trans (by dsimp only [Pi.add_apply]; rw [hihω t])

private lemma brownianIntegrable_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    {k : ℕ} (η : Fin k → ℝ) (t : Fin k → ℝ≥0) :
    BrownianIntegrable ℱ P
      (fun s (_ : Ω) ↦ ∑ j : Fin k, η j * (if s ≤ t j then 1 else 0)) := by
  refine brownianIntegrable_finset_sum Finset.univ _ fun j _ ↦ ?_
  have h1_bi : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  exact (h1_bi.ite_le_const (t j)).const_mul (η j)

private lemma itoIntegral_step_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {k : ℕ} (η : Fin k → ℝ) (t : Fin k → ℝ≥0) :
    hW.itoIntegral (fun s (_ : Ω) ↦ ∑ j : Fin k, η j * (if s ≤ t j then 1 else 0)) ≡ᵐ[P]
      fun u ω ↦ ∑ j : Fin k, η j * W (min u (t j)) ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1_bi : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hsum := itoIntegral_finset_sum_indist hW hc Finset.univ
    (fun j s (_ : Ω) ↦ η j * (if s ≤ t j then 1 else 0))
    fun j _ ↦ (h1_bi.ite_le_const (t j)).const_mul (η j)
  have hterm (j : Fin k) :
      hW.itoIntegral (fun s (_ : Ω) ↦ η j * (if s ≤ t j then 1 else 0)) ≡ᵐ[P]
        fun u ω ↦ η j * W (min u (t j)) ω := by
    have hind : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t j then (1 : ℝ) else 0) ≡ᵐ[P]
        fun u ω ↦ W (min u (t j)) ω := by
      have hA := hW.itoIntegral_indicator_Iic_indist hc h1_bi (t j)
      have hB := hW.itoIntegral_const_indist hc (ξ := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
        (memLp_const 1)
      filter_upwards [hA, hB, hW.eval_zero_ae_eq_zero] with ω hAω hBω h0 u
      rw [hAω u, hBω (min u (t j)), h0, sub_zero, one_mul]
    refine (hW.itoIntegral_const_mul_indist hc (h1_bi.ite_le_const (t j)) (η j)).trans ?_
    exact hind.mono fun ω hω u ↦ by dsimp only; rw [hω u]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hsumω htω u
  exact (hsumω u).trans (Finset.sum_congr rfl fun j _ ↦ htω j u)

private lemma itoCovariation_finset_sum_left {ι' Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι') (H : ι' → ℝ≥0 → Ω → ℝ)
    (K : ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i))
    (hK : LocallyBrownianIntegrable ℱ P K) :
    itoCovariation (fun t ω ↦ ∑ i ∈ s, H i t ω) K ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, itoCovariation (H i) K t ω := by
  classical
  have hprod : ∀ᵐ ω ∂P, ∀ i ∈ s, ∀ t : ℝ≥0,
      IntegrableOn (fun u ↦ H i u ω * K u ω) (Set.Ioc 0 t) nnvolume := by
    have hall : ∀ᵐ ω ∂P, ∀ i : s, ∀ t : ℝ≥0,
        IntegrableOn (fun u ↦ H i.val u ω * K u ω) (Set.Ioc 0 t) nnvolume :=
      ae_all_iff.mpr fun i ↦ (hH i.val i.property).ae_integrableOn_mul hK
    exact hall.mono fun ω hω i hi t ↦ hω ⟨i, hi⟩ t
  refine hprod.mono fun ω hω t ↦ ?_
  simp only [itoCovariation_apply, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ hω i hi t

private lemma itoCovariation_finset_sum_right {ι' Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι') (H : ℝ≥0 → Ω → ℝ)
    (K : ι' → ℝ≥0 → Ω → ℝ) (hH : LocallyBrownianIntegrable ℱ P H)
    (hK : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (K i)) :
    itoCovariation H (fun t ω ↦ ∑ i ∈ s, K i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, itoCovariation H (K i) t ω := by
  filter_upwards [itoCovariation_finset_sum_left s K H hK hH] with ω hω t
  simpa only [itoCovariation_comm] using hω t

end LocalizationHelpers

/-! ### 2. Univariate stable martingale CLT for Brownian local integrals -/

section UnivariateStableCLT

private lemma sq_setIntegral_abs_le_length_mul_integral_sq {f : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (hab : a ≤ b) (hf2 : IntegrableOn (fun s ↦ (f s) ^ 2) (Set.Ioc a b) nnvolume)
    (hf1 : IntegrableOn f (Set.Ioc a b) nnvolume) :
    (∫ s in Set.Ioc a b, |f s| ∂nnvolume) ^ 2 ≤
      ((b : ℝ) - a) * ∫ s in Set.Ioc a b, (f s) ^ 2 ∂nnvolume := by
  by_cases hlen : a = b
  · subst hlen; simp
  have hlt : a < b := lt_of_le_of_ne hab hlen
  let L : ℝ := (b : ℝ) - a
  have hL_pos : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
  let I₁ : ℝ := ∫ s in Set.Ioc a b, |f s| ∂nnvolume
  let I₂ : ℝ := ∫ s in Set.Ioc a b, (f s) ^ 2 ∂nnvolume
  have hmeas_lt : nnvolume (Set.Ioc a b) < ∞ := by
    rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
  have hmreal : nnvolume.real (Set.Ioc a b) = L := by
    rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]
  have hf1_abs : IntegrableOn (fun s ↦ |f s|) (Set.Ioc a b) nnvolume := hf1.abs
  have hint_c : IntegrableOn (fun _ : ℝ≥0 ↦ I₁ ^ 2) (Set.Ioc a b) nnvolume :=
    integrableOn_const hmeas_lt.ne
  have hint_m : IntegrableOn (fun s ↦ -(2 * I₁ * L * |f s|)) (Set.Ioc a b) nnvolume :=
    (hf1_abs.const_mul (2 * I₁ * L)).neg
  have hint_r : IntegrableOn (fun s ↦ L ^ 2 * (f s) ^ 2) (Set.Ioc a b) nnvolume :=
    hf2.const_mul (L ^ 2)
  have hint_cm : IntegrableOn (fun s ↦ I₁ ^ 2 + -(2 * I₁ * L * |f s|)) (Set.Ioc a b) nnvolume :=
    hint_c.add hint_m
  have hpoly_nn : 0 ≤ ∫ s in Set.Ioc a b,
      (I₁ ^ 2 + -(2 * I₁ * L * |f s|) + L ^ 2 * (f s) ^ 2) ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by
      have hsq : 0 ≤ (I₁ - L * |f s|) ^ 2 := sq_nonneg _
      have hexp : (I₁ - L * |f s|) ^ 2 = I₁ ^ 2 + -(2 * I₁ * L * |f s|) + L ^ 2 * (f s) ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs]; ring
      linarith
  rw [integral_add hint_cm hint_r, integral_add hint_c hint_m,
    setIntegral_const, smul_eq_mul, hmreal, integral_neg, integral_const_mul,
    integral_const_mul] at hpoly_nn
  change 0 ≤ L * I₁ ^ 2 + -(2 * I₁ * L * I₁) + L ^ 2 * I₂ at hpoly_nn
  have hfac : L * I₁ ^ 2 + -(2 * I₁ * L * I₁) + L ^ 2 * I₂ = L * (L * I₂ - I₁ ^ 2) := by ring
  rw [hfac] at hpoly_nn
  have hsub_nn : 0 ≤ L * I₂ - I₁ ^ 2 :=
    (mul_nonneg_iff_of_pos_left hL_pos).mp hpoly_nn
  exact sub_nonneg.mp hsub_nn

private lemma abs_itoCovariation_one_le_grid_add_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0} (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ ω ∂P, ∀ s ≤ T,
      |itoCovariation H 1 s ω| ≤
        (∑ m : Fin (N + 1), |itoCovariation H 1 (((m : ℝ≥0) / (N : ℝ≥0)) * T) ω|) +
          Real.sqrt (((T : ℝ) / N) * itoQuadVar H T ω) := by
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
      stronglyMeasurable_const
  filter_upwards [hH.ae_integrableOn_sq, hH.ae_integrableOn_mul h1_loc] with ω hsq hmul s hsT
  let u (m : ℕ) : ℝ≥0 := ((m : ℝ≥0) / (N : ℝ≥0)) * T
  let m₀ : ℕ := min (Nat.floor (((s : ℝ) / T) * N)) N
  have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu_le : u m₀ ≤ s := by
    have hm_le_real : (m₀ : ℝ) ≤ ((s : ℝ) / T) * N :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (by positivity : 0 ≤ ((s : ℝ) / T) * N))
    rw [← NNReal.coe_le_coe]; dsimp only [u]
    push_cast
    calc ((m₀ : ℝ) / N) * T ≤ (((s : ℝ) / T) * N / N) * T :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_le_real hNpos.le) hTpos.le
      _ = s := by field_simp [hTpos.ne', hNpos.ne']
  have hs_diff_le : (s : ℝ) - u m₀ ≤ (T : ℝ) / N := by
    by_cases hfl : N ≤ Nat.floor (((s : ℝ) / T) * N)
    · have hmN : m₀ = N := min_eq_right hfl
      have hge_real : (N : ℝ) ≤ ((s : ℝ) / T) * N :=
        (Nat.cast_le.mpr hfl).trans (Nat.floor_le (by positivity))
      have hTs : (T : ℝ) ≤ s := by
        have hmul_N : (1 : ℝ) * N ≤ ((s : ℝ) / T) * N := by linarith
        have h1_le : (1 : ℝ) ≤ (s : ℝ) / T := (mul_le_mul_iff_left₀ hNpos).mp hmul_N
        have := (le_div_iff₀ hTpos).mp h1_le
        linarith
      have hsT_eq : (s : ℝ) = T := le_antisymm (NNReal.coe_le_coe.mpr hsT) hTs
      have huN : (u m₀ : ℝ) = T := by
        dsimp only [u]; rw [hmN]; push_cast; field_simp [hNpos.ne']
      rw [hsT_eq, huN, sub_self]; positivity
    · have hm_lt : Nat.floor (((s : ℝ) / T) * N) < N := lt_of_not_ge hfl
      have hm_eq : m₀ = Nat.floor (((s : ℝ) / T) * N) := min_eq_left hm_lt.le
      have hfl_lt := Nat.lt_floor_add_one (((s : ℝ) / T) * N)
      rw [← hm_eq] at hfl_lt
      dsimp only [u]; push_cast
      have h1 : (s : ℝ) < ((m₀ : ℝ) + 1) * T / N := by
        have hdiv : (s : ℝ) * N < ((m₀ : ℝ) + 1) * T := by
          have := (div_lt_iff₀ hTpos).mp (by simpa only [div_mul_eq_mul_div] using hfl_lt)
          linarith
        exact (lt_div_iff₀ hNpos).mpr hdiv
      have h2 : ((m₀ : ℝ) + 1) * T / N = ((m₀ : ℝ) / N) * T + (T : ℝ) / N := by ring
      linarith
  have hsplit : itoCovariation H 1 s ω =
      itoCovariation H 1 (u m₀) ω + ∫ r in Set.Ioc (u m₀) s, H r ω ∂nnvolume := by
    simp only [itoCovariation_apply, Pi.one_apply, mul_one]
    have hdisj : Disjoint (Set.Ioc 0 (u m₀)) (Set.Ioc (u m₀) s) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hunion : Set.Ioc 0 (u m₀) ∪ Set.Ioc (u m₀) s = Set.Ioc 0 s :=
      Set.Ioc_union_Ioc_eq_Ioc bot_le hu_le
    have hmul_u : IntegrableOn (fun r ↦ H r ω) (Set.Ioc 0 (u m₀)) nnvolume := by
      simpa only [Pi.one_apply, mul_one] using hmul (u m₀)
    have hmul_s : IntegrableOn (fun r ↦ H r ω) (Set.Ioc (u m₀) s) nnvolume := by
      have hs0 : IntegrableOn (fun r ↦ H r ω) (Set.Ioc 0 s) nnvolume := by
        simpa only [Pi.one_apply, mul_one] using hmul s
      exact hs0.mono_set (Set.Ioc_subset_Ioc_left bot_le)
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hmul_u hmul_s]
  have htail_sq : (∫ r in Set.Ioc (u m₀) s, |H r ω| ∂nnvolume) ^ 2 ≤
      ((T : ℝ) / N) * itoQuadVar H T ω := by
    have hmul_T : IntegrableOn (fun r ↦ H r ω) (Set.Ioc 0 T) nnvolume := by
      simpa only [Pi.one_apply, mul_one] using hmul T
    have h1 := sq_setIntegral_abs_le_length_mul_integral_sq hu_le
      ((hsq T).mono_set (Set.Ioc_subset_Ioc bot_le hsT))
      (hmul_T.mono_set (Set.Ioc_subset_Ioc bot_le hsT))
    have h2 : ∫ r in Set.Ioc (u m₀) s, (H r ω) ^ 2 ∂nnvolume ≤ itoQuadVar H T ω := by
      rw [itoQuadVar_apply]
      exact setIntegral_mono_set (hsq T) (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall fun _ hr ↦ Set.Ioc_subset_Ioc bot_le hsT hr)
    exact h1.trans (mul_le_mul hs_diff_le h2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  have htail_abs : |∫ r in Set.Ioc (u m₀) s, H r ω ∂nnvolume| ≤
      Real.sqrt (((T : ℝ) / N) * itoQuadVar H T ω) := by
    have htri : |∫ r in Set.Ioc (u m₀) s, H r ω ∂nnvolume| ≤
        ∫ r in Set.Ioc (u m₀) s, |H r ω| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun r ↦ H r ω)
          (μ := nnvolume.restrict (Set.Ioc (u m₀) s))
    exact htri.trans (Real.le_sqrt_of_sq_le htail_sq)
  have hm₀_fin : m₀ < N + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  have hgrid : |itoCovariation H 1 (u m₀) ω| ≤
      ∑ m : Fin (N + 1), |itoCovariation H 1 (((m : ℝ≥0) / (N : ℝ≥0)) * T) ω| := by
    simpa only [Fin.val_cast] using Finset.single_le_sum (f := fun m : Fin (N + 1) ↦
      |itoCovariation H 1 (((m : ℝ≥0) / (N : ℝ≥0)) * T) ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨m₀, hm₀_fin⟩)
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hgrid htail_abs)

private lemma itoCovariation_ite_le_eq_itoCovariation_min {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ∃ s ≤ t, itoCovariation (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ τ ω' then H r ω' else 0) 1 t ω =
      itoCovariation H 1 s ω := by
  cases hτ : τ ω with
  | top =>
    refine ⟨t, le_rfl, ?_⟩
    simp only [itoCovariation_apply, Pi.one_apply, mul_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by rw [hτ, ite_eq_left le_top]
  | coe v =>
    refine ⟨min t v, min_le_left _ _, ?_⟩
    simp only [itoCovariation_apply, Pi.one_apply, mul_one]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext r
    by_cases hr : r ∈ Set.Ioc 0 t
    · by_cases hrv : r ≤ v
      · have hmem : r ∈ Set.Ioc 0 (min t v) := ⟨hr.1, le_min hr.2 hrv⟩
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem hmem, hτ,
          ite_eq_left (WithTop.coe_le_coe.mpr hrv)]
      · have hnmem : r ∉ Set.Ioc 0 (min t v) := fun hm ↦ hrv (hm.2.trans (min_le_right _ _))
        have hnot : ¬ ((r : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0)) :=
          mt WithTop.coe_le_coe.mp hrv
        rw [Set.indicator_of_mem hr, Set.indicator_of_notMem hnmem, hτ,
          ite_eq_right hnot]
    · have hnmem : r ∉ Set.Ioc 0 (min t v) :=
        fun hm ↦ hr ⟨hm.1, hm.2.trans (min_le_left _ _)⟩
      rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hnmem]

private lemma tendstoInMeasure_itoCovariation_step_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {H : ℕ → ℝ≥0 → Ω → ℝ} (hH : ∀ n, LocallyBrownianIntegrable ℱ P (H n))
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : ∀ n, IsStoppingTime ℱ (τ n))
    (T : ℝ≥0) {V : Ω → ℝ} (hV_m : Measurable V)
    (hQ : TendstoInMeasure P (fun n ↦ itoQuadVar (H n) T) atTop V)
    (hcov : ∀ t ≤ T, TendstoInMeasure P (fun n ↦ itoCovariation (H n) 1 t) atTop 0)
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : ∀ j, t j ≤ T) (η : Fin k → ℝ) :
    TendstoInMeasure P
      (fun n ω ↦ itoCovariation
        (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ τ n ω' then H n r ω' else 0)
        (fun s _ ↦ ∑ j : Fin k, η j * (if s ≤ t j then 1 else 0)) T ω)
      atTop 0 := by
  let Hτ (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    if (r : WithTop ℝ≥0) ≤ τ n ω then H n r ω else 0
  let S_step (s : ℝ≥0) (_ : Ω) : ℝ := ∑ j : Fin k, η j * (if s ≤ t j then 1 else 0)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hT0 : T = 0
  · subst hT0
    refine Eventually.of_forall fun n ↦ ?_
    have hempty : {ω : Ω | δ ≤ ‖itoCovariation (Hτ n) S_step 0 ω - (0 : Ω → ℝ) ω‖} = ∅ := by
      ext ω; simp [hδ.not_ge]
    rw [hempty, measureReal_empty, dist_zero_left, norm_zero]; exact hε
  have hTpos : 0 < T := pos_iff_ne_zero.mpr hT0
  let Mη : ℝ := (∑ j : Fin k, |η j|) + 1
  have hMη_pos : 0 < Mη := by positivity
  let δ₁ : ℝ := δ / Mη
  have hδ₁_pos : 0 < δ₁ := div_pos hδ hMη_pos
  have hV_tail : Tendsto (fun m : ℕ ↦ P.real {ω | (m : ℝ) ≤ V ω}) atTop (𝓝 0) := by
    have heq : Tendsto (fun m : ℕ ↦ P {ω | (m : ℝ) ≤ V ω}) atTop
        (𝓝 (P (⋂ m : ℕ, {ω | (m : ℝ) ≤ V ω}))) :=
      tendsto_measure_iInter_atTop
        (fun m ↦ (measurableSet_le measurable_const hV_m).nullMeasurableSet)
        (fun m₁ m₂ hm _ (h : (m₂ : ℝ) ≤ V _) ↦ (Nat.cast_le.mpr hm).trans h) ⟨0, measure_ne_top P _⟩
    have hinter : (⋂ m : ℕ, {ω | (m : ℝ) ≤ V ω}) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      exact exists_nat_gt (V ω)
    rw [hinter, measure_empty] at heq
    simpa only [ENNReal.toReal_zero, Measure.real_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heq
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_nhds.mp hV_tail (ε / 3) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hM₀
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (T : ℝ) * ((M₀ : ℝ) + 1) / (δ₁ ^ 2) + 1)
  have hNpos_nat : 0 < N := by
    have hN1 : (1 : ℝ) < (N : ℝ) := by
      linarith [hN, show 0 ≤ 4 * (T : ℝ) * ((M₀ : ℝ) + 1) / (δ₁ ^ 2) by positivity]
    exact Nat.cast_pos.mp (lt_trans zero_lt_one hN1)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
  have hsqrt_lt : Real.sqrt (((T : ℝ) / N) * ((M₀ : ℝ) + 1)) < δ₁ / 2 := by
    have hlt_sq : ((T : ℝ) / N) * ((M₀ : ℝ) + 1) < (δ₁ / 2) ^ 2 := by
      have hN_gt : 4 * (T : ℝ) * ((M₀ : ℝ) + 1) / δ₁ ^ 2 < N := by linarith
      rw [div_mul_eq_mul_div, div_pow, div_lt_div_iff₀ hNpos (by positivity)]
      have := (div_lt_iff₀ (sq_pos_of_pos hδ₁_pos)).mp hN_gt
      calc (T : ℝ) * ((M₀ : ℝ) + 1) * 2 ^ 2 = 4 * (T : ℝ) * ((M₀ : ℝ) + 1) := by ring
        _ < (N : ℝ) * δ₁ ^ 2 := this
        _ = δ₁ ^ 2 * (N : ℝ) := by ring
    rw [Real.sqrt_lt' (by positivity)]; exact hlt_sq
  let u (m : Fin (N + 1)) : ℝ≥0 := (((m : ℕ) : ℝ≥0) / (N : ℝ≥0)) * T
  have hu_le (m : Fin (N + 1)) : u m ≤ T := by
    dsimp only [u]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (Nat.cast_pos.mpr hNpos_nat)]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ m.isLt)
  have hQ_tend := (tendstoInMeasure_iff_measureReal_norm.mp hQ) 1 zero_lt_one
  have hgrid_tend (m : Fin (N + 1)) :
      Tendsto (fun n ↦ P.real {ω | δ₁ / (2 * ((N : ℝ) + 1)) ≤ |itoCovariation (H n) 1 (u m) ω|})
        atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp (hcov (u m) (hu_le m)))
        (δ₁ / (2 * ((N : ℝ) + 1))) (by positivity)
  have hQ_ev : ∀ᶠ n in atTop, P.real {ω | 1 ≤ ‖itoQuadVar (H n) T ω - V ω‖} < ε / 3 := by
    have ht := Metric.tendsto_nhds.mp hQ_tend (ε / 3) (by positivity)
    exact ht.mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  have hgrid_ev : ∀ᶠ n in atTop, ∀ m : Fin (N + 1),
      P.real {ω | δ₁ / (2 * ((N : ℝ) + 1)) ≤ |itoCovariation (H n) 1 (u m) ω|} <
        ε / (3 * ((N : ℝ) + 1)) := by
    rw [eventually_all]
    intro m
    have ht := Metric.tendsto_nhds.mp (hgrid_tend m) (ε / (3 * ((N : ℝ) + 1))) (by positivity)
    exact ht.mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
      stronglyMeasurable_const
  filter_upwards [hQ_ev, hgrid_ev] with n hQn hgn
  have hτ_loc : LocallyBrownianIntegrable ℱ P (Hτ n) := (hH n).ite_le (hτ n)
  have hloc_j (j : Fin k) : LocallyBrownianIntegrable ℱ P
      (fun s (_ : Ω) ↦ η j * (if s ≤ t j then (1 : ℝ) else 0)) :=
    (((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
      |>.ite_le_const (t j)).const_mul (η j)).locallyBrownianIntegrable
  have hstep_ae : ∀ᵐ ω ∂P, |itoCovariation (Hτ n) S_step T ω| ≤
      ∑ j : Fin k, |η j| * |itoCovariation (Hτ n) 1 (t j) ω| := by
    have hsum_cov := itoCovariation_finset_sum_right Finset.univ (Hτ n)
      (fun j s _ ↦ η j * (if s ≤ t j then 1 else 0)) hτ_loc fun j _ ↦ hloc_j j
    have hmul_ae : ∀ᵐ ω ∂P, ∀ j : Fin k,
        itoCovariation (Hτ n) (fun s _ ↦ η j * (if s ≤ t j then 1 else 0)) T ω =
          η j * itoCovariation (Hτ n) 1 (t j) ω := by
      have hall : ∀ᵐ ω ∂P, ∀ j : Fin k,
          IntegrableOn (fun s ↦ Hτ n s ω * (1 : ℝ)) (Set.Ioc 0 T) nnvolume :=
        ae_all_iff.mpr fun j ↦ (hτ_loc.ae_integrableOn_mul h1_loc).mono fun ω hω ↦ hω T
      refine hall.mono fun ω hω j ↦ ?_
      simp only [itoCovariation_apply, Pi.one_apply, mul_one]
      rw [show (fun s ↦ Hτ n s ω * (η j * (if s ≤ t j then (1 : ℝ) else 0))) =
          fun s ↦ η j * (if s ≤ t j then Hτ n s ω else 0) by
        ext s; split_ifs <;> ring]
      rw [integral_const_mul]; congr 1
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext s
      by_cases hs : s ∈ Set.Ioc 0 T
      · by_cases hst : s ≤ t j
        · have hm : s ∈ Set.Ioc 0 (t j) := ⟨hs.1, hst⟩
          simp [hs, hm, hst]
        · have hnm : s ∉ Set.Ioc 0 (t j) := fun hm ↦ hst hm.2
          simp [hs, hnm, hst]
      · have hnm : s ∉ Set.Ioc 0 (t j) := fun hm ↦ hs ⟨hm.1, hm.2.trans (ht j)⟩
        simp [hs, hnm]
    filter_upwards [hsum_cov.ae_eq_eval T, hmul_ae] with ω hsumω hmulω
    rw [hsumω]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [hmulω j, abs_mul]
  have hgood_ae : ∀ᵐ ω ∂P,
      (|itoCovariation (Hτ n) S_step T ω| ≤
        ∑ j : Fin k, |η j| * |itoCovariation (Hτ n) 1 (t j) ω|) ∧
      (∀ s ≤ T, |itoCovariation (H n) 1 s ω| ≤
        (∑ m : Fin (N + 1), |itoCovariation (H n) 1 (u m) ω|) +
          Real.sqrt (((T : ℝ) / N) * itoQuadVar (H n) T ω)) :=
    hstep_ae.and (abs_itoCovariation_one_le_grid_add_sqrt (hH n) hTpos N hNpos_nat)
  let A_tail : Set Ω := {ω | (M₀ : ℝ) ≤ V ω}
  let A_Q : Set Ω := {ω | 1 ≤ ‖itoQuadVar (H n) T ω - V ω‖}
  let A_grid (m : Fin (N + 1)) : Set Ω :=
    {ω | δ₁ / (2 * ((N : ℝ) + 1)) ≤ |itoCovariation (H n) 1 (u m) ω|}
  let NullSet : Set Ω := {ω | ¬ (
      (|itoCovariation (Hτ n) S_step T ω| ≤
        ∑ j : Fin k, |η j| * |itoCovariation (Hτ n) 1 (t j) ω|) ∧
      (∀ s ≤ T, |itoCovariation (H n) 1 s ω| ≤
        (∑ m : Fin (N + 1), |itoCovariation (H n) 1 (u m) ω|) +
          Real.sqrt (((T : ℝ) / N) * itoQuadVar (H n) T ω)))}
  have hnull_zero : P NullSet = 0 := ae_iff.mp hgood_ae
  have hsub : {ω | δ ≤ ‖itoCovariation (Hτ n) S_step T ω - (0 : Ω → ℝ) ω‖} ⊆
      A_tail ∪ A_Q ∪ (⋃ m : Fin (N + 1), A_grid m) ∪ NullSet := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, A_tail, A_Q, A_grid, NullSet,
      Set.mem_ofPred_eq, not_le, not_not] at hnot hω
    rcases hnot with ⟨⟨⟨hV_lt, hQ_lt⟩, hg_lt⟩, ⟨hstepω, hgridω⟩⟩
    have hQ_ub : itoQuadVar (H n) T ω ≤ (M₀ : ℝ) + 1 := by
      rw [Real.norm_eq_abs, abs_sub_lt_iff] at hQ_lt
      linarith
    have hcov_one (j : Fin k) : |itoCovariation (Hτ n) 1 (t j) ω| ≤ δ₁ := by
      obtain ⟨s, hs_le, heq_cov⟩ := itoCovariation_ite_le_eq_itoCovariation_min (H n) (τ n) (t j) ω
      rw [heq_cov]
      have h1 := hgridω s (hs_le.trans (ht j))
      have hsum_grid : ∑ m : Fin (N + 1), |itoCovariation (H n) 1 (u m) ω| ≤ δ₁ / 2 := by
        calc ∑ m : Fin (N + 1), |itoCovariation (H n) 1 (u m) ω|
            ≤ ∑ _ : Fin (N + 1), δ₁ / (2 * ((N : ℝ) + 1)) :=
              Finset.sum_le_sum fun m _ ↦ (hg_lt m).le
          _ = ((N : ℝ) + 1) * (δ₁ / (2 * ((N : ℝ) + 1))) := by simp
          _ = δ₁ / 2 := by field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
      have hsqrt_le : Real.sqrt (((T : ℝ) / N) * itoQuadVar (H n) T ω) ≤ δ₁ / 2 :=
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ_ub (by positivity))).trans hsqrt_lt.le
      linarith
    have hfin : |itoCovariation (Hτ n) S_step T ω| < δ := by
      calc |itoCovariation (Hτ n) S_step T ω|
          ≤ ∑ j : Fin k, |η j| * |itoCovariation (Hτ n) 1 (t j) ω| := hstepω
        _ ≤ ∑ j : Fin k, |η j| * δ₁ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcov_one j) (abs_nonneg _)
        _ = (∑ j : Fin k, |η j|) * δ₁ := by rw [← Finset.sum_mul]
        _ < Mη * δ₁ := mul_lt_mul_of_pos_right (by dsimp only [Mη]; linarith) hδ₁_pos
        _ = δ := by dsimp only [δ₁]; field_simp [hMη_pos.ne']
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω
    linarith
  have hP_le : P.real {ω | δ ≤ ‖itoCovariation (Hτ n) S_step T ω - (0 : Ω → ℝ) ω‖} ≤
      P.real A_tail + P.real A_Q + ∑ m : Fin (N + 1), P.real (A_grid m) := by
    have h1 : P.real {ω | δ ≤ ‖itoCovariation (Hτ n) S_step T ω - (0 : Ω → ℝ) ω‖} ≤
        P.real (A_tail ∪ A_Q ∪ (⋃ m : Fin (N + 1), A_grid m) ∪ NullSet) :=
      measureReal_mono hsub
    have h2 : P.real (A_tail ∪ A_Q ∪ (⋃ m : Fin (N + 1), A_grid m) ∪ NullSet) ≤
        P.real (A_tail ∪ A_Q ∪ ⋃ m : Fin (N + 1), A_grid m) + P.real NullSet :=
      measureReal_union_le _ _
    have h3 : P.real (A_tail ∪ A_Q ∪ ⋃ m : Fin (N + 1), A_grid m) ≤
        P.real (A_tail ∪ A_Q) + P.real (⋃ m : Fin (N + 1), A_grid m) :=
      measureReal_union_le _ _
    have h4 : P.real (A_tail ∪ A_Q) ≤ P.real A_tail + P.real A_Q := measureReal_union_le _ _
    have h5 : P.real (⋃ m : Fin (N + 1), A_grid m) ≤ ∑ m : Fin (N + 1), P.real (A_grid m) := by
      simp only [Measure.real_def]
      calc (P (⋃ m : Fin (N + 1), A_grid m)).toReal
          ≤ (∑ m : Fin (N + 1), P (A_grid m)).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne
              (measure_iUnion_fintype_le _ _)
        _ = ∑ m : Fin (N + 1), (P (A_grid m)).toReal :=
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _
    have h6 : P.real NullSet = 0 := by simp [Measure.real_def, hnull_zero]
    linarith
  have hsum_grid : ∑ m : Fin (N + 1), P.real (A_grid m) < ε / 3 := by
    calc ∑ m : Fin (N + 1), P.real (A_grid m)
        < ∑ _ : Fin (N + 1), (ε / (3 * ((N : ℝ) + 1))) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ hgn m
      _ = ((N : ℝ) + 1) * (ε / (3 * ((N : ℝ) + 1))) := by simp
      _ = ε / 3 := by field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [hM₀, hQn, hsum_grid, hP_le]

private lemma measurable_gaussianReal_zero_mk {Ω : Type*} [MeasurableSpace Ω]
    {V : Ω → ℝ} (hV_m : Measurable V) (hV_nn : ∀ ω, 0 ≤ V ω)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun ω ↦ gaussianReal 0 (NNReal.mk (V ω) (hV_nn ω)) s) := by
  have heq : (fun ω ↦ NNReal.mk (V ω) (hV_nn ω)) = fun ω ↦ (V ω).toNNReal :=
    funext fun ω ↦ (Real.toNNReal_of_nonneg (hV_nn ω)).symm
  have hV_nnreal : Measurable (fun ω ↦ NNReal.mk (V ω) (hV_nn ω)) := by
    rw [heq]; exact hV_m.real_toNNReal
  exact ((Measure.measurable_coe hs).comp measurable_gaussianReal).comp
    (measurable_const.prodMk hV_nnreal)

/-- **Univariate $\mathcal{F}^W_T$-stable martingale CLT for continuous Brownian local integrals**:
if `H n` are locally Brownian integrable wrt `ℱ` (`hW : IsFilteredPreBrownianReal ℱ W P`),
the quadratic variations `itoQuadVar (H n) T` converge in `P`-probability to a
`Filtration.natural W ... T`-measurable nonnegative random variable `V`, and the covariation
brackets `itoCovariation (H n) 1 t` converge to `0` in `P`-probability for every `t ≤ T`, then
`hW.localItoIntegral (H n) T` converges `Filtration.natural W ... T`-stably to the mixed Gaussian
kernel `ω ↦ gaussianReal 0 ⟨V ω, hV_nn ω⟩`. -/
theorem tendstoStablyKernel_localItoIntegral_of_quadVar_covariation_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℕ → ℝ≥0 → Ω → ℝ} (hH : ∀ n, LocallyBrownianIntegrable ℱ P (H n))
    (T : ℝ≥0) {V : Ω → ℝ}
    (hV_m : Measurable[Filtration.natural W
      (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T] V)
    (hV_nn : ∀ ω, 0 ≤ V ω)
    (hQ : TendstoInMeasure P (fun n ↦ itoQuadVar (H n) T) atTop V)
    (hcov : ∀ t ≤ T, TendstoInMeasure P (fun n ↦ itoCovariation (H n) 1 t) atTop 0) :
    TendstoStablyKernel (fun n ω ↦ hW.localItoIntegral (H n) T ω) atTop
      (fun ω ↦ gaussianReal 0 (NNReal.mk (V ω) (hV_nn ω)))
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T) P := by
  have hW_sm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable
  have hmN_le : Filtration.natural W hW_sm T ≤ mΩ := (Filtration.natural W hW_sm).le T
  have hV_amb : Measurable V := hV_m.mono hmN_le le_rfl
  have hX_aem (n : ℕ) : AEMeasurable (fun ω ↦ hW.localItoIntegral (H n) T ω) P :=
    (((hW.isStronglyPredictable_localItoIntegral (H n)).stronglyAdapted T).mono
      (ℱ.le T)).measurable.aemeasurable
  have hκ_meas : ∀ s : Set ℝ, MeasurableSet s →
      Measurable[Filtration.natural W hW_sm T]
        (fun ω ↦ gaussianReal 0 (NNReal.mk (V ω) (hV_nn ω)) s) := fun _ hs ↦
    @measurable_gaussianReal_zero_mk Ω (Filtration.natural W hW_sm T) V hV_m hV_nn _ hs
  rw [tendstoStablyKernel_iff_forall_cond_charFun]
  refine ⟨hmN_le, hX_aem, fun _ ↦ inferInstance, hκ_meas, fun F hF hFP θ ↦ ?_⟩
  let _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hFP
  have hF_amb : MeasurableSet F := hmN_le F hF
  have hP_F_pos : 0 < P.real F := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hFP (measure_ne_top P F)
  have hV_tail : Tendsto (fun m : ℕ ↦ P.real {ω | (m : ℝ) ≤ V ω}) atTop (𝓝 0) := by
    have heq : Tendsto (fun m : ℕ ↦ P {ω | (m : ℝ) ≤ V ω}) atTop
        (𝓝 (P (⋂ m : ℕ, {ω | (m : ℝ) ≤ V ω}))) :=
      tendsto_measure_iInter_atTop
        (fun m ↦ (measurableSet_le measurable_const hV_amb).nullMeasurableSet)
        (fun m₁ m₂ hm _ (h : (m₂ : ℝ) ≤ V _) ↦ (Nat.cast_le.mpr hm).trans h) ⟨0, measure_ne_top P _⟩
    have hinter : (⋂ m : ℕ, {ω | (m : ℝ) ≤ V ω}) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      exact exists_nat_gt (V ω)
    rw [hinter, measure_empty] at heq
    simpa only [ENNReal.toReal_zero, Measure.real_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.tendsto_nhds.mp hV_tail (ε * P.real F / 32) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hR₀
  let R : ℝ := (R₀ : ℝ) + 1
  have hR_gt_one : 1 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  choose τ hτ_stop hτ_le hτ_lt hτ_min using fun n ↦
    exists_isStoppingTime_itoQuadVar_le (hH n) hR_pos
  let Hτ (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    if (r : WithTop ℝ≥0) ≤ τ n ω then H n r ω else 0
  have hHτ_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hτ n) := (hH n).ite_le (hτ_stop n)
  let M_n (n : ℕ) (ω : Ω) : ℝ := hW.localItoIntegral (H n) T ω
  let Mτ (n : ℕ) (ω : Ω) : ℝ := hW.localItoIntegral (Hτ n) T ω
  let Q_n (n : ℕ) (ω : Ω) : ℝ := itoQuadVar (H n) T ω
  let Qτ (n : ℕ) (ω : Ω) : ℝ := itoQuadVar (Hτ n) T ω
  have hMτ_sm (n : ℕ) : StronglyMeasurable (Mτ n) :=
    ((hW.isStronglyPredictable_localItoIntegral (Hτ n)).stronglyAdapted T).mono (ℱ.le T)
  let Vmin (ω : Ω) : ℝ := min (V ω) R
  have hVmin_m : Measurable[Filtration.natural W hW_sm T] Vmin :=
    hV_m.min measurable_const
  have hVmin_amb : Measurable Vmin := hVmin_m.mono hmN_le le_rfl
  let C_Z : ℝ := Real.exp (θ ^ 2 / 2 * R)
  have hC_Z_ge : 1 ≤ C_Z := Real.one_le_exp (by positivity)
  let Z (n : ℕ) (ω : Ω) : ℂ :=
    Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ) +
      ((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ))
  let Z_lim (_ : Ω) : ℂ := 1
  have hZ_sm (n : ℕ) : AEStronglyMeasurable (Z n) P :=
    (Complex.continuous_exp.measurable.comp
      (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hMτ_sm n).measurable)).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          hVmin_amb))))).aestronglyMeasurable
  have hZ_bdd (n : ℕ) (ω : Ω) : ‖Z n ω‖ ≤ C_Z := by
    dsimp only [Z, C_Z]
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre1 : (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ)).re = 0 := by simp [mul_assoc]
    have hre2 : (((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)).re = θ ^ 2 / 2 * Vmin ω := by
      norm_cast
    rw [Complex.add_re, hre1, zero_add, hre2]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hZl_bdd (ω : Ω) : ‖Z_lim ω‖ ≤ C_Z := by
    simpa only [Z_lim, norm_one] using hC_Z_ge
  have hQmin_tend :
      TendstoInMeasure P (fun n ω ↦ min (Q_n n ω) R) atTop (fun ω ↦ min (V ω) R) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ hδ
    have ht := (tendstoInMeasure_iff_measureReal_norm.mp hQ) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    have hmax : |min (Q_n n ω) R - min (V ω) R| ≤ |Q_n n ω - V ω| := by
      simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (Q_n n ω - V ω))] using
        abs_min_sub_min_le_max (Q_n n ω) R (V ω) R
    exact hω.trans hmax
  have hQτ_tend : TendstoInMeasure P Qτ atTop (fun ω ↦ min (V ω) R) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ hδ
    have ht := (tendstoInMeasure_iff_measureReal_norm.mp hQmin_tend) δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hnull : P {ω | Qτ n ω ≠ min (Q_n n ω) R} = 0 := ae_iff.mp (hτ_min n T)
    calc P.real {ω | δ ≤ ‖Qτ n ω - min (V ω) R‖}
        ≤ P.real ({ω | δ ≤ ‖min (Q_n n ω) R - min (V ω) R‖} ∪
            {ω | Qτ n ω ≠ min (Q_n n ω) R}) :=
          measureReal_mono fun ω hω ↦ by
            by_cases heq : Qτ n ω = min (Q_n n ω) R
            · left; rwa [Set.mem_ofPred_eq, ← heq]
            · right; exact heq
      _ ≤ P.real {ω | δ ≤ ‖min (Q_n n ω) R - min (V ω) R‖} +
            P.real {ω | Qτ n ω ≠ min (Q_n n ω) R} := measureReal_union_le _ _
      _ = P.real {ω | δ ≤ ‖min (Q_n n ω) R - min (V ω) R‖} := by
          simp [Measure.real_def, hnull]
  have hB1 := isFilteredIndepPreBrownian_unit hW
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
      stronglyMeasurable_const
  have hexp : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ≤ T) → ∀ η : Fin k → ℝ,
      Tendsto (fun n ↦ ∫ ω, Z n ω *
        Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (∫ ω, Z_lim ω *
          Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
    intro k t ht η
    let S_step (s : ℝ≥0) (_ : Ω) : ℝ := ∑ j : Fin k, η j * (if s ≤ t j then 1 else 0)
    have hS_bi : BrownianIntegrable ℱ P S_step := brownianIntegrable_step ℱ η t
    have hS_loc : LocallyBrownianIntegrable ℱ P S_step := hS_bi.locallyBrownianIntegrable
    let C_η : ℝ :=
      ∫ s in Set.Ioc 0 T, (∑ j : Fin k, η j * (if s ≤ t j then 1 else 0)) ^ 2 ∂nnvolume
    have hC_η_nn : 0 ≤ C_η := integral_nonneg fun _ ↦ sq_nonneg _
    have hS_Q (ω : Ω) : itoQuadVar S_step T ω = C_η := by
      rw [itoQuadVar_apply]
    let E_η (ω : Ω) : ℂ :=
      Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I)
    have hS_cexp : ∫ ω, Z_lim ω * E_η ω ∂P = Complex.exp (-(C_η : ℂ) / 2) := by
      have hmart0 := hB1.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one
        (fun _ ↦ hc) (fun _ : Unit ↦ hS_loc) T (M := C_η)
        (.of_forall fun ω ↦ by rw [multiItoQuadVar_apply, Fintype.sum_unique, hS_Q ω]) 1
      have hM_S : multiLocalItoIntegral hB1 (fun _ : Unit ↦ S_step) T =ᵐ[P]
          fun ω ↦ ∑ j : Fin k, η j * W (t j) ω := by
        have hloc_ito := (hW.localItoIntegral_eq_itoIntegral_indist hc hS_bi).trans
          (itoIntegral_step_indist hW hc η t)
        filter_upwards [hloc_ito.ae_eq_eval T] with ω hω
        simpa [multiLocalItoIntegral_apply, min_eq_right (ht _)] using hω
      have hcon : ∫ ω, Complex.exp (Complex.I * (1 : ℂ) *
            (multiLocalItoIntegral hB1 (fun _ : Unit ↦ S_step) T ω : ℂ) +
            ((1 : ℂ) ^ 2 / 2) * (multiItoQuadVar (fun _ : Unit ↦ S_step) T ω : ℂ)) ∂P =
          Complex.exp ((C_η : ℂ) / 2) * ∫ ω, Z_lim ω * E_η ω ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hM_S.mono fun ω hω ↦ ?_)
        dsimp only
        rw [hω, show multiItoQuadVar (fun _ : Unit ↦ S_step) T ω = C_η by
          rw [multiItoQuadVar_apply, Fintype.sum_unique, hS_Q ω]]
        dsimp only [Z_lim, E_η]
        rw [one_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have hmart0_val := hmart0.2
      simp only [Complex.ofReal_one] at hmart0_val
      rw [hmart0_val] at hcon
      calc ∫ ω, Z_lim ω * E_η ω ∂P
          = Complex.exp (-(C_η : ℂ) / 2) * (Complex.exp ((C_η : ℂ) / 2) *
              ∫ ω, Z_lim ω * E_η ω ∂P) := by
            rw [← mul_assoc, ← Complex.exp_add]; simp [show -(C_η : ℂ) / 2 + (C_η : ℂ) / 2 = 0
              by ring]
        _ = Complex.exp (-(C_η : ℂ) / 2) := by rw [← hcon, mul_one]
    rw [hS_cexp]
    let Bnd : ℝ := Real.exp (θ ^ 2 * R + C_η / 2)
    have hBnd_pos : 0 < Bnd := Real.exp_pos _
    have hC_Z_le_Bnd : C_Z ≤ Bnd := by
      dsimp only [C_Z, Bnd]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ, hR_pos, hC_η_nn])
    have hE_η_sm : AEStronglyMeasurable E_η P := by
      refine (Complex.continuous_exp.measurable.comp ?_).aestronglyMeasurable
      exact (Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (hW_sm (t j)).measurable)).mul measurable_const
    have hZE_int (n : ℕ) : Integrable (fun ω ↦ Z n ω * E_η ω) P :=
      Integrable.of_bound ((hZ_sm n).mul hE_η_sm) C_Z (.of_forall fun ω ↦ by
        rw [norm_mul, show ‖E_η ω‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
        exact hZ_bdd n ω)
    have hcov_zero := tendstoInMeasure_itoCovariation_step_zero hH hτ_stop T hV_amb hQ hcov t ht η
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt : ContinuousAt Real.exp 0)
      (ε' / (2 * C_Z)) (by positivity)
    have hQτ_ev : ∀ᶠ n in atTop,
        P.real {ω | δ / (θ ^ 2 + 1) ≤ |Qτ n ω - min (V ω) R|} < ε' / (8 * Bnd) := by
      have ht := Metric.tendsto_nhds.mp
        ((tendstoInMeasure_iff_measureReal_norm.mp hQτ_tend) (δ / (θ ^ 2 + 1)) (by positivity))
        (ε' / (8 * Bnd)) (by positivity)
      exact ht.mono fun n hn ↦ by
        simpa only [Real.norm_eq_abs, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
          using hn
    have hcov_ev : ∀ᶠ n in atTop,
        P.real {ω | δ / (2 * (|θ| + 1)) ≤
          |itoCovariation (Hτ n) S_step T ω|} < ε' / (8 * Bnd) := by
      have ht := Metric.tendsto_nhds.mp
        ((tendstoInMeasure_iff_measureReal_norm.mp hcov_zero) (δ / (2 * (|θ| + 1)))
          (by positivity)) (ε' / (8 * Bnd)) (by positivity)
      exact ht.mono fun n hn ↦ by
        simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Real.dist_eq,
          abs_of_nonneg measureReal_nonneg] using hn
    filter_upwards [hQτ_ev, hcov_ev] with n hQτ_n hcov_n
    let K_n (s : ℝ≥0) (ω : Ω) : ℝ := θ * Hτ n s ω + S_step s ω
    have hK_loc : LocallyBrownianIntegrable ℱ P K_n :=
      ((hHτ_loc n).const_mul θ).add hS_loc
    have hQ_K_ub : ∀ᵐ ω ∂P, itoQuadVar K_n T ω ≤ 2 * θ ^ 2 * R + 2 * C_η := by
      filter_upwards [hK_loc.ae_integrableOn_sq, (hHτ_loc n).ae_integrableOn_sq,
        hS_loc.ae_integrableOn_sq, hτ_le n T] with ω hsqK hsqH hsqS hQτ_ub
      have hpw : itoQuadVar K_n T ω ≤ 2 * θ ^ 2 * Qτ n ω + 2 * C_η := by
        calc itoQuadVar K_n T ω
            = ∫ s in Set.Ioc 0 T, (θ * Hτ n s ω + S_step s ω) ^ 2 ∂nnvolume :=
              itoQuadVar_apply K_n T ω
          _ ≤ ∫ s in Set.Ioc 0 T,
                (2 * θ ^ 2 * (Hτ n s ω) ^ 2 + 2 * (S_step s ω) ^ 2) ∂nnvolume :=
              setIntegral_mono_on (hsqK T)
                (by
                  rw [show (fun s ↦ 2 * θ ^ 2 * (Hτ n s ω) ^ 2 + 2 * (S_step s ω) ^ 2) =
                      (fun s ↦ 2 * θ ^ 2 * (Hτ n s ω) ^ 2) + fun s ↦ 2 * (S_step s ω) ^ 2 from
                    funext fun _ ↦ rfl]
                  exact ((hsqH T).const_mul (2 * θ ^ 2)).add ((hsqS T).const_mul 2))
                measurableSet_Ioc fun s _ ↦ by
                  have hsq : 0 ≤ (θ * Hτ n s ω - S_step s ω) ^ 2 := sq_nonneg _
                  nlinarith
          _ = 2 * θ ^ 2 * Qτ n ω + 2 * C_η := by
              rw [integral_add ((hsqH T).const_mul (2 * θ ^ 2)) ((hsqS T).const_mul 2),
                integral_const_mul, integral_const_mul]
              dsimp only [Qτ, C_η]
              rw [itoQuadVar_apply]
      nlinarith [sq_nonneg θ]
    have hmart := hB1.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one
      (fun _ ↦ hc) (fun _ : Unit ↦ hK_loc) T (M := 2 * θ ^ 2 * R + 2 * C_η)
      (hQ_K_ub.mono fun ω hω ↦ by simpa only [multiItoQuadVar_apply, Fintype.sum_unique] using hω) 1
    let E_mart (ω : Ω) : ℂ := Complex.exp (-(C_η : ℂ) / 2) *
      Complex.exp (Complex.I * (1 : ℂ) *
        (multiLocalItoIntegral hB1 (fun _ : Unit ↦ K_n) T ω : ℂ) +
        ((1 : ℂ) ^ 2 / 2) * (multiItoQuadVar (fun _ : Unit ↦ K_n) T ω : ℂ))
    have hEmart_int : Integrable E_mart P := hmart.1.const_mul _
    have hEmart_val : ∫ ω, E_mart ω ∂P = Complex.exp (-(C_η : ℂ) / 2) := by
      have hmart_val := hmart.2
      simp only [Complex.ofReal_one] at hmart_val
      rw [integral_const_mul, hmart_val, mul_one]
    have hMK_ae : multiLocalItoIntegral hB1 (fun _ : Unit ↦ K_n) T =ᵐ[P]
        fun ω ↦ θ * Mτ n ω + ∑ j : Fin k, η j * W (t j) ω := by
      have hadd := hW.localItoIntegral_add_indist hc ((hHτ_loc n).const_mul θ) hS_loc
      have hmul := hW.localItoIntegral_const_mul_indist hc θ (hHτ_loc n)
      have hstep := (hW.localItoIntegral_eq_itoIntegral_indist hc hS_bi).trans
        (itoIntegral_step_indist hW hc η t)
      have hK_eq : (fun t ω ↦ θ * Hτ n t ω) + S_step = K_n := funext fun _ ↦ funext fun _ ↦ rfl
      filter_upwards [hadd.ae_eq_eval T, hmul.ae_eq_eval T, hstep.ae_eq_eval T]
        with ω ha hm hs
      rw [hK_eq] at ha
      have heq : hW.localItoIntegral K_n T ω = θ * Mτ n ω + ∑ j : Fin k, η j * W (t j) ω := by
        refine ha.trans ?_
        rw [Pi.add_apply, Pi.add_apply, hm, hs]
        simp only [min_eq_right (ht _)]
        rfl
      simpa only [multiLocalItoIntegral_apply, Fintype.sum_unique] using heq
    have hQK_ae : itoQuadVar K_n T =ᵐ[P]
        fun ω ↦ θ ^ 2 * Qτ n ω + 2 * θ * itoCovariation (Hτ n) S_step T ω + C_η := by
      filter_upwards [(hHτ_loc n).ae_integrableOn_sq, hS_loc.ae_integrableOn_sq,
        (hHτ_loc n).ae_integrableOn_mul hS_loc] with ω hsqH hsqS hmulHS
      have h12 : IntegrableOn (fun s ↦ θ ^ 2 * (Hτ n s ω) ^ 2 +
          2 * θ * (Hτ n s ω * S_step s ω)) (Set.Ioc 0 T) nnvolume :=
        ((hsqH T).const_mul (θ ^ 2)).add ((hmulHS T).const_mul (2 * θ))
      simp only [itoQuadVar_apply, K_n]
      rw [show (fun s ↦ (θ * Hτ n s ω + S_step s ω) ^ 2) =
          fun s ↦ (θ ^ 2 * (Hτ n s ω) ^ 2 + 2 * θ * (Hτ n s ω * S_step s ω)) +
            (S_step s ω) ^ 2 by ext s; ring]
      rw [integral_add h12 (hsqS T), integral_add ((hsqH T).const_mul (θ ^ 2))
        ((hmulHS T).const_mul (2 * θ)), integral_const_mul, integral_const_mul]
      dsimp only [Qτ, C_η]
      rw [itoQuadVar_apply, itoCovariation_apply]
    have hEmart_bdd : ∀ᵐ ω ∂P, ‖E_mart ω‖ ≤ Bnd := by
      filter_upwards [hQ_K_ub] with ω hQ_ub
      dsimp only [E_mart, Bnd]
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hr1 : (-(C_η : ℂ) / 2).re = -(C_η / 2) := by simp [neg_div]
      have hr2 : (Complex.I * (1 : ℂ) *
          (multiLocalItoIntegral hB1 (fun _ : Unit ↦ K_n) T ω : ℂ) +
          ((1 : ℂ) ^ 2 / 2) * (multiItoQuadVar (fun _ : Unit ↦ K_n) T ω : ℂ)).re =
          (1 / 2) * itoQuadVar K_n T ω := by
        rw [Complex.add_re]
        have ha : (Complex.I * (1 : ℂ) *
            (multiLocalItoIntegral hB1 (fun _ : Unit ↦ K_n) T ω : ℂ)).re = 0 := by
          simp
        have hb : (((1 : ℂ) ^ 2 / 2) *
            (multiItoQuadVar (fun _ : Unit ↦ K_n) T ω : ℂ)).re =
            (1 / 2) * itoQuadVar K_n T ω := by
          simp [multiItoQuadVar_apply]
        linarith
      rw [hr1, hr2]; linarith
    let Bad : Set Ω := {ω | δ / (θ ^ 2 + 1) ≤ |Qτ n ω - min (V ω) R|} ∪
      {ω | δ / (2 * (|θ| + 1)) ≤ |itoCovariation (Hτ n) S_step T ω|}
    have hQτ_sm : StronglyMeasurable (Qτ n) :=
      ((isStronglyPredictable_itoQuadVar (hHτ_loc n).isStronglyPredictable).stronglyAdapted T).mono
        (ℱ.le T)
    have hcov_sm : StronglyMeasurable (fun ω ↦ itoCovariation (Hτ n) S_step T ω) :=
      ((isStronglyPredictable_itoCovariation (hHτ_loc n).isStronglyPredictable
        hS_loc.isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)
    have hBad_meas : MeasurableSet Bad :=
      (measurableSet_le measurable_const (continuous_abs.measurable.comp
        (hQτ_sm.measurable.sub hVmin_amb))).union
        (measurableSet_le measurable_const (continuous_abs.measurable.comp hcov_sm.measurable))
    have hpw_err : ∀ᵐ ω ∂P, ‖Z n ω * E_η ω - E_mart ω‖ ≤
        (ε' / 2) + Bad.indicator (fun _ ↦ 2 * Bnd) ω := by
      filter_upwards [hMK_ae, hQK_ae, hEmart_bdd] with ω hMKω hQKω hEbω
      by_cases hBω : ω ∈ Bad
      · rw [Set.indicator_of_mem hBω]
        have h1 : ‖Z n ω * E_η ω‖ ≤ Bnd := by
          rw [norm_mul, show ‖E_η ω‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
          exact (hZ_bdd n ω).trans hC_Z_le_Bnd
        linarith [norm_sub_le (Z n ω * E_η ω) (E_mart ω)]
      · rw [Set.indicator_of_notMem hBω, add_zero]
        simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hBω
        let errω : ℝ := (θ ^ 2 / 2) * (Qτ n ω - min (V ω) R) +
          θ * itoCovariation (Hτ n) S_step T ω
        have hfac : Z n ω * E_η ω - E_mart ω =
            Z n ω * E_η ω * (1 - Complex.exp (errω : ℂ)) := by
          rw [mul_sub, mul_one]; congr 1
          dsimp only [Z, E_η, E_mart, errω]
          rw [hMKω, show multiItoQuadVar (fun _ : Unit ↦ K_n) T ω = itoQuadVar K_n T ω by
            simp [multiItoQuadVar_apply], hQKω]
          simp only [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hfac, norm_mul, norm_mul,
          show ‖E_η ω‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one,
          ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        have herr_lt : |errω| < δ := by
          have h1 : |(θ ^ 2 / 2) * (Qτ n ω - min (V ω) R)| < δ / 2 := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2)]
            calc (θ ^ 2 / 2) * |Qτ n ω - min (V ω) R|
                ≤ (θ ^ 2 / 2) * (δ / (θ ^ 2 + 1)) :=
                  mul_le_mul_of_nonneg_left hBω.1.le (by positivity)
              _ < (θ ^ 2 + 1) / 2 * (δ / (θ ^ 2 + 1)) := by
                  refine mul_lt_mul_of_pos_right (by linarith) (by positivity)
              _ = δ / 2 := by field_simp [show θ ^ 2 + 1 ≠ 0 by positivity]
          have h2 : |θ * itoCovariation (Hτ n) S_step T ω| < δ / 2 := by
            rw [abs_mul]
            calc |θ| * |itoCovariation (Hτ n) S_step T ω|
                ≤ (|θ| + 1) * |itoCovariation (Hτ n) S_step T ω| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ < (|θ| + 1) * (δ / (2 * (|θ| + 1))) :=
                  mul_lt_mul_of_pos_left hBω.2 (by positivity)
              _ = δ / 2 := by field_simp [show |θ| + 1 ≠ 0 by positivity]
          exact (abs_add_le _ _).trans_lt (by linarith)
        have hexp_lt := hδ_cont (by simpa only [Real.dist_eq, sub_zero] using herr_lt)
        rw [Real.dist_eq, Real.exp_zero, abs_sub_comm] at hexp_lt
        calc ‖Z n ω‖ * |1 - Real.exp errω|
            ≤ C_Z * (ε' / (2 * C_Z)) :=
              mul_le_mul (hZ_bdd n ω) hexp_lt.le (abs_nonneg _) (by positivity)
          _ = ε' / 2 := by field_simp [show C_Z ≠ 0 by positivity]
    have hnorm_le := (norm_integral_le_of_norm_le
      ((integrable_const (ε' / 2)).add ((integrable_const (2 * Bnd)).indicator hBad_meas))
      hpw_err).trans_eq (by
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const _) ((integrable_const (2 * Bnd)).indicator hBad_meas),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hBad_meas,
          smul_eq_mul, mul_comm])
    have hBad_lt : P.real Bad < ε' / (4 * Bnd) := by
      calc P.real Bad ≤ P.real {ω | δ / (θ ^ 2 + 1) ≤ |Qτ n ω - min (V ω) R|} +
            P.real {ω | δ / (2 * (|θ| + 1)) ≤ |itoCovariation (Hτ n) S_step T ω|} :=
          measureReal_union_le _ _
        _ < ε' / (8 * Bnd) + ε' / (8 * Bnd) := add_lt_add hQτ_n hcov_n
        _ = ε' / (4 * Bnd) := by ring
    rw [dist_eq_norm, ← hEmart_val, ← integral_sub (hZE_int n) hEmart_int]
    have h2B : (2 * Bnd) * P.real Bad < ε' / 2 := by
      have := mul_lt_mul_of_pos_left hBad_lt (by positivity : 0 < 2 * Bnd)
      calc (2 * Bnd) * P.real Bad < (2 * Bnd) * (ε' / (4 * Bnd)) := this
        _ = ε' / 2 := by field_simp [hBnd_pos.ne']; ring
    linarith
  classical
  let g (ω : Ω) : ℂ :=
    if ω ∈ F then Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)) else 0
  have hg_m : Measurable[Filtration.natural W hW_sm T] g :=
    Measurable.ite (m := Filtration.natural W hW_sm T) hF
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hVmin_m)))
      measurable_const
  have hg_bdd (ω : Ω) : ‖g ω‖ ≤ 1 := by
    by_cases hω : ω ∈ F
    · change ‖if ω ∈ F then Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)) else 0‖ ≤ 1
      rw [ite_eq_left hω, Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)).re = -(θ ^ 2 / 2 * Vmin ω) := by
        norm_cast; ring
      rw [hre]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (le_min (hV_nn ω) hR_pos.le))
    · change ‖if ω ∈ F then Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)) else 0‖ ≤ 1
      rw [ite_eq_right hω, norm_zero]; exact zero_le_one
  have hL1 := tendsto_integral_mul_bounded_of_tendsto_integral_cexp_linearComb_natural
    hW_sm T (by positivity : 0 ≤ C_Z) hZ_sm aestronglyMeasurable_const hZ_bdd hZl_bdd hexp
    zero_le_one hg_m hg_bdd
  have hmid : Tendsto (fun n ↦ ∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ)) ∂P)
      atTop (𝓝 (∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)) ∂P)) := by
    have hL1_lhs (n : ℕ) : (∫ ω, g ω * Z n ω ∂P) =
        ∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ)) ∂P := by
      rw [← integral_indicator hF_amb]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ F
      · dsimp only [g, Z]
        rw [ite_eq_left hω, Set.indicator_of_mem hω, ← Complex.exp_add]
        congr 1; ring
      · dsimp only [g]
        rw [ite_eq_right hω, Set.indicator_of_notMem hω, zero_mul]
    have hL1_rhs : (∫ ω, g ω * Z_lim ω ∂P) =
        ∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)) ∂P := by
      rw [← integral_indicator hF_amb]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ F
      · dsimp only [g, Z_lim]; rw [ite_eq_left hω, mul_one, Set.indicator_of_mem hω]
      · dsimp only [g, Z_lim]; rw [ite_eq_right hω, zero_mul, Set.indicator_of_notMem hω]
    change Tendsto (fun n ↦ ∫ ω, g ω * Z n ω ∂P) atTop (𝓝 (∫ ω, g ω * Z_lim ω ∂P)) at hL1
    exact (hL1.congr hL1_lhs).trans_eq (congrArg 𝓝 hL1_rhs)
  have hQ_ev1 : ∀ᶠ n in atTop, P.real {ω | 1 ≤ ‖Q_n n ω - V ω‖} < ε * P.real F / 32 := by
    have ht := Metric.tendsto_nhds.mp ((tendstoInMeasure_iff_measureReal_norm.mp hQ) 1 zero_lt_one)
      (ε * P.real F / 32) (by positivity)
    exact ht.mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  have hmid_ev := Metric.tendsto_nhds.mp hmid (ε * P.real F / 4) (by positivity)
  filter_upwards [hQ_ev1, hmid_ev] with n hQn_ev hmid_n
  have hcf_lhs : charFun ((P[|F]).map (M_n n)) θ =
      ((P.real F : ℂ)⁻¹) * ∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ)) ∂P := by
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp ((inner ℝ y θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    rw [charFun_apply, integral_map ((hX_aem n).mono_ac cond_absolutelyContinuous)
      hcont.aestronglyMeasurable]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul,
      Complex.ofReal_inv]
    congr 1; refine setIntegral_congr_fun hF_amb fun ω _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    congr 1; push_cast; ring
  have hcf_rhs : charFun ((P[|F]).bind fun ω ↦ gaussianReal 0 (NNReal.mk (V ω) (hV_nn ω))) θ =
      ((P.real F : ℂ)⁻¹) *
        ∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)) ∂P := by
    let κ : Ω → Measure ℝ := fun ω ↦ gaussianReal 0 (NNReal.mk (V ω) (hV_nn ω))
    have hκ_amb : AEMeasurable κ (P[|F]) :=
      ((@Measure.measurable_of_measurable_coe ℝ Ω _ (Filtration.natural W hW_sm T) κ
        hκ_meas).mono hmN_le le_rfl).aemeasurable
    let _ : IsProbabilityMeasure ((P[|F]).bind κ) :=
      isProbabilityMeasure_bind hκ_amb (ae_of_all _ fun _ ↦ inferInstance)
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp ((inner ℝ y θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    have hbdd_f : AEStronglyMeasurable (fun y : ℝ ↦
        Complex.exp ((inner ℝ y θ : ℂ) * Complex.I)) ((P[|F]).bind κ) :=
      hcont.aestronglyMeasurable
    have hint_bind : Integrable (fun y : ℝ ↦
        Complex.exp ((inner ℝ y θ : ℂ) * Complex.I)) ((P[|F]).bind κ) :=
      Integrable.of_bound hbdd_f 1 (.of_forall fun y ↦
        (Complex.norm_exp_ofReal_mul_I _).le)
    rw [charFun_apply, Measure.integral_bind hκ_amb hint_bind]
    have hinner_eq (ω : Ω) :
        (∫ y : ℝ, Complex.exp ((inner ℝ y θ : ℂ) * Complex.I) ∂κ ω) =
          Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)) := by
      rw [← charFun_apply, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk]
      congr 1; ring
    simp_rw [hinner_eq]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, Complex.real_smul,
      Complex.ofReal_inv]
  have hM_sm : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ)))
      P :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).measurable.comp_aemeasurable
        (hX_aem n)).aestronglyMeasurable
  have hMτ_cexp_sm : AEStronglyMeasurable
      (fun ω ↦ Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ))) P :=
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (hMτ_sm n).measurable))).aestronglyMeasurable
  have hM_int : Integrable (F.indicator fun ω ↦
      Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ))) P :=
    (Integrable.of_bound hM_sm 1 (.of_forall fun ω ↦ by
      rw [show Complex.I * (θ : ℂ) * (M_n n ω : ℂ) =
        ((θ * M_n n ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])).indicator hF_amb
  have hMτ_int : Integrable (F.indicator fun ω ↦
      Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ))) P :=
    (Integrable.of_bound hMτ_cexp_sm 1 (.of_forall fun ω ↦ by
      rw [show Complex.I * (θ : ℂ) * (Mτ n ω : ℂ) =
        ((θ * Mτ n ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])).indicator hF_amb
  let B_stop : Set Ω := {ω | (R₀ : ℝ) ≤ V ω} ∪ {ω | 1 ≤ ‖Q_n n ω - V ω‖}
  have hB_stop_m : MeasurableSet B_stop :=
    (measurableSet_le measurable_const hV_amb).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp
        ((((isStronglyPredictable_itoQuadVar (hH n).isStronglyPredictable).stronglyAdapted T).mono
          (ℱ.le T)).measurable.sub hV_amb)))
  have hdiff_M : dist (∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ)) ∂P)
      (∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ)) ∂P) < ε * P.real F / 8 := by
    rw [dist_eq_norm, ← integral_indicator hF_amb, ← integral_indicator hF_amb,
      ← integral_sub hM_int hMτ_int]
    have hbound : ∀ᵐ ω ∂P, ‖F.indicator (fun ω ↦
        Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ))) ω -
        F.indicator (fun ω ↦ Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ))) ω‖ ≤
        B_stop.indicator (fun _ ↦ (2 : ℝ)) ω := by
      filter_upwards [hτ_lt n T,
        (hW.stoppedProcess_localItoIntegral_indist hc (hH n) (hτ_stop n)).ae_eq_eval T]
        with ω hlt hstopM
      by_cases hBω : ω ∈ B_stop
      · rw [Set.indicator_of_mem hBω]
        by_cases hFω : ω ∈ F
        · simp only [Set.indicator_of_mem hFω]
          have h1 : ‖Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ))‖ = 1 := by
            rw [show Complex.I * (θ : ℂ) * (M_n n ω : ℂ) =
              ((θ * M_n n ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          have h2 : ‖Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ))‖ = 1 := by
            rw [show Complex.I * (θ : ℂ) * (Mτ n ω : ℂ) =
              ((θ * Mτ n ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          linarith [norm_sub_le (Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ)))
            (Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ)))]
        · simp [hFω]
      · rw [Set.indicator_of_notMem hBω]
        simp only [B_stop, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hBω
        rw [Real.norm_eq_abs, abs_sub_lt_iff] at hBω
        have hQL : Q_n n ω < R := by dsimp only [R]; linarith [hBω.1, hBω.2.2]
        have hT_lt : (T : WithTop ℝ≥0) < τ n ω := hlt hQL
        rw [stoppedProcess_eq_of_le hT_lt.le] at hstopM
        have hMeq : M_n n ω = Mτ n ω := hstopM
        by_cases hFω : ω ∈ F
        · simp [hFω, hMeq]
        · simp [hFω]
    have hle := (norm_integral_le_of_norm_le ((integrable_const (2 : ℝ)).indicator hB_stop_m)
      hbound).trans_eq (by rw [integral_indicator_const _ hB_stop_m, smul_eq_mul, mul_comm])
    have hP_B : P.real B_stop < ε * P.real F / 16 :=
      (measureReal_union_le _ _).trans_lt (by linarith)
    linarith
  have hV_int : Integrable (F.indicator fun ω ↦
      Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ))) P :=
    (Integrable.of_bound (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        hV_amb))).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply, Pi.mul_apply]
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)).re = -(θ ^ 2 / 2 * V ω) := by
        norm_cast; ring
      rw [hre]; exact neg_nonpos.mpr (mul_nonneg (by positivity) (hV_nn ω)))).indicator hF_amb
  have hVmin_int : Integrable (F.indicator fun ω ↦
      Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ))) P :=
    (Integrable.of_bound (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        hVmin_amb))).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply, Pi.mul_apply]
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)).re =
          -(θ ^ 2 / 2 * Vmin ω) := by norm_cast; ring
      rw [hre]; exact neg_nonpos.mpr (mul_nonneg (by positivity)
        (le_min (hV_nn ω) hR_pos.le)))).indicator hF_amb
  let B_V : Set Ω := {ω | (R₀ : ℝ) ≤ V ω}
  have hB_V_m : MeasurableSet B_V := measurableSet_le measurable_const hV_amb
  have hdiff_V : dist (∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)) ∂P)
      (∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)) ∂P) < ε * P.real F / 8 := by
    rw [dist_eq_norm, ← integral_indicator hF_amb, ← integral_indicator hF_amb,
      ← integral_sub hVmin_int hV_int]
    have hbound : ∀ ω, ‖F.indicator (fun ω ↦
        Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ))) ω -
        F.indicator (fun ω ↦ Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ))) ω‖ ≤
        B_V.indicator (fun _ ↦ (2 : ℝ)) ω := fun ω ↦ by
      by_cases hBω : ω ∈ B_V
      · rw [Set.indicator_of_mem hBω]
        by_cases hFω : ω ∈ F
        · simp only [Set.indicator_of_mem hFω]
          have h1 : ‖Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ))‖ ≤ 1 := by
            rw [Complex.norm_exp, Real.exp_le_one_iff]
            have hre : (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)).re =
                -(θ ^ 2 / 2 * Vmin ω) := by norm_cast; ring
            rw [hre]; exact neg_nonpos.mpr (mul_nonneg (by positivity)
              (le_min (hV_nn ω) hR_pos.le))
          have h2 : ‖Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ))‖ ≤ 1 := by
            rw [Complex.norm_exp, Real.exp_le_one_iff]
            have hre : (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)).re = -(θ ^ 2 / 2 * V ω) := by
              norm_cast; ring
            rw [hre]; exact neg_nonpos.mpr (mul_nonneg (by positivity) (hV_nn ω))
          linarith [norm_sub_le (Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)))
            (Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)))]
        · simp [hFω]
      · rw [Set.indicator_of_notMem hBω]
        have hVlt : V ω < R := by
          simp only [B_V, Set.mem_ofPred_eq, not_le] at hBω
          dsimp only [R]; linarith
        by_cases hFω : ω ∈ F
        · simp [hFω, Vmin, min_eq_left hVlt.le]
        · simp [hFω]
    have hle := (norm_integral_le_of_norm_le (μ := P) ((integrable_const (2 : ℝ)).indicator hB_V_m)
      (.of_forall hbound)).trans_eq
        (by rw [integral_indicator_const _ hB_V_m, smul_eq_mul, mul_comm])
    have hBV_lt : P.real B_V < ε * P.real F / 32 := hR₀
    have hεP : 0 < ε * P.real F := mul_pos hε hP_F_pos
    linarith
  have htot := dist_triangle4
    (∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ)) ∂P)
    (∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (Mτ n ω : ℂ)) ∂P)
    (∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (Vmin ω : ℂ)) ∂P)
    (∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)) ∂P)
  rw [hcf_lhs, hcf_rhs, dist_eq_norm, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hP_F_pos.le]
  have hlt_mul : dist (∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ)) ∂P)
      (∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)) ∂P) < ε * P.real F := by
    have hεP : 0 < ε * P.real F := mul_pos hε hP_F_pos
    linarith
  rw [← dist_eq_norm]
  calc (P.real F)⁻¹ * dist (∫ ω in F, Complex.exp (Complex.I * (θ : ℂ) * (M_n n ω : ℂ)) ∂P)
        (∫ ω in F, Complex.exp (-((θ : ℂ) ^ 2 / 2) * (V ω : ℂ)) ∂P)
      < (P.real F)⁻¹ * (ε * P.real F) := mul_lt_mul_of_pos_left hlt_mul (inv_pos.mpr hP_F_pos)
    _ = ε := by field_simp [hP_F_pos.ne']

/-- **Univariate $\mathcal{F}^W_T$-stable martingale CLT for global $L^2$ Brownian Itô integrals**:
specialization of `tendstoStablyKernel_localItoIntegral_of_quadVar_covariation_tendsto` to
`BrownianIntegrable` integrands and `hW.itoIntegral`. -/
theorem tendstoStablyKernel_itoIntegral_of_quadVar_covariation_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℕ → ℝ≥0 → Ω → ℝ} (hH : ∀ n, BrownianIntegrable ℱ P (H n))
    (T : ℝ≥0) {V : Ω → ℝ}
    (hV_m : Measurable[Filtration.natural W
      (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T] V)
    (hV_nn : ∀ ω, 0 ≤ V ω)
    (hQ : TendstoInMeasure P (fun n ↦ itoQuadVar (H n) T) atTop V)
    (hcov : ∀ t ≤ T, TendstoInMeasure P (fun n ↦ itoCovariation (H n) 1 t) atTop 0) :
    TendstoStablyKernel (fun n ω ↦ hW.itoIntegral (H n) T ω) atTop
      (fun ω ↦ gaussianReal 0 (NNReal.mk (V ω) (hV_nn ω)))
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable) T) P :=
  (tendstoStablyKernel_localItoIntegral_of_quadVar_covariation_tendsto hW hc
    (fun n ↦ (hH n).locallyBrownianIntegrable) T hV_m hV_nn hQ hcov).congr
    fun n ↦ (hW.localItoIntegral_eq_itoIntegral_indist hc (hH n)).ae_eq_eval T

end UnivariateStableCLT

end ProbabilityTheory

end
end

