module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Open-Domain Vector `C²` Itô Formulas and Exponential-Drift Multiplier Rule

This module builds on the global finite-dimensional vector `C²` Itô formula in `VectorIto` to
establish:

1. **Open-domain vector chain-rule local Brownian integrability**:
   `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_on`, using `U.indicator` on an open
   subset `U ⊆ EuclideanSpace ℝ d`.
2. **Open-domain `ContDiffOn ℝ 2` vector Itô formulas**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_vector` and
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_vector_predictable`,
   proved via compact exhaustion of `U` and global `C²` extensions.
3. **Exponential-drift integrating-factor multiplier rules**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_exp_drift_mul_multiSemimartingale`
   and the predictable variant `ito_formula_exp_drift_mul_multiSemimartingale_predictable`,
   yielding the pathwise Itô identity for `t ↦ Real.exp (A t) * U t` where `A` is an adapted
   continuous finite-variation integral and `U` is a multi-Brownian continuous semimartingale.

## Main declarations

* `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_on`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_vector`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiffOn_vector_predictable`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_exp_drift_mul_multiSemimartingale`,
  `IsFilteredIndepPreBrownian.ito_formula_exp_drift_mul_multiSemimartingale_predictable`.

## References

* Yunian Pan, Tao Li, Quanyan Zhu, *A Unified Variational Design of Predictive Mirror Descent in
  Convex Games under Stochastic Feedback*, arXiv:2606.01729 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Open-domain vector `C²` Itô formulas -/

section OpenDomainVectorIto

private lemma fderiv_euclidean_eq_sum' {d : Type*} [Fintype d] [DecidableEq d]
    (L : EuclideanSpace ℝ d →L[ℝ] ℝ) (v : EuclideanSpace ℝ d) :
    L v = ∑ j : d, L (EuclideanSpace.single j (1 : ℝ)) * v.ofLp j := by
  have hv : v = ∑ j : d, (v.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma measurable_indicator_of_isOpen_continuousOn_vec {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {V : Set E}
    (hV : IsOpen V) {g : E → ℝ} (hg : ContinuousOn g V) : Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_predictable_Iic_prod_vec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma locallyBrownianIntegrable_vec_continuousOn_mul_on
    {Ω E : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace.IsCompletelyMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} {σ : ℝ≥0 → Ω → ℝ} {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContinuousOn g U) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator g (predictableLeftSample X s ω) * σ s ω) s) := by
  classical
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  let H (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦ U.indicator g (predictableLeftSample X s ω)) s
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ U.indicator g (predictableLeftSample X p.1 p.2)) :=
      (((measurable_indicator_of_isOpen_continuousOn_vec hU hg).comp
        hpredX.measurable).stronglyMeasurable)
    have hH_eq : Function.uncurry H = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ U.indicator g (predictableLeftSample X p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, H, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [hH_eq]; exact hsm.indicator (measurableSet_predictable_Iic_prod_vec ℱ T)
  have hprod_eq : (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator g (predictableLeftSample X s ω) * σ s ω) s) =
      fun s ω ↦ H s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [H, hs]
  rw [hprod_eq]; refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hX_mem, hσ.ae_memLp] with ω hcX hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hg.comp hcX.continuousOn fun s hs ↦ hmemω s hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      using hσlp S
  refine (hmem'.const_mul C).mono
    (((hH_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [H]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs),
      predictableLeftSample_eq_of_continuous hcX s, indicator_of_mem (hmemω s hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

private lemma locallyBrownianIntegrable_finsetSum' {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ ∑ i : ι, H i s ω) := by
  classical
  have hsub (S : Finset ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ ∑ i ∈ S, H i s ω) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hH a).add ih
  exact hsub Finset.univ

namespace ProbabilityTheory

/-- Chain-rule local Brownian integrability for the Fréchet derivative of an open-domain
`ContDiffOn ℝ 2 F U` function (`IsOpen U`) truncated to `[0, T]` and `U` via indicators. -/
theorem locallyBrownianIntegrable_fderiv_comp_on
    {d Ω : Type*} [Fintype d] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X σ : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    {U : Set (EuclideanSpace ℝ d)} (hU : IsOpen U) {F : EuclideanSpace ℝ d → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {T : ℝ≥0} (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ s ω).ofLp j)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator (fun z ↦ fderiv ℝ F z (σ s ω))
        (predictableLeftSample X s ω)) s) := by
  classical
  have heq : (fun s ω ↦ (Iic T).indicator
        (fun _ ↦ U.indicator (fun z ↦ fderiv ℝ F z (σ s ω))
          (predictableLeftSample X s ω)) s) =
      fun s ω ↦ ∑ j : d, (Iic T).indicator (fun _ ↦
        U.indicator (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ)))
          (predictableLeftSample X s ω) * (σ s ω).ofLp j) s := by
    ext s ω; by_cases hs : s ≤ T
    · simp only [indicator_of_mem (show s ∈ Iic T from hs)]
      by_cases hx : predictableLeftSample X s ω ∈ U
      · simp only [indicator_of_mem hx]
        exact fderiv_euclidean_eq_sum' _ _
      · simp only [indicator_of_notMem hx, zero_mul, Finset.sum_const_zero]
    · simp [indicator_of_notMem (show s ∉ Iic T from hs)]
  rw [heq]
  refine locallyBrownianIntegrable_finsetSum' fun j ↦ ?_
  have hcont_j : ContinuousOn (fun z : EuclideanSpace ℝ d ↦
      fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) U := by
    have hfd_cont : ContinuousOn (fderivWithin ℝ F U) U :=
      (hF.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num)).continuousOn
    have hcon := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hfd_cont
    exact hcon.congr fun z hz ↦ by
      dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [fderivWithin_of_isOpen hU hz]
  exact locallyBrownianIntegrable_vec_continuousOn_mul_on hU hcont_j hX_ad hX_cont hX_mem (hσ j)

end ProbabilityTheory

private lemma localItoIntegral_fderiv_indicator_eq_of_eqOn_open
    {d Ω : Type*} [Fintype d] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X σ_k : ℝ≥0 → Ω → EuclideanSpace ℝ d} {U V : Set (EuclideanSpace ℝ d)}
    (hV_open : IsOpen V) (hV_sub : V ⊆ U) {F g : EuclideanSpace ℝ d → ℝ}
    (hg_c2 : ContDiff ℝ 2 g) (hg_eq : ∀ z ∈ V, g z = F z) {T t : ℝ≥0} (ht : t ≤ T)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hHF : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Iic T).indicator
      (fun _ ↦ U.indicator (fun z ↦ fderiv ℝ F z (σ_k s ω'))
        (predictableLeftSample X s ω')) s))
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ_k s ω).ofLp j)) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, X s ω ∈ V) →
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (fun z ↦ fderiv ℝ F z (σ_k s ω'))
          (predictableLeftSample X s ω')) s) t ω =
      hW.localItoIntegral
        (fun s ω' ↦ fderiv ℝ g (predictableLeftSample X s ω') (σ_k s ω')) t ω := by
  have hHg := locallyBrownianIntegrable_fderiv_comp hg_c2 hX_ad hX_cont hσ
  filter_upwards [hX_cont, (hW.localItoIntegral_sub_indist hcW hHF hHg).ae_eq_eval t,
    hW.localItoIntegral_eq_zero_on_event_ae hcW (hHF.sub hHg) t] with ω hcX hsub hzero hmemV
  have h0 : hW.localItoIntegral ((fun s ω' ↦ (Iic T).indicator (fun _ ↦
      U.indicator (fun z ↦ fderiv ℝ F z (σ_k s ω'))
        (predictableLeftSample X s ω')) s) -
      fun s ω' ↦ fderiv ℝ g (predictableLeftSample X s ω') (σ_k s ω')) t ω = 0 :=
    hzero fun s hs ↦ by
      have hsT : s ∈ Iic T := hs.2.trans ht
      have hxV : X s ω ∈ V := hmemV s hsT
      have hev : g =ᶠ[𝓝 (X s ω)] F := Filter.eventually_of_mem (hV_open.mem_nhds hxV) hg_eq
      simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
        indicator_of_mem hsT, indicator_of_mem (hV_sub hxV), hev.fderiv_eq, sub_self]
  dsimp only [Pi.sub_apply] at hsub; linarith

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section OpenDomainVectorItoPublic

variable {d κ Ω : Type*} [Fintype d] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}

/-- **Open-domain vector `C²` Itô formula (`ContDiffOn ℝ 2 F U`, `IsOpen U`)** for
finite-dimensional continuous Brownian semimartingales on a raw filtration `ℱ`: simultaneous
`P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_contDiffOn_vector
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {U : Set (EuclideanSpace ℝ d)} (hU : IsOpen U) {F : EuclideanSpace ℝ d → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} {σ : κ → ℝ≥0 → Ω → EuclideanSpace ℝ d}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j))
    (hb : ∀ j, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s ω).ofLp j) (Iic T) nnvolume)
    (hX : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp j = (X 0 ω).ofLp j +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
      ∫ s in Iic t, (b s ω).ofLp j ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB (fun k s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (fun z ↦ fderiv ℝ F z (σ k s ω'))
          (predictableLeftSample X s ω')) s) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
  have hHF (k : κ) := locallyBrownianIntegrable_fderiv_comp_on hU hF hX_ad hX_cont hX_mem (hσ k)
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
    (isCompact_closure_openExhaustion U n) (closure_openExhaustion_subset hU n) hF
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hcont_F : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F (X t ω) - F (X 0 ω)) (Icc 0 T) := by
    filter_upwards [hX_cont, hX_mem] with _ hcX hmem
    exact (hF.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub
      continuousOn_const
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ fderiv ℝ F (X s ω) (b s ω) +
      (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hX_mem, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ (hσ k j).ae_memLp]
      with ω hcX hmem hbω hσlp
    obtain ⟨W, g, hW_open, hKW, _, hg_c2, hgeq⟩ := exists_contDiff_two_eq_on_open_nhds_of_isCompact
      hU ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image_of_continuousOn hcX.continuousOn)
      (fun _ ⟨s, hs, hxs⟩ ↦ hxs ▸ hmem s hs.2) hF
    refine (integrableOn_vector_ito_drift hg_c2 hcX hbω fun k j ↦ by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
        using hσlp k j T).congr_fun
      (fun s hs ↦ ?_) measurableSet_Iic
    have hxW : X s ω ∈ W := hKW ⟨s, ⟨zero_le, hs⟩, rfl⟩
    have hev : g =ᶠ[𝓝 (X s ω)] F := Filter.eventually_of_mem (hW_open.mem_nhds hxW) hgeq
    dsimp only
    rw [hev.fderiv_eq, hev.fderiv.fderiv_eq]
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB (fun k s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (fun z ↦ fderiv ℝ F z (σ k s ω'))
          (predictableLeftSample X s ω')) s) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem, ae_all_iff.mpr fun n ↦
        hB.ito_formula_contDiff_vector hcB (hgn_c2 n) hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
        localItoIntegral_fderiv_indicator_eq_of_eqOn_open (hB.coord_isFilteredPreBrownianReal k)
          (hcB k) (hWn_open n) (hWn_sub n) (hgn_c2 n) (hgn_eq n) ht hX_ad hX_cont (hHF k)
          (fun j ↦ hσ k j)] with ω hcX hmem hgn_ito hloc
    have hK_cpct : IsCompact ((fun s ↦ X s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn hcX.continuousOn
    obtain ⟨S_fin, hS_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion U)
      (isOpen_openExhaustion U) fun p ⟨s, hs, hps⟩ ↦
        Set.mem_iUnion.mpr (hps ▸ mem_openExhaustion_eventually hU (hmem s hs.2))
    let n := S_fin.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : X s ω ∈ W_n n := by
      obtain ⟨k, hkS, hpk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion U
        (Finset.le_sup (f := id) hkS) hpk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le)] at h1
    have hI_eq : multiLocalItoIntegral hB (fun k s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (fun z ↦ fderiv ℝ F z (σ k s ω'))
          (predictableLeftSample X s ω')) s) t ω =
        multiLocalItoIntegral hB
          (fun k s ω' ↦ fderiv ℝ (g_n n) (predictableLeftSample X s ω') (σ k s ω')) t ω := by
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hloc n k hmemW
    rw [h1, hI_eq]; congr 1
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hev : g_n n =ᶠ[𝓝 (X s ω)] F :=
      Filter.eventually_of_mem ((hWn_open n).mem_nhds (hmemW s (hs.trans ht))) (hgn_eq n)
    rw [hev.fderiv_eq, hev.fderiv.fderiv_eq]
  exact ae_forall_Iic_of_rat_and_T hcont_F
    (ae_continuousOn_vector_ito_rhs (hB.ae_continuous_multiLocalItoIntegral hcB hHF) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le) fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiffOn_vector` where `X` appears
directly inside `multiLocalItoIntegral`. -/
theorem ito_formula_contDiffOn_vector_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {U : Set (EuclideanSpace ℝ d)} (hU : IsOpen U) {F : EuclideanSpace ℝ d → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d} {σ : κ → ℝ≥0 → Ω → EuclideanSpace ℝ d}
    {b : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U)
    (hσ : ∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j))
    (hb : ∀ j, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s ω).ofLp j) (Iic T) nnvolume)
    (hX : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp j = (X 0 ω).ofLp j +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
      ∫ s in Iic t, (b s ω).ofLp j ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB (fun k s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (fun z ↦ fderiv ℝ F z (σ k s ω')) (X s ω')) s) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume := by
  classical
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hcongr (k : κ) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦ U.indicator (fun z ↦ fderiv ℝ F z (σ k s ω'))
          (predictableLeftSample X s ω')) s) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦ U.indicator (fun z ↦ fderiv ℝ F z (σ k s ω'))
          (X s ω')) s) := by
    have hsm : IsStronglyPredictable ℱ (fun s ω' ↦ (Iic T).indicator
        (fun _ ↦ U.indicator (fun z ↦ fderiv ℝ F z (σ k s ω')) (X s ω')) s) := by
      have heq : (fun s ω' ↦ (Iic T).indicator (fun _ ↦ U.indicator
            (fun z ↦ fderiv ℝ F z (σ k s ω')) (X s ω')) s) =
          fun s ω' ↦ ∑ j : d, (Iic T).indicator (fun _ ↦
            U.indicator (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) (X s ω') *
              (σ k s ω').ofLp j) s := by
        ext s ω'; by_cases hs : s ≤ T
        · simp only [indicator_of_mem (show s ∈ Iic T from hs)]
          by_cases hx : X s ω' ∈ U
          · simp only [indicator_of_mem hx]
            exact fderiv_euclidean_eq_sum' (fderiv ℝ F (X s ω')) (σ k s ω')
          · simp [indicator_of_notMem hx]
        · simp [indicator_of_notMem (show s ∉ Iic T from hs)]
      rw [heq]
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hc : ContinuousOn (fun z : EuclideanSpace ℝ d ↦
          fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) U := by
        have hcon := (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn
          (hF.fderivWithin hU.uniqueDiffOn (m := 1) (by norm_num)).continuousOn
        exact hcon.congr fun z hz ↦ by
          dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
          rw [fderivWithin_of_isOpen hU hz]
      have hsm1 : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ U.indicator
          (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) (X p.1 p.2) *
          (σ k p.1 p.2).ofLp j) :=
        (((measurable_indicator_of_isOpen_continuousOn_vec hU hc).comp
          hX_pred.measurable).stronglyMeasurable).mul (hσ k j).isStronglyPredictable
      have heq_u : (fun p : ℝ≥0 × Ω ↦ (Iic T).indicator (fun _ ↦ U.indicator
          (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) (X p.1 p.2) *
          (σ k p.1 p.2).ofLp j) p.1) =
          (Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ U.indicator
            (fun z ↦ fderiv ℝ F z (EuclideanSpace.single j (1 : ℝ))) (X p.1 p.2) *
            (σ k p.1 p.2).ofLp j) := by
        ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [hs]
      rw [heq_u]; exact hsm1.indicator (measurableSet_predictable_Iic_prod_vec ℱ T)
    exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      (locallyBrownianIntegrable_fderiv_comp_on hU hF hX_ad hX_cont hX_mem (hσ k)) hsm fun _ ↦
        hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
          rw [predictableLeftSample_eq_of_continuous hcX s]
  filter_upwards [hB.ito_formula_contDiffOn_vector hcB hU hF hX_ad hX_cont hX_mem hσ hb hX,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  rw [hito t ht]; congr 1
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ heq k t

end OpenDomainVectorItoPublic

/-! ### Section 2: Exponential-drift integrating-factor multiplier rules -/

section ExponentialDriftMultiplier

variable {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}

/-- **Exponential-drift integrating-factor multiplier rule** for multi-Brownian continuous
semimartingales on a raw filtration `ℱ`: for `A t = A 0 + ∫_{(0, t]} a_s ds` and
`U t = U 0 + multiLocalItoIntegral hB η t + ∫_{(0, t]} b_s ds`,
`exp (A t) * U t - exp (A 0) * U 0` equals
`multiLocalItoIntegral hB (k ↦ exp (predictableLeftSample A) * η k) t` plus
`∫_{(0, t]} exp (A s) * (a s * U s + b s) ds` simultaneously for all `t ≤ T`. -/
theorem ito_formula_exp_drift_mul_multiSemimartingale
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {A U a b : ℝ≥0 → Ω → ℝ} {η : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hA_ad : Adapted ℱ A) (hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω))
    (hU_ad : Adapted ℱ U) (hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω))
    (hη : ∀ k, LocallyBrownianIntegrable ℱ P (η k))
    (ha : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ a s ω) (Iic T) nnvolume)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hA : ∀ᵐ ω ∂P, ∀ t ≤ T, A t ω = A 0 ω + ∫ s in Iic t, a s ω ∂nnvolume)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ T,
      U t ω = U 0 ω + multiLocalItoIntegral hB η t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Real.exp (A t ω) * U t ω - Real.exp (A 0 ω) * U 0 ω =
      multiLocalItoIntegral hB
        (fun k s ω' ↦ Real.exp (predictableLeftSample A s ω') * η k s ω') t ω +
      ∫ s in Iic t, Real.exp (A s ω) * (a s ω * U s ω + b s ω) ∂nnvolume := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Real.exp (L0 p) * L1 p
  have hF : ContDiff ℝ 2 F := (Real.contDiff_exp.comp L0.contDiff).mul L1.contDiff
  have hfd (p v : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ F p v =
      Real.exp (p.ofLp 0) * p.ofLp 1 * v.ofLp 0 + Real.exp (p.ofLp 0) * v.ofLp 1 := by
    have hf := ((L0.hasFDerivAt (x := p)).exp.mul (L1.hasFDerivAt (x := p))).fderiv
    rw [show F = (fun q ↦ Real.exp (L0 q)) * (L1 : EuclideanSpace ℝ (Fin 2) → ℝ) from rfl,
      hf, add_apply, smul_apply, smul_apply, smul_apply]
    change Real.exp (p.ofLp 0) • v.ofLp 1 + p.ofLp 1 • (Real.exp (p.ofLp 0) • v.ofLp 0) = _
    simp only [smul_eq_mul]; ring
  have hfd2 (p v : EuclideanSpace ℝ (Fin 2)) (hv0 : v.ofLp 0 = 0) :
      fderiv ℝ (fderiv ℝ F) p v v = 0 := by
    have hev : (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ F q v) =
        fun q ↦ Real.exp (L0 q) * v.ofLp 1 := by
      ext q; rw [hfd q v, hv0, mul_zero, zero_add]; rfl
    have hcomp : HasFDerivAt (fun q ↦ fderiv ℝ F q v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
        ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
    have hcomp2 : HasFDerivAt (fun q ↦ Real.exp (L0 q) * v.ofLp 1)
        (v.ofLp 1 • (Real.exp (L0 p) • L0)) p :=
      ((L0.hasFDerivAt (x := p)).exp.mul (hasFDerivAt_const (v.ofLp 1) p)).congr_fderiv
        (by ext w; simp)
    rw [hev] at hcomp
    have h0 := congrArg (fun φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ φ v) (hcomp.unique hcomp2)
    simpa [L0, hv0] using h0
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ WithLp.toLp 2 ![A t ω, U t ω]
  let σ : κ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun k t ω ↦ WithLp.toLp 2 ![0, η k t ω]
  let bZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ WithLp.toLp 2 ![a t ω, b t ω]
  have hZ_ad : Adapted ℱ Z := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact hA_ad t; exact hU_ad t])
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := by
    filter_upwards [hA_cont, hU_cont] with ω hcA hcU
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact hcA; exact hcU])
  have hσ_loc (k : κ) (j : Fin 2) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j) := by
    fin_cases j
    · exact ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩
    · exact hη k
  have hbZ (j : Fin 2) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (bZ s ω).ofLp j) (Iic T) nnvolume := by
    fin_cases j <;> [exact ha; exact hb]
  have hZ_eq (j : Fin 2) : ∀ᵐ ω ∂P, ∀ t ≤ T, (Z t ω).ofLp j = (Z 0 ω).ofLp j +
      multiLocalItoIntegral hB (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
      ∫ s in Iic t, (bZ s ω).ofLp j ∂nnvolume := by
    fin_cases j
    · filter_upwards [hA, ae_all_iff.mpr fun k ↦
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hcB k)]
        with ω hAω h0 t ht
      have hsum0 : multiLocalItoIntegral hB (fun k s ω' ↦ (σ k s ω').ofLp ⟨0, by decide⟩) t ω =
          0 := by
        simp only [multiLocalItoIntegral_apply]
        exact Finset.sum_eq_zero fun k _ ↦ h0 k t
      rw [hsum0, add_zero]
      exact hAω t ht
    · exact hU
  have hcongr (k : κ) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample Z s ω') (σ k s ω')) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ Real.exp (predictableLeftSample A s ω') * η k s ω') := by
    have hsm : IsStronglyPredictable ℱ
        (fun s ω' ↦ Real.exp (predictableLeftSample A s ω') * η k s ω') := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (Real.continuous_exp.stronglyMeasurable.comp_measurable
        (isStronglyPredictable_predictableLeftSample
          fun t ↦ (hA_ad t).stronglyMeasurable).measurable).mul (hη k).isStronglyPredictable
    exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      (locallyBrownianIntegrable_fderiv_comp hF hZ_ad hZ_cont (hσ_loc k)) hsm fun _ ↦ by
        filter_upwards [hZ_cont, hA_cont] with ω hcZ hcA
        refine .of_forall fun s ↦ ?_
        rw [predictableLeftSample_eq_of_continuous hcZ s,
          predictableLeftSample_eq_of_continuous hcA s, hfd]
        simp [Z, σ]
  filter_upwards [hB.ito_formula_contDiff_vector hcB hF hZ_ad hZ_cont hσ_loc hbZ hZ_eq,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  have h1 := hito t ht
  have hI_eq : multiLocalItoIntegral hB
      (fun k s ω' ↦ fderiv ℝ F (predictableLeftSample Z s ω') (σ k s ω')) t ω =
      multiLocalItoIntegral hB
        (fun k s ω' ↦ Real.exp (predictableLeftSample A s ω') * η k s ω') t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun k _ ↦ heq k t
  have hF_eval (s : ℝ≥0) : F (Z s ω) = Real.exp (A s ω) * U s ω := rfl
  have hdrift_eq : ∫ s in Iic t, (fderiv ℝ F (Z s ω) (bZ s ω) +
      (1 / 2) * ∑ k : κ, fderiv ℝ (fderiv ℝ F) (Z s ω) (σ k s ω) (σ k s ω)) ∂nnvolume =
      ∫ s in Iic t, Real.exp (A s ω) * (a s ω * U s ω + b s ω) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
      rw [hfd, Finset.sum_eq_zero (fun k _ ↦ hfd2 _ _ rfl), mul_zero, add_zero]
      simp only [Z, bZ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rwa [hF_eval t, hF_eval 0, hI_eq, hdrift_eq] at h1

/-- Strongly predictable specialization of `ito_formula_exp_drift_mul_multiSemimartingale` when
`A` is strongly predictable, so `A s ω'` appears directly inside `multiLocalItoIntegral`. -/
theorem ito_formula_exp_drift_mul_multiSemimartingale_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {A U a b : ℝ≥0 → Ω → ℝ} {η : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hA_pred : IsStronglyPredictable ℱ A) (hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω))
    (hU_ad : Adapted ℱ U) (hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω))
    (hη : ∀ k, LocallyBrownianIntegrable ℱ P (η k))
    (ha : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ a s ω) (Iic T) nnvolume)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hA : ∀ᵐ ω ∂P, ∀ t ≤ T, A t ω = A 0 ω + ∫ s in Iic t, a s ω ∂nnvolume)
    (hU : ∀ᵐ ω ∂P, ∀ t ≤ T,
      U t ω = U 0 ω + multiLocalItoIntegral hB η t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Real.exp (A t ω) * U t ω - Real.exp (A 0 ω) * U 0 ω =
      multiLocalItoIntegral hB (fun k s ω' ↦ Real.exp (A s ω') * η k s ω') t ω +
      ∫ s in Iic t, Real.exp (A s ω) * (a s ω * U s ω + b s ω) ∂nnvolume := by
  have hA_ad : Adapted ℱ A := fun t ↦ (hA_pred.stronglyAdapted t).measurable
  have hcongr (k : κ) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ Real.exp (predictableLeftSample A s ω') * η k s ω') ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ Real.exp (A s ω') * η k s ω') := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm1 : LocallyBrownianIntegrable ℱ P
        (fun s ω' ↦ Real.exp (predictableLeftSample A s ω') * η k s ω') :=
      (hη k).mul_continuous_predictable
        (Real.continuous_exp.stronglyMeasurable.comp_measurable
          (isStronglyPredictable_predictableLeftSample
            fun t ↦ (hA_ad t).stronglyMeasurable).measurable)
        (hA_cont.mono fun _ hcA ↦ (Real.continuous_exp.comp hcA).congr fun s ↦ by
          dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcA s])
    have hsm2 : IsStronglyPredictable ℱ (fun s ω' ↦ Real.exp (A s ω') * η k s ω') :=
      (Real.continuous_exp.stronglyMeasurable.comp_measurable hA_pred.measurable).mul
        (hη k).isStronglyPredictable
    exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k) hsm1 hsm2
      fun _ ↦ hA_cont.mono fun _ hcA ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hcA s]
  filter_upwards [hB.ito_formula_exp_drift_mul_multiSemimartingale hcB hA_ad hA_cont
    hU_ad hU_cont hη ha hb hA hU, ae_all_iff.mpr hcongr] with ω hito heq t ht
  rw [hito t ht]; congr 1
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ heq k t

end ExponentialDriftMultiplier

end ProbabilityTheory.IsFilteredIndepPreBrownian

end OpenDomainVectorIto

end
end
