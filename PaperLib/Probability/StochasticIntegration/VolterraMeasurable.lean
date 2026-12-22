module

public import PaperLib.Probability.StochasticIntegration.EuclideanIntegral

import PaperLib.Probability.LinearQuadraticGaussian.NonAnticipatingL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive

/-!
# Predictable Versions of Progressive Processes and Parametric Volterra Integrals

Establishes two foundational measurability bridges required for stochastic Volterra integral
equations (SVIEs) driven by Brownian motion and compensated Poisson random measures on general
filtered probability spaces (without completion or right-continuity hypotheses on the filtration):

1. **Predictable versions of Banach-valued strongly progressive processes**:
   `MeasureTheory.IsStronglyProgressive.exists_isStronglyPredictable_ae_eq_timeMeasure` restricts
   the global `(nnvolume.prod P)`-a.e. Steklov predictable modification from
   `PaperLib.Probability.LinearQuadraticGaussian.NonAnticipatingL2` to every finite horizon
   measure `(timeMeasure T).prod P`.
2. **Volterra measurability and abstract progressive lifting**:
   * **Bochner Lebesgue Volterra integral**:
     `ProbabilityTheory.isStronglyProgressive_volterraBochnerIntegral` proves that
     `(t, ω) ↦ ∫ s in Set.Ioc 0 t, F t s ω ∂TauCeti.nnvolume` is strongly `ℱ`-progressive whenever
     `F` is causal-jointly strongly measurable on `Set.Iic T × (Set.Iic T × Ω)` for all `T`.
   * **Horizon-truncated integrability**: `brownianIntegrable_ite_le_of_memLp`,
     `euclideanBrownianIntegrable_ite_le_of_memLp`,
     `isCompensatedPoissonIntegrable_ite_le_of_memLp`, and
     `isEuclideanCompensatedPoissonIntegrable_ite_le_of_memLp` extend finite-horizon `L²`
     predictable integrands by `0` after time `t` to global integrands.
   * **Abstract `π`-`λ` progressive lifting**:
     `ProbabilityTheory.exists_global_progressive_of_rect` lifts any linear `L²`-bounded
     integral operator on a countably spanning generating `π`-system to a globally strongly
     `ℱ`-progressive process via bounded simple approximations, Borel error-threshold selection,
     and countable horizon gluing.

## Main declarations

* `MeasureTheory.IsStronglyProgressive.exists_isStronglyPredictable_ae_eq_timeMeasure`,
  `MeasureTheory.IsStronglyProgressive.exists_isStronglyPredictable_ae_eq_euclideanSpace`.
* `ProbabilityTheory.isStronglyProgressive_volterraBochnerIntegral`,
  `ProbabilityTheory.brownianIntegrable_ite_le_of_memLp`,
  `ProbabilityTheory.euclideanBrownianIntegrable_ite_le_of_memLp`,
  `ProbabilityTheory.isCompensatedPoissonIntegrable_ite_le_of_memLp`,
  `ProbabilityTheory.isEuclideanCompensatedPoissonIntegrable_ite_le_of_memLp`.
* `ProbabilityTheory.exists_global_progressive_of_rect`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Part 1: Strongly predictable versions of strongly progressive Banach-valued processes -/

namespace MeasureTheory

section PredictableVersion

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Predictable version of a Banach-valued strongly progressive process on finite horizons.**
Every strongly progressive process `X : ℝ≥0 → Ω → E` into a real Banach space `E` on a filtered
`σ`-finite space `(Ω, ℱ, P)` admits a single horizon-independent strongly predictable process `V`
such that `Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry X` for every `T : ℝ≥0`. -/
theorem IsStronglyProgressive.exists_isStronglyPredictable_ae_eq_timeMeasure [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive ℱ X) :
    ∃ V : ℝ≥0 → Ω → E, IsStronglyPredictable ℱ V ∧
      ∀ T : ℝ≥0, Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
        Function.uncurry X := by
  obtain ⟨V, hV_pred, -, hV_ae⟩ := hX.exists_isStronglyPredictable_ae_eq_prod P
  refine ⟨V, hV_pred, fun T ↦ ae_mono (Measure.prod_mono ?_ le_rfl) hV_ae⟩
  rw [timeMeasure_def, TauCeti.nnvolume_def]
  exact Measure.restrict_le_self

/-- Euclidean-space specialization of
`IsStronglyProgressive.exists_isStronglyPredictable_ae_eq_timeMeasure`. -/
theorem IsStronglyProgressive.exists_isStronglyPredictable_ae_eq_euclideanSpace
    {ι : Type*} [Finite ι] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : IsStronglyProgressive ℱ X) :
    ∃ V : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsStronglyPredictable ℱ V ∧
      ∀ T : ℝ≥0, Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
        Function.uncurry X := by
  let _ := Fintype.ofFinite ι
  exact hX.exists_isStronglyPredictable_ae_eq_timeMeasure

end PredictableVersion

end MeasureTheory

/-! ### Part 2: Bochner Lebesgue Volterra progressive measurability & truncated integrability -/

namespace ProbabilityTheory

section BochnerAndTruncatedIntegrability

variable {Ω Z E ι : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Z]

/-- **Progressive measurability of parametric Bochner Lebesgue Volterra integrals.**
If for every finite horizon `T : ℝ≥0` the causal kernel
`(p, q) ↦ if q.1 ≤ p then F p.1 q.1.1 q.2 else 0` on `Set.Iic T × (Set.Iic T × Ω)` is strongly
measurable with respect to `ℬ(Iic T) ⊗ (ℬ(Iic T) ⊗ ℱ T)`, then the parametric Volterra integral
`(t, ω) ↦ ∫ s in Set.Ioc 0 t, F t s ω ∂TauCeti.nnvolume` is strongly `ℱ`-progressive (without any
integrability assumption, using Bochner's convention `0` outside the integrable locus). -/
theorem isStronglyProgressive_volterraBochnerIntegral
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ}
    {F : ℝ≥0 → ℝ≥0 → Ω → E}
    (hF : ∀ T : ℝ≥0, StronglyMeasurable[(inferInstance : MeasurableSpace (Set.Iic T)).prod
        ((inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T))]
      (fun r : Set.Iic T × (Set.Iic T × Ω) ↦
        if r.2.1.val ≤ r.1.val then F r.1.val r.2.1.val r.2.2 else 0)) :
    IsStronglyProgressive ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, F t s ω ∂TauCeti.nnvolume) := by
  intro T
  let μT : Measure (Set.Iic T) :=
    (TauCeti.nnvolume.restrict (Set.Iic T)).comap (Subtype.val : Set.Iic T → ℝ≥0)
  have _ : IsFiniteMeasure μT := ⟨by
    rw [(MeasurableEmbedding.subtypeVal measurableSet_Iic).comap_apply, Set.image_univ,
      Subtype.range_coe, Measure.restrict_apply measurableSet_Iic, Set.inter_self,
      TauCeti.nnvolume_Iic]
    exact ENNReal.coe_lt_top⟩
  let K : Set.Iic T × (Set.Iic T × Ω) → E := fun r ↦
    if 0 < r.1.val ∧ r.1.val ≤ r.2.1.val then F r.2.1.val r.1.val r.2.2 else 0
  have heq : (fun q : Set.Iic T × Ω ↦ ∫ s in Set.Ioc 0 q.1.val, F q.1.val s q.2 ∂TauCeti.nnvolume) =
      fun q : Set.Iic T × Ω ↦ ∫ s : Set.Iic T, K (s, q) ∂μT := by
    ext ⟨⟨t, ht⟩, ω⟩
    have hemb : MeasurableEmbedding (Subtype.val : Set.Iic T → ℝ≥0) :=
      MeasurableEmbedding.subtypeVal measurableSet_Iic
    have hmap : Measure.map (Subtype.val : Set.Iic T → ℝ≥0) μT =
        TauCeti.nnvolume.restrict (Set.Iic T) := by
      rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_restrict measurableSet_Iic,
        Set.inter_self]
    have hsub : Set.Ioc 0 t = Set.Ioc 0 t ∩ Set.Iic T :=
      (Set.inter_eq_left (s := Set.Ioc (0 : ℝ≥0) t) (t := Set.Iic T)).mpr
        (fun _ hu ↦ (Set.mem_Ioc.mp hu).2.trans ht) |>.symm
    rw [hsub, ← Measure.restrict_restrict measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← hmap, hemb.integral_map]
    congr 1; ext ⟨s, _⟩
    by_cases hs : 0 < s ∧ s ≤ t <;> simp [K, Set.mem_Ioc, hs]
  rw [heq]
  let : MeasurableSpace (Set.Iic T × Ω) :=
    (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
  have hK_sm : StronglyMeasurable K := by
    let sw : Set.Iic T × (Set.Iic T × Ω) → Set.Iic T × (Set.Iic T × Ω) :=
      fun r ↦ (r.2.1, (r.1, r.2.2))
    have hsw : Measurable[
        (inferInstance : MeasurableSpace (Set.Iic T)).prod
          ((inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)),
        (inferInstance : MeasurableSpace (Set.Iic T)).prod
          ((inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T))] sw := by
      refine Measurable.prodMk (measurable_fst.comp measurable_snd)
        (Measurable.prodMk measurable_fst ?_)
      exact measurable_snd.comp measurable_snd
    have hbase : StronglyMeasurable (fun r : Set.Iic T × (Set.Iic T × Ω) ↦
        if r.1.val ≤ r.2.1.val then F r.2.1.val r.1.val r.2.2 else 0) :=
      (hF T).comp_measurable hsw
    have hm0 : MeasurableSet {r : Set.Iic T × (Set.Iic T × Ω) | (0 : ℝ≥0) < Subtype.val r.1} :=
      (measurableSet_Ioi (a := (0 : ℝ≥0))).preimage
        ((measurable_subtypeVal : Measurable (Subtype.val : Set.Iic T → ℝ≥0)).comp measurable_fst)
    have hind : K = {r : Set.Iic T × (Set.Iic T × Ω) | (0 : ℝ≥0) < Subtype.val r.1}.indicator
        (fun r ↦ if r.1.val ≤ r.2.1.val then F r.2.1.val r.1.val r.2.2 else 0) := by
      ext r
      by_cases h0 : (0 : ℝ≥0) < Subtype.val r.1 <;> by_cases hle : r.1.val ≤
          r.2.1.val <;> simp [K, h0]
    rw [hind]
    exact hbase.indicator hm0
  exact hK_sm.integral_prod_left' (μ := μT)

/-- Extending a finite-horizon `L²((timeMeasure t).prod P)` predictable integrand by `0` after time
`t` yields a globally `BrownianIntegrable` integrand. -/
theorem brownianIntegrable_ite_le_of_memLp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {g : ℝ≥0 → Ω → ℝ} (hg_pred : IsStronglyPredictable ℱ g) (t : ℝ≥0)
    (hg_lp : MemLp (Function.uncurry g) 2 ((TauCeti.Probability.timeMeasure t).prod P)) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then g s ω else 0) := by
  have hS_pred : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ≤ t} :=
    (measurableSet_Iic (a := t)).preimage ℱ.measurable_fst_predictable
  have hind : Function.uncurry (fun s ω ↦ if s ≤ t then g s ω else 0) =
      {p : ℝ≥0 × Ω | p.1 ≤ t}.indicator (Function.uncurry g) := by
    ext ⟨s, ω⟩; by_cases hs : s ≤ t <;> simp [hs]
  refine ⟨by change StronglyMeasurable[ℱ.predictable] _; rw [hind]; exact hg_pred.indicator hS_pred,
    fun S ↦ ?_⟩
  rw [hind, ← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hmS : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hae_ind : ({p : ℝ≥0 × Ω | p.1 ≤ t}.indicator (Function.uncurry g)) =ᵐ[
      (TauCeti.Probability.timeMeasure S).prod P]
      (Set.Ioc 0 t ×ˢ Set.univ).indicator (Function.uncurry g) := by
    have h0 : ((TauCeti.Probability.timeMeasure S).prod P) ({0} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr h0] with ⟨s, ω⟩ hp
    have hs0 : 0 < s := pos_iff_ne_zero.mpr fun h ↦ hp ⟨h, trivial⟩
    by_cases hst : s ≤ t <;> simp [Set.mem_Ioc, hs0, hst]
  refine (MemLp.ae_eq hae_ind.symm ?_)
  rw [memLp_indicator_iff_restrict hmS.nullMeasurableSet, ← Measure.restrict_prod_eq_prod_univ,
    timeMeasure_restrict]
  refine hg_lp.mono_measure (Measure.prod_mono ?_ le_rfl)
  rw [timeMeasure_def, timeMeasure_def]
  exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_left t S)) le_rfl

/-- Vector-valued `EuclideanBrownianIntegrable` version of `brownianIntegrable_ite_le_of_memLp`. -/
theorem euclideanBrownianIntegrable_ite_le_of_memLp [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {g : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hg_pred : IsStronglyPredictable ℱ g) (t : ℝ≥0)
    (hg_lp : MemLp (Function.uncurry g) 2 ((TauCeti.Probability.timeMeasure t).prod P)) :
    EuclideanBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then g s ω else 0) := by
  intro i
  have heq : (fun s ω ↦ (if s ≤ t then g s ω else 0) i) =
      fun s ω ↦ if s ≤ t then g s ω i else 0 := by
    ext s ω; split_ifs <;> simp
  rw [heq]
  have hi_pred : IsStronglyPredictable ℱ (fun s ω ↦ g s ω i) :=
    stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mp hg_pred i
  exact brownianIntegrable_ite_le_of_memLp hi_pred t (memLp_euclideanSpace_iff.mp hg_lp i)

/-- Extending a finite-horizon `L²(((timeMeasure t).prod P).prod ν)` jointly predictable integrand
by `0` after time `t` yields a globally `IsCompensatedPoissonIntegrable` integrand. -/
theorem isCompensatedPoissonIntegrable_ite_le_of_memLp {ℱ : Filtration ℝ≥0 mΩ}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} [SFinite P] {h : ℝ≥0 → Ω → Z → ℝ}
    (hh_sm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ h p.1.1 p.1.2 p.2)) (t : ℝ≥0)
    (hh_lp : MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ h p.1.1 p.1.2 p.2) 2
      (((TauCeti.Probability.timeMeasure t).prod P).prod ν)) :
    IsCompensatedPoissonIntegrable ℱ ν P (fun s ω z ↦ if s ≤ t then h s ω z else 0) := by
  have hS_sm : MeasurableSet[ℱ.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × Z | p.1.1 ≤ t} :=
    (measurableSet_Iic (a := t)).preimage (ℱ.measurable_fst_predictable.comp
      (@measurable_fst _ _ ℱ.predictable (inferInstance : MeasurableSpace Z)))
  have hind : (fun p : (ℝ≥0 × Ω) × Z ↦ if p.1.1 ≤ t then h p.1.1 p.1.2 p.2 else 0) =
      {p : (ℝ≥0 × Ω) × Z | p.1.1 ≤ t}.indicator (fun p ↦ h p.1.1 p.1.2 p.2) := by
    ext p; by_cases hp : p.1.1 ≤ t <;> simp [hp]
  refine ⟨by rw [hind]; exact hh_sm.indicator hS_sm, fun S ↦ ?_⟩
  rw [hind]
  have hmS : MeasurableSet (((Set.Ioc 0 t ×ˢ (Set.univ : Set Ω)) ×ˢ (Set.univ : Set Z))) :=
    (measurableSet_Ioc.prod MeasurableSet.univ).prod MeasurableSet.univ
  have hae_ind : ({p : (ℝ≥0 × Ω) × Z | p.1.1 ≤ t}.indicator (fun p ↦ h p.1.1 p.1.2 p.2)) =ᵐ[
      ((TauCeti.Probability.timeMeasure S).prod P).prod ν]
      ((Set.Ioc 0 t ×ˢ Set.univ) ×ˢ Set.univ).indicator (fun p ↦ h p.1.1 p.1.2 p.2) := by
    have h0 : (((TauCeti.Probability.timeMeasure S).prod P).prod ν)
        (({0} ×ˢ Set.univ) ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, Measure.prod_prod, timeMeasure_singleton_zero, zero_mul, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr h0] with p hp
    have hs0 : 0 < p.1.1 := pos_iff_ne_zero.mpr fun hz ↦ hp ⟨⟨hz, trivial⟩, trivial⟩
    by_cases hst : p.1.1 ≤ t <;> simp [Set.mem_Ioc, hs0, hst]
  refine MemLp.ae_eq hae_ind.symm ?_
  rw [memLp_indicator_iff_restrict hmS.nullMeasurableSet, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.restrict_prod_eq_prod_univ, timeMeasure_restrict]
  refine hh_lp.mono_measure (Measure.prod_mono (Measure.prod_mono ?_ le_rfl) le_rfl)
  rw [timeMeasure_def, timeMeasure_def]
  exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_left t S)) le_rfl

/-- Vector-valued `IsEuclideanCompensatedPoissonIntegrable` version of
`isCompensatedPoissonIntegrable_ite_le_of_memLp`. -/
theorem isEuclideanCompensatedPoissonIntegrable_ite_le_of_memLp [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z} [SFinite ν] {P : Measure Ω} [SFinite P]
    {h : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι}
    (hh_sm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ h p.1.1 p.1.2 p.2)) (t : ℝ≥0)
    (hh_lp : MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ h p.1.1 p.1.2 p.2) 2
      (((TauCeti.Probability.timeMeasure t).prod P).prod ν)) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω z ↦ if s ≤ t then h s ω z else 0) := by
  intro i
  have heq : (fun s ω z ↦ (if s ≤ t then h s ω z else 0) i) =
      fun s ω z ↦ if s ≤ t then h s ω z i else 0 := by
    ext s ω z; split_ifs <;> simp
  rw [heq]
  exact isCompensatedPoissonIntegrable_ite_le_of_memLp
    (stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable.prod inferInstance).mp hh_sm i) t
    (memLp_euclideanSpace_iff.mp hh_lp i)

end BochnerAndTruncatedIntegrability

/-! ### Part 3: Progressive versions of parametric Brownian and Poisson Volterra integrals -/

section ParametricStochasticVolterra

variable {Ω Z ι : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Z]

private lemma ae_tendsto_limUnder_of_eLpNorm_sq_le {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hbound : ∀ k : ℕ, eLpNorm (fun ω ↦ f k ω - g ω) 2 P ^ 2 ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1)) :
    (fun ω ↦ limUnder atTop (fun k ↦ f k ω)) =ᵐ[P] g := by
  have hbc : (∑' k : ℕ, P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖f k ω - g ω‖ₑ}) ≠ ∞ := by
    have hstep (k : ℕ) : P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖f k ω - g ω‖ₑ} ≤
        (8 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
      have hm := meas_ge_le_mul_pow_eLpNorm_eNorm P (p := 2) (ε := (2 : ℝ≥0∞)⁻¹ ^ k)
        two_ne_zero ENNReal.ofNat_ne_top (pow_ne_zero k (by norm_num))
        (fun hinf ↦ absurd hinf
          (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (two_ne_zero : (2 : ℝ≥0∞) ≠ 0))))
        (f := fun ω ↦ f k ω - g ω)
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two] at hm
      have h24 : (2 : ℝ≥0∞) ^ 2 * (8 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (8 : ℝ≥0∞) = 2 ^ 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      calc P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖f k ω - g ω‖ₑ}
          ≤ ((2 : ℝ≥0∞)⁻¹ ^ k)⁻¹ ^ 2 * eLpNorm (fun ω ↦ f k ω - g ω) 2 P ^ 2 := hm
        _ ≤ ((2 : ℝ≥0∞)⁻¹ ^ k)⁻¹ ^ 2 * (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := mul_le_mul_right (hbound k) _
        _ = (8 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
            rw [ENNReal.inv_pow, inv_inv, ← pow_mul, mul_comm k 2, pow_mul,
              pow_succ (8 : ℝ≥0∞)⁻¹ k, ← mul_assoc, ← mul_pow, h24, mul_comm]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hstep)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (ENNReal.inv_ne_top.mpr ?_)
    norm_num
  filter_upwards [ae_eventually_notMem hbc] with ω hω
  have htend : Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := hω.exists_forall_of_atTop
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨max N₀ K, fun k hk ↦ ?_⟩
    have hlt := not_le.mp (hN₀ k ((le_max_left N₀ K).trans hk))
    have hreal : ‖f k ω - g ω‖ < (2 : ℝ)⁻¹ ^ k := by
      have h1 := ENNReal.toReal_strict_mono
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)) hlt
      simpa [ENNReal.toReal_pow] using h1
    rw [Real.dist_eq]
    exact hreal.trans_le ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((le_max_right N₀ K).trans hk)).trans hK.le)
  exact htend.limUnder_eq

private lemma isStronglyProgressive_comp_time_find {ℱ : Filtration ℝ≥0 mΩ}
    {U : ℕ → ℝ≥0 → Ω → ℝ} (hU : ∀ n : ℕ, IsStronglyProgressive ℱ (U n))
    {r : ℝ≥0 → ℕ} (hr : Measurable r) :
    IsStronglyProgressive ℱ (fun t ω ↦ U (r t) t ω) := by
  intro T
  let mT := (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
  let : MeasurableSpace (Set.Iic T × Ω) := mT
  have hrT : Measurable (fun q : Set.Iic T × Ω ↦ r q.1.val) :=
    hr.comp (measurable_subtypeVal.comp measurable_fst)
  have heq : (fun q : Set.Iic T × Ω ↦ U (r q.1.val) q.1.val q.2) =
      fun q : Set.Iic T × Ω ↦
        ∑' n : ℕ, ({q' : Set.Iic T × Ω | r q'.1.val =
            n}.indicator (fun q' ↦ U n q'.1.val q'.2)) q := by
    ext q; rw [tsum_eq_single (r q.1.val)]
    · simp
    · intro n hn; simp [hn.symm]
  rw [heq]
  exact StronglyMeasurable.tsum fun n ↦
    (hU n T).indicator ((MeasurableSet.singleton n).preimage hrT)

private lemma isStronglyProgressive_finset_sum {ι' : Type*} {ℱ : Filtration ℝ≥0 mΩ}
    (s : Finset ι') (U : ι' → ℝ≥0 → Ω → ℝ) (hU : ∀ i ∈ s, IsStronglyProgressive ℱ (U i)) :
    IsStronglyProgressive ℱ (fun t ω ↦ ∑ i ∈ s, U i t ω) := by
  intro T
  let : MeasurableSpace (Set.Iic T × Ω) :=
    (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
  convert Finset.stronglyMeasurable_sum s fun i hi ↦ hU i hi T using 1
  ext p
  simp

private lemma isStronglyProgressive_sub {ℱ : Filtration ℝ≥0 mΩ} {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyProgressive ℱ U) (hV : IsStronglyProgressive ℱ V) :
    IsStronglyProgressive ℱ (fun t ω ↦ U t ω - V t ω) := fun T ↦ (hU T).sub (hV T)

private lemma isStronglyProgressive_const_mul {ℱ : Filtration ℝ≥0 mΩ} (c : ℝ) {U : ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyProgressive ℱ U) :
    IsStronglyProgressive ℱ (fun t ω ↦ c * U t ω) := fun T ↦ (hU T).const_mul c

private lemma isStronglyProgressive_limUnder {ℱ : Filtration ℝ≥0 mΩ} {U : ℕ → ℝ≥0 → Ω → ℝ}
    (hU : ∀ n : ℕ, IsStronglyProgressive ℱ (U n)) :
    IsStronglyProgressive ℱ (fun t ω ↦ limUnder atTop (fun n ↦ U n t ω)) := by
  intro T
  let : MeasurableSpace (Set.Iic T × Ω) :=
    (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
  exact StronglyMeasurable.limUnder fun n ↦ hU n T

/-- Core `π`-`λ` + Borel-selector theorem: given a linear `L²`-bounded integral operator `I_op`
whose action on generating rectangles intersected with exhaustion sets admits globally
`IsStronglyProgressive` versions, any parametric integrand `Φ : ℝ≥0 → α → ℝ` admits a
**globally `IsStronglyProgressive ℱ`** version agreeing `P`-a.s. at **every** deterministic time
`t : ℝ≥0` with `I_op (1_{timeOf ≤ t} Φ t) t`. -/
theorem exists_global_progressive_of_rect {α : Type*} {mα : MeasurableSpace α}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (μ : ℕ → Measure α) (hμ_sf : ∀ M : ℕ, SigmaFinite (μ M))
    (hm_le : mα ≤ ‹MeasurableSpace α›)
    (timeOf : α → ℝ≥0) (htime_meas : Measurable[mα, inferInstance] timeOf)
    (Rect_α : Set (Set α)) (hRect_gen : mα = MeasurableSpace.generateFrom Rect_α)
    (hRect_pi : IsPiSystem Rect_α) (hRect_cs : IsCountablySpanning Rect_α)
    (Z_exh : ℕ → Set α) (hZ_meas : ∀ N, MeasurableSet[mα] (Z_exh N))
    (hZ_mono : Monotone Z_exh)
    (hZ_fin : ∀ M N, μ M (Z_exh N) < ∞) (hZ_union : ⋃ N, Z_exh N = Set.univ)
    (I_op : (α → ℝ) → ℝ≥0 → Ω → ℝ)
    (hI_zero : ∀ t : ℝ≥0, I_op 0 t =ᵐ[P] 0)
    (hI_add : ∀ (M : ℕ) (f g : α → ℝ), StronglyMeasurable[mα] f → StronglyMeasurable[mα] g →
      MemLp (m0 := mα) f 2 (μ M) → MemLp (m0 := mα) g 2 (μ M) →
      ∀ t ≤ (M : ℝ≥0), I_op (f + g) t =ᵐ[P] I_op f t + I_op g t)
    (hI_smul : ∀ (M : ℕ) (c : ℝ) (f : α → ℝ), StronglyMeasurable[mα] f →
      MemLp (m0 := mα) f 2 (μ M) →
      ∀ t ≤ (M : ℝ≥0), I_op (fun a ↦ c * f a) t =ᵐ[P] fun ω ↦ c * I_op f t ω)
    (hI_iso : ∀ (M : ℕ) (f g : α → ℝ), StronglyMeasurable[mα] f → StronglyMeasurable[mα] g →
      MemLp (m0 := mα) f 2 (μ M) → MemLp (m0 := mα) g 2 (μ M) → ∀ t ≤ (M : ℝ≥0),
        eLpNorm (I_op f t - I_op g t) 2 P ^ 2 ≤
          ∫⁻ a, (if timeOf a ≤ t then ‖f a - g a‖ₑ ^ 2 else 0) ∂(μ M))
    (hI_rect_prog : ∀ (N : ℕ) (V : Set α), V ∈ Rect_α →
      ∃ J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ J ∧
        ∀ t : ℝ≥0, J t =ᵐ[P] I_op ((V ∩ Z_exh N).indicator fun _ ↦ 1) t)
    (hI_span_prog : ∀ N : ℕ,
      ∃ J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ J ∧
        ∀ t : ℝ≥0, J t =ᵐ[P] I_op ((Z_exh N).indicator fun _ ↦ 1) t)
    {Φ : ℝ≥0 → α → ℝ}
    (hΦ_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod mα]
      (fun q : ℝ≥0 × α ↦ Φ q.1 q.2))
    (hΦ_lp : ∀ (M : ℕ) (t : ℝ≥0), t ≤ (M : ℝ≥0) →
      MemLp (m0 := mα) (fun a ↦ if timeOf a ≤ t then Φ t a else 0) 2 (μ M)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ Y ∧
      ∀ t : ℝ≥0, Y t =ᵐ[P] I_op (fun a ↦ if timeOf a ≤ t then Φ t a else 0) t := by
  classical
  let mProd : MeasurableSpace (ℝ≥0 × α) := (inferInstance : MeasurableSpace ℝ≥0).prod mα
  have hm_le_prod : mProd ≤ (inferInstance : MeasurableSpace ℝ≥0).prod ‹MeasurableSpace α› :=
    sup_le ((MeasurableSpace.comap_mono le_rfl).trans le_sup_left)
      ((MeasurableSpace.comap_mono hm_le).trans le_sup_right)
  have htime_prod : Measurable[mProd, inferInstance] (fun q : ℝ≥0 × α ↦ timeOf q.2) :=
    htime_meas.comp (@measurable_snd _ _ (inferInstance : MeasurableSpace ℝ≥0) mα)
  have htime_le_set : MeasurableSet[mProd] {q : ℝ≥0 × α | timeOf q.2 ≤ q.1} := by
    have hp : Measurable[mProd, inferInstance] (fun q : ℝ≥0 × α ↦ (timeOf q.2, q.1)) :=
      htime_prod.prodMk (@measurable_fst _ _ (inferInstance : MeasurableSpace ℝ≥0) mα)
    exact measurableSet_le (measurable_fst.comp hp) (measurable_snd.comp hp)
  have hM_step (M : ℕ) :
      ∃ YM : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ YM ∧
        ∀ t ≤ (M : ℝ≥0), YM t =ᵐ[P] I_op (fun a ↦ if timeOf a ≤ t then Φ t a else 0) t := by
    let _ := hμ_sf M
    have hmk_t (t : ℝ≥0) : Measurable[mα, mProd] (fun a : α ↦ (t, a)) := by
      let : MeasurableSpace α := mα
      exact measurable_const.prodMk measurable_id
    -- Step 1: Indicator of `E ∩ (univ ×ˢ Z_exh N)` for `E ∈ mProd`
    have h_ind_span (N : ℕ) :
        ∀ (E : Set (ℝ≥0 × α)), MeasurableSet[mProd] E →
          ∃ J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ J ∧
            ∀ t ≤ (M : ℝ≥0), J t =ᵐ[P]
              I_op (fun a ↦ if (t, a) ∈ E ∧ a ∈ Z_exh N then 1 else 0) t := by
      let ZN := Z_exh N
      have hZN_m : MeasurableSet[mα] ZN := hZ_meas N
      have hZN_fin : μ M ZN < ∞ := hZ_fin M N
      let indf (E : Set (ℝ≥0 × α)) (t : ℝ≥0) : α → ℝ :=
        fun a ↦ if (t, a) ∈ E ∧ a ∈ ZN then 1 else 0
      have hindf_sm (E : Set (ℝ≥0 × α)) (hE : MeasurableSet[mProd] E) (t : ℝ≥0) :
          StronglyMeasurable[mα] (indf E t) := by
        have hmEt : MeasurableSet[mα] {a : α | (t, a) ∈ E} := hE.preimage (hmk_t t)
        have heq : indf E t = ({a | (t, a) ∈ E} ∩ ZN).indicator fun _ ↦ (1 : ℝ) := by
          ext a; by_cases ha : (t, a) ∈ E ∧ a ∈ ZN <;> simp [indf, ha]
        rw [heq]
        let : MeasurableSpace α := mα
        exact stronglyMeasurable_const.indicator (hmEt.inter hZN_m)
      have hindf_lp (E : Set (ℝ≥0 × α)) (hE : MeasurableSet[mProd] E) (t : ℝ≥0) :
          MemLp (indf E t) 2 (μ M) := by
        have hm_amb : MeasurableSet ({a | (t, a) ∈ E} ∩ ZN) :=
          hm_le _ ((hE.preimage (hmk_t t)).inter hZN_m)
        have heq : indf E t = ({a | (t, a) ∈ E} ∩ ZN).indicator fun _ ↦ (1 : ℝ) := by
          ext a; by_cases ha : (t, a) ∈ E ∧ a ∈ ZN <;> simp [indf, ha]
        rw [heq]
        exact memLp_indicator_const 2 hm_amb.nullMeasurableSet 1
          (Or.inr ((measure_mono Set.inter_subset_right).trans_lt hZN_fin).ne)
      let C : ∀ E : Set (ℝ≥0 × α), MeasurableSet[mProd] E → Prop := fun E _ ↦
        ∃ J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ J ∧
          ∀ t ≤ (M : ℝ≥0), J t =ᵐ[P] I_op (indf E t) t
      let Rect : Set (Set (ℝ≥0 × α)) :=
        Set.image2 (· ×ˢ ·) {U : Set ℝ≥0 | MeasurableSet U} Rect_α
      have hcs_nn : IsCountablySpanning {U : Set ℝ≥0 | MeasurableSet U} :=
        ⟨fun _ ↦ Set.univ, fun _ ↦ by dsimp; exact MeasurableSet.univ, Set.iUnion_const Set.univ⟩
      have hgen : mProd = MeasurableSpace.generateFrom Rect :=
        (@generateFrom_eq_prod ℝ≥0 α inferInstance mα
          {U | MeasurableSet U} Rect_α
          MeasurableSpace.generateFrom_measurableSet hRect_gen.symm
          hcs_nn hRect_cs).symm
      have hpi : IsPiSystem Rect := MeasurableSpace.isPiSystem_measurableSet.prod hRect_pi
      intro E hE
      refine @MeasurableSpace.induction_on_inter (ℝ≥0 × α) mProd C Rect hgen hpi ?_ ?_ ?_ ?_ E hE
      · refine ⟨fun _ _ ↦ 0, fun _ ↦ stronglyMeasurable_zero, fun t _ ↦ ?_⟩
        have h0 : indf ∅ t = 0 := by ext a; simp [indf]
        rw [h0]; exact (hI_zero t).symm
      · rintro _ ⟨U, hU, V, hV, rfl⟩
        obtain ⟨JV, hJV_prog, hJV_ae⟩ := hI_rect_prog N V hV
        let J : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ∈ U then JV t ω else 0
        have hJ_prog : IsStronglyProgressive ℱ J := by
          intro T
          let : MeasurableSpace (Set.Iic T × Ω) :=
            (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
          have hmU : MeasurableSet {q : Set.Iic T × Ω | q.1.val ∈ U} :=
            hU.preimage (measurable_subtypeVal.comp measurable_fst)
          have heq : (fun q : Set.Iic T × Ω ↦ J q.1.val q.2) =
              {q : Set.Iic T × Ω | q.1.val ∈ U}.indicator (fun q ↦ JV q.1.val q.2) := by
            ext q; by_cases hq : q.1.val ∈ U <;> simp [J, hq]
          rw [heq]; exact (hJV_prog T).indicator hmU
        refine ⟨J, hJ_prog, fun t _ ↦ ?_⟩
        by_cases ht : t ∈ U
        · have heq : indf (U ×ˢ V) t = (V ∩ ZN).indicator fun _ ↦ (1 : ℝ) := by
            ext a; by_cases ha : a ∈ V ∧ a ∈ ZN <;> simp [indf, ht, ha]
          rw [heq]; refine (hJV_ae t).mono fun ω hω ↦ by simp [J, ht, hω, ZN]
        · have heq : indf (U ×ˢ V) t = 0 := by ext a; simp [indf, ht]
          rw [heq]; refine (hI_zero t).symm.mono fun ω hω ↦ by simpa [J, ht] using hω
      · intro A hA ⟨JA, hJA_prog, hJA_ae⟩
        obtain ⟨JU, hJU_prog, hJU_ae⟩ := hI_span_prog N
        refine ⟨fun t ω ↦ JU t ω - JA t ω, isStronglyProgressive_sub hJU_prog hJA_prog,
          fun t ht ↦ ?_⟩
        have hsum : indf Aᶜ t + indf A t = ZN.indicator fun _ ↦ (1 : ℝ) := by
          ext a; by_cases haZ : a ∈ ZN <;> by_cases haA : (t, a) ∈ A <;> simp [indf, haZ, haA]
        have hadd := hI_add M (indf Aᶜ t) (indf A t) (hindf_sm Aᶜ hA.compl t) (hindf_sm A hA t)
          (hindf_lp Aᶜ hA.compl t) (hindf_lp A hA t) t ht
        rw [hsum] at hadd
        filter_upwards [hJU_ae t, hJA_ae t ht, hadd] with ω h1 h2 h3
        simp only [Pi.add_apply] at h3 ⊢
        linarith
      · intro f hdisj hf_m ih
        choose Jf hJf_prog hJf_ae using ih
        let S_part : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ ∑ i ∈ Finset.range n, Jf i t ω
        have hS_prog (n : ℕ) : IsStronglyProgressive ℱ (S_part n) :=
          isStronglyProgressive_finset_sum (Finset.range n) Jf fun i _ ↦ hJf_prog i
        let Uf : Set (ℝ≥0 × α) := ⋃ i, f i
        have hUf_m : MeasurableSet[mProd] Uf := MeasurableSet.iUnion hf_m
        let g_part : ℕ → ℝ≥0 → α → ℝ := fun n t a ↦ ∑ i ∈ Finset.range n, indf (f i) t a
        have hg_eq (n : ℕ) (t : ℝ≥0) : g_part n t = indf (⋃ i < n, f i) t := by
          ext a; dsimp [g_part, indf]
          by_cases haZ : a ∈ ZN
          · by_cases hex : ∃ i < n, (t, a) ∈ f i
            · obtain ⟨i₀, hi₀_lt, hi₀_mem⟩ := hex
              simp only [haZ, and_true, Set.mem_iUnion]
              rw [ite_eq_left (⟨i₀, hi₀_lt, hi₀_mem⟩ : ∃ i, ∃ (_ : i < n), (t, a) ∈ f i)]
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀_mem]
              · intro j _ hji
                have hnot : (t, a) ∉ f j := fun hmj ↦
                  Set.disjoint_left.mp (hdisj hji.symm) hi₀_mem hmj
                simp [hnot]
              · intro hnot; exact absurd (Finset.mem_range.mpr hi₀_lt) hnot
            · push Not at hex
              simp only [haZ, and_true, Set.mem_iUnion]
              rw [ite_eq_right (fun ⟨i, hi, hmem⟩ ↦ absurd hmem (hex i hi))]
              exact Finset.sum_eq_zero fun i hi ↦ by simp [hex i (Finset.mem_range.mp hi)]
          · simp [haZ]
        have hS_part_ae (n : ℕ) (t : ℝ≥0) (ht : t ≤ (M : ℝ≥0)) :
            S_part n t =ᵐ[P] I_op (g_part n t) t := by
          induction n with
          | zero =>
            have h0 : g_part 0 t = 0 := by ext a; simp [g_part]
            have h0' : S_part 0 t = 0 := by ext ω; simp [S_part]
            rw [h0, h0']; exact (hI_zero t).symm
          | succ m ihm =>
            have hgm_m : MeasurableSet[mProd] (⋃ i < m, f i) :=
              MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf_m i
            have hgm_sm : StronglyMeasurable[mα] (g_part m t) := by
              rw [hg_eq m t]; exact hindf_sm _ hgm_m t
            have hgm_lp : MemLp (g_part m t) 2 (μ M) := by
              rw [hg_eq m t]; exact hindf_lp _ hgm_m t
            have hstep : g_part (m + 1) t = g_part m t + indf (f m) t := by
              ext a; simp [g_part, Finset.sum_range_succ]
            rw [hstep]
            filter_upwards [ihm, hJf_ae m t ht,
              hI_add M (g_part m t) (indf (f m) t) hgm_sm (hindf_sm _ (hf_m m) t)
                hgm_lp (hindf_lp _ (hf_m m) t) t ht] with ω h1 h2 h3
            simp only [S_part, Finset.sum_range_succ, Pi.add_apply] at h3 ⊢
            linarith
        let err : ℕ → ℝ≥0 → ℝ≥0∞ := fun n t ↦
          ∫⁻ a, (if timeOf a ≤ t then ‖g_part n t a - indf Uf t a‖ₑ ^ 2 else 0) ∂(μ M)
        have herr_meas (n : ℕ) : Measurable (err n) := by
          have hgm_m : MeasurableSet[mProd] (⋃ i < n, f i) :=
            MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf_m i
          let fn : ℝ≥0 × α → ℝ≥0∞ := fun q ↦
            if timeOf q.2 ≤ q.1 then ‖g_part n q.1 q.2 - indf Uf q.1 q.2‖ₑ ^ 2 else 0
          have hfn_m : Measurable fn := by
            have hg_q : StronglyMeasurable (fun q : ℝ≥0 × α ↦ g_part n q.1 q.2) := by
              have heq_q : (fun q : ℝ≥0 × α ↦ g_part n q.1 q.2) =
                  ((⋃ i < n, f i) ∩ (Set.univ ×ˢ ZN)).indicator fun _ ↦ (1 : ℝ) := by
                ext ⟨t, a⟩; rw [hg_eq n t]
                dsimp [indf]
                simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
                  Set.indicator_apply]
              rw [heq_q]
              exact stronglyMeasurable_const.indicator
                ((hm_le_prod _ hgm_m).inter (MeasurableSet.univ.prod (hm_le _ hZN_m)))
            have hUf_q : StronglyMeasurable (fun q : ℝ≥0 × α ↦ indf Uf q.1 q.2) := by
              have heq_q : (fun q : ℝ≥0 × α ↦ indf Uf q.1 q.2) =
                  (Uf ∩ (Set.univ ×ˢ ZN)).indicator fun _ ↦ (1 : ℝ) := by
                ext ⟨t, a⟩; by_cases h : (t, a) ∈ Uf ∧ a ∈ ZN <;> simp [indf, h]
              rw [heq_q]
              exact stronglyMeasurable_const.indicator
                ((hm_le_prod _ hUf_m).inter (MeasurableSet.univ.prod (hm_le _ hZN_m)))
            exact Measurable.ite (hm_le_prod _ htime_le_set)
              ((hg_q.sub hUf_q).eNorm.pow_const 2) measurable_const
          exact hfn_m.lintegral_prod_right'
        have herr_tend (t : ℝ≥0) : Tendsto (fun n ↦ err n t) atTop (𝓝 0) := by
          have hdom : (∫⁻ a, ZN.indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂(μ M)) ≠ ∞ := by
            rw [show (fun _ : α ↦ (1 : ℝ≥0∞)) = 1 from rfl,
              lintegral_indicator_one (hm_le _ hZN_m)]
            exact hZN_fin.ne
          have hbound (n : ℕ) (a : α) :
              (if timeOf a ≤ t then ‖g_part n t a - indf Uf t a‖ₑ ^ 2 else 0) ≤
                ZN.indicator (fun _ ↦ (1 : ℝ≥0∞)) a := by
            rw [hg_eq n t]
            by_cases haZ : a ∈ ZN
            · by_cases ht_le : timeOf a ≤ t
              · by_cases h1 : (t, a) ∈ ⋃ i < n, f i <;> by_cases h2 : (t, a) ∈ Uf
                · simp [indf, haZ, ht_le, h1, h2]
                · obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp h1
                  exact absurd (Set.mem_iUnion.mpr ⟨i, hi⟩) h2
                · simp [indf, haZ, ht_le, h1, h2]
                · simp [indf, haZ, ht_le, h1, h2]
              · simp [haZ, ht_le]
            · simp [indf, haZ]
          have hm_fn (n : ℕ) : Measurable
              (fun a ↦ if timeOf a ≤ t then ‖g_part n t a - indf Uf t a‖ₑ ^ 2 else 0) := by
            have hgm_m : MeasurableSet[mProd] (⋃ i < n, f i) :=
              MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf_m i
            have h1 : StronglyMeasurable (g_part n t) := by
              rw [hg_eq n t]; exact (hindf_sm _ hgm_m t).mono hm_le
            have h2 : StronglyMeasurable (indf Uf t) := (hindf_sm _ hUf_m t).mono hm_le
            exact Measurable.ite ((htime_meas.mono hm_le le_rfl) measurableSet_Iic)
              ((h1.sub h2).eNorm.pow_const 2) measurable_const
          have hpt (a : α) : Tendsto (fun n ↦
              if timeOf a ≤ t then ‖g_part n t a - indf Uf t a‖ₑ ^ 2 else 0) atTop (𝓝 0) := by
            by_cases hU : (t, a) ∈ Uf
            · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hU
              refine tendsto_nhds_of_eventually_eq ?_
              filter_upwards [eventually_gt_atTop i₀] with n hn
              have hmem : (t, a) ∈ ⋃ i < n, f i := Set.mem_iUnion₂.mpr ⟨i₀, hn, hi₀⟩
              rw [hg_eq n t]; simp [indf, hU, hmem]
            · refine tendsto_const_nhds.congr fun n ↦ ?_
              have hnot : (t, a) ∉ ⋃ i < n, f i := fun hm ↦ by
                obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hm
                exact hU (Set.mem_iUnion.mpr ⟨i, hi⟩)
              rw [hg_eq n t]; simp [indf, hU, hnot]
          simpa using tendsto_lintegral_of_dominated_convergence _ hm_fn
            (fun n ↦ .of_forall (hbound n)) hdom (.of_forall hpt)
        have hex_n (k : ℕ) (t : ℝ≥0) : ∃ n : ℕ, err n t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
          ((herr_tend t).eventually
            (Iic_mem_nhds (ENNReal.pow_pos (by norm_num) (k + 1)))).exists
        let rk : ℕ → ℝ≥0 → ℕ := fun k t ↦ Nat.find (hex_n k t)
        have hrk_meas (k : ℕ) : Measurable (rk k) :=
          measurable_find (hex_n k) fun n ↦ measurableSet_Iic.preimage (herr_meas n)
        let J_sub : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ S_part (rk k t) t ω
        have hJ_sub_prog (k : ℕ) : IsStronglyProgressive ℱ (J_sub k) :=
          isStronglyProgressive_comp_time_find hS_prog (hrk_meas k)
        let J_lim : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ J_sub k t ω)
        refine ⟨J_lim, isStronglyProgressive_limUnder hJ_sub_prog, fun t ht ↦ ?_⟩
        refine ae_tendsto_limUnder_of_eLpNorm_sq_le fun k ↦ ?_
        have hspec : err (rk k t) t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := Nat.find_spec (hex_n k t)
        let n := rk k t
        have hgm_m : MeasurableSet[mProd] (⋃ i < n, f i) :=
          MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hf_m i
        have hgm_sm : StronglyMeasurable[mα] (g_part n t) := by
          rw [hg_eq n t]; exact hindf_sm _ hgm_m t
        have hgm_lp : MemLp (g_part n t) 2 (μ M) := by
          rw [hg_eq n t]; exact hindf_lp _ hgm_m t
        have heq_norm : eLpNorm (fun ω ↦ J_sub k t ω - I_op (indf Uf t) t ω) 2 P =
            eLpNorm (I_op (g_part n t) t - I_op (indf Uf t) t) 2 P :=
          eLpNorm_congr_ae ((hS_part_ae n t ht).sub .rfl)
        rw [heq_norm]
        exact (hI_iso M (g_part n t) (indf Uf t) hgm_sm (hindf_sm _ hUf_m t)
          hgm_lp (hindf_lp _ hUf_m t) t ht).trans hspec
    -- Step 2: Bounded `mProd`-measurable `Ψ` restricted to `timeOf a ≤ t ∧ a ∈ ZN`
    have h_bdd_span (N : ℕ) (R : ℕ) {Ψ : ℝ≥0 × α → ℝ}
        (hΨ_sm : StronglyMeasurable[mProd] Ψ) (hΨ_bdd : ∀ q, ‖Ψ q‖ ≤ (R : ℝ)) :
        ∃ J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ J ∧
          ∀ t ≤ (M : ℝ≥0), J t =ᵐ[P]
            I_op (fun a ↦ if timeOf a ≤ t ∧ a ∈ Z_exh N then Ψ (t, a) else 0) t := by
      let ZN := Z_exh N
      have hZN_m : MeasurableSet[mα] ZN := hZ_meas N
      have hZN_fin : μ M ZN < ∞ := hZ_fin M N
      let ψ : ℕ → @SimpleFunc (ℝ≥0 × α) mProd ℝ := hΨ_sm.approxBounded (R : ℝ)
      let g_simp (m : ℕ) (t : ℝ≥0) (a : α) : ℝ :=
        if timeOf a ≤ t ∧ a ∈ ZN then ψ m (t, a) else 0
      let g_inf (t : ℝ≥0) (a : α) : ℝ :=
        if timeOf a ≤ t ∧ a ∈ ZN then Ψ (t, a) else 0
      have h_step2_m (m : ℕ) :
          ∃ Jm : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ Jm ∧
            ∀ t ≤ (M : ℝ≥0), Jm t =ᵐ[P] I_op (g_simp m t) t := by
        let Ec (c : ℝ) : Set (ℝ≥0 × α) :=
          ((ψ m : ℝ≥0 × α → ℝ) ⁻¹' {c}) ∩ {q : ℝ≥0 × α | timeOf q.2 ≤ q.1}
        have hEc_m (c : ℝ) : MeasurableSet[mProd] (Ec c) :=
          ((ψ m).measurableSet_fiber c).inter htime_le_set
        choose Jc hJc_prog hJc_ae using fun c : ℝ ↦ h_ind_span N (Ec c) (hEc_m c)
        let Jm : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ c ∈ (ψ m).range, c * Jc c t ω
        refine ⟨Jm, isStronglyProgressive_finset_sum (ψ m).range _ fun c _ ↦
          isStronglyProgressive_const_mul c (hJc_prog c), fun t ht ↦ ?_⟩
        let ind_c (c : ℝ) (a : α) : ℝ := if (t, a) ∈ Ec c ∧ a ∈ ZN then 1 else 0
        have hind_c_sm (c : ℝ) : StronglyMeasurable[mα] (ind_c c) := by
          have hm1 : MeasurableSet[mα] {a : α | (t, a) ∈ Ec c} :=
            (hEc_m c).preimage (hmk_t t)
          have heq : ind_c c = ({a | (t, a) ∈ Ec c} ∩ ZN).indicator fun _ ↦ (1 : ℝ) := by
            ext a; by_cases ha : (t, a) ∈ Ec c ∧ a ∈ ZN <;> simp [ind_c, ha]
          rw [heq]; let : MeasurableSpace α := mα
          exact stronglyMeasurable_const.indicator (hm1.inter hZN_m)
        have hind_c_lp (c : ℝ) : MemLp (ind_c c) 2 (μ M) := by
          have hm1 : MeasurableSet ({a | (t, a) ∈ Ec c} ∩ ZN) :=
            hm_le _ (((hEc_m c).preimage (hmk_t t)).inter hZN_m)
          have heq : ind_c c = ({a | (t, a) ∈ Ec c} ∩ ZN).indicator fun _ ↦ (1 : ℝ) := by
            ext a; by_cases ha : (t, a) ∈ Ec c ∧ a ∈ ZN <;> simp [ind_c, ha]
          rw [heq]
          exact memLp_indicator_const 2 hm1.nullMeasurableSet 1
            (Or.inr ((measure_mono Set.inter_subset_right).trans_lt hZN_fin).ne)
        have hg_decom : g_simp m t = fun a ↦ ∑ c ∈ (ψ m).range, c * ind_c c a := by
          ext a; dsimp [g_simp, ind_c, Ec]
          by_cases hcond : timeOf a ≤ t ∧ a ∈ ZN
          · have hmem : ψ m (t, a) ∈ (ψ m).range := SimpleFunc.mem_range_self (ψ m) (t, a)
            simp only [hcond]
            rw [Finset.sum_eq_single (ψ m (t, a))]
            · simp [hcond]
            · intro c _ hc
              have hnot : ¬ ((t, a) ∈ (ψ m : ℝ≥0 × α → ℝ) ⁻¹' {c} ∩
                  {q : ℝ≥0 × α | timeOf q.2 ≤ q.1} ∧ True) :=
                fun h ↦ hc (by simpa using h.1.1.symm)
              rw [ite_eq_right hnot, mul_zero]
            · intro hnot; exact absurd hmem hnot
          · simp only [hcond, ↓reduceIte]
            exact (Finset.sum_eq_zero fun c _ ↦ by
              have hnot : ¬ ((t, a) ∈ (ψ m : ℝ≥0 × α → ℝ) ⁻¹' {c} ∩
                  {q : ℝ≥0 × α | timeOf q.2 ≤ q.1} ∧ a ∈ ZN) :=
                fun h ↦ hcond ⟨h.1.2, h.2⟩
              rw [ite_eq_right hnot, mul_zero]).symm
        have hlin : ∀ s : Finset ℝ,
            (fun ω ↦ ∑ c ∈ s, c * Jc c t ω) =ᵐ[P]
              I_op (fun a ↦ ∑ c ∈ s, c * ind_c c a) t := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            have h0 : (fun ω ↦ ∑ c ∈ (∅ : Finset ℝ), c * Jc c t ω) = 0 := by ext ω; simp
            have h0' : (fun a ↦ ∑ c ∈ (∅ : Finset ℝ), c * ind_c c a) = 0 := by ext a; simp
            rw [h0, h0']; exact (hI_zero t).symm
          | @insert c s hc ih =>
            have hsum_sm : StronglyMeasurable[mα] (fun a ↦ ∑ d ∈ s, d * ind_c d a) := by
              let : MeasurableSpace α := mα
              have heq_sum : (fun a ↦ ∑ d ∈ s, d * ind_c d a) =
                  ∑ d ∈ s, fun a ↦ d * ind_c d a := by ext a; simp
              rw [heq_sum]
              exact Finset.stronglyMeasurable_sum s fun d _ ↦
                (hind_c_sm d).const_mul d
            have hsum_lp : MemLp (fun a ↦ ∑ d ∈ s, d * ind_c d a) 2 (μ M) := by
              refine Finset.induction_on s ?_ ?_
              · simp
              · intro d s' hd ihs; simp_rw [Finset.sum_insert hd]
                exact ((hind_c_lp d).const_mul d).add ihs
            have hstep : (fun a ↦ ∑ d ∈ insert c s, d * ind_c d a) =
                (fun a ↦ c * ind_c c a) + (fun a ↦ ∑ d ∈ s, d * ind_c d a) := by
              ext a; simp [Finset.sum_insert hc]
            rw [hstep]
            filter_upwards [hJc_ae c t ht, ih,
              hI_smul M c (ind_c c) (hind_c_sm c) (hind_c_lp c) t ht,
              hI_add M (fun a ↦ c * ind_c c a) (fun a ↦ ∑ d ∈ s, d * ind_c d a)
                ((hind_c_sm c).const_mul c) hsum_sm ((hind_c_lp c).const_mul c) hsum_lp t ht]
              with ω h1 h2 h3 h4
            simp only [Finset.sum_insert hc, Pi.add_apply] at h3 h4 ⊢
            have h1' : c * Jc c t ω = c * I_op (ind_c c) t ω := by
              convert congrArg (c * ·) h1 using 3
              ext a; dsimp [ind_c, ZN]; split_ifs <;> rfl
            exact (congrArg₂ (· + ·) (h1'.trans h3.symm) h2).trans h4.symm
        rw [hg_decom]; exact hlin (ψ m).range
      choose Jm hJm_prog hJm_ae using h_step2_m
      have hg_simp_sm (m : ℕ) (t : ℝ≥0) : StronglyMeasurable[mα] (g_simp m t) := by
        have hm1 : MeasurableSet[mα] ({a : α | timeOf a ≤ t} ∩ ZN) :=
          (htime_meas measurableSet_Iic).inter hZN_m
        have hψt : StronglyMeasurable[mα] (fun a ↦ ψ m (t, a)) :=
          (ψ m).stronglyMeasurable.comp_measurable (hmk_t t)
        have heq : g_simp m t = ({a | timeOf a ≤ t} ∩ ZN).indicator fun a ↦ ψ m (t, a) := by
          ext a; by_cases ha : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_simp, ha]
        rw [heq]; exact hψt.indicator hm1
      have hg_inf_sm (t : ℝ≥0) : StronglyMeasurable[mα] (g_inf t) := by
        have hm1 : MeasurableSet[mα] ({a : α | timeOf a ≤ t} ∩ ZN) :=
          (htime_meas measurableSet_Iic).inter hZN_m
        have hΨt : StronglyMeasurable[mα] (fun a ↦ Ψ (t, a)) :=
          hΨ_sm.comp_measurable (hmk_t t)
        have heq : g_inf t = ({a | timeOf a ≤ t} ∩ ZN).indicator fun a ↦ Ψ (t, a) := by
          ext a; by_cases ha : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_inf, ha]
        rw [heq]; exact hΨt.indicator hm1
      have hg_simp_lp (m : ℕ) (t : ℝ≥0) : MemLp (g_simp m t) 2 (μ M) := by
        have hm1 : MeasurableSet ({a | timeOf a ≤ t} ∩ ZN) :=
          hm_le _ ((htime_meas measurableSet_Iic).inter hZN_m)
        have heq : g_simp m t = ({a | timeOf a ≤ t} ∩ ZN).indicator fun a ↦ ψ m (t, a) := by
          ext a; by_cases ha : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_simp, ha]
        rw [heq]
        refine ((memLp_indicator_const 2 hm1.nullMeasurableSet (R : ℝ)
          (Or.inr ((measure_mono Set.inter_subset_right).trans_lt hZN_fin).ne))).mono
          (by rw [← heq]; exact ((hg_simp_sm m t).mono hm_le).aestronglyMeasurable)
          (.of_forall fun a ↦ ?_)
        by_cases ha : a ∈ {a | timeOf a ≤ t} ∩ ZN
        · simp only [Set.indicator_of_mem ha, Real.norm_of_nonneg (Nat.cast_nonneg R)]
          exact hΨ_sm.norm_approxBounded_le (Nat.cast_nonneg R) m (t, a)
        · simp [ha]
      have hg_inf_lp (t : ℝ≥0) : MemLp (g_inf t) 2 (μ M) := by
        have hm1 : MeasurableSet ({a | timeOf a ≤ t} ∩ ZN) :=
          hm_le _ ((htime_meas measurableSet_Iic).inter hZN_m)
        have heq : g_inf t = ({a | timeOf a ≤ t} ∩ ZN).indicator fun a ↦ Ψ (t, a) := by
          ext a; by_cases ha : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_inf, ha]
        rw [heq]
        refine ((memLp_indicator_const 2 hm1.nullMeasurableSet (R : ℝ)
          (Or.inr ((measure_mono Set.inter_subset_right).trans_lt hZN_fin).ne))).mono
          (by rw [← heq]; exact ((hg_inf_sm t).mono hm_le).aestronglyMeasurable)
          (.of_forall fun a ↦ ?_)
        by_cases ha : a ∈ {a | timeOf a ≤ t} ∩ ZN
        · simp only [Set.indicator_of_mem ha, Real.norm_of_nonneg (Nat.cast_nonneg R)]
          exact hΨ_bdd (t, a)
        · simp [ha]
      let err : ℕ → ℝ≥0 → ℝ≥0∞ := fun m t ↦
        ∫⁻ a, (if timeOf a ≤ t then ‖g_simp m t a - g_inf t a‖ₑ ^ 2 else 0) ∂(μ M)
      have herr_meas (m : ℕ) : Measurable (err m) := by
        let fn : ℝ≥0 × α → ℝ≥0∞ := fun q ↦
          if timeOf q.2 ≤ q.1 then ‖g_simp m q.1 q.2 - g_inf q.1 q.2‖ₑ ^ 2 else 0
        have hfn_m : Measurable fn := by
          have hg1 : StronglyMeasurable (fun q : ℝ≥0 × α ↦ g_simp m q.1 q.2) := by
            have heq : (fun q : ℝ≥0 × α ↦ g_simp m q.1 q.2) =
                ({q : ℝ≥0 × α | timeOf q.2 ≤ q.1} ∩ (Set.univ ×ˢ ZN)).indicator (ψ m) := by
              ext ⟨t, a⟩; by_cases h : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_simp, h]
            rw [heq]
            exact ((ψ m).stronglyMeasurable.mono hm_le_prod).indicator
              ((hm_le_prod _ htime_le_set).inter (MeasurableSet.univ.prod (hm_le _ hZN_m)))
          have hg2 : StronglyMeasurable (fun q : ℝ≥0 × α ↦ g_inf q.1 q.2) := by
            have heq : (fun q : ℝ≥0 × α ↦ g_inf q.1 q.2) =
                ({q : ℝ≥0 × α | timeOf q.2 ≤ q.1} ∩ (Set.univ ×ˢ ZN)).indicator Ψ := by
              ext ⟨t, a⟩; by_cases h : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_inf, h]
            rw [heq]
            exact (hΨ_sm.mono hm_le_prod).indicator
              ((hm_le_prod _ htime_le_set).inter (MeasurableSet.univ.prod (hm_le _ hZN_m)))
          exact Measurable.ite (hm_le_prod _ htime_le_set)
            ((hg1.sub hg2).eNorm.pow_const 2) measurable_const
        exact hfn_m.lintegral_prod_right'
      have herr_tend (t : ℝ≥0) : Tendsto (fun m ↦ err m t) atTop (𝓝 0) := by
        let C_dom : ℝ≥0∞ := ENNReal.ofReal ((2 * (R : ℝ)) ^ 2)
        have hdom : (∫⁻ a, ZN.indicator (fun _ ↦ C_dom) a ∂(μ M)) ≠ ∞ := by
          rw [lintegral_indicator_const (hm_le _ hZN_m)]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZN_fin.ne
        have hbound (m : ℕ) (a : α) :
            (if timeOf a ≤ t then ‖g_simp m t a - g_inf t a‖ₑ ^ 2 else 0) ≤
              ZN.indicator (fun _ ↦ C_dom) a := by
          by_cases haZ : a ∈ ZN
          · simp only [Set.indicator_of_mem haZ]
            by_cases ht_le : timeOf a ≤ t
            · simp only [ht_le, ↓reduceIte, g_simp, g_inf, haZ, and_self, C_dom]
              have hdiff : ‖ψ m (t, a) - Ψ (t, a)‖ ≤ 2 * (R : ℝ) := by
                calc ‖ψ m (t, a) - Ψ (t, a)‖ ≤ ‖ψ m (t, a)‖ + ‖Ψ (t, a)‖ := norm_sub_le _ _
                  _ ≤ (R : ℝ) + (R : ℝ) :=
                      add_le_add (hΨ_sm.norm_approxBounded_le (Nat.cast_nonneg R) m (t, a))
                        (hΨ_bdd (t, a))
                  _ = 2 * (R : ℝ) := (two_mul _).symm
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
              have habs : |ψ m (t, a) - Ψ (t, a)| ≤ 2 * (R : ℝ) := by
                simpa [Real.norm_eq_abs] using hdiff
              exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_le.mp habs])
            · simp [ht_le]
          · simp [g_simp, g_inf, haZ]
        have hm_fn (m : ℕ) : Measurable
            (fun a ↦ if timeOf a ≤ t then ‖g_simp m t a - g_inf t a‖ₑ ^ 2 else 0) :=
          Measurable.ite ((htime_meas.mono hm_le le_rfl) measurableSet_Iic)
            (((((hg_simp_sm m t).mono hm_le).sub
              ((hg_inf_sm t).mono hm_le)).eNorm).pow_const 2)
            measurable_const
        have hpt (a : α) : Tendsto (fun m ↦
            if timeOf a ≤ t then ‖g_simp m t a - g_inf t a‖ₑ ^ 2 else 0) atTop (𝓝 0) := by
          by_cases ha : timeOf a ≤ t ∧ a ∈ ZN
          · simp only [ha.1, ↓reduceIte, g_simp, g_inf, ha, and_self]
            have hconv := (hΨ_sm.tendsto_approxBounded_of_norm_le (hΨ_bdd (t, a))).sub
              (tendsto_const_nhds (x := Ψ (t, a)))
            have hconv' : Tendsto (fun m ↦ ‖ψ m (t, a) - Ψ (t, a)‖ₑ) atTop (𝓝 0) := by
              simpa using hconv.eNorm
            simpa [sq] using ENNReal.Tendsto.mul hconv' (Or.inr ENNReal.zero_ne_top)
              hconv' (Or.inr ENNReal.zero_ne_top)
          · refine tendsto_const_nhds.congr fun m ↦ ?_
            by_cases ht_le : timeOf a ≤ t
            · have haZ : a ∉ ZN := fun h ↦ ha ⟨ht_le, h⟩
              simp [g_simp, g_inf, ht_le, haZ]
            · simp [ht_le]
        simpa using tendsto_lintegral_of_dominated_convergence _ hm_fn
          (fun m ↦ .of_forall (hbound m)) hdom (.of_forall hpt)
      have hex_m (k : ℕ) (t : ℝ≥0) : ∃ m : ℕ, err m t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
        ((herr_tend t).eventually
          (Iic_mem_nhds (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 8⁻¹) (k + 1)))).exists
      let rk : ℕ → ℝ≥0 → ℕ := fun k t ↦ Nat.find (hex_m k t)
      have hrk_meas (k : ℕ) : Measurable (rk k) :=
        measurable_find (hex_m k) fun m ↦ measurableSet_Iic.preimage (herr_meas m)
      let J_sub : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ Jm (rk k t) t ω
      let J_lim : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ J_sub k t ω)
      refine ⟨J_lim, isStronglyProgressive_limUnder fun k ↦
        isStronglyProgressive_comp_time_find hJm_prog (hrk_meas k), fun t ht ↦ ?_⟩
      refine ae_tendsto_limUnder_of_eLpNorm_sq_le fun k ↦ ?_
      have hspec : err (rk k t) t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := Nat.find_spec (hex_m k t)
      have heq_norm : eLpNorm (fun ω ↦ J_sub k t ω - I_op (g_inf t) t ω) 2 P =
          eLpNorm (I_op (g_simp (rk k t) t) t - I_op (g_inf t) t) 2 P :=
        eLpNorm_congr_ae ((hJm_ae (rk k t) t ht).sub .rfl)
      rw [heq_norm]
      exact (hI_iso M (g_simp (rk k t) t) (g_inf t) (hg_simp_sm (rk k t) t) (hg_inf_sm t)
        (hg_simp_lp (rk k t) t) (hg_inf_lp t) t ht).trans hspec
    -- Step 3: Remove bound `R` for fixed `N : ℕ`
    have h_unbdd_span (N : ℕ) :
        ∃ JN : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ JN ∧
          ∀ t ≤ (M : ℝ≥0), JN t =ᵐ[P]
            I_op (fun a ↦ if timeOf a ≤ t ∧ a ∈ Z_exh N then Φ t a else 0) t := by
      let ZN := Z_exh N
      have hZN_m : MeasurableSet[mα] ZN := hZ_meas N
      let Φ_R (R : ℕ) (q : ℝ≥0 × α) : ℝ := if ‖Φ q.1 q.2‖ ≤ (R : ℝ) then Φ q.1 q.2 else 0
      have hΦR_sm (R : ℕ) : StronglyMeasurable[mProd] (Φ_R R) := by
        have hmR : MeasurableSet[mProd] {q : ℝ≥0 × α | ‖Φ q.1 q.2‖ ≤ (R : ℝ)} :=
          measurableSet_Iic.preimage (hΦ_sm.norm.measurable)
        have heq : Φ_R R =
            ({q : ℝ≥0 × α | ‖Φ q.1 q.2‖ ≤ (R : ℝ)}).indicator (Function.uncurry Φ) := by
          ext ⟨t, a⟩; by_cases hq : ‖Φ t a‖ ≤ (R : ℝ)
          · simp [Φ_R, show |Φ t a| ≤ (R : ℝ) from hq]
          · simp [Φ_R, show ¬ |Φ t a| ≤ (R : ℝ) from hq]
        rw [heq]; exact hΦ_sm.indicator hmR
      have hΦR_bdd (R : ℕ) (q : ℝ≥0 × α) : ‖Φ_R R q‖ ≤ (R : ℝ) := by
        dsimp [Φ_R]; split_ifs with hq
        · exact hq
        · simp
      choose JR hJR_prog hJR_ae using fun R : ℕ ↦ h_bdd_span N R (hΦR_sm R) (hΦR_bdd R)
      let g_R (R : ℕ) (t : ℝ≥0) (a : α) : ℝ :=
        if timeOf a ≤ t ∧ a ∈ ZN then Φ_R R (t, a) else 0
      let g_N (t : ℝ≥0) (a : α) : ℝ :=
        if timeOf a ≤ t ∧ a ∈ ZN then Φ t a else 0
      have hgR_sm (R : ℕ) (t : ℝ≥0) : StronglyMeasurable[mα] (g_R R t) := by
        have hm1 : MeasurableSet[mα] ({a : α | timeOf a ≤ t} ∩ ZN) :=
          (htime_meas measurableSet_Iic).inter hZN_m
        have h1 : StronglyMeasurable[mα] (fun a ↦ Φ_R R (t, a)) :=
          (hΦR_sm R).comp_measurable (hmk_t t)
        have heq : g_R R t = ({a | timeOf a ≤ t} ∩ ZN).indicator fun a ↦ Φ_R R (t, a) := by
          ext a; by_cases ha : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_R, ha]
        rw [heq]; exact h1.indicator hm1
      have hgN_sm (t : ℝ≥0) : StronglyMeasurable[mα] (g_N t) := by
        have hm1 : MeasurableSet[mα] ({a : α | timeOf a ≤ t} ∩ ZN) :=
          (htime_meas measurableSet_Iic).inter hZN_m
        have h1 : StronglyMeasurable[mα] (fun a ↦ Φ t a) :=
          hΦ_sm.comp_measurable (hmk_t t)
        have heq : g_N t = ({a | timeOf a ≤ t} ∩ ZN).indicator fun a ↦ Φ t a := by
          ext a; by_cases ha : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_N, ha]
        rw [heq]; exact h1.indicator hm1
      have hgN_lp (t : ℝ≥0) (ht : t ≤ (M : ℝ≥0)) : MemLp (g_N t) 2 (μ M) := by
        refine (hΦ_lp M t ht).mono ((hgN_sm t).mono hm_le).aestronglyMeasurable
          (.of_forall fun a ↦ ?_)
        dsimp [g_N]; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · simp
        · simp
      have hgR_lp (R : ℕ) (t : ℝ≥0) (ht : t ≤ (M : ℝ≥0)) : MemLp (g_R R t) 2 (μ M) := by
        refine (hgN_lp t ht).mono ((hgR_sm R t).mono hm_le).aestronglyMeasurable
          (.of_forall fun a ↦ ?_)
        dsimp [g_R, g_N, Φ_R]; split_ifs <;> simp
      let err : ℕ → ℝ≥0 → ℝ≥0∞ := fun R t ↦
        ∫⁻ a, (if timeOf a ≤ t then ‖g_R R t a - g_N t a‖ₑ ^ 2 else 0) ∂(μ M)
      have herr_meas (R : ℕ) : Measurable (err R) := by
        let fn : ℝ≥0 × α → ℝ≥0∞ := fun q ↦
          if timeOf q.2 ≤ q.1 then ‖g_R R q.1 q.2 - g_N q.1 q.2‖ₑ ^ 2 else 0
        have hfn_m : Measurable fn := by
          have hg1 : StronglyMeasurable (fun q : ℝ≥0 × α ↦ g_R R q.1 q.2) := by
            have heq : (fun q : ℝ≥0 × α ↦ g_R R q.1 q.2) =
                ({q : ℝ≥0 × α | timeOf q.2 ≤ q.1} ∩ (Set.univ ×ˢ ZN)).indicator (Φ_R R) := by
              ext ⟨t, a⟩; by_cases h : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_R, h]
            rw [heq]
            exact ((hΦR_sm R).mono hm_le_prod).indicator
              ((hm_le_prod _ htime_le_set).inter (MeasurableSet.univ.prod (hm_le _ hZN_m)))
          have hg2 : StronglyMeasurable (fun q : ℝ≥0 × α ↦ g_N q.1 q.2) := by
            have heq : (fun q : ℝ≥0 × α ↦ g_N q.1 q.2) =
                ({q : ℝ≥0 × α | timeOf q.2 ≤ q.1} ∩ (Set.univ ×ˢ ZN)).indicator
                  (Function.uncurry Φ) := by
              ext ⟨t, a⟩; by_cases h : timeOf a ≤ t ∧ a ∈ ZN <;> simp [g_N, h]
            rw [heq]
            exact (hΦ_sm.mono hm_le_prod).indicator
              ((hm_le_prod _ htime_le_set).inter (MeasurableSet.univ.prod (hm_le _ hZN_m)))
          exact Measurable.ite (hm_le_prod _ htime_le_set)
            ((hg1.sub hg2).eNorm.pow_const 2) measurable_const
        exact hfn_m.lintegral_prod_right'
      have herr_tend (t : ℝ≥0) (ht : t ≤ (M : ℝ≥0)) : Tendsto (fun R ↦ err R t) atTop (𝓝 0) := by
        let dom : α → ℝ≥0∞ := fun a ↦ if timeOf a ≤ t then ‖Φ t a‖ₑ ^ 2 else 0
        have hdom : (∫⁻ a, dom a ∂(μ M)) ≠ ∞ := by
          have hint := (hΦ_lp M t ht).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
          have hfin : (∫⁻ a, ‖‖if timeOf a ≤ t then Φ t a else 0‖ ^ (2 : ℕ)‖ₑ ∂(μ M)) ≠ ∞ := by
            simpa [ENNReal.toReal_ofNat] using hint.2.ne
          convert hfin using 2; ext a
          by_cases hta : timeOf a ≤ t
          · simp only [dom, hta, ↓reduceIte, Real.eNorm_eq_ofReal (sq_nonneg _),
              Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
              Real.norm_eq_abs, sq_abs]
          · simp [dom, hta]
        have hbound (R : ℕ) (a : α) :
            (if timeOf a ≤ t then ‖g_R R t a - g_N t a‖ₑ ^ 2 else 0) ≤ dom a := by
          by_cases hta : timeOf a ≤ t
          · simp only [hta, ↓reduceIte, dom, g_R, g_N, Φ_R]
            by_cases haZ : a ∈ ZN
            · by_cases hR : ‖Φ t a‖ ≤ (R : ℝ)
              · simp [haZ, show |Φ t a| ≤ (R : ℝ) from hR]
              · simp [haZ, show ¬ |Φ t a| ≤ (R : ℝ) from hR]
            · simp [haZ]
          · simp [hta, dom]
        have hm_fn (R : ℕ) : Measurable
            (fun a ↦ if timeOf a ≤ t then ‖g_R R t a - g_N t a‖ₑ ^ 2 else 0) :=
          Measurable.ite ((htime_meas.mono hm_le le_rfl) measurableSet_Iic)
            (((((hgR_sm R t).mono hm_le).sub
              ((hgN_sm t).mono hm_le)).eNorm).pow_const 2)
            measurable_const
        have hpt (a : α) : Tendsto (fun R ↦
            if timeOf a ≤ t then ‖g_R R t a - g_N t a‖ₑ ^ 2 else 0) atTop (𝓝 0) := by
          obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖Φ t a‖
          refine tendsto_nhds_of_eventually_eq ?_
          filter_upwards [eventually_ge_atTop R₀] with R hR
          have hle : ‖Φ t a‖ ≤ (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
          by_cases hta : timeOf a ≤ t <;> by_cases haZ : a ∈ ZN <;>
            simp [g_R, g_N, Φ_R, hta, haZ, show |Φ t a| ≤ (R : ℝ) from hle]
        simpa using tendsto_lintegral_of_dominated_convergence _ hm_fn
          (fun R ↦ .of_forall (hbound R)) hdom (.of_forall hpt)
      have hex_R (k : ℕ) (t : ℝ≥0) :
          ∃ R : ℕ, t ≤ (M : ℝ≥0) → err R t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
        by_cases ht : t ≤ (M : ℝ≥0)
        · obtain ⟨R, hR⟩ := ((herr_tend t ht).eventually
            (Iic_mem_nhds (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 8⁻¹) (k + 1)))).exists
          exact ⟨R, fun _ ↦ hR⟩
        · exact ⟨0, fun h ↦ absurd h ht⟩
      let rk : ℕ → ℝ≥0 → ℕ := fun k t ↦ Nat.find (hex_R k t)
      have hrk_meas (k : ℕ) : Measurable (rk k) := by
        refine measurable_find (hex_R k) fun R ↦ ?_
        have heq : {t : ℝ≥0 | t ≤ (M : ℝ≥0) → err R t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1)} =
            {t : ℝ≥0 | (M : ℝ≥0) < t} ∪ {t : ℝ≥0 | err R t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1)} := by
          ext t; simp [imp_iff_not_or]
        rw [heq]
        exact measurableSet_Ioi.union (measurableSet_Iic.preimage (herr_meas R))
      let J_sub : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ JR (rk k t) t ω
      let J_lim : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ J_sub k t ω)
      refine ⟨J_lim, isStronglyProgressive_limUnder fun k ↦
        isStronglyProgressive_comp_time_find hJR_prog (hrk_meas k), fun t ht ↦ ?_⟩
      refine ae_tendsto_limUnder_of_eLpNorm_sq_le fun k ↦ ?_
      have hspec : err (rk k t) t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := Nat.find_spec (hex_R k t) ht
      have heq_norm : eLpNorm (fun ω ↦ J_sub k t ω - I_op (g_N t) t ω) 2 P =
          eLpNorm (I_op (g_R (rk k t) t) t - I_op (g_N t) t) 2 P :=
        eLpNorm_congr_ae ((hJR_ae (rk k t) t ht).sub .rfl)
      rw [heq_norm]
      exact (hI_iso M (g_R (rk k t) t) (g_N t) (hgR_sm (rk k t) t) (hgN_sm t)
        (hgR_lp (rk k t) t ht) (hgN_lp t ht) t ht).trans hspec
    -- Step 4: Exhaust `Z_exh N → univ` on `t ≤ M`
    choose JN hJN_prog hJN_ae using h_unbdd_span
    let g_N (N : ℕ) (t : ℝ≥0) (a : α) : ℝ :=
      if timeOf a ≤ t ∧ a ∈ Z_exh N then Φ t a else 0
    let g_full (t : ℝ≥0) (a : α) : ℝ :=
      if timeOf a ≤ t then Φ t a else 0
    have hgfull_sm (t : ℝ≥0) : StronglyMeasurable[mα] (g_full t) := by
      have hm1 : MeasurableSet[mα] {a : α | timeOf a ≤ t} := htime_meas measurableSet_Iic
      have h1 : StronglyMeasurable[mα] (fun a ↦ Φ t a) :=
        hΦ_sm.comp_measurable (hmk_t t)
      have heq : g_full t = ({a | timeOf a ≤ t}).indicator fun a ↦ Φ t a := by
        ext a; by_cases ha : timeOf a ≤ t <;> simp [g_full, ha]
      rw [heq]; exact h1.indicator hm1
    have hgN_sm (N : ℕ) (t : ℝ≥0) : StronglyMeasurable[mα] (g_N N t) := by
      have heq : g_N N t = (Z_exh N).indicator (g_full t) := by
        ext a; by_cases ha : a ∈ Z_exh N <;> simp [g_N, g_full, ha]
      rw [heq]; exact (hgfull_sm t).indicator (hZ_meas N)
    have hgN_lp (N : ℕ) (t : ℝ≥0) (ht : t ≤ (M : ℝ≥0)) : MemLp (g_N N t) 2 (μ M) := by
      refine (hΦ_lp M t ht).mono ((hgN_sm N t).mono hm_le).aestronglyMeasurable
        (.of_forall fun a ↦ ?_)
      dsimp [g_N]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · simp
      · simp
    let err : ℕ → ℝ≥0 → ℝ≥0∞ := fun N t ↦
      ∫⁻ a, (if timeOf a ≤ t then ‖g_N N t a - g_full t a‖ₑ ^ 2 else 0) ∂(μ M)
    have herr_meas (N : ℕ) : Measurable (err N) := by
      let fn : ℝ≥0 × α → ℝ≥0∞ := fun q ↦
        if timeOf q.2 ≤ q.1 then ‖g_N N q.1 q.2 - g_full q.1 q.2‖ₑ ^ 2 else 0
      have hfn_m : Measurable fn := by
        have hg1 : StronglyMeasurable (fun q : ℝ≥0 × α ↦ g_N N q.1 q.2) := by
          have heq : (fun q : ℝ≥0 × α ↦ g_N N q.1 q.2) =
              ({q : ℝ≥0 × α | timeOf q.2 ≤ q.1} ∩ (Set.univ ×ˢ Z_exh N)).indicator
                (Function.uncurry Φ) := by
            ext ⟨t, a⟩; by_cases h : timeOf a ≤ t ∧ a ∈ Z_exh N <;> simp [g_N, h]
          rw [heq]
          exact (hΦ_sm.mono hm_le_prod).indicator
            ((hm_le_prod _ htime_le_set).inter (MeasurableSet.univ.prod (hm_le _ (hZ_meas N))))
        have hg2 : StronglyMeasurable (fun q : ℝ≥0 × α ↦ g_full q.1 q.2) := by
          have heq : (fun q : ℝ≥0 × α ↦ g_full q.1 q.2) =
              {q : ℝ≥0 × α | timeOf q.2 ≤ q.1}.indicator (Function.uncurry Φ) := by
            ext ⟨t, a⟩; by_cases h : timeOf a ≤ t <;> simp [g_full, h]
          rw [heq]
          exact (hΦ_sm.mono hm_le_prod).indicator (hm_le_prod _ htime_le_set)
        exact Measurable.ite (hm_le_prod _ htime_le_set)
          ((hg1.sub hg2).eNorm.pow_const 2) measurable_const
      exact hfn_m.lintegral_prod_right'
    have herr_tend (t : ℝ≥0) (ht : t ≤ (M : ℝ≥0)) : Tendsto (fun N ↦ err N t) atTop (𝓝 0) := by
      let dom : α → ℝ≥0∞ := fun a ↦ if timeOf a ≤ t then ‖Φ t a‖ₑ ^ 2 else 0
      have hdom : (∫⁻ a, dom a ∂(μ M)) ≠ ∞ := by
        have hint := (hΦ_lp M t ht).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        have hfin : (∫⁻ a, ‖‖if timeOf a ≤ t then Φ t a else 0‖ ^ (2 : ℕ)‖ₑ ∂(μ M)) ≠ ∞ := by
          simpa [ENNReal.toReal_ofNat] using hint.2.ne
        convert hfin using 2; ext a
        by_cases hta : timeOf a ≤ t
        · simp only [dom, hta, ↓reduceIte, Real.eNorm_eq_ofReal (sq_nonneg _),
            Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
            Real.norm_eq_abs, sq_abs]
        · simp [dom, hta]
      have hbound (N : ℕ) (a : α) :
          (if timeOf a ≤ t then ‖g_N N t a - g_full t a‖ₑ ^ 2 else 0) ≤ dom a := by
        by_cases hta : timeOf a ≤ t
        · simp only [hta, ↓reduceIte, dom, g_N, g_full]
          by_cases haZ : a ∈ Z_exh N <;> simp [haZ]
        · simp [hta, dom]
      have hm_fn (N : ℕ) : Measurable
          (fun a ↦ if timeOf a ≤ t then ‖g_N N t a - g_full t a‖ₑ ^ 2 else 0) :=
        Measurable.ite ((htime_meas.mono hm_le le_rfl) measurableSet_Iic)
          (((((hgN_sm N t).mono hm_le).sub
            ((hgfull_sm t).mono hm_le)).eNorm).pow_const 2)
          measurable_const
      have hpt (a : α) : Tendsto (fun N ↦
          if timeOf a ≤ t then ‖g_N N t a - g_full t a‖ₑ ^ 2 else 0) atTop (𝓝 0) := by
        have ha_mem : a ∈ ⋃ N, Z_exh N := by rw [hZ_union]; exact Set.mem_univ a
        obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp ha_mem
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have haZ : a ∈ Z_exh N := hZ_mono hN hN₀
        by_cases hta : timeOf a ≤ t <;> simp [g_N, g_full, hta, haZ]
      simpa using tendsto_lintegral_of_dominated_convergence _ hm_fn
        (fun N ↦ .of_forall (hbound N)) hdom (.of_forall hpt)
    have hex_N (k : ℕ) (t : ℝ≥0) :
        ∃ N : ℕ, t ≤ (M : ℝ≥0) → err N t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      by_cases ht : t ≤ (M : ℝ≥0)
      · obtain ⟨N, hN⟩ := ((herr_tend t ht).eventually
          (Iic_mem_nhds (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 8⁻¹) (k + 1)))).exists
        exact ⟨N, fun _ ↦ hN⟩
      · exact ⟨0, fun h ↦ absurd h ht⟩
    let rk : ℕ → ℝ≥0 → ℕ := fun k t ↦ Nat.find (hex_N k t)
    have hrk_meas (k : ℕ) : Measurable (rk k) := by
      refine measurable_find (hex_N k) fun N ↦ ?_
      have heq : {t : ℝ≥0 | t ≤ (M : ℝ≥0) → err N t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1)} =
          {t : ℝ≥0 | (M : ℝ≥0) < t} ∪ {t : ℝ≥0 | err N t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1)} := by
        ext t; simp [imp_iff_not_or]
      rw [heq]
      exact measurableSet_Ioi.union (measurableSet_Iic.preimage (herr_meas N))
    let J_sub : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ JN (rk k t) t ω
    let YM : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ J_sub k t ω)
    refine ⟨YM, isStronglyProgressive_limUnder fun k ↦
      isStronglyProgressive_comp_time_find hJN_prog (hrk_meas k), fun t ht ↦ ?_⟩
    refine ae_tendsto_limUnder_of_eLpNorm_sq_le fun k ↦ ?_
    have hspec : err (rk k t) t ≤ (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := Nat.find_spec (hex_N k t) ht
    have heq_norm : eLpNorm (fun ω ↦ J_sub k t ω - I_op (g_full t) t ω) 2 P =
        eLpNorm (I_op (g_N (rk k t) t) t - I_op (g_full t) t) 2 P :=
      eLpNorm_congr_ae ((hJN_ae (rk k t) t ht).sub .rfl)
    rw [heq_norm]
    exact (hI_iso M (g_N (rk k t) t) (g_full t) (hgN_sm (rk k t) t) (hgfull_sm t)
      (hgN_lp (rk k t) t ht) (hΦ_lp M t ht) t ht).trans hspec
  -- Step 5: Global gluing across `M = 0, 1, 2, ...` via `Nat.ceil t`
  choose YM hYM_prog hYM_ae using hM_step
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ YM ⌈t⌉₊ t ω
  have hY_prog : IsStronglyProgressive ℱ Y := by
    intro T
    let : MeasurableSpace (Set.Iic T × Ω) :=
      (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
    have hceil_m : Measurable (fun q : Set.Iic T × Ω ↦ ⌈q.1.val⌉₊) :=
      (Nat.ceil_mono.measurable).comp (measurable_subtypeVal.comp measurable_fst)
    have heq : (fun q : Set.Iic T × Ω ↦ Y q.1.val q.2) =
        ∑ M ∈ Finset.range (⌈T⌉₊ + 1),
          ({q' : Set.Iic T × Ω | ⌈q'.1.val⌉₊ = M}.indicator fun q' ↦ YM M q'.1.val q'.2) := by
      ext q
      have hle : ⌈q.1.val⌉₊ ≤ ⌈T⌉₊ := Nat.ceil_mono q.1.property
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single ⌈q.1.val⌉₊]
      · simp [Y]
      · intro M _ hM; simp [hM.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    rw [heq]
    exact Finset.stronglyMeasurable_sum (Finset.range (⌈T⌉₊ + 1)) fun M _ ↦
      (hYM_prog M T).indicator ((MeasurableSet.singleton M).preimage hceil_m)
  exact ⟨Y, hY_prog, fun t ↦ hYM_ae ⌈t⌉₊ t (Nat.le_ceil t)⟩

end ParametricStochasticVolterra

end ProbabilityTheory
