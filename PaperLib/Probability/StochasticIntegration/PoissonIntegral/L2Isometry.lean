module

public import PaperLib.Probability.StochasticIntegration.PoissonIntegral.Measure

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Elementary Compensated Poisson Integrals and $L^2$ Itô Isometry

Constructs elementary compensated Poisson integrals on predictable space–time rectangles
`((a, b] × A) × B`, establishes their martingale, right-continuity, and covariance laws, and
extends the resulting $L^2$ isometry uniquely to
`ProbabilityTheory.compensatedPoissonIntegralL2`:

1. **Elementary integrals** (`ProbabilityTheory.elemCompPoisson`): adaptedness, $L^2$ integrability,
   zero expectation, martingale property, a.s. right-continuity, and exact pairwise $L^2$
   covariance.
2. **$L^2$ Itô isometry** (`ProbabilityTheory.compensatedPoissonIntegralL2`): existence, uniqueness,
   indicator evaluation, norm/inner-product preservation, zero mean, horizon-truncation consistency,
   and finite elementary $L^2$ approximation
   (`ProbabilityTheory.exists_elemCompPoisson_sum_approx`).

## Main declarations

* `ProbabilityTheory.elemCompPoisson`, `ProbabilityTheory.elemCompPoisson_apply`.
* `ProbabilityTheory.stronglyAdapted_elemCompPoisson`,
  `ProbabilityTheory.memLp_elemCompPoisson`,
  `ProbabilityTheory.integral_elemCompPoisson_eq_zero`,
  `ProbabilityTheory.martingale_elemCompPoisson`,
  `ProbabilityTheory.ae_rightContinuous_elemCompPoisson`,
  `ProbabilityTheory.integral_mul_elemCompPoisson`.
* `ProbabilityTheory.compensatedPoissonIntegralL2`,
  `ProbabilityTheory.compensatedPoissonIntegralL2_indicatorConstLp`,
  `ProbabilityTheory.eq_compensatedPoissonIntegralL2_of_indicatorConstLp`,
  `ProbabilityTheory.existsUnique_compensatedPoissonIntegralL2_clm`,
  `ProbabilityTheory.norm_compensatedPoissonIntegralL2`,
  `ProbabilityTheory.inner_compensatedPoissonIntegralL2`,
  `ProbabilityTheory.integral_compensatedPoissonIntegralL2_eq_zero`,
  `ProbabilityTheory.compensatedPoissonIntegralL2_trunc_eq`,
  `ProbabilityTheory.exists_elemCompPoisson_sum_approx`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

private lemma Ioc_min_eq_inter (a b t : ℝ≥0) :
    Set.Ioc (min a t) (min b t) = Set.Ioc a b ∩ Set.Ioc 0 t := by
  ext x; simp only [Set.mem_Ioc, Set.mem_inter_iff, le_min_iff, min_lt_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨Or.inl h1, h2, h3⟩⟩
  rcases h1 with hax | htx
  · exact ⟨⟨hax, h2⟩, ⟨(zero_le (a := a)).trans_lt hax, h3⟩⟩
  · exact absurd h3 htx.not_ge

private lemma timeMeasure_Ioc_eq_nnvolume (a b t : ℝ≥0) :
    TauCeti.Probability.timeMeasure t (Set.Ioc a b) =
      TauCeti.nnvolume (Set.Ioc (min a t) (min b t)) := by
  rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc, ← Ioc_min_eq_inter, nnvolume_def]

private lemma stronglyMeasurable_finset_sum {ι Ω : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by
      simpa only [Finset.sum_empty] using
        (stronglyMeasurable_const : StronglyMeasurable[m] (fun _ ↦ (0 : ℝ))))
    fun a s ha ih hf ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace ProbabilityTheory

/-! ### Elementary compensated Poisson integrals and `L²` isometry `compensatedPoissonIntegralL2` -/

section ElementaryAndL2

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]

/-- Elementary compensated Poisson integral on a predictable rectangle `((a, b] × A) × B`. -/
@[expose] def elemCompPoisson (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (a b : ℝ≥0)
    (A : Set Ω) (B : Set Z) (t : ℝ≥0) (ω : Ω) : ℝ :=
  A.indicator (1 : Ω → ℝ) ω * ((N ω (Set.Ioc (min a t) (min b t) ×ˢ B)).toReal -
    (TauCeti.Probability.timeMeasure t (Set.Ioc a b)).toReal * (ν B).toReal)

omit mΩ in
/-- Function-level unfolding lemma for `ProbabilityTheory.elemCompPoisson`. -/
lemma elemCompPoisson_def (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (a b : ℝ≥0)
    (A : Set Ω) (B : Set Z) :
    elemCompPoisson N ν a b A B = fun t ω ↦ A.indicator (1 : Ω → ℝ) ω *
      ((N ω (Set.Ioc (min a t) (min b t) ×ˢ B)).toReal -
        (TauCeti.Probability.timeMeasure t (Set.Ioc a b)).toReal * (ν B).toReal) := rfl

omit mΩ in
/-- Pointwise evaluation formula for `ProbabilityTheory.elemCompPoisson`. -/
@[simp, grind =]
theorem elemCompPoisson_apply (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (a b : ℝ≥0)
    (A : Set Ω) (B : Set Z) (t : ℝ≥0) (ω : Ω) :
    elemCompPoisson N ν a b A B t ω = A.indicator (1 : Ω → ℝ) ω *
      ((N ω (Set.Ioc (min a t) (min b t) ×ˢ B)).toReal -
        (TauCeti.Probability.timeMeasure t (Set.Ioc a b)).toReal * (ν B).toReal) := rfl

omit mΩ in
private lemma elemCompPoisson_self (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (a : ℝ≥0)
    (A : Set Ω) (B : Set Z) (t : ℝ≥0) : elemCompPoisson N ν a a A B t = 0 := by
  ext ω; simp [elemCompPoisson_apply]

omit mΩ in
private lemma elemCompPoisson_eq_zero_of_le {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
    {a b t : ℝ≥0} (hab : a ≤ b) (hta : t ≤ a) (A : Set Ω) (B : Set Z) :
    elemCompPoisson N ν a b A B t = 0 := by
  ext ω
  have hemp : Set.Ioc (min a t) (min b t) = ∅ := by
    rw [min_eq_right hta, min_eq_right (hta.trans hab), Set.Ioc_self]
  have hm0 : TauCeti.Probability.timeMeasure t (Set.Ioc a b) = 0 := by
    rw [timeMeasure_Ioc_eq_nnvolume, hemp, measure_empty]
  simp [elemCompPoisson_apply, hemp, hm0]

omit mΩ in
private lemma elemCompPoisson_eq_of_le {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
    {a b s t : ℝ≥0} (hab : a ≤ b) (hbs : b ≤ s) (hst : s ≤ t) (A : Set Ω) (B : Set Z) :
    elemCompPoisson N ν a b A B s = elemCompPoisson N ν a b A B t := by
  ext ω; simp only [elemCompPoisson_apply, timeMeasure_Ioc_eq_nnvolume, min_eq_left hbs,
    min_eq_left (hab.trans hbs), min_eq_left (hbs.trans hst),
    min_eq_left ((hab.trans hbs).trans hst)]

private lemma timeMeasure_Ioc_toReal_of_le {a b t : ℝ≥0} (hab : a ≤ b) :
    (TauCeti.Probability.timeMeasure t (Set.Ioc a b)).toReal =
      ((min b t : ℝ≥0) : ℝ) - ((min a t : ℝ≥0) : ℝ) := by
  rw [timeMeasure_Ioc_eq_nnvolume, nnvolume_Ioc, ENNReal.coe_toReal,
    NNReal.coe_sub (min_le_min_right t hab)]

private lemma centered_Ioc_props {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {c d : ℝ≥0} (hcd : c ≤ d) {B : Set Z} (hB : MeasurableSet B) (hνB : ν B < ∞) :
    let Δ := fun ω ↦ (N ω (Set.Ioc c d ×ˢ B)).toReal - ((d : ℝ) - c) * (ν B).toReal
    MemLp Δ 2 P ∧ (∫ ω, Δ ω ∂P = 0) ∧ (∫ ω, Δ ω ^ 2 ∂P = ((d : ℝ) - c) * (ν B).toReal) := by
  have := hN.isProbabilityMeasure; intro Δ
  have hfin : (TauCeti.nnvolume.prod ν) (Set.Ioc c d ×ˢ B) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνB
  have hlaw : HasLaw (fun ω ↦ (N ω (Set.Ioc c d ×ˢ B)).toReal)
      (Po(ℝ, (TauCeti.nnvolume (Set.Ioc c d) * ν B).toNNReal)) P := by
    have h0 := (hasLaw_map (P := poissonMeasure
        ((TauCeti.nnvolume.prod ν) (Set.Ioc c d ×ˢ B)).toNNReal)
      (X := (Nat.cast : ℕ → ℝ)) Measurable.of_discrete.aemeasurable).comp
      (hN.isPoisson.hasLaw_natFloor (measurableSet_Ioc.prod hB) hfin)
    rw [Measure.prod_prod] at h0; refine h0.congr ?_
    filter_upwards [hN.isPoisson.ae_exists_eq_natCast (measurableSet_Ioc.prod hB) hfin]
      with ω ⟨n, hn⟩; simp [Function.comp_apply, hn]
  have hr : ((TauCeti.nnvolume (Set.Ioc c d) * ν B).toNNReal : ℝ) =
      ((d : ℝ) - c) * (ν B).toReal := by
    rw [nnvolume_Ioc, ← ENNReal.coe_toNNReal hνB.ne, ← ENNReal.coe_mul, ENNReal.toNNReal_coe]
    simp [NNReal.coe_sub hcd, ENNReal.toReal]
  have hLp2 : MemLp (fun ω ↦ (N ω (Set.Ioc c d ×ˢ B)).toReal) 2 P := by
    have hm := TauCeti.Probability.memLp_id_map_cast_poissonMeasure
      (TauCeti.nnvolume (Set.Ioc c d) * ν B).toNNReal 2
    rw [← hlaw.map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable hlaw.aemeasurable).mp hm
  have hmean := (TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw).trans hr
  have hvar := (TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw).trans hr
  refine ⟨hLp2.sub (memLp_const _), ?_, ?_⟩
  · rw [integral_sub (hLp2.integrable one_le_two) (integrable_const _), hmean, integral_const,
      probReal_univ, one_smul, sub_self]
  · simpa [Δ, variance_eq_integral hLp2.aemeasurable, hmean] using hvar

/-- Elementary compensated Poisson integrals on predictable rectangles are strongly adapted. -/
theorem stronglyAdapted_elemCompPoisson {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {a b : ℝ≥0} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) {B : Set Z}
    (hB : MeasurableSet B) : StronglyAdapted ℱ (elemCompPoisson N ν a b A B) := by
  intro t; rcases le_or_gt t a with hta | hat
  · rw [elemCompPoisson_eq_zero_of_le hab hta A B]; exact stronglyMeasurable_zero
  · exact ((Measurable.stronglyMeasurable (mα := ℱ t)
      (@measurable_const _ _ _ (ℱ t) _ |>.indicator (ℱ.mono hat.le A hA)))).mul
      (((hN.measurable_eval_Ioc_min a b t hB).ennreal_toReal).stronglyMeasurable.sub
        stronglyMeasurable_const)

/-- Elementary compensated Poisson integrals on finite-intensity predictable rectangles belong to
`L²(P)` at every time `t`. -/
theorem memLp_elemCompPoisson {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {a b : ℝ≥0} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) {B : Set Z}
    (hB : MeasurableSet B) (hνB : ν B < ∞) (t : ℝ≥0) :
    MemLp (elemCompPoisson N ν a b A B t) 2 P := by
  rcases le_or_gt t a with hta | hat
  · rw [elemCompPoisson_eq_zero_of_le hab hta A B]; exact MemLp.zero
  · have hind : elemCompPoisson N ν a b A B t = A.indicator (fun ω ↦
        (N ω (Set.Ioc (min a t) (min b t) ×ˢ B)).toReal -
          ((min b t : ℝ≥0) - (min a t : ℝ≥0)) * (ν B).toReal) := by
      ext ω; simp only [elemCompPoisson_apply, timeMeasure_Ioc_toReal_of_le hab]
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hind]
    exact (centered_Ioc_props hN (min_le_min_right t hab) hB hνB).1.indicator
      (ℱ.le a A hA).nullMeasurableSet

/-- Elementary compensated Poisson integrals have zero expectation at every time `t`. -/
theorem integral_elemCompPoisson_eq_zero {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {a b : ℝ≥0} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) {B : Set Z}
    (hB : MeasurableSet B) (hνB : ν B < ∞) (t : ℝ≥0) :
    ∫ ω, elemCompPoisson N ν a b A B t ω ∂P = 0 := by
  have := hN.isProbabilityMeasure; rcases le_or_gt t a with hta | hat
  · rw [elemCompPoisson_eq_zero_of_le hab hta A B]; simp
  · obtain ⟨hΔLp, hΔ0, -⟩ := centered_Ioc_props hN (min_le_min_right t hab) hB hνB
    let Δ : Ω → ℝ := fun ω ↦ (N ω (Set.Ioc (min a t) (min b t) ×ˢ B)).toReal -
      ((min b t : ℝ≥0) - (min a t : ℝ≥0)) * (ν B).toReal
    have hindep : IndepFun (A.indicator (1 : Ω → ℝ)) Δ P :=
      (hN.indepFun_eval_of_subset_Ioi a (measurableSet_Ioc.prod hB)
        (fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨(min_eq_left hat.le).symm ▸ hx.1, trivial⟩)
        (@measurable_const _ _ _ (ℱ a) _ |>.indicator hA)).symm.comp
        measurable_id (ENNReal.measurable_toReal.sub measurable_const)
    have hAe : AEStronglyMeasurable (A.indicator (1 : Ω → ℝ)) P :=
      ((@measurable_const _ _ _ (ℱ a) _ |>.indicator hA).mono (ℱ.le a) le_rfl).aestronglyMeasurable
    calc ∫ ω, elemCompPoisson N ν a b A B t ω ∂P
        = ∫ ω, A.indicator (1 : Ω → ℝ) ω * Δ ω ∂P := by
          simp_rw [elemCompPoisson_apply, timeMeasure_Ioc_toReal_of_le hab, Δ]
      _ = (∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P) * ∫ ω, Δ ω ∂P :=
          hindep.integral_fun_mul_eq_mul_integral hAe hΔLp.aestronglyMeasurable
      _ = 0 := by dsimp only [Δ] at hΔ0; rw [hΔ0, mul_zero]

private lemma condExp_indicator_mul_centered_Ioc_eq_zero {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {r c d : ℝ≥0} (hrc : r ≤ c) (hcd : c ≤ d)
    {A : Set Ω} (hA : MeasurableSet[ℱ r] A) {B : Set Z} (hB : MeasurableSet B)
    (hνB : ν B < ∞) :
    P[A.indicator (1 : Ω → ℝ) *
      (fun ω ↦ (N ω (Set.Ioc c d ×ˢ B)).toReal - ((d : ℝ) - c) * (ν B).toReal) | ℱ r] =ᵐ[P] 0 := by
  have := hN.isProbabilityMeasure
  let Δ : Ω → ℝ := fun ω ↦ (N ω (Set.Ioc c d ×ˢ B)).toReal - ((d : ℝ) - c) * (ν B).toReal
  obtain ⟨hΔLp, hΔ0, -⟩ := centered_Ioc_props hN hcd hB hνB
  have hN_ind : Indep (.comap Δ inferInstance) (ℱ r) P := by
    refine indep_of_indep_of_le_left (hN.indep_of_subset_Ioi r (E := Set.Ioc c d ×ˢ B)
      (measurableSet_Ioc.prod hB) fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨hrc.trans_lt hx.1, trivial⟩) ?_
    change MeasurableSpace.comap ((fun x : ℝ≥0∞ ↦ x.toReal - ((d : ℝ) - c) * (ν B).toReal) ∘
      (fun ω ↦ N ω (Set.Ioc c d ×ˢ B))) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (ENNReal.measurable_toReal.sub measurable_const).comap_le
  have hΔ_meas : Measurable Δ := ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp
    hN.measurable).ennreal_toReal.sub measurable_const
  have hΔcond : P[Δ | ℱ r] =ᵐ[P] 0 :=
    (condExp_indep_eq hΔ_meas.comap_le (ℱ.le r) (comap_measurable Δ).stronglyMeasurable
      hN_ind).trans (by dsimp only [Δ] at hΔ0; rw [hΔ0]; rfl)
  have hA_sm : StronglyMeasurable[ℱ r] (A.indicator (1 : Ω → ℝ)) :=
    Measurable.stronglyMeasurable (mα := ℱ r) (@measurable_const _ _ _ (ℱ r) _ |>.indicator hA)
  have hprod_int : Integrable (A.indicator (1 : Ω → ℝ) * Δ) P :=
    (hΔLp.indicator (ℱ.le r A hA).nullMeasurableSet).integrable one_le_two |>.congr
      (.of_forall fun ω ↦ by by_cases h : ω ∈ A <;> simp [h, Δ])
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hA_sm hprod_int
    (hΔLp.integrable one_le_two), hΔcond] with ω hm hz
  change P[A.indicator 1 * Δ | ℱ r] ω = _ at hm; rw [hm, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]

/-- Elementary compensated Poisson integrals on predictable rectangles are `ℱ`-martingales. -/
theorem martingale_elemCompPoisson {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {a b : ℝ≥0} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) {B : Set Z}
    (hB : MeasurableSet B) (hνB : ν B < ∞) : Martingale (elemCompPoisson N ν a b A B) ℱ P := by
  have := hN.isProbabilityMeasure; let X := elemCompPoisson N ν a b A B
  have hadap := stronglyAdapted_elemCompPoisson hN hab hA hB
  have hint (t : ℝ≥0) : Integrable (X t) P :=
    (memLp_elemCompPoisson hN hab hA hB hνB t).integrable one_le_two
  refine ⟨hadap, fun {s t} hst ↦ ?_⟩
  rcases le_or_gt t a with hta | hat
  · rw [elemCompPoisson_eq_zero_of_le hab hta A B,
      elemCompPoisson_eq_zero_of_le hab (hst.trans hta) A B]
    exact EventuallyEq.of_eq condExp_zero
  · rcases le_or_gt s a with hsa | has
    · rw [elemCompPoisson_eq_zero_of_le hab hsa A B]
      have hXa : P[X t | ℱ a] =ᵐ[P] 0 := by
        have heq : X t = A.indicator (1 : Ω → ℝ) * fun ω ↦
            (N ω (Set.Ioc a (min b t) ×ˢ B)).toReal -
              (((min b t : ℝ≥0) : ℝ) - a) * (ν B).toReal := by
          ext ω; simp only [X, Pi.mul_apply, elemCompPoisson_apply]
          rw [min_eq_left hat.le, timeMeasure_Ioc_toReal_of_le hab, min_eq_left hat.le]
        rw [heq]
        exact condExp_indicator_mul_centered_Ioc_eq_zero hN le_rfl (le_min hab hat.le) hA hB hνB
      exact (condExp_condExp_of_le (ℱ.mono hsa) (ℱ.le a)).symm.trans
        ((condExp_congr_ae hXa).trans (EventuallyEq.of_eq condExp_zero))
    · have hmin_st : min b s ≤ min b t := min_le_min_left b hst
      have ha_le_bs : a ≤ min b s := le_min hab has.le
      have hfin_at : (TauCeti.nnvolume.prod ν) (Set.Ioc a (min b t) ×ˢ B) < ∞ := by
        rw [Measure.prod_prod, nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνB
      let Δst : Ω → ℝ := fun ω ↦ (N ω (Set.Ioc (min b s) (min b t) ×ˢ B)).toReal -
        (((min b t : ℝ≥0) : ℝ) - ((min b s : ℝ≥0) : ℝ)) * (ν B).toReal
      obtain ⟨hΔLp, -, -⟩ := centered_Ioc_props hN hmin_st hB hνB
      have hsplit : X t =ᵐ[P] X s + A.indicator (1 : Ω → ℝ) * Δst := by
        filter_upwards [hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod hB)
            ((measure_mono (Set.prod_mono_left (Set.Ioc_subset_Ioc_right hmin_st))).trans_lt
              hfin_at),
          hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod hB)
            ((measure_mono (Set.prod_mono_left (Set.Ioc_subset_Ioc_left ha_le_bs))).trans_lt
              hfin_at)] with ω hω1 hω2
        have hm_union : (N ω (Set.Ioc a (min b t) ×ˢ B)).toReal =
            (N ω (Set.Ioc a (min b s) ×ˢ B)).toReal +
              (N ω (Set.Ioc (min b s) (min b t) ×ˢ B)).toReal := by
          rw [← Set.Ioc_union_Ioc_eq_Ioc ha_le_bs hmin_st, Set.union_prod,
            measure_union (Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le le_rfl)))
              (measurableSet_Ioc.prod hB), ENNReal.toReal_add hω1.ne hω2.ne]
        simp only [X, Pi.add_apply, Pi.mul_apply, elemCompPoisson_apply, min_eq_left hat.le,
          min_eq_left has.le, timeMeasure_Ioc_toReal_of_le hab, hm_union, Δst]; ring
      have h_inc_zero : P[A.indicator (1 : Ω → ℝ) * Δst | ℱ s] =ᵐ[P] 0 := by
        rcases le_or_gt b s with hbs | hsb
        · have heq0 : Δst = 0 := by
            ext ω; simp [Δst, min_eq_left hbs, min_eq_left (hbs.trans hst)]
          rw [heq0, mul_zero]; exact EventuallyEq.of_eq condExp_zero
        · exact condExp_indicator_mul_centered_Ioc_eq_zero hN (le_min hsb.le le_rfl) hmin_st
            (ℱ.mono has.le A hA) hB hνB
      have hprod_int : Integrable (A.indicator (1 : Ω → ℝ) * Δst) P :=
        (hΔLp.indicator (ℱ.le a A hA).nullMeasurableSet).integrable one_le_two |>.congr
          (.of_forall fun ω ↦ by by_cases h : ω ∈ A <;> simp [h, Δst])
      filter_upwards [(condExp_congr_ae hsplit).trans (condExp_add (hint s) hprod_int (ℱ s)),
        EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) (hadap s) (hint s)),
        h_inc_zero] with ω h1 h2 h3
      change P[X t | ℱ s] ω = _ at h1; change P[X s | ℱ s] ω = _ at h2
      rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]

/-- Elementary compensated Poisson integrals have `P`-almost surely right-continuous sample
paths on `[0, ∞)`. -/
theorem ae_rightContinuous_elemCompPoisson {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (a b : ℝ≥0) (A : Set Ω) {B : Set Z} (hB : MeasurableSet B) (hνB : ν B < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u ↦ elemCompPoisson N ν a b A B u ω) (Set.Ioi t) t := by
  have hfin_nat (n : ℕ) : (TauCeti.nnvolume.prod ν) (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνB
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦
    hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod hB) (hfin_nat n)] with ω hω t
  have hcont_tm : Continuous fun u : ℝ≥0 ↦
      (TauCeti.Probability.timeMeasure u (Set.Ioc a b)).toReal := by
    have htm_eq : (fun u : ℝ≥0 ↦ (TauCeti.Probability.timeMeasure u (Set.Ioc a b)).toReal) =
        fun u : ℝ≥0 ↦ max (min (b : ℝ) (u : ℝ) - (a : ℝ)) 0 := by
      ext u; rw [timeMeasure_Ioc, ENNReal.toReal_ofReal']; simp [NNReal.coe_min]
    rw [htm_eq]
    exact ((continuous_const.min NNReal.continuous_coe).sub continuous_const).max continuous_const
  refine continuousWithinAt_const.mul (ContinuousWithinAt.sub ?_
    ((hcont_tm.continuousAt.continuousWithinAt).mul continuousWithinAt_const))
  let f : ℝ≥0 → ℝ≥0∞ := fun u ↦ N ω (Set.Ioc (min a u) (min b u) ×ˢ B)
  have hf_eq (u : ℝ≥0) : f u = N ω ((Set.Ioc a b ×ˢ B) ∩ (Set.Ioc 0 u ×ˢ Set.univ)) := by
    dsimp [f]; rw [Ioc_min_eq_inter]; congr 1; ext ⟨x, z⟩
    simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true]; tauto
  have hf_mono : Monotone f := fun u v huv ↦ by
    rw [hf_eq u, hf_eq v]
    exact measure_mono
      (Set.inter_subset_inter_right _ (Set.prod_mono_left (Set.Ioc_subset_Ioc_right huv)))
  obtain ⟨n, hn⟩ := exists_nat_gt (t + 1)
  have hf_top : f (t + 1) < ∞ := by
    rw [hf_eq (t + 1)]
    exact (measure_mono fun ⟨_, _⟩ ⟨⟨_, hz⟩, hx, _⟩ ↦
      ⟨⟨hx.1, hx.2.trans hn.le⟩, hz⟩).trans_lt (hω n)
  have htend_seq : Tendsto (fun k : ℕ ↦ f (t + 1 / ((k : ℝ≥0) + 1))) atTop (𝓝 (f t)) := by
    simp_rw [hf_eq]
    have hanti : Antitone fun k : ℕ ↦
        (Set.Ioc a b ×ˢ B) ∩ (Set.Ioc 0 (t + 1 / ((k : ℝ≥0) + 1)) ×ˢ Set.univ) :=
      fun _ _ hij ↦ Set.inter_subset_inter_right _ (Set.prod_mono_left (Set.Ioc_subset_Ioc_right
        (add_le_add_right (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hij 1)) t)))
    have hinter :
        (⋂ k : ℕ, (Set.Ioc a b ×ˢ B) ∩ (Set.Ioc 0 (t + 1 / ((k : ℝ≥0) + 1)) ×ˢ Set.univ)) =
          (Set.Ioc a b ×ˢ B) ∩ (Set.Ioc 0 t ×ˢ Set.univ) := by
      ext ⟨x, z⟩; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
        Set.mem_univ, and_true]
      refine ⟨fun h ↦ ⟨(h 0).1, (h 0).2.1, ?_⟩, fun h k ↦ ⟨h.1, h.2.1, h.2.2.trans le_self_add⟩⟩
      by_contra hxt; push Not at hxt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hxt))
      have hle := NNReal.coe_le_coe.mpr (h k).2.2
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] at hle
      linarith
    have hfin0 : N ω ((Set.Ioc a b ×ˢ B) ∩ (Set.Ioc 0 (t + 1 / (((0 : ℕ) : ℝ≥0) + 1)) ×ˢ
        Set.univ)) ≠ ∞ := by simpa [hf_eq (t + 1)] using hf_top.ne
    have hlim := tendsto_measure_iInter_atTop (fun _ ↦ ((measurableSet_Ioc.prod hB).inter
      (measurableSet_Ioc.prod MeasurableSet.univ)).nullMeasurableSet) hanti ⟨0, hfin0⟩
    rwa [hinter] at hlim
  have hf_rc : ContinuousWithinAt f (Set.Ioi t) t := by
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha ↦ eventually_nhdsWithin_of_forall fun u hu ↦ ha.trans_le (hf_mono hu.le),
      fun b hb ↦ ?_⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.1 htend_seq).2 b hb)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t
        (by positivity : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 1)))] with u hu _
    exact (hf_mono hu.le).trans_lt (hk k le_rfl)
  exact (ENNReal.continuousAt_toReal
    ((hf_mono le_self_add).trans_lt hf_top).ne).comp_continuousWithinAt hf_rc

/-! #### Pairwise `L²(P)` covariance of elementary compensated Poisson integrals -/

private lemma integral_mul_elemCompPoisson_disjoint {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {c₁ d₁ c₂ d₂ t : ℝ≥0} (hc₁ : c₁ ≤ d₁)
    (hd₁ : d₁ ≤ c₂) (hc₂ : c₂ ≤ d₂) (hd₂ : d₂ ≤ t) {A₁ A₂ : Set Ω}
    (hA₁ : MeasurableSet[ℱ c₁] A₁) (hA₂ : MeasurableSet[ℱ c₂] A₂) {B₁ B₂ : Set Z}
    (hB₁ : MeasurableSet B₁) (hν₁ : ν B₁ < ∞) (hB₂ : MeasurableSet B₂) (hν₂ : ν B₂ < ∞) :
    ∫ ω, elemCompPoisson N ν c₁ d₁ A₁ B₁ t ω * elemCompPoisson N ν c₂ d₂ A₂ B₂ t ω ∂P = 0 := by
  have := hN.isProbabilityMeasure; let X₁ := elemCompPoisson N ν c₁ d₁ A₁ B₁ t
  have hX₁_eq : X₁ = elemCompPoisson N ν c₁ d₁ A₁ B₁ d₁ :=
    (elemCompPoisson_eq_of_le hc₁ le_rfl (hd₁.trans (hc₂.trans hd₂)) A₁ B₁).symm
  have hA₂_sm : StronglyMeasurable[ℱ c₂] (A₂.indicator (1 : Ω → ℝ)) :=
    Measurable.stronglyMeasurable (mα := ℱ c₂) (@measurable_const _ _ _ (ℱ c₂) _ |>.indicator hA₂)
  have hW_sm : StronglyMeasurable[ℱ c₂] (fun ω ↦ X₁ ω * A₂.indicator (1 : Ω → ℝ) ω) :=
    ((hX₁_eq ▸ stronglyAdapted_elemCompPoisson hN hc₁ hA₁ hB₁ d₁).mono (ℱ.mono hd₁)).mul hA₂_sm
  have hW_Lp : MemLp (fun ω ↦ X₁ ω * A₂.indicator (1 : Ω → ℝ) ω) 2 P :=
    (memLp_elemCompPoisson hN hc₁ hA₁ hB₁ hν₁ t).indicator
      (ℱ.le c₂ A₂ hA₂).nullMeasurableSet |>.ae_eq
      (.of_forall fun ω ↦ by by_cases h : ω ∈ A₂ <;> simp [h, X₁])
  obtain ⟨hΔLp, hΔ0, -⟩ := centered_Ioc_props hN hc₂ hB₂ hν₂
  let Δ₂ : Ω → ℝ := fun ω ↦ (N ω (Set.Ioc c₂ d₂ ×ˢ B₂)).toReal - ((d₂ : ℝ) - c₂) * (ν B₂).toReal
  have hindep : IndepFun (fun ω ↦ X₁ ω * A₂.indicator (1 : Ω → ℝ) ω) Δ₂ P :=
    (hN.indepFun_eval_of_subset_Ioi c₂ (measurableSet_Ioc.prod hB₂)
      (fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨hx.1, trivial⟩) hW_sm.measurable).symm.comp
      measurable_id (ENNReal.measurable_toReal.sub measurable_const)
  calc ∫ ω, X₁ ω * elemCompPoisson N ν c₂ d₂ A₂ B₂ t ω ∂P
      = ∫ ω, (X₁ ω * A₂.indicator (1 : Ω → ℝ) ω) * Δ₂ ω ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          simp only [elemCompPoisson_apply, timeMeasure_Ioc_toReal_of_le hc₂,
            min_eq_left (hc₂.trans hd₂), min_eq_left hd₂, Δ₂]; ring)
    _ = (∫ ω, X₁ ω * A₂.indicator (1 : Ω → ℝ) ω ∂P) * ∫ ω, Δ₂ ω ∂P :=
        hindep.integral_fun_mul_eq_mul_integral hW_Lp.aestronglyMeasurable hΔLp.aestronglyMeasurable
    _ = 0 := by dsimp only [Δ₂] at hΔ0; rw [hΔ0, mul_zero]

private lemma integral_mul_elemCompPoisson_same {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {c d t : ℝ≥0} (hcd : c ≤ d) (hdt : d ≤ t)
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet[ℱ c] A₁) (hA₂ : MeasurableSet[ℱ c] A₂)
    {B₁ B₂ : Set Z} (hB₁ : MeasurableSet B₁) (hν₁ : ν B₁ < ∞) (hB₂ : MeasurableSet B₂)
    (hν₂ : ν B₂ < ∞) :
    ∫ ω, elemCompPoisson N ν c d A₁ B₁ t ω * elemCompPoisson N ν c d A₂ B₂ t ω ∂P =
      ((d : ℝ) - c) * P.real (A₁ ∩ A₂) * (ν (B₁ ∩ B₂)).toReal := by
  have := hN.isProbabilityMeasure
  let Δ (B : Set Z) (ω : Ω) : ℝ := (N ω (Set.Ioc c d ×ˢ B)).toReal - ((d : ℝ) - c) * (ν B).toReal
  have hA_int : MemLp ((A₁ ∩ A₂).indicator (1 : Ω → ℝ)) 2 P :=
    memLp_indicator_const 2 (ℱ.le c _ (hA₁.inter hA₂)).nullMeasurableSet 1
      (Or.inr (measure_ne_top _ _))
  have hΔ_meas {B : Set Z} (hB : MeasurableSet B) :
      Measurable[.comap (fun ω ↦ (N ω).restrict (Set.Ioi c ×ˢ Set.univ)) inferInstance] (Δ B) := by
    have heq : Δ B = (fun μ : Measure (ℝ≥0 × Z) ↦
        (μ (Set.Ioc c d ×ˢ B)).toReal - ((d : ℝ) - c) * (ν B).toReal) ∘
        (fun ω ↦ (N ω).restrict (Set.Ioi c ×ˢ Set.univ)) := by
      ext ω; rw [Function.comp_apply, Measure.restrict_apply (measurableSet_Ioc.prod hB),
        Set.inter_eq_left.mpr fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨hx.1, trivial⟩]
    rw [heq]; exact ((ENNReal.measurable_toReal.comp (Measure.measurable_coe
      (measurableSet_Ioc.prod hB))).sub measurable_const).comp (comap_measurable _)
  have hindep : IndepFun ((A₁ ∩ A₂).indicator (1 : Ω → ℝ)) (fun ω ↦ Δ B₁ ω * Δ B₂ ω) P :=
    (IndepFun_iff_Indep _ _ _).mpr <| indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hN.indep_restrict_Ioi c).symm
        (@measurable_const _ _ _ (ℱ c) _ |>.indicator (hA₁.inter hA₂)).comap_le)
      ((hΔ_meas hB₁).mul (hΔ_meas hB₂)).comap_le
  have hΔ₁Lp := (centered_Ioc_props hN hcd hB₁ hν₁).1
  have hΔ₂Lp := (centered_Ioc_props hN hcd hB₂ hν₂).1
  have hprod_eq : (fun ω ↦ elemCompPoisson N ν c d A₁ B₁ t ω * elemCompPoisson N ν c d A₂ B₂ t ω) =
      fun ω ↦ (A₁ ∩ A₂).indicator (1 : Ω → ℝ) ω * (Δ B₁ ω * Δ B₂ ω) := by
    ext ω; simp only [elemCompPoisson_apply, timeMeasure_Ioc_toReal_of_le hcd,
      min_eq_left (hcd.trans hdt), min_eq_left hdt, Δ]
    by_cases h1 : ω ∈ A₁ <;> by_cases h2 : ω ∈ A₂ <;> simp [h1, h2]
  rw [hprod_eq, hindep.integral_fun_mul_eq_mul_integral hA_int.aestronglyMeasurable
    (hΔ₁Lp.integrable_mul hΔ₂Lp).aestronglyMeasurable,
    integral_indicator_one (ℱ.le c _ (hA₁.inter hA₂)), measureReal_def]
  let C : Fin 3 → Set Z := ![B₁ \ B₂, B₁ ∩ B₂, B₂ \ B₁]
  have hCm : ∀ i, MeasurableSet (C i) := fun i ↦ by
    fin_cases i <;> [exact hB₁.diff hB₂; exact hB₁.inter hB₂; exact hB₂.diff hB₁]
  have hCν : ∀ i, ν (C i) < ∞ := fun i ↦ by
    fin_cases i <;> [exact (measure_mono Set.sdiff_subset).trans_lt hν₁;
      exact (measure_mono Set.inter_subset_left).trans_lt hν₁;
      exact (measure_mono Set.sdiff_subset).trans_lt hν₂]
  have hCfin (i : Fin 3) : (TauCeti.nnvolume.prod ν) (Set.Ioc c d ×ˢ C i) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hCν i)
  have hCiid : iIndepFun (fun i : Fin 3 ↦ Δ (C i)) P :=
    (hN.isPoisson.iIndepFun (fun i ↦ measurableSet_Ioc.prod (hCm i)) hCfin fun i j hij ↦
      Set.disjoint_prod.mpr (Or.inr (by
        fin_cases i <;> fin_cases j <;> simp_all [C, Set.disjoint_left]))).comp
      (fun i (x : ℝ≥0∞) ↦ x.toReal - ((d : ℝ) - c) * (ν (C i)).toReal)
      (fun _ ↦ ENNReal.measurable_toReal.sub measurable_const)
  have hCprops (i : Fin 3) :
      MemLp (Δ (C i)) 2 P ∧ (∫ ω, Δ (C i) ω ∂P = 0) ∧
        (∫ ω, Δ (C i) ω ^ 2 ∂P = ((d : ℝ) - c) * (ν (C i)).toReal) :=
    centered_Ioc_props hN hcd (hCm i) (hCν i)
  have hsplit_union (B : Set Z) {i j : Fin 3} (hij : Disjoint (C i) (C j)) (hB_eq : B = C i ∪ C j) :
      Δ B =ᵐ[P] Δ (C i) + Δ (C j) := by
    have hν_u : (ν B).toReal = (ν (C i)).toReal + (ν (C j)).toReal := by
      rw [hB_eq, measure_union hij (hCm j), ENNReal.toReal_add (hCν i).ne (hCν j).ne]
    filter_upwards [hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod (hCm i)) (hCfin i),
      hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod (hCm j)) (hCfin j)] with ω hi hj
    have hN_u : (N ω (Set.Ioc c d ×ˢ B)).toReal =
        (N ω (Set.Ioc c d ×ˢ C i)).toReal + (N ω (Set.Ioc c d ×ˢ C j)).toReal := by
      rw [hB_eq, Set.prod_union, measure_union (Set.disjoint_prod.mpr (Or.inr hij))
        (measurableSet_Ioc.prod (hCm j)), ENNReal.toReal_add hi.ne hj.ne]
    simp only [Δ, Pi.add_apply, hN_u, hν_u]; ring
  have hcross {i j : Fin 3} (hij : i ≠ j) : ∫ ω, Δ (C i) ω * Δ (C j) ω ∂P = 0 := by
    rw [(hCiid.indepFun hij).integral_fun_mul_eq_mul_integral (hCprops i).1.aestronglyMeasurable
      (hCprops j).1.aestronglyMeasurable, (hCprops i).2.1, zero_mul]
  have hΔ_int : ∫ ω, Δ B₁ ω * Δ B₂ ω ∂P = ((d : ℝ) - c) * (ν (B₁ ∩ B₂)).toReal := by
    have h1 := hsplit_union B₁ (i := 0) (j := 1) (by simp [C, Set.disjoint_left]; tauto)
      (by ext z; by_cases h1 : z ∈ B₁ <;> by_cases h2 : z ∈ B₂ <;> simp [C, h1])
    have h2 := hsplit_union B₂ (i := 2) (j := 1) (by simp [C, Set.disjoint_left]; tauto)
      (by ext z; by_cases h1 : z ∈ B₁ <;> by_cases h2 : z ∈ B₂ <;> simp [C, h1])
    let P4 : Fin 4 → Ω → ℝ := ![fun ω ↦ Δ (C 0) ω * Δ (C 2) ω, fun ω ↦ Δ (C 0) ω * Δ (C 1) ω,
      fun ω ↦ Δ (C 1) ω * Δ (C 2) ω, fun ω ↦ Δ (C 1) ω ^ 2]
    have hP4_int (k : Fin 4) : Integrable (P4 k) P := by
      fin_cases k
      · exact (hCprops 0).1.integrable_mul (hCprops 2).1
      · exact (hCprops 0).1.integrable_mul (hCprops 1).1
      · exact (hCprops 1).1.integrable_mul (hCprops 2).1
      · exact (hCprops 1).1.integrable_sq
    have heq : (fun ω ↦ Δ B₁ ω * Δ B₂ ω) =ᵐ[P] fun ω ↦ ∑ k : Fin 4, P4 k ω := by
      filter_upwards [h1, h2] with ω hw1 hw2
      simp only [Pi.add_apply, P4, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hw1 hw2 ⊢; rw [hw1, hw2]; ring
    rw [integral_congr_ae heq, integral_finsetSum Finset.univ fun k _ ↦ hP4_int k]
    simp only [Fin.sum_univ_four, P4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hcross (by decide : (0 : Fin 3) ≠ 2), hcross (by decide : (0 : Fin 3) ≠ 1),
      hcross (by decide : (1 : Fin 3) ≠ 2), (hCprops 1).2.2]
    simp [C]
  rw [hΔ_int]; ring

private lemma elemCompPoisson_split {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {a c b t : ℝ≥0} (hac : a ≤ c) (hcb : c ≤ b) (hbt : b ≤ t) (A : Set Ω) {B : Set Z}
    (hB : MeasurableSet B) (hνB : ν B < ∞) :
    elemCompPoisson N ν a b A B t =ᵐ[P]
      elemCompPoisson N ν a c A B t + elemCompPoisson N ν c b A B t := by
  have hfin1 : (TauCeti.nnvolume.prod ν) (Set.Ioc a c ×ˢ B) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνB
  have hfin2 : (TauCeti.nnvolume.prod ν) (Set.Ioc c b ×ˢ B) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνB
  filter_upwards [hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod hB) hfin1,
    hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod hB) hfin2] with ω hω1 hω2
  have hN_u : (N ω (Set.Ioc a b ×ˢ B)).toReal =
      (N ω (Set.Ioc a c ×ˢ B)).toReal + (N ω (Set.Ioc c b ×ˢ B)).toReal := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hac hcb, Set.union_prod,
      measure_union (Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le le_rfl)))
        (measurableSet_Ioc.prod hB), ENNReal.toReal_add hω1.ne hω2.ne]
  simp only [Pi.add_apply, elemCompPoisson_apply, min_eq_left ((hac.trans hcb).trans hbt),
    min_eq_left (hcb.trans hbt), min_eq_left hbt, timeMeasure_Ioc_toReal_of_le (hac.trans hcb),
    timeMeasure_Ioc_toReal_of_le hac, timeMeasure_Ioc_toReal_of_le hcb, hN_u]; ring

omit mΩ in
private lemma elemCompPoisson_clip_right {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
    (a b t : ℝ≥0) (A : Set Ω) (B : Set Z) :
    elemCompPoisson N ν a b A B t = elemCompPoisson N ν a (min b t) A B t := by
  ext ω; simp only [elemCompPoisson_apply, min_assoc, min_self]
  congr 2; rw [timeMeasure_Ioc, timeMeasure_Ioc, min_assoc, min_self]

/-- **Pairwise `L²(P)` covariance of elementary compensated Poisson integrals**: the expectation
of the product at time `t` equals the `compensatedPoissonMeasure ℱ P ν t` measure of the
intersection of the underlying predictable rectangles. -/
theorem integral_mul_elemCompPoisson {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {a₁ b₁ a₂ b₂ : ℝ≥0} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) {A₁ : Set Ω}
    (hA₁ : MeasurableSet[ℱ a₁] A₁) {A₂ : Set Ω} (hA₂ : MeasurableSet[ℱ a₂] A₂) {B₁ : Set Z}
    (hB₁ : MeasurableSet B₁) (hν₁ : ν B₁ < ∞) {B₂ : Set Z} (hB₂ : MeasurableSet B₂)
    (hν₂ : ν B₂ < ∞) (t : ℝ≥0) :
    ∫ ω, elemCompPoisson N ν a₁ b₁ A₁ B₁ t ω * elemCompPoisson N ν a₂ b₂ A₂ B₂ t ω ∂P =
      (compensatedPoissonMeasure ℱ P ν t).real
        (((Set.Ioc a₁ b₁ ×ˢ A₁) ×ˢ B₁) ∩ ((Set.Ioc a₂ b₂ ×ˢ A₂) ×ˢ B₂)) := by
  have := hN.isProbabilityMeasure
  have hinter : ((Set.Ioc a₁ b₁ ×ˢ A₁) ×ˢ B₁) ∩ ((Set.Ioc a₂ b₂ ×ˢ A₂) ×ˢ B₂) =
      (Set.Ioc (max a₁ a₂) (min b₁ b₂) ×ˢ (A₁ ∩ A₂)) ×ˢ (B₁ ∩ B₂) := by
    rw [Set.prod_inter_prod, Set.prod_inter_prod, Set.Ioc_inter_Ioc]
  have hA12 : MeasurableSet[ℱ (max a₁ a₂)] (A₁ ∩ A₂) :=
    (ℱ.mono (le_max_left a₁ a₂) A₁ hA₁).inter (ℱ.mono (le_max_right a₁ a₂) A₂ hA₂)
  rw [hinter, measureReal_def,
    compensatedPoissonMeasure_Ioc_prod_prod ℱ P ν t (max a₁ a₂) (min b₁ b₂) hA12 (hB₁.inter hB₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  rcases le_or_gt t a₁ with ht1 | h1t
  · rw [elemCompPoisson_eq_zero_of_le h₁ ht1 A₁ B₁, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
      (NNReal.coe_le_coe.mpr ((min_le_right _ _).trans (ht1.trans (le_max_left _ _)))))]
    simp
  · rcases le_or_gt t a₂ with ht2 | h2t
    · rw [elemCompPoisson_eq_zero_of_le h₂ ht2 A₂ B₂, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
        (NNReal.coe_le_coe.mpr ((min_le_right _ _).trans (ht2.trans (le_max_right _ _)))))]
      simp
    · suffices hcore : ∀ (c₁ d₁ c₂ d₂ : ℝ≥0) (hc₁ : c₁ ≤ d₁) (hd₁ : d₁ ≤ t) (hc₂ : c₂ ≤ d₂)
          (hd₂ : d₂ ≤ t) (C₁ C₂ : Set Ω) (hC₁ : MeasurableSet[ℱ c₁] C₁)
          (hC₂ : MeasurableSet[ℱ c₂] C₂) (D₁ D₂ : Set Z) (hD₁ : MeasurableSet D₁)
          (hDν₁ : ν D₁ < ∞) (hD₂ : MeasurableSet D₂) (hDν₂ : ν D₂ < ∞), c₁ ≤ c₂ →
          ∫ ω, elemCompPoisson N ν c₁ d₁ C₁ D₁ t ω * elemCompPoisson N ν c₂ d₂ C₂ D₂ t ω ∂P =
            (ENNReal.ofReal ((min d₁ d₂ : ℝ≥0) - (c₂ : ℝ))).toReal * P.real (C₁ ∩ C₂) *
              (ν (D₁ ∩ D₂)).toReal by
        rw [elemCompPoisson_clip_right a₁ b₁ t A₁ B₁, elemCompPoisson_clip_right a₂ b₂ t A₂ B₂]
        have hm_eq : min (min b₁ t) (min b₂ t) = min (min b₁ b₂) t := by ac_rfl
        rcases le_total a₁ a₂ with ha | ha
        · simpa only [max_eq_right ha, hm_eq, ← measureReal_def] using
            hcore a₁ (min b₁ t) a₂ (min b₂ t) (le_min h₁ h1t.le) (min_le_right _ _)
              (le_min h₂ h2t.le) (min_le_right _ _) A₁ A₂ hA₁ hA₂ B₁ B₂ hB₁ hν₁ hB₂ hν₂ ha
        · have heq := hcore a₂ (min b₂ t) a₁ (min b₁ t) (le_min h₂ h2t.le) (min_le_right _ _)
            (le_min h₁ h1t.le) (min_le_right _ _) A₂ A₁ hA₂ hA₁ B₂ B₁ hB₂ hν₂ hB₁ hν₁ ha
          simp only [mul_comm (elemCompPoisson N ν a₁ (min b₁ t) A₁ B₁ t _)]
          rw [heq, max_eq_left ha, min_comm (min b₂ t) (min b₁ t), hm_eq, Set.inter_comm A₂ A₁,
            Set.inter_comm B₂ B₁, measureReal_def]
      intro c₁ d₁ c₂ d₂ hc₁ hd₁ hc₂ hd₂ C₁ C₂ hC₁ hC₂ D₁ D₂ hD₁ hDν₁ hD₂ hDν₂ hc12
      rcases le_or_gt d₁ c₂ with hdisj | hov
      · rw [integral_mul_elemCompPoisson_disjoint hN hc₁ hdisj hc₂ hd₂ hC₁ hC₂ hD₁ hDν₁ hD₂ hDν₂,
          ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr
            ((min_le_left _ _).trans hdisj)))]; simp
      · let m := min d₁ d₂
        have hc2m : c₂ ≤ m := le_min hov.le hc₂; have hmd1 : m ≤ d₁ := min_le_left _ _
        have hmd2 : m ≤ d₂ := min_le_right _ _; have hmt : m ≤ t := hmd1.trans hd₁
        have hC₁c₂ : MeasurableSet[ℱ c₂] C₁ := ℱ.mono hc12 C₁ hC₁
        have hC₁m : MeasurableSet[ℱ m] C₁ := ℱ.mono (hc12.trans hc2m) C₁ hC₁
        have hC₂m : MeasurableSet[ℱ m] C₂ := ℱ.mono hc2m C₂ hC₂
        let X : Fin 3 → Ω → ℝ := ![elemCompPoisson N ν c₁ c₂ C₁ D₁ t,
          elemCompPoisson N ν c₂ m C₁ D₁ t, elemCompPoisson N ν m d₁ C₁ D₁ t]
        let Y : Fin 2 → Ω → ℝ :=
          ![elemCompPoisson N ν c₂ m C₂ D₂ t, elemCompPoisson N ν m d₂ C₂ D₂ t]
        have hXLp : ∀ i, MemLp (X i) 2 P := fun i ↦ by
          fin_cases i
          · exact memLp_elemCompPoisson hN hc12 hC₁ hD₁ hDν₁ t
          · exact memLp_elemCompPoisson hN hc2m hC₁c₂ hD₁ hDν₁ t
          · exact memLp_elemCompPoisson hN hmd1 hC₁m hD₁ hDν₁ t
        have hYLp : ∀ j, MemLp (Y j) 2 P := fun j ↦ by
          fin_cases j
          · exact memLp_elemCompPoisson hN hc2m hC₂ hD₂ hDν₂ t
          · exact memLp_elemCompPoisson hN hmd2 hC₂m hD₂ hDν₂ t
        have h1_split : elemCompPoisson N ν c₁ d₁ C₁ D₁ t =ᵐ[P] fun ω ↦ ∑ i, X i ω := by
          filter_upwards [elemCompPoisson_split hN hc12 (hc2m.trans hmd1) hd₁ C₁ hD₁ hDν₁,
            elemCompPoisson_split hN hc2m hmd1 hd₁ C₁ hD₁ hDν₁] with ω hw1 hw2
          simp only [X, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.add_apply] at hw1 hw2 ⊢; linarith
        have h2_split : elemCompPoisson N ν c₂ d₂ C₂ D₂ t =ᵐ[P] fun ω ↦ ∑ j, Y j ω := by
          filter_upwards [elemCompPoisson_split hN hc2m hmd2 hd₂ C₂ hD₂ hDν₂] with ω hw
          simpa only [Y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.add_apply] using hw
        have hterm : ∀ i j, ∫ ω, X i ω * Y j ω ∂P = if i = 1 ∧ j = 0 then
            ((m : ℝ) - c₂) * P.real (C₁ ∩ C₂) * (ν (D₁ ∩ D₂)).toReal else 0 := by
          intro i j; fin_cases i <;> fin_cases j <;> dsimp [X, Y]
          · exact integral_mul_elemCompPoisson_disjoint hN hc12 le_rfl hc2m hmt hC₁ hC₂ hD₁ hDν₁
              hD₂ hDν₂
          · exact integral_mul_elemCompPoisson_disjoint hN hc12 hc2m hmd2 hd₂ hC₁ hC₂m hD₁ hDν₁
              hD₂ hDν₂
          · exact integral_mul_elemCompPoisson_same hN hc2m hmt hC₁c₂ hC₂ hD₁ hDν₁ hD₂ hDν₂
          · exact integral_mul_elemCompPoisson_disjoint hN hc2m le_rfl hmd2 hd₂ hC₁c₂ hC₂m hD₁
              hDν₁ hD₂ hDν₂
          · simp_rw [mul_comm (elemCompPoisson N ν m d₁ C₁ D₁ t _)]
            exact integral_mul_elemCompPoisson_disjoint hN hc2m le_rfl hmd1 hd₁ hC₂ hC₁m hD₂ hDν₂
              hD₁ hDν₁
          · rcases min_cases d₁ d₂ with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
            · rw [show m = d₁ from hm_eq]; simp
            · rw [show m = d₂ from hm_eq]; simp
        have hexp :
            (fun ω ↦ elemCompPoisson N ν c₁ d₁ C₁ D₁ t ω *
                elemCompPoisson N ν c₂ d₂ C₂ D₂ t ω) =ᵐ[P]
              fun ω ↦ ∑ i : Fin 3, ∑ j : Fin 2, X i ω * Y j ω := by
          filter_upwards [h1_split, h2_split] with ω hw1 hw2
          rw [hw1, hw2, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        rw [integral_congr_ae hexp,
          integral_finsetSum (f := fun i ω ↦ ∑ j : Fin 2, X i ω * Y j ω) Finset.univ
            fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hXLp i).integrable_mul (hYLp j)]
        simp_rw [fun i ↦ integral_finsetSum (f := fun j ω ↦ X i ω * Y j ω) Finset.univ
          fun j _ ↦ (hXLp i).integrable_mul (hYLp j), hterm]
        have hc2m' : 0 ≤ ((min d₁ d₂ : ℝ≥0) : ℝ) - c₂ :=
          sub_nonneg.mpr (NNReal.coe_le_coe.mpr hc2m)
        rw [ENNReal.toReal_ofReal hc2m']
        simp [Fin.sum_univ_two, m]

/-! #### Construction and uniqueness of `compensatedPoissonIntegralL2` -/

private structure ElemRect (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure Z) where
  a : ℝ≥0
  b : ℝ≥0
  hab : a ≤ b
  A : Set Ω
  hA : MeasurableSet[ℱ a] A
  B : Set Z
  hB : MeasurableSet B
  hνB : ν B < ∞

@[reducible] private def elemRectSet {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z} (e : ElemRect ℱ ν) :
    Set ((ℝ≥0 × Ω) × Z) := (Set.Ioc e.a e.b ×ˢ e.A) ×ˢ e.B

private lemma measurableSet_elemRectSet {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z}
    (e : ElemRect ℱ ν) : MeasurableSet[ℱ.predictable.prod inferInstance] (elemRectSet e) :=
  (measurableSet_predictable_Ioc_prod e.a e.b e.hA).prod e.hB

private lemma elemRectSet_ne_top {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {ν : Measure Z} [SFinite ν] (T : ℝ≥0) (e : ElemRect ℱ ν) :
    compensatedPoissonMeasure ℱ P ν T (elemRectSet e) ≠ ∞ := by
  rw [elemRectSet, compensatedPoissonMeasure_Ioc_prod_prod ℱ P ν T e.a e.b e.hA e.hB]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P e.A)) e.hνB.ne

private noncomputable def stepToLp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure Z) [SFinite ν] (T : ℝ≥0) :
    (ElemRect ℱ ν →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) :=
  Finsupp.linearCombination ℝ fun e ↦
    indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2 (measurableSet_elemRectSet e)
      (elemRectSet_ne_top T e) (1 : ℝ)

private noncomputable def stepCompPoisson {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (T : ℝ≥0) : (ElemRect ℱ ν →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ fun e ↦
    (memLp_elemCompPoisson hN e.hab e.hA e.hB e.hνB T).toLp (elemCompPoisson N ν e.a e.b e.A e.B T)

private lemma sum_smul_indicatorConstLp_eq_toLp {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (E : ι → Set α)
    (hEm : ∀ i, MeasurableSet (E i)) (hEf : ∀ i, μ (E i) ≠ ∞) :
    have hmem : MemLp (fun x ↦ ∑ i ∈ s, c i * (E i).indicator (1 : α → ℝ) x) 2 μ :=
      memLp_finsetSum _ fun i _ ↦ (memLp_indicator_const 2 (hEm i).nullMeasurableSet (1 : ℝ)
        (Or.inr (hEf i))).const_mul _
    hmem.toLp _ = ∑ i ∈ s, c i • indicatorConstLp (μ := μ) 2 (hEm i) (hEf i) (1 : ℝ) := by
  intro hmem; apply Lp.ext
  have hcoe2 : ∀ᵐ x ∂μ, ∀ i ∈ s,
      (c i • indicatorConstLp (μ := μ) 2 (hEm i) (hEf i) (1 : ℝ) : Lp ℝ 2 μ) x =
        c i * (E i).indicator (1 : α → ℝ) x :=
    (eventually_all_finset s).mpr fun i _ ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (indicatorConstLp (μ := μ) 2 (hEm i) (hEf i) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hEm i) (hμs := hEf i) (c := (1 : ℝ))]
        with x h1 h2
      change (c i • indicatorConstLp 2 (hEm i) (hEf i) (1 : ℝ) : Lp ℝ 2 μ) x = _ at h1
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl
  filter_upwards [hmem.coeFn_toLp, Lp.coeFn_fun_finsetSum s
    fun i ↦ c i • indicatorConstLp (μ := μ) 2 (hEm i) (hEf i) (1 : ℝ), hcoe2] with x h1 h2 h3
  rw [h1, h2]; exact Finset.sum_congr rfl fun i hi ↦ (h3 i hi).symm

private lemma denseRange_stepToLp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure Z) [SigmaFinite ν] (T : ℝ≥0) : DenseRange (stepToLp ℱ P ν T) := by
  change Dense (Set.range (stepToLp ℱ P ν T))
  let S_set : Set (Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T)) :=
    {g | ∃ (a b : ℝ≥0) (_ : a ≤ b) (A : Set Ω) (hA : MeasurableSet[ℱ a] A)
      (B : Set Z) (hB : MeasurableSet B) (_ : ν B < ∞)
      (hfin : compensatedPoissonMeasure ℱ P ν T ((Set.Ioc a b ×ˢ A) ×ˢ B) ≠ ∞),
      g = indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
        ((measurableSet_predictable_Ioc_prod a b hA).prod hB) hfin (1 : ℝ)}
  have hset : Set.range (fun e : ElemRect ℱ ν ↦
      indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2 (measurableSet_elemRectSet e)
        (elemRectSet_ne_top T e) (1 : ℝ)) = S_set := by
    ext g; refine ⟨?_, ?_⟩
    · rintro ⟨e, rfl⟩; exact ⟨e.a, e.b, e.hab, e.A, e.hA, e.B, e.hB, e.hνB, _, rfl⟩
    · rintro ⟨a, b, hab, A, hA, B, hB, hνB, hfin, rfl⟩; exact ⟨⟨a, b, hab, A, hA, B, hB, hνB⟩, rfl⟩
  rw [show Set.range (stepToLp ℱ P ν T) = (Submodule.span ℝ S_set : Set _) by
      rw [← LinearMap.coe_range, stepToLp, Finsupp.range_linearCombination, hset],
    dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    topologicalClosure_span_indicatorConstLp_compensatedPoissonMeasure_eq_top, Submodule.top_coe]

private lemma norm_stepCompPoisson_eq {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (T : ℝ≥0) (v : ElemRect ℱ ν →₀ ℝ) :
    let _ := hN.isProbabilityMeasure
    ‖stepCompPoisson hN T v‖ = ‖stepToLp ℱ P ν T v‖ := by
  let _ := hN.isProbabilityMeasure
  let φ : ElemRect ℱ ν → Lp ℝ 2 P := fun e ↦
    (memLp_elemCompPoisson hN e.hab e.hA e.hB e.hνB T).toLp (elemCompPoisson N ν e.a e.b e.A e.B T)
  let ψ : ElemRect ℱ ν → Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) := fun e ↦
    indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2 (measurableSet_elemRectSet e)
      (elemRectSet_ne_top T e) (1 : ℝ)
  have hinner (e₁ e₂ : ElemRect ℱ ν) : ⟪φ e₁, φ e₂⟫_ℝ = ⟪ψ e₁, ψ e₂⟫_ℝ := by
    have hL : ⟪φ e₁, φ e₂⟫_ℝ = ∫ ω, elemCompPoisson N ν e₁.a e₁.b e₁.A e₁.B T ω *
        elemCompPoisson N ν e₂.a e₂.b e₂.A e₂.B T ω ∂P := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_elemCompPoisson hN e₁.hab e₁.hA e₁.hB e₁.hνB T).coeFn_toLp,
        (memLp_elemCompPoisson hN e₂.hab e₂.hA e₂.hB e₂.hνB T).coeFn_toLp] with ω h1 h2
      rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]
    have hR : ⟪ψ e₁, ψ e₂⟫_ℝ =
        (compensatedPoissonMeasure ℱ P ν T).real (elemRectSet e₁ ∩ elemRectSet e₂) := by
      let : MeasurableSpace ((ℝ≥0 × Ω) × Z) := ℱ.predictable.prod inferInstance
      exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (measurableSet_elemRectSet e₁)
        (measurableSet_elemRectSet e₂) (elemRectSet_ne_top T e₁) (elemRectSet_ne_top T e₂)
    rw [hL, hR, elemRectSet, elemRectSet,
      integral_mul_elemCompPoisson hN e₁.hab e₂.hab e₁.hA e₂.hA e₁.hB e₁.hνB e₂.hB e₂.hνB T]
  have hsq : ‖stepCompPoisson hN T v‖ ^ 2 = ‖stepToLp ℱ P ν T v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪∑ e ∈ v.support, v e • φ e, ∑ e ∈ v.support, v e • φ e⟫_ℝ =
      ⟪∑ e ∈ v.support, v e • ψ e, ∑ e ∈ v.support, v e • ψ e⟫_ℝ
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, hinner]
  nlinarith [norm_nonneg (stepCompPoisson hN T v), norm_nonneg (stepToLp ℱ P ν T v)]

/-- **Fixed-horizon $L^2$ compensated Poisson Itô isometry**: the unique linear isometry from
`Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T)` into `Lp ℝ 2 P` mapping indicators of predictable
rectangles `((a, b] × A) × B` to their elementary compensated Poisson integrals. -/
def compensatedPoissonIntegralL2 {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T : ℝ≥0) :
    Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  let _ := hN.isProbabilityMeasure
  (stepCompPoisson hN T).extendOfIsometry (denseRange_stepToLp ℱ P ν T)
    (norm_stepCompPoisson_eq hN T)

private lemma compensatedPoissonIntegralL2_def {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T : ℝ≥0) :
    compensatedPoissonIntegralL2 hN T =
      let _ := hN.isProbabilityMeasure
      (stepCompPoisson hN T).extendOfIsometry (denseRange_stepToLp ℱ P ν T)
        (norm_stepCompPoisson_eq hN T) := rfl

/-- Evaluation of `compensatedPoissonIntegralL2` on an elementary predictable rectangle
indicator. -/
@[simp, grind =]
theorem compensatedPoissonIntegralL2_indicatorConstLp {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T a b : ℝ≥0) (hab : a ≤ b)
    {A : Set Ω} (hA : MeasurableSet[ℱ a] A) {B : Set Z} (hB : MeasurableSet B)
    (hνB : ν B < ∞)
    {hfin : compensatedPoissonMeasure ℱ P ν T ((Set.Ioc a b ×ˢ A) ×ˢ B) ≠ ∞} (c : ℝ) :
    compensatedPoissonIntegralL2 hN T
      (indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
        ((measurableSet_predictable_Ioc_prod a b hA).prod hB) hfin c) =
      c • (memLp_elemCompPoisson hN hab hA hB hνB T).toLp (elemCompPoisson N ν a b A B T) := by
  have := hN.isProbabilityMeasure; let e : ElemRect ℱ ν := ⟨a, b, hab, A, hA, B, hB, hνB⟩
  have heq : indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
      ((measurableSet_predictable_Ioc_prod a b hA).prod hB) hfin c =
      stepToLp ℱ P ν T (Finsupp.single e c) := by
    rw [stepToLp, Finsupp.linearCombination_single]; apply Lp.ext
    let : MeasurableSpace ((ℝ≥0 × Ω) × Z) := ℱ.predictable.prod inferInstance
    filter_upwards [indicatorConstLp_coeFn (μ := compensatedPoissonMeasure ℱ P ν T)
        (p := 2) (hs := (measurableSet_predictable_Ioc_prod a b hA).prod hB) (hμs := hfin) (c := c),
      Lp.coeFn_smul c (indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
        (measurableSet_elemRectSet e) (elemRectSet_ne_top T e) (1 : ℝ)),
      indicatorConstLp_coeFn (μ := compensatedPoissonMeasure ℱ P ν T)
        (p := 2) (hs := measurableSet_elemRectSet e) (hμs := elemRectSet_ne_top T e)
        (c := (1 : ℝ))] with p h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    by_cases hp : p ∈ (Set.Ioc a b ×ˢ A) ×ˢ B <;> simp [elemRectSet, e, hp]
  rw [heq, compensatedPoissonIntegralL2_def, LinearMap.extendOfIsometry_eq, stepCompPoisson,
    Finsupp.linearCombination_single]

/-- Uniqueness of any continuous linear operator agreeing with `compensatedPoissonIntegralL2` on
elementary predictable rectangle indicators. -/
theorem eq_compensatedPoissonIntegralL2_of_indicatorConstLp {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T : ℝ≥0)
    (L : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ ⦃a b : ℝ≥0⦄ (hab : a ≤ b) ⦃A : Set Ω⦄ (hA : MeasurableSet[ℱ a] A)
      ⦃B : Set Z⦄ (hB : MeasurableSet B) (hνB : ν B < ∞)
      (hfin : compensatedPoissonMeasure ℱ P ν T ((Set.Ioc a b ×ˢ A) ×ˢ B) ≠ ∞),
      L (indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
        ((measurableSet_predictable_Ioc_prod a b hA).prod hB) hfin 1) =
        (memLp_elemCompPoisson hN hab hA hB hνB T).toLp (elemCompPoisson N ν a b A B T)) :
    L = (compensatedPoissonIntegralL2 hN T).toContinuousLinearMap := by
  have := hN.isProbabilityMeasure; symm; rw [compensatedPoissonIntegralL2_def]
  change (stepCompPoisson hN T).extendOfNorm (stepToLp ℱ P ν T) = L
  refine LinearMap.extendOfNorm_unique (denseRange_stepToLp ℱ P ν T) 1
    (fun v ↦ by simp [norm_stepCompPoisson_eq hN T v]) L ?_
  apply Finsupp.lhom_ext'; intro e; apply LinearMap.ext_ring
  change L (stepToLp ℱ P ν T (Finsupp.single e 1)) = stepCompPoisson hN T (Finsupp.single e 1)
  rw [stepToLp, stepCompPoisson, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul]
  exact hL e.hab e.hA e.hB e.hνB (elemRectSet_ne_top T e)

/-- Existence and uniqueness of the continuous linear `L²` compensated Poisson integral. -/
theorem existsUnique_compensatedPoissonIntegralL2_clm {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T : ℝ≥0) :
    ∃! L : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) →L[ℝ] Lp ℝ 2 P,
      ∀ ⦃a b : ℝ≥0⦄ (hab : a ≤ b) ⦃A : Set Ω⦄ (hA : MeasurableSet[ℱ a] A)
        ⦃B : Set Z⦄ (hB : MeasurableSet B) (hνB : ν B < ∞)
        (hfin : compensatedPoissonMeasure ℱ P ν T ((Set.Ioc a b ×ˢ A) ×ˢ B) ≠ ∞),
        L (indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
          ((measurableSet_predictable_Ioc_prod a b hA).prod hB) hfin 1) =
          (memLp_elemCompPoisson hN hab hA hB hνB T).toLp (elemCompPoisson N ν a b A B T) :=
  ⟨(compensatedPoissonIntegralL2 hN T).toContinuousLinearMap,
    fun a b hab A hA B hB hνB hfin ↦ by
      change compensatedPoissonIntegralL2 hN T (indicatorConstLp 2 _ hfin 1) = _
      rw [compensatedPoissonIntegralL2_indicatorConstLp hN T a b hab hA hB hνB (1 : ℝ)
        (hfin := hfin), one_smul],
    fun L hL ↦ eq_compensatedPoissonIntegralL2_of_indicatorConstLp hN T L hL⟩

/-- `compensatedPoissonIntegralL2` preserves `L²` norms. -/
@[grind =]
theorem norm_compensatedPoissonIntegralL2 {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T : ℝ≥0)
    (f : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T)) :
    ‖compensatedPoissonIntegralL2 hN T f‖ = ‖f‖ := (compensatedPoissonIntegralL2 hN T).norm_map f

/-- `compensatedPoissonIntegralL2` preserves `L²` inner products. -/
@[grind =]
theorem inner_compensatedPoissonIntegralL2 {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T)) :
    ⟪compensatedPoissonIntegralL2 hN T f, compensatedPoissonIntegralL2 hN T g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (compensatedPoissonIntegralL2 hN T).inner_map_map f g

/-- `compensatedPoissonIntegralL2` has zero expectation. -/
@[simp, grind =]
theorem integral_compensatedPoissonIntegralL2_eq_zero {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (T : ℝ≥0)
    (f : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T)) :
    ∫ ω, compensatedPoissonIntegralL2 hN T f ω ∂P = 0 := by
  have := hN.isProbabilityMeasure; let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hint_eq (Y : Lp ℝ 2 P) : ∫ ω, Y ω ∂P = ⟪oneP, Y⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1; rw [h1]; simp [RCLike.inner_apply]
  let Φ : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) →L[ℝ] ℝ :=
    (innerSL ℝ oneP).comp (compensatedPoissonIntegralL2 hN T).toContinuousLinearMap
  have hΦ_eq (g) : Φ g = ∫ ω, compensatedPoissonIntegralL2 hN T g ω ∂P := by
    simpa [Φ, innerSL_apply_apply] using (hint_eq (compensatedPoissonIntegralL2 hN T g)).symm
  rw [← hΦ_eq f]
  refine (denseRange_stepToLp ℱ P ν T).induction ?_ (isClosed_eq Φ.continuous continuous_const) f
  rintro _ ⟨v, rfl⟩; rw [stepToLp, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun e _ ↦ ?_; rw [map_smul, hΦ_eq, smul_eq_mul]
  have h1 : compensatedPoissonIntegralL2 hN T
      (indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2 (measurableSet_elemRectSet e)
        (elemRectSet_ne_top T e) (1 : ℝ)) =
      (memLp_elemCompPoisson hN e.hab e.hA e.hB e.hνB T).toLp
        (elemCompPoisson N ν e.a e.b e.A e.B T) := by
    rw [compensatedPoissonIntegralL2_indicatorConstLp hN T e.a e.b e.hab e.hA e.hB e.hνB 1
      (hfin := elemRectSet_ne_top T e), one_smul]
  rw [h1, integral_congr_ae (memLp_elemCompPoisson hN e.hab e.hA e.hB e.hνB T).coeFn_toLp,
    integral_elemCompPoisson_eq_zero hN e.hab e.hA e.hB e.hνB T, mul_zero]

private noncomputable def truncElemRect {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z} (s : ℝ≥0)
    (e : ElemRect ℱ ν) : ElemRect ℱ ν :=
  if h : e.a ≤ s then ⟨e.a, min e.b s, le_min e.hab h, e.A, e.hA, e.B, e.hB, e.hνB⟩
  else ⟨s, s, le_rfl, ∅, @MeasurableSet.empty _ (ℱ s), e.B, e.hB, e.hνB⟩

private lemma elemRectSet_truncElemRect {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z} (s : ℝ≥0)
    (e : ElemRect ℱ ν) :
    elemRectSet (truncElemRect s e) = elemRectSet e ∩ ((Set.Ioc 0 s ×ˢ Set.univ) ×ˢ Set.univ) := by
  dsimp only [truncElemRect, elemRectSet]; split_ifs with h
  · ext ⟨⟨u, ω⟩, z⟩
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_univ, and_true, le_min_iff]
    exact ⟨fun ⟨⟨⟨hau, hub, hus⟩, hω⟩, hz⟩ ↦
        ⟨⟨⟨⟨hau, hub⟩, hω⟩, hz⟩, (zero_le (a := e.a)).trans_lt hau, hus⟩,
      fun ⟨⟨⟨⟨hau, hub⟩, hω⟩, hz⟩, _, hus⟩ ↦ ⟨⟨⟨hau, hub, hus⟩, hω⟩, hz⟩⟩
  · ext ⟨⟨u, ω⟩, z⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
    exact ⟨fun ⟨⟨_, hω⟩, _⟩ ↦ False.elim hω,
      fun ⟨⟨⟨hau, _⟩, _⟩, _, hus⟩ ↦ (h (hus.trans' hau.1.le)).elim⟩

private lemma compensatedPoissonIntegralL2_truncElemRect {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {s t : ℝ≥0} (hst : s ≤ t)
    (e : ElemRect ℱ ν)
    {hfin1 : compensatedPoissonMeasure ℱ P ν t (elemRectSet (truncElemRect s e)) ≠ ∞}
    {hfin2 : compensatedPoissonMeasure ℱ P ν s (elemRectSet e) ≠ ∞} :
    compensatedPoissonIntegralL2 hN t (indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν t) 2
      (measurableSet_elemRectSet (truncElemRect s e)) hfin1 (1 : ℝ)) =
      compensatedPoissonIntegralL2 hN s (indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν s) 2
        (measurableSet_elemRectSet e) hfin2 (1 : ℝ)) := by
  have := hN.isProbabilityMeasure
  rw [compensatedPoissonIntegralL2_indicatorConstLp hN t (truncElemRect s e).a
      (truncElemRect s e).b (truncElemRect s e).hab (truncElemRect s e).hA
      (truncElemRect s e).hB (truncElemRect s e).hνB (1 : ℝ) (hfin := hfin1),
    compensatedPoissonIntegralL2_indicatorConstLp hN s e.a e.b e.hab e.hA e.hB e.hνB (1 : ℝ)
      (hfin := hfin2), one_smul, one_smul]
  apply Lp.ext
  filter_upwards [(memLp_elemCompPoisson hN (truncElemRect s e).hab (truncElemRect s e).hA
      (truncElemRect s e).hB (truncElemRect s e).hνB t).coeFn_toLp,
    (memLp_elemCompPoisson hN e.hab e.hA e.hB e.hνB s).coeFn_toLp] with ω hw1 hw2
  rw [hw1, hw2]; dsimp [truncElemRect]; split_ifs with h
  · have ha_t : min e.a t = e.a := min_eq_left (h.trans hst)
    have hb_ts : min (min e.b s) t = min e.b s := min_eq_left ((min_le_right e.b s).trans hst)
    have htm : TauCeti.Probability.timeMeasure t (Set.Ioc e.a (min e.b s)) =
        TauCeti.Probability.timeMeasure s (Set.Ioc e.a e.b) := by
      rw [timeMeasure_Ioc_eq_nnvolume, timeMeasure_Ioc_eq_nnvolume, ha_t, min_eq_left h, hb_ts]
    simp only [ha_t, min_eq_left h, hb_ts, htm]
  · simp only [Set.indicator_empty, zero_mul]
    rw [← elemCompPoisson_apply, elemCompPoisson_eq_zero_of_le e.hab (not_le.mp h).le e.A e.B]; rfl

/-- **Horizon consistency** of `compensatedPoissonIntegralL2`: integrating an integrand truncated
at `s ≤ t` over `[0, t]` produces the same `L²(P)` random variable as integrating up to `s`. -/
theorem compensatedPoissonIntegralL2_trunc_eq {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {H : ℝ≥0 → Ω → Z → ℝ}
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) {s t : ℝ≥0} (hst : s ≤ t) :
    compensatedPoissonIntegralL2 hN t ((hH.ite_le_const s).toLp t) =
      compensatedPoissonIntegralL2 hN s (hH.toLp s) := by
  have := hN.isProbabilityMeasure; let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  obtain ⟨u, hu_mem, hu_lim⟩ :=
    mem_closure_iff_seq_limit.mp ((denseRange_stepToLp ℱ P ν s) (hH.toLp s))
  choose v hv using hu_mem
  have hv_lim : Tendsto (fun n ↦ stepToLp ℱ P ν s (v n)) atTop (𝓝 (hH.toLp s)) := by
    simpa only [hv] using hu_lim
  let truncLp (n : ℕ) : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν t) :=
    ∑ e ∈ (v n).support, v n e • indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν t) 2
      (measurableSet_elemRectSet (truncElemRect s e)) (elemRectSet_ne_top t _) (1 : ℝ)
  have htrunc_eq (n : ℕ) :
      compensatedPoissonIntegralL2 hN t (truncLp n) =
        compensatedPoissonIntegralL2 hN s (stepToLp ℱ P ν s (v n)) := by
    simp only [truncLp, stepToLp, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun e _ ↦ congrArg (v n e • ·)
      (compensatedPoissonIntegralL2_truncElemRect hN hst e)
  have hmem_s (n : ℕ) : MemLp (fun p : (ℝ≥0 × Ω) × Z ↦
      ∑ e ∈ (v n).support, v n e * (elemRectSet e).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p) 2
      (compensatedPoissonMeasure ℱ P ν s) :=
    memLp_finsetSum _ fun e _ ↦ (memLp_indicator_const 2
      (measurableSet_elemRectSet e).nullMeasurableSet (1 : ℝ)
      (Or.inr (elemRectSet_ne_top s e))).const_mul _
  have h_eLp_s : Tendsto (fun n ↦ eLpNorm
      ((fun p : (ℝ≥0 × Ω) × Z ↦ ∑ e ∈ (v n).support,
          v n e * (elemRectSet e).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p) -
        (fun p ↦ H p.1.1 p.1.2 p.2)) 2 (compensatedPoissonMeasure ℱ P ν s)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem_s _ (hH.memLp_compensatedPoissonMeasure s)).mp (by
      simpa only [sum_smul_indicatorConstLp_eq_toLp _ _ _ measurableSet_elemRectSet
        (elemRectSet_ne_top s), stepToLp, Finsupp.linearCombination_apply, Finsupp.sum,
        IsCompensatedPoissonIntegrable.toLp_def] using hv_lim)
  have hmem_t (n : ℕ) : MemLp (fun p : (ℝ≥0 × Ω) × Z ↦
      ∑ e ∈ (v n).support, v n e *
        (elemRectSet (truncElemRect s e)).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p) 2
      (compensatedPoissonMeasure ℱ P ν t) :=
    memLp_finsetSum _ fun e _ ↦ (memLp_indicator_const 2
      (measurableSet_elemRectSet (truncElemRect s e)).nullMeasurableSet (1 : ℝ)
      (Or.inr (elemRectSet_ne_top t (truncElemRect s e)))).const_mul _
  have h_eLp_t : Tendsto (fun n ↦ eLpNorm
      ((fun p : (ℝ≥0 × Ω) × Z ↦ ∑ e ∈ (v n).support, v n e *
          (elemRectSet (truncElemRect s e)).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p) -
        (fun p : (ℝ≥0 × Ω) × Z ↦ if p.1.1 ≤ s then H p.1.1 p.1.2 p.2 else 0)) 2
        (compensatedPoissonMeasure ℱ P ν t)) atTop (𝓝 0) := by
    have hS_set : MeasurableSet[ℱ.predictable.prod inferInstance]
        ((Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)) ×ˢ (Set.univ : Set Z)) :=
      (measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ).prod MeasurableSet.univ
    have hnull : compensatedPoissonMeasure ℱ P ν t
        (({0} ×ˢ (Set.univ : Set Ω)) ×ˢ (Set.univ : Set Z)) = 0 := by
      simpa only [NNReal.bot_eq_zero] using compensatedPoissonMeasure_singleton_zero_prod ℱ P ν t
        (MeasurableSet.univ : MeasurableSet[ℱ 0] _) MeasurableSet.univ
    refine h_eLp_s.congr' (.of_forall fun n ↦ ?_); dsimp only; symm
    have hae : ((fun p : (ℝ≥0 × Ω) × Z ↦ ∑ e ∈ (v n).support, v n e *
          (elemRectSet (truncElemRect s e)).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p) -
        fun p : (ℝ≥0 × Ω) × Z ↦ if p.1.1 ≤ s then H p.1.1 p.1.2 p.2 else 0) =ᵐ[
          compensatedPoissonMeasure ℱ P ν t]
        ((Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)) ×ˢ (Set.univ : Set Z)).indicator
          ((fun p : (ℝ≥0 × Ω) × Z ↦ ∑ e ∈ (v n).support,
              v n e * (elemRectSet e).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p) -
            (fun p ↦ H p.1.1 p.1.2 p.2)) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
      have hp0 : p.1.1 ≠ 0 := fun h0 ↦ hp ⟨⟨h0, trivial⟩, trivial⟩
      have he_ind (e : ElemRect ℱ ν) :
          (elemRectSet (truncElemRect s e)).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p =
            ((Set.Ioc 0 s ×ˢ Set.univ) ×ˢ Set.univ).indicator
              ((elemRectSet e).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ)) p := by
        rw [elemRectSet_truncElemRect]
        by_cases h1 : p ∈ (Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)) ×ˢ (Set.univ : Set Z)
        · by_cases h2 : p ∈ elemRectSet e <;> simp [h1, h2]
        · simp [h1]
      by_cases h1 : p ∈ (Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)) ×ˢ (Set.univ : Set Z)
      · simp only [Pi.sub_apply, h1.1.1.2, ↓reduceIte, Set.indicator_of_mem h1]
        exact congrArg (· - H p.1.1 p.1.2 p.2)
          (Finset.sum_congr rfl fun e _ ↦ by rw [he_ind e, Set.indicator_of_mem h1])
      · have hps : ¬ p.1.1 ≤ s := fun hle ↦
          h1 ⟨⟨⟨pos_iff_ne_zero.mpr hp0, hle⟩, trivial⟩, trivial⟩
        simp only [Pi.sub_apply, hps, ↓reduceIte, Set.indicator_of_notMem h1, sub_zero]
        exact Finset.sum_eq_zero fun e _ ↦ by rw [he_ind e, Set.indicator_of_notMem h1, mul_zero]
    rw [eLpNorm_congr_ae hae, eLpNorm_indicator_eq_eLpNorm_restrict hS_set.nullMeasurableSet,
      compensatedPoissonMeasure_restrict, min_eq_left hst]
  have htrunc_lim : Tendsto truncLp atTop (𝓝 ((hH.ite_le_const s).toLp t)) := by
    simpa only [sum_smul_indicatorConstLp_eq_toLp _ _ _
        (fun e ↦ measurableSet_elemRectSet (truncElemRect s e))
        (fun e ↦ elemRectSet_ne_top t (truncElemRect s e)),
      IsCompensatedPoissonIntegrable.toLp_def] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem_t _
        ((hH.ite_le_const s).memLp_compensatedPoissonMeasure t)).mpr h_eLp_t
  exact tendsto_nhds_unique ((compensatedPoissonIntegralL2 hN t).continuous.tendsto _ |>.comp
    htrunc_lim) (((compensatedPoissonIntegralL2 hN s).continuous.tendsto _ |>.comp hv_lim).congr
    fun n ↦ (htrunc_eq n).symm)

/-- Finite linear combination of elementary compensated Poisson integrals approximating
`compensatedPoissonIntegralL2 hN t (hH.toLp t)` uniformly across `t ≤ T` in `L²(P)`. -/
theorem exists_elemCompPoisson_sum_approx {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {H : ℝ≥0 → Ω → Z → ℝ}
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (a b : Fin m → ℝ≥0)
      (_ : ∀ i, a i ≤ b i) (A : Fin m → Set Ω) (_ : ∀ i, MeasurableSet[ℱ (a i)] (A i))
      (B : Fin m → Set Z) (_ : ∀ i, MeasurableSet (B i)) (_ : ∀ i, ν (B i) < ∞),
      let I : ℝ≥0 → Ω → ℝ :=
        fun t ω ↦ ∑ i : Fin m, c i * elemCompPoisson N ν (a i) (b i) (A i) (B i) t ω
      StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ I u ω) (Set.Ioi t) t) ∧
      (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
      (∀ t ≤ T, eLpNorm (fun ω ↦ I t ω - compensatedPoissonIntegralL2 hN t (hH.toLp t) ω) 2 P ≤
        ENNReal.ofReal ε) := by
  have := hN.isProbabilityMeasure; let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  obtain ⟨v, hv⟩ := (denseRange_stepToLp ℱ P ν T).exists_dist_lt (hH.toLp T) hε
  rw [dist_comm, dist_eq_norm] at hv
  let eEquiv := v.support.equivFin
  let m := v.support.card
  let e : Fin m → ElemRect ℱ ν := fun i ↦ (eEquiv.symm i).val
  refine ⟨m, fun i ↦ v (e i), fun i ↦ (e i).a, fun i ↦ (e i).b, fun i ↦ (e i).hab,
    fun i ↦ (e i).A, fun i ↦ (e i).hA, fun i ↦ (e i).B, fun i ↦ (e i).hB, fun i ↦ (e i).hνB, ?_⟩
  dsimp only
  let I : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∑ i : Fin m, v (e i) * elemCompPoisson N ν (e i).a (e i).b (e i).A (e i).B t ω
  have hI_sum (t : ℝ≥0) (ω : Ω) :
      I t ω = ∑ r ∈ v.support, v r * elemCompPoisson N ν r.a r.b r.A r.B t ω := by
    change ∑ i : Fin m, v (e i) * elemCompPoisson N ν (e i).a (e i).b (e i).A (e i).B t ω = _
    symm
    refine Finset.sum_bij (fun r hr ↦ eEquiv ⟨r, hr⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h ↦ congrArg Subtype.val (eEquiv.injective h))
      (fun i _ ↦ ⟨(eEquiv.symm i).val, (eEquiv.symm i).property, by simp⟩) fun r hr ↦ by
      simp [e]
  have hI_adap : StronglyAdapted ℱ I := fun t ↦
    stronglyMeasurable_finset_sum _ _ fun i _ ↦
      (stronglyAdapted_elemCompPoisson hN (e i).hab (e i).hA (e i).hB t).const_mul (v (e i))
  have hI_mart : Martingale I ℱ P := by
    let M : Finset (Fin m) → ℝ≥0 → Ω → ℝ := fun s t ω ↦
      ∑ i ∈ s, v (e i) * elemCompPoisson N ν (e i).a (e i).b (e i).A (e i).B t ω
    change Martingale (M Finset.univ) ℱ P; classical
    refine Finset.induction_on (Finset.univ : Finset (Fin m))
      (by convert martingale_zero ℝ ℱ P; ext t ω; simp [M]) fun i s his ih ↦ ?_
    rw [show M (insert i s) = (fun t ω ↦ v (e i) * elemCompPoisson N ν (e i).a (e i).b
        (e i).A (e i).B t ω) + M s by ext t ω; simp [M, Finset.sum_insert his]]
    exact ((martingale_elemCompPoisson hN (e i).hab (e i).hA (e i).hB (e i).hνB).smul
      (v (e i))).add ih
  have hI_rc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ I u ω) (Set.Ioi t) t := by
    filter_upwards [(eventually_all_finset Finset.univ).mpr fun i _ ↦
      ae_rightContinuous_elemCompPoisson hN (e i).a (e i).b (e i).A (e i).hB (e i).hνB]
      with ω hω t
    exact tendsto_finsetSum _ fun i hi ↦ tendsto_const_nhds.mul (hω i hi t)
  have hI_Lp (t : ℝ≥0) : MemLp (I t) 2 P :=
    memLp_finsetSum _ fun i _ ↦
      (memLp_elemCompPoisson hN (e i).hab (e i).hA (e i).hB (e i).hνB t).const_mul _
  have hI_eq_L2 (t : ℝ≥0) :
      (hI_Lp t).toLp (I t) = compensatedPoissonIntegralL2 hN t (stepToLp ℱ P ν t v) := by
    rw [stepToLp, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]; apply Lp.ext
    have hcoe2 : ∀ᵐ ω ∂P, ∀ r ∈ v.support,
        (compensatedPoissonIntegralL2 hN t (v r • indicatorConstLp
          (μ := compensatedPoissonMeasure ℱ P ν t) 2 (measurableSet_elemRectSet r)
          (elemRectSet_ne_top t r) (1 : ℝ)) : Lp ℝ 2 P) ω =
          v r * elemCompPoisson N ν r.a r.b r.A r.B t ω :=
      (eventually_all_finset v.support).mpr fun r _ ↦ by
        have h1 : compensatedPoissonIntegralL2 hN t (v r • indicatorConstLp
            (μ := compensatedPoissonMeasure ℱ P ν t) 2 (measurableSet_elemRectSet r)
            (elemRectSet_ne_top t r) (1 : ℝ)) = v r • (memLp_elemCompPoisson hN r.hab r.hA
              r.hB r.hνB t).toLp (elemCompPoisson N ν r.a r.b r.A r.B t) := by
          rw [map_smul]; congr 1
          rw [compensatedPoissonIntegralL2_indicatorConstLp hN t r.a r.b r.hab r.hA r.hB r.hνB 1
            (hfin := elemRectSet_ne_top t r), one_smul]
        filter_upwards [Lp.coeFn_smul (v r) ((memLp_elemCompPoisson hN r.hab r.hA r.hB
            r.hνB t).toLp (elemCompPoisson N ν r.a r.b r.A r.B t)),
          (memLp_elemCompPoisson hN r.hab r.hA r.hB r.hνB t).coeFn_toLp] with ω hs1 hs2
        rw [h1, hs1, Pi.smul_apply, smul_eq_mul, hs2]
    filter_upwards [(hI_Lp t).coeFn_toLp, Lp.coeFn_fun_finsetSum v.support fun r ↦
      compensatedPoissonIntegralL2 hN t (v r • indicatorConstLp
        (μ := compensatedPoissonMeasure ℱ P ν t) 2 (measurableSet_elemRectSet r)
        (elemRectSet_ne_top t r) (1 : ℝ)), hcoe2] with ω h1 h2 h3
    rw [h1, hI_sum, h2]; exact Finset.sum_congr rfl fun r hr ↦ (h3 r hr).symm
  have hnorm_le {t : ℝ≥0} (htT : t ≤ T) :
      ‖stepToLp ℱ P ν t v - hH.toLp t‖ ≤ ‖stepToLp ℱ P ν T v - hH.toLp T‖ := by
    let f : (ℝ≥0 × Ω) × Z → ℝ :=
      fun p ↦ ∑ r ∈ v.support, v r * (elemRectSet r).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) p
    have hf_mem (S : ℝ≥0) : MemLp f 2 (compensatedPoissonMeasure ℱ P ν S) :=
      memLp_finsetSum _ fun r _ ↦ (memLp_indicator_const 2
        (measurableSet_elemRectSet r).nullMeasurableSet (1 : ℝ)
        (Or.inr (elemRectSet_ne_top S r))).const_mul _
    have hst_eq (S : ℝ≥0) : (hf_mem S).toLp f = stepToLp ℱ P ν S v := by
      rw [stepToLp, Finsupp.linearCombination_apply, Finsupp.sum]
      exact sum_smul_indicatorConstLp_eq_toLp _ _ _ measurableSet_elemRectSet (elemRectSet_ne_top S)
    rw [← hst_eq t, ← hst_eq T]
    change ‖(hf_mem t).toLp f - (hH.memLp_compensatedPoissonMeasure t).toLp _‖ ≤
      ‖(hf_mem T).toLp f - (hH.memLp_compensatedPoissonMeasure T).toLp _‖
    rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp]
    refine ENNReal.toReal_mono
      ((hf_mem T).sub (hH.memLp_compensatedPoissonMeasure T)).eLpNorm_ne_top ?_
    have hle_m : compensatedPoissonMeasure ℱ P ν t ≤ compensatedPoissonMeasure ℱ P ν T := by
      rw [← min_eq_left htT, ← compensatedPoissonMeasure_restrict ℱ P ν T t]
      exact Measure.restrict_le_self
    exact eLpNorm_mono_measure _ hle_m
  refine ⟨hI_adap, hI_mart, hI_rc, hI_Lp, fun t htT ↦ ?_⟩
  have hsub_ae :
      ((hI_Lp t).toLp (I t) - compensatedPoissonIntegralL2 hN t (hH.toLp t) : Lp ℝ 2 P) =ᵐ[P]
        fun ω ↦ I t ω - compensatedPoissonIntegralL2 hN t (hH.toLp t) ω := by
    filter_upwards [(hI_Lp t).coeFn_toLp, Lp.coeFn_sub ((hI_Lp t).toLp (I t))
      (compensatedPoissonIntegralL2 hN t (hH.toLp t))] with ω h1 h2
    simp only [Pi.sub_apply] at h2 ⊢; rw [h2, h1]
  rw [← eLpNorm_congr_ae hsub_ae, ← MeasureTheory.Lp.eNorm_def, ← eNorm_norm,
    Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (norm_nonneg _), hI_eq_L2 t, ← map_sub, norm_compensatedPoissonIntegralL2]
  exact ENNReal.ofReal_le_ofReal ((hnorm_le htT).trans hv.le)

end ElementaryAndL2

end ProbabilityTheory
