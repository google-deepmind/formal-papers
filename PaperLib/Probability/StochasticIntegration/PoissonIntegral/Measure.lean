module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.TimeMeasure

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Filtered Poisson Random Measures and Predictable $L^2$ Energy Space

Defines filtered Poisson random measures on space–time `ℝ≥0 × Z`, constructs the canonical product
witness on `Measure (ℝ≥0 × Z)` under `(nnvolume.prod ν).poissonLaw`, introduces the predictable
$L^2$ energy measure `compensatedPoissonMeasure`, and establishes `L²` density of elementary
predictable rectangle indicators:

1. **Filtered Poisson random measures** (`ProbabilityTheory.IsFilteredPoissonRandomMeasure`,
   `ProbabilityTheory.poissonProductFiltration`,
   `ProbabilityTheory.isFilteredPoissonRandomMeasure_poissonLaw`).
2. **Predictable $L^2$ energy measure and integrability**
   (`ProbabilityTheory.compensatedPoissonMeasure`,
   `ProbabilityTheory.IsCompensatedPoissonIntegrable`, closure and congruence API).
3. **Predictable rectangle density in $L^2$**
   (`ProbabilityTheory.topologicalClosure_span_indicatorConstLp_compensatedPoissonMeasure_eq_top`).

## Main declarations

* `ProbabilityTheory.IsFilteredPoissonRandomMeasure`,
  `ProbabilityTheory.isFilteredPoissonRandomMeasure_iff`,
  `ProbabilityTheory.poissonProductFiltration`,
  `ProbabilityTheory.sigmaFinite_nnvolume_prod`,
  `ProbabilityTheory.isFilteredPoissonRandomMeasure_poissonLaw`.
* `ProbabilityTheory.compensatedPoissonMeasure`,
  `ProbabilityTheory.compensatedPoissonMeasure_apply`,
  `ProbabilityTheory.compensatedPoissonMeasure_Ioc_prod_prod`,
  `ProbabilityTheory.compensatedPoissonMeasure_singleton_zero_prod`,
  `ProbabilityTheory.compensatedPoissonMeasure_restrict`,
  `ProbabilityTheory.integral_compensatedPoissonMeasure`,
  `ProbabilityTheory.eLpNorm_compensatedPoissonMeasure`,
  `ProbabilityTheory.memLp_compensatedPoissonMeasure_iff`.
* `ProbabilityTheory.IsCompensatedPoissonIntegrable`,
  `ProbabilityTheory.isCompensatedPoissonIntegrable_iff`,
  `ProbabilityTheory.isCompensatedPoissonIntegrable_zero`,
  `ProbabilityTheory.isCompensatedPoissonIntegrable_indicator_rect`,
  `ProbabilityTheory.topologicalClosure_span_indicatorConstLp_compensatedPoissonMeasure_eq_top`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma sigmaFinite_nnvolume : SigmaFinite TauCeti.nnvolume :=
  ⟨⟨⟨fun n ↦ Set.Iic (n : ℝ≥0), fun _ ↦ Set.mem_univ _, fun n ↦ by simp,
    Set.iUnion_eq_univ_iff.mpr fun x ↦ exists_nat_ge x⟩⟩⟩

namespace ProbabilityTheory

/-! ### Filtered Poisson random measures and canonical product witness -/

section FilteredPoissonRandomMeasure

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]

/-- A **filtered Poisson random measure** on `ℝ≥0 × Z` with intensity `nnvolume.prod ν` relative
to a filtration `ℱ` under `P`: `N` is a Poisson random measure with intensity `nnvolume.prod ν`,
restrictions to `[0, t] × Z` are `ℱ t`-measurable, and restrictions to `(s, ∞) × Z` are
independent of `ℱ s`. -/
structure IsFilteredPoissonRandomMeasure (ℱ : Filtration ℝ≥0 mΩ)
    (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω := by volume_tac) : Prop where
  /-- `N` is a Poisson random measure on `ℝ≥0 × Z` with intensity `nnvolume.prod ν` under `P`. -/
  isPoisson : IsPoissonRandomMeasure P N (TauCeti.nnvolume.prod ν)
  /-- Restrictions of `N` to `[0, t] × Z` are measurable with respect to `ℱ t`. -/
  measurable_restrict :
    ∀ t : ℝ≥0, Measurable[ℱ t, inferInstance] (fun ω ↦ (N ω).restrict (Set.Iic t ×ˢ Set.univ))
  /-- Restrictions of `N` to `(s, ∞) × Z` are independent of `ℱ s` under `P`. -/
  indep_restrict_Ioi : ∀ s : ℝ≥0,
    Indep (.comap (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P

/-- Unfolding lemma for `ProbabilityTheory.IsFilteredPoissonRandomMeasure`. -/
lemma isFilteredPoissonRandomMeasure_def (ℱ : Filtration ℝ≥0 mΩ)
    (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω) :
    IsFilteredPoissonRandomMeasure ℱ N ν P =
      (IsPoissonRandomMeasure P N (TauCeti.nnvolume.prod ν) ∧
        (∀ t : ℝ≥0,
          Measurable[ℱ t, inferInstance] (fun ω ↦ (N ω).restrict (Set.Iic t ×ˢ Set.univ))) ∧
        (∀ s : ℝ≥0, Indep
          (.comap (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)) :=
  propext ⟨fun h ↦ ⟨h.isPoisson, h.measurable_restrict, h.indep_restrict_Ioi⟩, fun ⟨h1, h2,
    h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence characterization of `ProbabilityTheory.IsFilteredPoissonRandomMeasure`. -/
@[simp, grind =]
theorem isFilteredPoissonRandomMeasure_iff {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} {P : Measure Ω} :
    IsFilteredPoissonRandomMeasure ℱ N ν P ↔
      IsPoissonRandomMeasure P N (TauCeti.nnvolume.prod ν) ∧
        (∀ t : ℝ≥0,
          Measurable[ℱ t, inferInstance] (fun ω ↦ (N ω).restrict (Set.Iic t ×ˢ Set.univ))) ∧
        (∀ s : ℝ≥0, Indep
          (.comap (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P) :=
  ⟨fun h ↦ ⟨h.isPoisson, h.measurable_restrict, h.indep_restrict_Ioi⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2,
    h3⟩⟩

namespace IsFilteredPoissonRandomMeasure

variable {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} {P : Measure Ω}

/-- The underlying sample measure `P` of a filtered Poisson random measure is a probability
measure. -/
theorem isProbabilityMeasure (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) :
    IsProbabilityMeasure P := hN.isPoisson.isProbabilityMeasure

/-- A filtered Poisson random measure is measurable as a map into `Measure (ℝ≥0 × Z)`. -/
@[fun_prop]
theorem measurable (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) : Measurable N :=
  hN.isPoisson.measurable

/-- Evaluating `N` on any measurable subset of `[0, t] × Z` is `ℱ t`-measurable. -/
theorem measurable_eval_of_subset_Iic (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (t : ℝ≥0)
    {S : Set (ℝ≥0 × Z)} (hS : MeasurableSet S) (hsub : S ⊆ Set.Iic t ×ˢ Set.univ) :
    Measurable[ℱ t] (fun ω ↦ N ω S) := by
  rw [show (fun ω ↦ N ω S) = fun ω ↦ ((N ω).restrict (Set.Iic t ×ˢ Set.univ)) S from
    funext fun ω ↦ by rw [Measure.restrict_apply hS, Set.inter_eq_left.mpr hsub]]
  exact (Measure.measurable_coe hS).comp (hN.measurable_restrict t)

/-- Evaluating `N` on `(min a t, min b t] × B` is `ℱ t`-measurable. -/
theorem measurable_eval_Ioc_min (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (a b t : ℝ≥0)
    {B : Set Z} (hB : MeasurableSet B) :
    Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc (min a t) (min b t) ×ˢ B)) :=
  hN.measurable_eval_of_subset_Iic t (measurableSet_Ioc.prod hB)
    fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨hx.2.trans (min_le_right b t), trivial⟩

/-- Evaluating `N` on `(a, b] × B` is `ℱ t`-measurable whenever `b ≤ t`. -/
theorem measurable_eval_Ioc (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {a b t : ℝ≥0}
    (hb : b ≤ t) {B : Set Z} (hB : MeasurableSet B) :
    Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc a b ×ˢ B)) :=
  hN.measurable_eval_of_subset_Iic t (measurableSet_Ioc.prod hB)
    fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨hx.2.trans hb, trivial⟩

/-- The `σ`-algebra generated by `ω ↦ N ω E` is independent of `ℱ s` when `E ⊆ (s, ∞) × Z`. -/
theorem indep_of_subset_Ioi (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (s : ℝ≥0)
    {E : Set (ℝ≥0 × Z)} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioi s ×ˢ Set.univ) :
    Indep (.comap (fun ω ↦ N ω E) inferInstance) (ℱ s) P := by
  have heq : (fun ω ↦ N ω E) = (fun μ : Measure (ℝ≥0 × Z) ↦ μ E) ∘
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) := by
    ext ω; rw [Function.comp_apply, Measure.restrict_apply hE, Set.inter_eq_left.mpr hsub]
  refine indep_of_indep_of_le_left (hN.indep_restrict_Ioi s) ?_
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measure.measurable_coe hE).comap_le

/-- Evaluating `N` on `E ⊆ (s, ∞) × Z` is independent of any `ℱ s`-measurable random variable. -/
theorem indepFun_eval_of_subset_Ioi (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (s : ℝ≥0)
    {E : Set (ℝ≥0 × Z)} (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioi s ×ˢ Set.univ)
    {E' : Type*} [MeasurableSpace E'] {Y : Ω → E'} (hY : Measurable[ℱ s] Y) :
    IndepFun (fun ω ↦ N ω E) Y P :=
  (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right (hN.indep_of_subset_Ioi s hE hsub) hY.comap_le)

/-- Evaluating `N` on `A ⊆ (s, t] × B` is independent of any `ℱ s`-measurable random variable. -/
theorem indepFun_eval_Ioc (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (s t : ℝ≥0) {B : Set Z}
    {A : Set (ℝ≥0 × Z)} (hA : MeasurableSet A) (hsub : A ⊆ Set.Ioc s t ×ˢ B)
    {E' : Type*} [MeasurableSpace E'] {Y : Ω → E'} (hY : Measurable[ℱ s] Y) :
    IndepFun (fun ω ↦ N ω A) Y P :=
  hN.indepFun_eval_of_subset_Ioi s hA (hsub.trans fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨hx.1, trivial⟩) hY

end IsFilteredPoissonRandomMeasure

end FilteredPoissonRandomMeasure

section CanonicalWitness

/-- Natural restriction filtration on `Measure (ℝ≥0 × Z)` generated by `μ ↦ μ|_{[0, t] × Z}`. -/
@[expose] def poissonProductFiltration (Z : Type*) [MeasurableSpace Z] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure (ℝ≥0 × Z))) where
  seq t := .comap (fun μ : Measure (ℝ≥0 × Z) ↦ μ.restrict (Set.Iic t ×ˢ Set.univ)) inferInstance
  mono' s t hst := by
    have hcomp : (fun μ : Measure (ℝ≥0 × Z) ↦ μ.restrict (Set.Iic s ×ˢ Set.univ)) =
        (fun μ : Measure (ℝ≥0 × Z) ↦ μ.restrict (Set.Iic s ×ˢ Set.univ)) ∘
          (fun μ : Measure (ℝ≥0 × Z) ↦ μ.restrict (Set.Iic t ×ˢ Set.univ)) := by
      ext μ A hA
      rw [Function.comp_apply,
        Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ),
        Set.inter_eq_left.mpr (Set.prod_mono (Set.Iic_subset_Iic.mpr hst) Set.Subset.rfl)]
    change MeasurableSpace.comap _ inferInstance ≤ MeasurableSpace.comap _ inferInstance
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      simpa only [Measure.restrict_apply hA] using
        Measure.measurable_coe (hA.inter (measurableSet_Iic.prod MeasurableSet.univ))).comap_le
  le' _ := (Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using
      Measure.measurable_coe (hA.inter (measurableSet_Iic.prod MeasurableSet.univ))).comap_le

/-- Pointwise definition of `ProbabilityTheory.poissonProductFiltration`. -/
@[simp, grind =]
theorem poissonProductFiltration_apply (Z : Type*) [MeasurableSpace Z] (t : ℝ≥0) :
    poissonProductFiltration Z t =
      .comap (fun μ : Measure (ℝ≥0 × Z) ↦ μ.restrict (Set.Iic t ×ˢ Set.univ)) inferInstance := rfl

/-- The product intensity `TauCeti.nnvolume.prod ν` is `σ`-finite whenever `ν` is `σ`-finite. -/
theorem sigmaFinite_nnvolume_prod {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [SigmaFinite ν] : SigmaFinite (TauCeti.nnvolume.prod ν) := by
  have : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume; exact Measure.prod.instSigmaFinite

/-- Canonical witness `(Measure (ℝ≥0 × Z), (nnvolume.prod ν).poissonLaw, id)` for
`ProbabilityTheory.IsFilteredPoissonRandomMeasure` for every `σ`-finite measure `ν`. -/
theorem isFilteredPoissonRandomMeasure_poissonLaw (Z : Type*) [MeasurableSpace Z]
    (ν : Measure Z) [SigmaFinite ν] :
    let _ := sigmaFinite_nnvolume_prod ν
    IsFilteredPoissonRandomMeasure (poissonProductFiltration Z) id ν
      (TauCeti.nnvolume.prod ν).poissonLaw := by
  let _ := sigmaFinite_nnvolume_prod ν
  have hprm := isPoissonRandomMeasure_of_laplaceFunctional (Λ := TauCeti.nnvolume.prod ν)
    measurable_id fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf
  refine ⟨hprm, fun t ↦ by rw [poissonProductFiltration_apply]; exact comap_measurable _,
    fun s ↦ ?_⟩
  have hdisj : Disjoint (Set.Ioi s ×ˢ (Set.univ : Set Z)) (Set.Iic s ×ˢ Set.univ) := by
    rw [Set.disjoint_left]; rintro ⟨x, _⟩ ⟨h1, _⟩ ⟨h2, _⟩; exact h1.not_ge h2
  rw [poissonProductFiltration_apply]
  exact (IndepFun_iff_Indep _ _ _).mp (hprm.indepFun_restrict
    (measurableSet_Ioi.prod MeasurableSet.univ) (measurableSet_Iic.prod MeasurableSet.univ) hdisj)

end CanonicalWitness

/-! ### Predictable energy measure, integrability, and `L²` density -/

section EnergyMeasureAndIntegrability

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]

/-- The predictable product `σ`-algebra `ℱ.predictable.prod inferInstance` is contained in the
ambient product `σ`-algebra on `(ℝ≥0 × Ω) × Z`. -/
lemma compensatedPoisson_predictable_prod_le (ℱ : Filtration ℝ≥0 mΩ) :
    ℱ.predictable.prod (inferInstance : MeasurableSpace Z) ≤
      inferInstanceAs (MeasurableSpace ((ℝ≥0 × Ω) × Z)) :=
  sup_le ((MeasurableSpace.comap_mono ℱ.predictable_le_prod).trans le_sup_left)
    (le_sup_right : MeasurableSpace.comap Prod.snd inferInstance ≤ _)

/-- Finite-horizon predictable space–time energy measure `((timeMeasure T).prod P).prod ν`
trimmed to `ℱ.predictable.prod inferInstance`. -/
@[expose] def compensatedPoissonMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ν : Measure Z)
    (T : ℝ≥0) : @Measure ((ℝ≥0 × Ω) × Z) (ℱ.predictable.prod inferInstance) :=
  (((TauCeti.Probability.timeMeasure T).prod P).prod ν).trim
    (compensatedPoisson_predictable_prod_le ℱ)

/-- Unfolding lemma for `ProbabilityTheory.compensatedPoissonMeasure`. -/
lemma compensatedPoissonMeasure_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ν : Measure Z)
    (T : ℝ≥0) :
    compensatedPoissonMeasure ℱ P ν T =
      (((TauCeti.Probability.timeMeasure T).prod P).prod ν).trim
        (compensatedPoisson_predictable_prod_le ℱ) := rfl

/-- On predictably measurable sets, `compensatedPoissonMeasure` agrees with the ambient product
measure `((timeMeasure T).prod P).prod ν`. -/
theorem compensatedPoissonMeasure_apply (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ν : Measure Z)
    (T : ℝ≥0) {E : Set ((ℝ≥0 × Ω) × Z)}
    (hE : MeasurableSet[ℱ.predictable.prod inferInstance] E) :
    compensatedPoissonMeasure ℱ P ν T E =
      (((TauCeti.Probability.timeMeasure T).prod P).prod ν) E := by
  rw [compensatedPoissonMeasure_def, trim_measurableSet_eq _ hE]

/-- Measure assigned by `compensatedPoissonMeasure` to a predictable space–time rectangle
`((a, b] × A) × B`. -/
@[simp]
theorem compensatedPoissonMeasure_Ioc_prod_prod (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [SFinite P] (ν : Measure Z) [SFinite ν] (T a b : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ a] A) {B : Set Z} (hB : MeasurableSet B) :
    compensatedPoissonMeasure ℱ P ν T ((Set.Ioc a b ×ˢ A) ×ˢ B) =
      ENNReal.ofReal ((min b T : ℝ≥0) - (a : ℝ)) * P A * ν B := by
  rw [compensatedPoissonMeasure_apply ℱ P ν T ((measurableSet_predictable_Ioc_prod a b hA).prod hB),
    Measure.prod_prod, Measure.prod_prod, timeMeasure_Ioc]

/-- Initial time slice `({0} × A) × B` has zero `compensatedPoissonMeasure`. -/
@[simp]
theorem compensatedPoissonMeasure_singleton_zero_prod (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [SFinite P] (ν : Measure Z) [SFinite ν] (T : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ 0] A) {B : Set Z} (hB : MeasurableSet B) :
    compensatedPoissonMeasure ℱ P ν T (({0} ×ˢ A) ×ˢ B) = 0 := by
  have hA0 : MeasurableSet[ℱ ⊥] A := by simpa only [NNReal.bot_eq_zero] using hA
  have hbot : MeasurableSet[ℱ.predictable] ({0} ×ˢ A) := by
    simpa only [NNReal.bot_eq_zero] using measurableSet_predictable_singleton_bot_prod hA0
  have hzero : MeasurableSet[ℱ.predictable.prod inferInstance] (({0} ×ˢ A) ×ˢ B) := hbot.prod hB
  rw [compensatedPoissonMeasure_apply ℱ P ν T hzero, Measure.prod_prod, Measure.prod_prod,
    timeMeasure_singleton_zero, zero_mul, zero_mul]

/-- At horizon `0`, `compensatedPoissonMeasure` is the zero measure. -/
@[simp]
theorem compensatedPoissonMeasure_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ν : Measure Z) :
    compensatedPoissonMeasure ℱ P ν 0 = 0 := by simp [compensatedPoissonMeasure_def]

/-- Restricting `compensatedPoissonMeasure ℱ P ν T` to `((0, S] × Ω) × Z` yields
`compensatedPoissonMeasure ℱ P ν (min S T)`. -/
@[simp]
theorem compensatedPoissonMeasure_restrict (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [SFinite P]
    (ν : Measure Z) [SFinite ν] (T S : ℝ≥0) :
    (compensatedPoissonMeasure ℱ P ν T).restrict ((Set.Ioc 0 S ×ˢ Set.univ) ×ˢ Set.univ) =
      compensatedPoissonMeasure ℱ P ν (min S T) := by
  have hS : MeasurableSet[ℱ.predictable.prod inferInstance]
      ((Set.Ioc 0 S ×ˢ (Set.univ : Set Ω)) ×ˢ (Set.univ : Set Z)) :=
    (measurableSet_predictable_Ioc_prod 0 S MeasurableSet.univ).prod MeasurableSet.univ
  rw [compensatedPoissonMeasure_def, restrict_trim _ _ hS, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.restrict_prod_eq_prod_univ, timeMeasure_restrict, compensatedPoissonMeasure_def]

/-- Bochner integrals against `compensatedPoissonMeasure` equal integrals against the ambient
product measure for predictably strongly measurable functions. -/
theorem integral_compensatedPoissonMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ν : Measure Z)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ℝ≥0 × Ω) × Z → E}
    (hf : StronglyMeasurable[ℱ.predictable.prod inferInstance] f) (T : ℝ≥0) :
    ∫ p, f p ∂compensatedPoissonMeasure ℱ P ν T =
      ∫ p, f p ∂(((TauCeti.Probability.timeMeasure T).prod P).prod ν) :=
  (integral_trim (compensatedPoisson_predictable_prod_le ℱ) hf).symm

/-- `eLpNorm` against `compensatedPoissonMeasure` coincides with the ambient product-measure
`eLpNorm` for predictably strongly measurable functions. -/
theorem eLpNorm_compensatedPoissonMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ν : Measure Z)
    {E : Type*} [NormedAddCommGroup E] {f : (ℝ≥0 × Ω) × Z → E}
    (hf : StronglyMeasurable[ℱ.predictable.prod inferInstance] f) (T : ℝ≥0) (p : ℝ≥0∞) :
    eLpNorm f p (compensatedPoissonMeasure ℱ P ν T) =
      eLpNorm f p (((TauCeti.Probability.timeMeasure T).prod P).prod ν) :=
  eLpNorm_trim (compensatedPoisson_predictable_prod_le ℱ) hf

/-- `MemLp` against `compensatedPoissonMeasure` coincides with `MemLp` against the ambient product
measure for predictably strongly measurable functions. -/
theorem memLp_compensatedPoissonMeasure_iff (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (ν : Measure Z) {E : Type*} [NormedAddCommGroup E] {f : (ℝ≥0 × Ω) × Z → E}
    (hf : StronglyMeasurable[ℱ.predictable.prod inferInstance] f) (T : ℝ≥0) (p : ℝ≥0∞) :
    MemLp f p (compensatedPoissonMeasure ℱ P ν T) ↔
      MemLp f p (((TauCeti.Probability.timeMeasure T).prod P).prod ν) := by
  simp only [MemLp, compensatedPoissonMeasure_def,
    inhmgELpNorm_trim (compensatedPoisson_predictable_prod_le ℱ) hf]

/-- Compensated-Poisson integrability relative to `(ℱ, ν, P)`: joint predictable–spatial
strong measurability together with `L²` membership on every finite horizon `[0, T]`. -/
@[expose] def IsCompensatedPoissonIntegrable (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure Z)
    (P : Measure Ω) (H : ℝ≥0 → Ω → Z → ℝ) : Prop :=
  StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) ∧
    ∀ T : ℝ≥0, MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) 2
      (((TauCeti.Probability.timeMeasure T).prod P).prod ν)

/-- Unfolding lemma for `ProbabilityTheory.IsCompensatedPoissonIntegrable`. -/
lemma isCompensatedPoissonIntegrable_def (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure Z) (P : Measure Ω)
    (H : ℝ≥0 → Ω → Z → ℝ) :
    IsCompensatedPoissonIntegrable ℱ ν P H =
      (StronglyMeasurable[ℱ.predictable.prod inferInstance]
          (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) ∧
        ∀ T : ℝ≥0, MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) 2
          (((TauCeti.Probability.timeMeasure T).prod P).prod ν)) := rfl

/-- Equivalence characterization of `ProbabilityTheory.IsCompensatedPoissonIntegrable`. -/
@[simp, grind =]
theorem isCompensatedPoissonIntegrable_iff {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z}
    {P : Measure Ω} {H : ℝ≥0 → Ω → Z → ℝ} :
    IsCompensatedPoissonIntegrable ℱ ν P H ↔
      StronglyMeasurable[ℱ.predictable.prod inferInstance]
          (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) ∧
        ∀ T : ℝ≥0, MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) 2
          (((TauCeti.Probability.timeMeasure T).prod P).prod ν) := Iff.rfl

/-- The identically zero integrand is compensated-Poisson integrable. -/
theorem isCompensatedPoissonIntegrable_zero (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure Z)
    (P : Measure Ω) : IsCompensatedPoissonIntegrable ℱ ν P 0 :=
  ⟨stronglyMeasurable_zero, fun _ ↦ MemLp.zero⟩

namespace IsCompensatedPoissonIntegrable

variable {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z} {P : Measure Ω} {H K : ℝ≥0 → Ω → Z → ℝ}

/-- Joint predictable–spatial strong measurability of a compensated-Poisson integrand. -/
theorem stronglyMeasurable (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) := hH.1

/-- Ambient `L²` membership on horizon `T` for a compensated-Poisson integrand. -/
theorem memLp (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (T : ℝ≥0) :
    MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) 2
      (((TauCeti.Probability.timeMeasure T).prod P).prod ν) := hH.2 T

/-- `L²` membership under the trimmed `compensatedPoissonMeasure` on horizon `T`. -/
theorem memLp_compensatedPoissonMeasure (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (T : ℝ≥0) :
    MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) 2 (compensatedPoissonMeasure ℱ P ν T) :=
  (memLp_compensatedPoissonMeasure_iff ℱ P ν hH.stronglyMeasurable T 2).mpr (hH.memLp T)

/-- Canonical `Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T)` element attached to `H` on horizon
`T`. -/
@[expose] def toLp (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (T : ℝ≥0) :
    Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) :=
  (hH.memLp_compensatedPoissonMeasure T).toLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2)

/-- Unfolding lemma for `IsCompensatedPoissonIntegrable.toLp`. -/
lemma toLp_def (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (T : ℝ≥0) :
    hH.toLp T =
      (hH.memLp_compensatedPoissonMeasure T).toLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) :=
  rfl

/-- Negation preserves compensated-Poisson integrability. -/
theorem neg (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    IsCompensatedPoissonIntegrable ℱ ν P (-H) :=
  ⟨hH.stronglyMeasurable.neg, fun T ↦ (hH.memLp T).neg⟩

/-- Addition preserves compensated-Poisson integrability. -/
theorem add (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsCompensatedPoissonIntegrable ℱ ν P K) :
    IsCompensatedPoissonIntegrable ℱ ν P (H + K) :=
  ⟨hH.stronglyMeasurable.add hK.stronglyMeasurable, fun T ↦ (hH.memLp T).add (hK.memLp T)⟩

/-- Subtraction preserves compensated-Poisson integrability. -/
theorem sub (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsCompensatedPoissonIntegrable ℱ ν P K) :
    IsCompensatedPoissonIntegrable ℱ ν P (H - K) :=
  ⟨hH.stronglyMeasurable.sub hK.stronglyMeasurable, fun T ↦ (hH.memLp T).sub (hK.memLp T)⟩

/-- Scalar multiplication preserves compensated-Poisson integrability. -/
theorem const_mul (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (c : ℝ) :
    IsCompensatedPoissonIntegrable ℱ ν P (fun t ω z ↦ c * H t ω z) :=
  ⟨hH.stronglyMeasurable.const_mul c, fun T ↦ (hH.memLp T).const_mul c⟩

/-- Deterministic time truncation `t ≤ S` preserves compensated-Poisson integrability. -/
theorem ite_le_const (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (S : ℝ≥0) :
    IsCompensatedPoissonIntegrable ℱ ν P (fun t ω z ↦ if t ≤ S then H t ω z else 0) := by
  have hS : MeasurableSet[ℱ.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × Z | p.1.1 ≤ S} :=
    (measurableSet_Iic (a := S)).preimage (ℱ.measurable_fst_predictable.comp
      (@measurable_fst _ _ ℱ.predictable (inferInstance : MeasurableSpace Z)))
  have hind : (fun p : (ℝ≥0 × Ω) × Z ↦ if p.1.1 ≤ S then H p.1.1 p.1.2 p.2 else 0) =
      ({p : (ℝ≥0 × Ω) × Z | p.1.1 ≤ S}).indicator (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) := by
    ext p; by_cases hp : p.1.1 ≤ S <;> simp [hp]
  refine ⟨hind ▸ hH.stronglyMeasurable.indicator hS, fun T ↦ ?_⟩
  rw [hind]
  exact (hH.memLp T).indicator (compensatedPoisson_predictable_prod_le ℱ _ hS).nullMeasurableSet

/-- Product-almost-everywhere congruence preserves compensated-Poisson integrability provided the
replacement integrand is jointly predictably strongly measurable. -/
theorem congr (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2))
    (heq : ∀ T : ℝ≥0, (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) =ᵐ[
        ((TauCeti.Probability.timeMeasure T).prod P).prod ν]
        (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2)) :
    IsCompensatedPoissonIntegrable ℱ ν P K := ⟨hK, fun T ↦ (hH.memLp T).ae_eq (heq T)⟩

/-- `toLp` commutes with addition. -/
theorem toLp_add (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsCompensatedPoissonIntegrable ℱ ν P K) (T : ℝ≥0) :
    (hH.add hK).toLp T = hH.toLp T + hK.toLp T := by simp [toLp, ← MemLp.toLp_add]; rfl

/-- `toLp` commutes with subtraction. -/
theorem toLp_sub (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsCompensatedPoissonIntegrable ℱ ν P K) (T : ℝ≥0) :
    (hH.sub hK).toLp T = hH.toLp T - hK.toLp T := by simp [toLp, ← MemLp.toLp_sub]; rfl

/-- `toLp` commutes with scalar multiplication. -/
theorem toLp_const_mul (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (c : ℝ) (T : ℝ≥0) :
    (hH.const_mul c).toLp T = c • hH.toLp T := by
  apply Lp.ext
  filter_upwards [((hH.const_mul c).memLp_compensatedPoissonMeasure T).coeFn_toLp,
    Lp.coeFn_smul c (hH.toLp T), (hH.memLp_compensatedPoissonMeasure T).coeFn_toLp] with p h1 h2 h3
  change (hH.const_mul c).toLp T p = _ at h1; change hH.toLp T p = _ at h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

/-- `toLp` maps the zero integrand to zero. -/
theorem toLp_zero (T : ℝ≥0) : (isCompensatedPoissonIntegrable_zero ℱ ν P).toLp T = 0 := by
  apply Lp.ext; exact ((isCompensatedPoissonIntegrable_zero ℱ ν P).memLp_compensatedPoissonMeasure
    T).coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 _).symm

end IsCompensatedPoissonIntegrable

/-- The indicator of a predictable space–time rectangle `((a, b] × A) × B` with `A ∈ ℱ a` and
`ν B < ∞` is compensated-Poisson integrable. -/
theorem isCompensatedPoissonIntegrable_indicator_rect (ℱ : Filtration ℝ≥0 mΩ) {ν : Measure Z}
    [SFinite ν] {P : Measure Ω} [IsFiniteMeasure P] (a b : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ a] A) {B : Set Z} (hB : MeasurableSet B) (hνB : ν B < ∞) :
    IsCompensatedPoissonIntegrable ℱ ν P
      (fun t ω z ↦ ((Set.Ioc a b ×ˢ A) ×ˢ B).indicator (1 : (ℝ≥0 × Ω) × Z → ℝ) ((t, ω), z)) := by
  have hE : MeasurableSet[ℱ.predictable.prod inferInstance] ((Set.Ioc a b ×ˢ A) ×ˢ B) :=
    (measurableSet_predictable_Ioc_prod a b hA).prod hB
  refine ⟨stronglyMeasurable_const.indicator hE, fun T ↦ memLp_indicator_const 2
    (compensatedPoisson_predictable_prod_le ℱ _ hE).nullMeasurableSet 1 (Or.inr ?_)⟩
  rw [Measure.prod_prod, Measure.prod_prod, timeMeasure_Ioc]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A)) hνB.ne

/-- **Predictable rectangle density in $L^2$**: the closed linear span of indicator functions of
elementary predictable rectangles `((a, b] × A) × B` (`a ≤ b`, `A ∈ ℱ a`, `ν B < ∞`) equals all of
`Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T)`. -/
theorem topologicalClosure_span_indicatorConstLp_compensatedPoissonMeasure_eq_top
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure Z) [SigmaFinite ν]
    (T : ℝ≥0) :
    (Submodule.span ℝ {g : Lp ℝ 2 (compensatedPoissonMeasure ℱ P ν T) |
      ∃ (a b : ℝ≥0) (_ : a ≤ b) (A : Set Ω) (hA : MeasurableSet[ℱ a] A)
        (B : Set Z) (hB : MeasurableSet B) (_ : ν B < ∞)
        (hfin : compensatedPoissonMeasure ℱ P ν T ((Set.Ioc a b ×ˢ A) ×ˢ B) ≠ ∞),
        g = indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
          ((measurableSet_predictable_Ioc_prod a b hA).prod hB) hfin 1}).topologicalClosure =
      ⊤ := by
  let S : Set (Set ((ℝ≥0 × Ω) × Z)) :=
    {E | ∃ u ∈ ℱ.elementarySets, ∃ B, MeasurableSet B ∧ ν B < ∞ ∧ E = u ×ˢ B}
  have hgen : ℱ.predictable.prod (inferInstance : MeasurableSpace Z) =
      MeasurableSpace.generateFrom S := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun E ⟨u, hu, B, hB, _, hE⟩ ↦
      hE ▸ (ℱ.measurableSet_predictable_of_mem_elementarySets hu).prod hB)
    let mG := MeasurableSpace.generateFrom S
    have h_univ_Z (B : Set Z) (hB : MeasurableSet B) (hνB : ν B < ∞) :
        MeasurableSet[mG] ((Set.univ : Set (ℝ≥0 × Ω)) ×ˢ B) := by
      have huniv : ((Set.univ : Set (ℝ≥0 × Ω)) ×ˢ B) = (({0} ×ˢ (Set.univ : Set Ω)) ×ˢ B) ∪
          ⋃ k : ℕ, ((Set.Ioc 0 (k : ℝ≥0) ×ˢ (Set.univ : Set Ω)) ×ˢ B) := by
        ext ⟨⟨t, ω⟩, z⟩; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ioc]
        refine ⟨fun hz ↦ ?_, by rintro (⟨⟨_, _⟩, hz⟩ | ⟨_, ⟨_, _⟩, hz⟩) <;> exact hz⟩
        rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h0 | ht
        · exact Or.inl ⟨⟨h0.symm, trivial⟩, hz⟩
        · obtain ⟨k, hk⟩ := exists_nat_ge t; exact Or.inr ⟨k, ⟨⟨ht, hk⟩, trivial⟩, hz⟩
      rw [huniv]
      exact (MeasurableSpace.measurableSet_generateFrom (⟨{0} ×ˢ Set.univ, by
          simpa only [NNReal.bot_eq_zero] using
            ℱ.singleton_bot_prod_mem_elementarySets MeasurableSet.univ, B, hB, hνB, rfl⟩ :
          (({0} ×ˢ (Set.univ : Set Ω)) ×ˢ B) ∈ S)).union
        (MeasurableSet.iUnion fun k ↦ MeasurableSpace.measurableSet_generateFrom
          ⟨Set.Ioc 0 (k : ℝ≥0) ×ˢ Set.univ,
            ℱ.Ioc_prod_mem_elementarySets 0 k MeasurableSet.univ, B, hB, hνB, rfl⟩)
    have h_fst_prod (n : ℕ) {u : Set (ℝ≥0 × Ω)} (hu : MeasurableSet[ℱ.predictable] u) :
        MeasurableSet[mG] (u ×ˢ spanningSets ν n) := by
      let 𝒜 : MeasurableSpace (ℝ≥0 × Ω) :=
        { MeasurableSet' := fun s ↦ MeasurableSet[mG] (s ×ˢ spanningSets ν n)
          measurableSet_empty := by simpa only [Set.empty_prod] using MeasurableSet.empty
          measurableSet_compl := fun s hs ↦ by
            have hc : sᶜ ×ˢ spanningSets ν n =
                (Set.univ ×ˢ spanningSets ν n) \ (s ×ˢ spanningSets ν n) := by
              ext ⟨p, z⟩; simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_sdiff,
                Set.mem_univ, true_and]; tauto
            change MeasurableSet[mG] (sᶜ ×ˢ spanningSets ν n); rw [hc]
            exact (h_univ_Z _ (measurableSet_spanningSets ν n)
              (measure_spanningSets_lt_top ν n)).diff hs
          measurableSet_iUnion := fun f hf ↦ by
            rw [Set.iUnion_prod_const]; exact MeasurableSet.iUnion hf }
      have hle : ℱ.predictable ≤ 𝒜 := by
        rw [ℱ.predictable_eq_generateFrom_elementarySets]
        exact MeasurableSpace.generateFrom_le fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
          ⟨s, hs, spanningSets ν n, measurableSet_spanningSets ν n,
            measure_spanningSets_lt_top ν n, rfl⟩
      exact hle u hu
    refine sup_le (fun E ⟨u, hu, hE⟩ ↦ ?_) (fun E ⟨B, hB, hE⟩ ↦ ?_)
    · rw [← hE, show (Prod.fst ⁻¹' u : Set ((ℝ≥0 × Ω) × Z)) = ⋃ n : ℕ, u ×ˢ spanningSets ν n by
        rw [← Set.prod_iUnion, iUnion_spanningSets, Set.prod_univ]]
      exact MeasurableSet.iUnion fun n ↦ h_fst_prod n hu
    · rw [← hE, show (Prod.snd ⁻¹' B : Set ((ℝ≥0 × Ω) × Z)) =
          ⋃ n : ℕ, Set.univ ×ˢ (B ∩ spanningSets ν n) by
        rw [← Set.prod_iUnion, ← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ,
          Set.univ_prod]]
      exact MeasurableSet.iUnion fun n ↦ h_univ_Z (B ∩ spanningSets ν n)
        (hB.inter (measurableSet_spanningSets ν n))
        ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n))
  have hpi : IsPiSystem S := by
    rintro _ ⟨u₁, hu₁, B₁, hB₁, hν₁, rfl⟩ _ ⟨u₂, hu₂, B₂, hB₂, hν₂, rfl⟩ hne
    rw [Set.prod_inter_prod] at hne ⊢; obtain ⟨⟨p, _⟩, hp, _⟩ := hne
    exact ⟨u₁ ∩ u₂, ℱ.isPiSystem_elementarySets u₁ hu₁ u₂ hu₂ ⟨p, hp⟩, B₁ ∩ B₂, hB₁.inter hB₂,
      (measure_mono Set.inter_subset_left).trans_lt hν₁, rfl⟩
  have hcover : IsCountablySpanning S := by
    obtain ⟨e, he_mem, he_union⟩ := ℱ.isCountablySpanning_elementarySets
    refine ⟨fun k ↦ e (Nat.unpair k).1 ×ˢ spanningSets ν (Nat.unpair k).2, fun k ↦
      ⟨e _, he_mem _, spanningSets ν _, measurableSet_spanningSets ν _,
        measure_spanningSets_lt_top ν _, rfl⟩, ?_⟩
    ext ⟨p, z⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (he_union.symm ▸ Set.mem_univ p)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ Set.mem_univ z)
    exact ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using ⟨hi, hj⟩⟩
  have hfin : ∀ E ∈ S, compensatedPoissonMeasure ℱ P ν T E ≠ ∞ := by
    rintro _ ⟨u, hu, B, hB, hνB, rfl⟩
    rw [compensatedPoissonMeasure_apply ℱ P ν T
      ((ℱ.measurableSet_predictable_of_mem_elementarySets hu).prod hB), Measure.prod_prod]
    exact ENNReal.mul_ne_top
      ((measure_mono (Set.subset_univ u)).trans_lt (measure_lt_top _ Set.univ)).ne hνB.ne
  let : MeasurableSpace ((ℝ≥0 × Ω) × Z) := ℱ.predictable.prod inferInstance
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    (μ := compensatedPoissonMeasure ℱ P ν T) hgen hpi hcover hfin
  apply top_unique; rw [← hd]; apply Submodule.topologicalClosure_mono; apply Submodule.span_le.mpr
  rintro g ⟨_, ⟨u, hu, B, hB, hνB, rfl⟩, rfl⟩
  rcases (ℱ.mem_elementarySets_iff.mp hu) with ⟨A, hA, rfl⟩ | ⟨a, b, A, hA, rfl⟩
  · have hA' : MeasurableSet[ℱ 0] A := by simpa only [NNReal.bot_eq_zero] using hA
    have hm0 : compensatedPoissonMeasure ℱ P ν T (({⊥} ×ˢ A) ×ˢ B) = 0 := by
      simpa only [NNReal.bot_eq_zero] using
        compensatedPoissonMeasure_singleton_zero_prod ℱ P ν T hA' hB
    have hnorm0 : ‖indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
        (hgen ▸ MeasurableSpace.measurableSet_generateFrom ⟨{⊥} ×ˢ A, hu, B, hB, hνB, rfl⟩)
        (hfin _ ⟨{⊥} ×ˢ A, hu, B, hB, hνB, rfl⟩) (1 : ℝ)‖ = 0 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, hm0]; simp
    rw [norm_eq_zero.mp hnorm0]; exact Submodule.zero_mem _
  · rcases le_or_gt a b with hab | hab
    · exact Submodule.subset_span ⟨a, b, hab, A, hA, B, hB, hνB,
        hfin _ ⟨Set.Ioc a b ×ˢ A, hu, B, hB, hνB, rfl⟩, rfl⟩
    · have hnorm0 : ‖indicatorConstLp (μ := compensatedPoissonMeasure ℱ P ν T) 2
          (hgen ▸ MeasurableSpace.measurableSet_generateFrom
            ⟨Set.Ioc a b ×ˢ A, hu, B, hB, hνB, rfl⟩)
          (hfin _ ⟨Set.Ioc a b ×ˢ A, hu, B, hB, hνB, rfl⟩) (1 : ℝ)‖ = 0 := by
        simp [Set.Ioc_eq_empty hab.not_gt]
      rw [norm_eq_zero.mp hnorm0]; exact Submodule.zero_mem _

end EnergyMeasureAndIntegrability

end ProbabilityTheory
