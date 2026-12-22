module

public import PaperLib.Probability.PointProcess.StationaryPalm.Shift
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Stationary Random Measures, Haar Intensity Proportionality, and Poisson Stationarity

This module defines unmarked and marked stationarity for random measures and Giry laws on
measurable additive groups, proves Haar proportionality of stationary intensity measures on locally
compact second-countable abelian groups, establishes stationarity of translation-invariant unmarked
and product-marked Poisson random measures, and records positive and negative stationarity
witnesses on `ℝ` and `ℝ × ℝ`.

## Main declarations

- `ProbabilityTheory.IsStationaryMeasureLaw`, `ProbabilityTheory.IsStationaryRandomMeasure`,
  `ProbabilityTheory.IsStationaryMarkedMeasureLaw`,
  `ProbabilityTheory.IsStationaryMarkedRandomMeasure`: unmarked and marked stationarity predicates
  together with Giry-law and equality-in-distribution characterizations.
- `ProbabilityTheory.IsStationaryRandomMeasure.isAddRightInvariant_bind`,
  `ProbabilityTheory.IsStationaryRandomMeasure.isAddLeftInvariant_bind`,
  `ProbabilityTheory.IsStationaryRandomMeasure.bind_eq_addHaarScalarFactor_smul`,
  `ProbabilityTheory.IsStationaryRandomMeasure.bind_apply_div_eq_addHaarScalarFactor`,
  `ProbabilityTheory.IsStationaryRandomMeasure.bind_eq_div_smul`: translation invariance and Haar
  proportionality of stationary intensity measures.
- `TauCeti.Probability.IsPoissonRandomMeasure.isStationaryRandomMeasure`,
  `TauCeti.Probability.isStationaryMeasureLaw_poissonLaw`,
  `TauCeti.Probability.IsPoissonRandomMeasure.isStationaryMarkedRandomMeasure_prod`,
  `TauCeti.Probability.isStationaryMarkedMeasureLaw_poissonLaw_prod`: stationarity of
  translation-invariant unmarked and product-marked Poisson random measures.
- `TauCeti.Probability.exists_isStationaryMeasureLaw_pos_real`,
  `TauCeti.Probability.not_isStationaryMeasureLaw_dirac_dirac_real`,
  `TauCeti.Probability.not_isStationaryRandomMeasure_dirac_dirac_real`,
  `TauCeti.Probability.exists_and_not_isStationaryMarkedMeasureLaw_real`,
  `TauCeti.Probability.not_isStationaryMarkedRandomMeasure_dirac_dirac_real`: positive and
  negative stationarity witnesses on `ℝ` and `ℝ × ℝ`.

## References

* Yan Ru Pei, *Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz
  gases*, arXiv:2609.28503 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Stationary unmarked and marked random measures -/

namespace ProbabilityTheory

section StationarityDefs

variable {Ω Ω' G E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace G] [MeasurableSpace E]

section Sub

variable [Sub G]

/-- A Giry measure `Q` on `Measure G` is stationary if it is invariant under pushforward along
every spatial shift `Measure.shift x`. -/
def IsStationaryMeasureLaw (Q : Measure (Measure G)) : Prop := ∀ x : G, Q.map (Measure.shift x) = Q

/-- Defining equation for `ProbabilityTheory.IsStationaryMeasureLaw`. -/
theorem isStationaryMeasureLaw_def (Q : Measure (Measure G)) :
    IsStationaryMeasureLaw Q = ∀ x : G, Q.map (Measure.shift x) = Q := (rfl)

/-- Equivalence characterization for `ProbabilityTheory.IsStationaryMeasureLaw`. -/
@[simp, grind =]
theorem isStationaryMeasureLaw_iff {Q : Measure (Measure G)} :
    IsStationaryMeasureLaw Q ↔ ∀ x : G, Q.map (Measure.shift x) = Q := Iff.rfl

/-- The zero Giry measure is vacuously stationary. -/
theorem isStationaryMeasureLaw_zero :
    IsStationaryMeasureLaw (0 : Measure (Measure G)) := fun _ ↦ Measure.map_zero _

/-- A random measure `N : Ω → Measure G` on `(Ω, P)` is stationary if `P` is a probability measure,
`N` is measurable, and `ω ↦ (N ω).shift x` has the same `P`-distribution as `N` for all `x : G`. -/
def IsStationaryRandomMeasure (P : Measure Ω) (N : Ω → Measure G) : Prop :=
  IsProbabilityMeasure P ∧ Measurable N ∧ ∀ x : G, IdentDistrib (fun ω ↦ (N ω).shift x) N P P

/-- Defining equation for `ProbabilityTheory.IsStationaryRandomMeasure`. -/
theorem isStationaryRandomMeasure_def (P : Measure Ω) (N : Ω → Measure G) :
    IsStationaryRandomMeasure P N = (IsProbabilityMeasure P ∧ Measurable N ∧
      ∀ x : G, IdentDistrib (fun ω ↦ (N ω).shift x) N P P) := (rfl)

/-- Equivalence characterization for `ProbabilityTheory.IsStationaryRandomMeasure`. -/
@[simp, grind =]
theorem isStationaryRandomMeasure_iff {P : Measure Ω} {N : Ω → Measure G} :
    IsStationaryRandomMeasure P N ↔ IsProbabilityMeasure P ∧ Measurable N ∧
      ∀ x : G, IdentDistrib (fun ω ↦ (N ω).shift x) N P P := Iff.rfl

/-- Sample-space probability property of a stationary random measure. -/
theorem IsStationaryRandomMeasure.isProbabilityMeasure {P : Measure Ω} {N : Ω → Measure G}
    (h : IsStationaryRandomMeasure P N) : IsProbabilityMeasure P := h.1

/-- Giry measurability of a stationary random measure. -/
@[fun_prop]
theorem IsStationaryRandomMeasure.measurable {P : Measure Ω} {N : Ω → Measure G}
    (h : IsStationaryRandomMeasure P N) : Measurable N := h.2.1

/-- Shift-invariance in distribution of a stationary random measure. -/
theorem IsStationaryRandomMeasure.identDistrib_shift {P : Measure Ω} {N : Ω → Measure G}
    (h : IsStationaryRandomMeasure P N) (x : G) :
    IdentDistrib (fun ω ↦ (N ω).shift x) N P P := h.2.2 x

/-- A Giry measure `Q` on `Measure (G × E)` is marked-stationary if it is invariant under
`Measure.markedShift x` for all `x : G`. -/
def IsStationaryMarkedMeasureLaw (Q : Measure (Measure (G × E))) : Prop :=
  ∀ x : G, Q.map (Measure.markedShift x) = Q

/-- Defining equation for `ProbabilityTheory.IsStationaryMarkedMeasureLaw`. -/
theorem isStationaryMarkedMeasureLaw_def (Q : Measure (Measure (G × E))) :
    IsStationaryMarkedMeasureLaw Q = ∀ x : G, Q.map (Measure.markedShift x) = Q := (rfl)

/-- Equivalence characterization for `ProbabilityTheory.IsStationaryMarkedMeasureLaw`. -/
@[simp, grind =]
theorem isStationaryMarkedMeasureLaw_iff {Q : Measure (Measure (G × E))} :
    IsStationaryMarkedMeasureLaw Q ↔ ∀ x : G, Q.map (Measure.markedShift x) = Q := Iff.rfl

/-- The zero marked Giry measure is vacuously marked-stationary. -/
theorem isStationaryMarkedMeasureLaw_zero :
    IsStationaryMarkedMeasureLaw (0 : Measure (Measure (G × E))) := fun _ ↦ Measure.map_zero _

/-- A marked random measure `M : Ω → Measure (G × E)` on `(Ω, P)` is stationary if `P` is a
probability measure, `M` is measurable, and `ω ↦ (M ω).markedShift x` is identically distributed to
`M` under `P` for every `x : G`. -/
def IsStationaryMarkedRandomMeasure (P : Measure Ω) (M : Ω → Measure (G × E)) : Prop :=
  IsProbabilityMeasure P ∧ Measurable M ∧
    ∀ x : G, IdentDistrib (fun ω ↦ (M ω).markedShift x) M P P

/-- Defining equation for `ProbabilityTheory.IsStationaryMarkedRandomMeasure`. -/
theorem isStationaryMarkedRandomMeasure_def (P : Measure Ω) (M : Ω → Measure (G × E)) :
    IsStationaryMarkedRandomMeasure P M = (IsProbabilityMeasure P ∧ Measurable M ∧
      ∀ x : G, IdentDistrib (fun ω ↦ (M ω).markedShift x) M P P) := (rfl)

/-- Equivalence characterization for `ProbabilityTheory.IsStationaryMarkedRandomMeasure`. -/
@[simp, grind =]
theorem isStationaryMarkedRandomMeasure_iff {P : Measure Ω} {M : Ω → Measure (G × E)} :
    IsStationaryMarkedRandomMeasure P M ↔ IsProbabilityMeasure P ∧ Measurable M ∧
      ∀ x : G, IdentDistrib (fun ω ↦ (M ω).markedShift x) M P P := Iff.rfl

/-- Sample-space probability property of a stationary marked random measure. -/
theorem IsStationaryMarkedRandomMeasure.isProbabilityMeasure
    {P : Measure Ω} {M : Ω → Measure (G × E)}
    (h : IsStationaryMarkedRandomMeasure P M) : IsProbabilityMeasure P := h.1

/-- Giry measurability of a stationary marked random measure. -/
@[fun_prop]
theorem IsStationaryMarkedRandomMeasure.measurable {P : Measure Ω} {M : Ω → Measure (G × E)}
    (h : IsStationaryMarkedRandomMeasure P M) : Measurable M := h.2.1

/-- Marked shift-invariance in distribution of a stationary marked random measure. -/
theorem IsStationaryMarkedRandomMeasure.identDistrib_markedShift
    {P : Measure Ω} {M : Ω → Measure (G × E)}
    (h : IsStationaryMarkedRandomMeasure P M) (x : G) :
    IdentDistrib (fun ω ↦ (M ω).markedShift x) M P P := h.2.2 x

end Sub

section AddGroupBridges

variable [AddGroup G] [MeasurableAdd G]

/-- Dirac mass at the zero measure on `G` is a stationary random-measure law. -/
theorem isStationaryMeasureLaw_dirac_zero :
    IsStationaryMeasureLaw (Measure.dirac (0 : Measure G)) := fun x ↦ by
  rw [Measure.map_dirac' (Measure.measurable_shift x), Measure.shift_zero_measure]

/-- Every stationary random measure induces a stationary Giry law `P.map N`. -/
theorem IsStationaryRandomMeasure.isStationaryMeasureLaw_map
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N) :
    IsStationaryMeasureLaw (P.map N) := fun x ↦
  (Measure.map_map (Measure.measurable_shift x) h.measurable).trans (h.identDistrib_shift x).map_eq

/-- Characterization of `IsStationaryRandomMeasure` via `IsStationaryMeasureLaw (P.map N)`. -/
theorem isStationaryRandomMeasure_iff_isStationaryMeasureLaw_map
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure G} (hN : Measurable N) :
    IsStationaryRandomMeasure P N ↔ IsStationaryMeasureLaw (P.map N) := by
  refine ⟨IsStationaryRandomMeasure.isStationaryMeasureLaw_map,
    fun h ↦ ⟨inferInstance, hN, fun x ↦
      ⟨((Measure.measurable_shift x).comp hN).aemeasurable, hN.aemeasurable, ?_⟩⟩⟩
  simpa only [Function.comp_def] using
    (Measure.map_map (Measure.measurable_shift x) hN).symm.trans (h x)

/-- Stationarity of `id` under a probability law `Q` coincides with `IsStationaryMeasureLaw Q`. -/
theorem isStationaryRandomMeasure_id_iff {Q : Measure (Measure G)} [IsProbabilityMeasure Q] :
    IsStationaryRandomMeasure Q id ↔ IsStationaryMeasureLaw Q := by
  simpa using isStationaryRandomMeasure_iff_isStationaryMeasureLaw_map (P := Q) measurable_id

/-- Transfer of `IsStationaryRandomMeasure` across equality in distribution. -/
theorem IdentDistrib.isStationaryRandomMeasure_iff
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {N : Ω → Measure G} {N' : Ω' → Measure G} (hN : Measurable N) (hN' : Measurable N')
    (hId : IdentDistrib N N' P P') :
    IsStationaryRandomMeasure P N ↔ IsStationaryRandomMeasure P' N' := by
  rw [isStationaryRandomMeasure_iff_isStationaryMeasureLaw_map hN,
    isStationaryRandomMeasure_iff_isStationaryMeasureLaw_map hN', hId.map_eq]

/-- Every stationary marked random measure induces a stationary marked Giry law `P.map M`. -/
theorem IsStationaryMarkedRandomMeasure.isStationaryMarkedMeasureLaw_map
    {P : Measure Ω} {M : Ω → Measure (G × E)} (h : IsStationaryMarkedRandomMeasure P M) :
    IsStationaryMarkedMeasureLaw (P.map M) := fun x ↦
  (Measure.map_map (Measure.measurable_markedShift x) h.measurable).trans
    (h.identDistrib_markedShift x).map_eq

/-- Characterization of `IsStationaryMarkedRandomMeasure` via
`IsStationaryMarkedMeasureLaw (P.map M)`. -/
theorem isStationaryMarkedRandomMeasure_iff_isStationaryMarkedMeasureLaw_map
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Measure (G × E)} (hM : Measurable M) :
    IsStationaryMarkedRandomMeasure P M ↔ IsStationaryMarkedMeasureLaw (P.map M) := by
  refine ⟨IsStationaryMarkedRandomMeasure.isStationaryMarkedMeasureLaw_map,
    fun h ↦ ⟨inferInstance, hM, fun x ↦
      ⟨((Measure.measurable_markedShift x).comp hM).aemeasurable, hM.aemeasurable, ?_⟩⟩⟩
  simpa only [Function.comp_def] using
    (Measure.map_map (Measure.measurable_markedShift x) hM).symm.trans (h x)

/-- Marked stationarity of `id` under `Q` coincides with `IsStationaryMarkedMeasureLaw Q`. -/
theorem isStationaryMarkedRandomMeasure_id_iff
    {Q : Measure (Measure (G × E))} [IsProbabilityMeasure Q] :
    IsStationaryMarkedRandomMeasure Q id ↔ IsStationaryMarkedMeasureLaw Q := by
  simpa using isStationaryMarkedRandomMeasure_iff_isStationaryMarkedMeasureLaw_map
    (P := Q) measurable_id

/-- Transfer of `IsStationaryMarkedRandomMeasure` across equality in distribution. -/
theorem IdentDistrib.isStationaryMarkedRandomMeasure_iff
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {M : Ω → Measure (G × E)} {M' : Ω' → Measure (G × E)} (hM : Measurable M) (hM' : Measurable M')
    (hId : IdentDistrib M M' P P') :
    IsStationaryMarkedRandomMeasure P M ↔ IsStationaryMarkedRandomMeasure P' M' := by
  rw [isStationaryMarkedRandomMeasure_iff_isStationaryMarkedMeasureLaw_map hM,
    isStationaryMarkedRandomMeasure_iff_isStationaryMarkedMeasureLaw_map hM', hId.map_eq]

/-- Ground-space projection of a stationary marked random measure is stationary. -/
theorem IsStationaryMarkedRandomMeasure.map_fst
    {P : Measure Ω} {M : Ω → Measure (G × E)} (h : IsStationaryMarkedRandomMeasure P M) :
    IsStationaryRandomMeasure P (fun ω ↦ (M ω).map Prod.fst) := by
  let := h.isProbabilityMeasure
  refine ⟨inferInstance, (Measure.measurable_map Prod.fst measurable_fst).comp h.measurable,
    fun x ↦ ?_⟩
  simpa only [Function.comp_def, Measure.map_fst_markedShift] using
    (h.identDistrib_markedShift x).comp (Measure.measurable_map Prod.fst measurable_fst)

end AddGroupBridges

end StationarityDefs

/-! ### Haar proportionality of stationary intensity measures -/

section IntensityHaar

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]

/-- **Right-translation invariance of stationary intensity measures.** For any stationary random
measure `N` on a measurable additive group `G`, its intensity measure `P.bind N` is
right-translation-invariant. -/
theorem IsStationaryRandomMeasure.isAddRightInvariant_bind
    [AddGroup G] [MeasurableAdd G] {P : Measure Ω} {N : Ω → Measure G}
    (h : IsStationaryRandomMeasure P N) : (P.bind N).IsAddRightInvariant := by
  refine ⟨fun g ↦ ?_⟩; ext A hA
  have hgm : Measurable fun y : G ↦ y + g := (MeasurableEquiv.addRight g).measurable
  rw [Measure.map_apply hgm hA, Measure.bind_apply (hgm hA) h.measurable.aemeasurable,
    Measure.bind_apply hA h.measurable.aemeasurable]
  have hpt (ω : Ω) : N ω ((fun y ↦ y + g) ⁻¹' A) = ((N ω).shift (-g)) A := by
    rw [Measure.shift_apply]; congr 1; ext y; simp [sub_neg_eq_add]
  simp_rw [hpt]
  exact ((h.identDistrib_shift (-g)).comp (Measure.measurable_coe hA)).lintegral_eq

/-- **Left-translation invariance of stationary intensity measures on abelian groups.** -/
theorem IsStationaryRandomMeasure.isAddLeftInvariant_bind
    [AddCommGroup G] [MeasurableAdd G] {P : Measure Ω} {N : Ω → Measure G}
    (h : IsStationaryRandomMeasure P N) : (P.bind N).IsAddLeftInvariant :=
  ⟨fun g ↦ by simpa only [add_comm g] using h.isAddRightInvariant_bind.map_add_right_eq_self g⟩

section HaarProportionality

variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- **Haar proportionality of stationary intensity measures** on locally compact second-countable
abelian groups. -/
theorem IsStationaryRandomMeasure.bind_eq_addHaarScalarFactor_smul
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N)
    (μG : Measure G) [μG.IsAddHaarMeasure] [IsFiniteMeasureOnCompacts (P.bind N)] :
    have := h.isAddLeftInvariant_bind
    P.bind N = Measure.addHaarScalarFactor (P.bind N) μG • μG := by
  let := h.isAddLeftInvariant_bind
  exact Measure.isAddLeftInvariant_eq_smul (P.bind N) μG

/-- **Window-independent intensity rate formula** `(P.bind N) B / μG B = addHaarScalarFactor`. -/
theorem IsStationaryRandomMeasure.bind_apply_div_eq_addHaarScalarFactor
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N)
    (μG : Measure G) [μG.IsAddHaarMeasure] [IsFiniteMeasureOnCompacts (P.bind N)]
    {B : Set G} (hB₀ : 0 < μG B) (hB_top : μG B ≠ ∞) :
    have := h.isAddLeftInvariant_bind
    (P.bind N) B / μG B = (Measure.addHaarScalarFactor (P.bind N) μG : ℝ≥0∞) := by
  let := h.isAddLeftInvariant_bind
  have hval : (P.bind N) B = (Measure.addHaarScalarFactor (P.bind N) μG : ℝ≥0∞) * μG B := by
    conv_lhs => rw [h.bind_eq_addHaarScalarFactor_smul μG]
    exact Measure.nnreal_smul_coe_apply _ _ _
  rw [hval, ENNReal.mul_div_cancel_right hB₀.ne' hB_top]

/-- For every set `B : Set G` with `0 < μG B` and `μG B ≠ ∞`, the intensity measure `P.bind N`
reconstructs as `((P.bind N) B / μG B) • μG`. -/
theorem IsStationaryRandomMeasure.bind_eq_div_smul
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N)
    (μG : Measure G) [μG.IsAddHaarMeasure] [IsFiniteMeasureOnCompacts (P.bind N)]
    {B : Set G} (hB₀ : 0 < μG B) (hB_top : μG B ≠ ∞) :
    P.bind N = ((P.bind N) B / μG B) • μG := by
  let := h.isAddLeftInvariant_bind
  rw [h.bind_apply_div_eq_addHaarScalarFactor μG hB₀ hB_top]
  exact h.bind_eq_addHaarScalarFactor_smul μG

end HaarProportionality

end IntensityHaar

end ProbabilityTheory

/-! ### Poisson stationarity and stationarity witnesses -/

namespace TauCeti.Probability

section PoissonStationarity

variable {Ω G E : Type*} [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [MeasurableSpace E] {P : Measure Ω}

/-- **Stationarity of translation-invariant Poisson random measures.** Any Poisson random measure
with a right-translation-invariant intensity `Λ` on a measurable additive group `G` is stationary
(without requiring sigma-finiteness of `Λ`). -/
theorem IsPoissonRandomMeasure.isStationaryRandomMeasure {N : Ω → Measure G} {Λ : Measure G}
    [Λ.IsAddRightInvariant] (h : IsPoissonRandomMeasure P N Λ) :
    IsStationaryRandomMeasure P N := by
  refine ⟨h.isProbabilityMeasure, h.measurable, fun x ↦ ?_⟩
  have hmx : Measurable fun y : G ↦ y - x := (MeasurableEquiv.subRight x).measurable
  have hshift : IsPoissonRandomMeasure P (fun ω ↦ (N ω).shift x) Λ := by
    simpa only [← Measure.shift_def, Measure.shift_eq_self_of_isAddRightInvariant] using h.map hmx
  exact hshift.identDistrib h

/-- Scalar multiples `c • μ` of a right-translation-invariant base measure `μ` yield stationary
Poisson random measures. -/
theorem IsPoissonRandomMeasure.isStationaryRandomMeasure_smul {N : Ω → Measure G} {μ : Measure G}
    [μ.IsAddRightInvariant] {c : ℝ≥0∞} (h : IsPoissonRandomMeasure P N (c • μ)) :
    IsStationaryRandomMeasure P N := h.isStationaryRandomMeasure

/-- For any sigma-finite right-translation-invariant measure `Λ` on `G`, the canonical Poisson law
`Λ.poissonLaw` is stationary. -/
theorem isStationaryMeasureLaw_poissonLaw (Λ : Measure G) [SigmaFinite Λ] [Λ.IsAddRightInvariant] :
    IsStationaryMeasureLaw Λ.poissonLaw :=
  (isStationaryRandomMeasure_id_iff (Q := Λ.poissonLaw)).mp
    (isPoissonRandomMeasure_poissonLaw Λ).isStationaryRandomMeasure

/-- **Stationarity of product-marked Poisson random measures.** If `Λ` is
right-translation-invariant on `G` and `ν` is s-finite on `E`, then any Poisson random measure on
`G × E` with intensity `Λ.prod ν` is marked-stationary. -/
theorem IsPoissonRandomMeasure.isStationaryMarkedRandomMeasure_prod
    {M : Ω → Measure (G × E)} {Λ : Measure G} {ν : Measure E}
    [Λ.IsAddRightInvariant] [SFinite ν] (h : IsPoissonRandomMeasure P M (Λ.prod ν)) :
    IsStationaryMarkedRandomMeasure P M := by
  refine ⟨h.isProbabilityMeasure, h.measurable, fun x ↦ ?_⟩
  have hm : Measurable fun p : G × E ↦ (p.1 - x, p.2) :=
    ((MeasurableEquiv.subRight x).measurable.comp measurable_fst).prodMk measurable_snd
  have hshift : IsPoissonRandomMeasure P (fun ω ↦ (M ω).markedShift x) (Λ.prod ν) := by
    simpa only [← Measure.markedShift_def, Measure.markedShift_prod,
      Measure.shift_eq_self_of_isAddRightInvariant] using h.map hm
  exact hshift.identDistrib h

/-- Scalar-multiple product specialization `(c • μ).prod ν` for marked Poisson stationarity. -/
theorem IsPoissonRandomMeasure.isStationaryMarkedRandomMeasure_smul_prod
    {M : Ω → Measure (G × E)} {μ : Measure G} {ν : Measure E}
    [μ.IsAddRightInvariant] [SFinite ν] {c : ℝ≥0∞}
    (h : IsPoissonRandomMeasure P M ((c • μ).prod ν)) :
    IsStationaryMarkedRandomMeasure P M := h.isStationaryMarkedRandomMeasure_prod

/-- For any sigma-finite right-translation-invariant `Λ` on `G` and sigma-finite `ν` on `E`, the
canonical marked Poisson law `(Λ.prod ν).poissonLaw` is marked-stationary. -/
theorem isStationaryMarkedMeasureLaw_poissonLaw_prod (Λ : Measure G) (ν : Measure E)
    [SigmaFinite Λ] [Λ.IsAddRightInvariant] [SigmaFinite ν] :
    IsStationaryMarkedMeasureLaw (Λ.prod ν).poissonLaw := by
  simpa using (isPoissonRandomMeasure_poissonLaw (Λ.prod ν))
    |>.isStationaryMarkedRandomMeasure_prod.isStationaryMarkedMeasureLaw_map

end PoissonStationarity

section Witnesses

/-- Positive witness on `ℝ`: the standard homogeneous Poisson law `(volume : Measure ℝ).poissonLaw`
is a stationary probability measure on `Measure ℝ` with unit mean mass on `Icc 0 1`. -/
theorem exists_isStationaryMeasureLaw_pos_real :
    ∃ Q : Measure (Measure ℝ),
      IsProbabilityMeasure Q ∧ IsStationaryMeasureLaw Q ∧ Q.join (Icc (0 : ℝ) 1) = 1 := by
  refine ⟨(volume : Measure ℝ).poissonLaw, inferInstance,
    isStationaryMeasureLaw_poissonLaw (volume : Measure ℝ), ?_⟩
  rw [Measure.join_poissonLaw, Real.volume_Icc]; simp

/-- Negative witness on `ℝ`: the deterministic single-atom law `Measure.dirac (Measure.dirac 0)` on
`Measure ℝ` is a probability measure that is not stationary. -/
theorem not_isStationaryMeasureLaw_dirac_dirac_real :
    ¬ IsStationaryMeasureLaw (Measure.dirac (Measure.dirac (0 : ℝ))) := by
  intro hstat; have h1 := hstat 1
  rw [Measure.map_dirac' (Measure.measurable_shift 1), Measure.shift_dirac, zero_sub] at h1
  have hset : MeasurableSet {μ : Measure ℝ | μ {(0 : ℝ)} = 1} :=
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton 0)) measurable_const
  have heval := congrArg (fun Q : Measure (Measure ℝ) ↦ Q {μ | μ {(0 : ℝ)} = 1}) h1
  simp [Measure.dirac_apply' _ hset, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    at heval

/-- Negative witness on `ℝ`: `id` under `Measure.dirac (Measure.dirac 0)` is not stationary. -/
theorem not_isStationaryRandomMeasure_dirac_dirac_real :
    ¬ IsStationaryRandomMeasure (Measure.dirac (Measure.dirac (0 : ℝ))) id :=
  isStationaryRandomMeasure_id_iff.not.mpr not_isStationaryMeasureLaw_dirac_dirac_real

/-- Positive and negative marked stationarity witnesses on `ℝ × ℝ`. -/
theorem exists_and_not_isStationaryMarkedMeasureLaw_real :
    (∃ Q : Measure (Measure (ℝ × ℝ)), IsProbabilityMeasure Q ∧ IsStationaryMarkedMeasureLaw Q ∧
      Q.join (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1) ∧
    ¬ IsStationaryMarkedMeasureLaw (Measure.dirac (Measure.dirac ((0 : ℝ), (0 : ℝ)))) := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
  refine ⟨⟨((volume : Measure ℝ).prod ν).poissonLaw, inferInstance,
    isStationaryMarkedMeasureLaw_poissonLaw_prod (volume : Measure ℝ) ν, ?_⟩, fun hstat ↦ ?_⟩
  · rw [Measure.join_poissonLaw, Measure.prod_prod, Real.volume_Icc,
      Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]; simp
  · have h1 := hstat 1
    rw [Measure.map_dirac' (Measure.measurable_markedShift 1), Measure.markedShift_dirac,
      zero_sub] at h1
    have hpt : MeasurableSet ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := measurableSet_singleton _
    have hset : MeasurableSet {μ : Measure (ℝ × ℝ) | μ {(0, 0)} = 1} :=
      measurableSet_eq_fun (Measure.measurable_coe hpt) measurable_const
    have heval := congrArg (fun Q : Measure (Measure (ℝ × ℝ)) ↦ Q {μ | μ {(0, 0)} = 1}) h1
    simp [Measure.dirac_apply' _ hset, Measure.dirac_apply' _ hpt] at heval

/-- Negative witness on `ℝ × ℝ`: `id` under `Measure.dirac (Measure.dirac (0, 0))` is not
marked-stationary. -/
theorem not_isStationaryMarkedRandomMeasure_dirac_dirac_real :
    ¬ IsStationaryMarkedRandomMeasure (Measure.dirac (Measure.dirac ((0 : ℝ), (0 : ℝ)))) id :=
  isStationaryMarkedRandomMeasure_id_iff.not.mpr exists_and_not_isStationaryMarkedMeasureLaw_real.2

end Witnesses

end TauCeti.Probability
