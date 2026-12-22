module

public import PaperLib.Analysis.IntegralEquation.ProductIntegral.Volterra
public import PaperLib.Statistics.Survival.KaplanMeier.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Measures, Stieltjes Volterra Equations, and Gill's Product Identity

Finite-sample strict right-tail at-risk process $Y(t+)$, censoring jump count $\Delta C(u)$,
modified at-risk process $Y^\dagger(u)$, censoring Kaplan–Meier product-limit estimator
$\widehat{K}(t)$, and discrete counting measures $N$ and $C$, together with their structural
identities, regularity, Stieltjes product-integral representations, non-anticipating and
anticipating Volterra integral equations with uniqueness, and Gill's exact finite-sample product
identity $Y(t+) / n = \widehat{S}(t) \widehat{K}(t)$.

## Main declarations

- `ProbabilityTheory.atRiskPlusCount`, `ProbabilityTheory.censorCountAt`,
  `ProbabilityTheory.cumCensorCount`, `ProbabilityTheory.censorTimeFinset`,
  `ProbabilityTheory.censorAtRiskCount`, `ProbabilityTheory.censorKaplanMeier`,
  `ProbabilityTheory.eventMeasure`, `ProbabilityTheory.censorMeasure`: strict right-tail at-risk
  count, censoring multiplicities and jump times, modified at-risk count $Y^\dagger$, censoring
  Kaplan–Meier estimator $\widehat{K}$, and finite counting measures $N$ and $C$.
- `ProbabilityTheory.atRiskCount_eq_add_eventCountAt_censorCountAt`,
  `ProbabilityTheory.censorAtRiskCount_eq_sub_eventCountAt`,
  `ProbabilityTheory.censorAtRiskCount_eq_add_censorCountAt`,
  `ProbabilityTheory.eventMeasure_real_singleton`,
  `ProbabilityTheory.censorMeasure_real_singleton`,
  `ProbabilityTheory.eventMeasure_sdiff_eventTimeFinset`,
  `ProbabilityTheory.censorMeasure_sdiff_censorTimeFinset`: finite-sample at-risk
  decompositions and point-mass support properties for $N$ and $C$.
- `ProbabilityTheory.antitone_censorKaplanMeier`,
  `ProbabilityTheory.rightContinuous_censorKaplanMeier`,
  `ProbabilityTheory.leftLim_censorKaplanMeier`,
  `ProbabilityTheory.censorKaplanMeier_eq_leftLim_mul`,
  `ProbabilityTheory.censorKaplanMeier_pos_iff`,
  `ProbabilityTheory.censorKaplanMeier_pos_of_atRiskPlusCount_pos`,
  `ProbabilityTheory.censorKaplanMeier_pos_of_censorCountAt_sup'_eq_zero`,
  `ProbabilityTheory.censorKaplanMeier_eq_zero_of_censorCountAt_sup'_pos`,
  `ProbabilityTheory.censorKaplanMeier_eq_kaplanMeier_not`: regularity, positivity, boundary,
  and untied-jump criteria for $\widehat{K}$.
- `ProbabilityTheory.kaplanMeier_eq_productIntegral`,
  `ProbabilityTheory.kaplanMeier_eq_one_sub_integral`,
  `ProbabilityTheory.eq_kaplanMeier_of_eq_one_sub_integral_leftLim`,
  `ProbabilityTheory.censorKaplanMeier_eq_productIntegral`,
  `ProbabilityTheory.censorKaplanMeier_eq_inv_productIntegral`,
  `ProbabilityTheory.leftLim_censorKaplanMeier_eq_inv_prod`,
  `ProbabilityTheory.inv_leftLim_censorKaplanMeier_eq_prod`,
  `ProbabilityTheory.censorKaplanMeier_eq_one_sub_integral`,
  `ProbabilityTheory.eq_censorKaplanMeier_of_eq_one_sub_integral`,
  `ProbabilityTheory.censorKaplanMeier_eq_one_sub_integral_leftLim`: Stieltjes product-integral
  representations and Volterra characterizations (existence and uniqueness) for $\widehat{S}$ and
  $\widehat{K}$.
- `ProbabilityTheory.atRiskPlusCount_div_card_eq_kaplanMeier_mul_censorKaplanMeier`,
  `ProbabilityTheory.atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier`,
  `ProbabilityTheory.censorKaplanMeier_eq_atRiskPlusCount_div_kaplanMeier`: Gill's exact
  finite-sample product identity and its predictable left-limit form.

## References

* Robert L. Strawderman, Benjamin R. Baer, *On the Role of Volterra Integral Equations in
  Self-Consistent, Product-Limit, Inverse Probability of Censoring Weighted, and
  Redistribution-to-the-Right Estimators for the Survival Function*, arXiv:2301.09020 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory PaperLib.MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Counting processes, modified at-risk process, censoring KM, and counting measures -/

section CensorCountingMeasures

/-- Strict right-tail at-risk count $Y(t+) = |\{i \in \iota : t < X_i\}|$. -/
noncomputable def atRiskPlusCount {ι : Type*} [Fintype ι] (X : ι → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ t < X i).card

/-- Definitional expansion of `atRiskPlusCount`. -/
theorem atRiskPlusCount_def {ι : Type*} [Fintype ι] (X : ι → ℝ) (t : ℝ) :
    atRiskPlusCount X t = (Finset.univ.filter fun i ↦ t < X i).card := by rfl

/-- On an empty index type, `atRiskPlusCount` vanishes. -/
@[simp, grind =]
theorem atRiskPlusCount_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (t : ℝ) : atRiskPlusCount X t = 0 := by
  simp [atRiskPlusCount_def]

/-- Reindexing invariance of `atRiskPlusCount` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem atRiskPlusCount_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (t : ℝ) :
    atRiskPlusCount (X ∘ e) t = atRiskPlusCount X t := by
  rw [atRiskPlusCount_def, atRiskPlusCount_def]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- The strict right-tail at-risk count `t ↦ atRiskPlusCount X t` is antitone on `ℝ`. -/
theorem antitone_atRiskPlusCount {ι : Type*} [Fintype ι] (X : ι → ℝ) :
    Antitone (atRiskPlusCount X) := by
  intro t₁ t₂ ht
  rw [atRiskPlusCount_def, atRiskPlusCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ht.trans_lt hi

/-- Pointwise censoring multiplicity
$\Delta C(u) = |\{i \in \iota : X_i = u \wedge D_i = \mathrm{false}\}|$. -/
noncomputable def censorCountAt {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) : ℕ :=
  eventCountAt X (fun i ↦ !D i) u

/-- Definitional expansion of `censorCountAt`. -/
theorem censorCountAt_def {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorCountAt X D u = eventCountAt X (fun i ↦ !D i) u := by rfl

/-- On an empty index type, `censorCountAt` vanishes. -/
@[simp, grind =]
theorem censorCountAt_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) : censorCountAt X D u = 0 := by
  simp [censorCountAt_def]

/-- Under complete observation (`D = fun _ ↦ true`), `censorCountAt` vanishes. -/
@[simp, grind =]
theorem censorCountAt_true {ι : Type*} [Fintype ι] (X : ι → ℝ) (u : ℝ) :
    censorCountAt X (fun _ ↦ true) u = 0 := by
  simp [censorCountAt_def]

/-- Under all-censored observations (`D = fun _ ↦ false`), `censorCountAt` counts observations
equal to `u`. -/
theorem censorCountAt_false {ι : Type*} [Fintype ι] (X : ι → ℝ) (u : ℝ) :
    censorCountAt X (fun _ ↦ false) u = (Finset.univ.filter fun i ↦ X i = u).card := by
  simpa [censorCountAt_def] using eventCountAt_true X u

/-- Reindexing invariance of `censorCountAt` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem censorCountAt_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorCountAt (X ∘ e) (D ∘ e) u = censorCountAt X D u := by
  rw [censorCountAt_def, censorCountAt_def]
  exact eventCountAt_comp_equiv e X (fun i ↦ !D i) u

/-- Cumulative censoring count
$C(x) = |\{i \in \iota : X_i \le x \wedge D_i = \mathrm{false}\}|$. -/
noncomputable def cumCensorCount {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (x : ℝ) : ℕ :=
  cumEventCount X (fun i ↦ !D i) x

/-- Definitional expansion of `cumCensorCount`. -/
theorem cumCensorCount_def {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (x : ℝ) :
    cumCensorCount X D x = cumEventCount X (fun i ↦ !D i) x := by rfl

/-- On an empty index type, `cumCensorCount` vanishes. -/
@[simp, grind =]
theorem cumCensorCount_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (D : ι → Bool) (x : ℝ) : cumCensorCount X D x = 0 := by
  simp [cumCensorCount_def]

/-- Under complete observation (`D = fun _ ↦ true`), `cumCensorCount` vanishes. -/
@[simp, grind =]
theorem cumCensorCount_true {ι : Type*} [Fintype ι] (X : ι → ℝ) (x : ℝ) :
    cumCensorCount X (fun _ ↦ true) x = 0 := by
  simp [cumCensorCount_def]

/-- Under all-censored observations (`D = fun _ ↦ false`), `cumCensorCount` counts observations
at most `x`. -/
theorem cumCensorCount_false {ι : Type*} [Fintype ι] (X : ι → ℝ) (x : ℝ) :
    cumCensorCount X (fun _ ↦ false) x = (Finset.univ.filter fun i ↦ X i ≤ x).card := by
  simpa [cumCensorCount_def] using cumEventCount_true X x

/-- Reindexing invariance of `cumCensorCount` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem cumCensorCount_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (x : ℝ) :
    cumCensorCount (X ∘ e) (D ∘ e) x = cumCensorCount X D x := by
  rw [cumCensorCount_def, cumCensorCount_def]
  exact cumEventCount_comp_equiv e X (fun i ↦ !D i) x

/-- Distinct observed censoring-time finite set
$\{X_i : i \in \iota,\; D_i = \mathrm{false}\}$. -/
noncomputable def censorTimeFinset {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) : Finset ℝ :=
  eventTimeFinset X (fun i ↦ !D i)

/-- Definitional expansion of `censorTimeFinset`. -/
theorem censorTimeFinset_def {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) :
    censorTimeFinset X D = eventTimeFinset X (fun i ↦ !D i) := by rfl

/-- Membership characterization for `censorTimeFinset X D`. -/
@[simp, grind =]
theorem mem_censorTimeFinset_iff {ι : Type*} [Fintype ι]
    {X : ι → ℝ} {D : ι → Bool} {u : ℝ} :
    u ∈ censorTimeFinset X D ↔ ∃ i, D i = false ∧ X i = u := by
  simp [censorTimeFinset_def]

/-- On an empty index type, `censorTimeFinset` is empty. -/
@[simp, grind =]
theorem censorTimeFinset_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (D : ι → Bool) : censorTimeFinset X D = ∅ := by
  simp [censorTimeFinset_def]

/-- Under complete observation (`D = fun _ ↦ true`), `censorTimeFinset` is empty. -/
@[simp, grind =]
theorem censorTimeFinset_true {ι : Type*} [Fintype ι] (X : ι → ℝ) :
    censorTimeFinset X (fun _ ↦ true) = ∅ := by
  simp [censorTimeFinset_def]

/-- Under all-censored observations (`D = fun _ ↦ false`), `censorTimeFinset` is the full image of
`X`. -/
theorem censorTimeFinset_false {ι : Type*} [Fintype ι] (X : ι → ℝ) :
    censorTimeFinset X (fun _ ↦ false) = Finset.univ.image X := by
  simpa [censorTimeFinset_def] using eventTimeFinset_true X

/-- Reindexing invariance of `censorTimeFinset` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem censorTimeFinset_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) :
    censorTimeFinset (X ∘ e) (D ∘ e) = censorTimeFinset X D := by
  rw [censorTimeFinset_def, censorTimeFinset_def]
  exact eventTimeFinset_comp_equiv e X (fun i ↦ !D i)

/-- Modified at-risk count $Y^\dagger(u) = |\{i \in \iota : (D_i = \mathrm{false} \wedge u \le X_i)
\vee (D_i = \mathrm{true} \wedge u < X_i)\}|$, representing subjects remaining at risk for censoring
just after uncensored failures at `u` are removed. -/
noncomputable def censorAtRiskCount {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ (D i = false ∧ u ≤ X i) ∨ (D i = true ∧ u < X i)).card

/-- Definitional expansion of `censorAtRiskCount`. -/
theorem censorAtRiskCount_def {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorAtRiskCount X D u =
      (Finset.univ.filter fun i ↦
        (D i = false ∧ u ≤ X i) ∨ (D i = true ∧ u < X i)).card := by rfl

/-- On an empty index type, `censorAtRiskCount` vanishes. -/
@[simp, grind =]
theorem censorAtRiskCount_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) : censorAtRiskCount X D u = 0 := by
  simp [censorAtRiskCount_def]

/-- Reindexing invariance of `censorAtRiskCount` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem censorAtRiskCount_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorAtRiskCount (X ∘ e) (D ∘ e) u = censorAtRiskCount X D u := by
  rw [censorAtRiskCount_def, censorAtRiskCount_def]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- Censoring Kaplan–Meier product-limit estimator
$\widehat{K}(t) = \prod_{u \le t} (1 - \Delta C(u) / Y^\dagger(u))$ using the tie-adjusted at-risk
count $Y^\dagger(u)$ in which uncensored events precede censorings at tied times. -/
noncomputable def censorKaplanMeier {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : ℝ :=
  ∏ u ∈ (censorTimeFinset X D).filter (· ≤ t),
    (1 - (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ))

/-- Definitional expansion of `censorKaplanMeier`. -/
theorem censorKaplanMeier_def {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    censorKaplanMeier X D t =
      ∏ u ∈ (censorTimeFinset X D).filter (· ≤ t),
        (1 - (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ)) := by rfl

/-- On an empty index type, `censorKaplanMeier` evaluates to `1`. -/
@[simp, grind =]
theorem censorKaplanMeier_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) : censorKaplanMeier X D t = 1 := by
  simp [censorKaplanMeier_def]

/-- Under complete observation (`D = fun _ ↦ true`), `censorKaplanMeier` evaluates to `1`. -/
@[simp, grind =]
theorem censorKaplanMeier_true {ι : Type*} [Fintype ι] (X : ι → ℝ) (t : ℝ) :
    censorKaplanMeier X (fun _ ↦ true) t = 1 := by
  simp [censorKaplanMeier_def]

/-- Reindexing invariance of `censorKaplanMeier` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem censorKaplanMeier_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    censorKaplanMeier (X ∘ e) (D ∘ e) t = censorKaplanMeier X D t := by
  simp [censorKaplanMeier_def]

/-- Finite discrete counting measure $N = \sum_{i : D_i = \mathrm{true}} \delta_{X_i}$ on `ℝ`. -/
noncomputable def eventMeasure {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) : Measure ℝ :=
  ∑ i : ι, if D i then Measure.dirac (X i) else 0

/-- Definitional expansion of `eventMeasure`. -/
theorem eventMeasure_def {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool) :
    eventMeasure X D = ∑ i : ι, if D i then Measure.dirac (X i) else 0 := by rfl

/-- `eventMeasure X D` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureEventMeasure {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) : IsFiniteMeasure (eventMeasure X D) := by
  refine ⟨?_⟩
  rw [eventMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ by split_ifs <;> simp

/-- On an empty index type, `eventMeasure` vanishes. -/
@[simp, grind =]
theorem eventMeasure_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (D : ι → Bool) : eventMeasure X D = 0 := by
  simp [eventMeasure_def]

/-- Under all-censored observations (`D = fun _ ↦ false`), `eventMeasure` vanishes. -/
@[simp, grind =]
theorem eventMeasure_false {ι : Type*} [Fintype ι] (X : ι → ℝ) :
    eventMeasure X (fun _ ↦ false) = 0 := by
  simp [eventMeasure_def]

/-- Reindexing invariance of `eventMeasure` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem eventMeasure_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) :
    eventMeasure (X ∘ e) (D ∘ e) = eventMeasure X D := by
  rw [eventMeasure_def, eventMeasure_def]
  exact Fintype.sum_equiv e _ _ fun i ↦ rfl

/-- Finite discrete censoring counting measure $C = \sum_{i : D_i = \mathrm{false}} \delta_{X_i}$
on `ℝ`. -/
noncomputable def censorMeasure {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) : Measure ℝ :=
  ∑ i : ι, if !D i then Measure.dirac (X i) else 0

/-- Definitional expansion of `censorMeasure`. -/
theorem censorMeasure_def {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool) :
    censorMeasure X D = ∑ i : ι, if !D i then Measure.dirac (X i) else 0 := by rfl

/-- `censorMeasure X D` coincides with `eventMeasure X (fun i ↦ !D i)`. -/
theorem censorMeasure_eq_eventMeasure {ι : Type*} [Fintype ι] (X : ι → ℝ) (D : ι → Bool) :
    censorMeasure X D = eventMeasure X (fun i ↦ !D i) := by rfl

/-- `censorMeasure X D` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureCensorMeasure {ι : Type*} [Fintype ι]
    (X : ι → ℝ) (D : ι → Bool) : IsFiniteMeasure (censorMeasure X D) :=
  instIsFiniteMeasureEventMeasure X (fun i ↦ !D i)

/-- On an empty index type, `censorMeasure` vanishes. -/
@[simp, grind =]
theorem censorMeasure_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (X : ι → ℝ) (D : ι → Bool) : censorMeasure X D = 0 := by
  simp [censorMeasure_def]

/-- Under complete observation (`D = fun _ ↦ true`), `censorMeasure` vanishes. -/
@[simp, grind =]
theorem censorMeasure_true {ι : Type*} [Fintype ι] (X : ι → ℝ) :
    censorMeasure X (fun _ ↦ true) = 0 := by
  simp [censorMeasure_def]

/-- Reindexing invariance of `censorMeasure` under an equivalence `e : ι' ≃ ι`. -/
@[simp]
theorem censorMeasure_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (X : ι → ℝ) (D : ι → Bool) :
    censorMeasure (X ∘ e) (D ∘ e) = censorMeasure X D :=
  eventMeasure_comp_equiv e X (fun i ↦ !D i)

end CensorCountingMeasures

/-! ### Structural at-risk decompositions, measure atoms, and regularity of `censorKaplanMeier` -/

section StructuralAndRegularity

variable {ι : Type*} [Fintype ι]

/-- Decomposition of the modified at-risk count $Y^\dagger(u) = Y(u+) + \Delta C(u)$. -/
theorem censorAtRiskCount_eq_add_censorCountAt (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorAtRiskCount X D u = atRiskPlusCount X u + censorCountAt X D u := by
  classical
  rw [censorAtRiskCount_def, atRiskPlusCount_def, censorCountAt_def, eventCountAt_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Bool.not_eq_true']
    constructor
    · rintro (⟨hD, hle⟩ | ⟨hD, hlt⟩)
      · rcases hle.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq.symm, hD⟩
      · exact Or.inl hlt
    · rintro (hlt | ⟨heq, hD⟩)
      · cases hD : D i
        · exact Or.inl ⟨rfl, hlt.le⟩
        · exact Or.inr ⟨rfl, hlt⟩
      · exact Or.inl ⟨hD, heq.ge⟩
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hi₁.ne' hi₂.1

private lemma atRiskCount_eq_censorAtRiskCount_add_eventCountAt
    (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    atRiskCount X u = censorAtRiskCount X D u + eventCountAt X D u := by
  classical
  rw [atRiskCount_def, censorAtRiskCount_def, eventCountAt_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hle
      cases hD : D i
      · exact Or.inl (Or.inl ⟨rfl, hle⟩)
      · rcases hle.lt_or_eq with hlt | heq
        · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
        · exact Or.inr ⟨heq.symm, rfl⟩
    · rintro ((⟨_, hle⟩ | ⟨_, hlt⟩) | ⟨heq, _⟩)
      · exact hle
      · exact hlt.le
      · exact heq.ge
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases hi₁ with ⟨hD, _⟩ | ⟨_, hlt⟩
    · rw [hi₂.2] at hD
      cases hD
    · exact hlt.ne' hi₂.1

/-- Decomposition of the standard at-risk count $Y(u) = Y(u+) + \Delta N(u) + \Delta C(u)$. -/
theorem atRiskCount_eq_add_eventCountAt_censorCountAt (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    atRiskCount X u = atRiskPlusCount X u + eventCountAt X D u + censorCountAt X D u := by
  have h1 := atRiskCount_eq_censorAtRiskCount_add_eventCountAt X D u
  have h2 := censorAtRiskCount_eq_add_censorCountAt X D u
  omega

/-- Modified at-risk identity $Y^\dagger(u) = Y(u) - \Delta N(u)$ in `ℕ`. -/
theorem censorAtRiskCount_eq_sub_eventCountAt (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorAtRiskCount X D u = atRiskCount X u - eventCountAt X D u := by
  have h := atRiskCount_eq_censorAtRiskCount_add_eventCountAt X D u
  omega

/-- Modified at-risk identity $(Y^\dagger(u) : \mathbb{R}) = (Y(u) : \mathbb{R}) -
(\Delta N(u) : \mathbb{R})$ in `ℝ`. -/
theorem censorAtRiskCount_cast_eq_sub_eventCountAt (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    (censorAtRiskCount X D u : ℝ) = (atRiskCount X u : ℝ) - (eventCountAt X D u : ℝ) := by
  have h : (atRiskCount X u : ℝ) = (censorAtRiskCount X D u : ℝ) + (eventCountAt X D u : ℝ) := by
    exact_mod_cast atRiskCount_eq_censorAtRiskCount_add_eventCountAt X D u
  linarith

/-- At every time `u`, the censoring count is bounded by the modified at-risk count. -/
theorem censorCountAt_le_censorAtRiskCount (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorCountAt X D u ≤ censorAtRiskCount X D u := by
  have h := censorAtRiskCount_eq_add_censorCountAt X D u
  omega

/-- Every observed censoring time `u ∈ censorTimeFinset X D` satisfies `1 ≤ censorCountAt X D u`. -/
theorem one_le_censorCountAt_of_mem_censorTimeFinset {X : ι → ℝ} {D : ι → Bool} {u : ℝ}
    (hu : u ∈ censorTimeFinset X D) : 1 ≤ censorCountAt X D u := by
  rw [censorTimeFinset_def] at hu
  rw [censorCountAt_def]
  exact one_le_eventCountAt_of_mem_eventTimeFinset hu

/-- Every observed censoring time `u ∈ censorTimeFinset X D` satisfies
`0 < censorAtRiskCount X D u`. -/
theorem censorAtRiskCount_pos_of_mem_censorTimeFinset {X : ι → ℝ} {D : ι → Bool} {u : ℝ}
    (hu : u ∈ censorTimeFinset X D) : 0 < censorAtRiskCount X D u := by
  have h1 := one_le_censorCountAt_of_mem_censorTimeFinset hu
  have h2 := censorCountAt_le_censorAtRiskCount X D u
  omega

/-- Outside `censorTimeFinset X D`, `censorCountAt X D u` vanishes. -/
theorem censorCountAt_eq_zero_of_notMem_censorTimeFinset {X : ι → ℝ} {D : ι → Bool} {u : ℝ}
    (hu : u ∉ censorTimeFinset X D) : censorCountAt X D u = 0 := by
  rw [censorTimeFinset_def] at hu
  rw [censorCountAt_def]
  exact eventCountAt_eq_zero_of_notMem_eventTimeFinset hu

/-- At every time `u`, `censorAtRiskCount X D u ≤ atRiskCount X u`. -/
theorem censorAtRiskCount_le_atRiskCount (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    censorAtRiskCount X D u ≤ atRiskCount X u := by
  have h := atRiskCount_eq_censorAtRiskCount_add_eventCountAt X D u
  omega

/-- At every time `u`, `atRiskPlusCount X u ≤ censorAtRiskCount X D u`. -/
theorem atRiskPlusCount_le_censorAtRiskCount (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    atRiskPlusCount X u ≤ censorAtRiskCount X D u := by
  have h := censorAtRiskCount_eq_add_censorCountAt X D u
  omega

/-- Singleton mass of `eventMeasure X D` equals `(eventCountAt X D u : ℝ)`. -/
theorem eventMeasure_real_singleton (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    (eventMeasure X D).real {u} = (eventCountAt X D u : ℝ) := by
  classical
  rw [measureReal_def, eventMeasure_def, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_singleton u), tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ ne_of_lt (by split_ifs <;> [exact measure_lt_top _ _; simp])),
    eventCountAt_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hD : D i = true
  · by_cases hX : X i = u
    · simp [hD, hX]
    · simp [hD, hX]
  · simp [hD]

/-- Singleton mass of `censorMeasure X D` equals `(censorCountAt X D u : ℝ)`. -/
theorem censorMeasure_real_singleton (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    (censorMeasure X D).real {u} = (censorCountAt X D u : ℝ) :=
  eventMeasure_real_singleton X (fun i ↦ !D i) u

/-- `eventMeasure X D` is concentrated on `eventTimeFinset X D`. -/
theorem eventMeasure_sdiff_eventTimeFinset (X : ι → ℝ) (D : ι → Bool) :
    eventMeasure X D (Set.univ \ (eventTimeFinset X D : Set ℝ)) = 0 := by
  have hmeas : MeasurableSet (Set.univ \ (eventTimeFinset X D : Set ℝ)) :=
    MeasurableSet.univ.diff (Finset.finite_toSet (eventTimeFinset X D)).measurableSet
  rw [eventMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hmeas, tsum_fintype,
    Finset.sum_eq_zero]
  intro i _
  split_ifs with hD
  · have hmem : X i ∈ eventTimeFinset X D := mem_eventTimeFinset_iff.mpr ⟨i, hD, rfl⟩
    rw [Measure.dirac_apply' _ hmeas]
    simp [hmem]
  · simp

/-- `censorMeasure X D` is concentrated on `censorTimeFinset X D`. -/
theorem censorMeasure_sdiff_censorTimeFinset (X : ι → ℝ) (D : ι → Bool) :
    censorMeasure X D (Set.univ \ (censorTimeFinset X D : Set ℝ)) = 0 :=
  eventMeasure_sdiff_eventTimeFinset X (fun i ↦ !D i)

private lemma eventMeasure_Ioc_sdiff_eventTimeFinset (X : ι → ℝ) (D : ι → Bool) (a b : ℝ) :
    eventMeasure X D (Set.Ioc a b \ (eventTimeFinset X D : Set ℝ)) = 0 :=
  measure_mono_null (sdiff_subset_sdiff_left (Set.subset_univ _))
    (eventMeasure_sdiff_eventTimeFinset X D)

private lemma censorMeasure_Ioc_sdiff_censorTimeFinset (X : ι → ℝ) (D : ι → Bool) (a b : ℝ) :
    censorMeasure X D (Set.Ioc a b \ (censorTimeFinset X D : Set ℝ)) = 0 :=
  measure_mono_null (sdiff_subset_sdiff_left (Set.subset_univ _))
    (censorMeasure_sdiff_censorTimeFinset X D)

private lemma censorCountAt_div_censorAtRiskCount_nonneg (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    0 ≤ (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ) := by
  positivity

private lemma censorCountAt_div_censorAtRiskCount_le_one (X : ι → ℝ) (D : ι → Bool) (u : ℝ) :
    (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (censorAtRiskCount X D u) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (censorCountAt_le_censorAtRiskCount X D u)

private lemma filter_le_eq_union_filter_Ioc (F : Finset ℝ) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    F.filter (· ≤ x₂) = F.filter (· ≤ x₁) ∪ F.filter (fun u ↦ x₁ < u ∧ u ≤ x₂) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨hu, hu₂⟩ ↦ ?_, ?_⟩
  · rcases le_or_gt u x₁ with hu₁ | hgt
    · exact Or.inl ⟨hu, hu₁⟩
    · exact Or.inr ⟨hu, hgt, hu₂⟩
  · rintro (⟨hu, hu₁⟩ | ⟨hu, _, hu₂⟩)
    · exact ⟨hu, hu₁.trans h⟩
    · exact ⟨hu, hu₂⟩

private lemma disjoint_filter_le_filter_Ioc (F : Finset ℝ) (x₁ x₂ : ℝ) :
    Disjoint (F.filter (· ≤ x₁)) (F.filter fun u ↦ x₁ < u ∧ u ≤ x₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  exact (Finset.mem_filter.mp hu₂).2.1.not_ge (Finset.mem_filter.mp hu₁).2

private lemma filter_le_eq_of_mem (F : Finset ℝ) {x : ℝ} (hx : x ∈ F) :
    F.filter (· ≤ x) = insert x (F.filter (· < x)) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hu, hle⟩ ↦ hle.eq_or_lt.imp id fun hlt ↦ ⟨hu, hlt⟩,
    by rintro (rfl | ⟨hu, hlt⟩) <;> [exact ⟨hx, le_rfl⟩; exact ⟨hu, hlt.le⟩]⟩

private lemma filter_le_eq_of_notMem (F : Finset ℝ) {x : ℝ} (hx : x ∉ F) :
    F.filter (· ≤ x) = F.filter (· < x) := by
  ext u
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, hle.lt_of_ne ?_⟩, fun ⟨hu, hlt⟩ ↦ ⟨hu, hlt.le⟩⟩
  rintro rfl
  exact hx hu

private lemma eventually_nhdsGE_filter_le_eq (F : Finset ℝ) (x : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[≥] x, F.filter (· ≤ s) = F.filter (· ≤ x) := by
  let U := F.filter (x < ·)
  rcases U.eq_empty_or_nonempty with hU | hU
  · filter_upwards [self_mem_nhdsWithin] with s (hs : x ≤ s)
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, le_of_not_gt fun hgt ↦ ?_⟩,
      fun ⟨hu, hux⟩ ↦ ⟨hu, hux.trans hs⟩⟩
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, hgt⟩
    simp [hU] at huU
  · let m := U.min' hU
    have hm : x < m := (Finset.mem_filter.mp (U.min'_mem hU)).2
    filter_upwards [Ico_mem_nhdsGE hm] with s ⟨hs₁, hs₂⟩
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, le_of_not_gt fun hgt ↦ ?_⟩,
      fun ⟨hu, hux⟩ ↦ ⟨hu, hux.trans hs₁⟩⟩
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, hgt⟩
    exact hs₂.not_ge ((U.min'_le u huU).trans hus)

private lemma eventually_nhdsLT_filter_le_eq (F : Finset ℝ) (x : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[<] x, F.filter (· ≤ s) = F.filter (· < x) := by
  let L := F.filter (· < x)
  rcases L.eq_empty_or_nonempty with hL | hL
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < x)
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, hus.trans_lt hs⟩, fun ⟨hu, hux⟩ ↦ ?_⟩
    have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu, hux⟩
    simp [hL] at huL
  · let m := L.max' hL
    have hm : m < x := (Finset.mem_filter.mp (L.max'_mem hL)).2
    filter_upwards [Ioo_mem_nhdsLT hm] with s ⟨hs₁, hs₂⟩
    ext u
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, hus.trans_lt hs₂⟩, fun ⟨hu, hux⟩ ↦ ⟨hu, ?_⟩⟩
    have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu, hux⟩
    exact (L.le_max' u huL).trans hs₁.le

/-- The censoring Kaplan–Meier estimator is everywhere nonnegative. -/
theorem censorKaplanMeier_nonneg (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    0 ≤ censorKaplanMeier X D t := by
  rw [censorKaplanMeier_def]
  exact Finset.prod_nonneg fun u _ ↦
    sub_nonneg.mpr (censorCountAt_div_censorAtRiskCount_le_one X D u)

/-- The censoring Kaplan–Meier estimator is everywhere bounded above by `1`. -/
theorem censorKaplanMeier_le_one (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    censorKaplanMeier X D t ≤ 1 := by
  rw [censorKaplanMeier_def]
  exact Finset.prod_le_one₀
    (fun u _ ↦ sub_nonneg.mpr (censorCountAt_div_censorAtRiskCount_le_one X D u))
    (fun u _ ↦ sub_le_self 1 (censorCountAt_div_censorAtRiskCount_nonneg X D u))

/-- Multiplicative step factorization of `censorKaplanMeier` over `(t₁, t₂]` when `t₁ ≤ t₂`. -/
theorem censorKaplanMeier_eq_mul_prod_Ioc (X : ι → ℝ) (D : ι → Bool) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    censorKaplanMeier X D t₂ =
      censorKaplanMeier X D t₁ *
        ∏ u ∈ (censorTimeFinset X D).filter (fun u ↦ t₁ < u ∧ u ≤ t₂),
          (1 - (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ)) := by
  rw [censorKaplanMeier_def, censorKaplanMeier_def, filter_le_eq_union_filter_Ioc _ h,
    Finset.prod_union (disjoint_filter_le_filter_Ioc _ t₁ t₂)]

/-- The censoring Kaplan–Meier estimator `t ↦ censorKaplanMeier X D t` is antitone on `ℝ`. -/
theorem antitone_censorKaplanMeier (X : ι → ℝ) (D : ι → Bool) :
    Antitone (censorKaplanMeier X D) := by
  intro t₁ t₂ h
  rw [censorKaplanMeier_eq_mul_prod_Ioc X D h]
  refine mul_le_of_le_one_right (censorKaplanMeier_nonneg X D t₁) ?_
  exact Finset.prod_le_one₀
    (fun u _ ↦ sub_nonneg.mpr (censorCountAt_div_censorAtRiskCount_le_one X D u))
    (fun u _ ↦ sub_le_self 1 (censorCountAt_div_censorAtRiskCount_nonneg X D u))

/-- Right-continuity of `censorKaplanMeier X D` at every point `t : ℝ`. -/
theorem rightContinuous_censorKaplanMeier (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    ContinuousWithinAt (censorKaplanMeier X D) (Set.Ici t) t :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsGE_filter_le_eq (censorTimeFinset X D) t).mono fun s hs ↦ by
      rw [censorKaplanMeier_def, censorKaplanMeier_def, hs]

/-- Strictly predictable left limit of `censorKaplanMeier X D` along `𝓝[<] t`. -/
theorem tendsto_censorKaplanMeier_nhdsLT (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    Tendsto (censorKaplanMeier X D) (𝓝[<] t)
      (𝓝 (∏ u ∈ (censorTimeFinset X D).filter (· < t),
        (1 - (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ)))) :=
  tendsto_const_nhds.congr' <|
    (eventually_nhdsLT_filter_le_eq (censorTimeFinset X D) t).mono fun s hs ↦ by
      rw [censorKaplanMeier_def, hs]

/-- Left limit `leftLim (censorKaplanMeier X D) t` equals the strict-prefix censoring
product-limit survival. -/
theorem leftLim_censorKaplanMeier (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    leftLim (censorKaplanMeier X D) t =
      ∏ u ∈ (censorTimeFinset X D).filter (· < t),
        (1 - (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ)) :=
  leftLim_eq_of_tendsto (tendsto_censorKaplanMeier_nhdsLT X D t)

/-- Multiplicative jump relation `censorKaplanMeier X D t = leftLim (censorKaplanMeier X D) t *
(1 - ΔC(t) / Y†(t))` at every real threshold `t`. -/
theorem censorKaplanMeier_eq_leftLim_mul (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    censorKaplanMeier X D t =
      leftLim (censorKaplanMeier X D) t *
        (1 - (censorCountAt X D t : ℝ) / (censorAtRiskCount X D t : ℝ)) := by
  rw [censorKaplanMeier_def, leftLim_censorKaplanMeier]
  by_cases ht : t ∈ censorTimeFinset X D
  · have hnot : t ∉ (censorTimeFinset X D).filter (· < t) := by simp
    rw [filter_le_eq_of_mem _ ht, Finset.prod_insert hnot, mul_comm]
  · rw [filter_le_eq_of_notMem _ ht, censorCountAt_eq_zero_of_notMem_censorTimeFinset ht]
    simp

/-- Exact positivity criterion for `censorKaplanMeier`: `0 < censorKaplanMeier X D t` holds if and
only if every observed censoring time `u ≤ t` has
`censorCountAt X D u < censorAtRiskCount X D u`. -/
theorem censorKaplanMeier_pos_iff {X : ι → ℝ} {D : ι → Bool} {t : ℝ} :
    0 < censorKaplanMeier X D t ↔
      ∀ u ∈ censorTimeFinset X D, u ≤ t → censorCountAt X D u < censorAtRiskCount X D u := by
  constructor
  · intro hpos u hu hut
    have hmem : u ∈ (censorTimeFinset X D).filter (· ≤ t) := Finset.mem_filter.mpr ⟨hu, hut⟩
    by_contra hnot
    have heq : censorCountAt X D u = censorAtRiskCount X D u :=
      le_antisymm (censorCountAt_le_censorAtRiskCount X D u) (not_lt.mp hnot)
    have hYpos : (censorAtRiskCount X D u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (censorAtRiskCount_pos_of_mem_censorTimeFinset hu).ne'
    have hzero : censorKaplanMeier X D t = 0 := by
      rw [censorKaplanMeier_def]
      exact Finset.prod_eq_zero hmem (by rw [heq, div_self hYpos, sub_self])
    exact hpos.ne' hzero
  · intro hlt
    rw [censorKaplanMeier_def]
    refine Finset.prod_pos fun u hu ↦ ?_
    obtain ⟨huC, _⟩ := Finset.mem_filter.mp hu
    have hYpos : 0 < (censorAtRiskCount X D u : ℝ) :=
      Nat.cast_pos.mpr (censorAtRiskCount_pos_of_mem_censorTimeFinset huC)
    rw [sub_pos, div_lt_one hYpos]
    exact Nat.cast_lt.mpr (hlt u huC (Finset.mem_filter.mp hu).2)

/-- Positivity of `atRiskPlusCount X u` at all censoring times `u ≤ t` ensures
`0 < censorKaplanMeier X D t`. -/
theorem censorKaplanMeier_pos_of_atRiskPlusCount_pos {X : ι → ℝ} {D : ι → Bool} {t : ℝ}
    (hplus : ∀ u ∈ censorTimeFinset X D, u ≤ t → 0 < atRiskPlusCount X u) :
    0 < censorKaplanMeier X D t := by
  rw [censorKaplanMeier_pos_iff]
  intro u hu hut
  have hp := hplus u hu hut
  have heq := censorAtRiskCount_eq_add_censorCountAt X D u
  omega

/-- Positivity of `atRiskPlusCount X u` at all censoring times `u < t` ensures
`0 < leftLim (censorKaplanMeier X D) t`. -/
theorem leftLim_censorKaplanMeier_pos_of_atRiskPlusCount_pos {X : ι → ℝ} {D : ι → Bool} {t : ℝ}
    (hplus : ∀ u ∈ censorTimeFinset X D, u < t → 0 < atRiskPlusCount X u) :
    0 < leftLim (censorKaplanMeier X D) t := by
  rw [leftLim_censorKaplanMeier]
  refine Finset.prod_pos fun u hu ↦ ?_
  obtain ⟨huC, hut⟩ := Finset.mem_filter.mp hu
  have hp := hplus u huC hut
  have heq := censorAtRiskCount_eq_add_censorCountAt X D u
  have hlt : censorCountAt X D u < censorAtRiskCount X D u := by omega
  have hYpos : 0 < (censorAtRiskCount X D u : ℝ) :=
    Nat.cast_pos.mpr (censorAtRiskCount_pos_of_mem_censorTimeFinset huC)
  rw [sub_pos, div_lt_one hYpos]
  exact Nat.cast_lt.mpr hlt

/-- If no censoring occurs at the sample maximum `sup' X`, then `0 < censorKaplanMeier X D t` for
every `t : ℝ`. -/
theorem censorKaplanMeier_pos_of_censorCountAt_sup'_eq_zero [Nonempty ι]
    {X : ι → ℝ} {D : ι → Bool}
    (hsup : censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X) = 0) (t : ℝ) :
    0 < censorKaplanMeier X D t := by
  refine censorKaplanMeier_pos_of_atRiskPlusCount_pos fun u hu _ ↦ ?_
  obtain ⟨i, hiD, rfl⟩ := mem_censorTimeFinset_iff.mp hu
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hle : X i ≤ M := Finset.le_sup' X (Finset.mem_univ i)
  have hne : X i ≠ M := by
    rintro heq
    have h1 := one_le_censorCountAt_of_mem_censorTimeFinset hu
    rw [heq, hsup] at h1
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  have hlt : X i < X j := by
    have hltM : X i < Finset.univ.sup' Finset.univ_nonempty X := hle.lt_of_ne hne
    rwa [hj] at hltM
  rw [atRiskPlusCount_def]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩

/-- If censoring occurs at the sample maximum `sup' X`, then `censorKaplanMeier X D t = 0` for
every `t ≥ sup' X`. -/
theorem censorKaplanMeier_eq_zero_of_censorCountAt_sup'_pos [Nonempty ι]
    {X : ι → ℝ} {D : ι → Bool}
    (hsup : 0 < censorCountAt X D (Finset.univ.sup' Finset.univ_nonempty X))
    {t : ℝ} (ht : Finset.univ.sup' Finset.univ_nonempty X ≤ t) :
    censorKaplanMeier X D t = 0 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty X
  have hM : M ∈ censorTimeFinset X D := by
    rw [censorTimeFinset_def, mem_eventTimeFinset_iff_one_le_eventCountAt]
    rw [censorCountAt_def] at hsup
    exact hsup
  have hp0 : atRiskPlusCount X M = 0 := by
    rw [atRiskPlusCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hlt
    exact hlt.not_ge (Finset.le_sup' X (Finset.mem_univ i))
  have heq : censorCountAt X D M = censorAtRiskCount X D M := by
    rw [censorAtRiskCount_eq_add_censorCountAt, hp0, zero_add]
  refine le_antisymm ?_ (censorKaplanMeier_nonneg X D t)
  by_contra hlt
  have hpos : 0 < censorKaplanMeier X D t := not_le.mp hlt
  have hstrict := (censorKaplanMeier_pos_iff.mp hpos) M hM ht
  omega

/-- Whenever no uncensored event coincides with any censoring time up to `t`,
`censorKaplanMeier X D t` equals `kaplanMeier X (fun i ↦ !D i) t`. -/
theorem censorKaplanMeier_eq_kaplanMeier_not (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (hzero : ∀ u ∈ censorTimeFinset X D, u ≤ t → eventCountAt X D u = 0) :
    censorKaplanMeier X D t = kaplanMeier X (fun i ↦ !D i) t := by
  rw [censorKaplanMeier_def, kaplanMeier_def, ← censorTimeFinset_def]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  obtain ⟨huC, hut⟩ := Finset.mem_filter.mp hu
  have hev : eventCountAt X D u = 0 := hzero u huC hut
  have hY : censorAtRiskCount X D u = atRiskCount X u := by
    rw [censorAtRiskCount_eq_sub_eventCountAt, hev, Nat.sub_zero]
  rw [censorCountAt_def, hY]

end StructuralAndRegularity

/-! ### Stieltjes product-integral representations and Volterra equations -/

section ProductIntegralAndVolterra

variable {ι : Type*} [Fintype ι]

private lemma productIntegral_neg_integral_eq_prod (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {S : Finset ℝ} {t : ℝ} (ht : 0 ≤ t) (hsupp : ν (Ioc 0 t \ (S : Set ℝ)) = 0)
    (h : ℝ → ℝ) :
    productIntegral (fun u v ↦ -∫ x in Ioc u v, h x ∂ν) 0 t =
      ∏ x ∈ S.filter (fun x ↦ 0 < x ∧ x ≤ t), (1 - h x * ν.real {x}) := by
  have hneg : productIntegral (fun u v ↦ -∫ x in Ioc u v, h x ∂ν) 0 t =
      productIntegral (fun u v ↦ ∫ x in Ioc u v, (-h x) ∂ν) 0 t :=
    productIntegral_congr fun _ _ _ _ _ ↦ (integral_neg h).symm
  rw [hneg, productIntegral_integral_of_measure_sdiff_eq_zero ν ht hsupp (fun x ↦ -h x)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  ring

private lemma filter_Ioc_zero_eq_filter_le_of_pos {S : Finset ℝ}
    (hS : ∀ u ∈ S, 0 < u) (t : ℝ) :
    S.filter (fun u ↦ 0 < u ∧ u ≤ t) = S.filter (· ≤ t) := by
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩, fun ⟨hu, hut⟩ ↦ ⟨hu, hS u hu, hut⟩⟩

private lemma filter_Ioo_zero_eq_filter_lt_of_pos {S : Finset ℝ}
    (hS : ∀ u ∈ S, 0 < u) (t : ℝ) :
    S.filter (fun u ↦ 0 < u ∧ u < t) = S.filter (· < t) := by
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩, fun ⟨hu, hut⟩ ↦ ⟨hu, hS u hu, hut⟩⟩

private lemma eventTimeFinset_pos_of_pos {X : ι → ℝ} {D : ι → Bool}
    (hpos : ∀ i, D i = true → 0 < X i) :
    ∀ u ∈ eventTimeFinset X D, 0 < u := by
  intro u hu
  obtain ⟨i, hD, rfl⟩ := mem_eventTimeFinset_iff.mp hu
  exact hpos i hD

private lemma censorTimeFinset_pos_of_pos {X : ι → ℝ} {D : ι → Bool}
    (hpos : ∀ i, D i = false → 0 < X i) :
    ∀ u ∈ censorTimeFinset X D, 0 < u := by
  intro u hu
  obtain ⟨i, hD, rfl⟩ := mem_censorTimeFinset_iff.mp hu
  exact hpos i hD

/-- Stieltjes product-integral representation of the Kaplan–Meier estimator:
$\widehat{S}(t) = \Prodi_{(0, t]} (1 - Y(u)^{-1} N(\mathrm{d}u))$ when all uncensored observations
are positive and `0 ≤ t`. -/
theorem kaplanMeier_eq_productIntegral (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (hpos : ∀ i, D i = true → 0 < X i) (ht : 0 ≤ t) :
    kaplanMeier X D t =
      productIntegral (fun u v ↦ -∫ x in Ioc u v, (atRiskCount X x : ℝ)⁻¹ ∂(eventMeasure X D))
        0 t := by
  rw [productIntegral_neg_integral_eq_prod (eventMeasure X D) ht
      (eventMeasure_Ioc_sdiff_eventTimeFinset X D 0 t),
    filter_Ioc_zero_eq_filter_le_of_pos (eventTimeFinset_pos_of_pos hpos), kaplanMeier_def]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [eventMeasure_real_singleton, inv_mul_eq_div]

private lemma leftLim_productIntegral_eq_of_eq_on_nonneg {α : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ w, 0 ≤ w → g w = productIntegral α 0 w)
    {u : ℝ} (hu : 0 < u) (htend : Tendsto g (𝓝[<] u) (𝓝 (leftLim g u))) :
    leftLim (fun w ↦ productIntegral α 0 w) u = leftLim g u := by
  refine leftLim_eq_of_tendsto (htend.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hu] with w ⟨hw0, _⟩
  exact hg w hw0.le

/-- Non-anticipating Stieltjes Volterra equation `\eqref{VoltS}` satisfied by the Kaplan–Meier
estimator: $\widehat{S}(t) = 1 - \int_{(0, t]} \widehat{S}(u-) Y(u)^{-1} N(\mathrm{d}u)$. -/
theorem kaplanMeier_eq_one_sub_integral (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (hpos : ∀ i, D i = true → 0 < X i) (ht : 0 ≤ t) :
    kaplanMeier X D t =
      1 - ∫ u in Ioc 0 t,
        leftLim (kaplanMeier X D) u * (atRiskCount X u : ℝ)⁻¹ ∂(eventMeasure X D) := by
  rw [kaplanMeier_eq_productIntegral X D hpos ht,
    productIntegral_neg_integral_satisfies_nonanticipating (eventMeasure X D)
      (eventMeasure_Ioc_sdiff_eventTimeFinset X D 0 t)
      (fun u ↦ (atRiskCount X u : ℝ)⁻¹) t ⟨ht, le_rfl⟩]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  congr 1
  exact leftLim_productIntegral_eq_of_eq_on_nonneg
    (fun w hw ↦ kaplanMeier_eq_productIntegral X D hpos hw) hu.1
    (by rw [leftLim_kaplanMeier]; exact tendsto_kaplanMeier_nhdsLT X D u)

/-- Uniqueness for the non-anticipating Kaplan–Meier Volterra equation `\eqref{VoltS}` on `[0, b]`,
without assuming right-continuity of `g`. -/
theorem eq_kaplanMeier_of_eq_one_sub_integral_leftLim (X : ι → ℝ) (D : ι → Bool) {b : ℝ}
    (hpos : ∀ i, D i = true → 0 < X i) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 b,
      g t = 1 - ∫ u in Ioc 0 t, leftLim g u * (atRiskCount X u : ℝ)⁻¹ ∂(eventMeasure X D)) :
    ∀ t ∈ Set.Icc 0 b, g t = kaplanMeier X D t := by
  intro t ht
  have huniq := eq_productIntegral_of_eq_one_sub_integral_leftLim (eventMeasure X D)
    (eventMeasure_Ioc_sdiff_eventTimeFinset X D 0 b) hg t ht
  exact huniq.1.trans (kaplanMeier_eq_productIntegral X D hpos ht.1).symm

/-- Stieltjes product-integral representation `\eqref{PL-gen-K}` of the censoring Kaplan–Meier
estimator: $\widehat{K}(t) = \Prodi_{(0, t]} (1 - Y^\dagger(u)^{-1} C(\mathrm{d}u))$. -/
theorem censorKaplanMeier_eq_productIntegral (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (hpos : ∀ i, D i = false → 0 < X i) (ht : 0 ≤ t) :
    censorKaplanMeier X D t =
      productIntegral
        (fun u v ↦ -∫ x in Ioc u v, (censorAtRiskCount X D x : ℝ)⁻¹ ∂(censorMeasure X D))
        0 t := by
  rw [productIntegral_neg_integral_eq_prod (censorMeasure X D) ht
      (censorMeasure_Ioc_sdiff_censorTimeFinset X D 0 t),
    filter_Ioc_zero_eq_filter_le_of_pos (censorTimeFinset_pos_of_pos hpos), censorKaplanMeier_def]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [censorMeasure_real_singleton, inv_mul_eq_div]

private lemma one_sub_div_add_eq_inv_one_add_div {c yPlus : ℝ}
    (hyPlus : 0 < yPlus) (hc : 0 ≤ c) :
    1 - c / (yPlus + c) = (1 + c / yPlus)⁻¹ := by
  have hyPlus_ne : yPlus ≠ 0 := hyPlus.ne'
  have hsum_ne : yPlus + c ≠ 0 := (add_pos_of_pos_of_nonneg hyPlus hc).ne'
  field_simp
  ring

/-- Reciprocal product formula for `censorKaplanMeier` under positivity of `atRiskPlusCount` on
all observed censoring times up to `t`. -/
theorem censorKaplanMeier_eq_inv_prod (X : ι → ℝ) (D : ι → Bool) (t : ℝ)
    (hplus : ∀ u ∈ censorTimeFinset X D, u ≤ t → 0 < atRiskPlusCount X u) :
    censorKaplanMeier X D t =
      (∏ u ∈ (censorTimeFinset X D).filter (· ≤ t),
        (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ)))⁻¹ := by
  rw [censorKaplanMeier_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  obtain ⟨huC, hut⟩ := Finset.mem_filter.mp hu
  have hyPlus : (0 : ℝ) < (atRiskPlusCount X u : ℝ) :=
    Nat.cast_pos.mpr (hplus u huC hut)
  have hYdag : (censorAtRiskCount X D u : ℝ) =
      (atRiskPlusCount X u : ℝ) + (censorCountAt X D u : ℝ) := by
    exact_mod_cast censorAtRiskCount_eq_add_censorCountAt X D u
  rw [hYdag, one_sub_div_add_eq_inv_one_add_div hyPlus (Nat.cast_nonneg _)]

/-- Reciprocal Stieltjes product-integral and finite-product representations of `censorKaplanMeier`
when `atRiskPlusCount X u > 0` at every censoring time `u ≤ t`. -/
theorem censorKaplanMeier_eq_inv_productIntegral (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (hpos : ∀ i, D i = false → 0 < X i) (ht : 0 ≤ t)
    (hplus : ∀ u ∈ censorTimeFinset X D, u ≤ t → 0 < atRiskPlusCount X u) :
    censorKaplanMeier X D t =
        (productIntegral
          (fun u v ↦ ∫ x in Ioc u v, (atRiskPlusCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 t)⁻¹ ∧
      censorKaplanMeier X D t =
        (∏ u ∈ (censorTimeFinset X D).filter (· ≤ t),
          (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ)))⁻¹ := by
  have hprod := censorKaplanMeier_eq_inv_prod X D t hplus
  refine ⟨?_, hprod⟩
  rw [productIntegral_integral_of_measure_sdiff_eq_zero (censorMeasure X D) ht
      (censorMeasure_Ioc_sdiff_censorTimeFinset X D 0 t),
    filter_Ioc_zero_eq_filter_le_of_pos (censorTimeFinset_pos_of_pos hpos), hprod]
  congr 1
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [censorMeasure_real_singleton, inv_mul_eq_div]

/-- Reciprocal finite-product representation of `leftLim (censorKaplanMeier X D) t` whenever
`atRiskPlusCount X u > 0` at all censoring times `u < t`. -/
theorem leftLim_censorKaplanMeier_eq_inv_prod (X : ι → ℝ) (D : ι → Bool) (t : ℝ)
    (hplus : ∀ u ∈ censorTimeFinset X D, u < t → 0 < atRiskPlusCount X u) :
    leftLim (censorKaplanMeier X D) t =
      (∏ u ∈ (censorTimeFinset X D).filter (· < t),
        (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ)))⁻¹ := by
  rw [leftLim_censorKaplanMeier, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  obtain ⟨huC, hut⟩ := Finset.mem_filter.mp hu
  have hyPlus : (0 : ℝ) < (atRiskPlusCount X u : ℝ) :=
    Nat.cast_pos.mpr (hplus u huC hut)
  have hYdag : (censorAtRiskCount X D u : ℝ) =
      (atRiskPlusCount X u : ℝ) + (censorCountAt X D u : ℝ) := by
    exact_mod_cast censorAtRiskCount_eq_add_censorCountAt X D u
  rw [hYdag, one_sub_div_add_eq_inv_one_add_div hyPlus (Nat.cast_nonneg _)]

/-- Multiplicative reciprocal formula `\eqref{eq:J}` for `(leftLim (censorKaplanMeier X D) t)⁻¹`
whenever `atRiskPlusCount X u > 0` at all censoring times `u < t`. -/
theorem inv_leftLim_censorKaplanMeier_eq_prod (X : ι → ℝ) (D : ι → Bool) (t : ℝ)
    (hplus : ∀ u ∈ censorTimeFinset X D, u < t → 0 < atRiskPlusCount X u) :
    (leftLim (censorKaplanMeier X D) t)⁻¹ =
      ∏ u ∈ (censorTimeFinset X D).filter (· < t),
        (1 + (censorCountAt X D u : ℝ) / (atRiskPlusCount X u : ℝ)) := by
  rw [leftLim_censorKaplanMeier_eq_inv_prod X D t hplus, inv_inv]

/-- Anticipating Stieltjes Volterra equation `\eqref{VoltK}` satisfied by `censorKaplanMeier` when
`atRiskPlusCount X u > 0` at every censoring time `u ≤ t`:
$\widehat{K}(t) = 1 - \int_{(0, t]} \widehat{K}(u) Y(u+)^{-1} C(\mathrm{d}u)$. -/
theorem censorKaplanMeier_eq_one_sub_integral (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (hpos : ∀ i, D i = false → 0 < X i) (ht : 0 ≤ t)
    (hplus : ∀ u ∈ censorTimeFinset X D, u ≤ t → 0 < atRiskPlusCount X u) :
    censorKaplanMeier X D t =
      1 - ∫ u in Ioc 0 t,
        censorKaplanMeier X D u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D) := by
  have hnz : ∀ x ∈ censorTimeFinset X D, 0 < x → x ≤ t →
      1 + (atRiskPlusCount X x : ℝ)⁻¹ * (censorMeasure X D).real {x} ≠ 0 := by
    intro x hx _ hxt
    have hnn : 0 ≤ (atRiskPlusCount X x : ℝ)⁻¹ * (censorMeasure X D).real {x} := by positivity
    linarith
  have hvol := inv_productIntegral_integral_satisfies_anticipating (censorMeasure X D)
    (censorMeasure_Ioc_sdiff_censorTimeFinset X D 0 t)
    (fun u ↦ (atRiskPlusCount X u : ℝ)⁻¹) hnz t ⟨ht, le_rfl⟩
  have hpi : ∀ u ∈ Set.Ioc 0 t,
      (productIntegral
          (fun v w ↦ ∫ x in Ioc v w, (atRiskPlusCount X x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 u)⁻¹ =
        censorKaplanMeier X D u := by
    intro u ⟨hu0, hut⟩
    exact (censorKaplanMeier_eq_inv_productIntegral X D hpos hu0.le
      (fun w hw hwu ↦ hplus w hw (hwu.trans hut))).1.symm
  rw [(censorKaplanMeier_eq_inv_productIntegral X D hpos ht hplus).1, hvol]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  rw [hpi u hu]

/-- Unconditional uniqueness for the anticipating Volterra equation `\eqref{VoltK}` on `[0, b]`,
without assuming right-continuity of `g`. -/
theorem eq_censorKaplanMeier_of_eq_one_sub_integral (X : ι → ℝ) (D : ι → Bool) {b : ℝ}
    (hpos : ∀ i, D i = false → 0 < X i)
    (hplus : ∀ u ∈ censorTimeFinset X D, u ≤ b → 0 < atRiskPlusCount X u) {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc 0 b,
      g t = 1 - ∫ u in Ioc 0 t, g u * (atRiskPlusCount X u : ℝ)⁻¹ ∂(censorMeasure X D)) :
    ∀ t ∈ Set.Icc 0 b, g t = censorKaplanMeier X D t := by
  have hnz : ∀ x ∈ censorTimeFinset X D, 0 < x → x ≤ b →
      1 + (atRiskPlusCount X x : ℝ)⁻¹ * (censorMeasure X D).real {x} ≠ 0 := by
    intro x _ _ _
    have hnn : 0 ≤ (atRiskPlusCount X x : ℝ)⁻¹ * (censorMeasure X D).real {x} := by positivity
    linarith
  intro t ht
  have huniq := eq_inv_productIntegral_of_eq_one_sub_integral (censorMeasure X D)
    (censorMeasure_Ioc_sdiff_censorTimeFinset X D 0 b) hnz hg t ht
  have hck := (censorKaplanMeier_eq_inv_productIntegral X D hpos ht.1
    (fun u hu hut ↦ hplus u hu (hut.trans ht.2))).1
  exact huniq.1.trans hck.symm

/-- Non-anticipating Stieltjes Volterra equation satisfied by `censorKaplanMeier` when no
uncensored event coincides with a censoring time up to `t`. -/
theorem censorKaplanMeier_eq_one_sub_integral_leftLim (X : ι → ℝ) (D : ι → Bool) {t : ℝ}
    (hpos : ∀ i, D i = false → 0 < X i) (ht : 0 ≤ t)
    (hzero : ∀ u ∈ censorTimeFinset X D, u ≤ t → eventCountAt X D u = 0) :
    censorKaplanMeier X D t =
      1 - ∫ u in Ioc 0 t,
        leftLim (censorKaplanMeier X D) u * (atRiskCount X u : ℝ)⁻¹ ∂(censorMeasure X D) := by
  rw [censorKaplanMeier_eq_productIntegral X D hpos ht,
    productIntegral_neg_integral_satisfies_nonanticipating (censorMeasure X D)
      (censorMeasure_Ioc_sdiff_censorTimeFinset X D 0 t)
      (fun u ↦ (censorAtRiskCount X D u : ℝ)⁻¹) t ⟨ht, le_rfl⟩]
  congr 1
  rw [setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero (censorMeasure X D)
      (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : t ≤ t)
      (censorMeasure_Ioc_sdiff_censorTimeFinset X D 0 t),
    setIntegral_Ioc_eq_sum_of_measure_sdiff_eq_zero (censorMeasure X D)
      (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : t ≤ t)
      (censorMeasure_Ioc_sdiff_censorTimeFinset X D 0 t)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨huC, hu0, hut⟩ := Finset.mem_filter.mp hu
  have hll : leftLim (fun w ↦ productIntegral
      (fun v₁ v₂ ↦ -∫ x in Ioc v₁ v₂, (censorAtRiskCount X D x : ℝ)⁻¹ ∂(censorMeasure X D)) 0 w)
      u = leftLim (censorKaplanMeier X D) u :=
    leftLim_productIntegral_eq_of_eq_on_nonneg
      (fun w hw ↦ censorKaplanMeier_eq_productIntegral X D hpos hw) hu0
      (by rw [leftLim_censorKaplanMeier]; exact tendsto_censorKaplanMeier_nhdsLT X D u)
  have hY : censorAtRiskCount X D u = atRiskCount X u := by
    rw [censorAtRiskCount_eq_sub_eventCountAt, hzero u huC hut, Nat.sub_zero]
  rw [hll, hY]

end ProductIntegralAndVolterra

/-! ### Gill's exact finite-sample product identity -/

section GillProductIdentity

variable {ι : Type*} [Fintype ι]

private lemma atRiskCount_pos_of_mem_image {X : ι → ℝ} {u : ℝ}
    (hu : u ∈ Finset.univ.image X) : 0 < atRiskCount X u := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  rw [atRiskCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

private lemma prod_atRiskPlusCount_div_atRiskCount_downward [Nonempty ι] (X : ι → ℝ) :
    ∀ F : Finset ℝ,
      F ⊆ Finset.univ.image X →
      (∀ m ∈ F, ∀ i : ι, X i ≤ m → X i ∈ F) →
      ∏ u ∈ F, ((atRiskPlusCount X u : ℝ) / (atRiskCount X u : ℝ)) =
        ((Finset.univ.filter fun i ↦ ∀ u ∈ F, u < X i).card : ℝ) / (Fintype.card ι : ℝ) := by
  intro F
  induction F using Finset.induction_on_max with
  | empty =>
    intro _ _
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard_ne]
  | insert m s hm ih =>
    intro hsub hdown
    have hm_img : m ∈ Finset.univ.image X := hsub (Finset.mem_insert_self m s)
    have hYpos : (atRiskCount X m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (atRiskCount_pos_of_mem_image hm_img).ne'
    have hm_not : m ∉ s := fun hms ↦ (hm m hms).false
    have hs_sub : s ⊆ Finset.univ.image X :=
      fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
    have hs_down : ∀ x ∈ s, ∀ i : ι, X i ≤ x → X i ∈ s := by
      intro x hx i hix
      have hxim : X i < m := hix.trans_lt (hm x hx)
      have hxiF : X i ∈ insert m s := hdown x (Finset.mem_insert_of_mem hx) i hix
      exact (Finset.mem_insert.mp hxiF).resolve_left hxim.ne
    have hih := ih hs_sub hs_down
    have hfilt_s : (Finset.univ.filter fun i ↦ ∀ u ∈ s, u < X i) =
        Finset.univ.filter fun i ↦ m ≤ X i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hi ↦ le_of_not_gt fun hlt ↦ ?_, fun hmi u hu ↦ (hm u hu).trans_le hmi⟩
      have hxiF : X i ∈ insert m s := hdown m (Finset.mem_insert_self m s) i hlt.le
      have hxis : X i ∈ s := (Finset.mem_insert.mp hxiF).resolve_left hlt.ne
      exact (hi (X i) hxis).false
    have hfilt_ins : (Finset.univ.filter fun i ↦ ∀ u ∈ insert m s, u < X i) =
        Finset.univ.filter fun i ↦ m < X i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hi ↦ hi m (Or.inl rfl), fun hmi u hu ↦ by
        rcases hu with rfl | hus
        · exact hmi
        · exact (hm u hus).trans hmi⟩
    rw [Finset.prod_insert hm_not, hih, hfilt_s, hfilt_ins, ← atRiskCount_def,
      ← atRiskPlusCount_def, div_mul_div_cancel₀ hYpos]

private lemma prod_atRiskPlusCount_div_atRiskCount [Nonempty ι] (X : ι → ℝ) (t : ℝ) :
    ∏ u ∈ (Finset.univ.image X).filter (· ≤ t),
        ((atRiskPlusCount X u : ℝ) / (atRiskCount X u : ℝ)) =
      (atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) := by
  let F := (Finset.univ.image X).filter (· ≤ t)
  have hsub : F ⊆ Finset.univ.image X := Finset.filter_subset _ _
  have hdown : ∀ m ∈ F, ∀ i : ι, X i ≤ m → X i ∈ F := by
    intro m hm i him
    have hmt : m ≤ t := (Finset.mem_filter.mp hm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), him.trans hmt⟩
  have hmain := prod_atRiskPlusCount_div_atRiskCount_downward X F hsub hdown
  have hfilt : (Finset.univ.filter fun i ↦ ∀ u ∈ F, u < X i) =
      Finset.univ.filter fun i ↦ t < X i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ lt_of_not_ge fun hle ↦ ?_, fun hti u hu ↦ ?_⟩
    · have hxi : X i ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), hle⟩
      exact (hi (X i) hxi).false
    · exact (Finset.mem_filter.mp hu).2.trans_lt hti
  rw [hfilt, ← atRiskPlusCount_def] at hmain
  exact hmain

private lemma kaplanMeier_eq_prod_image (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    kaplanMeier X D t =
      ∏ u ∈ (Finset.univ.image X).filter (· ≤ t),
        (1 - (eventCountAt X D u : ℝ) / (atRiskCount X u : ℝ)) := by
  rw [kaplanMeier_def]
  refine Finset.prod_subset ?_ fun u hu hunot ↦ ?_
  · intro u hu
    obtain ⟨huD, hut⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp huD
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), hut⟩
  · have hut : u ≤ t := (Finset.mem_filter.mp hu).2
    have huD : u ∉ eventTimeFinset X D := fun h ↦ hunot (Finset.mem_filter.mpr ⟨h, hut⟩)
    rw [eventCountAt_eq_zero_of_notMem_eventTimeFinset huD]
    simp

private lemma censorKaplanMeier_eq_prod_image (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    censorKaplanMeier X D t =
      ∏ u ∈ (Finset.univ.image X).filter (· ≤ t),
        (1 - (censorCountAt X D u : ℝ) / (censorAtRiskCount X D u : ℝ)) := by
  rw [censorKaplanMeier_def]
  refine Finset.prod_subset ?_ fun u hu hunot ↦ ?_
  · intro u hu
    obtain ⟨huC, hut⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, _, rfl⟩ := mem_censorTimeFinset_iff.mp huC
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), hut⟩
  · have hut : u ≤ t := (Finset.mem_filter.mp hu).2
    have huC : u ∉ censorTimeFinset X D := fun h ↦ hunot (Finset.mem_filter.mpr ⟨h, hut⟩)
    rw [censorCountAt_eq_zero_of_notMem_censorTimeFinset huC]
    simp

/-- Gill's exact finite-sample product identity: for every nonempty sample and every `t : ℝ`
(allowing arbitrary ties among failure and censoring times),
`atRiskPlusCount X t / Fintype.card ι = kaplanMeier X D t * censorKaplanMeier X D t`. -/
theorem atRiskPlusCount_div_card_eq_kaplanMeier_mul_censorKaplanMeier [Nonempty ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    (atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ) =
      kaplanMeier X D t * censorKaplanMeier X D t := by
  rw [kaplanMeier_eq_prod_image, censorKaplanMeier_eq_prod_image, ← Finset.prod_mul_distrib,
    ← prod_atRiskPlusCount_div_atRiskCount X t]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have hu_img : u ∈ Finset.univ.image X := (Finset.mem_filter.mp hu).1
  have hYpos : (atRiskCount X u : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (atRiskCount_pos_of_mem_image hu_img).ne'
  have hYdag : (censorAtRiskCount X D u : ℝ) = (atRiskCount X u : ℝ) - (eventCountAt X D u : ℝ) :=
    censorAtRiskCount_cast_eq_sub_eventCountAt X D u
  have hYp : (atRiskPlusCount X u : ℝ) =
      (censorAtRiskCount X D u : ℝ) - (censorCountAt X D u : ℝ) := by
    have h := censorAtRiskCount_eq_add_censorCountAt X D u
    have hcast : (censorAtRiskCount X D u : ℝ) =
        (atRiskPlusCount X u : ℝ) + (censorCountAt X D u : ℝ) := by exact_mod_cast h
    linarith
  by_cases hdag0 : censorAtRiskCount X D u = 0
  · have hp0 : atRiskPlusCount X u = 0 := by
      have h := censorAtRiskCount_eq_add_censorCountAt X D u
      omega
    have hev : (eventCountAt X D u : ℝ) = (atRiskCount X u : ℝ) := by
      rw [hdag0, Nat.cast_zero] at hYdag
      linarith
    rw [hdag0, hp0, hev]
    simp [div_self hYpos]
  · have hdag_ne : (censorAtRiskCount X D u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdag0
    rw [one_sub_div hYpos, one_sub_div hdag_ne, ← hYdag, ← hYp, mul_comm,
      div_mul_div_cancel₀ hdag_ne]

private lemma eventually_nhdsLT_atRiskPlusCount_eq (X : ι → ℝ) (t : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[<] t, atRiskPlusCount X s = atRiskCount X t := by
  let L := (Finset.univ.image X).filter (· < t)
  rcases L.eq_empty_or_nonempty with hL | hL
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rw [atRiskPlusCount_def, atRiskCount_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hsi ↦ le_of_not_gt fun hit ↦ ?_, hs.trans_le⟩
    have hiL : X i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), hit⟩
    simp [hL] at hiL
  · let m := L.max' hL
    have hm : m < t := (Finset.mem_filter.mp (L.max'_mem hL)).2
    filter_upwards [Ioo_mem_nhdsLT hm] with s ⟨hs₁, hs₂⟩
    rw [atRiskPlusCount_def, atRiskCount_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hsi ↦ le_of_not_gt fun hit ↦ ?_, hs₂.trans_le⟩
    have hiL : X i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ i), hit⟩
    exact hsi.not_ge ((L.le_max' (X i) hiL).trans hs₁.le)

/-- Predictable left-limit form of Gill's finite-sample product identity:
`atRiskCount X t / Fintype.card ι = leftLim (kaplanMeier X D) t *`
`leftLim (censorKaplanMeier X D) t`. -/
theorem atRiskCount_div_card_eq_leftLim_kaplanMeier_mul_censorKaplanMeier [Nonempty ι]
    (X : ι → ℝ) (D : ι → Bool) (t : ℝ) :
    (atRiskCount X t : ℝ) / (Fintype.card ι : ℝ) =
      leftLim (kaplanMeier X D) t * leftLim (censorKaplanMeier X D) t := by
  have hL1 : Tendsto (kaplanMeier X D) (𝓝[<] t) (𝓝 (leftLim (kaplanMeier X D) t)) := by
    rw [leftLim_kaplanMeier]
    exact tendsto_kaplanMeier_nhdsLT X D t
  have hL2 : Tendsto (censorKaplanMeier X D) (𝓝[<] t) (𝓝 (leftLim (censorKaplanMeier X D) t)) := by
    rw [leftLim_censorKaplanMeier]
    exact tendsto_censorKaplanMeier_nhdsLT X D t
  have hR : Tendsto (fun s ↦ (atRiskPlusCount X s : ℝ) / (Fintype.card ι : ℝ)) (𝓝[<] t)
      (𝓝 ((atRiskCount X t : ℝ) / (Fintype.card ι : ℝ))) :=
    tendsto_const_nhds.congr' <|
      (eventually_nhdsLT_atRiskPlusCount_eq X t).mono fun s hs ↦ by dsimp only; rw [hs]
  have hprod : Tendsto (fun s ↦ (atRiskPlusCount X s : ℝ) / (Fintype.card ι : ℝ)) (𝓝[<] t)
      (𝓝 (leftLim (kaplanMeier X D) t * leftLim (censorKaplanMeier X D) t)) := by
    refine (hL1.mul hL2).congr fun s ↦ ?_
    exact (atRiskPlusCount_div_card_eq_kaplanMeier_mul_censorKaplanMeier X D s).symm
  exact tendsto_nhds_unique hR hprod

/-- Ratio representation of `censorKaplanMeier` when `0 < kaplanMeier X D t`. -/
theorem censorKaplanMeier_eq_atRiskPlusCount_div_kaplanMeier [Nonempty ι]
    (X : ι → ℝ) (D : ι → Bool) {t : ℝ} (hpos : 0 < kaplanMeier X D t) :
    censorKaplanMeier X D t =
      (atRiskPlusCount X t : ℝ) / ((Fintype.card ι : ℝ) * kaplanMeier X D t) := by
  have h := atRiskPlusCount_div_card_eq_kaplanMeier_mul_censorKaplanMeier X D t
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS_ne : kaplanMeier X D t ≠ 0 := hpos.ne'
  rw [eq_div_iff (mul_ne_zero hcard_ne hS_ne)]
  calc
    censorKaplanMeier X D t * ((Fintype.card ι : ℝ) * kaplanMeier X D t)
        = (kaplanMeier X D t * censorKaplanMeier X D t) * (Fintype.card ι : ℝ) := by ring
    _ = ((atRiskPlusCount X t : ℝ) / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) := by rw [← h]
    _ = (atRiskPlusCount X t : ℝ) := div_mul_cancel₀ _ hcard_ne

end GillProductIdentity

end ProbabilityTheory
