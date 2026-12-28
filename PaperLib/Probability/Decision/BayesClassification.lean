module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Binary Bayes Classification and Measure-Theoretic Optimal Partitions

Measure-theoretic binary Bayes classification on a measurable domain $\Omega$ with reference
measure $\rho$, densities $N, P : E \to \mathbb{R}$, and prior prevalence $q \in \mathbb{R}$,
inside `namespace ProbabilityTheory`. All results use standard Lean axioms.

The strict positive and negative decision domains omit ties of the prior-weighted
densities. The deterministic two-region expression does not itself require a covering
partition, and therefore need not be a classification risk for arbitrary regions.
The optimality theorem for the strict deterministic domains assumes normalized
class densities, the stated partition hypotheses and a reference-measure null
tie boundary. The randomized loss integrates over the whole domain `Ω`; the indicator
of the strict positive domain chooses the negative decision on ties, where both
decisions have the same pointwise cost. Randomized optimality does not require a
null tie boundary, but does use the stated range and integrability hypotheses.

For related binary-experiment risk conventions, see Reid and Williamson,
*Information, Divergence and Risk for Binary Experiments*, JMLR 12 (2011), §4.1.
Neyman and Pearson (1933), p. 297, concern testing with a prescribed type-I size,
rather than prior-weighted risk minimization. Neither a prescribed-size testing
theorem nor an exact weighted total-variation identity is formalized here.

## Main declarations

- `ProbabilityTheory.optimalBayesPosDomain`, `ProbabilityTheory.optimalBayesNegDomain`,
  `ProbabilityTheory.bayesDecisionBoundary`: Bayes-optimal domains and boundary.
- `ProbabilityTheory.BinaryMeasurePartition`,
  `ProbabilityTheory.binaryMeasurePartition_of_null_boundary`,
  `ProbabilityTheory.binaryMeasurePartition_optimalBayesDomains`: null-boundary partitions.
- `ProbabilityTheory.bayesClassificationLoss`, `ProbabilityTheory.randomizedBayesLoss`,
  `ProbabilityTheory.bayesClassificationLoss_eq_randomizedBayesLoss`,
  `ProbabilityTheory.randomizedBayesLoss_optimal_le`,
  `ProbabilityTheory.bayesClassificationLoss_optimal_le`: Bayes risks and optimality over all
  randomized $[0, 1]$-valued classifiers satisfying the stated integrability hypotheses
  and measure-theoretic partitions under the stated null-boundary condition.
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

section DecisionSets

variable {E : Type*}

/-- Bayes-optimal positive decision domain $\{r \in \Omega \mid (1 - q) N(r) < q P(r)\}$. -/
@[expose] def optimalBayesPosDomain (Ω : Set E) (N P : E → ℝ) (q : ℝ) : Set E :=
  {r ∈ Ω | (1 - q) * N r < q * P r}

/-- Definitional unfolding of `ProbabilityTheory.optimalBayesPosDomain`. -/
lemma optimalBayesPosDomain_def (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalBayesPosDomain Ω N P q = {r ∈ Ω | (1 - q) * N r < q * P r} := rfl

/-- Membership characterization of `ProbabilityTheory.optimalBayesPosDomain`. -/
@[simp, grind =] lemma mem_optimalBayesPosDomain {Ω : Set E} {N P : E → ℝ} {q : ℝ} {r : E} :
    r ∈ optimalBayesPosDomain Ω N P q ↔ r ∈ Ω ∧ (1 - q) * N r < q * P r := Iff.rfl

/-- Bayes-optimal negative decision domain $\{r \in \Omega \mid q P(r) < (1 - q) N(r)\}$. -/
@[expose] def optimalBayesNegDomain (Ω : Set E) (N P : E → ℝ) (q : ℝ) : Set E :=
  {r ∈ Ω | q * P r < (1 - q) * N r}

/-- Definitional unfolding of `ProbabilityTheory.optimalBayesNegDomain`. -/
lemma optimalBayesNegDomain_def (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalBayesNegDomain Ω N P q = {r ∈ Ω | q * P r < (1 - q) * N r} := rfl

/-- Membership characterization of `ProbabilityTheory.optimalBayesNegDomain`. -/
@[simp, grind =] lemma mem_optimalBayesNegDomain {Ω : Set E} {N P : E → ℝ} {q : ℝ} {r : E} :
    r ∈ optimalBayesNegDomain Ω N P q ↔ r ∈ Ω ∧ q * P r < (1 - q) * N r := Iff.rfl

/-- Equality boundary for the prior-weighted class densities
$\{r \in \Omega \mid q P(r) = (1 - q) N(r)\}$. -/
@[expose] def bayesDecisionBoundary (Ω : Set E) (N P : E → ℝ) (q : ℝ) : Set E :=
  {r ∈ Ω | q * P r = (1 - q) * N r}

/-- Definitional unfolding of `ProbabilityTheory.bayesDecisionBoundary`. -/
lemma bayesDecisionBoundary_def (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    bayesDecisionBoundary Ω N P q = {r ∈ Ω | q * P r = (1 - q) * N r} := rfl

/-- Membership characterization of `ProbabilityTheory.bayesDecisionBoundary`. -/
@[simp, grind =] lemma mem_bayesDecisionBoundary {Ω : Set E} {N P : E → ℝ} {q : ℝ} {r : E} :
    r ∈ bayesDecisionBoundary Ω N P q ↔ r ∈ Ω ∧ q * P r = (1 - q) * N r := Iff.rfl

/-- `ProbabilityTheory.optimalBayesPosDomain` is a subset of `Ω`. -/
lemma optimalBayesPosDomain_subset (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalBayesPosDomain Ω N P q ⊆ Ω := fun _ h ↦ h.1

/-- `ProbabilityTheory.optimalBayesNegDomain` is a subset of `Ω`. -/
lemma optimalBayesNegDomain_subset (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalBayesNegDomain Ω N P q ⊆ Ω := fun _ h ↦ h.1

/-- `ProbabilityTheory.bayesDecisionBoundary` is a subset of `Ω`. -/
lemma bayesDecisionBoundary_subset (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    bayesDecisionBoundary Ω N P q ⊆ Ω := fun _ h ↦ h.1

/-- `optimalBayesPosDomain` and `optimalBayesNegDomain` are disjoint. -/
lemma disjoint_optimalBayesPosDomain_optimalBayesNegDomain (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    Disjoint (optimalBayesPosDomain Ω N P q) (optimalBayesNegDomain Ω N P q) :=
  Set.disjoint_left.mpr fun _ hrP hrN ↦ lt_asymm hrP.2 hrN.2

/-- Union of `optimalBayesPosDomain` and `optimalBayesNegDomain` equals
`Ω \ bayesDecisionBoundary Ω N P q`. -/
lemma optimalBayesPosDomain_union_optimalBayesNegDomain_eq_diff (Ω : Set E) (N P : E → ℝ)
    (q : ℝ) :
    optimalBayesPosDomain Ω N P q ∪ optimalBayesNegDomain Ω N P q =
      Ω \ bayesDecisionBoundary Ω N P q := by
  ext r; simp only [Set.mem_union, mem_optimalBayesPosDomain, mem_optimalBayesNegDomain,
    Set.mem_sdiff, mem_bayesDecisionBoundary]; grind

/-- At `q = 0`, if `N ≥ 0` on `Ω`, then the Bayes-optimal positive domain is empty. -/
lemma optimalBayesPosDomain_zero_eq_empty {Ω : Set E} {N : E → ℝ} (P : E → ℝ)
    (hN : ∀ r ∈ Ω, 0 ≤ N r) : optimalBayesPosDomain Ω N P 0 = ∅ := by
  ext r; simp only [mem_optimalBayesPosDomain, sub_zero, one_mul, zero_mul,
    Set.mem_empty_iff_false, iff_false, not_and, not_lt]; exact hN r

/-- At `q = 0`, if `N > 0` on `Ω`, then the Bayes-optimal negative domain is `Ω`. -/
lemma optimalBayesNegDomain_zero_eq {Ω : Set E} {N : E → ℝ} (P : E → ℝ)
    (hN : ∀ r ∈ Ω, 0 < N r) : optimalBayesNegDomain Ω N P 0 = Ω := by
  ext r; simp only [mem_optimalBayesNegDomain, sub_zero, one_mul, zero_mul,
    and_iff_left_iff_imp]; exact hN r

private lemma union_sdiff_eq_self {A B : Set E} (hAB : A ⊆ B) : A ∪ (B \ A) = B := by
  ext x; by_cases hx : x ∈ A <;> simp [hx, @hAB x]

end DecisionSets

section PartitionAndLoss

variable {E : Type*} [MeasurableSpace E]

/-- Measure-theoretic binary partition condition on `Ω` under `μP` and `μN`. -/
@[expose] def BinaryMeasurePartition (μP μN : Measure E) (Ω DP DN : Set E) : Prop :=
  MeasurableSet DP ∧ MeasurableSet DN ∧ DP ⊆ Ω ∧ DN ⊆ Ω ∧
    μP.real (DP ∪ DN) = 1 ∧ μN.real (DP ∪ DN) = 1 ∧
    μP.real (DP ∩ DN) = 0 ∧ μN.real (DP ∩ DN) = 0

/-- Definitional unfolding of `ProbabilityTheory.BinaryMeasurePartition`. -/
lemma binaryMeasurePartition_def (μP μN : Measure E) (Ω DP DN : Set E) :
    BinaryMeasurePartition μP μN Ω DP DN =
      (MeasurableSet DP ∧ MeasurableSet DN ∧ DP ⊆ Ω ∧ DN ⊆ Ω ∧
        μP.real (DP ∪ DN) = 1 ∧ μN.real (DP ∪ DN) = 1 ∧
        μP.real (DP ∩ DN) = 0 ∧ μN.real (DP ∩ DN) = 0) := rfl

/-- Equivalence characterization of `ProbabilityTheory.BinaryMeasurePartition`. -/
@[simp, grind =] lemma binaryMeasurePartition_iff {μP μN : Measure E} {Ω DP DN : Set E} :
    BinaryMeasurePartition μP μN Ω DP DN ↔
      MeasurableSet DP ∧ MeasurableSet DN ∧ DP ⊆ Ω ∧ DN ⊆ Ω ∧
        μP.real (DP ∪ DN) = 1 ∧ μN.real (DP ∪ DN) = 1 ∧
        μP.real (DP ∩ DN) = 0 ∧ μN.real (DP ∩ DN) = 0 := Iff.rfl

/-- Symmetry of `ProbabilityTheory.BinaryMeasurePartition` in `(DP, DN)`. -/
lemma BinaryMeasurePartition.symm {μP μN : Measure E} {Ω DP DN : Set E}
    (h : BinaryMeasurePartition μP μN Ω DP DN) : BinaryMeasurePartition μP μN Ω DN DP :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, by simpa [Set.union_comm, Set.inter_comm] using h.2.2.2.2⟩

/-- Two-region prevalence-weighted loss for `(DP, DN)`. The formula alone does not
require coverage or disjointness, so points omitted by both regions (including
unassigned ties) contribute nothing. Its classification-risk interpretation uses
the appropriate partition hypotheses, as in `bayesClassificationLoss_eq_randomizedBayesLoss`. -/
@[expose] noncomputable def bayesClassificationLoss (ρ : Measure E) (N P : E → ℝ) (q : ℝ)
    (DP DN : Set E) : ℝ :=
  (1 - q) * (∫ r in DP, N r ∂ρ) + q * (∫ r in DN, P r ∂ρ)

/-- Definitional unfolding of `ProbabilityTheory.bayesClassificationLoss`. -/
lemma bayesClassificationLoss_def (ρ : Measure E) (N P : E → ℝ) (q : ℝ) (DP DN : Set E) :
    bayesClassificationLoss ρ N P q DP DN =
      (1 - q) * (∫ r in DP, N r ∂ρ) + q * (∫ r in DN, P r ∂ρ) := rfl

/-- Measurability of `ProbabilityTheory.optimalBayesPosDomain`. -/
lemma measurableSet_optimalBayesPosDomain {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN : Measurable N) (hP : Measurable P) (q : ℝ) :
    MeasurableSet (optimalBayesPosDomain Ω N P q) :=
  hΩ.inter (measurableSet_lt (hN.const_mul _) (hP.const_mul _))

/-- Measurability of `ProbabilityTheory.optimalBayesNegDomain`. -/
lemma measurableSet_optimalBayesNegDomain {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN : Measurable N) (hP : Measurable P) (q : ℝ) :
    MeasurableSet (optimalBayesNegDomain Ω N P q) :=
  hΩ.inter (measurableSet_lt (hP.const_mul _) (hN.const_mul _))

/-- Measurability of `ProbabilityTheory.bayesDecisionBoundary`. -/
lemma measurableSet_bayesDecisionBoundary {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN : Measurable N) (hP : Measurable P) (q : ℝ) :
    MeasurableSet (bayesDecisionBoundary Ω N P q) :=
  hΩ.inter (measurableSet_eq_fun (hP.const_mul _) (hN.const_mul _))

private lemma isProbabilityMeasure_restrict_withDensity_ofReal {ρ : Measure E} {Ω : Set E}
    {g : E → ℝ} (hg_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ g r)
    (hg_int : IntegrableOn g Ω ρ) (hg_one : ∫ r in Ω, g r ∂ρ = 1) :
    IsProbabilityMeasure ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (g r)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg, hg_one, ENNReal.ofReal_one]⟩

private lemma restrict_withDensity_ofReal_real_eq {ρ : Measure E} {Ω X : Set E} {g : E → ℝ}
    (hg_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ g r) (hg_int : IntegrableOn g Ω ρ)
    (hX : MeasurableSet X) (hXΩ : X ⊆ Ω) :
    ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (g r)).real X = ∫ r in X, g r ∂ρ := by
  have hnn : 0 ≤ᵐ[ρ.restrict X] g := ae_mono (Measure.restrict_mono hXΩ le_rfl) hg_nonneg
  rw [measureReal_def, withDensity_apply _ hX, Measure.restrict_restrict hX,
    Set.inter_eq_self_of_subset_left hXΩ,
    ← ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set hXΩ) hnn]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)

private lemma restrict_withDensity_ofReal_eq_zero_of_measure_zero {ρ : Measure E} {Ω B : Set E}
    (hB : MeasurableSet B) (hρB : ρ B = 0) (g : E → ℝ) :
    ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (g r)) B = 0 := by
  rw [withDensity_apply _ hB]
  exact setLIntegral_measure_zero B _
    (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le Ω B).trans hρB.le))

private lemma indicator_one_mul_integrableOn {ρ : Measure E} {Ω A : Set E} {g : E → ℝ}
    (hA : MeasurableSet A) (hg : IntegrableOn g Ω ρ) :
    IntegrableOn (fun r ↦ A.indicator (1 : E → ℝ) r * g r) Ω ρ :=
  Integrable.bdd_mul (c := 1) hg (measurable_const.indicator hA).aestronglyMeasurable
    (ae_of_all _ fun r ↦ by by_cases hr : r ∈ A <;> simp [hr])

/-- Null-boundary criterion for `ProbabilityTheory.BinaryMeasurePartition`. -/
theorem binaryMeasurePartition_of_null_boundary {μP μN : Measure E} {Ω : Set E}
    (hΩ : MeasurableSet Ω) {N P : E → ℝ} (hN_meas : Measurable N) (hP_meas : Measurable P)
    (hμP_Ω : μP.real Ω = 1) (hμN_Ω : μN.real Ω = 1)
    {q : ℝ} (hμP_B : μP (bayesDecisionBoundary Ω N P q) = 0)
    (hμN_B : μN (bayesDecisionBoundary Ω N P q) = 0) :
    BinaryMeasurePartition μP μN Ω
      (optimalBayesPosDomain Ω N P q) (optimalBayesNegDomain Ω N P q) := by
  refine ⟨measurableSet_optimalBayesPosDomain hΩ hN_meas hP_meas q,
    measurableSet_optimalBayesNegDomain hΩ hN_meas hP_meas q,
    optimalBayesPosDomain_subset Ω N P q, optimalBayesNegDomain_subset Ω N P q, ?_, ?_, ?_, ?_⟩
  · rw [optimalBayesPosDomain_union_optimalBayesNegDomain_eq_diff,
      measureReal_sdiff_null (by simp [measureReal_def, hμP_B]) (by simp [hμP_B]), hμP_Ω]
  · rw [optimalBayesPosDomain_union_optimalBayesNegDomain_eq_diff,
      measureReal_sdiff_null (by simp [measureReal_def, hμN_B]) (by simp [hμN_B]), hμN_Ω]
  · simp [(disjoint_optimalBayesPosDomain_optimalBayesNegDomain Ω N P q).inter_eq]
  · simp [(disjoint_optimalBayesPosDomain_optimalBayesNegDomain Ω N P q).inter_eq]

/-- When `bayesDecisionBoundary Ω N P q` has `ρ`-measure zero, the optimal Bayes domains form
a `ProbabilityTheory.BinaryMeasurePartition` under the normalized density measures. -/
theorem binaryMeasurePartition_optimalBayesDomains {ρ : Measure E} {Ω : Set E}
    (hΩ : MeasurableSet Ω) {N P : E → ℝ} (hN_meas : Measurable N) (hP_meas : Measurable P)
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1) (hP_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ P r)
    (hP_int : IntegrableOn P Ω ρ) (hP_one : ∫ r in Ω, P r ∂ρ = 1)
    {q : ℝ} (hρB : ρ (bayesDecisionBoundary Ω N P q) = 0) :
    BinaryMeasurePartition ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (P r))
      ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (N r)) Ω
      (optimalBayesPosDomain Ω N P q) (optimalBayesNegDomain Ω N P q) := by
  have hB := measurableSet_bayesDecisionBoundary hΩ hN_meas hP_meas q
  exact binaryMeasurePartition_of_null_boundary hΩ hN_meas hP_meas
    (by rw [restrict_withDensity_ofReal_real_eq hP_nonneg hP_int hΩ Set.Subset.rfl, hP_one])
    (by rw [restrict_withDensity_ofReal_real_eq hN_nonneg hN_int hΩ Set.Subset.rfl, hN_one])
    (restrict_withDensity_ofReal_eq_zero_of_measure_zero hB hρB P)
    (restrict_withDensity_ofReal_eq_zero_of_measure_zero hB hρB N)

private lemma setIntegral_neg_eq_compl_of_partition (ρ : Measure E) {Ω DP DN : Set E}
    {g : E → ℝ} (hΩ : MeasurableSet Ω) (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (hDPΩ : DP ⊆ Ω) (hDNΩ : DN ⊆ Ω) (hg_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ g r)
    (hg_int : IntegrableOn g Ω ρ) (hg_one : ∫ r in Ω, g r ∂ρ = 1)
    (hunion : ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (g r)).real (DP ∪ DN) = 1)
    (hinter : ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (g r)).real (DP ∩ DN) = 0) :
    ∫ r in DN, g r ∂ρ = ∫ r in Ω \ DP, g r ∂ρ := by
  let μ := (ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (g r)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_restrict_withDensity_ofReal hg_nonneg hg_int hg_one
  have hDP_eq := (restrict_withDensity_ofReal_real_eq hg_nonneg hg_int hDP hDPΩ).symm
  have hDN_eq := (restrict_withDensity_ofReal_real_eq hg_nonneg hg_int hDN hDNΩ).symm
  have hsum_meas : μ.real DP + μ.real DN = 1 := by
    have hadd := measureReal_union_add_inter (μ := μ) (s := DP) (t := DN) hDN
    rw [hunion, hinter, add_zero] at hadd; exact hadd.symm
  have hsplit : ∫ r in Ω, g r ∂ρ = (∫ r in DP, g r ∂ρ) + ∫ r in Ω \ DP, g r ∂ρ := by
    rw [← setIntegral_union disjoint_sdiff_self_right (hΩ.diff hDP)
      (hg_int.mono_set hDPΩ) (hg_int.mono_set Set.sdiff_subset), union_sdiff_eq_self hDPΩ]
  linarith

/-- Randomized prevalence-weighted classification loss on `Ω` for `φ : E → ℝ`.
When `φ r ∈ [0, 1]`, the value `φ r` is the positive-decision probability at `r`.
The indicator of the strict positive domain takes value zero at a tie, so the
negative-decision loss term accounts for such points. -/
@[expose] noncomputable def randomizedBayesLoss (ρ : Measure E) (Ω : Set E) (N P : E → ℝ)
    (q : ℝ) (φ : E → ℝ) : ℝ :=
  (1 - q) * (∫ r in Ω, φ r * N r ∂ρ) + q * (∫ r in Ω, (1 - φ r) * P r ∂ρ)

/-- Definitional unfolding of `ProbabilityTheory.randomizedBayesLoss`. -/
lemma randomizedBayesLoss_def (ρ : Measure E) (Ω : Set E) (N P : E → ℝ) (q : ℝ) (φ : E → ℝ) :
    randomizedBayesLoss ρ Ω N P q φ =
      (1 - q) * (∫ r in Ω, φ r * N r ∂ρ) + q * (∫ r in Ω, (1 - φ r) * P r ∂ρ) := rfl

private lemma setIntegral_indicator_one_mul (ρ : Measure E) {Ω A : Set E}
    (hΩ : MeasurableSet Ω) (hA : MeasurableSet A) (hAΩ : A ⊆ Ω) (g : E → ℝ) :
    ∫ r in Ω, A.indicator (1 : E → ℝ) r * g r ∂ρ = ∫ r in A, g r ∂ρ := by
  have hind : (fun r ↦ A.indicator (1 : E → ℝ) r * g r) = A.indicator g := by
    ext r; by_cases hr : r ∈ A <;> simp [hr]
  rw [hind, ← integral_indicator hΩ, ← integral_indicator hA, Set.indicator_indicator,
    Set.inter_eq_self_of_subset_right hAΩ]

/-- For any `BinaryMeasurePartition` `(DP, DN)` of `Ω`, deterministic Bayes loss equals
`randomizedBayesLoss ρ Ω N P q (DP.indicator 1)`. -/
theorem bayesClassificationLoss_eq_randomizedBayesLoss {ρ : Measure E} {Ω DP DN : Set E}
    {N P : E → ℝ} (hΩ : MeasurableSet Ω) (hP_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ P r)
    (hP_int : IntegrableOn P Ω ρ) (hP_one : ∫ r in Ω, P r ∂ρ = 1)
    (hpart : BinaryMeasurePartition ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (P r))
      ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (N r)) Ω DP DN) (q : ℝ) :
    bayesClassificationLoss ρ N P q DP DN = randomizedBayesLoss ρ Ω N P q (DP.indicator 1) := by
  rcases hpart with ⟨hDP, hDN, hDPΩ, hDNΩ, huP, _, hiP, _⟩
  have hDP_N := (setIntegral_indicator_one_mul ρ hΩ hDP hDPΩ N).symm
  have hDN_P :=
    setIntegral_neg_eq_compl_of_partition ρ hΩ hDP hDN hDPΩ hDNΩ hP_nonneg hP_int hP_one huP hiP
  have hcompl_P : ∫ r in Ω \ DP, P r ∂ρ =
      ∫ r in Ω, (1 - DP.indicator (1 : E → ℝ) r) * P r ∂ρ := by
    rw [← setIntegral_indicator_one_mul ρ hΩ (hΩ.diff hDP) Set.sdiff_subset P]
    exact setIntegral_congr_fun hΩ fun r hrΩ ↦ by by_cases hrDP : r ∈ DP <;> simp [hrΩ, hrDP]
  rw [bayesClassificationLoss_def, randomizedBayesLoss_def, hDP_N, hDN_P, hcompl_P]

/-- Optimality of the indicator of the strict positive decision domain for each
`[0, 1]`-valued classifier on `Ω` satisfying the stated integrability hypotheses.
At a tie both decisions have the same pointwise cost, so no null-boundary
assumption is required here. -/
theorem randomizedBayesLoss_optimal_le {ρ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN_meas : Measurable N) (hP_meas : Measurable P)
    (hN_int : IntegrableOn N Ω ρ) (hP_int : IntegrableOn P Ω ρ) (q : ℝ)
    {φ : E → ℝ} (hφ : ∀ r ∈ Ω, φ r ∈ Set.Icc (0 : ℝ) 1)
    (hφN : IntegrableOn (fun r ↦ φ r * N r) Ω ρ)
    (hφP : IntegrableOn (fun r ↦ φ r * P r) Ω ρ) :
    randomizedBayesLoss ρ Ω N P q ((optimalBayesPosDomain Ω N P q).indicator 1) ≤
      randomizedBayesLoss ρ Ω N P q φ := by
  set DP := optimalBayesPosDomain Ω N P q
  set ψ : E → ℝ := DP.indicator 1
  have hDP_meas : MeasurableSet DP := measurableSet_optimalBayesPosDomain hΩ hN_meas hP_meas q
  have hψN := indicator_one_mul_integrableOn hDP_meas hN_int
  have hψP := indicator_one_mul_integrableOn hDP_meas hP_int
  have h1 : ∀ f : E → ℝ, IntegrableOn (fun r ↦ f r * P r) Ω ρ →
      IntegrableOn (fun r ↦ (1 - f r) * P r) Ω ρ := fun _ hf ↦
    (hP_int.sub hf).congr_fun (fun _ _ ↦ by dsimp; ring) hΩ
  have h1φP := h1 φ hφP; have h1ψP := h1 ψ hψP
  have hdiff : randomizedBayesLoss ρ Ω N P q φ - randomizedBayesLoss ρ Ω N P q ψ =
      ∫ r in Ω, (φ r - ψ r) * ((1 - q) * N r - q * P r) ∂ρ := by
    have hi1 : IntegrableOn (fun r ↦ (1 - q) * (φ r * N r - ψ r * N r)) Ω ρ :=
      (hφN.sub hψN).const_mul _
    have hi2 : IntegrableOn (fun r ↦ q * ((1 - φ r) * P r - (1 - ψ r) * P r)) Ω ρ :=
      (h1φP.sub h1ψP).const_mul _
    have hN : ∫ r in Ω, (φ r * N r - ψ r * N r) ∂ρ =
        (∫ r in Ω, φ r * N r ∂ρ) - ∫ r in Ω, ψ r * N r ∂ρ := integral_sub hφN hψN
    have hP : ∫ r in Ω, ((1 - φ r) * P r - (1 - ψ r) * P r) ∂ρ =
        (∫ r in Ω, (1 - φ r) * P r ∂ρ) - ∫ r in Ω, (1 - ψ r) * P r ∂ρ := integral_sub h1φP h1ψP
    rw [show (fun r ↦ (φ r - ψ r) * ((1 - q) * N r - q * P r)) = fun r ↦
        (1 - q) * (φ r * N r - ψ r * N r) + q * ((1 - φ r) * P r - (1 - ψ r) * P r) by
        ext r; ring,
      integral_add hi1 hi2, integral_const_mul, integral_const_mul, hN, hP,
      randomizedBayesLoss_def, randomizedBayesLoss_def]
    ring
  have hnonneg : 0 ≤ ∫ r in Ω, (φ r - ψ r) * ((1 - q) * N r - q * P r) ∂ρ := by
    refine setIntegral_nonneg hΩ fun r hrΩ ↦ ?_
    by_cases hrDP : r ∈ DP
    · have hψ1 : ψ r = 1 := by simp [ψ, hrDP]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hφ r hrΩ).2]) (sub_neg.mpr hrDP.2).le
    · have hψ0 : ψ r = 0 := by simp [ψ, hrDP]
      have hnotlt : ¬ ((1 - q) * N r < q * P r) := fun hlt ↦ hrDP ⟨hrΩ, hlt⟩
      exact mul_nonneg (by linarith [(hφ r hrΩ).1]) (sub_nonneg.mpr (not_lt.mp hnotlt))
  linarith

/-- Bayes optimality over all `BinaryMeasurePartition`s `(DP, DN)` when `ρ B = 0`. -/
theorem bayesClassificationLoss_optimal_le {ρ : Measure E} {Ω DP DN : Set E}
    (hΩ : MeasurableSet Ω) {N P : E → ℝ} (hN_meas : Measurable N) (hP_meas : Measurable P)
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1) (hP_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ P r)
    (hP_int : IntegrableOn P Ω ρ) (hP_one : ∫ r in Ω, P r ∂ρ = 1)
    {q : ℝ} (hρB : ρ (bayesDecisionBoundary Ω N P q) = 0)
    (hpart : BinaryMeasurePartition ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (P r))
      ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (N r)) Ω DP DN) :
    bayesClassificationLoss ρ N P q
        (optimalBayesPosDomain Ω N P q) (optimalBayesNegDomain Ω N P q) ≤
      bayesClassificationLoss ρ N P q DP DN := by
  have hpart_opt := binaryMeasurePartition_optimalBayesDomains hΩ hN_meas hP_meas hN_nonneg
    hN_int hN_one hP_nonneg hP_int hP_one hρB
  rw [bayesClassificationLoss_eq_randomizedBayesLoss hΩ hP_nonneg hP_int hP_one hpart_opt q,
    bayesClassificationLoss_eq_randomizedBayesLoss hΩ hP_nonneg hP_int hP_one hpart q]
  refine randomizedBayesLoss_optimal_le hΩ hN_meas hP_meas hN_int hP_int q
    (fun r _ ↦ by by_cases hr : r ∈ DP <;> simp [hr])
    (indicator_one_mul_integrableOn hpart.1 hN_int)
    (indicator_one_mul_integrableOn hpart.1 hP_int)

end PartitionAndLoss

/-- Concrete Boolean witness for `BinaryMeasurePartition` and strict Bayes optimality. -/
theorem exists_bayesClassification_witness_bool :
    ∃ (ρ : Measure Bool) (Ω : Set Bool) (N P : Bool → ℝ),
      IsFiniteMeasure ρ ∧ ρ (bayesDecisionBoundary Ω N P (1 / 2)) = 0 ∧
        BinaryMeasurePartition ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (P r))
          ((ρ.restrict Ω).withDensity fun r ↦ ENNReal.ofReal (N r)) Ω
          (optimalBayesPosDomain Ω N P (1 / 2)) (optimalBayesNegDomain Ω N P (1 / 2)) ∧
        bayesClassificationLoss ρ N P (1 / 2)
            (optimalBayesPosDomain Ω N P (1 / 2)) (optimalBayesNegDomain Ω N P (1 / 2)) <
          bayesClassificationLoss ρ N P (1 / 2) Ω ∅ := by
  refine ⟨Measure.dirac true + Measure.dirac false, Set.univ,
    fun b ↦ if b then 2 / 3 else 1 / 3, fun b ↦ if b then 1 / 4 else 3 / 4, inferInstance, ?_⟩
  set ρ : Measure Bool := Measure.dirac true + Measure.dirac false
  set N : Bool → ℝ := fun b ↦ if b then 2 / 3 else 1 / 3
  set P : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  have hint : ∀ f : Bool → ℝ, ∫ b in Set.univ, f b ∂ρ = f true + f false := fun f ↦ by
    rw [Measure.restrict_univ, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
  have hs : ∀ b (f : Bool → ℝ), ∫ x in ({b} : Set Bool), f x ∂ρ = f b := fun b f ↦ by
    rw [← integral_indicator (measurableSet_singleton b), ← setIntegral_univ (μ := ρ), hint]
    cases b <;> simp
  have hN_one : ∫ b in Set.univ, N b ∂ρ = 1 := by rw [hint]; norm_num [N]
  have hP_one : ∫ b in Set.univ, P b ∂ρ = 1 := by rw [hint]; norm_num [P]
  have hρB : ρ (bayesDecisionBoundary Set.univ N P (1 / 2)) = 0 := by
    rw [show bayesDecisionBoundary Set.univ N P (1 / 2) = ∅ by
      ext b; cases b <;> simp [N, P] <;> norm_num, measure_empty]
  have hpart := binaryMeasurePartition_optimalBayesDomains MeasurableSet.univ .of_discrete
    .of_discrete (ae_of_all _ fun b ↦ by cases b <;> norm_num [N])
    (IntegrableOn.of_finite Set.finite_univ) hN_one
    (ae_of_all _ fun b ↦ by cases b <;> norm_num [P])
    (IntegrableOn.of_finite Set.finite_univ) hP_one hρB
  exact ⟨hρB, hpart, by
    rw [bayesClassificationLoss_def, bayesClassificationLoss_def,
      show optimalBayesPosDomain Set.univ N P (1 / 2) = {false} by
        ext b; cases b <;> simp [N, P] <;> norm_num,
      show optimalBayesNegDomain Set.univ N P (1 / 2) = {true} by
        ext b; cases b <;> simp [N, P] <;> norm_num, hs, hs, hN_one]
    simp [N, P]; norm_num⟩

end ProbabilityTheory
