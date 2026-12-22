module

public import PaperLib.Statistics.InferentialModel.Basic
public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import TauCeti.Probability.StochasticOrder.Basic
import TauCeti.Probability.StochasticOrder.Conditional
import TauCeti.Probability.StochasticOrder.Coupling
import TauCeti.Probability.StochasticOrder.Density
import TauCeti.Probability.StochasticOrder.Dispersive
import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Probability.StochasticOrder.Integral
import TauCeti.Probability.StochasticOrder.LikelihoodRatio
import TauCeti.Probability.StochasticOrder.Mixture
import TauCeti.Probability.StochasticOrder.Sequential
import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.StochasticOrder.WeakLimit

/-!
# Stochastic-Dominance Efficiency, Simple Assertions, and Intersection-Hull Reduction

This module develops efficiency, optimality, and focal-set reduction theory for Inferential Models
(IMs) following Martin, Xu, Zhang, and Liu:

1. **First-order stochastic dominance (`ProbabilityTheory.StochasticallyLe`)**: upper-tail measure
   comparison $\mu([z, \infty)) \le \nu([z, \infty))$ on $\mathbb{R}$, bridged on probability laws
   to reversed cumulative distribution function inequalities (`ProbabilityTheory.cdf`) and ordered
   almost-sure couplings (`TauCeti.IsCoupling`) from `TauCeti.Probability.StochasticOrder`.
2. **Stochastic-dominance efficiency, optimal predictive random sets, and simple assertions**:
   upper-tail sample-measure efficiency comparison (`ProbabilityTheory.IsAtLeastAsEfficient`) of
   random beliefs under true parameter laws (bridged on measurable belief maps to pushforward
   `ProbabilityTheory.StochasticallyLe`), optimal admissible predictive random sets
   (`ProbabilityTheory.IsOptimalPRS`), simple assertions (`ProbabilityTheory.IsSimpleAssertion`),
   pointwise belief dominance, and universal $a$-event probability attainment when the support
   contains all assertion events.
3. **Assertion-event hulls and simultaneous intersection-hull reduction**: the assertion-event hull
   closure operator (`ProbabilityTheory.aEventHull`, `ProbabilityTheory.aEventHullClosure`),
   simultaneous two-component intersection hulls (`ProbabilityTheory.interHull`), generated
   assertions (`ProbabilityTheory.IsGeneratedAssertion`), single-assertion and simultaneous
   non-straddling containment equivalences, preconnected topological reduction on disjoint open
   component events, and natural capacity supremum dominance.

## Main declarations

- `ProbabilityTheory.StochasticallyLe`, `ProbabilityTheory.stochasticallyLe_iff_cdf_le`,
  `ProbabilityTheory.exists_isCoupling_ae_fst_le_snd_iff_stochasticallyLe`: first-order stochastic
  dominance on real measures bridged to reversed `cdf` comparison and `TauCeti.IsCoupling`.
- `ProbabilityTheory.IsSimpleAssertion`, `ProbabilityTheory.IsAtLeastAsEfficient`,
  `ProbabilityTheory.isAtLeastAsEfficient_iff_stochasticallyLe_map`,
  `ProbabilityTheory.IsAtLeastAsEfficient.cdf_belief_le`,
  `ProbabilityTheory.IsAtLeastAsEfficient.measureReal_Iic_belief_le`,
  `ProbabilityTheory.IsOptimalPRS`: simple assertions, upper-tail efficiency of predictive random
  sets, pushforward stochastic-dominance equivalence, and optimal admissible predictive random sets.
- `ProbabilityTheory.isAtLeastAsEfficient_of_forall_belief_le`,
  `ProbabilityTheory.belief_eq_measureReal_of_range_aEvent_subset`,
  `ProbabilityTheory.isOptimalPRS_of_range_aEvent_subset`: unconditional pointwise belief dominance
  and optimal predictive random sets attaining the universal $a$-event probability upper bound.
- `ProbabilityTheory.aEventHull`, `ProbabilityTheory.aEventHullClosure`,
  `ProbabilityTheory.interHull`, `ProbabilityTheory.IsGeneratedAssertion`: assertion-event hull
  closure operators, simultaneous intersection hulls, and generated assertions.
- `ProbabilityTheory.aEventHull_inter_subset_aEvent_union_iff`,
  `ProbabilityTheory.interHull_subset_aEvent_iff_of_no_straddle`,
  `ProbabilityTheory.interHull_subset_aEvent_iff_of_isPreconnected`,
  `ProbabilityTheory.sSup_measureReal_le_sSup_image_interHull`: non-straddling and preconnected
  topological intersection-hull reductions and capacity supremum dominance.

## Source correspondence

- — `ProbabilityTheory.StochasticallyLe`,
  `ProbabilityTheory.StochasticallyLe.cdf_le`, `ProbabilityTheory.stochasticallyLe_iff_cdf_le`,
  `ProbabilityTheory.exists_isCoupling_ae_fst_le_snd_iff_stochasticallyLe`,
  `ProbabilityTheory.IsAtLeastAsEfficient`,
  `ProbabilityTheory.isAtLeastAsEfficient_iff_stochasticallyLe_map`,
  `ProbabilityTheory.IsAtLeastAsEfficient.cdf_belief_le`,
  `ProbabilityTheory.IsAtLeastAsEfficient.measureReal_Iic_belief_le`,
  `ProbabilityTheory.IsOptimalPRS`, `ProbabilityTheory.IsSimpleAssertion`
- —
  `ProbabilityTheory.isAtLeastAsEfficient_of_forall_belief_le`,
  `ProbabilityTheory.cdf_belief_le_of_forall_belief_le`,
  `ProbabilityTheory.isSimpleAssertion_of_range_aEvent_subset`,
  `ProbabilityTheory.belief_eq_measureReal_of_range_aEvent_subset`,
  `ProbabilityTheory.isOptimalPRS_of_range_aEvent_subset`
- — `ProbabilityTheory.aEventHull`,
  `ProbabilityTheory.aEventHullClosure`, `ProbabilityTheory.interHull`,
  `ProbabilityTheory.IsGeneratedAssertion`
- — `ProbabilityTheory.subset_aEventHull`,
  `ProbabilityTheory.aEventHull_subset_of_subset`, `ProbabilityTheory.aEventHull_mono`,
  `ProbabilityTheory.aEventHull_aEvent`, `ProbabilityTheory.aEventHull_idem`,
  `ProbabilityTheory.subset_interHull`, `ProbabilityTheory.interHull_mono`,
  `ProbabilityTheory.isNestedFamily_image_interHull`,
  `ProbabilityTheory.aEventHull_inter_subset_aEvent_union_iff`,
  `ProbabilityTheory.interHull_subset_aEvent_iff_of_no_straddle`,
  `ProbabilityTheory.interHull_subset_aEvent_iff_of_isPreconnected`,
  `ProbabilityTheory.sSup_measureReal_le_sSup_image_interHull`
-/

@[expose] public section

namespace ProbabilityTheory

section StochasticDominance

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- A measure $\mu$ on $\mathbb{R}$ is stochastically dominated in first order by $\nu$
(equivalently, $\nu$ first-order stochastically dominates $\mu$) if
$\mu([z, \infty)) \le \nu([z, \infty))$ for every threshold $z \in \mathbb{R}$. -/
def StochasticallyLe (μ ν : Measure ℝ) : Prop :=
  ∀ z : ℝ, μ (Ici z) ≤ ν (Ici z)

/-- Definitional unfolding of `ProbabilityTheory.StochasticallyLe`. -/
lemma stochasticallyLe_def (μ ν : Measure ℝ) :
    StochasticallyLe μ ν = ∀ z : ℝ, μ (Ici z) ≤ ν (Ici z) := rfl

/-- Upper-tail characterization of `ProbabilityTheory.StochasticallyLe`. -/
@[simp, grind =] lemma stochasticallyLe_iff {μ ν : Measure ℝ} :
    StochasticallyLe μ ν ↔ ∀ z : ℝ, μ (Ici z) ≤ ν (Ici z) := Iff.rfl

/-- First-order stochastic dominance on real measures is reflexive. -/
lemma StochasticallyLe.refl (μ : Measure ℝ) : StochasticallyLe μ μ :=
  fun _ ↦ le_rfl

/-- First-order stochastic dominance on real measures is transitive. -/
lemma StochasticallyLe.trans {μ ν ρ : Measure ℝ} (hμν : StochasticallyLe μ ν)
    (hνρ : StochasticallyLe ν ρ) : StochasticallyLe μ ρ :=
  fun z ↦ (hμν z).trans (hνρ z)

private lemma iInter_Iio_add_inv_succ (z : ℝ) :
    (⋂ n : ℕ, Iio (z + 1 / ((n : ℝ) + 1))) = Iic z := by
  ext x
  simp only [mem_iInter, mem_Iio, mem_Iic]
  refine ⟨fun hx ↦ le_of_not_gt fun hzx ↦ ?_,
    fun hxz n ↦ lt_of_le_of_lt hxz (lt_add_of_pos_right z (by positivity))⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - z))
  have hlt : 1 / ((n : ℝ) + 1) < x - z :=
    (one_div_lt (by positivity) (sub_pos.mpr hzx)).mpr (hn.trans (lt_add_one (n : ℝ)))
  linarith [hx n]

private lemma iInter_Ioi_sub_inv_succ (z : ℝ) :
    (⋂ n : ℕ, Ioi (z - 1 / ((n : ℝ) + 1))) = Ici z := by
  ext x
  simp only [mem_iInter, mem_Ioi, mem_Ici]
  refine ⟨fun hx ↦ le_of_not_gt fun hxz ↦ ?_,
    fun hzx n ↦ lt_of_lt_of_le (sub_lt_self z (by positivity)) hzx⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (z - x))
  have hlt : 1 / ((n : ℝ) + 1) < z - x :=
    (one_div_lt (by positivity) (sub_pos.mpr hxz)).mpr (hn.trans (lt_add_one (n : ℝ)))
  linarith [hx n]

/-- For probability measures $\mu$ and $\nu$ on $\mathbb{R}$, first-order stochastic dominance
`StochasticallyLe μ ν` implies the reversed cumulative distribution function inequality
$\mathrm{cdf}\,\nu(z) \le \mathrm{cdf}\,\mu(z)$ for every $z \in \mathbb{R}$. -/
theorem StochasticallyLe.cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : StochasticallyLe μ ν) (z : ℝ) :
    cdf ν z ≤ cdf μ z := by
  let s : ℕ → Set ℝ := fun n ↦ Iio (z + 1 / ((n : ℝ) + 1))
  have hs_anti : Antitone s := fun m n hmn ↦ Iio_subset_Iio <|
    add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) z
  have hs_meas : ∀ n, NullMeasurableSet (s n) μ := fun _ ↦ measurableSet_Iio.nullMeasurableSet
  have hs_meas' : ∀ n, NullMeasurableSet (s n) ν := fun _ ↦ measurableSet_Iio.nullMeasurableSet
  have hstep : ∀ n, ν (s n) ≤ μ (s n) := fun n ↦ by
    let w : ℝ := z + 1 / ((n : ℝ) + 1)
    have hcompl_μ : μ (s n) = 1 - μ (Ici w) := by
      change μ (Iio w) = 1 - μ (Ici w)
      rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    have hcompl_ν : ν (s n) = 1 - ν (Ici w) := by
      change ν (Iio w) = 1 - ν (Ici w)
      rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    rw [hcompl_ν, hcompl_μ]
    exact tsub_le_tsub_left (h w) 1
  have hlim_ν := tendsto_measure_iInter_atTop hs_meas' hs_anti ⟨0, measure_ne_top ν _⟩
  have hlim_μ := tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top μ _⟩
  have hIic : ν (Iic z) ≤ μ (Iic z) := by
    rw [← iInter_Iio_add_inv_succ z]
    exact le_of_tendsto_of_tendsto hlim_ν hlim_μ (Eventually.of_forall hstep)
  rw [cdf_eq_real, cdf_eq_real]
  exact ENNReal.toReal_mono (measure_ne_top μ _) hIic

/-- For probability measures $\mu$ and $\nu$ on $\mathbb{R}$, first-order stochastic dominance
`StochasticallyLe μ ν` is equivalent to reversed pointwise comparison of cumulative distribution
functions $\forall z \in \mathbb{R}, \mathrm{cdf}\,\nu(z) \le \mathrm{cdf}\,\mu(z)$. -/
theorem stochasticallyLe_iff_cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    StochasticallyLe μ ν ↔ ∀ z : ℝ, cdf ν z ≤ cdf μ z := by
  refine ⟨fun h z ↦ h.cdf_le z, fun hcdf z ↦ ?_⟩
  let t : ℕ → Set ℝ := fun n ↦ Ioi (z - 1 / ((n : ℝ) + 1))
  have ht_anti : Antitone t := fun m n hmn ↦ Ioi_subset_Ioi <|
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) z
  have ht_meas : ∀ n, NullMeasurableSet (t n) μ := fun _ ↦ measurableSet_Ioi.nullMeasurableSet
  have ht_meas' : ∀ n, NullMeasurableSet (t n) ν := fun _ ↦ measurableSet_Ioi.nullMeasurableSet
  have hstep : ∀ n, μ (t n) ≤ ν (t n) := fun n ↦ by
    let w : ℝ := z - 1 / ((n : ℝ) + 1)
    have hIic : ν (Iic w) ≤ μ (Iic w) := by
      rw [← ofReal_cdf ν w, ← ofReal_cdf μ w]
      exact ENNReal.ofReal_le_ofReal (hcdf w)
    have hcompl_μ : μ (t n) = 1 - μ (Iic w) := by
      change μ (Ioi w) = 1 - μ (Iic w)
      rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    have hcompl_ν : ν (t n) = 1 - ν (Iic w) := by
      change ν (Ioi w) = 1 - ν (Iic w)
      rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    rw [hcompl_μ, hcompl_ν]
    exact tsub_le_tsub_left hIic 1
  have hlim_μ := tendsto_measure_iInter_atTop ht_meas ht_anti ⟨0, measure_ne_top μ _⟩
  have hlim_ν := tendsto_measure_iInter_atTop ht_meas' ht_anti ⟨0, measure_ne_top ν _⟩
  rw [← iInter_Ioi_sub_inv_succ z]
  exact le_of_tendsto_of_tendsto hlim_μ hlim_ν (Eventually.of_forall hstep)

/-- Antisymmetry of first-order stochastic dominance on real probability measures. -/
theorem StochasticallyLe.eq_of_antisymm {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : StochasticallyLe μ ν) (hνμ : StochasticallyLe ν μ) :
    μ = ν :=
  Measure.eq_of_cdf_le_cdf_le μ ν hμν.cdf_le hνμ.cdf_le

/-- Strassen–quantile coupling characterization of `StochasticallyLe`: two real probability laws
satisfy `StochasticallyLe μ ν` if and only if they admit a `TauCeti.IsCoupling` supported almost
surely on ordered pairs $\{(x, y) \in \mathbb{R}^2 \mid x \le y\}$. -/
theorem exists_isCoupling_ae_fst_le_snd_iff_stochasticallyLe (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.1 ≤ z.2) ↔
      StochasticallyLe μ ν :=
  (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).trans stochasticallyLe_iff_cdf_le.symm

/-- There exist distinct real probability measures related by first-order stochastic dominance. -/
theorem exists_stochasticallyLe :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≠ ν ∧ StochasticallyLe μ ν := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance, fun heq ↦ ?_, fun z ↦ ?_⟩
  · have h1 : (Measure.dirac (0 : ℝ)) {0} = (Measure.dirac (1 : ℝ)) {0} := by rw [heq]
    simp at h1
  · rw [Measure.dirac_apply' 0 measurableSet_Ici, Measure.dirac_apply' 1 measurableSet_Ici]
    by_cases hz : z ≤ 0
    · have hz1 : z ≤ 1 := hz.trans zero_le_one
      rw [indicator_of_mem (mem_Ici.mpr hz), indicator_of_mem (mem_Ici.mpr hz1)]
      simp
    · rw [indicator_of_notMem (by simpa using hz)]
      simp

/-- There exist real probability measures for which first-order stochastic dominance fails. -/
theorem exists_not_stochasticallyLe :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ StochasticallyLe μ ν := by
  refine ⟨Measure.dirac 1, Measure.dirac 0, inferInstance, inferInstance, fun h ↦ ?_⟩
  have h1 := h 1
  rw [Measure.dirac_apply' 1 measurableSet_Ici, Measure.dirac_apply' 0 measurableSet_Ici,
    indicator_of_mem (mem_Ici.mpr le_rfl),
    indicator_of_notMem (by norm_num : (0 : ℝ) ∉ Ici (1 : ℝ))] at h1
  exact one_ne_zero (le_bot_iff.mp h1)

end StochasticDominance

section EfficiencyAndSimpleAssertions

open MeasureTheory Set

/-- An assertion $A \subseteq \mathrm{Param}$ is simple with respect to a focal map $\Theta$ if
the family of $a$-events $\{U_A(x) \mid x \in \mathrm{Sample}\}$ is nested. -/
def IsSimpleAssertion {Sample Param Aux : Type*} (Θ : Sample → Aux → Set Param)
    (A : Set Param) : Prop :=
  IsNestedFamily (range (aEvent Θ A))

/-- Nested-family characterization of `ProbabilityTheory.IsSimpleAssertion`. -/
@[simp, grind =] lemma isSimpleAssertion_iff {Sample Param Aux : Type*}
    {Θ : Sample → Aux → Set Param} {A : Set Param} :
    IsSimpleAssertion Θ A ↔ IsNestedFamily (range (aEvent Θ A)) := Iff.rfl

/-- Any assertion whose $a$-events all belong to a nested family $\mathbb{S}$ is simple. -/
theorem isSimpleAssertion_of_range_aEvent_subset {Sample Param Aux : Type*}
    {Θ : Sample → Aux → Set Param} {A : Set Param} {𝕊 : Set (Set Aux)}
    (h𝕊 : IsNestedFamily 𝕊) (hrange : range (aEvent Θ A) ⊆ 𝕊) :
    IsSimpleAssertion Θ A :=
  isSimpleAssertion_iff.mpr (h𝕊.mono hrange)

/-- There exist a focal map and a nonempty parameter assertion on `ℝ` that is simple. -/
theorem exists_isSimpleAssertion :
    ∃ (Θ : ℝ → ℝ → Set ℝ) (A : Set ℝ), A.Nonempty ∧ IsSimpleAssertion Θ A := by
  refine ⟨pivotalFocalSet (fun x u ↦ x - u), Ioi 0, ⟨1, by simp⟩, ?_⟩
  rw [isSimpleAssertion_iff, isNestedFamily_iff]
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  simp only [aEvent_pivotalFocalSet, mem_Ioi, sub_pos]
  exact (le_total x₁ x₂).imp (fun h _ hu ↦ lt_of_lt_of_le hu h)
    (fun h _ hu ↦ lt_of_lt_of_le hu h)

/-- There exist a focal map and a parameter assertion on `ℝ` that is not simple. -/
theorem exists_not_isSimpleAssertion :
    ∃ (Θ : ℝ → ℝ → Set ℝ) (A : Set ℝ), ¬ IsSimpleAssertion Θ A := by
  refine ⟨pivotalFocalSet (fun x u ↦ x - u), {0}ᶜ, fun h ↦ ?_⟩
  rw [isSimpleAssertion_iff, isNestedFamily_iff] at h
  rcases h _ ⟨0, rfl⟩ _ ⟨1, rfl⟩ with h01 | h10
  · have h1 := h01 (by simp : (1 : ℝ) ∈ aEvent (pivotalFocalSet fun x u : ℝ ↦ x - u) {0}ᶜ 0)
    simp at h1
  · have h0 := h10 (by simp : (0 : ℝ) ∈ aEvent (pivotalFocalSet fun x u : ℝ ↦ x - u) {0}ᶜ 1)
    simp at h0

/-- A predictive random set $\mathcal{S}$ on $(\Omega, P_\Omega)$ is at least as efficient as
$\mathcal{S}'$ on $(\Omega', P_{\Omega'})$ for assertion $A$ under sampling family $P_X$ and focal
map $\Theta$ if for every true parameter $\theta \in A$ and threshold $z \in \mathbb{R}$,
$P_X(\theta)(\{x \mid z \le \mathrm{bel}_x(A; \mathcal{S}')\}) \le
P_X(\theta)(\{x \mid z \le \mathrm{bel}_x(A; \mathcal{S})\})$. -/
def IsAtLeastAsEfficient {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ : Sample → Aux → Set Param) (A : Set Param)
    (P_Ω : Measure Ω) (S : PredictiveRandomSet Ω Aux)
    (P_Ω' : Measure Ω') (S' : PredictiveRandomSet Ω' Aux) : Prop :=
  ∀ θ ∈ A, ∀ z : ℝ,
    (P_X θ) {x : Sample | z ≤ belief P_Ω' Θ S' A x} ≤
      (P_X θ) {x : Sample | z ≤ belief P_Ω Θ S A x}

/-- Definitional unfolding of `ProbabilityTheory.IsAtLeastAsEfficient`. -/
lemma isAtLeastAsEfficient_def {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ : Sample → Aux → Set Param) (A : Set Param)
    (P_Ω : Measure Ω) (S : PredictiveRandomSet Ω Aux)
    (P_Ω' : Measure Ω') (S' : PredictiveRandomSet Ω' Aux) :
    IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω' S' =
      ∀ θ ∈ A, ∀ z : ℝ,
        (P_X θ) {x : Sample | z ≤ belief P_Ω' Θ S' A x} ≤
          (P_X θ) {x : Sample | z ≤ belief P_Ω Θ S A x} := rfl

/-- Upper-tail belief characterization of `ProbabilityTheory.IsAtLeastAsEfficient`. -/
@[simp, grind =] lemma isAtLeastAsEfficient_iff {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {P_Ω : Measure Ω} {S : PredictiveRandomSet Ω Aux}
    {P_Ω' : Measure Ω'} {S' : PredictiveRandomSet Ω' Aux} :
    IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω' S' ↔
      ∀ θ ∈ A, ∀ z : ℝ,
        (P_X θ) {x : Sample | z ≤ belief P_Ω' Θ S' A x} ≤
          (P_X θ) {x : Sample | z ≤ belief P_Ω Θ S A x} := Iff.rfl

/-- Reflexivity of stochastic-dominance efficiency `IsAtLeastAsEfficient`. -/
lemma IsAtLeastAsEfficient.refl {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ : Sample → Aux → Set Param) (A : Set Param)
    (P_Ω : Measure Ω) (S : PredictiveRandomSet Ω Aux) :
    IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω S :=
  fun _ _ _ ↦ le_rfl

/-- Transitivity of stochastic-dominance efficiency `IsAtLeastAsEfficient`. -/
lemma IsAtLeastAsEfficient.trans {Ω Ω' Ω'' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω''] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {P_Ω : Measure Ω} {S : PredictiveRandomSet Ω Aux}
    {P_Ω' : Measure Ω'} {S' : PredictiveRandomSet Ω' Aux}
    {P_Ω'' : Measure Ω''} {S'' : PredictiveRandomSet Ω'' Aux}
    (h₁ : IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω' S')
    (h₂ : IsAtLeastAsEfficient P_X Θ A P_Ω' S' P_Ω'' S'') :
    IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω'' S'' :=
  fun θ hθ z ↦ (h₂ θ hθ z).trans (h₁ θ hθ z)

/-- When both belief maps are measurable, `IsAtLeastAsEfficient` is equivalent to first-order
stochastic dominance of the pushforward belief laws under $P_X(\theta)$ for every $\theta \in A$. -/
theorem isAtLeastAsEfficient_iff_stochasticallyLe_map {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {P_Ω : Measure Ω} {S : PredictiveRandomSet Ω Aux}
    {P_Ω' : Measure Ω'} {S' : PredictiveRandomSet Ω' Aux}
    (hm : Measurable (belief P_Ω Θ S A)) (hm' : Measurable (belief P_Ω' Θ S' A)) :
    IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω' S' ↔
      ∀ θ ∈ A, StochasticallyLe
        ((P_X θ).map (belief P_Ω' Θ S' A)) ((P_X θ).map (belief P_Ω Θ S A)) := by
  simp only [isAtLeastAsEfficient_iff, stochasticallyLe_iff]
  refine forall₂_congr fun θ _ ↦ forall_congr' fun z ↦ ?_
  rw [Measure.map_apply hm' measurableSet_Ici, Measure.map_apply hm measurableSet_Ici]
  rfl

/-- Under a sampling probability measure $P_X(\theta)$ at $\theta \in A$ and measurable belief
maps, `IsAtLeastAsEfficient` implies the reversed cumulative distribution function inequality
$\mathrm{cdf}(P_X(\theta) \circ \mathrm{bel}_\bullet(A; \mathcal{S})^{-1})(z) \le
\mathrm{cdf}(P_X(\theta) \circ \mathrm{bel}_\bullet(A; \mathcal{S}')^{-1})(z)$ for all
$z \in \mathbb{R}$. -/
theorem IsAtLeastAsEfficient.cdf_belief_le {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {P_Ω : Measure Ω} {S : PredictiveRandomSet Ω Aux}
    {P_Ω' : Measure Ω'} {S' : PredictiveRandomSet Ω' Aux}
    (h : IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω' S') {θ : Param} (hθ : θ ∈ A)
    [IsProbabilityMeasure (P_X θ)] (hm : Measurable (belief P_Ω Θ S A))
    (hm' : Measurable (belief P_Ω' Θ S' A)) (z : ℝ) :
    cdf ((P_X θ).map (belief P_Ω Θ S A)) z ≤
      cdf ((P_X θ).map (belief P_Ω' Θ S' A)) z :=
  ((isAtLeastAsEfficient_iff_stochasticallyLe_map hm hm').mp h θ hθ).cdf_le z

/-- Under a sampling probability measure $P_X(\theta)$ at $\theta \in A$ and measurable belief
maps, `IsAtLeastAsEfficient` implies lower-tail probability dominance
$P_X(\theta)(\{x \mid \mathrm{bel}_x(A; \mathcal{S}) \le z\}) \le
P_X(\theta)(\{x \mid \mathrm{bel}_x(A; \mathcal{S}') \le z\})$ for every $z \in \mathbb{R}$. -/
theorem IsAtLeastAsEfficient.measureReal_Iic_belief_le {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {P_Ω : Measure Ω} {S : PredictiveRandomSet Ω Aux}
    {P_Ω' : Measure Ω'} {S' : PredictiveRandomSet Ω' Aux}
    (h : IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω' S') {θ : Param} (hθ : θ ∈ A)
    [IsProbabilityMeasure (P_X θ)] (hm : Measurable (belief P_Ω Θ S A))
    (hm' : Measurable (belief P_Ω' Θ S' A)) (z : ℝ) :
    (P_X θ).real {x : Sample | belief P_Ω Θ S A x ≤ z} ≤
      (P_X θ).real {x : Sample | belief P_Ω' Θ S' A x ≤ z} := by
  have hcdf := h.cdf_belief_le hθ hm hm' z
  rwa [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
    map_measureReal_apply hm' measurableSet_Iic] at hcdf

/-- A predictive random set $\mathcal{S}$ on $(\Omega, P_\Omega)$ is optimal for assertion $A$
relative to sampling family $P_X$ and auxiliary measure $P_U$ if $\mathcal{S}$ is admissible
relative to $P_U$ and is at least as efficient for $A$ as every admissible predictive random set
$\mathcal{S}'$ on $(\Omega, P_\Omega)$ relative to $P_U$. -/
def IsOptimalPRS {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] [MeasurableSpace Aux]
    (P_X : Param → Measure Sample) (P_Ω : Measure Ω) (P_U : Measure Aux)
    (Θ : Sample → Aux → Set Param) (A : Set Param) (S : PredictiveRandomSet Ω Aux) : Prop :=
  IsAdmissiblePRS P_Ω P_U S ∧
    ∀ S' : PredictiveRandomSet Ω Aux, IsAdmissiblePRS P_Ω P_U S' →
      IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω S'

/-- Definitional unfolding of `ProbabilityTheory.IsOptimalPRS`. -/
lemma isOptimalPRS_def {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] [MeasurableSpace Aux]
    (P_X : Param → Measure Sample) (P_Ω : Measure Ω) (P_U : Measure Aux)
    (Θ : Sample → Aux → Set Param) (A : Set Param) (S : PredictiveRandomSet Ω Aux) :
    IsOptimalPRS P_X P_Ω P_U Θ A S =
      (IsAdmissiblePRS P_Ω P_U S ∧
        ∀ S' : PredictiveRandomSet Ω Aux, IsAdmissiblePRS P_Ω P_U S' →
          IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω S') := rfl

/-- Characterization of `ProbabilityTheory.IsOptimalPRS` by admissibility and universal efficiency
dominance over admissible competitors. -/
@[simp, grind =] lemma isOptimalPRS_iff {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] [MeasurableSpace Aux]
    {P_X : Param → Measure Sample} {P_Ω : Measure Ω} {P_U : Measure Aux}
    {Θ : Sample → Aux → Set Param} {A : Set Param} {S : PredictiveRandomSet Ω Aux} :
    IsOptimalPRS P_X P_Ω P_U Θ A S ↔
      IsAdmissiblePRS P_Ω P_U S ∧
        ∀ S' : PredictiveRandomSet Ω Aux, IsAdmissiblePRS P_Ω P_U S' →
          IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω S' := Iff.rfl

/-- An optimal predictive random set is admissible relative to `P_U`. -/
lemma IsOptimalPRS.isAdmissiblePRS {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] [MeasurableSpace Aux]
    {P_X : Param → Measure Sample} {P_Ω : Measure Ω} {P_U : Measure Aux}
    {Θ : Sample → Aux → Set Param} {A : Set Param} {S : PredictiveRandomSet Ω Aux}
    (h : IsOptimalPRS P_X P_Ω P_U Θ A S) : IsAdmissiblePRS P_Ω P_U S := h.1

/-- An optimal predictive random set is at least as efficient as every admissible competitor. -/
lemma IsOptimalPRS.isAtLeastAsEfficient {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] [MeasurableSpace Aux]
    {P_X : Param → Measure Sample} {P_Ω : Measure Ω} {P_U : Measure Aux}
    {Θ : Sample → Aux → Set Param} {A : Set Param} {S S' : PredictiveRandomSet Ω Aux}
    (h : IsOptimalPRS P_X P_Ω P_U Θ A S) (hS' : IsAdmissiblePRS P_Ω P_U S') :
    IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω S' :=
  h.2 S' hS'

/-- Pointwise dominance of belief functions across all samples $x$ implies stochastic-dominance
efficiency (`IsAtLeastAsEfficient`). -/
theorem isAtLeastAsEfficient_of_forall_belief_le {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ : Sample → Aux → Set Param) (A : Set Param)
    {P_Ω : Measure Ω} {S : PredictiveRandomSet Ω Aux}
    {P_Ω' : Measure Ω'} {S' : PredictiveRandomSet Ω' Aux}
    (hle : ∀ x, belief P_Ω' Θ S' A x ≤ belief P_Ω Θ S A x) :
    IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω' S' :=
  fun _ _ _ ↦ measure_mono fun x hx ↦ mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx).trans (hle x))

/-- Under a sampling probability measure $P_X(\theta)$, pointwise dominance of measurable belief
functions implies the reversed cumulative distribution function inequality for all
$z \in \mathbb{R}$. -/
theorem cdf_belief_le_of_forall_belief_le {Ω Ω' Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ : Sample → Aux → Set Param) (A : Set Param)
    {P_Ω : Measure Ω} {S : PredictiveRandomSet Ω Aux}
    {P_Ω' : Measure Ω'} {S' : PredictiveRandomSet Ω' Aux}
    (θ : Param) [IsProbabilityMeasure (P_X θ)]
    (hm : Measurable (belief P_Ω Θ S A)) (hm' : Measurable (belief P_Ω' Θ S' A))
    (hle : ∀ x, belief P_Ω' Θ S' A x ≤ belief P_Ω Θ S A x) (z : ℝ) :
    cdf ((P_X θ).map (belief P_Ω Θ S A)) z ≤
      cdf ((P_X θ).map (belief P_Ω' Θ S' A)) z := by
  have hstoch : StochasticallyLe
      ((P_X θ).map (belief P_Ω' Θ S' A)) ((P_X θ).map (belief P_Ω Θ S A)) := fun w ↦ by
    rw [Measure.map_apply hm' measurableSet_Ici, Measure.map_apply hm measurableSet_Ici]
    exact measure_mono fun x hx ↦ mem_Ici.mpr ((mem_Ici.mp hx).trans (hle x))
  exact hstoch.cdf_le z

/-- There exist sampling and auxiliary probability measures, a focal map, a nonempty assertion, and
distinct predictive random sets on `Fin 2` related by stochastic-dominance efficiency. -/
theorem exists_isAtLeastAsEfficient :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (Θ : Fin 2 → Fin 2 → Set (Fin 2)) (A : Set (Fin 2))
      (P_Ω : Measure (Fin 2)) (S S' : PredictiveRandomSet (Fin 2) (Fin 2)),
      IsProbabilityMeasure P_Ω ∧ A.Nonempty ∧ S ≠ S' ∧
        IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω S' := by
  refine ⟨fun θ ↦ Measure.dirac θ, pivotalFocalSet (fun x _ ↦ x), {0}, Measure.dirac 0,
    ⟨fun _ ↦ {0}, {∅, {0}, univ}⟩, ⟨fun _ ↦ univ, {∅, univ}⟩, inferInstance, ⟨0, rfl⟩,
    fun heq ↦ ?_, isAtLeastAsEfficient_of_forall_belief_le _ _ _ fun x ↦ ?_⟩
  · have h0 : ({0} : Set (Fin 2)) = univ := congrFun (congrArg PredictiveRandomSet.carrier heq) 0
    exact one_ne_zero (mem_singleton_iff.mp (h0.symm ▸ mem_univ 1))
  · rw [belief_apply, belief_apply]
    exact measureReal_mono fun _ hω ↦ (subset_univ _).trans hω

/-- There exist sampling and auxiliary probability measures, a focal map, an assertion, and
predictive random sets on `Fin 2` for which stochastic-dominance efficiency fails. -/
theorem exists_not_isAtLeastAsEfficient :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (Θ : Fin 2 → Fin 2 → Set (Fin 2)) (A : Set (Fin 2))
      (P_Ω : Measure (Fin 2)) (S S' : PredictiveRandomSet (Fin 2) (Fin 2)),
      IsProbabilityMeasure P_Ω ∧ ¬ IsAtLeastAsEfficient P_X Θ A P_Ω S P_Ω S' := by
  refine ⟨fun θ ↦ Measure.dirac θ, pivotalFocalSet (fun x u ↦ x + u), {0}, Measure.dirac 0,
    ⟨fun _ ↦ univ, {∅, univ}⟩, ⟨fun _ ↦ {0}, {∅, {0}, univ}⟩, inferInstance, fun h ↦ ?_⟩
  have hle := h 0 (mem_singleton 0) (1 / 2)
  rw [Measure.dirac_apply' 0 .of_discrete, Measure.dirac_apply' 0 .of_discrete] at hle
  have hbelS : belief (Measure.dirac (0 : Fin 2)) (pivotalFocalSet fun x u : Fin 2 ↦ x + u)
      ⟨fun _ ↦ univ, {∅, univ}⟩ {0} 0 = 0 := by
    rw [belief_apply]
    have hempty : {ω : Fin 2 | (univ : Set (Fin 2)) ⊆
        aEvent (pivotalFocalSet fun x u : Fin 2 ↦ x + u) {0} 0} = ∅ :=
      eq_empty_of_forall_notMem fun _ hsub ↦ by
        have h1 := hsub (mem_univ (1 : Fin 2)); simp at h1
    rw [hempty, measureReal_empty]
  have hbelS' : belief (Measure.dirac (0 : Fin 2)) (pivotalFocalSet fun x u : Fin 2 ↦ x + u)
      ⟨fun _ ↦ {0}, {∅, {0}, univ}⟩ {0} 0 = 1 := by
    rw [belief_apply]
    have huniv : {ω : Fin 2 | ({0} : Set (Fin 2)) ⊆
        aEvent (pivotalFocalSet fun x u : Fin 2 ↦ x + u) {0} 0} = univ := by ext ω; simp
    rw [huniv]; simp
  have hmem' : (0 : Fin 2) ∈
      {x : Fin 2 | 1 / 2 ≤ belief (Measure.dirac (0 : Fin 2))
        (pivotalFocalSet fun x u : Fin 2 ↦ x + u) ⟨fun _ ↦ {0}, {∅, {0}, univ}⟩ {0} x} := by
    rw [mem_ofPred_eq, hbelS']; norm_num
  have hnmem : (0 : Fin 2) ∉
      {x : Fin 2 | 1 / 2 ≤ belief (Measure.dirac (0 : Fin 2))
        (pivotalFocalSet fun x u : Fin 2 ↦ x + u) ⟨fun _ ↦ univ, {∅, univ}⟩ {0} x} := by
    rw [mem_ofPred_eq, hbelS]; norm_num
  rw [indicator_of_mem hmem', indicator_of_notMem hnmem] at hle
  exact one_ne_zero (le_bot_iff.mp hle)

/-- **Optimal Simple Assertion Belief Attainment**: if an admissible predictive random set
$\mathcal{S}$ relative to a finite auxiliary measure $P_U$ includes every $a$-event $U_A(x)$ in its
support, then $\mathrm{bel}_x(A; \mathcal{S}) = P_U(U_A(x))$ for every sample $x$, attaining the
universal upper bound across all admissible predictive random sets. -/
theorem belief_eq_measureReal_of_range_aEvent_subset {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Aux] {P_Ω : Measure Ω} {P_U : Measure Aux}
    [IsFiniteMeasure P_U] {S : PredictiveRandomSet Ω Aux} (hS : IsAdmissiblePRS P_Ω P_U S)
    (Θ : Sample → Aux → Set Param) (A : Set Param) (hrange : range (aEvent Θ A) ⊆ S.support)
    (x : Sample) :
    belief P_Ω Θ S A x = P_U.real (aEvent Θ A x) :=
  le_antisymm (hS.belief_le_measureReal_aEvent Θ A x) <| by
    rw [hS.belief_eq_sSup]
    exact le_csSup (bddAbove_measureReal_image_subset P_U S.support (aEvent Θ A x))
      ⟨aEvent Θ A x, ⟨hrange (mem_range_self x), Subset.rfl⟩, rfl⟩

/-- **Optimal Simple Assertion Theorem**: under a finite auxiliary measure $P_U$, any admissible
predictive random set whose support contains `range (aEvent Θ A)` is optimal (`IsOptimalPRS`) for
assertion $A$. -/
theorem isOptimalPRS_of_range_aEvent_subset {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample] [MeasurableSpace Aux]
    (P_X : Param → Measure Sample) {P_Ω : Measure Ω} {P_U : Measure Aux}
    [IsFiniteMeasure P_U] {S : PredictiveRandomSet Ω Aux} (hS : IsAdmissiblePRS P_Ω P_U S)
    (Θ : Sample → Aux → Set Param) (A : Set Param) (hrange : range (aEvent Θ A) ⊆ S.support) :
    IsOptimalPRS P_X P_Ω P_U Θ A S :=
  ⟨hS, fun _ hS' ↦ isAtLeastAsEfficient_of_forall_belief_le P_X Θ A fun x ↦ by
    rw [belief_eq_measureReal_of_range_aEvent_subset hS Θ A hrange x]
    exact hS'.belief_le_measureReal_aEvent Θ A x⟩

/-- There exist sampling and auxiliary probability measures, a focal map, a nonempty assertion, and
an optimal predictive random set on `ℝ`. -/
theorem exists_isOptimalPRS :
    ∃ (P_X : ℝ → Measure ℝ) (P_U : Measure ℝ) (Θ : ℝ → ℝ → Set ℝ)
      (A : Set ℝ) (S : PredictiveRandomSet ℝ ℝ),
      IsProbabilityMeasure P_U ∧ A.Nonempty ∧ IsOptimalPRS P_X P_U P_U Θ A S := by
  let P_U : Measure ℝ := Measure.dirac 0
  let Θ : ℝ → ℝ → Set ℝ := pivotalFocalSet (fun x u ↦ x - u)
  refine ⟨fun θ ↦ Measure.dirac θ, P_U, Θ, Ici 0, sublevelPRS id, inferInstance,
    ⟨0, mem_Ici.mpr le_rfl⟩, ?_⟩
  have hadm := isAdmissiblePRS_sublevelPRS P_U measurable_id
  have hrange : range (aEvent Θ (Ici 0)) ⊆ (sublevelPRS id).support := by
    rintro _ ⟨x, rfl⟩
    rw [sublevelPRS_support, mem_sublevelSupport_iff]
    exact Or.inr (Or.inr ⟨x, by ext u; simp [Θ, sub_nonneg]⟩)
  exact isOptimalPRS_of_range_aEvent_subset _ hadm Θ (Ici 0) hrange

/-- There exist sampling and auxiliary probability measures, a focal map, a nonempty assertion, and
an admissible predictive random set on `ℝ` that is not optimal. -/
theorem exists_not_isOptimalPRS :
    ∃ (P_X : ℝ → Measure ℝ) (P_U : Measure ℝ) (Θ : ℝ → ℝ → Set ℝ)
      (A : Set ℝ) (S : PredictiveRandomSet ℝ ℝ),
      IsProbabilityMeasure P_U ∧ A.Nonempty ∧ IsAdmissiblePRS P_U P_U S ∧
        ¬ IsOptimalPRS P_X P_U P_U Θ A S := by
  let P_U : Measure ℝ := Measure.dirac 0
  let Θ : ℝ → ℝ → Set ℝ := pivotalFocalSet (fun x u ↦ x - u)
  let S : PredictiveRandomSet ℝ ℝ := sublevelPRS (fun _ ↦ (0 : ℝ))
  let S' : PredictiveRandomSet ℝ ℝ := sublevelPRS id
  have hadm : IsAdmissiblePRS P_U P_U S := isAdmissiblePRS_sublevelPRS P_U measurable_const
  have hadm' : IsAdmissiblePRS P_U P_U S' := isAdmissiblePRS_sublevelPRS P_U measurable_id
  refine ⟨fun θ ↦ Measure.dirac θ, P_U, Θ, Ici 0, S, inferInstance,
    ⟨0, mem_Ici.mpr le_rfl⟩, hadm, fun hopt ↦ ?_⟩
  have hrange' : range (aEvent Θ (Ici 0)) ⊆ S'.support := by
    rintro _ ⟨x, rfl⟩
    rw [sublevelPRS_support, mem_sublevelSupport_iff]
    exact Or.inr (Or.inr ⟨x, by ext u; simp [Θ, sub_nonneg]⟩)
  have hmem' : (0 : ℝ) ∈ {x : ℝ | 1 / 2 ≤ belief P_U Θ S' (Ici 0) x} := by
    rw [mem_ofPred_eq, belief_eq_measureReal_of_range_aEvent_subset hadm' Θ (Ici 0) hrange' 0]
    have haev : aEvent Θ (Ici 0) 0 = Iic 0 := by ext u; simp [Θ]
    rw [haev, measureReal_def, Measure.dirac_apply_of_mem (mem_Iic.mpr le_rfl)]
    norm_num
  have hemptyS : {x : ℝ | 1 / 2 ≤ belief P_U Θ S (Ici 0) x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ by
      rw [mem_ofPred_eq, belief_apply] at hx
      have hempty : {u : ℝ | S.carrier u ⊆ aEvent Θ (Ici 0) x} = ∅ :=
        eq_empty_of_forall_notMem fun u hsub ↦ by
          have hx1 := hsub (by simp [S] : x + 1 ∈ S.carrier u)
          simp [Θ] at hx1
          linarith
      rw [hempty, measureReal_empty] at hx
      linarith
  have hle := hopt.isAtLeastAsEfficient hadm' 0 (mem_Ici.mpr le_rfl) (1 / 2)
  rw [Measure.dirac_apply_of_mem hmem', hemptyS, measure_empty] at hle
  exact one_ne_zero (le_bot_iff.mp hle)

end EfficiencyAndSimpleAssertions

section IntersectionHullReduction

open MeasureTheory Set

/-- The assertion-event hull $\bigcap \{U_B(y) \mid y \in \mathrm{Sample}, T \subseteq U_B(y)\}$
generated by enclosing an auxiliary subset $T \subseteq \mathrm{Aux}$ within all $a$-events of an
assertion $B \subseteq \mathrm{Param}$ containing $T$. -/
def aEventHull {Sample Param Aux : Type*} (Θ : Sample → Aux → Set Param) (B : Set Param)
    (T : Set Aux) : Set Aux :=
  ⋂ (y : Sample) (_ : T ⊆ aEvent Θ B y), aEvent Θ B y

/-- Definitional unfolding of `ProbabilityTheory.aEventHull`. -/
lemma aEventHull_def {Sample Param Aux : Type*} (Θ : Sample → Aux → Set Param) (B : Set Param)
    (T : Set Aux) : aEventHull Θ B T = ⋂ (y : Sample) (_ : T ⊆ aEvent Θ B y), aEvent Θ B y := rfl

/-- Membership characterization for `ProbabilityTheory.aEventHull`. -/
@[simp, grind =] lemma mem_aEventHull_iff {Sample Param Aux : Type*}
    {Θ : Sample → Aux → Set Param} {B : Set Param} {T : Set Aux} {u : Aux} :
    u ∈ aEventHull Θ B T ↔ ∀ y : Sample, T ⊆ aEvent Θ B y → u ∈ aEvent Θ B y := by
  simp [aEventHull_def]

/-- Every auxiliary subset $T$ is contained in its assertion-event hull `aEventHull Θ B T`. -/
theorem subset_aEventHull {Sample Param Aux : Type*} (Θ : Sample → Aux → Set Param) (B : Set Param)
    (T : Set Aux) : T ⊆ aEventHull Θ B T :=
  fun _ huT ↦ mem_aEventHull_iff.mpr fun _ hT ↦ hT huT

/-- Whenever $T \subseteq U_B(x)$, the assertion-event hull `aEventHull Θ B T` is also contained in
$U_B(x)$. -/
theorem aEventHull_subset_of_subset {Sample Param Aux : Type*} {Θ : Sample → Aux → Set Param}
    {B : Set Param} {T : Set Aux} {x : Sample} (h : T ⊆ aEvent Θ B x) :
    aEventHull Θ B T ⊆ aEvent Θ B x :=
  fun _ hu ↦ mem_aEventHull_iff.mp hu x h

/-- Monotonicity of the assertion-event hull `aEventHull Θ B` with respect to set inclusion. -/
theorem aEventHull_mono {Sample Param Aux : Type*} (Θ : Sample → Aux → Set Param) (B : Set Param)
    {T₁ T₂ : Set Aux} (h : T₁ ⊆ T₂) : aEventHull Θ B T₁ ⊆ aEventHull Θ B T₂ :=
  fun _ hu ↦ mem_aEventHull_iff.mpr fun y hT₂ ↦ mem_aEventHull_iff.mp hu y (h.trans hT₂)

/-- Every assertion event $U_B(x)$ is fixed by `aEventHull Θ B`. -/
@[simp, grind =] theorem aEventHull_aEvent {Sample Param Aux : Type*}
    (Θ : Sample → Aux → Set Param) (B : Set Param) (x : Sample) :
    aEventHull Θ B (aEvent Θ B x) = aEvent Θ B x :=
  Subset.antisymm (aEventHull_subset_of_subset Subset.rfl) (subset_aEventHull Θ B _)

/-- Idempotence of the assertion-event hull operator `aEventHull Θ B`. -/
@[simp, grind =] theorem aEventHull_idem {Sample Param Aux : Type*}
    (Θ : Sample → Aux → Set Param) (B : Set Param) (T : Set Aux) :
    aEventHull Θ B (aEventHull Θ B T) = aEventHull Θ B T :=
  Subset.antisymm
    (fun _ hu ↦ mem_aEventHull_iff.mpr fun y hTy ↦
      mem_aEventHull_iff.mp hu y (aEventHull_subset_of_subset hTy))
    (subset_aEventHull Θ B _)

/-- The assertion-event hull of the full auxiliary space is the full auxiliary space. -/
@[simp, grind =] lemma aEventHull_univ {Sample Param Aux : Type*}
    (Θ : Sample → Aux → Set Param) (B : Set Param) :
    aEventHull Θ B univ = univ :=
  eq_univ_iff_forall.mpr fun u ↦ subset_aEventHull Θ B univ (mem_univ u)

/-- The assertion-event hull `aEventHull Θ B` bundled as a `ClosureOperator` on `Set Aux`. -/
def aEventHullClosure {Sample Param Aux : Type*} (Θ : Sample → Aux → Set Param)
    (B : Set Param) : ClosureOperator (Set Aux) where
  toFun := aEventHull Θ B
  monotone' _ _ h := aEventHull_mono Θ B h
  le_closure' := subset_aEventHull Θ B
  idempotent' := aEventHull_idem Θ B

/-- Underlying function coercion of `ProbabilityTheory.aEventHullClosure`. -/
@[simp, grind =] lemma coe_aEventHullClosure {Sample Param Aux : Type*}
    (Θ : Sample → Aux → Set Param) (B : Set Param) :
    ⇑(aEventHullClosure Θ B) = aEventHull Θ B := rfl

/-- Pointwise evaluation of `ProbabilityTheory.aEventHullClosure`. -/
lemma aEventHullClosure_apply {Sample Param Aux : Type*}
    (Θ : Sample → Aux → Set Param) (B : Set Param) (T : Set Aux) :
    aEventHullClosure Θ B T = aEventHull Θ B T := rfl

/-- Closedness characterization for the closure operator `ProbabilityTheory.aEventHullClosure`. -/
@[simp, grind =] lemma isClosed_aEventHullClosure_iff {Sample Param Aux : Type*}
    {Θ : Sample → Aux → Set Param} {B : Set Param} {T : Set Aux} :
    (aEventHullClosure Θ B).IsClosed T ↔ aEventHull Θ B T = T := Iff.rfl

/-- The simultaneous intersection hull
$\widetilde{S}(T) = \bigcap_{j \in \iota} (\mathrm{Hull}_{\Theta, A_{1, j}}(T) \cap
\mathrm{Hull}_{\Theta, A_{2, j}}(T))$ associated with an indexed family of two-component assertion
pairs $(A_{1, j}, A_{2, j})_{j \in \iota}$. -/
def interHull {Sample Param Aux ι : Type*} (Θ : Sample → Aux → Set Param)
    (A₁ A₂ : ι → Set Param) (T : Set Aux) : Set Aux :=
  ⋂ j : ι, (aEventHull Θ (A₁ j) T ∩ aEventHull Θ (A₂ j) T)

/-- Definitional unfolding of `ProbabilityTheory.interHull`. -/
lemma interHull_def {Sample Param Aux ι : Type*} (Θ : Sample → Aux → Set Param)
    (A₁ A₂ : ι → Set Param) (T : Set Aux) :
    interHull Θ A₁ A₂ T = ⋂ j : ι, (aEventHull Θ (A₁ j) T ∩ aEventHull Θ (A₂ j) T) := rfl

/-- Membership characterization for `ProbabilityTheory.interHull`. -/
@[simp, grind =] lemma mem_interHull_iff {Sample Param Aux ι : Type*}
    {Θ : Sample → Aux → Set Param} {A₁ A₂ : ι → Set Param} {T : Set Aux} {u : Aux} :
    u ∈ interHull Θ A₁ A₂ T ↔
      ∀ j : ι, u ∈ aEventHull Θ (A₁ j) T ∧ u ∈ aEventHull Θ (A₂ j) T := by
  simp [interHull_def]

/-- Every auxiliary subset $T$ is contained in its simultaneous intersection hull
$\widetilde{S}(T)$. -/
theorem subset_interHull {Sample Param Aux ι : Type*} (Θ : Sample → Aux → Set Param)
    (A₁ A₂ : ι → Set Param) (T : Set Aux) : T ⊆ interHull Θ A₁ A₂ T :=
  fun _ hu ↦ mem_interHull_iff.mpr fun j ↦
    ⟨subset_aEventHull Θ (A₁ j) T hu, subset_aEventHull Θ (A₂ j) T hu⟩

/-- Monotonicity of the simultaneous intersection hull operator $T \mapsto \widetilde{S}(T)$. -/
theorem interHull_mono {Sample Param Aux ι : Type*} (Θ : Sample → Aux → Set Param)
    (A₁ A₂ : ι → Set Param) {T₁ T₂ : Set Aux} (h : T₁ ⊆ T₂) :
    interHull Θ A₁ A₂ T₁ ⊆ interHull Θ A₁ A₂ T₂ :=
  fun _ hu ↦ mem_interHull_iff.mpr fun j ↦
    ⟨aEventHull_mono Θ (A₁ j) h (mem_interHull_iff.mp hu j).1,
     aEventHull_mono Θ (A₂ j) h (mem_interHull_iff.mp hu j).2⟩

/-- The simultaneous intersection hull of the full auxiliary space is the full auxiliary space. -/
@[simp, grind =] lemma interHull_univ {Sample Param Aux ι : Type*}
    (Θ : Sample → Aux → Set Param) (A₁ A₂ : ι → Set Param) :
    interHull Θ A₁ A₂ univ = univ :=
  eq_univ_iff_forall.mpr fun u ↦ subset_interHull Θ A₁ A₂ univ (mem_univ u)

/-- The image of any nested family of subsets under `interHull` remains nested. -/
theorem isNestedFamily_image_interHull {Sample Param Aux ι : Type*}
    (Θ : Sample → Aux → Set Param) (A₁ A₂ : ι → Set Param) {𝕋 : Set (Set Aux)}
    (h𝕋 : IsNestedFamily 𝕋) : IsNestedFamily (interHull Θ A₁ A₂ '' 𝕋) :=
  h𝕋.image_of_monotone fun _ _ h ↦ interHull_mono Θ A₁ A₂ h

/-- An assertion $B \subseteq \mathrm{Param}$ is generated by an indexed family of assertions
$(A_j)_{j \in \iota}$ if $B = \bigcup_{j \in J_0} A_j$ for some nonempty index subset
$J_0 \subseteq \iota$. -/
def IsGeneratedAssertion {Param ι : Type*} (A : ι → Set Param) (B : Set Param) : Prop :=
  ∃ J₀ : Set ι, J₀.Nonempty ∧ B = ⋃ j ∈ J₀, A j

/-- Existential union characterization of `ProbabilityTheory.IsGeneratedAssertion`. -/
@[simp, grind =] lemma isGeneratedAssertion_iff {Param ι : Type*} {A : ι → Set Param}
    {B : Set Param} :
    IsGeneratedAssertion A B ↔ ∃ J₀ : Set ι, J₀.Nonempty ∧ B = ⋃ j ∈ J₀, A j := Iff.rfl

/-- There exist an indexed family of assertions and a nonempty generated assertion on `Fin 2`. -/
theorem exists_isGeneratedAssertion :
    ∃ (A : Fin 2 → Set (Fin 2)) (B : Set (Fin 2)), B.Nonempty ∧ IsGeneratedAssertion A B :=
  ⟨fun j ↦ {j}, {0}, ⟨0, rfl⟩, ⟨{0}, ⟨0, rfl⟩, by ext x; simp⟩⟩

/-- There exist an indexed family of assertions and a subset on `Fin 2` that is not generated by
the family. -/
theorem exists_not_isGeneratedAssertion :
    ∃ (A : Fin 2 → Set (Fin 2)) (B : Set (Fin 2)), ¬ IsGeneratedAssertion A B := by
  refine ⟨fun _ ↦ {0}, {1}, ?_⟩
  rintro ⟨J₀, _, hB⟩
  have h1 : (1 : Fin 2) ∈ ⋃ j ∈ J₀, ({0} : Set (Fin 2)) := hB ▸ mem_singleton 1
  simp at h1

/-- **Single-Assertion Non-Straddling Reduction**: for a two-component assertion $A_1 \cup A_2$
under a subsingleton-valued focal map $\Theta$, if $T$ does not straddle
$(U_{A_1}(x), U_{A_2}(x))$, then $\mathrm{Hull}_{\Theta, A_1}(T) \cap
\mathrm{Hull}_{\Theta, A_2}(T) \subseteq U_{A_1 \cup A_2}(x) \iff
T \subseteq U_{A_1 \cup A_2}(x)$. -/
theorem aEventHull_inter_subset_aEvent_union_iff {Sample Param Aux : Type*}
    {Θ : Sample → Aux → Set Param} (hΘ : IsSubsingletonFocal Θ)
    (A₁ A₂ : Set Param) {x : Sample} {T : Set Aux}
    (hns : T ⊆ aEvent Θ A₁ x ∪ aEvent Θ A₂ x → T ⊆ aEvent Θ A₁ x ∨ T ⊆ aEvent Θ A₂ x) :
    aEventHull Θ A₁ T ∩ aEventHull Θ A₂ T ⊆ aEvent Θ (A₁ ∪ A₂) x ↔
      T ⊆ aEvent Θ (A₁ ∪ A₂) x := by
  refine ⟨fun h ↦ (subset_inter (subset_aEventHull Θ A₁ T) (subset_aEventHull Θ A₂ T)).trans h,
    fun hT ↦ ?_⟩
  rw [aEvent_union_of_isSubsingletonFocal hΘ] at hT ⊢
  rcases hns hT with h1 | h2
  · exact inter_subset_left.trans ((aEventHull_subset_of_subset h1).trans subset_union_left)
  · exact inter_subset_right.trans ((aEventHull_subset_of_subset h2).trans subset_union_right)

/-- **Simultaneous Non-Straddling Intersection Reduction**: for any union assertion
$B = \bigcup_{j \in J_0} (A_{1, j} \cup A_{2, j})$, if $T \subseteq U_B(x)$ implies the existence
of $j \in J_0$ with $T \subseteq U_{A_{1, j}}(x)$ or $T \subseteq U_{A_{2, j}}(x)$, then
$\widetilde{S}(T) \subseteq U_B(x) \iff T \subseteq U_B(x)$. -/
theorem interHull_subset_aEvent_iff_of_no_straddle {Sample Param Aux ι : Type*}
    (Θ : Sample → Aux → Set Param) (A₁ A₂ : ι → Set Param) {J₀ : Set ι} {x : Sample}
    {T : Set Aux}
    (hns : T ⊆ aEvent Θ (⋃ j ∈ J₀, (A₁ j ∪ A₂ j)) x →
      ∃ j ∈ J₀, T ⊆ aEvent Θ (A₁ j) x ∨ T ⊆ aEvent Θ (A₂ j) x) :
    interHull Θ A₁ A₂ T ⊆ aEvent Θ (⋃ j ∈ J₀, (A₁ j ∪ A₂ j)) x ↔
      T ⊆ aEvent Θ (⋃ j ∈ J₀, (A₁ j ∪ A₂ j)) x := by
  refine ⟨fun h ↦ (subset_interHull Θ A₁ A₂ T).trans h, fun hT ↦ ?_⟩
  obtain ⟨j, hj, h1 | h2⟩ := hns hT
  · have hsub : A₁ j ⊆ ⋃ k ∈ J₀, (A₁ k ∪ A₂ k) :=
      subset_union_left.trans (subset_biUnion_of_mem (u := fun k ↦ A₁ k ∪ A₂ k) hj)
    exact fun u hu ↦ aEvent_mono hsub x
      (aEventHull_subset_of_subset h1 (mem_interHull_iff.mp hu j).1)
  · have hsub : A₂ j ⊆ ⋃ k ∈ J₀, (A₁ k ∪ A₂ k) :=
      subset_union_right.trans (subset_biUnion_of_mem (u := fun k ↦ A₁ k ∪ A₂ k) hj)
    exact fun u hu ↦ aEvent_mono hsub x
      (aEventHull_subset_of_subset h2 (mem_interHull_iff.mp hu j).2)

/-- **Preconnected Topological Intersection Reduction**: if $T \subseteq \mathrm{Aux}$ is
preconnected and the component $a$-events $\{U_{A_{1, j}}(x), U_{A_{2, j}}(x) \mid j \in J_0\}$
over a nonempty index set $J_0$ are pairwise disjoint open sets under a subsingleton-valued focal
map $\Theta$, then $\widetilde{S}(T) \subseteq U_B(x) \iff T \subseteq U_B(x)$ for
$B = \bigcup_{j \in J_0} (A_{1, j} \cup A_{2, j})$. -/
theorem interHull_subset_aEvent_iff_of_isPreconnected {Sample Param Aux ι : Type*}
    [TopologicalSpace Aux] {Θ : Sample → Aux → Set Param} (hΘ : IsSubsingletonFocal Θ)
    (A₁ A₂ : ι → Set Param) {J₀ : Set ι} (hJ₀ : J₀.Nonempty) {x : Sample} {T : Set Aux}
    (hT_conn : IsPreconnected T)
    (hopen₁ : ∀ j ∈ J₀, IsOpen (aEvent Θ (A₁ j) x))
    (hopen₂ : ∀ j ∈ J₀, IsOpen (aEvent Θ (A₂ j) x))
    (hdisj_within : ∀ j ∈ J₀, Disjoint (aEvent Θ (A₁ j) x) (aEvent Θ (A₂ j) x))
    (hdisj_across : J₀.Pairwise fun j k ↦
      Disjoint (aEvent Θ (A₁ j ∪ A₂ j) x) (aEvent Θ (A₁ k ∪ A₂ k) x)) :
    interHull Θ A₁ A₂ T ⊆ aEvent Θ (⋃ j ∈ J₀, (A₁ j ∪ A₂ j)) x ↔
      T ⊆ aEvent Θ (⋃ j ∈ J₀, (A₁ j ∪ A₂ j)) x := by
  refine interHull_subset_aEvent_iff_of_no_straddle Θ A₁ A₂ fun hT ↦ ?_
  rcases T.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀T⟩
  · obtain ⟨j₀, hj₀⟩ := hJ₀
    exact ⟨j₀, hj₀, Or.inl (empty_subset _)⟩
  · have : Nonempty J₀ := hJ₀.to_subtype
    have hu_eq : (⋃ j ∈ J₀, (A₁ j ∪ A₂ j)) = ⋃ j : J₀, (A₁ j ∪ A₂ j) := biUnion_eq_iUnion _ _
    have haev_u : aEvent Θ (⋃ j ∈ J₀, (A₁ j ∪ A₂ j)) x =
        ⋃ j ∈ J₀, (aEvent Θ (A₁ j) x ∪ aEvent Θ (A₂ j) x) := by
      rw [hu_eq, aEvent_iUnion_of_isSubsingletonFocal hΘ,
        ← biUnion_eq_iUnion J₀ (fun j _ ↦ aEvent Θ (A₁ j ∪ A₂ j) x)]
      exact iUnion₂_congr fun j _ ↦ aEvent_union_of_isSubsingletonFocal hΘ (A₁ j) (A₂ j) x
    obtain ⟨j₀, hj₀, hu₀_j₀⟩ := mem_iUnion₂.mp (haev_u ▸ hT hu₀T)
    let W : Set Aux := ⋃ k ∈ J₀ \ {j₀}, (aEvent Θ (A₁ k) x ∪ aEvent Θ (A₂ k) x)
    have hW_open : IsOpen W := isOpen_biUnion fun k hk ↦ (hopen₁ k hk.1).union (hopen₂ k hk.1)
    have hUj₀_open : IsOpen (aEvent Θ (A₁ j₀) x ∪ aEvent Θ (A₂ j₀) x) :=
      (hopen₁ j₀ hj₀).union (hopen₂ j₀ hj₀)
    have hdisj_W : Disjoint (aEvent Θ (A₁ j₀) x ∪ aEvent Θ (A₂ j₀) x) W := by
      rw [disjoint_iUnion₂_right]
      intro k hk
      rw [← aEvent_union_of_isSubsingletonFocal hΘ, ← aEvent_union_of_isSubsingletonFocal hΘ]
      exact hdisj_across hj₀ hk.1 (Ne.symm hk.2)
    have hT_cov : T ⊆ (aEvent Θ (A₁ j₀) x ∪ aEvent Θ (A₂ j₀) x) ∪ W := fun u hu ↦ by
      obtain ⟨k, hk, huk⟩ := mem_iUnion₂.mp (haev_u ▸ hT hu)
      by_cases hkj : k = j₀
      · subst hkj; exact Or.inl huk
      · exact Or.inr (mem_biUnion ⟨hk, hkj⟩ huk)
    have hT_sub_j₀ : T ⊆ aEvent Θ (A₁ j₀) x ∪ aEvent Θ (A₂ j₀) x := fun u hu ↦ by
      rcases hT_cov hu with huj₀ | huW
      · exact huj₀
      · obtain ⟨z, _, hz⟩ := hT_conn _ W hUj₀_open hW_open hT_cov ⟨u₀, hu₀T, hu₀_j₀⟩ ⟨u, hu, huW⟩
        exact False.elim (hdisj_W.le_bot hz)
    refine ⟨j₀, hj₀, ?_⟩
    rcases hu₀_j₀ with hu₀1 | hu₀2
    · left
      intro u hu
      rcases hT_sub_j₀ hu with hu1 | hu2
      · exact hu1
      · obtain ⟨z, _, hz⟩ := hT_conn _ _ (hopen₁ j₀ hj₀) (hopen₂ j₀ hj₀) hT_sub_j₀
          ⟨u₀, hu₀T, hu₀1⟩ ⟨u, hu, hu2⟩
        exact False.elim ((hdisj_within j₀ hj₀).le_bot hz)
    · right
      intro u hu
      rcases hT_sub_j₀ hu with hu1 | hu2
      · obtain ⟨z, _, hz⟩ := hT_conn _ _ (hopen₁ j₀ hj₀) (hopen₂ j₀ hj₀) hT_sub_j₀
          ⟨u, hu, hu1⟩ ⟨u₀, hu₀T, hu₀2⟩
        exact False.elim ((hdisj_within j₀ hj₀).le_bot hz)
      · exact hu2

/-- **Intersection-Hull Capacity Dominance**: under a finite auxiliary measure $P_U$, whenever
$\emptyset \in \mathbb{T}$ and every candidate focal element $T \in \mathbb{T}$ satisfies
$\widetilde{S}(T) \subseteq K \iff T \subseteq K$, the natural capacity supremum over
`interHull Θ A₁ A₂ '' 𝕋` dominates that over `𝕋`. -/
theorem sSup_measureReal_le_sSup_image_interHull {Sample Param Aux ι : Type*}
    [MeasurableSpace Aux] (P_U : Measure Aux) [IsFiniteMeasure P_U]
    (Θ : Sample → Aux → Set Param) (A₁ A₂ : ι → Set Param) {𝕋 : Set (Set Aux)}
    (hempty : ∅ ∈ 𝕋) (K : Set Aux)
    (hequiv : ∀ T ∈ 𝕋, interHull Θ A₁ A₂ T ⊆ K ↔ T ⊆ K) :
    sSup ((fun T : Set Aux ↦ P_U.real T) '' {T : Set Aux | T ∈ 𝕋 ∧ T ⊆ K}) ≤
      sSup ((fun S : Set Aux ↦ P_U.real S) ''
        {S : Set Aux | S ∈ interHull Θ A₁ A₂ '' 𝕋 ∧ S ⊆ K}) := by
  have hne : ((fun T : Set Aux ↦ P_U.real T) '' {T : Set Aux | T ∈ 𝕋 ∧ T ⊆ K}).Nonempty :=
    ⟨P_U.real ∅, ∅, ⟨hempty, empty_subset K⟩, rfl⟩
  have hbdd : BddAbove ((fun S : Set Aux ↦ P_U.real S) ''
      {S : Set Aux | S ∈ interHull Θ A₁ A₂ '' 𝕋 ∧ S ⊆ K}) :=
    bddAbove_measureReal_image_subset P_U (interHull Θ A₁ A₂ '' 𝕋) K
  refine csSup_le hne ?_
  rintro _ ⟨T, ⟨hT_mem, hTK⟩, rfl⟩
  exact (measureReal_mono (subset_interHull Θ A₁ A₂ T)).trans
    (le_csSup hbdd ⟨interHull Θ A₁ A₂ T,
      ⟨⟨T, hT_mem, rfl⟩, (hequiv T hT_mem).mpr hTK⟩, rfl⟩)

end IntersectionHullReduction

end ProbabilityTheory
