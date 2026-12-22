module

public import PaperLib.Probability.GroupTesting.Hypergraph
public import PaperLib.Probability.GroupTesting.EntropyLowerBound
public import PaperLib.Probability.GroupTesting.KraftUpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Greedy Adaptive Hypergraph Group Testing

This module formalizes the two-stage greedy adaptive group testing algorithm for general
hyperedge priors $\mathcal{D} : \mathrm{PMF}(\mathrm{Finset}\, V)$ on a finite vertex set $V$,
together with its regular-hypergraph variant and exact zero-error and expected-cost guarantees:

1. **Edge removal and Bayes posterior updates**: `ProbabilityTheory.removeEdges`,
   `ProbabilityTheory.posPosterior`, `ProbabilityTheory.negPosterior`, strict support shrinkage,
   mass-scaling lower bounds, and the logarithmic informative-test potential bounds.
2. **Greedy subset search**: `ProbabilityTheory.greedySplitSet`, its balanced/stage-2 dichotomy
   `ProbabilityTheory.greedySplitSet_spec`, the Stage-2 weight bounds
   `ProbabilityTheory.stage2_weight_properties`, and invariance on deterministic vertices.
3. **Stage-2 testing trees**: `ProbabilityTheory.individualTestTree` and
   `ProbabilityTheory.regularStage2Tree`.
4. **Algorithm 1 and cost/correctness guarantees**: `ProbabilityTheory.greedyStep`,
   `ProbabilityTheory.greedyAdaptiveTreeWith`, `ProbabilityTheory.greedyAdaptiveTree`,
   `ProbabilityTheory.regularGreedyAdaptiveTree`, additive Stage-1/Stage-2 cost decomposition
   (`ProbabilityTheory.hypergraphCost_greedyAdaptiveTreeWith_eq`,
   `ProbabilityTheory.greedyStage1Cost`, `ProbabilityTheory.greedyStage2Cost`,
   `ProbabilityTheory.greedyStage2PosteriorMu`), and zero-error recovery
   (`ProbabilityTheory.hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero`,
   `ProbabilityTheory.hypergraphErrorProb_greedyAdaptiveTree_eq_zero`,
   `ProbabilityTheory.hypergraphErrorProb_regularGreedyAdaptiveTree_eq_zero`).

All proofs use only standard Lean axioms.

## Main declarations

- `ProbabilityTheory.removeEdges`, `ProbabilityTheory.posPosterior`,
  `ProbabilityTheory.negPosterior`
- `ProbabilityTheory.informative_tests_le_log`,
  `ProbabilityTheory.expected_informative_tests_le_entropy`
- `ProbabilityTheory.greedySplitSet`, `ProbabilityTheory.greedySplitSet_subset`,
  `ProbabilityTheory.greedySplitSet_spec`, `ProbabilityTheory.stage2_weight_properties`
- `ProbabilityTheory.individualTestTree`, `ProbabilityTheory.regularStage2Tree`
- `ProbabilityTheory.greedyStep`, `ProbabilityTheory.greedyAdaptiveTreeWith`,
  `ProbabilityTheory.greedyAdaptiveTree`, `ProbabilityTheory.regularGreedyAdaptiveTree`
- `ProbabilityTheory.greedyStage1Metrics`, `ProbabilityTheory.greedyStage1Cost`,
  `ProbabilityTheory.greedyStage2PosteriorMu`, `ProbabilityTheory.greedyStage2SetCard`,
  `ProbabilityTheory.greedyStage2Cost`
- `ProbabilityTheory.hypergraphCost_greedyAdaptiveTreeWith_eq`,
  `ProbabilityTheory.hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero`,
  `ProbabilityTheory.hypergraphErrorProb_greedyAdaptiveTree_eq_zero`,
  `ProbabilityTheory.hypergraphErrorProb_regularGreedyAdaptiveTree_eq_zero`

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Edge Removal, Bayes Posterior Updates, and Informative-Test Potential -/

section PosteriorUpdates

section HelperDefs

variable {V : Type*}

private lemma toReal_pos_iff_ne_zero (𝒟 : PMF (Finset V)) (e : Finset V) :
    0 < (𝒟 e).toReal ↔ 𝒟 e ≠ 0 := by
  constructor
  · intro h h0
    simp [h0] at h
  · intro hne
    have h0 : (𝒟 e).toReal ≠ 0 := by
      intro hzero
      rcases (ENNReal.toReal_eq_zero_iff (𝒟 e)).mp hzero with h1 | htop
      · exact hne h1
      · exact 𝒟.apply_ne_top e htop
    exact lt_of_le_of_ne ENNReal.toReal_nonneg h0.symm

private lemma mem_support_iff_toReal_pos (𝒟 : PMF (Finset V)) (e : Finset V) :
    e ∈ 𝒟.support ↔ 0 < (𝒟 e).toReal := by
  rw [PMF.mem_support_iff, toReal_pos_iff_ne_zero]

end HelperDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cardinality of the support of `𝒟 : PMF (Finset V)`, used as recursion measure. -/
noncomputable def supportCard (𝒟 : PMF (Finset V)) : ℕ := by
  classical exact (Finset.univ.filter fun e ↦ 𝒟 e ≠ 0).card

omit [DecidableEq V] in
/-- Definitional unfolding of `supportCard`. -/
lemma supportCard_def (𝒟 : PMF (Finset V)) :
    supportCard 𝒟 = by classical exact (Finset.univ.filter fun e ↦ 𝒟 e ≠ 0).card := by rfl

/-- Condition `𝒟` on the survival of all hyperedges outside a removed set `R`. -/
noncomputable def removeEdges (𝒟 : PMF (Finset V)) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) : PMF (Finset V) :=
  conditionPMF 𝒟 (Finset.univ \ R) hR

/-- Definitional unfolding of `removeEdges`. -/
lemma removeEdges_def (𝒟 : PMF (Finset V)) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) :
    removeEdges 𝒟 R hR = conditionPMF 𝒟 (Finset.univ \ R) hR := by rfl

@[simp] lemma removeEdges_toReal_of_notMem (𝒟 : PMF (Finset V)) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) {e : Finset V} (he : e ∉ R) :
    (removeEdges 𝒟 R hR e).toReal = (𝒟 e).toReal / ∑ f ∈ Finset.univ \ R, (𝒟 f).toReal :=
  conditionPMF_toReal_of_mem 𝒟 (Finset.univ \ R) hR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩)

@[simp] lemma removeEdges_toReal_of_mem (𝒟 : PMF (Finset V)) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) {e : Finset V} (he : e ∈ R) :
    (removeEdges 𝒟 R hR e).toReal = 0 :=
  conditionPMF_toReal_of_notMem 𝒟 (Finset.univ \ R) hR fun h ↦ (Finset.mem_sdiff.mp h).2 he

/-- Test `Finset.univ \ S` returns `true` if and only if the target edge `e` is not contained in
`S`. -/
lemma groupOracle_compl_eq_true_iff (e S : Finset V) :
    groupOracle (edgeIndicator e) (Finset.univ \ S) = true ↔ ¬ e ⊆ S := by
  rw [← Bool.not_eq_false, groupOracle_compl_eq_false_iff]

/-- If `W` is disjoint from `e`, then testing `(Finset.univ \ W) \ S` yields the same oracle
outcome as testing `Finset.univ \ S`. -/
lemma groupOracle_sdiff_eq_compl_of_disjoint {e W S : Finset V} (hW : ∀ v ∈ W, v ∉ e) :
    groupOracle (edgeIndicator e) ((Finset.univ \ W) \ S) =
      groupOracle (edgeIndicator e) (Finset.univ \ S) := by
  apply Bool.eq_iff_iff.mpr
  simp only [groupOracle_edgeIndicator_eq_true_iff, Finset.Nonempty, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hve, ⟨_, hvS⟩⟩
    exact ⟨v, hve, hvS⟩
  · rintro ⟨v, hve, hvS⟩
    exact ⟨v, hve, ⟨fun hvW ↦ hW v hvW hve, hvS⟩⟩

/-- For every `e ∈ 𝒟.support`, excluding all zero-marginal vertices `W` from the test pool
`Finset.univ \ S` leaves the oracle outcome unchanged. -/
lemma groupOracle_sdiff_eq_iff_compl (𝒟 : PMF (Finset V)) (S : Finset V)
    (e : Finset V) (he : e ∈ 𝒟.support) :
    let W := Finset.univ.filter fun v ↦ nodeInfectionProb 𝒟 v = 0
    groupOracle (edgeIndicator e) ((Finset.univ \ W) \ S) =
      groupOracle (edgeIndicator e) (Finset.univ \ S) := by
  intro W
  refine groupOracle_sdiff_eq_compl_of_disjoint fun v hv ↦ ?_
  have hv0 : nodeInfectionProb 𝒟 v = 0 := (Finset.mem_filter.mp hv).2
  exact (nodeInfectionProb_eq_zero_iff 𝒟 v).mp hv0 e ((𝒟.mem_support_iff e).mp he)

/-- Total mass of edges contained in `S`. -/
lemma sum_filter_subset_toReal (𝒟 : PMF (Finset V)) (S : Finset V) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal = subsetWeight 𝒟 S := by
  rw [subsetWeight_def, Finset.sum_filter]

/-- Total mass of edges not contained in `S` equals `1 - subsetWeight 𝒟 S`. -/
lemma sum_filter_not_subset_toReal (𝒟 : PMF (Finset V)) (S : Finset V) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal = 1 - subsetWeight 𝒟 S := by
  rw [Finset.sum_filter, subsetWeight_def]
  have hpart := Finset.sum_add_distrib (s := Finset.univ)
    (f := fun e : Finset V ↦ if e ⊆ S then (𝒟 e).toReal else 0)
    (g := fun e : Finset V ↦ if ¬ e ⊆ S then (𝒟 e).toReal else 0)
  have hsum1 : ∑ e : Finset V, ((if e ⊆ S then (𝒟 e).toReal else 0) +
      (if ¬ e ⊆ S then (𝒟 e).toReal else 0)) = 1 := by
    rw [← 𝒟.sum_toReal_eq_one]
    refine Finset.sum_congr rfl fun e _ ↦ by by_cases h : e ⊆ S <;> simp [h]
  linarith

/-- Posterior distribution after observing a positive outcome on `Finset.univ \ S`. -/
noncomputable def posPosterior (𝒟 : PMF (Finset V)) (S : Finset V)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal) : PMF (Finset V) :=
  conditionPMF 𝒟 (Finset.univ.filter fun e ↦ ¬ e ⊆ S) hpos

/-- Definitional unfolding of `posPosterior`. -/
lemma posPosterior_def (𝒟 : PMF (Finset V)) (S : Finset V)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal) :
    posPosterior 𝒟 S hpos = conditionPMF 𝒟 (Finset.univ.filter fun e ↦ ¬ e ⊆ S) hpos := by rfl

/-- Posterior distribution after observing a negative outcome on `Finset.univ \ S`. -/
noncomputable def negPosterior (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal) : PMF (Finset V) :=
  conditionPMF 𝒟 (Finset.univ.filter fun e ↦ e ⊆ S) hneg

/-- Definitional unfolding of `negPosterior`. -/
lemma negPosterior_def (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal) :
    negPosterior 𝒟 S hneg = conditionPMF 𝒟 (Finset.univ.filter fun e ↦ e ⊆ S) hneg := by rfl

/-- Bayes posterior formula after a positive test on `Finset.univ \ S`. -/
lemma posPosterior_toReal (𝒟 : PMF (Finset V)) (S : Finset V)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal) (e : Finset V) :
    (posPosterior 𝒟 S hpos e).toReal =
      if ¬ e ⊆ S then (𝒟 e).toReal / (1 - subsetWeight 𝒟 S) else 0 := by
  rw [posPosterior_def]
  by_cases he : ¬ e ⊆ S
  · have hmem : e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [conditionPMF_toReal_of_mem 𝒟 _ hpos hmem, sum_filter_not_subset_toReal]
    simp [he]
  · have hnot : e ∉ Finset.univ.filter (fun e ↦ ¬ e ⊆ S) := by simp [he]
    rw [conditionPMF_toReal_of_notMem 𝒟 _ hpos hnot]
    simp [he]

/-- Bayes posterior formula after a negative test on `Finset.univ \ S`. -/
lemma negPosterior_toReal (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal) (e : Finset V) :
    (negPosterior 𝒟 S hneg e).toReal =
      if e ⊆ S then (𝒟 e).toReal / subsetWeight 𝒟 S else 0 := by
  rw [negPosterior_def]
  by_cases he : e ⊆ S
  · have hmem : e ∈ Finset.univ.filter (fun e ↦ e ⊆ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [conditionPMF_toReal_of_mem 𝒟 _ hneg hmem, sum_filter_subset_toReal]
    simp [he]
  · have hnot : e ∉ Finset.univ.filter (fun e ↦ e ⊆ S) := by simp [he]
    rw [conditionPMF_toReal_of_notMem 𝒟 _ hneg hnot]
    simp [he]

lemma posPosterior_support_subset (𝒟 : PMF (Finset V)) (S : Finset V)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal) :
    (posPosterior 𝒟 S hpos).support ⊆ 𝒟.support := by
  intro e he
  rw [mem_support_iff_toReal_pos, posPosterior_toReal] at he
  rw [mem_support_iff_toReal_pos]
  by_cases hsub : ¬ e ⊆ S
  · simp only [hsub] at he
    have hden : 0 < 1 - subsetWeight 𝒟 S := by
      rw [← sum_filter_not_subset_toReal]; exact hpos
    exact (div_pos_iff_of_pos_right hden).mp he
  · simp [hsub] at he

lemma negPosterior_support_subset (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal) :
    (negPosterior 𝒟 S hneg).support ⊆ 𝒟.support := by
  intro e he
  rw [mem_support_iff_toReal_pos, negPosterior_toReal] at he
  rw [mem_support_iff_toReal_pos]
  by_cases hsub : e ⊆ S
  · simp only [hsub, ↓reduceIte] at he
    have hden : 0 < subsetWeight 𝒟 S := by
      rw [← sum_filter_subset_toReal]; exact hneg
    exact (div_pos_iff_of_pos_right hden).mp he
  · simp [hsub] at he

/-- Positive posterior strictly shrinks support cardinality whenever `0 < subsetWeight 𝒟 S`. -/
lemma posPosterior_support_card_lt (𝒟 : PMF (Finset V)) (S : Finset V)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal)
    (hw : 0 < subsetWeight 𝒟 S) :
    supportCard (posPosterior 𝒟 S hpos) < supportCard 𝒟 := by
  classical
  rw [supportCard_def, supportCard_def]
  have hsub : (Finset.univ.filter fun e ↦ posPosterior 𝒟 S hpos e ≠ 0) ⊂
      Finset.univ.filter fun e ↦ 𝒟 e ≠ 0 := by
    rw [Finset.ssubset_iff_of_subset]
    · have hex : ∃ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), 0 < (𝒟 e).toReal := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal = 0 :=
          Finset.sum_eq_zero fun e he ↦ le_antisymm (hnone e he) ENNReal.toReal_nonneg
        rw [sum_filter_subset_toReal] at hsum0
        linarith
      obtain ⟨e, he_mem, he_pos⟩ := hex
      have he_sub : e ⊆ S := (Finset.mem_filter.mp he_mem).2
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, (toReal_pos_iff_ne_zero 𝒟 e).mp he_pos⟩,
        ?_⟩
      intro hmem
      have hne : posPosterior 𝒟 S hpos e ≠ 0 := (Finset.mem_filter.mp hmem).2
      have h0 : (posPosterior 𝒟 S hpos e).toReal = 0 := by
        rw [posPosterior_toReal]; simp [he_sub]
      exact (toReal_pos_iff_ne_zero _ e).mpr hne |>.ne' h0
    · intro e he
      have hmem := posPosterior_support_subset 𝒟 S hpos
        ((PMF.mem_support_iff _ e).mpr (Finset.mem_filter.mp he).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (PMF.mem_support_iff 𝒟 e).mp hmem⟩
  exact Finset.card_lt_card hsub

/-- Negative posterior strictly shrinks support cardinality whenever `subsetWeight 𝒟 S < 1`. -/
lemma negPosterior_support_card_lt (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal)
    (hw : subsetWeight 𝒟 S < 1) :
    supportCard (negPosterior 𝒟 S hneg) < supportCard 𝒟 := by
  classical
  rw [supportCard_def, supportCard_def]
  have hsub : (Finset.univ.filter fun e ↦ negPosterior 𝒟 S hneg e ≠ 0) ⊂
      Finset.univ.filter fun e ↦ 𝒟 e ≠ 0 := by
    rw [Finset.ssubset_iff_of_subset]
    · have hex : ∃ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), 0 < (𝒟 e).toReal := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal = 0 :=
          Finset.sum_eq_zero fun e he ↦ le_antisymm (hnone e he) ENNReal.toReal_nonneg
        rw [sum_filter_not_subset_toReal] at hsum0
        linarith
      obtain ⟨e, he_mem, he_pos⟩ := hex
      have he_nsub : ¬ e ⊆ S := (Finset.mem_filter.mp he_mem).2
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, (toReal_pos_iff_ne_zero 𝒟 e).mp he_pos⟩,
        ?_⟩
      intro hmem
      have hne : negPosterior 𝒟 S hneg e ≠ 0 := (Finset.mem_filter.mp hmem).2
      have h0 : (negPosterior 𝒟 S hneg e).toReal = 0 := by
        rw [negPosterior_toReal]; simp [he_nsub]
      exact (toReal_pos_iff_ne_zero _ e).mpr hne |>.ne' h0
    · intro e he
      have hmem := negPosterior_support_subset 𝒟 S hneg
        ((PMF.mem_support_iff _ e).mpr (Finset.mem_filter.mp he).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (PMF.mem_support_iff 𝒟 e).mp hmem⟩
  exact Finset.card_lt_card hsub

/-- Mass-scaling bound for `removeEdges`: removing mass at least `c` boosts every surviving edge
probability by at least `(1 - c)⁻¹`. -/
lemma removeEdges_toReal_ge_div_one_sub (𝒟 : PMF (Finset V)) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) {c : ℝ}
    (hrem : c ≤ ∑ e ∈ R, (𝒟 e).toReal) {e : Finset V} (he : e ∉ R) :
    (𝒟 e).toReal / (1 - c) ≤ (removeEdges 𝒟 R hR e).toReal := by
  rw [removeEdges_toReal_of_notMem 𝒟 R hR he]
  have hsum : ∑ f ∈ Finset.univ \ R, (𝒟 f).toReal = 1 - ∑ f ∈ R, (𝒟 f).toReal := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ R) (f := fun f : Finset V ↦ (𝒟 f).toReal)
    rw [𝒟.sum_toReal_eq_one] at hsplit
    linarith
  have hle : ∑ f ∈ Finset.univ \ R, (𝒟 f).toReal ≤ 1 - c := by linarith
  exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hR hle

lemma posPosterior_toReal_ge_div_one_sub (𝒟 : PMF (Finset V)) (S : Finset V)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S), (𝒟 e).toReal)
    {c : ℝ} (hw : c ≤ subsetWeight 𝒟 S) {e : Finset V} (he : ¬ e ⊆ S) :
    (𝒟 e).toReal / (1 - c) ≤ (posPosterior 𝒟 S hpos e).toReal := by
  rw [posPosterior_toReal, ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
  have hden : 0 < 1 - subsetWeight 𝒟 S := by
    rw [← sum_filter_not_subset_toReal]; exact hpos
  exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hden (by linarith)

lemma negPosterior_toReal_ge_div_one_sub (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal)
    {c : ℝ} (hw : subsetWeight 𝒟 S ≤ 1 - c) {e : Finset V} (he : e ⊆ S) :
    (𝒟 e).toReal / (1 - c) ≤ (negPosterior 𝒟 S hneg e).toReal := by
  rw [negPosterior_toReal, ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
  have hden : 0 < subsetWeight 𝒟 S := by
    rw [← sum_filter_subset_toReal]; exact hneg
  exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hden hw

/-- Informative-test potential lemma (natural-log form): if `(𝒟 e).toReal > 0` and
`(𝒟 e).toReal / (1 - c)^k ≤ 1` for `0 < c < 1`, then `k ≤ log(1 / 𝒟(e)) / log(1 / (1 - c))`. -/
lemma informative_tests_le_log {p c : ℝ} (hp : 0 < p) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ)
    (hk : p / (1 - c) ^ k ≤ 1) :
    (k : ℝ) ≤ Real.log (1 / p) / Real.log (1 / (1 - c)) := by
  have h1c_pos : 0 < 1 - c := by linarith
  have hinv_gt1 : 1 < 1 / (1 - c) := one_lt_one_div h1c_pos (by linarith)
  have hlog_pos : 0 < Real.log (1 / (1 - c)) := Real.log_pos hinv_gt1
  have hpow_pos : 0 < (1 - c) ^ k := pow_pos h1c_pos k
  have hinv_pow : (1 / (1 - c)) ^ k ≤ 1 / p := by
    rw [one_div, inv_pow, le_div_iff₀ hp, mul_comm, ← div_eq_mul_inv, div_le_one hpow_pos]
    exact (div_le_one hpow_pos).mp hk
  have hlog_le : Real.log ((1 / (1 - c)) ^ k) ≤ Real.log (1 / p) :=
    Real.log_le_log (pow_pos (one_div_pos.mpr h1c_pos) k) hinv_pow
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlog_pos).mpr hlog_le

/-- Informative-test potential lemma (base-2 `Real.logb` form). -/
lemma informative_tests_le_logb {p c : ℝ} (hp : 0 < p) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ)
    (hk : p / (1 - c) ^ k ≤ 1) :
    (k : ℝ) ≤ (Real.log (1 / p) / Real.log 2) / Real.logb 2 (1 / (1 - c)) := by
  have hlog2_ne : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h := informative_tests_le_log hp hc0 hc1 k hk
  rwa [Real.logb, div_div_div_cancel_right₀ hlog2_ne]

omit [DecidableEq V] in
/-- Expected informative tests upper bound via base-2 entropy `pmfEntropyBase 2 𝒟`. -/
lemma expected_informative_tests_le_entropy (𝒟 : PMF (Finset V)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (k : Finset V → ℕ)
    (hk : ∀ e ∈ 𝒟.support, (k e : ℝ) ≤ Real.log (1 / (𝒟 e).toReal) / Real.log (1 / (1 - c))) :
    ∑ e : Finset V, (𝒟 e).toReal * (k e : ℝ) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) := by
  classical
  have h1c_pos : 0 < 1 - c := by linarith
  have hlog_pos : 0 < Real.log (1 / (1 - c)) := Real.log_pos (one_lt_one_div h1c_pos (by linarith))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hterm : ∀ e : Finset V,
      (𝒟 e).toReal * (k e : ℝ) ≤ Real.negMulLog (𝒟 e).toReal / Real.log (1 / (1 - c)) := by
    intro e
    by_cases he : e ∈ 𝒟.support
    · have hpe : 0 < (𝒟 e).toReal := (mem_support_iff_toReal_pos 𝒟 e).mp he
      have hmul := mul_le_mul_of_nonneg_left (hk e he) hpe.le
      refine hmul.trans_eq ?_
      rw [Real.negMulLog_def, one_div, Real.log_inv]
      ring
    · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
      simp [h0]
  calc
    ∑ e : Finset V, (𝒟 e).toReal * (k e : ℝ)
        ≤ ∑ e : Finset V, Real.negMulLog (𝒟 e).toReal / Real.log (1 / (1 - c)) :=
      Finset.sum_le_sum fun e _ ↦ hterm e
    _ = (∑ e : Finset V, Real.negMulLog (𝒟 e).toReal) / Real.log (1 / (1 - c)) := by
      rw [← Finset.sum_div]
    _ = InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) := by
      rw [InformationTheory.pmfEntropyBase_def, Real.logb, Nat.cast_ofNat,
        div_div_div_cancel_right₀ hlog2_pos.ne']

end PosteriorUpdates

/-! ### 2. Greedy Subset Search -/

section GreedySplit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Active vertices having strictly positive marginal infection probability under `𝒟`. -/
noncomputable def activeVertices (𝒟 : PMF (Finset V)) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ 0 < nodeInfectionProb 𝒟 v

/-- Definitional unfolding of `activeVertices`. -/
lemma activeVertices_def (𝒟 : PMF (Finset V)) :
    activeVertices 𝒟 = by classical exact Finset.univ.filter fun v ↦ 0 < nodeInfectionProb 𝒟 v :=
  by rfl

@[simp] lemma mem_activeVertices (𝒟 : PMF (Finset V)) (v : V) :
    v ∈ activeVertices 𝒟 ↔ 0 < nodeInfectionProb 𝒟 v := by
  classical simp [activeVertices_def]

lemma notMem_activeVertices_of_nodeInfectionProb_eq_zero (𝒟 : PMF (Finset V)) {v : V}
    (hv : nodeInfectionProb 𝒟 v = 0) : v ∉ activeVertices 𝒟 := by
  simp [hv]

@[simp] lemma subsetWeight_activeVertices (𝒟 : PMF (Finset V)) :
    subsetWeight 𝒟 (activeVertices 𝒟) = 1 := by
  rw [subsetWeight_def]
  have hall : ∀ e : Finset V,
      (if e ⊆ activeVertices 𝒟 then (𝒟 e).toReal else 0) = (𝒟 e).toReal := by
    intro e
    by_cases he : 𝒟 e = 0
    · simp [he]
    · have hsub : e ⊆ activeVertices 𝒟 := by
        intro v hv
        rw [mem_activeVertices]
        have hne : nodeInfectionProb 𝒟 v ≠ 0 :=
          fun h0 ↦ (nodeInfectionProb_eq_zero_iff 𝒟 v).mp h0 e he hv
        exact lt_of_le_of_ne (nodeInfectionProb_nonneg 𝒟 v) hne.symm
      simp [hsub]
  simp_rw [hall]
  exact 𝒟.sum_toReal_eq_one

/-- Greedy subset search: starting from `S`, repeatedly removes a vertex whose erasure keeps
`subsetWeight 𝒟` above `1 - c`, stopping immediately if an erasure lands in `[c, 1 - c]`, or
stopping at `S` when every single-vertex erasure drops `subsetWeight 𝒟` below `c`. -/
noncomputable def greedySplitSet (𝒟 : PMF (Finset V)) (c : ℝ) (S : Finset V) : Finset V := by
  classical
  exact
    if h1 : ∃ v ∈ S, c ≤ subsetWeight 𝒟 (S.erase v) ∧ subsetWeight 𝒟 (S.erase v) ≤ 1 - c then
      S.erase (Classical.choose h1)
    else if h2 : ∃ v ∈ S, 1 - c < subsetWeight 𝒟 (S.erase v) then
      have : (S.erase (Classical.choose h2)).card < S.card :=
        Finset.card_erase_lt_of_mem (Classical.choose_spec h2).1
      greedySplitSet 𝒟 c (S.erase (Classical.choose h2))
    else
      S
termination_by S.card

/-- Unfolding equation for `greedySplitSet`. -/
lemma greedySplitSet_def (𝒟 : PMF (Finset V)) (c : ℝ) (S : Finset V) :
    greedySplitSet 𝒟 c S = by
      classical
      exact
        if h1 : ∃ v ∈ S, c ≤ subsetWeight 𝒟 (S.erase v) ∧ subsetWeight 𝒟 (S.erase v) ≤ 1 - c then
          S.erase (Classical.choose h1)
        else if h2 : ∃ v ∈ S, 1 - c < subsetWeight 𝒟 (S.erase v) then
          greedySplitSet 𝒟 c (S.erase (Classical.choose h2))
        else
          S := by
  rw [greedySplitSet]

/-- `greedySplitSet 𝒟 c S` is always a subset of `S`. -/
lemma greedySplitSet_subset (𝒟 : PMF (Finset V)) (c : ℝ) (S : Finset V) :
    greedySplitSet 𝒟 c S ⊆ S := by
  classical
  rw [greedySplitSet_def]
  split_ifs with h1 h2
  · exact Finset.erase_subset _ S
  · have : (S.erase (Classical.choose h2)).card < S.card :=
      Finset.card_erase_lt_of_mem (Classical.choose_spec h2).1
    exact (greedySplitSet_subset 𝒟 c (S.erase (Classical.choose h2))).trans
      (Finset.erase_subset _ S)
  · exact le_rfl
termination_by S.card

/-- Dichotomy specification of `greedySplitSet`: assuming `1 - c < subsetWeight 𝒟 S`, the output
`S'` either satisfies `c ≤ subsetWeight 𝒟 S' ≤ 1 - c` or `1 - c < subsetWeight 𝒟 S'` with every
single-vertex removal dropping `subsetWeight` below `c`. -/
theorem greedySplitSet_spec (𝒟 : PMF (Finset V)) (c : ℝ) (S : Finset V)
    (hS : 1 - c < subsetWeight 𝒟 S) :
    (c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c S) ∧
        subsetWeight 𝒟 (greedySplitSet 𝒟 c S) ≤ 1 - c) ∨
      (1 - c < subsetWeight 𝒟 (greedySplitSet 𝒟 c S) ∧
        ∀ v ∈ greedySplitSet 𝒟 c S, subsetWeight 𝒟 ((greedySplitSet 𝒟 c S).erase v) < c) := by
  classical
  rw [greedySplitSet_def]
  split_ifs with h1 h2
  · exact Or.inl (Classical.choose_spec h1).2
  · have : (S.erase (Classical.choose h2)).card < S.card :=
      Finset.card_erase_lt_of_mem (Classical.choose_spec h2).1
    exact greedySplitSet_spec 𝒟 c (S.erase (Classical.choose h2)) (Classical.choose_spec h2).2
  · refine Or.inr ⟨hS, fun v hv ↦ ?_⟩
    have hle : subsetWeight 𝒟 (S.erase v) ≤ 1 - c := by
      by_contra hgt
      push Not at hgt
      exact h2 ⟨v, hv, hgt⟩
    by_contra hge
    push Not at hge
    exact h1 ⟨v, hv, hge, hle⟩
termination_by S.card

/-- Stage-2 weight properties when `greedySplitSet` terminates without finding a balanced split. -/
theorem stage2_weight_properties (𝒟 : PMF (Finset V)) {c : ℝ} (S : Finset V)
    (hS : 1 - c < subsetWeight 𝒟 S) (hmin : ∀ v ∈ S, subsetWeight 𝒟 (S.erase v) < c) :
    1 - c < subsetWeight 𝒟 S ∧
      (∑ e : Finset V, if ¬ e ⊆ S then (𝒟 e).toReal else 0) < c ∧
      (∀ v ∈ S, 1 - 2 * c < ∑ e : Finset V, if e ⊆ S ∧ v ∈ e then (𝒟 e).toReal else 0) ∧
      (∀ v ∈ S, 1 - 2 * c < nodeInfectionProb 𝒟 v) := by
  refine ⟨hS, ?_, ?_, ?_⟩
  · have hcompl : ∑ e : Finset V, (if ¬ e ⊆ S then (𝒟 e).toReal else 0) = 1 - subsetWeight 𝒟 S := by
      rw [← Finset.sum_filter, sum_filter_not_subset_toReal]
    linarith
  · intro v hv
    rw [← subsetWeight_sub_erase 𝒟 S v]
    linarith [hmin v hv]
  · intro v hv
    have h1 : 1 - 2 * c < ∑ e : Finset V, if e ⊆ S ∧ v ∈ e then (𝒟 e).toReal else 0 := by
      rw [← subsetWeight_sub_erase 𝒟 S v]
      linarith [hmin v hv]
    have h2 : (∑ e : Finset V, if e ⊆ S ∧ v ∈ e then (𝒟 e).toReal else 0) ≤
        nodeInfectionProb 𝒟 v := by
      rw [nodeInfectionProb_def]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hv_e : v ∈ e <;> by_cases hsub : e ⊆ S <;> simp [hv_e, hsub, ENNReal.toReal_nonneg]
    linarith

/-- If vertex `v` has marginal probability `1`, removing `v` leaves zero subset weight on any set
`S`. -/
lemma subsetWeight_erase_eq_zero_of_nodeInfectionProb_eq_one (𝒟 : PMF (Finset V)) (S : Finset V)
    {v : V} (hv : nodeInfectionProb 𝒟 v = 1) :
    subsetWeight 𝒟 (S.erase v) = 0 := by
  rw [subsetWeight_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases he : 𝒟 e = 0
  · simp [he]
  · have hve : v ∈ e := (nodeInfectionProb_eq_one_iff 𝒟 v).mp hv e he
    have hnot : ¬ e ⊆ S.erase v := fun h ↦ (Finset.mem_erase.mp (h hve)).1 rfl
    simp [hnot]

/-- If `0 < c < 1/2` and `nodeInfectionProb 𝒟 v = 1`, `v` is never removed by `greedySplitSet`. -/
lemma mem_greedySplitSet_of_nodeInfectionProb_eq_one (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (S : Finset V) {v : V} (hvS : v ∈ S)
    (hv : nodeInfectionProb 𝒟 v = 1) :
    v ∈ greedySplitSet 𝒟 c S := by
  classical
  rw [greedySplitSet_def]
  split_ifs with h1 h2
  · refine Finset.mem_erase.mpr ⟨?_, hvS⟩
    intro heq
    have hw0 := subsetWeight_erase_eq_zero_of_nodeInfectionProb_eq_one 𝒟 S hv
    have hc_le := (Classical.choose_spec h1).2.1
    rw [← heq, hw0] at hc_le
    linarith
  · have : (S.erase (Classical.choose h2)).card < S.card :=
      Finset.card_erase_lt_of_mem (Classical.choose_spec h2).1
    have hne : v ≠ Classical.choose h2 := by
      intro heq
      have hw0 := subsetWeight_erase_eq_zero_of_nodeInfectionProb_eq_one 𝒟 S hv
      have hgt := (Classical.choose_spec h2).2
      rw [← heq, hw0] at hgt
      linarith
    exact mem_greedySplitSet_of_nodeInfectionProb_eq_one 𝒟 hc0 hc1 (S.erase (Classical.choose h2))
      (Finset.mem_erase.mpr ⟨hne, hvS⟩) hv
  · exact hvS
termination_by S.card

end GreedySplit

/-! ### 3. Stage-2 Decision Trees -/

section Stage2Helpers

variable {V : Type*}

/-- Predicate asserting that every internal pool queried anywhere in `T` satisfies `P`. -/
def AllQueriesSatisfy (P : Finset V → Prop) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) → Prop
  | .leaf _ => True
  | .node Q k => P Q ∧ ∀ b : Bool, AllQueriesSatisfy P (k b)

/-- Definitional unfolding of `AllQueriesSatisfy`. -/
lemma allQueriesSatisfy_def (P : Finset V → Prop)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    AllQueriesSatisfy P T = match T with
      | .leaf _ => True
      | .node Q k => P Q ∧ ∀ b : Bool, AllQueriesSatisfy P (k b) := by
  cases T <;> rfl

@[simp] lemma allQueriesSatisfy_leaf (P : Finset V → Prop) (S : Finset V) :
    AllQueriesSatisfy P (.leaf S) := trivial

@[simp] lemma allQueriesSatisfy_node (P : Finset V → Prop) (Q : Finset V)
    (k : Bool → QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    AllQueriesSatisfy P (.node Q k) ↔ P Q ∧ ∀ b : Bool, AllQueriesSatisfy P (k b) := Iff.rfl

variable [DecidableEq V]

/-- Helper testing each vertex in `vs` individually and accumulating positives into `acc`. -/
def individualTestListTree :
    List V → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V)
  | [], acc => .leaf acc
  | v :: vs, acc =>
      .node {v} fun b ↦
        if b then individualTestListTree vs (insert v acc) else individualTestListTree vs acc

/-- Definitional unfolding of `individualTestListTree` on `[]`. -/
@[simp] lemma individualTestListTree_nil (acc : Finset V) :
    individualTestListTree [] acc = .leaf acc := by rfl

/-- Definitional unfolding of `individualTestListTree` on `v :: vs`. -/
@[simp] lemma individualTestListTree_cons (v : V) (vs : List V) (acc : Finset V) :
    individualTestListTree (v :: vs) acc =
      .node {v} fun b ↦
        if b then individualTestListTree vs (insert v acc) else individualTestListTree vs acc := by
  rfl

private lemma hypergraphEval_individualTestListTree (e : Finset V) :
    ∀ (vs : List V) (acc : Finset V),
      hypergraphEval (individualTestListTree vs acc) e = acc ∪ (e ∩ vs.toFinset)
  | [], acc => by simp
  | v :: vs, acc => by
      simp only [individualTestListTree_cons, hypergraphEval_node, List.toFinset_cons]
      cases hb : groupOracle (edgeIndicator e) {v}
      · have hv : v ∉ e := by simpa [groupOracle_singleton] using hb
        simp only [Bool.false_eq_true, ↓reduceIte, hypergraphEval_individualTestListTree]
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro (hx | ⟨hxe, hxs⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨hxe, Or.inr hxs⟩
        · rintro (hx | ⟨hxe, rfl | hxs⟩)
          · exact Or.inl hx
          · exact absurd hxe hv
          · exact Or.inr ⟨hxe, hxs⟩
      · have hv : v ∈ e := by simpa [groupOracle_singleton] using hb
        simp only [↓reduceIte, hypergraphEval_individualTestListTree]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
        constructor
        · rintro ((rfl | hx) | ⟨hxe, hxs⟩)
          · exact Or.inr ⟨hv, Or.inl rfl⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hxe, Or.inr hxs⟩
        · rintro (hx | ⟨hxe, rfl | hxs⟩)
          · exact Or.inl (Or.inr hx)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hxe, hxs⟩

private lemma hypergraphCost_individualTestListTree (e : Finset V) :
    ∀ (vs : List V) (acc : Finset V),
      hypergraphCost (individualTestListTree vs acc) e = vs.length
  | [], acc => by simp
  | v :: vs, acc => by
      simp only [individualTestListTree_cons, hypergraphCost_node]
      cases groupOracle (edgeIndicator e) {v} <;>
        simp [hypergraphCost_individualTestListTree e vs, Nat.add_comm]

private lemma queriesSubset_individualTestListTree (U : Finset V) :
    ∀ (vs : List V) (acc : Finset V),
      (∀ v ∈ vs, v ∈ U) → QueriesSubset U (individualTestListTree vs acc)
  | [], _, _ => by simp
  | v :: vs, acc, hvs => by
      rw [individualTestListTree_cons, queriesSubset_node]
      refine ⟨Finset.singleton_subset_iff.mpr (hvs v (List.mem_cons_self ..)), fun b ↦ ?_⟩
      cases b <;>
        exact queriesSubset_individualTestListTree U vs _ fun u hu ↦
          hvs u (List.mem_cons_of_mem _ hu)

private lemma allQueriesSatisfy_individualTestListTree (P : Finset V → Prop) :
    ∀ (vs : List V) (acc : Finset V),
      (∀ v ∈ vs, P {v}) → AllQueriesSatisfy P (individualTestListTree vs acc)
  | [], _, _ => by simp
  | v :: vs, acc, hvs => by
      rw [individualTestListTree_cons, allQueriesSatisfy_node]
      refine ⟨hvs v (List.mem_cons_self ..), fun b ↦ ?_⟩
      cases b <;>
        exact allQueriesSatisfy_individualTestListTree P vs _ fun u hu ↦
          hvs u (List.mem_cons_of_mem _ hu)

/-- Helper sequentially testing `S \ e` for each `e ∈ es` and returning the first edge whose
complement test in `S` is negative. -/
def regularSeqTestTree (S : Finset V) :
    List (Finset V) → QueryComplexity.DTree (Finset V) Bool (Finset V)
  | [] => .leaf ∅
  | e :: es => .node (S \ e) fun b ↦ if b then regularSeqTestTree S es else .leaf e

@[simp] lemma regularSeqTestTree_nil (S : Finset V) :
    regularSeqTestTree S [] = .leaf ∅ := by rfl

@[simp] lemma regularSeqTestTree_cons (S e : Finset V) (es : List (Finset V)) :
    regularSeqTestTree S (e :: es) =
      .node (S \ e) fun b ↦ if b then regularSeqTestTree S es else .leaf e := by rfl

private lemma hypergraphCost_regularSeqTestTree_le (S : Finset V) (e₀ : Finset V) :
    ∀ es : List (Finset V), hypergraphCost (regularSeqTestTree S es) e₀ ≤ es.length
  | [] => by simp
  | e :: es => by
      simp only [regularSeqTestTree_cons, hypergraphCost_node, List.length_cons]
      cases groupOracle (edgeIndicator e₀) (S \ e)
      · simp
      · simpa [Nat.add_comm] using
          Nat.succ_le_succ (hypergraphCost_regularSeqTestTree_le S e₀ es)

private lemma hypergraphEval_regularSeqTestTree {S e₀ : Finset V} {d : ℕ}
    (he₀S : e₀ ⊆ S) (he₀d : e₀.card = d) :
    ∀ es : List (Finset V), e₀ ∈ es → (∀ e ∈ es, e.card = d) →
      hypergraphEval (regularSeqTestTree S es) e₀ = e₀
  | [], hmem, _ => by simp at hmem
  | e :: es, hmem, hcard => by
      simp only [regularSeqTestTree_cons, hypergraphEval_node]
      have hed : e.card = d := hcard e (List.mem_cons_self ..)
      cases hb : groupOracle (edgeIndicator e₀) (S \ e)
      · simp only [Bool.false_eq_true, ↓reduceIte, hypergraphEval_leaf]
        have hdisj : Disjoint e₀ (S \ e) :=
          (groupOracle_edgeIndicator_eq_false_iff e₀ (S \ e)).mp hb
        have hsub : e₀ ⊆ e := fun v hv ↦ by
          by_contra hve
          exact Finset.disjoint_left.mp hdisj hv (Finset.mem_sdiff.mpr ⟨he₀S hv, hve⟩)
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · simp only [↓reduceIte]
        have hne : e₀ ≠ e := by
          intro heq
          subst heq
          rw [(groupOracle_edgeIndicator_eq_false_iff e₀ (S \ e₀)).mpr
            disjoint_sdiff_self_right] at hb
          exact Bool.false_ne_true hb
        exact hypergraphEval_regularSeqTestTree he₀S he₀d es
          ((List.mem_cons.mp hmem).resolve_left hne)
          fun f hf ↦ hcard f (List.mem_cons_of_mem _ hf)

end Stage2Helpers

section Stage2Trees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Stage-2 individual testing tree on `S`: adds all vertices in `S` with marginal probability `1`
without testing, and tests each vertex in `S` with marginal probability in `(0, 1)` individually.
-/
noncomputable def individualTestTree (𝒟 : PMF (Finset V)) (S : Finset V) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) := by
  classical
  exact
    let certain := S.filter fun v ↦ nodeInfectionProb 𝒟 v = 1
    let uncertain := S.filter fun v ↦ 0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1
    individualTestListTree uncertain.toList certain

/-- Definitional unfolding of `individualTestTree`. -/
lemma individualTestTree_def (𝒟 : PMF (Finset V)) (S : Finset V) :
    individualTestTree 𝒟 S = by
      classical
      exact
        let certain := S.filter fun v ↦ nodeInfectionProb 𝒟 v = 1
        let uncertain := S.filter fun v ↦ 0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1
        individualTestListTree uncertain.toList certain := by rfl

/-- Exact recovery of `individualTestTree 𝒟 S` for every `e ∈ 𝒟.support` contained in `S`. -/
lemma hypergraphEval_individualTestTree (𝒟 : PMF (Finset V)) (S : Finset V)
    {e : Finset V} (he : e ∈ 𝒟.support) (heS : e ⊆ S) :
    hypergraphEval (individualTestTree 𝒟 S) e = e := by
  classical
  rw [individualTestTree_def]
  dsimp only
  rw [hypergraphEval_individualTestListTree]
  ext v
  simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, Finset.mem_toList,
    Finset.mem_filter]
  constructor
  · rintro (⟨_, hv1⟩ | ⟨hve, _⟩)
    · exact (nodeInfectionProb_eq_one_iff 𝒟 v).mp hv1 e ((𝒟.mem_support_iff e).mp he)
    · exact hve
  · intro hve
    have hvS : v ∈ S := heS hve
    have hv_ne0 : nodeInfectionProb 𝒟 v ≠ 0 :=
      fun h0 ↦ (nodeInfectionProb_eq_zero_iff 𝒟 v).mp h0 e ((𝒟.mem_support_iff e).mp he) hve
    have hv_pos : 0 < nodeInfectionProb 𝒟 v :=
      lt_of_le_of_ne (nodeInfectionProb_nonneg 𝒟 v) hv_ne0.symm
    by_cases hv1 : nodeInfectionProb 𝒟 v = 1
    · exact Or.inl ⟨hvS, hv1⟩
    · exact Or.inr ⟨hve, hvS, hv_pos, lt_of_le_of_ne (nodeInfectionProb_le_one 𝒟 v) hv1⟩

/-- Exact query cost of `individualTestTree 𝒟 S`: equals the number of uncertain vertices in `S`. -/
lemma hypergraphCost_individualTestTree (𝒟 : PMF (Finset V)) (S e : Finset V) :
    hypergraphCost (individualTestTree 𝒟 S) e =
      (by classical exact
        (S.filter fun v ↦ 0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1).card) := by
  classical
  rw [individualTestTree_def]
  dsimp only
  rw [hypergraphCost_individualTestListTree, Finset.length_toList]

/-- Query cost upper bound `hypergraphCost (individualTestTree 𝒟 S) e ≤ S.card`. -/
lemma hypergraphCost_individualTestTree_le (𝒟 : PMF (Finset V)) (S e : Finset V) :
    hypergraphCost (individualTestTree 𝒟 S) e ≤ S.card := by
  classical
  rw [hypergraphCost_individualTestTree]
  exact Finset.card_filter_le S _

/-- `individualTestTree 𝒟 S` queries only uncertain vertices in `S`. -/
lemma queriesSubset_individualTestTree (𝒟 : PMF (Finset V)) (S : Finset V) :
    QueriesSubset
      (by classical exact S.filter fun v ↦ 0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1)
      (individualTestTree 𝒟 S) := by
  classical
  rw [individualTestTree_def]
  dsimp only
  refine queriesSubset_individualTestListTree _ _ _ fun v hv ↦ ?_
  simpa using hv

/-- Every queried pool in `individualTestTree 𝒟 S` is a singleton `{v}` with
`0 < nodeInfectionProb 𝒟 v < 1`. -/
lemma individualTestTree_queries_singleton (𝒟 : PMF (Finset V)) (S : Finset V) :
    AllQueriesSatisfy
      (fun Q ↦ ∃ v ∈ S, Q = {v} ∧ 0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1)
      (individualTestTree 𝒟 S) := by
  classical
  rw [individualTestTree_def]
  dsimp only
  refine allQueriesSatisfy_individualTestListTree _ _ _ fun v hv ↦ ?_
  rw [Finset.mem_toList, Finset.mem_filter] at hv
  exact ⟨v, hv.1, rfl, hv.2.1, hv.2.2⟩

/-- Stage-2 tree for `d`-regular hypergraphs: if `Erem.card < S.card`, sequentially tests `S \ e`
for `e ∈ Erem.toList`; otherwise falls back to `individualTestTree 𝒟 S`. -/
noncomputable def regularStage2Tree (𝒟 : PMF (Finset V)) (S : Finset V)
    (Erem : Finset (Finset V)) : QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  if Erem.card < S.card then
    regularSeqTestTree S Erem.toList
  else
    individualTestTree 𝒟 S

/-- Definitional unfolding of `regularStage2Tree`. -/
lemma regularStage2Tree_def (𝒟 : PMF (Finset V)) (S : Finset V) (Erem : Finset (Finset V)) :
    regularStage2Tree 𝒟 S Erem =
      if Erem.card < S.card then regularSeqTestTree S Erem.toList
      else individualTestTree 𝒟 S := by rfl

/-- Exact recovery of `regularStage2Tree 𝒟 S Erem` when `Erem` is `d`-uniform and contains all
edges in `𝒟.support`, all contained in `S`. -/
lemma hypergraphEval_regularStage2Tree (𝒟 : PMF (Finset V)) (S : Finset V)
    (Erem : Finset (Finset V)) (d : ℕ) (hErem : ∀ e ∈ Erem, e.card = d)
    (h𝒟 : ∀ e ∈ 𝒟.support, e ∈ Erem ∧ e ⊆ S) {e : Finset V} (he : e ∈ 𝒟.support) :
    hypergraphEval (regularStage2Tree 𝒟 S Erem) e = e := by
  rw [regularStage2Tree_def]
  split_ifs with hlt
  · obtain ⟨heE, heS⟩ := h𝒟 e he
    exact hypergraphEval_regularSeqTestTree heS (hErem e heE) Erem.toList
      (Finset.mem_toList.mpr heE) fun f hf ↦ hErem f (Finset.mem_toList.mp hf)
  · exact hypergraphEval_individualTestTree 𝒟 S he (h𝒟 e he).2

/-- Query cost upper bound `hypergraphCost (regularStage2Tree 𝒟 S Erem) e ≤ min Erem.card S.card`.
-/
lemma hypergraphCost_regularStage2Tree_le (𝒟 : PMF (Finset V)) (S : Finset V)
    (Erem : Finset (Finset V)) (e : Finset V) :
    hypergraphCost (regularStage2Tree 𝒟 S Erem) e ≤ min Erem.card S.card := by
  rw [regularStage2Tree_def]
  split_ifs with hlt
  · have h1 : hypergraphCost (regularSeqTestTree S Erem.toList) e ≤ Erem.card := by
      simpa [Finset.length_toList] using hypergraphCost_regularSeqTestTree_le S e Erem.toList
    exact h1.trans (le_min le_rfl hlt.le)
  · have h1 := hypergraphCost_individualTestTree_le 𝒟 S e
    exact h1.trans (le_min (Nat.le_of_not_lt hlt) le_rfl)

end Stage2Trees

/-! ### 4. Algorithm 1 (`greedyAdaptiveTree`) and Regular Variant -/

section GreedyAdaptiveAlg

section UniqueEdge

variable {V : Type*}

private lemma exists_toReal_eq_one_unique (𝒟 : PMF (Finset V)) {e₀ e : Finset V}
    (h1 : (𝒟 e₀).toReal = 1) (he : e ∈ 𝒟.support) : e = e₀ := by
  classical
  by_contra hne
  have hpos : 0 < (𝒟 e).toReal := (mem_support_iff_toReal_pos 𝒟 e).mp he
  have hsum_le : ∑ f ∈ ({e₀, e} : Finset (Finset V)), 𝒟 f ≤ 1 := by
    rw [← 𝒟.tsum_coe]
    exact sum_le_tsum ({e₀, e} : Finset (Finset V))
  rw [Finset.sum_pair (Ne.symm hne)] at hsum_le
  have hle_toReal : (𝒟 e₀).toReal + (𝒟 e).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
    rwa [ENNReal.toReal_add (𝒟.apply_ne_top e₀) (𝒟.apply_ne_top e), ENNReal.toReal_one] at h
  linarith

end UniqueEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma greedy_hS₀ (𝒟 : PMF (Finset V)) {c : ℝ} (hc0 : 0 < c) :
    1 - c < subsetWeight 𝒟 (activeVertices 𝒟) := by
  rw [subsetWeight_activeVertices]; linarith

lemma greedy_hneg (𝒟 : PMF (Finset V)) {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1 / 2) :
    0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟)),
      (𝒟 e).toReal := by
  rw [sum_filter_subset_toReal]
  rcases greedySplitSet_spec 𝒟 c (activeVertices 𝒟) (greedy_hS₀ 𝒟 hc0) with ⟨h, _⟩ | ⟨h, _⟩
  · linarith
  · linarith

lemma greedy_hpos_of_le (𝒟 : PMF (Finset V)) {c : ℝ} (hc0 : 0 < c) {S' : Finset V}
    (hw : subsetWeight 𝒟 S' ≤ 1 - c) :
    0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal := by
  rw [sum_filter_not_subset_toReal]; linarith

lemma greedy_card_pos (𝒟 : PMF (Finset V)) {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1 / 2)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter
      (fun e ↦ ¬ e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟)), (𝒟 e).toReal) :
    supportCard (posPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) hpos) <
      supportCard 𝒟 := by
  refine posPosterior_support_card_lt 𝒟 _ hpos ?_
  rcases greedySplitSet_spec 𝒟 c (activeVertices 𝒟) (greedy_hS₀ 𝒟 hc0) with ⟨h, _⟩ | ⟨h, _⟩
  · linarith
  · linarith

lemma greedy_card_neg (𝒟 : PMF (Finset V)) {c : ℝ} (hc0 : 0 < c)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter
      (fun e ↦ e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟)), (𝒟 e).toReal)
    (hle : subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c) :
    supportCard (negPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) hneg) <
      supportCard 𝒟 :=
  negPosterior_support_card_lt 𝒟 _ hneg (by linarith)

/-- Shared one-step Stage-1 branching combinator for Algorithm 1 trees and metrics. -/
@[expose] noncomputable def greedyStep {α : Type*}
    (𝒟 : PMF (Finset V)) (c : ℝ) (outLeaf : α)
    (uniqueLeaf : (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) → α)
    (balBranch : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal)
      (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 →
      supportCard (negPosterior 𝒟 S' hneg) < supportCard 𝒟 → α)
    (unbalPos : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 → α)
    (unbalBranch : ∀ (_S₀ S' : Finset V),
      0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal → Option α → α) : α :=
  by classical exact (
    if hc : 0 < c ∧ c < 1 / 2 then
      if h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1 then uniqueLeaf h1
      else
        let S₀ := activeVertices 𝒟
        let S' := greedySplitSet 𝒟 c S₀
        have hneg := greedy_hneg 𝒟 hc.1 hc.2
        if hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c then
          have hpos := greedy_hpos_of_le 𝒟 hc.1 hbal.2
          balBranch S₀ S' hpos hneg
            (greedy_card_pos 𝒟 hc.1 hc.2 hpos) (greedy_card_neg 𝒟 hc.1 hneg hbal.2)
        else
          let posOpt :=
            if hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal then
              some (unbalPos S₀ S' hpos (greedy_card_pos 𝒟 hc.1 hc.2 hpos))
            else none
          unbalBranch S₀ S' hneg posOpt
    else outLeaf)

/-- Unfolding equation for `greedyStep`. -/
lemma greedyStep_def {α : Type*}
    (𝒟 : PMF (Finset V)) (c : ℝ) (outLeaf : α)
    (uniqueLeaf : (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) → α)
    (balBranch : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal)
      (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 →
      supportCard (negPosterior 𝒟 S' hneg) < supportCard 𝒟 → α)
    (unbalPos : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 → α)
    (unbalBranch : ∀ (_S₀ S' : Finset V),
      0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal → Option α → α) :
    greedyStep 𝒟 c outLeaf uniqueLeaf balBranch unbalPos unbalBranch =
      (by classical exact (
        if hc : 0 < c ∧ c < 1 / 2 then
          if h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1 then uniqueLeaf h1
          else
            let S₀ := activeVertices 𝒟
            let S' := greedySplitSet 𝒟 c S₀
            have hneg := greedy_hneg 𝒟 hc.1 hc.2
            if hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c then
              have hpos := greedy_hpos_of_le 𝒟 hc.1 hbal.2
              balBranch S₀ S' hpos hneg
                (greedy_card_pos 𝒟 hc.1 hc.2 hpos) (greedy_card_neg 𝒟 hc.1 hneg hbal.2)
            else
              let posOpt :=
                if hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal then
                  some (unbalPos S₀ S' hpos (greedy_card_pos 𝒟 hc.1 hc.2 hpos))
                else none
              unbalBranch S₀ S' hneg posOpt
        else outLeaf)) := rfl

lemma greedyStep_of_not_hc {α : Type*}
    {𝒟 : PMF (Finset V)} {c : ℝ} (hc : ¬ (0 < c ∧ c < 1 / 2)) (outLeaf : α)
    (uniqueLeaf : (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) → α)
    (balBranch : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal)
      (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 →
      supportCard (negPosterior 𝒟 S' hneg) < supportCard 𝒟 → α)
    (unbalPos : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 → α)
    (unbalBranch : ∀ (_S₀ S' : Finset V),
      0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal → Option α → α) :
    greedyStep 𝒟 c outLeaf uniqueLeaf balBranch unbalPos unbalBranch = outLeaf := by
  rw [greedyStep_def, dite_eq_right hc]

lemma greedyStep_of_unique {α : Type*}
    {𝒟 : PMF (Finset V)} {c : ℝ} (hc : 0 < c ∧ c < 1 / 2)
    (h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) (outLeaf : α)
    (uniqueLeaf : (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) → α)
    (balBranch : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal)
      (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 →
      supportCard (negPosterior 𝒟 S' hneg) < supportCard 𝒟 → α)
    (unbalPos : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 → α)
    (unbalBranch : ∀ (_S₀ S' : Finset V),
      0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal → Option α → α) :
    greedyStep 𝒟 c outLeaf uniqueLeaf balBranch unbalPos unbalBranch = uniqueLeaf h1 := by
  rw [greedyStep_def, dite_eq_left hc, dite_eq_left h1]

lemma greedyStep_of_bal {α : Type*}
    {𝒟 : PMF (Finset V)} {c : ℝ} (hc : 0 < c ∧ c < 1 / 2)
    (h1 : ¬ ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1)
    (hbal : c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
      subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c)
    (outLeaf : α) (uniqueLeaf : (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) → α)
    (balBranch : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal)
      (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 →
      supportCard (negPosterior 𝒟 S' hneg) < supportCard 𝒟 → α)
    (unbalPos : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 → α)
    (unbalBranch : ∀ (_S₀ S' : Finset V),
      0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal → Option α → α) :
    greedyStep 𝒟 c outLeaf uniqueLeaf balBranch unbalPos unbalBranch =
      balBranch (activeVertices 𝒟) (greedySplitSet 𝒟 c (activeVertices 𝒟))
        (greedy_hpos_of_le 𝒟 hc.1 hbal.2) (greedy_hneg 𝒟 hc.1 hc.2)
        (greedy_card_pos 𝒟 hc.1 hc.2 (greedy_hpos_of_le 𝒟 hc.1 hbal.2))
        (greedy_card_neg 𝒟 hc.1 (greedy_hneg 𝒟 hc.1 hc.2) hbal.2) := by
  rw [greedyStep_def, dite_eq_left hc, dite_eq_right h1]
  exact dite_eq_left hbal

lemma greedyStep_of_unbal {α : Type*}
    {𝒟 : PMF (Finset V)} {c : ℝ} (hc : 0 < c ∧ c < 1 / 2)
    (h1 : ¬ ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1)
    (hbal : ¬ (c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
      subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c))
    (outLeaf : α) (uniqueLeaf : (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) → α)
    (balBranch : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal)
      (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 →
      supportCard (negPosterior 𝒟 S' hneg) < supportCard 𝒟 → α)
    (unbalPos : ∀ (_S₀ S' : Finset V)
      (hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal),
      supportCard (posPosterior 𝒟 S' hpos) < supportCard 𝒟 → α)
    (unbalBranch : ∀ (_S₀ S' : Finset V),
      0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal → Option α → α) :
    greedyStep 𝒟 c outLeaf uniqueLeaf balBranch unbalPos unbalBranch =
      (by classical exact (
        let S₀ := activeVertices 𝒟
        let S' := greedySplitSet 𝒟 c S₀
        unbalBranch S₀ S' (greedy_hneg 𝒟 hc.1 hc.2)
          (if hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal then
            some (unbalPos S₀ S' hpos (greedy_card_pos 𝒟 hc.1 hc.2 hpos))
          else none))) := by
  rw [greedyStep_def, dite_eq_left hc, dite_eq_right h1]
  exact dite_eq_right hbal

/-- Parameterized two-stage greedy adaptive group testing tree with pluggable Stage-2 strategy
`stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V)`. -/
noncomputable def greedyAdaptiveTreeWith
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) (c : ℝ) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  greedyStep 𝒟 c (.leaf ∅)
    (fun h1 ↦ .leaf (Classical.choose h1))
    (fun S₀ S' hpos hneg _ _ ↦
      .node (S₀ \ S') fun b ↦
        if b then greedyAdaptiveTreeWith stage2 (posPosterior 𝒟 S' hpos) c
        else greedyAdaptiveTreeWith stage2 (negPosterior 𝒟 S' hneg) c)
    (fun _ S' hpos _ ↦ greedyAdaptiveTreeWith stage2 (posPosterior 𝒟 S' hpos) c)
    (fun S₀ S' hneg posOpt ↦
      .node (S₀ \ S') fun b ↦
        if b then posOpt.getD (.leaf ∅) else stage2 (negPosterior 𝒟 S' hneg) S')
termination_by supportCard 𝒟

/-- Unfolding equation for `greedyAdaptiveTreeWith`. -/
lemma greedyAdaptiveTreeWith_def
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) (c : ℝ) :
    greedyAdaptiveTreeWith stage2 𝒟 c =
      greedyStep 𝒟 c (.leaf ∅)
        (fun h1 ↦ .leaf (Classical.choose h1))
        (fun S₀ S' hpos hneg _ _ ↦
          .node (S₀ \ S') fun b ↦
            if b then greedyAdaptiveTreeWith stage2 (posPosterior 𝒟 S' hpos) c
            else greedyAdaptiveTreeWith stage2 (negPosterior 𝒟 S' hneg) c)
        (fun _ S' hpos _ ↦ greedyAdaptiveTreeWith stage2 (posPosterior 𝒟 S' hpos) c)
        (fun S₀ S' hneg posOpt ↦
          .node (S₀ \ S') fun b ↦
            if b then posOpt.getD (.leaf ∅) else stage2 (negPosterior 𝒟 S' hneg) S') := by
  rw [greedyAdaptiveTreeWith]

/-- Algorithm 1: two-stage greedy adaptive group testing using `individualTestTree` in Stage 2.
-/
noncomputable def greedyAdaptiveTree (𝒟 : PMF (Finset V)) (c : ℝ) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  greedyAdaptiveTreeWith individualTestTree 𝒟 c

/-- Definitional unfolding of `greedyAdaptiveTree`. -/
lemma greedyAdaptiveTree_def (𝒟 : PMF (Finset V)) (c : ℝ) :
    greedyAdaptiveTree 𝒟 c = greedyAdaptiveTreeWith individualTestTree 𝒟 c := by rfl

/-- Regular-hypergraph variant of Algorithm 1 using `regularStage2Tree` in Stage 2. -/
noncomputable def regularGreedyAdaptiveTree (𝒟 : PMF (Finset V)) (c : ℝ) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  greedyAdaptiveTreeWith
    (fun 𝒟' S ↦ regularStage2Tree 𝒟' S (by classical exact Finset.univ.filter fun e ↦ 𝒟' e ≠ 0))
    𝒟 c

/-- Definitional unfolding of `regularGreedyAdaptiveTree`. -/
lemma regularGreedyAdaptiveTree_def (𝒟 : PMF (Finset V)) (c : ℝ) :
    regularGreedyAdaptiveTree 𝒟 c =
      greedyAdaptiveTreeWith
        (fun 𝒟' S ↦
          regularStage2Tree 𝒟' S (by classical exact Finset.univ.filter fun e ↦ 𝒟' e ≠ 0))
        𝒟 c := by rfl

/-- Joint Stage-1 tracker returning `(stage1Cost, stage2PosteriorMu, stage2SetCard)` along the
execution path of `e`. -/
noncomputable def greedyStage1Metrics (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    ℕ × ℝ × ℕ :=
  greedyStep 𝒟 c (0, 0, 0)
    (fun _ ↦ (0, 0, 0))
    (fun S₀ S' hpos hneg _ _ ↦
      (fun sub : ℕ × ℝ × ℕ ↦ (1 + sub.1, sub.2))
        (if groupOracle (edgeIndicator e) (S₀ \ S') then
          greedyStage1Metrics (posPosterior 𝒟 S' hpos) c e
        else greedyStage1Metrics (negPosterior 𝒟 S' hneg) c e))
    (fun _ S' hpos _ ↦ greedyStage1Metrics (posPosterior 𝒟 S' hpos) c e)
    (fun S₀ S' hneg posOpt ↦
      if groupOracle (edgeIndicator e) (S₀ \ S') then
        Option.elim posOpt (1, 0, 0) (fun sub ↦ (1 + sub.1, sub.2))
      else (1, expectedInfections (negPosterior 𝒟 S' hneg), S'.card))
termination_by supportCard 𝒟

/-- Unfolding equation for `greedyStage1Metrics`. -/
lemma greedyStage1Metrics_def (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    greedyStage1Metrics 𝒟 c e =
      greedyStep 𝒟 c (0, 0, 0)
        (fun _ ↦ (0, 0, 0))
        (fun S₀ S' hpos hneg _ _ ↦
          (fun sub : ℕ × ℝ × ℕ ↦ (1 + sub.1, sub.2))
            (if groupOracle (edgeIndicator e) (S₀ \ S') then
              greedyStage1Metrics (posPosterior 𝒟 S' hpos) c e
            else greedyStage1Metrics (negPosterior 𝒟 S' hneg) c e))
        (fun _ S' hpos _ ↦ greedyStage1Metrics (posPosterior 𝒟 S' hpos) c e)
        (fun S₀ S' hneg posOpt ↦
          if groupOracle (edgeIndicator e) (S₀ \ S') then
            Option.elim posOpt (1, 0, 0) (fun sub ↦ (1 + sub.1, sub.2))
          else (1, expectedInfections (negPosterior 𝒟 S' hneg), S'.card)) := by
  rw [greedyStage1Metrics]

/-- Number of Stage-1 group tests performed by `greedyAdaptiveTreeWith` on target edge `e`. -/
noncomputable def greedyStage1Cost (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) : ℕ :=
  (greedyStage1Metrics 𝒟 c e).1

lemma greedyStage1Cost_def (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    greedyStage1Cost 𝒟 c e = (greedyStage1Metrics 𝒟 c e).1 := by rfl

/-- Posterior mean number of infected vertices at entry to Stage 2 along the path of `e`. -/
noncomputable def greedyStage2PosteriorMu (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) : ℝ :=
  (greedyStage1Metrics 𝒟 c e).2.1

lemma greedyStage2PosteriorMu_def (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    greedyStage2PosteriorMu 𝒟 c e = (greedyStage1Metrics 𝒟 c e).2.1 := by rfl

/-- Cardinality of the Stage-2 candidate set `S'` at entry to Stage 2 along the path of `e`. -/
noncomputable def greedyStage2SetCard (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) : ℕ :=
  (greedyStage1Metrics 𝒟 c e).2.2

lemma greedyStage2SetCard_def (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    greedyStage2SetCard 𝒟 c e = (greedyStage1Metrics 𝒟 c e).2.2 := by rfl

/-- Number of Stage-2 group tests performed by `greedyAdaptiveTreeWith stage2` on target `e`. -/
noncomputable def greedyStage2Cost
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) : ℕ :=
  greedyStep 𝒟 c 0
    (fun _ ↦ 0)
    (fun S₀ S' hpos hneg _ _ ↦
      if groupOracle (edgeIndicator e) (S₀ \ S') then
        greedyStage2Cost stage2 (posPosterior 𝒟 S' hpos) c e
      else greedyStage2Cost stage2 (negPosterior 𝒟 S' hneg) c e)
    (fun _ S' hpos _ ↦ greedyStage2Cost stage2 (posPosterior 𝒟 S' hpos) c e)
    (fun S₀ S' hneg posOpt ↦
      if groupOracle (edgeIndicator e) (S₀ \ S') then posOpt.getD 0
      else hypergraphCost (stage2 (negPosterior 𝒟 S' hneg) S') e)
termination_by supportCard 𝒟

/-- Unfolding equation for `greedyStage2Cost`. -/
lemma greedyStage2Cost_def
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    greedyStage2Cost stage2 𝒟 c e =
      greedyStep 𝒟 c 0
        (fun _ ↦ 0)
        (fun S₀ S' hpos hneg _ _ ↦
          if groupOracle (edgeIndicator e) (S₀ \ S') then
            greedyStage2Cost stage2 (posPosterior 𝒟 S' hpos) c e
          else greedyStage2Cost stage2 (negPosterior 𝒟 S' hneg) c e)
        (fun _ S' hpos _ ↦ greedyStage2Cost stage2 (posPosterior 𝒟 S' hpos) c e)
        (fun S₀ S' hneg posOpt ↦
          if groupOracle (edgeIndicator e) (S₀ \ S') then posOpt.getD 0
          else hypergraphCost (stage2 (negPosterior 𝒟 S' hneg) S') e) := by
  rw [greedyStage2Cost]

/-- Exact Stage-1 / Stage-2 cost decomposition of `greedyAdaptiveTreeWith`. -/
theorem hypergraphCost_greedyAdaptiveTreeWith_eq
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    hypergraphCost (greedyAdaptiveTreeWith stage2 𝒟 c) e =
      greedyStage1Cost 𝒟 c e + greedyStage2Cost stage2 𝒟 c e := by
  classical
  rw [greedyAdaptiveTreeWith_def, greedyStage1Cost_def, greedyStage1Metrics_def,
    greedyStage2Cost_def]
  by_cases hc : 0 < c ∧ c < 1 / 2
  · by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
    · rw [greedyStep_of_unique hc h1, greedyStep_of_unique hc h1, greedyStep_of_unique hc h1,
        hypergraphCost_leaf]
    · by_cases hbal : c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
          subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c
      · rw [greedyStep_of_bal hc h1 hbal, greedyStep_of_bal hc h1 hbal,
          greedyStep_of_bal hc h1 hbal, hypergraphCost_node]
        cases groupOracle (edgeIndicator e)
            (activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have _ := greedy_card_neg 𝒟 hc.1 (greedy_hneg 𝒟 hc.1 hc.2) hbal.2
          have ih := hypergraphCost_greedyAdaptiveTreeWith_eq stage2
            (negPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) (greedy_hneg 𝒟 hc.1 hc.2))
            c e
          rw [greedyStage1Cost_def] at ih; omega
        · simp only [↓reduceIte]
          have hpos := greedy_hpos_of_le 𝒟 hc.1 hbal.2
          have _ := greedy_card_pos 𝒟 hc.1 hc.2 hpos
          have ih := hypergraphCost_greedyAdaptiveTreeWith_eq stage2
            (posPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) hpos) c e
          rw [greedyStage1Cost_def] at ih; omega
      · rw [greedyStep_of_unbal hc h1 hbal, greedyStep_of_unbal hc h1 hbal,
          greedyStep_of_unbal hc h1 hbal]
        dsimp only
        rw [hypergraphCost_node]
        cases groupOracle (edgeIndicator e)
            (activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟))
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          by_cases hpos : 0 < ∑ f ∈ Finset.univ.filter
              (fun f ↦ ¬ f ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟)), (𝒟 f).toReal
          · rw [dite_eq_left hpos, dite_eq_left hpos, dite_eq_left hpos]
            simp only [Option.getD_some, Option.elim_some]
            have _ := greedy_card_pos 𝒟 hc.1 hc.2 hpos
            have ih := hypergraphCost_greedyAdaptiveTreeWith_eq stage2
              (posPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) hpos) c e
            rw [greedyStage1Cost_def] at ih; omega
          · rw [dite_eq_right hpos, dite_eq_right hpos, dite_eq_right hpos]
            simp only [Option.getD_none, Option.elim_none, hypergraphCost_leaf]
  · rw [greedyStep_of_not_hc hc, greedyStep_of_not_hc hc, greedyStep_of_not_hc hc,
      hypergraphCost_leaf]
termination_by supportCard 𝒟

lemma negPosterior_subset_of_mem_support (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S), (𝒟 e).toReal)
    {e : Finset V} (he : e ∈ (negPosterior 𝒟 S hneg).support) : e ⊆ S := by
  rw [mem_support_iff_toReal_pos, negPosterior_toReal] at he
  by_contra hsub
  simp [hsub] at he

private lemma groupOracle_active_sdiff_eq_true_iff (𝒟 : PMF (Finset V)) (S' e : Finset V)
    (he : e ∈ 𝒟.support) :
    groupOracle (edgeIndicator e) (activeVertices 𝒟 \ S') = true ↔ ¬ e ⊆ S' := by
  have heS₀ : e ⊆ activeVertices 𝒟 := fun v hv ↦ by
    rw [mem_activeVertices]
    have hne : nodeInfectionProb 𝒟 v ≠ 0 :=
      fun h0 ↦ (nodeInfectionProb_eq_zero_iff 𝒟 v).mp h0 e ((𝒟.mem_support_iff e).mp he) hv
    exact lt_of_le_of_ne (nodeInfectionProb_nonneg 𝒟 v) hne.symm
  rw [groupOracle_edgeIndicator_eq_true_iff]
  constructor
  · rintro ⟨v, hv⟩ hsub
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (hsub (Finset.mem_inter.mp hv).1)
  · intro hnsub
    obtain ⟨v, hve, hvS'⟩ := Finset.not_subset.mp hnsub
    exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_sdiff.mpr ⟨heS₀ hve, hvS'⟩⟩⟩

private lemma groupOracle_active_sdiff_eq_false_iff (𝒟 : PMF (Finset V)) (S' e : Finset V)
    (he : e ∈ 𝒟.support) :
    groupOracle (edgeIndicator e) (activeVertices 𝒟 \ S') = false ↔ e ⊆ S' := by
  rw [← Bool.not_eq_true, groupOracle_active_sdiff_eq_true_iff 𝒟 S' e he, not_not]

/-- General zero-error theorem for `greedyAdaptiveTreeWith` given a sound Stage-2 builder. -/
theorem hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (P : PMF (Finset V) → Prop)
    (hP_pos : ∀ 𝒟 S hpos, P 𝒟 → P (posPosterior 𝒟 S hpos))
    (hP_neg : ∀ 𝒟 S hneg, P 𝒟 → P (negPosterior 𝒟 S hneg))
    (hstage2 : ∀ 𝒟' S' e, P 𝒟' → (∀ f ∈ 𝒟'.support, f ⊆ S') → e ∈ 𝒟'.support →
      hypergraphEval (stage2 𝒟' S') e = e)
    (𝒟 : PMF (Finset V)) (hP : P 𝒟) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    hypergraphErrorProb 𝒟 (greedyAdaptiveTreeWith stage2 𝒟 c) = 0 := by
  classical
  rw [hypergraphErrorProb_eq_zero_iff]
  intro e he
  have he_supp : e ∈ 𝒟.support := (PMF.mem_support_iff 𝒟 e).mpr he
  have he_pos : 0 < (𝒟 e).toReal := (mem_support_iff_toReal_pos 𝒟 e).mp he_supp
  rw [greedyAdaptiveTreeWith_def]
  have hc : 0 < c ∧ c < 1 / 2 := ⟨hc0, hc1⟩
  by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
  · rw [greedyStep_of_unique hc h1, hypergraphEval_leaf]
    exact (exists_toReal_eq_one_unique 𝒟 (Classical.choose_spec h1) he_supp).symm
  · by_cases hbal : c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
        subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c
    · rw [greedyStep_of_bal hc h1 hbal, hypergraphEval_node]
      have hneg := greedy_hneg 𝒟 hc0 hc1
      have hpos := greedy_hpos_of_le 𝒟 hc0 hbal.2
      cases hb : groupOracle (edgeIndicator e)
          (activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have he_sub : e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) :=
          (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he_supp).mp hb
        have _ := greedy_card_neg 𝒟 hc0 hneg hbal.2
        have hih := hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero stage2 P hP_pos hP_neg
          hstage2 (negPosterior 𝒟 _ hneg) (hP_neg 𝒟 _ hneg hP) hc0 hc1
        rw [hypergraphErrorProb_eq_zero_iff] at hih
        refine hih e ?_
        rw [← PMF.mem_support_iff, mem_support_iff_toReal_pos, negPosterior_toReal,
          ite_eq_left_iff.mpr fun h ↦ absurd he_sub h]
        exact div_pos he_pos (by rw [← sum_filter_subset_toReal]; exact hneg)
      · simp only [↓reduceIte]
        have he_nsub : ¬ e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) :=
          (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he_supp).mp hb
        have _ := greedy_card_pos 𝒟 hc0 hc1 hpos
        have hih := hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero stage2 P hP_pos hP_neg
          hstage2 (posPosterior 𝒟 _ hpos) (hP_pos 𝒟 _ hpos hP) hc0 hc1
        rw [hypergraphErrorProb_eq_zero_iff] at hih
        refine hih e ?_
        rw [← PMF.mem_support_iff, mem_support_iff_toReal_pos, posPosterior_toReal,
          ite_eq_left_iff.mpr fun h ↦ absurd he_nsub h]
        exact div_pos he_pos (by rw [← sum_filter_not_subset_toReal]; exact hpos)
    · rw [greedyStep_of_unbal hc h1 hbal]
      dsimp only
      rw [hypergraphEval_node]
      have hneg := greedy_hneg 𝒟 hc0 hc1
      cases hb : groupOracle (edgeIndicator e)
          (activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have he_sub : e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) :=
          (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he_supp).mp hb
        refine hstage2 (negPosterior 𝒟 _ hneg) _ e (hP_neg 𝒟 _ hneg hP)
          (fun f hf ↦ negPosterior_subset_of_mem_support 𝒟 _ hneg hf) ?_
        rw [mem_support_iff_toReal_pos, negPosterior_toReal,
          ite_eq_left_iff.mpr fun h ↦ absurd he_sub h]
        exact div_pos he_pos (by rw [← sum_filter_subset_toReal]; exact hneg)
      · simp only [↓reduceIte]
        have he_nsub : ¬ e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) :=
          (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he_supp).mp hb
        have hpos : 0 < ∑ f ∈ Finset.univ.filter
            (fun f ↦ ¬ f ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟)), (𝒟 f).toReal := by
          have hle : (𝒟 e).toReal ≤ ∑ f ∈ Finset.univ.filter
              (fun f ↦ ¬ f ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟)), (𝒟 f).toReal :=
            Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_nsub⟩)
          linarith
        rw [dite_eq_left hpos, Option.getD_some]
        have _ := greedy_card_pos 𝒟 hc0 hc1 hpos
        have hih := hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero stage2 P hP_pos hP_neg
          hstage2 (posPosterior 𝒟 _ hpos) (hP_pos 𝒟 _ hpos hP) hc0 hc1
        rw [hypergraphErrorProb_eq_zero_iff] at hih
        refine hih e ?_
        rw [← PMF.mem_support_iff, mem_support_iff_toReal_pos, posPosterior_toReal,
          ite_eq_left_iff.mpr fun h ↦ absurd he_nsub h]
        exact div_pos he_pos (by rw [← sum_filter_not_subset_toReal]; exact hpos)
termination_by supportCard 𝒟

/-- **Zero-error recovery of Algorithm 1 (`greedyAdaptiveTree`)** for any hyperedge prior `𝒟` and
any threshold `c ∈ (0, 1/2)`. -/
theorem hypergraphErrorProb_greedyAdaptiveTree_eq_zero (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    hypergraphErrorProb 𝒟 (greedyAdaptiveTree 𝒟 c) = 0 := by
  rw [greedyAdaptiveTree_def]
  exact hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero individualTestTree (fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun 𝒟' S' e _ hsub he ↦ hypergraphEval_individualTestTree 𝒟' S' he (hsub e he))
    𝒟 trivial hc0 hc1

/-- **Zero-error recovery of `regularGreedyAdaptiveTree`** for any `d`-regular hyperedge prior
`𝒟` and `c ∈ (0, 1/2)`. -/
theorem hypergraphErrorProb_regularGreedyAdaptiveTree_eq_zero (𝒟 : PMF (Finset V)) (d : ℕ)
    (hreg : ∀ e ∈ 𝒟.support, e.card = d) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    hypergraphErrorProb 𝒟 (regularGreedyAdaptiveTree 𝒟 c) = 0 := by
  classical
  rw [regularGreedyAdaptiveTree_def]
  refine hypergraphErrorProb_greedyAdaptiveTreeWith_eq_zero
    (fun 𝒟' S ↦ regularStage2Tree 𝒟' S (Finset.univ.filter fun e ↦ 𝒟' e ≠ 0))
    (fun 𝒟' ↦ ∀ e ∈ 𝒟'.support, e.card = d)
    (fun 𝒟' S' hpos hP e he ↦ hP e (posPosterior_support_subset 𝒟' S' hpos he))
    (fun 𝒟' S' hneg hP e he ↦ hP e (negPosterior_support_subset 𝒟' S' hneg he))
    (fun 𝒟' S' e hP hsub he ↦ ?_) 𝒟 hreg hc0 hc1
  exact hypergraphEval_regularStage2Tree 𝒟' S' (Finset.univ.filter fun f ↦ 𝒟' f ≠ 0) d
    (fun f hf ↦ hP f ((PMF.mem_support_iff 𝒟' f).mpr (Finset.mem_filter.mp hf).2))
    (fun f hf ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, (PMF.mem_support_iff 𝒟' f).mp hf⟩,
      hsub f hf⟩)
    he

end GreedyAdaptiveAlg

end ProbabilityTheory
