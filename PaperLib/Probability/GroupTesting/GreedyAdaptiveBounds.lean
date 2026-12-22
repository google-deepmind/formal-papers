module

public import PaperLib.Probability.GroupTesting.GreedyAdaptive
public import PaperLib.Probability.GroupTesting.CommunityEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cost Bounds and Truncated Analysis for Greedy Adaptive Group Testing

Quantitative query-complexity upper bounds and query-hygiene guarantees for the greedy adaptive
hypergraph group testing trees in `PaperLib.Probability.GroupTesting.GreedyAdaptive`, together
with the truncated modified tree for general hyperedge priors:

1. **Query hygiene**: exclusion of vertices with marginal infection probability `0` or `1` from
   every queried pool of the two-stage greedy adaptive tree.
2. **Stage-1 and Stage-2 bounds**: pointwise and expected Stage-1 logarithmic bounds, Stage-2
   individual-testing bounds via posterior expected infection count `μ'`, and the combined
   expected-cost bound for `greedyAdaptiveTree`.
3. **Bounded-edge-size and regular-hypergraph bounds**: specializations for `f₁ ≤ |e| ≤ f₂` or
   `|e| = d`, including the sparse-event bound for `regularGreedyAdaptiveTree`.
4. **Truncated modified tree**: `certainVertices`, `truncatedGreedyAdaptiveTree`, exact recovery
   for `|e| ≤ K + |certainVertices 𝒟|`, pointwise and expected cost bounds for `c ∈ (0, 1/3]`,
   concentration and Markov-tail corollaries, and a concrete witness on `Fin 4`.

All proofs use only standard Lean axioms.

## Formalization notes

None.

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

section PrivateHelpers

variable {V : Type*}

private lemma toReal_pos_iff_ne_zero (𝒟 : PMF (Finset V)) (e : Finset V) :
    0 < (𝒟 e).toReal ↔ 𝒟 e ≠ 0 := by
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun hne ↦ ?_⟩
  have h0 : (𝒟 e).toReal ≠ 0 := fun hz ↦
    ((ENNReal.toReal_eq_zero_iff (𝒟 e)).mp hz).elim hne (𝒟.apply_ne_top e)
  exact lt_of_le_of_ne ENNReal.toReal_nonneg h0.symm

private lemma mem_support_iff_toReal_pos (𝒟 : PMF (Finset V)) (e : Finset V) :
    e ∈ 𝒟.support ↔ 0 < (𝒟 e).toReal := by
  rw [PMF.mem_support_iff, toReal_pos_iff_ne_zero]

private lemma toReal_le_one (𝒟 : PMF (Finset V)) (e : Finset V) : (𝒟 e).toReal ≤ 1 := by
  have h : 𝒟 e ≤ 1 := by rw [← 𝒟.tsum_coe]; exact le_tsum (fun f ↦ 𝒟 f) e
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

private lemma exists_toReal_eq_one_unique (𝒟 : PMF (Finset V)) {e₀ e : Finset V}
    (h1 : (𝒟 e₀).toReal = 1) (he : e ∈ 𝒟.support) : e = e₀ := by
  classical
  by_contra hne
  have hpos : 0 < (𝒟 e).toReal := (mem_support_iff_toReal_pos 𝒟 e).mp he
  have hsum : ∑ f ∈ ({e₀, e} : Finset (Finset V)), 𝒟 f ≤ 1 := by
    rw [← 𝒟.tsum_coe]; exact sum_le_tsum ({e₀, e} : Finset (Finset V))
  rw [Finset.sum_pair (Ne.symm hne)] at hsum
  have hle := ENNReal.toReal_mono ENNReal.one_ne_top hsum
  rw [ENNReal.toReal_add (𝒟.apply_ne_top e₀) (𝒟.apply_ne_top e), ENNReal.toReal_one] at hle
  linarith

private lemma allQueriesSatisfy_mono {P₁ P₂ : Finset V → Prop} (himp : ∀ Q, P₁ Q → P₂ Q) :
    ∀ {T : QueryComplexity.DTree (Finset V) Bool (Finset V)},
      AllQueriesSatisfy P₁ T → AllQueriesSatisfy P₂ T
  | .leaf _, _ => allQueriesSatisfy_leaf _ _
  | .node Q k, h => by
      rw [allQueriesSatisfy_node] at h ⊢
      exact ⟨himp Q h.1, fun b ↦ allQueriesSatisfy_mono himp (h.2 b)⟩

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma supportCard_le_of_support_subset {𝒟₁ 𝒟₂ : PMF (Finset V)}
    (hsub : 𝒟₁.support ⊆ 𝒟₂.support) : supportCard 𝒟₁ ≤ supportCard 𝒟₂ := by
  classical
  rw [supportCard_def, supportCard_def]
  refine Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
  exact (PMF.mem_support_iff 𝒟₂ e).mp
    (hsub ((PMF.mem_support_iff 𝒟₁ e).mpr (Finset.mem_filter.mp he).2))

private lemma groupOracle_active_sdiff_eq_true_iff (𝒟 : PMF (Finset V)) (S' e : Finset V)
    (he : e ∈ 𝒟.support) :
    groupOracle (edgeIndicator e) (activeVertices 𝒟 \ S') = true ↔ ¬ e ⊆ S' := by
  have heS₀ : e ⊆ activeVertices 𝒟 := fun v hv ↦ by
    rw [mem_activeVertices]
    exact lt_of_le_of_ne (nodeInfectionProb_nonneg 𝒟 v) fun h0 ↦
      (nodeInfectionProb_eq_zero_iff 𝒟 v).mp h0.symm e ((𝒟.mem_support_iff e).mp he) hv
  rw [groupOracle_edgeIndicator_eq_true_iff]
  refine ⟨fun ⟨v, hv⟩ hsub ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
      (hsub (Finset.mem_inter.mp hv).1), fun hnsub ↦ ?_⟩
  obtain ⟨v, hve, hvS'⟩ := Finset.not_subset.mp hnsub
  exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_sdiff.mpr ⟨heS₀ hve, hvS'⟩⟩⟩

private lemma groupOracle_active_sdiff_eq_false_iff (𝒟 : PMF (Finset V)) (S' e : Finset V)
    (he : e ∈ 𝒟.support) :
    groupOracle (edgeIndicator e) (activeVertices 𝒟 \ S') = false ↔ e ⊆ S' := by
  rw [← Bool.not_eq_true, groupOracle_active_sdiff_eq_true_iff 𝒟 S' e he, not_not]

private lemma mem_posPosterior_support (𝒟 : PMF (Finset V)) (S : Finset V)
    (hpos : 0 < ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ f ⊆ S), (𝒟 f).toReal)
    {e : Finset V} (he : e ∈ 𝒟.support) (hnsub : ¬ e ⊆ S) :
    e ∈ (posPosterior 𝒟 S hpos).support := by
  rw [mem_support_iff_toReal_pos, posPosterior_toReal, ite_eq_left_iff.mpr fun h ↦ absurd hnsub h]
  exact div_pos ((mem_support_iff_toReal_pos 𝒟 e).mp he)
    (by rw [← sum_filter_not_subset_toReal]; exact hpos)

private lemma mem_negPosterior_support (𝒟 : PMF (Finset V)) (S : Finset V)
    (hneg : 0 < ∑ f ∈ Finset.univ.filter (fun f ↦ f ⊆ S), (𝒟 f).toReal)
    {e : Finset V} (he : e ∈ 𝒟.support) (hsub : e ⊆ S) :
    e ∈ (negPosterior 𝒟 S hneg).support := by
  rw [mem_support_iff_toReal_pos, negPosterior_toReal, ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
  exact div_pos ((mem_support_iff_toReal_pos 𝒟 e).mp he)
    (by rw [← sum_filter_subset_toReal]; exact hneg)

private lemma hpos_of_mem_support_not_subset (𝒟 : PMF (Finset V)) (S : Finset V)
    {e : Finset V} (he : e ∈ 𝒟.support) (hnsub : ¬ e ⊆ S) :
    0 < ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ f ⊆ S), (𝒟 f).toReal := by
  have he_pos : 0 < (𝒟 e).toReal := (mem_support_iff_toReal_pos 𝒟 e).mp he
  have hle : (𝒟 e).toReal ≤ ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ f ⊆ S), (𝒟 f).toReal :=
    Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnsub⟩)
  linarith

private lemma uncertain_of_support_subset {𝒟₁ 𝒟₂ : PMF (Finset V)}
    (hsub : 𝒟₁.support ⊆ 𝒟₂.support) {v : V}
    (h1 : 0 < nodeInfectionProb 𝒟₁ v ∧ nodeInfectionProb 𝒟₁ v < 1) :
    0 < nodeInfectionProb 𝒟₂ v ∧ nodeInfectionProb 𝒟₂ v < 1 := by
  refine ⟨lt_of_le_of_ne (nodeInfectionProb_nonneg 𝒟₂ v) fun h0 ↦ ?_,
    lt_of_le_of_ne (nodeInfectionProb_le_one 𝒟₂ v) fun h1_eq ↦ ?_⟩
  · have h10 : nodeInfectionProb 𝒟₁ v = 0 := (nodeInfectionProb_eq_zero_iff 𝒟₁ v).mpr fun e he ↦
      (nodeInfectionProb_eq_zero_iff 𝒟₂ v).mp h0.symm e
        ((PMF.mem_support_iff 𝒟₂ e).mp (hsub ((PMF.mem_support_iff 𝒟₁ e).mpr he)))
    linarith [h1.1]
  · have h11 : nodeInfectionProb 𝒟₁ v = 1 := (nodeInfectionProb_eq_one_iff 𝒟₁ v).mpr fun e he ↦
      (nodeInfectionProb_eq_one_iff 𝒟₂ v).mp h1_eq e
        ((PMF.mem_support_iff 𝒟₂ e).mp (hsub ((PMF.mem_support_iff 𝒟₁ e).mpr he)))
    linarith [h1.2]

private lemma log_ratio_nonneg {p c : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 1) :
    0 ≤ Real.log (1 / p) / Real.log (1 / (1 - c)) :=
  div_nonneg (Real.log_nonneg (one_le_one_div hp0 hp1))
    (Real.log_pos (one_lt_one_div (by linarith) (by linarith))).le

private lemma log_ratio_drop {p p' c : ℝ} (hp : 0 < p) (hp' : 0 < p')
    (hc0 : 0 < c) (hc1 : c < 1) (hge : p / (1 - c) ≤ p') :
    1 + Real.log (1 / p') / Real.log (1 / (1 - c)) ≤
      Real.log (1 / p) / Real.log (1 / (1 - c)) := by
  have h1c : 0 < 1 - c := by linarith
  have hlogc : 0 < Real.log (1 / (1 - c)) := Real.log_pos (one_lt_one_div h1c (by linarith))
  have hinv : 1 / p' ≤ (1 - c) / p := by
    rw [one_div, le_div_iff₀ hp, inv_mul_le_iff₀ hp']
    linarith [(div_le_iff₀ h1c).mp hge]
  have hlog_le := Real.log_le_log (one_div_pos.mpr hp') hinv
  have hlog_eq : Real.log ((1 - c) / p) = Real.log (1 / p) - Real.log (1 / (1 - c)) := by
    rw [Real.log_div h1c.ne' hp.ne', one_div, one_div, Real.log_inv, Real.log_inv]; ring
  rw [hlog_eq] at hlog_le
  have hdiv := div_le_div_of_nonneg_right hlog_le hlogc.le
  rw [sub_div, div_self hlogc.ne'] at hdiv
  linarith

private lemma log_ratio_mono {p p' c : ℝ} (hp : 0 < p) (hp' : 0 < p')
    (hc0 : 0 < c) (hc1 : c < 1) (hle : p ≤ p') :
    Real.log (1 / p') / Real.log (1 / (1 - c)) ≤
      Real.log (1 / p) / Real.log (1 / (1 - c)) :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (one_div_pos.mpr hp') (one_div_le_one_div_of_le hp hle))
    (Real.log_pos (one_lt_one_div (by linarith) (by linarith))).le

private lemma nodeInfectionProb_negPosterior_gt (𝒟 : PMF (Finset V)) (S' : Finset V) {c : ℝ}
    (_hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hS : 1 - c < subsetWeight 𝒟 S') (hmin : ∀ v ∈ S', subsetWeight 𝒟 (S'.erase v) < c)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal)
    {v : V} (hv : v ∈ S') :
    1 - 2 * c < nodeInfectionProb (negPosterior 𝒟 S' hneg) v := by
  have hprop := (stage2_weight_properties 𝒟 S' hS hmin).2.2.1 v hv
  have hw_pos : 0 < subsetWeight 𝒟 S' := by rw [← sum_filter_subset_toReal]; exact hneg
  have hnum_eq : nodeInfectionProb (negPosterior 𝒟 S' hneg) v =
      (∑ e : Finset V, if e ⊆ S' ∧ v ∈ e then (𝒟 e).toReal else 0) / subsetWeight 𝒟 S' := by
    rw [nodeInfectionProb_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [negPosterior_toReal]
    by_cases hve : v ∈ e <;> by_cases hsub : e ⊆ S' <;> simp [hve, hsub]
  rw [hnum_eq]
  have hge : (∑ e : Finset V, if e ⊆ S' ∧ v ∈ e then (𝒟 e).toReal else 0) ≤
      (∑ e : Finset V, if e ⊆ S' ∧ v ∈ e then (𝒟 e).toReal else 0) / subsetWeight 𝒟 S' := by
    rw [le_div_iff₀ hw_pos]
    exact mul_le_of_le_one_right (by linarith) (subsetWeight_le_one 𝒟 S')
  linarith

private lemma expectedInfections_negPosterior_ge_card_mul (𝒟 : PMF (Finset V)) (S' : Finset V)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hS : 1 - c < subsetWeight 𝒟 S') (hmin : ∀ v ∈ S', subsetWeight 𝒟 (S'.erase v) < c)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal) :
    (S'.card : ℝ) * (1 - 2 * c) ≤ expectedInfections (negPosterior 𝒟 S' hneg) := by
  rw [expectedInfections_def]
  calc
    (S'.card : ℝ) * (1 - 2 * c) = ∑ _v ∈ S', (1 - 2 * c) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ S', nodeInfectionProb (negPosterior 𝒟 S' hneg) v :=
        Finset.sum_le_sum fun v hv ↦
          (nodeInfectionProb_negPosterior_gt 𝒟 S' hc0 hc1 hS hmin hneg hv).le
    _ ≤ ∑ v : V, nodeInfectionProb (negPosterior 𝒟 S' hneg) v :=
        Finset.sum_le_univ_sum_of_nonneg fun v ↦ nodeInfectionProb_nonneg _ v

private lemma greedySupport_ind {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (P : PMF (Finset V) → Finset V → Prop)
    (hUnique : ∀ 𝒟 e, e ∈ 𝒟.support → (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) → P 𝒟 e)
    (hBalNeg : ∀ 𝒟 e, ¬ (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) →
      (hbal : c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
        subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c) →
      e ∈ 𝒟.support → e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) →
      P (negPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) (greedy_hneg 𝒟 hc0 hc1)) e → P 𝒟 e)
    (hBalPos : ∀ 𝒟 e, ¬ (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) →
      (hbal : c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
        subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c) →
      e ∈ 𝒟.support → ¬ e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) →
      P (posPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟))
        (greedy_hpos_of_le 𝒟 hc0 hbal.2)) e → P 𝒟 e)
    (hUnbalNeg : ∀ 𝒟 e, ¬ (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) →
      ¬ (c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
        subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c) →
      1 - c < subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) →
      (∀ v ∈ greedySplitSet 𝒟 c (activeVertices 𝒟),
        subsetWeight 𝒟 ((greedySplitSet 𝒟 c (activeVertices 𝒟)).erase v) < c) →
      e ∈ 𝒟.support → e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) → P 𝒟 e)
    (hUnbalPos : ∀ 𝒟 e, ¬ (∃ e₀ : Finset V, (𝒟 e₀).toReal = 1) →
      ¬ (c ≤ subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ∧
        subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) ≤ 1 - c) →
      1 - c < subsetWeight 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) →
      e ∈ 𝒟.support → ¬ e ⊆ greedySplitSet 𝒟 c (activeVertices 𝒟) →
      ∀ hpos, P (posPosterior 𝒟 (greedySplitSet 𝒟 c (activeVertices 𝒟)) hpos) e → P 𝒟 e)
    (𝒟 : PMF (Finset V)) {e : Finset V} (he : e ∈ 𝒟.support) : P 𝒟 e := by
  by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
  · exact hUnique 𝒟 e he h1
  · set S₀ := activeVertices 𝒟
    set S' := greedySplitSet 𝒟 c S₀
    by_cases hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c
    · by_cases he_sub : e ⊆ S'
      · have hneg := greedy_hneg 𝒟 hc0 hc1
        have _ := greedy_card_neg 𝒟 hc0 hneg hbal.2
        exact hBalNeg 𝒟 e h1 hbal he he_sub
          (greedySupport_ind hc0 hc1 P hUnique hBalNeg hBalPos hUnbalNeg hUnbalPos
            (negPosterior 𝒟 S' hneg) (mem_negPosterior_support 𝒟 S' hneg he he_sub))
      · have hpos := greedy_hpos_of_le 𝒟 hc0 hbal.2
        have _ := greedy_card_pos 𝒟 hc0 hc1 hpos
        exact hBalPos 𝒟 e h1 hbal he he_sub
          (greedySupport_ind hc0 hc1 P hUnique hBalNeg hBalPos hUnbalNeg hUnbalPos
            (posPosterior 𝒟 S' hpos) (mem_posPosterior_support 𝒟 S' hpos he he_sub))
    · have hspec := (greedySplitSet_spec 𝒟 c S₀ (greedy_hS₀ 𝒟 hc0)).resolve_left hbal
      by_cases he_sub : e ⊆ S'
      · exact hUnbalNeg 𝒟 e h1 hbal hspec.1 hspec.2 he he_sub
      · have hpos := hpos_of_mem_support_not_subset 𝒟 S' he he_sub
        have _ := greedy_card_pos 𝒟 hc0 hc1 hpos
        exact hUnbalPos 𝒟 e h1 hbal hspec.1 he he_sub hpos
          (greedySupport_ind hc0 hc1 P hUnique hBalNeg hBalPos hUnbalNeg hUnbalPos
            (posPosterior 𝒟 S' hpos) (mem_posPosterior_support 𝒟 S' hpos he he_sub))
termination_by supportCard 𝒟

end PrivateHelpers

/-! ### 1. Query Hygiene: Exclusion of Certain and Zero-Probability Vertices -/

section QueryHygiene

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex in `activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟)` has strictly
uncertain marginal infection probability `0 < nodeInfectionProb 𝒟 v < 1`. -/
theorem greedySplitSet_diff_uncertain (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) {v : V}
    (hv : v ∈ activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟)) :
    0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1 := by
  obtain ⟨hv_act, hv_not⟩ := Finset.mem_sdiff.mp hv
  refine ⟨(mem_activeVertices 𝒟 v).mp hv_act,
    lt_of_le_of_ne (nodeInfectionProb_le_one 𝒟 v) fun h1 ↦
      hv_not (mem_greedySplitSet_of_nodeInfectionProb_eq_one 𝒟 hc0 hc1 (activeVertices 𝒟)
        hv_act h1)⟩

/-- The two-stage greedy adaptive tree (`greedyAdaptiveTree`) never queries any vertex whose
marginal infection probability is `0` or `1`: every queried vertex satisfies
`0 < nodeInfectionProb 𝒟 v < 1`. -/
theorem greedyAdaptiveTree_never_queries_certain_or_zero (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    AllQueriesSatisfy
      (fun Q ↦ ∀ v ∈ Q, 0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1)
      (greedyAdaptiveTree 𝒟 c) := by
  rw [greedyAdaptiveTree_def, greedyAdaptiveTreeWith_def]
  have hc : 0 < c ∧ c < 1 / 2 := ⟨hc0, hc1⟩
  by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
  · rw [greedyStep_of_unique hc h1]; exact allQueriesSatisfy_leaf _ _
  · set S₀ := activeVertices 𝒟
    set S' := greedySplitSet 𝒟 c S₀
    by_cases hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c
    · rw [greedyStep_of_bal hc h1 hbal, allQueriesSatisfy_node]
      refine ⟨fun v hv ↦ greedySplitSet_diff_uncertain 𝒟 hc0 hc1 hv, fun b ↦ ?_⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg := greedy_hneg 𝒟 hc0 hc1
        have _ := greedy_card_neg 𝒟 hc0 hneg hbal.2
        have ih := greedyAdaptiveTree_never_queries_certain_or_zero
          (negPosterior 𝒟 S' hneg) hc0 hc1
        rw [greedyAdaptiveTree_def] at ih
        exact allQueriesSatisfy_mono
          (fun _ hQ v hv ↦ uncertain_of_support_subset (negPosterior_support_subset 𝒟 S' hneg)
            (hQ v hv)) ih
      · simp only [↓reduceIte]
        have hpos := greedy_hpos_of_le 𝒟 hc0 hbal.2
        have _ := greedy_card_pos 𝒟 hc0 hc1 hpos
        have ih := greedyAdaptiveTree_never_queries_certain_or_zero
          (posPosterior 𝒟 S' hpos) hc0 hc1
        rw [greedyAdaptiveTree_def] at ih
        exact allQueriesSatisfy_mono
          (fun _ hQ v hv ↦ uncertain_of_support_subset (posPosterior_support_subset 𝒟 S' hpos)
            (hQ v hv)) ih
    · rw [greedyStep_of_unbal hc h1 hbal]
      dsimp only
      rw [allQueriesSatisfy_node]
      refine ⟨fun v hv ↦ greedySplitSet_diff_uncertain 𝒟 hc0 hc1 hv, fun b ↦ ?_⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg := greedy_hneg 𝒟 hc0 hc1
        refine allQueriesSatisfy_mono (fun Q hQ v hv ↦ ?_)
          (individualTestTree_queries_singleton (negPosterior 𝒟 S' hneg) S')
        obtain ⟨u, _, rfl, hu0, hu1⟩ := hQ
        rw [Finset.mem_singleton.mp hv]
        exact uncertain_of_support_subset (negPosterior_support_subset 𝒟 S' hneg) ⟨hu0, hu1⟩
      · simp only [↓reduceIte]
        by_cases hpos : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ S'), (𝒟 e).toReal
        · rw [dite_eq_left hpos, Option.getD_some]
          have _ := greedy_card_pos 𝒟 hc0 hc1 hpos
          have ih := greedyAdaptiveTree_never_queries_certain_or_zero
            (posPosterior 𝒟 S' hpos) hc0 hc1
          rw [greedyAdaptiveTree_def] at ih
          exact allQueriesSatisfy_mono
            (fun _ hQ v hv ↦ uncertain_of_support_subset (posPosterior_support_subset 𝒟 S' hpos)
              (hQ v hv)) ih
        · rw [dite_eq_right hpos, Option.getD_none]
          exact allQueriesSatisfy_leaf _ _
termination_by supportCard 𝒟

end QueryHygiene

/-! ### 2. Stage-1 Query-Count Upper Bounds -/

section Stage1Bounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pointwise Stage-1 query bound: for `c ∈ (0, 1/2)` and every `e ∈ 𝒟.support`, the number of
Stage-1 tests on `e` is at most `log(1 / 𝒟(e)) / log(1 / (1 - c)) + 1`. -/
theorem greedyStage1Cost_le_log (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) {e : Finset V} (he : e ∈ 𝒟.support) :
    (greedyStage1Cost 𝒟 c e : ℝ) ≤
      Real.log (1 / (𝒟 e).toReal) / Real.log (1 / (1 - c)) + 1 := by
  have hc : 0 < c ∧ c < 1 / 2 := ⟨hc0, hc1⟩
  have hc_lt1 : c < 1 := by linarith
  refine greedySupport_ind hc0 hc1
    (fun 𝒟 e ↦ (greedyStage1Cost 𝒟 c e : ℝ) ≤
      Real.log (1 / (𝒟 e).toReal) / Real.log (1 / (1 - c)) + 1)
    ?_ ?_ ?_ ?_ ?_ 𝒟 he
  · intro 𝒟 e he h1
    rw [greedyStage1Cost_def, greedyStage1Metrics_def, greedyStep_of_unique hc h1]
    have := log_ratio_nonneg ((mem_support_iff_toReal_pos 𝒟 e).mp he) (toReal_le_one 𝒟 e) hc0 hc_lt1
    simp only [Nat.cast_zero]; linarith
  · intro 𝒟 e h1 hbal he he_sub ih
    rw [greedyStage1Cost_def, greedyStage1Metrics_def, greedyStep_of_bal hc h1 hbal]
    have hb := (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he).mpr he_sub
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [greedyStage1Cost_def] at ih
    have he' := mem_negPosterior_support 𝒟 _ (greedy_hneg 𝒟 hc0 hc1) he he_sub
    have hdrop := log_ratio_drop ((mem_support_iff_toReal_pos 𝒟 e).mp he)
      ((mem_support_iff_toReal_pos _ e).mp he') hc0 hc_lt1
      (negPosterior_toReal_ge_div_one_sub 𝒟 _ (greedy_hneg 𝒟 hc0 hc1) hbal.2 he_sub)
    linarith
  · intro 𝒟 e h1 hbal he he_nsub ih
    rw [greedyStage1Cost_def, greedyStage1Metrics_def, greedyStep_of_bal hc h1 hbal]
    have hb := (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he).mpr he_nsub
    simp only [hb, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [greedyStage1Cost_def] at ih
    have he' := mem_posPosterior_support 𝒟 _ (greedy_hpos_of_le 𝒟 hc0 hbal.2) he he_nsub
    have hdrop := log_ratio_drop ((mem_support_iff_toReal_pos 𝒟 e).mp he)
      ((mem_support_iff_toReal_pos _ e).mp he') hc0 hc_lt1
      (posPosterior_toReal_ge_div_one_sub 𝒟 _ (greedy_hpos_of_le 𝒟 hc0 hbal.2) hbal.1 he_nsub)
    linarith
  · intro 𝒟 e h1 hbal _ _ he he_sub
    rw [greedyStage1Cost_def, greedyStage1Metrics_def, greedyStep_of_unbal hc h1 hbal]
    dsimp only
    have hb := (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he).mpr he_sub
    have := log_ratio_nonneg ((mem_support_iff_toReal_pos 𝒟 e).mp he) (toReal_le_one 𝒟 e) hc0 hc_lt1
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_one]; linarith
  · intro 𝒟 e h1 hbal hS he he_nsub hpos ih
    rw [greedyStage1Cost_def, greedyStage1Metrics_def, greedyStep_of_unbal hc h1 hbal]
    dsimp only
    have hb := (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he).mpr he_nsub
    simp only [hb, ↓reduceIte]
    rw [dite_eq_left hpos]
    simp only [Option.elim_some, Nat.cast_add, Nat.cast_one]
    rw [greedyStage1Cost_def] at ih
    have he' := mem_posPosterior_support 𝒟 _ hpos he he_nsub
    have hdrop := log_ratio_drop ((mem_support_iff_toReal_pos 𝒟 e).mp he)
      ((mem_support_iff_toReal_pos _ e).mp he') hc0 hc_lt1
      (posPosterior_toReal_ge_div_one_sub 𝒟 _ hpos (by linarith) he_nsub)
    linarith

/-- Expected Stage-1 query bound: for `c ∈ (0, 1/2)`, the expected number of Stage-1 group tests
is at most `H(𝒟) / log₂(1 / (1 - c)) + 1`. -/
theorem expected_greedyStage1Cost_le (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∑ e : Finset V, (𝒟 e).toReal * (greedyStage1Cost 𝒟 c e : ℝ) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  calc
    ∑ e : Finset V, (𝒟 e).toReal * (greedyStage1Cost 𝒟 c e : ℝ)
        ≤ ∑ e : Finset V,
            (Real.negMulLog (𝒟 e).toReal / Real.log (1 / (1 - c)) + (𝒟 e).toReal) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          by_cases he : e ∈ 𝒟.support
          · refine (mul_le_mul_of_nonneg_left (greedyStage1Cost_le_log 𝒟 hc0 hc1 he)
              ENNReal.toReal_nonneg).trans_eq ?_
            rw [Real.negMulLog_def, one_div, Real.log_inv]; ring
          · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
            simp [h0]
    _ = (∑ e : Finset V, Real.negMulLog (𝒟 e).toReal) / Real.log (1 / (1 - c)) +
          ∑ e : Finset V, (𝒟 e).toReal := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
    _ = InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 := by
        rw [𝒟.sum_toReal_eq_one, InformationTheory.pmfEntropyBase_def, Real.logb, Nat.cast_ofNat,
          div_div_div_cancel_right₀ hlog2_pos.ne']

end Stage1Bounds

/-! ### 3. Stage-2 Individual-Testing Bounds and Main Cost Inequality -/

section Stage2Bounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At Stage-2 entry along the execution path of any `e ∈ 𝒟.support`, the candidate set cardinality
satisfies `|S'| · (1 - 2c) ≤ μ'`, where `μ'` is the posterior expected number of infected vertices.
-/
theorem greedyStage2SetCard_mul_le_posteriorMu (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) {e : Finset V} (he : e ∈ 𝒟.support) :
    (greedyStage2SetCard 𝒟 c e : ℝ) * (1 - 2 * c) ≤ greedyStage2PosteriorMu 𝒟 c e := by
  have hc : 0 < c ∧ c < 1 / 2 := ⟨hc0, hc1⟩
  refine greedySupport_ind hc0 hc1
    (fun 𝒟 e ↦ (greedyStage2SetCard 𝒟 c e : ℝ) * (1 - 2 * c) ≤ greedyStage2PosteriorMu 𝒟 c e)
    ?_ ?_ ?_ ?_ ?_ 𝒟 he
  · intro 𝒟 e _ h1
    rw [greedyStage2SetCard_def, greedyStage2PosteriorMu_def, greedyStage1Metrics_def,
      greedyStep_of_unique hc h1]; simp
  · intro 𝒟 e h1 hbal he he_sub ih
    rw [greedyStage2SetCard_def, greedyStage2PosteriorMu_def, greedyStage1Metrics_def,
      greedyStep_of_bal hc h1 hbal]
    have hb := (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he).mpr he_sub
    simpa [hb, greedyStage2SetCard_def, greedyStage2PosteriorMu_def] using ih
  · intro 𝒟 e h1 hbal he he_nsub ih
    rw [greedyStage2SetCard_def, greedyStage2PosteriorMu_def, greedyStage1Metrics_def,
      greedyStep_of_bal hc h1 hbal]
    have hb := (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he).mpr he_nsub
    simpa [hb, greedyStage2SetCard_def, greedyStage2PosteriorMu_def] using ih
  · intro 𝒟 e h1 hbal hS hmin he he_sub
    rw [greedyStage2SetCard_def, greedyStage2PosteriorMu_def, greedyStage1Metrics_def,
      greedyStep_of_unbal hc h1 hbal]
    dsimp only
    have hb := (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he).mpr he_sub
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact expectedInfections_negPosterior_ge_card_mul 𝒟 _ hc0 hc1 hS hmin (greedy_hneg 𝒟 hc0 hc1)
  · intro 𝒟 e h1 hbal _ he he_nsub hpos ih
    rw [greedyStage2SetCard_def, greedyStage2PosteriorMu_def, greedyStage1Metrics_def,
      greedyStep_of_unbal hc h1 hbal]
    dsimp only
    have hb := (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he).mpr he_nsub
    simp only [hb, ↓reduceIte]
    rw [dite_eq_left hpos]
    simpa [Option.elim_some, greedyStage2SetCard_def, greedyStage2PosteriorMu_def] using ih

private lemma greedyStage2Cost_le_setCard_of_bound
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (hbound : ∀ 𝒟' S' e, hypergraphCost (stage2 𝒟' S') e ≤ S'.card)
    (𝒟 : PMF (Finset V)) (c : ℝ) (e : Finset V) :
    greedyStage2Cost stage2 𝒟 c e ≤ greedyStage2SetCard 𝒟 c e := by
  rw [greedyStage2Cost_def, greedyStage2SetCard_def, greedyStage1Metrics_def]
  by_cases hc : 0 < c ∧ c < 1 / 2
  · by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
    · rw [greedyStep_of_unique hc h1, greedyStep_of_unique hc h1]
    · set S₀ := activeVertices 𝒟
      set S' := greedySplitSet 𝒟 c S₀
      by_cases hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c
      · rw [greedyStep_of_bal hc h1 hbal, greedyStep_of_bal hc h1 hbal]
        have hneg := greedy_hneg 𝒟 hc.1 hc.2
        have hpos := greedy_hpos_of_le 𝒟 hc.1 hbal.2
        cases groupOracle (edgeIndicator e) (S₀ \ S')
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have _ := greedy_card_neg 𝒟 hc.1 hneg hbal.2
          simpa [greedyStage2SetCard_def] using
            greedyStage2Cost_le_setCard_of_bound stage2 hbound (negPosterior 𝒟 S' hneg) c e
        · simp only [↓reduceIte]
          have _ := greedy_card_pos 𝒟 hc.1 hc.2 hpos
          simpa [greedyStage2SetCard_def] using
            greedyStage2Cost_le_setCard_of_bound stage2 hbound (posPosterior 𝒟 S' hpos) c e
      · rw [greedyStep_of_unbal hc h1 hbal, greedyStep_of_unbal hc h1 hbal]; dsimp only
        cases groupOracle (edgeIndicator e) (S₀ \ S')
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbound _ S' e
        · simp only [↓reduceIte]
          by_cases hpos : 0 < ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ f ⊆ S'), (𝒟 f).toReal
          · rw [dite_eq_left hpos, dite_eq_left hpos]
            simp only [Option.getD_some, Option.elim_some]
            have _ := greedy_card_pos 𝒟 hc.1 hc.2 hpos
            simpa [greedyStage2SetCard_def] using
              greedyStage2Cost_le_setCard_of_bound stage2 hbound (posPosterior 𝒟 S' hpos) c e
          · rw [dite_eq_right hpos, dite_eq_right hpos]
            simp only [Option.getD_none, Option.elim_none, le_refl]
  · rw [greedyStep_of_not_hc hc, greedyStep_of_not_hc hc]
termination_by supportCard 𝒟

private lemma hypergraphExpectedCost_greedyAdaptiveTreeWith_le
    (stage2 : PMF (Finset V) → Finset V → QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) {c B : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hB : ∑ e : Finset V, (𝒟 e).toReal * (greedyStage2Cost stage2 𝒟 c e : ℝ) ≤ B) :
    hypergraphExpectedCost 𝒟 (greedyAdaptiveTreeWith stage2 𝒟 c) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 + B := by
  rw [hypergraphExpectedCost_def]
  have hsplit :
      ∑ e : Finset V, (𝒟 e).toReal * (hypergraphCost (greedyAdaptiveTreeWith stage2 𝒟 c) e : ℝ) =
        (∑ e : Finset V, (𝒟 e).toReal * (greedyStage1Cost 𝒟 c e : ℝ)) +
          ∑ e : Finset V, (𝒟 e).toReal * (greedyStage2Cost stage2 𝒟 c e : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hypergraphCost_greedyAdaptiveTreeWith_eq, Nat.cast_add, mul_add]
  linarith [expected_greedyStage1Cost_le 𝒟 hc0 hc1]

/-- Pointwise Stage-2 individual-testing query bound: for `c ∈ (0, 1/2)` and `e ∈ 𝒟.support`,
the Stage-2 query count is at most `greedyStage2PosteriorMu 𝒟 c e / (1 - 2 * c)`. -/
theorem greedyStage2Cost_individual_le (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) {e : Finset V} (he : e ∈ 𝒟.support) :
    (greedyStage2Cost individualTestTree 𝒟 c e : ℝ) ≤
      greedyStage2PosteriorMu 𝒟 c e / (1 - 2 * c) := by
  have h12c : 0 < 1 - 2 * c := by linarith
  have hle_card : (greedyStage2Cost individualTestTree 𝒟 c e : ℝ) ≤
      (greedyStage2SetCard 𝒟 c e : ℝ) := by
    exact_mod_cast greedyStage2Cost_le_setCard_of_bound individualTestTree
      hypergraphCost_individualTestTree_le 𝒟 c e
  rw [le_div_iff₀ h12c]
  exact (mul_le_mul_of_nonneg_right hle_card h12c.le).trans
    (greedyStage2SetCard_mul_le_posteriorMu 𝒟 hc0 hc1 he)

/-- Main expected-cost upper bound for the two-stage greedy adaptive tree (`greedyAdaptiveTree`):
for `c ∈ (0, 1/2)`, `E[L] ≤ H(𝒟) / log₂(1 / (1 - c)) + 1 + E[μ'] / (1 - 2c)`. -/
theorem hypergraphExpectedCost_greedyAdaptiveTree_le (𝒟 : PMF (Finset V)) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    hypergraphExpectedCost 𝒟 (greedyAdaptiveTree 𝒟 c) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 +
        (∑ e : Finset V, (𝒟 e).toReal * greedyStage2PosteriorMu 𝒟 c e) / (1 - 2 * c) := by
  rw [greedyAdaptiveTree_def]
  refine hypergraphExpectedCost_greedyAdaptiveTreeWith_le individualTestTree 𝒟 hc0 hc1 ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ 𝒟.support
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (greedyStage2Cost_individual_le 𝒟 hc0 hc1 he)
      ENNReal.toReal_nonneg
  · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
    simp [h0]

end Stage2Bounds

/-! ### 4. Bounded-Edge-Size and Regular-Hypergraph Cost Bounds -/

section BoundedAndRegularBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma expectedInfections_le_of_card_le (𝒟 : PMF (Finset V)) {f₂ : ℝ}
    (hcard : ∀ e ∈ 𝒟.support, (e.card : ℝ) ≤ f₂) : expectedInfections 𝒟 ≤ f₂ := by
  rw [expectedInfections_eq_sum_card]
  calc
    ∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) ≤ ∑ e : Finset V, (𝒟 e).toReal * f₂ := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases he : e ∈ 𝒟.support
      · exact mul_le_mul_of_nonneg_left (hcard e he) ENNReal.toReal_nonneg
      · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
        simp [h0]
    _ = f₂ := by rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]

/-- If every hyperedge in `𝒟.support` has cardinality at most `f₂` (`0 ≤ f₂`), then the Stage-2
posterior expected infection count satisfies `greedyStage2PosteriorMu 𝒟 c e ≤ f₂` for every `e`. -/
theorem greedyStage2PosteriorMu_le_of_card_le (𝒟 : PMF (Finset V)) (c : ℝ) {f₂ : ℝ}
    (hf₂ : 0 ≤ f₂) (hcard : ∀ f ∈ 𝒟.support, (f.card : ℝ) ≤ f₂) (e : Finset V) :
    greedyStage2PosteriorMu 𝒟 c e ≤ f₂ := by
  rw [greedyStage2PosteriorMu_def, greedyStage1Metrics_def]
  by_cases hc : 0 < c ∧ c < 1 / 2
  · by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
    · rw [greedyStep_of_unique hc h1]; exact hf₂
    · set S₀ := activeVertices 𝒟
      set S' := greedySplitSet 𝒟 c S₀
      by_cases hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c
      · rw [greedyStep_of_bal hc h1 hbal]
        have hneg := greedy_hneg 𝒟 hc.1 hc.2
        have hpos := greedy_hpos_of_le 𝒟 hc.1 hbal.2
        cases groupOracle (edgeIndicator e) (S₀ \ S')
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have _ := greedy_card_neg 𝒟 hc.1 hneg hbal.2
          simpa [greedyStage2PosteriorMu_def] using
            greedyStage2PosteriorMu_le_of_card_le (negPosterior 𝒟 S' hneg) c hf₂
              (fun f hf ↦ hcard f (negPosterior_support_subset 𝒟 S' hneg hf)) e
        · simp only [↓reduceIte]
          have _ := greedy_card_pos 𝒟 hc.1 hc.2 hpos
          simpa [greedyStage2PosteriorMu_def] using
            greedyStage2PosteriorMu_le_of_card_le (posPosterior 𝒟 S' hpos) c hf₂
              (fun f hf ↦ hcard f (posPosterior_support_subset 𝒟 S' hpos hf)) e
      · rw [greedyStep_of_unbal hc h1 hbal]; dsimp only
        have hneg := greedy_hneg 𝒟 hc.1 hc.2
        cases groupOracle (edgeIndicator e) (S₀ \ S')
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact expectedInfections_le_of_card_le (negPosterior 𝒟 S' hneg)
            fun f hf ↦ hcard f (negPosterior_support_subset 𝒟 S' hneg hf)
        · simp only [↓reduceIte]
          by_cases hpos : 0 < ∑ f ∈ Finset.univ.filter (fun f ↦ ¬ f ⊆ S'), (𝒟 f).toReal
          · rw [dite_eq_left hpos]; simp only [Option.elim_some]
            have _ := greedy_card_pos 𝒟 hc.1 hc.2 hpos
            simpa [greedyStage2PosteriorMu_def] using
              greedyStage2PosteriorMu_le_of_card_le (posPosterior 𝒟 S' hpos) c hf₂
                (fun f hf ↦ hcard f (posPosterior_support_subset 𝒟 S' hpos hf)) e
          · rw [dite_eq_right hpos]; simp only [Option.elim_none]; exact hf₂
  · rw [greedyStep_of_not_hc hc]; exact hf₂
termination_by supportCard 𝒟

/-- Expected-cost bound for the greedy adaptive tree when all hyperedges in `𝒟.support` satisfy
`f₁ ≤ |e| ≤ f₂` with `0 < f₁`. -/
theorem hypergraphExpectedCost_greedyAdaptiveTree_of_card_bounds (𝒟 : PMF (Finset V))
    {c f₁ f₂ : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) (hf₁ : 0 < f₁)
    (hcard : ∀ e ∈ 𝒟.support, f₁ ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ f₂) :
    hypergraphExpectedCost 𝒟 (greedyAdaptiveTree 𝒟 c) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 +
        (f₂ / (f₁ * (1 - 2 * c))) * expectedInfections 𝒟 := by
  have h12c : 0 < 1 - 2 * c := by linarith
  obtain ⟨e₀, he₀⟩ := 𝒟.support_nonempty
  have hf₂ : 0 ≤ f₂ := by linarith [(hcard e₀ he₀).1, (hcard e₀ he₀).2]
  have hμ_ge : f₁ ≤ expectedInfections 𝒟 := by
    rw [expectedInfections_eq_sum_card]
    calc
      f₁ = ∑ e : Finset V, (𝒟 e).toReal * f₁ := by
        rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        by_cases he : e ∈ 𝒟.support
        · exact mul_le_mul_of_nonneg_left (hcard e he).1 ENNReal.toReal_nonneg
        · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
          simp [h0]
  have hsum_mu : ∑ e : Finset V, (𝒟 e).toReal * greedyStage2PosteriorMu 𝒟 c e ≤ f₂ := by
    calc
      ∑ e : Finset V, (𝒟 e).toReal * greedyStage2PosteriorMu 𝒟 c e
          ≤ ∑ e : Finset V, (𝒟 e).toReal * f₂ :=
          Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
            (greedyStage2PosteriorMu_le_of_card_le 𝒟 c hf₂ (fun f hf ↦ (hcard f hf).2) e)
            ENNReal.toReal_nonneg
      _ = f₂ := by rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]
  have hf₂_le : f₂ / (1 - 2 * c) ≤ (f₂ / (f₁ * (1 - 2 * c))) * expectedInfections 𝒟 := by
    have hmul := mul_le_mul_of_nonneg_left ((one_le_div hf₁).mpr hμ_ge) (div_nonneg hf₂ h12c.le)
    refine (by simpa using hmul :
      f₂ / (1 - 2 * c) ≤ (f₂ / (1 - 2 * c)) * (expectedInfections 𝒟 / f₁)).trans_eq ?_
    field_simp
  have hdiv := div_le_div_of_nonneg_right hsum_mu h12c.le
  linarith [hypergraphExpectedCost_greedyAdaptiveTree_le 𝒟 hc0 hc1]

/-- Expected-cost upper bound for `regularGreedyAdaptiveTree` on a `d`-regular hypergraph prior:
`E[L] ≤ H(𝒟) / log₂(1 / (1 - c)) + 1 + d / (1 - 2c)`. -/
theorem hypergraphExpectedCost_regularGreedyAdaptiveTree_le (𝒟 : PMF (Finset V)) (d : ℕ)
    (hreg : ∀ e ∈ 𝒟.support, e.card = d) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    hypergraphExpectedCost 𝒟 (regularGreedyAdaptiveTree 𝒟 c) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 +
        (d : ℝ) / (1 - 2 * c) := by
  classical
  have h12c : 0 < 1 - 2 * c := by linarith
  rw [regularGreedyAdaptiveTree_def]
  refine hypergraphExpectedCost_greedyAdaptiveTreeWith_le _ 𝒟 hc0 hc1 ?_
  calc
    ∑ e : Finset V, (𝒟 e).toReal *
        (greedyStage2Cost
          (fun 𝒟' S ↦ regularStage2Tree 𝒟' S (Finset.univ.filter fun f ↦ 𝒟' f ≠ 0)) 𝒟 c e : ℝ)
        ≤ ∑ e : Finset V, (𝒟 e).toReal * ((d : ℝ) / (1 - 2 * c)) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        by_cases he : e ∈ 𝒟.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hle_set :
              (greedyStage2Cost
                (fun 𝒟' S ↦ regularStage2Tree 𝒟' S (Finset.univ.filter fun f ↦ 𝒟' f ≠ 0))
                𝒟 c e : ℝ) ≤ (greedyStage2SetCard 𝒟 c e : ℝ) := by
            exact_mod_cast greedyStage2Cost_le_setCard_of_bound _
              (fun 𝒟' S' f ↦
                (hypergraphCost_regularStage2Tree_le 𝒟' S' _ f).trans (min_le_right _ _))
              𝒟 c e
          have hmu_le := greedyStage2PosteriorMu_le_of_card_le 𝒟 c (Nat.cast_nonneg d)
            (fun f hf ↦ by simp [hreg f hf]) e
          have hle_mu :=
            (le_div_iff₀ h12c).mpr (greedyStage2SetCard_mul_le_posteriorMu 𝒟 hc0 hc1 he)
          exact hle_set.trans (hle_mu.trans (div_le_div_of_nonneg_right hmu_le h12c.le))
        · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
          simp [h0]
    _ = (d : ℝ) / (1 - 2 * c) := by rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]

private lemma regularStage2Cost_le_of_subsetEdgeSet_le
    (𝒟 : PMF (Finset V)) (d c' : ℕ) (E : Finset (Finset V))
    (hreg : ∀ e ∈ 𝒟.support, e.card = d)
    (hE : (𝒟.support : Set (Finset V)) ⊆ (E : Set (Finset V)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hsparse : ∀ S : Finset V, S.card ≤ Nat.floor ((d : ℝ) / (1 - 2 * c)) →
      (subsetEdgeSet E S).card ≤ c')
    {e : Finset V} (he : e ∈ 𝒟.support) :
    greedyStage2Cost
      (fun 𝒟' S ↦ regularStage2Tree 𝒟' S (by classical exact Finset.univ.filter fun f ↦ 𝒟' f ≠ 0))
      𝒟 c e ≤ c' := by
  classical
  have hc : 0 < c ∧ c < 1 / 2 := ⟨hc0, hc1⟩
  have h12c : 0 < 1 - 2 * c := by linarith
  let P : PMF (Finset V) → Finset V → Prop := fun 𝒟 e ↦
    (∀ f ∈ 𝒟.support, f.card = d) → (𝒟.support : Set (Finset V)) ⊆ (E : Set (Finset V)) →
    greedyStage2Cost
      (fun 𝒟' S ↦ regularStage2Tree 𝒟' S (by classical exact Finset.univ.filter fun f ↦ 𝒟' f ≠ 0))
      𝒟 c e ≤ c'
  refine (greedySupport_ind hc0 hc1 P ?_ ?_ ?_ ?_ ?_ 𝒟 he) hreg hE
  · intro 𝒟 e _ h1 _ _
    rw [greedyStage2Cost_def, greedyStep_of_unique hc h1]; exact Nat.zero_le c'
  · intro 𝒟 e h1 hbal he he_sub ih hreg hE
    rw [greedyStage2Cost_def, greedyStep_of_bal hc h1 hbal]
    have hb := (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he).mpr he_sub
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun f hf ↦ hreg f (negPosterior_support_subset 𝒟 _ _ hf))
      ((negPosterior_support_subset 𝒟 _ _).trans hE)
  · intro 𝒟 e h1 hbal he he_nsub ih hreg hE
    rw [greedyStage2Cost_def, greedyStep_of_bal hc h1 hbal]
    have hb := (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he).mpr he_nsub
    simp only [hb, ↓reduceIte]
    exact ih (fun f hf ↦ hreg f (posPosterior_support_subset 𝒟 _ _ hf))
      ((posPosterior_support_subset 𝒟 _ _).trans hE)
  · intro 𝒟 e h1 hbal hS hmin he he_sub hreg hE
    rw [greedyStage2Cost_def, greedyStep_of_unbal hc h1 hbal]
    dsimp only
    have hb := (groupOracle_active_sdiff_eq_false_iff 𝒟 _ e he).mpr he_sub
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    set S' := greedySplitSet 𝒟 c (activeVertices 𝒟)
    have hneg := greedy_hneg 𝒟 hc0 hc1
    let 𝒟' := negPosterior 𝒟 S' hneg
    have h𝒟'_sub := negPosterior_support_subset 𝒟 S' hneg
    have hmu_le : expectedInfections 𝒟' ≤ (d : ℝ) :=
      expectedInfections_le_of_card_le 𝒟' fun f hf ↦ by simp [hreg f (h𝒟'_sub hf)]
    have hS'_le : S'.card ≤ Nat.floor ((d : ℝ) / (1 - 2 * c)) := Nat.le_floor
      ((le_div_iff₀ h12c).mpr
        ((expectedInfections_negPosterior_ge_card_mul 𝒟 S' hc0 hc1 hS hmin hneg).trans hmu_le))
    have hfilt_sub : (Finset.univ.filter fun f ↦ 𝒟' f ≠ 0) ⊆ subsetEdgeSet E S' := by
      intro f hf
      have hf_supp : f ∈ 𝒟'.support := (PMF.mem_support_iff 𝒟' f).mpr (Finset.mem_filter.mp hf).2
      exact (mem_subsetEdgeSet E S' f).mpr
        ⟨Finset.mem_coe.mp (hE (h𝒟'_sub hf_supp)),
          negPosterior_subset_of_mem_support 𝒟 S' hneg hf_supp⟩
    exact ((hypergraphCost_regularStage2Tree_le 𝒟' S' _ e).trans (min_le_left _ _)).trans
      ((Finset.card_le_card hfilt_sub).trans (hsparse S' hS'_le))
  · intro 𝒟 e h1 hbal _ he he_nsub hpos ih hreg hE
    rw [greedyStage2Cost_def, greedyStep_of_unbal hc h1 hbal]
    dsimp only
    have hb := (groupOracle_active_sdiff_eq_true_iff 𝒟 _ e he).mpr he_nsub
    simp only [hb, ↓reduceIte]
    rw [dite_eq_left hpos, Option.getD_some]
    exact ih (fun f hf ↦ hreg f (posPosterior_support_subset 𝒟 _ _ hf))
      ((posPosterior_support_subset 𝒟 _ _).trans hE)

/-- Sparse-hypergraph expected-cost upper bound for `regularGreedyAdaptiveTree`: if `𝒟` is
supported on a `d`-regular edge set `E` in which every subset `S` of size at most
`⌊d / (1 - 2c)⌋` contains at most `c'` hyperedges of `E`, then
`E[L] ≤ H(𝒟) / log₂(1 / (1 - c)) + 1 + c'`. -/
theorem hypergraphExpectedCost_regularGreedyAdaptiveTree_le_of_subsetEdgeSet_le
    (𝒟 : PMF (Finset V)) (d c' : ℕ) (E : Finset (Finset V))
    (hreg : ∀ e ∈ 𝒟.support, e.card = d)
    (hE : (𝒟.support : Set (Finset V)) ⊆ (E : Set (Finset V)))
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hsparse : ∀ S : Finset V, S.card ≤ Nat.floor ((d : ℝ) / (1 - 2 * c)) →
      (subsetEdgeSet E S).card ≤ c') :
    hypergraphExpectedCost 𝒟 (regularGreedyAdaptiveTree 𝒟 c) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (1 / (1 - c)) + 1 + (c' : ℝ) := by
  classical
  rw [regularGreedyAdaptiveTree_def]
  refine hypergraphExpectedCost_greedyAdaptiveTreeWith_le _ 𝒟 hc0 hc1 ?_
  calc
    ∑ e : Finset V, (𝒟 e).toReal *
        (greedyStage2Cost
          (fun 𝒟' S ↦ regularStage2Tree 𝒟' S (Finset.univ.filter fun f ↦ 𝒟' f ≠ 0)) 𝒟 c e : ℝ)
        ≤ ∑ e : Finset V, (𝒟 e).toReal * (c' : ℝ) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        by_cases he : e ∈ 𝒟.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact_mod_cast regularStage2Cost_le_of_subsetEdgeSet_le 𝒟 d c' E hreg hE hc0 hc1
            hsparse he
        · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
          simp [h0]
    _ = (c' : ℝ) := by rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]

end BoundedAndRegularBounds

/-! ### 5. Truncated Greedy Adaptive Tree -/

section TruncatedGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices that are deterministically infected (`nodeInfectionProb 𝒟 v = 1`) under `𝒟`. -/
noncomputable def certainVertices (𝒟 : PMF (Finset V)) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ nodeInfectionProb 𝒟 v = 1

/-- Definitional unfolding of `certainVertices`. -/
lemma certainVertices_def (𝒟 : PMF (Finset V)) :
    certainVertices 𝒟 =
      by classical exact Finset.univ.filter fun v ↦ nodeInfectionProb 𝒟 v = 1 := by rfl

/-- Membership characterization of `certainVertices`. -/
@[simp] lemma mem_certainVertices (𝒟 : PMF (Finset V)) (v : V) :
    v ∈ certainVertices 𝒟 ↔ nodeInfectionProb 𝒟 v = 1 := by
  classical simp [certainVertices_def]

/-- Every hyperedge in `𝒟.support` contains `certainVertices 𝒟`. -/
lemma certainVertices_subset_of_mem_support (𝒟 : PMF (Finset V)) {e : Finset V}
    (he : e ∈ 𝒟.support) : certainVertices 𝒟 ⊆ e := fun v hv ↦
  (nodeInfectionProb_eq_one_iff 𝒟 v).mp ((mem_certainVertices 𝒟 v).mp hv) e
    ((PMF.mem_support_iff 𝒟 e).mp he)

private lemma certainVertices_subset_of_support_subset {𝒟₁ 𝒟₂ : PMF (Finset V)}
    (hsub : 𝒟₁.support ⊆ 𝒟₂.support) : certainVertices 𝒟₂ ⊆ certainVertices 𝒟₁ := by
  intro v hv
  rw [mem_certainVertices, nodeInfectionProb_eq_one_iff]
  intro e he
  exact (nodeInfectionProb_eq_one_iff 𝒟₂ v).mp ((mem_certainVertices 𝒟₂ v).mp hv) e
    ((PMF.mem_support_iff 𝒟₂ e).mp (hsub ((PMF.mem_support_iff 𝒟₁ e).mpr he)))

/-- If `negPosterior 𝒟 S' hneg` is not a point mass, then `S'` contains at least one strictly
uncertain vertex under `negPosterior 𝒟 S' hneg`. -/
lemma exists_uncertain_in_negPosterior (𝒟 : PMF (Finset V)) (S' : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal)
    (h1' : ¬ ∃ e₀ : Finset V, (negPosterior 𝒟 S' hneg e₀).toReal = 1) :
    ∃ v ∈ S', 0 < nodeInfectionProb (negPosterior 𝒟 S' hneg) v ∧
      nodeInfectionProb (negPosterior 𝒟 S' hneg) v < 1 := by
  let 𝒟' := negPosterior 𝒟 S' hneg
  by_contra hnone
  push Not at hnone
  have hall_eq : ∀ f ∈ 𝒟'.support, f = certainVertices 𝒟' := fun f hf ↦ by
    ext v
    refine ⟨fun hvf ↦ (mem_certainVertices 𝒟' v).mpr ?_,
      fun hv ↦ certainVertices_subset_of_mem_support 𝒟' hf hv⟩
    have hv_pos : 0 < nodeInfectionProb 𝒟' v :=
      lt_of_le_of_ne (nodeInfectionProb_nonneg 𝒟' v) fun h0 ↦
        (nodeInfectionProb_eq_zero_iff 𝒟' v).mp h0.symm f ((PMF.mem_support_iff 𝒟' f).mp hf) hvf
    exact le_antisymm (nodeInfectionProb_le_one 𝒟' v)
      (hnone v (negPosterior_subset_of_mem_support 𝒟 S' hneg hf hvf) hv_pos)
  have hsum1 : (𝒟' (certainVertices 𝒟')).toReal = 1 := by
    rw [← 𝒟'.sum_toReal_eq_one]
    symm
    refine Finset.sum_eq_single (certainVertices 𝒟') (fun f _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    by_cases hf : f ∈ 𝒟'.support
    · exact absurd (hall_eq f hf) hne
    · have h0 : 𝒟' f = 0 := by simpa [PMF.mem_support_iff] using hf
      simp [h0]
  exact h1' ⟨certainVertices 𝒟', hsum1⟩

/-- Positive marginal infection probability implies positive mass of hyperedges containing `v`. -/
lemma erase_hpos_of_uncertain (𝒟' : PMF (Finset V)) {v : V}
    (hv : 0 < nodeInfectionProb 𝒟' v) :
    0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ Finset.univ.erase v), (𝒟' e).toReal := by
  rw [sum_filter_not_subset_toReal, subsetWeight_erase_univ]; linarith

/-- Marginal infection probability below `1` implies positive mass of hyperedges avoiding `v`. -/
lemma erase_hneg_of_uncertain (𝒟' : PMF (Finset V)) {v : V}
    (hv : nodeInfectionProb 𝒟' v < 1) :
    0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ Finset.univ.erase v), (𝒟' e).toReal := by
  rw [sum_filter_subset_toReal, subsetWeight_erase_univ]; linarith

private lemma card_pos_erase_lt (𝒟 : PMF (Finset V)) (S' : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal) {v : V}
    (hv0 : 0 < nodeInfectionProb (negPosterior 𝒟 S' hneg) v)
    (hv1 : nodeInfectionProb (negPosterior 𝒟 S' hneg) v < 1) :
    supportCard (posPosterior (negPosterior 𝒟 S' hneg) (Finset.univ.erase v)
      (erase_hpos_of_uncertain _ hv0)) < supportCard 𝒟 :=
  (posPosterior_support_card_lt _ (Finset.univ.erase v) (erase_hpos_of_uncertain _ hv0)
    (by rw [subsetWeight_erase_univ]; linarith)).trans_le
    (supportCard_le_of_support_subset (negPosterior_support_subset 𝒟 S' hneg))

private lemma card_neg_erase_lt (𝒟 : PMF (Finset V)) (S' : Finset V)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ e ⊆ S'), (𝒟 e).toReal) {v : V}
    (hv0 : 0 < nodeInfectionProb (negPosterior 𝒟 S' hneg) v)
    (hv1 : nodeInfectionProb (negPosterior 𝒟 S' hneg) v < 1) :
    supportCard (negPosterior (negPosterior 𝒟 S' hneg) (Finset.univ.erase v)
      (erase_hneg_of_uncertain _ hv1)) < supportCard 𝒟 :=
  (negPosterior_support_card_lt _ (Finset.univ.erase v) (erase_hneg_of_uncertain _ hv1)
    (by rw [subsetWeight_erase_univ]; linarith)).trans_le
    (supportCard_le_of_support_subset (negPosterior_support_subset 𝒟 S' hneg))

/-- Truncated greedy adaptive tree (`truncatedGreedyAdaptiveTree`): given prior `𝒟`, threshold
`c ∈ (0, 1/3]`, and positive-individual-test budget `K`, returns `certainVertices 𝒟` when `K = 0`
and otherwise follows Stage 1 while replacing Stage 2 by a single uncertain-vertex test `{v}` that
decrements `K` only upon a positive outcome. -/
noncomputable def truncatedGreedyAdaptiveTree (𝒟 : PMF (Finset V)) (c : ℝ) (K : ℕ) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  match K with
  | 0 => .leaf (certainVertices 𝒟)
  | k + 1 => by
    classical
    exact
      if _hc : 0 < c ∧ c ≤ 1 / 3 then
        greedyStep 𝒟 c (.leaf ∅)
          (fun h1 ↦ .leaf (Classical.choose h1))
          (fun S₀ S' hpos hneg _ _ ↦
            .node (S₀ \ S') fun b ↦
              if b then truncatedGreedyAdaptiveTree (posPosterior 𝒟 S' hpos) c (k + 1)
              else truncatedGreedyAdaptiveTree (negPosterior 𝒟 S' hneg) c (k + 1))
          (fun _ S' hpos _ ↦ truncatedGreedyAdaptiveTree (posPosterior 𝒟 S' hpos) c (k + 1))
          (fun S₀ S' hneg posOpt ↦
            .node (S₀ \ S') fun b ↦
              if b then posOpt.getD (.leaf ∅)
              else
                let 𝒟' := negPosterior 𝒟 S' hneg
                if h1' : ∃ e₀ : Finset V, (𝒟' e₀).toReal = 1 then
                  .leaf (Classical.choose h1')
                else
                  have hex := exists_uncertain_in_negPosterior 𝒟 S' hneg h1'
                  let v := Classical.choose hex
                  have hv := Classical.choose_spec hex
                  .node {v} fun b' ↦
                    if b' then
                      truncatedGreedyAdaptiveTree
                        (posPosterior 𝒟' (Finset.univ.erase v)
                          (erase_hpos_of_uncertain 𝒟' hv.2.1)) c k
                    else
                      truncatedGreedyAdaptiveTree
                        (negPosterior 𝒟' (Finset.univ.erase v)
                          (erase_hneg_of_uncertain 𝒟' hv.2.2)) c (k + 1))
      else .leaf ∅
termination_by supportCard 𝒟
decreasing_by
  all_goals first
    | assumption
    | exact card_pos_erase_lt _ _ _ hv.2.1 hv.2.2
    | exact card_neg_erase_lt _ _ _ hv.2.1 hv.2.2

/-- Unfolding equation for `truncatedGreedyAdaptiveTree`. -/
lemma truncatedGreedyAdaptiveTree_def (𝒟 : PMF (Finset V)) (c : ℝ) (K : ℕ) :
    truncatedGreedyAdaptiveTree 𝒟 c K =
      match K with
      | 0 => .leaf (certainVertices 𝒟)
      | k + 1 => by
        classical
        exact
          if _hc : 0 < c ∧ c ≤ 1 / 3 then
            greedyStep 𝒟 c (.leaf ∅)
              (fun h1 ↦ .leaf (Classical.choose h1))
              (fun S₀ S' hpos hneg _ _ ↦
                .node (S₀ \ S') fun b ↦
                  if b then truncatedGreedyAdaptiveTree (posPosterior 𝒟 S' hpos) c (k + 1)
                  else truncatedGreedyAdaptiveTree (negPosterior 𝒟 S' hneg) c (k + 1))
              (fun _ S' hpos _ ↦ truncatedGreedyAdaptiveTree (posPosterior 𝒟 S' hpos) c (k + 1))
              (fun S₀ S' hneg posOpt ↦
                .node (S₀ \ S') fun b ↦
                  if b then posOpt.getD (.leaf ∅)
                  else
                    let 𝒟' := negPosterior 𝒟 S' hneg
                    if h1' : ∃ e₀ : Finset V, (𝒟' e₀).toReal = 1 then
                      .leaf (Classical.choose h1')
                    else
                      have hex := exists_uncertain_in_negPosterior 𝒟 S' hneg h1'
                      let v := Classical.choose hex
                      have hv := Classical.choose_spec hex
                      .node {v} fun b' ↦
                        if b' then
                          truncatedGreedyAdaptiveTree
                            (posPosterior 𝒟' (Finset.univ.erase v)
                              (erase_hpos_of_uncertain 𝒟' hv.2.1)) c k
                        else
                          truncatedGreedyAdaptiveTree
                            (negPosterior 𝒟' (Finset.univ.erase v)
                              (erase_hneg_of_uncertain 𝒟' hv.2.2)) c (k + 1))
          else .leaf ∅ := by
  rw [truncatedGreedyAdaptiveTree.eq_def]
  cases K <;> rfl

/-- Base case `K = 0` of `truncatedGreedyAdaptiveTree`. -/
@[simp] lemma truncatedGreedyAdaptiveTree_zero (𝒟 : PMF (Finset V)) (c : ℝ) :
    truncatedGreedyAdaptiveTree 𝒟 c 0 = .leaf (certainVertices 𝒟) := by
  rw [truncatedGreedyAdaptiveTree_def]

private lemma mem_certainVertices_posPosterior_erase (𝒟' : PMF (Finset V)) (v : V)
    (hpos' : 0 < ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ e ⊆ Finset.univ.erase v), (𝒟' e).toReal) :
    v ∈ certainVertices (posPosterior 𝒟' (Finset.univ.erase v) hpos') := by
  rw [mem_certainVertices, nodeInfectionProb_eq_one_iff]
  intro f hf
  have hf_pos := (toReal_pos_iff_ne_zero _ f).mpr hf
  rw [posPosterior_toReal] at hf_pos
  by_contra hvf
  have hsub : f ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun huv ↦ hvf (huv ▸ hu), Finset.mem_univ u⟩
  simp [hsub] at hf_pos

/-- Exact recovery of `truncatedGreedyAdaptiveTree 𝒟 c K` on every hyperedge `e ∈ 𝒟.support`
satisfying `e.card ≤ K + (certainVertices 𝒟).card`. -/
theorem hypergraphEval_truncatedGreedyAdaptiveTree (𝒟 : PMF (Finset V)) {c : ℝ} (K : ℕ)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) {e : Finset V} (he : e ∈ 𝒟.support)
    (hcard : e.card ≤ K + (certainVertices 𝒟).card) :
    hypergraphEval (truncatedGreedyAdaptiveTree 𝒟 c K) e = e := by
  classical
  cases K with
  | zero =>
      rw [truncatedGreedyAdaptiveTree_zero, hypergraphEval_leaf]
      exact Finset.eq_of_subset_of_card_le (certainVertices_subset_of_mem_support 𝒟 he) (by omega)
  | succ k =>
      rw [truncatedGreedyAdaptiveTree_def]; dsimp only
      have hc : 0 < c ∧ c ≤ 1 / 3 := ⟨hc0, hc1⟩
      have hc_half : 0 < c ∧ c < 1 / 2 := ⟨hc0, by linarith⟩
      rw [dite_eq_left hc]
      by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
      · rw [greedyStep_of_unique hc_half h1, hypergraphEval_leaf]
        exact (exists_toReal_eq_one_unique 𝒟 (Classical.choose_spec h1) he).symm
      · set S₀ := activeVertices 𝒟
        set S' := greedySplitSet 𝒟 c S₀
        have hneg := greedy_hneg 𝒟 hc0 hc_half.2
        by_cases hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c
        · rw [greedyStep_of_bal hc_half h1 hbal, hypergraphEval_node]
          have hpos := greedy_hpos_of_le 𝒟 hc0 hbal.2
          cases hb : groupOracle (edgeIndicator e) (S₀ \ S')
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have he' := mem_negPosterior_support 𝒟 S' hneg he
              ((groupOracle_active_sdiff_eq_false_iff 𝒟 S' e he).mp hb)
            have hcert := Finset.card_le_card
              (certainVertices_subset_of_support_subset (negPosterior_support_subset 𝒟 S' hneg))
            have _ := greedy_card_neg 𝒟 hc0 hneg hbal.2
            exact hypergraphEval_truncatedGreedyAdaptiveTree (negPosterior 𝒟 S' hneg) (k + 1)
              hc0 hc1 he' (by omega)
          · simp only [↓reduceIte]
            have he' := mem_posPosterior_support 𝒟 S' hpos he
              ((groupOracle_active_sdiff_eq_true_iff 𝒟 S' e he).mp hb)
            have hcert := Finset.card_le_card
              (certainVertices_subset_of_support_subset (posPosterior_support_subset 𝒟 S' hpos))
            have _ := greedy_card_pos 𝒟 hc0 hc_half.2 hpos
            exact hypergraphEval_truncatedGreedyAdaptiveTree (posPosterior 𝒟 S' hpos) (k + 1)
              hc0 hc1 he' (by omega)
        · rw [greedyStep_of_unbal hc_half h1 hbal]; dsimp only; rw [hypergraphEval_node]
          cases hb : groupOracle (edgeIndicator e) (S₀ \ S')
          · simp only [Bool.false_eq_true, ↓reduceIte]
            let 𝒟' := negPosterior 𝒟 S' hneg
            have he' : e ∈ 𝒟'.support := mem_negPosterior_support 𝒟 S' hneg he
              ((groupOracle_active_sdiff_eq_false_iff 𝒟 S' e he).mp hb)
            by_cases h1' : ∃ e₀ : Finset V, (𝒟' e₀).toReal = 1
            · rw [dite_eq_left h1', hypergraphEval_leaf]
              exact (exists_toReal_eq_one_unique 𝒟' (Classical.choose_spec h1') he').symm
            · rw [dite_eq_right h1', hypergraphEval_node]
              have hex := exists_uncertain_in_negPosterior 𝒟 S' hneg h1'
              set v := Classical.choose hex
              have hv := Classical.choose_spec hex
              have hpos' := erase_hpos_of_uncertain 𝒟' hv.2.1
              have hneg' := erase_hneg_of_uncertain 𝒟' hv.2.2
              cases hb' : groupOracle (edgeIndicator e) {v}
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hv_not : v ∉ e := by simpa [groupOracle_singleton] using hb'
                have he_er : e ⊆ Finset.univ.erase v := fun u hu ↦
                  Finset.mem_erase.mpr ⟨fun huv ↦ hv_not (huv ▸ hu), Finset.mem_univ u⟩
                have he'' := mem_negPosterior_support 𝒟' (Finset.univ.erase v) hneg' he' he_er
                have hcert := Finset.card_le_card (certainVertices_subset_of_support_subset
                  ((negPosterior_support_subset 𝒟' (Finset.univ.erase v) hneg').trans
                    (negPosterior_support_subset 𝒟 S' hneg)))
                have _ := card_neg_erase_lt 𝒟 S' hneg hv.2.1 hv.2.2
                exact hypergraphEval_truncatedGreedyAdaptiveTree
                  (negPosterior 𝒟' (Finset.univ.erase v) hneg') (k + 1) hc0 hc1 he'' (by omega)
              · simp only [↓reduceIte]
                have hv_mem : v ∈ e := by simpa [groupOracle_singleton] using hb'
                have he_ner : ¬ e ⊆ Finset.univ.erase v :=
                  fun h ↦ (Finset.mem_erase.mp (h hv_mem)).1 rfl
                have he'' := mem_posPosterior_support 𝒟' (Finset.univ.erase v) hpos' he' he_ner
                have hcert_sub := certainVertices_subset_of_support_subset
                  ((posPosterior_support_subset 𝒟' _ hpos').trans
                    (negPosterior_support_subset 𝒟 S' hneg))
                have hv_not_cert : v ∉ certainVertices 𝒟 := fun hc_v ↦ by
                  have := (mem_certainVertices 𝒟' v).mp
                    (certainVertices_subset_of_support_subset
                      (negPosterior_support_subset 𝒟 S' hneg) hc_v)
                  linarith [hv.2.2]
                have hcert_succ : (certainVertices 𝒟).card + 1 ≤
                    (certainVertices (posPosterior 𝒟' (Finset.univ.erase v) hpos')).card := by
                  rw [← Finset.card_insert_of_notMem hv_not_cert]
                  exact Finset.card_le_card
                    (Finset.insert_subset_iff.mpr
                      ⟨mem_certainVertices_posPosterior_erase 𝒟' v hpos', hcert_sub⟩)
                have _ := card_pos_erase_lt 𝒟 S' hneg hv.2.1 hv.2.2
                exact hypergraphEval_truncatedGreedyAdaptiveTree
                  (posPosterior 𝒟' (Finset.univ.erase v) hpos') k hc0 hc1 he'' (by omega)
          · simp only [↓reduceIte]
            have he_nsub := (groupOracle_active_sdiff_eq_true_iff 𝒟 S' e he).mp hb
            have hpos := hpos_of_mem_support_not_subset 𝒟 S' he he_nsub
            rw [dite_eq_left hpos, Option.getD_some]
            have he' := mem_posPosterior_support 𝒟 S' hpos he he_nsub
            have hcert := Finset.card_le_card
              (certainVertices_subset_of_support_subset (posPosterior_support_subset 𝒟 S' hpos))
            have _ := greedy_card_pos 𝒟 hc0 hc_half.2 hpos
            exact hypergraphEval_truncatedGreedyAdaptiveTree (posPosterior 𝒟 S' hpos) (k + 1)
              hc0 hc1 he' (by omega)
termination_by supportCard 𝒟

/-- Success-probability lower bound for `truncatedGreedyAdaptiveTree`: every hyperedge of
cardinality at most `K` is recovered exactly. -/
theorem hypergraphSuccessProb_truncatedGreedyAdaptiveTree_ge (𝒟 : PMF (Finset V)) {c : ℝ} (K : ℕ)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ e.card ≤ K), (𝒟 e).toReal ≤
      hypergraphSuccessProb 𝒟 (truncatedGreedyAdaptiveTree 𝒟 c K) := by
  rw [Finset.sum_filter, hypergraphSuccessProb_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hK : e.card ≤ K
  · by_cases he : e ∈ 𝒟.support
    · simp [hK, hypergraphEval_truncatedGreedyAdaptiveTree 𝒟 K hc0 hc1 he (by omega)]
    · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
      simp [h0]
  · simp only [hK, ↓reduceIte]; split_ifs <;> simp [ENNReal.toReal_nonneg]

/-- Pointwise query-cost upper bound for `truncatedGreedyAdaptiveTree 𝒟 c K`: for `c ∈ (0, 1/3]`
and every `e ∈ 𝒟.support`, the query count is at most
`2 · log(1 / 𝒟(e)) / log(1 / (1 - c)) + 2 · K`. -/
theorem hypergraphCost_truncatedGreedyAdaptiveTree_le (𝒟 : PMF (Finset V)) {c : ℝ} (K : ℕ)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) {e : Finset V} (he : e ∈ 𝒟.support) :
    (hypergraphCost (truncatedGreedyAdaptiveTree 𝒟 c K) e : ℝ) ≤
      2 * (Real.log (1 / (𝒟 e).toReal) / Real.log (1 / (1 - c))) + 2 * (K : ℝ) := by
  classical
  have hc_lt1 : c < 1 := by linarith
  have he_pos : 0 < (𝒟 e).toReal := (mem_support_iff_toReal_pos 𝒟 e).mp he
  have hlog_nn := log_ratio_nonneg he_pos (toReal_le_one 𝒟 e) hc0 hc_lt1
  cases K with
  | zero =>
      rw [truncatedGreedyAdaptiveTree_zero, hypergraphCost_leaf]
      simp only [Nat.cast_zero, mul_zero, add_zero]; linarith
  | succ k =>
      rw [truncatedGreedyAdaptiveTree_def]; dsimp only
      have hc : 0 < c ∧ c ≤ 1 / 3 := ⟨hc0, hc1⟩
      have hc_half : 0 < c ∧ c < 1 / 2 := ⟨hc0, by linarith⟩
      rw [dite_eq_left hc]
      by_cases h1 : ∃ e₀ : Finset V, (𝒟 e₀).toReal = 1
      · rw [greedyStep_of_unique hc_half h1, hypergraphCost_leaf]
        have hk : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
        simp only [Nat.cast_zero]; linarith
      · set S₀ := activeVertices 𝒟
        set S' := greedySplitSet 𝒟 c S₀
        have hneg := greedy_hneg 𝒟 hc0 hc_half.2
        by_cases hbal : c ≤ subsetWeight 𝒟 S' ∧ subsetWeight 𝒟 S' ≤ 1 - c
        · rw [greedyStep_of_bal hc_half h1 hbal, hypergraphCost_node, Nat.cast_add, Nat.cast_one]
          have hpos := greedy_hpos_of_le 𝒟 hc0 hbal.2
          cases hb : groupOracle (edgeIndicator e) (S₀ \ S')
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have he_sub := (groupOracle_active_sdiff_eq_false_iff 𝒟 S' e he).mp hb
            have he' := mem_negPosterior_support 𝒟 S' hneg he he_sub
            have _ := greedy_card_neg 𝒟 hc0 hneg hbal.2
            have ih := hypergraphCost_truncatedGreedyAdaptiveTree_le (negPosterior 𝒟 S' hneg)
              (k + 1) hc0 hc1 he'
            have hdrop := log_ratio_drop he_pos ((mem_support_iff_toReal_pos _ e).mp he') hc0
              hc_lt1 (negPosterior_toReal_ge_div_one_sub 𝒟 S' hneg hbal.2 he_sub)
            linarith
          · simp only [↓reduceIte]
            have he_nsub := (groupOracle_active_sdiff_eq_true_iff 𝒟 S' e he).mp hb
            have he' := mem_posPosterior_support 𝒟 S' hpos he he_nsub
            have _ := greedy_card_pos 𝒟 hc0 hc_half.2 hpos
            have ih := hypergraphCost_truncatedGreedyAdaptiveTree_le (posPosterior 𝒟 S' hpos)
              (k + 1) hc0 hc1 he'
            have hdrop := log_ratio_drop he_pos ((mem_support_iff_toReal_pos _ e).mp he') hc0
              hc_lt1 (posPosterior_toReal_ge_div_one_sub 𝒟 S' hpos hbal.1 he_nsub)
            linarith
        · rw [greedyStep_of_unbal hc_half h1 hbal]; dsimp only
          rw [hypergraphCost_node, Nat.cast_add, Nat.cast_one]
          have hspec := (greedySplitSet_spec 𝒟 c S₀ (greedy_hS₀ 𝒟 hc0)).resolve_left hbal
          cases hb : groupOracle (edgeIndicator e) (S₀ \ S')
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have he_sub := (groupOracle_active_sdiff_eq_false_iff 𝒟 S' e he).mp hb
            let 𝒟' := negPosterior 𝒟 S' hneg
            have he' : e ∈ 𝒟'.support := mem_negPosterior_support 𝒟 S' hneg he he_sub
            have he'_pos : 0 < (𝒟' e).toReal := (mem_support_iff_toReal_pos 𝒟' e).mp he'
            have he'_ge : (𝒟 e).toReal ≤ (𝒟' e).toReal := by
              rw [negPosterior_toReal, ite_eq_left_iff.mpr fun h ↦ absurd he_sub h,
                le_div_iff₀ (by rw [← sum_filter_subset_toReal]; exact hneg)]
              exact mul_le_of_le_one_right he_pos.le (subsetWeight_le_one 𝒟 S')
            by_cases h1' : ∃ e₀ : Finset V, (𝒟' e₀).toReal = 1
            · rw [dite_eq_left h1', hypergraphCost_leaf, Nat.cast_zero, add_zero]
              have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
              linarith
            · rw [dite_eq_right h1', hypergraphCost_node, Nat.cast_add, Nat.cast_one]
              have hex := exists_uncertain_in_negPosterior 𝒟 S' hneg h1'
              set v := Classical.choose hex
              have hv := Classical.choose_spec hex
              have hpos' := erase_hpos_of_uncertain 𝒟' hv.2.1
              have hneg' := erase_hneg_of_uncertain 𝒟' hv.2.2
              cases hb' : groupOracle (edgeIndicator e) {v}
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hv_not : v ∉ e := by simpa [groupOracle_singleton] using hb'
                have he_er : e ⊆ Finset.univ.erase v := fun u hu ↦
                  Finset.mem_erase.mpr ⟨fun huv ↦ hv_not (huv ▸ hu), Finset.mem_univ u⟩
                have he'' := mem_negPosterior_support 𝒟' (Finset.univ.erase v) hneg' he' he_er
                have hv_gt :=
                  nodeInfectionProb_negPosterior_gt 𝒟 S' hc0 hc_half.2 hspec.1 hspec.2 hneg hv.1
                have he''_ge : (𝒟 e).toReal / (1 - c) ≤
                    (negPosterior 𝒟' (Finset.univ.erase v) hneg' e).toReal :=
                  (div_le_div_of_nonneg_right he'_ge (by linarith)).trans
                    (negPosterior_toReal_ge_div_one_sub 𝒟' _ hneg'
                      (by rw [subsetWeight_erase_univ]; linarith) he_er)
                have _ := card_neg_erase_lt 𝒟 S' hneg hv.2.1 hv.2.2
                have ih := hypergraphCost_truncatedGreedyAdaptiveTree_le
                  (negPosterior 𝒟' (Finset.univ.erase v) hneg') (k + 1) hc0 hc1 he''
                have hdrop := log_ratio_drop he_pos ((mem_support_iff_toReal_pos _ e).mp he'') hc0
                  hc_lt1 he''_ge
                linarith
              · simp only [↓reduceIte]
                have hv_mem : v ∈ e := by simpa [groupOracle_singleton] using hb'
                have he_ner : ¬ e ⊆ Finset.univ.erase v :=
                  fun h ↦ (Finset.mem_erase.mp (h hv_mem)).1 rfl
                have he'' := mem_posPosterior_support 𝒟' (Finset.univ.erase v) hpos' he' he_ner
                have he''_ge : (𝒟 e).toReal ≤
                    (posPosterior 𝒟' (Finset.univ.erase v) hpos' e).toReal := by
                  refine he'_ge.trans ?_
                  rw [posPosterior_toReal, ite_eq_left_iff.mpr fun h ↦ absurd he_ner h,
                    subsetWeight_erase_univ, le_div_iff₀ (by linarith [hv.2.1])]
                  exact mul_le_of_le_one_right he'_pos.le
                    (by linarith [nodeInfectionProb_le_one 𝒟' v])
                have _ := card_pos_erase_lt 𝒟 S' hneg hv.2.1 hv.2.2
                have ih := hypergraphCost_truncatedGreedyAdaptiveTree_le
                  (posPosterior 𝒟' (Finset.univ.erase v) hpos') k hc0 hc1 he''
                have hmono := log_ratio_mono he_pos ((mem_support_iff_toReal_pos _ e).mp he'') hc0
                  hc_lt1 he''_ge
                have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
                linarith
          · simp only [↓reduceIte]
            have he_nsub := (groupOracle_active_sdiff_eq_true_iff 𝒟 S' e he).mp hb
            have hpos := hpos_of_mem_support_not_subset 𝒟 S' he he_nsub
            rw [dite_eq_left hpos, Option.getD_some]
            have he' := mem_posPosterior_support 𝒟 S' hpos he he_nsub
            have _ := greedy_card_pos 𝒟 hc0 hc_half.2 hpos
            have ih := hypergraphCost_truncatedGreedyAdaptiveTree_le (posPosterior 𝒟 S' hpos)
              (k + 1) hc0 hc1 he'
            have hdrop := log_ratio_drop he_pos ((mem_support_iff_toReal_pos _ e).mp he') hc0
              hc_lt1 (posPosterior_toReal_ge_div_one_sub 𝒟 S' hpos (by linarith [hspec.1]) he_nsub)
            linarith
termination_by supportCard 𝒟

/-- Expected query-cost upper bound for `truncatedGreedyAdaptiveTree 𝒟 c K`: for `c ∈ (0, 1/3]`,
`E[L] ≤ (2 / log₂(1 / (1 - c))) · H(𝒟) + 2 · K`. -/
theorem hypergraphExpectedCost_truncatedGreedyAdaptiveTree_le (𝒟 : PMF (Finset V)) {c : ℝ}
    (K : ℕ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) :
    hypergraphExpectedCost 𝒟 (truncatedGreedyAdaptiveTree 𝒟 c K) ≤
      (2 / Real.logb 2 (1 / (1 - c))) * InformationTheory.pmfEntropyBase 2 𝒟 + 2 * (K : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [hypergraphExpectedCost_def]
  calc
    ∑ e : Finset V, (𝒟 e).toReal * (hypergraphCost (truncatedGreedyAdaptiveTree 𝒟 c K) e : ℝ)
        ≤ ∑ e : Finset V, ((2 / Real.log (1 / (1 - c))) * Real.negMulLog (𝒟 e).toReal +
            2 * (K : ℝ) * (𝒟 e).toReal) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          by_cases he : e ∈ 𝒟.support
          · refine (mul_le_mul_of_nonneg_left
              (hypergraphCost_truncatedGreedyAdaptiveTree_le 𝒟 K hc0 hc1 he)
              ENNReal.toReal_nonneg).trans_eq ?_
            rw [Real.negMulLog_def, one_div, Real.log_inv]; ring
          · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
            simp [h0]
    _ = (2 / Real.log (1 / (1 - c))) * (∑ e : Finset V, Real.negMulLog (𝒟 e).toReal) +
          2 * (K : ℝ) * (∑ e : Finset V, (𝒟 e).toReal) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (2 / Real.logb 2 (1 / (1 - c))) * InformationTheory.pmfEntropyBase 2 𝒟 + 2 * (K : ℝ) := by
        rw [𝒟.sum_toReal_eq_one, mul_one, InformationTheory.pmfEntropyBase_def, Real.logb,
          Nat.cast_ofNat]
        field_simp [hlog2_pos.ne']

/-- Truncated greedy adaptive testing under edge-size concentration: if `E'` has mass at least
`1 - ε` and every edge in `E'` has size at most `f₂ ≥ 0`, then for `c ∈ (0, 1/3]` there exists an
adaptive tree with success probability at least `1 - ε` and expected cost at most
`(2 / log₂(1 / (1 - c))) · H(𝒟) + 2 · f₂`. -/
theorem exists_truncatedGreedy_of_edge_concentration (𝒟 : PMF (Finset V))
    (E' : Finset (Finset V)) {c f₂ ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) (hf₂ : 0 ≤ f₂)
    (hconc : 1 - ε ≤ ∑ e ∈ E', (𝒟 e).toReal) (hcard : ∀ e ∈ E', (e.card : ℝ) ≤ f₂) :
    ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      1 - ε ≤ hypergraphSuccessProb 𝒟 T ∧
      hypergraphExpectedCost 𝒟 T ≤
        (2 / Real.logb 2 (1 / (1 - c))) * InformationTheory.pmfEntropyBase 2 𝒟 + 2 * f₂ := by
  refine ⟨truncatedGreedyAdaptiveTree 𝒟 c (Nat.floor f₂), ?_, ?_⟩
  · have hsub : E' ⊆ Finset.univ.filter (fun e : Finset V ↦ e.card ≤ Nat.floor f₂) := fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Nat.le_floor (hcard e he)⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun e ↦ (𝒟 e).toReal)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
    exact hconc.trans
      (hsum.trans (hypergraphSuccessProb_truncatedGreedyAdaptiveTree_ge 𝒟 _ hc0 hc1))
  · linarith [Nat.floor_le hf₂,
      hypergraphExpectedCost_truncatedGreedyAdaptiveTree_le 𝒟 (Nat.floor f₂) hc0 hc1]

/-- Markov-tail truncated greedy adaptive testing bound: for any hyperedge prior `𝒟`,
`c ∈ (0, 1/3]`, and `ε > 0`, there exists an adaptive tree with success probability at least
`1 - ε` and expected cost at most `(2 / log₂(1 / (1 - c))) · H(𝒟) + 2 · μ / ε`. -/
theorem exists_truncatedGreedy_markov (𝒟 : PMF (Finset V)) {c ε : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 3) (hε : 0 < ε) :
    ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      1 - ε ≤ hypergraphSuccessProb 𝒟 T ∧
      hypergraphExpectedCost 𝒟 T ≤
        (2 / Real.logb 2 (1 / (1 - c))) * InformationTheory.pmfEntropyBase 2 𝒟 +
          2 * expectedInfections 𝒟 / ε := by
  classical
  set f₂ := expectedInfections 𝒟 / ε
  have hf₂ : 0 ≤ f₂ := div_nonneg (expectedInfections_nonneg 𝒟) hε.le
  set E' := Finset.univ.filter fun e : Finset V ↦ (e.card : ℝ) ≤ f₂
  have htail : ∑ e : Finset V, (if f₂ < (e.card : ℝ) then (𝒟 e).toReal else 0) ≤ ε := by
    by_cases hμ : expectedInfections 𝒟 = 0
    · have hf₂0 : f₂ = 0 := by simp [f₂, hμ]
      have hzero : ∑ e : Finset V, (if f₂ < (e.card : ℝ) then (𝒟 e).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases he : e ∈ 𝒟.support
        · have hsum0 : ∑ f : Finset V, (𝒟 f).toReal * (f.card : ℝ) = 0 := by
            rw [← expectedInfections_eq_sum_card, hμ]
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
            (fun f _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))).mp hsum0 e
            (Finset.mem_univ e)
          have hcard0 : (e.card : ℝ) = 0 :=
            (mul_eq_zero.mp hterm0).resolve_left ((mem_support_iff_toReal_pos 𝒟 e).mp he).ne'
          simp [hf₂0, hcard0]
        · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
          simp [h0]
      linarith
    · have hμ_pos : 0 < expectedInfections 𝒟 :=
        lt_of_le_of_ne (expectedInfections_nonneg 𝒟) (Ne.symm hμ)
      have hmk := prob_card_gt_le_markov 𝒟 (show 0 < f₂ from div_pos hμ_pos hε)
      have hdiv : expectedInfections 𝒟 / f₂ = ε := by dsimp [f₂]; field_simp [hμ_pos.ne', hε.ne']
      rw [hdiv] at hmk
      exact hmk
  have hpart : ∑ e ∈ E', (𝒟 e).toReal +
      ∑ e : Finset V, (if f₂ < (e.card : ℝ) then (𝒟 e).toReal else 0) = 1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← 𝒟.sum_toReal_eq_one]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hle : (e.card : ℝ) ≤ f₂
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  obtain ⟨T, hsucc, hcost⟩ := exists_truncatedGreedy_of_edge_concentration 𝒟 E' (ε := ε) hc0 hc1
    hf₂ (by linarith) fun e he ↦ (Finset.mem_filter.mp he).2
  exact ⟨T, hsucc, by simpa [f₂, mul_div_assoc] using hcost⟩

/-- Optimal-threshold (`c = 1 / 3`) Markov-tail truncated greedy bound: for any hyperedge prior
`𝒟` and `ε > 0`, there exists an adaptive tree with success probability at least `1 - ε` and
expected cost at most `(2 / log₂(3 / 2)) · H(𝒟) + 2 · μ / ε`. -/
theorem exists_truncatedGreedy_markov_optimal (𝒟 : PMF (Finset V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      1 - ε ≤ hypergraphSuccessProb 𝒟 T ∧
      hypergraphExpectedCost 𝒟 T ≤
        (2 / Real.logb 2 (3 / 2)) * InformationTheory.pmfEntropyBase 2 𝒟 +
          2 * expectedInfections 𝒟 / ε := by
  have h := exists_truncatedGreedy_markov 𝒟 (c := (1 / 3 : ℝ)) (by norm_num) le_rfl hε
  have hfrac : (1 : ℝ) / (1 - (1 / 3 : ℝ)) = 3 / 2 := by norm_num
  rw [hfrac] at h
  exact h

end TruncatedGreedy

/-! ### 6. Non-Vacuity Witness -/

section Witness

/-- Concrete non-degenerate witness on `Fin 4`: the 2-regular prior uniform on `{0, 1}` and `{1, 2}`
has marginals `(1/2, 1, 1/2, 0)` (exhibiting uncertain, certain, and zero-probability vertices),
zero error and query hygiene for `greedyAdaptiveTree`, exact recovery at `K = 2` for
`truncatedGreedyAdaptiveTree`, and satisfies the regular-hypergraph cost bound. -/
theorem exists_greedyAdaptiveBounds_witness :
    ∃ 𝒟 : PMF (Finset (Fin 4)),
      nodeInfectionProb 𝒟 0 = 1 / 2 ∧
      nodeInfectionProb 𝒟 1 = 1 ∧
      nodeInfectionProb 𝒟 2 = 1 / 2 ∧
      nodeInfectionProb 𝒟 3 = 0 ∧
      (∀ e ∈ 𝒟.support, e.card = 2) ∧
      expectedInfections 𝒟 = 2 ∧
      InformationTheory.pmfEntropyBase 2 𝒟 = 1 ∧
      AllQueriesSatisfy
        (fun Q ↦ ∀ v ∈ Q, 0 < nodeInfectionProb 𝒟 v ∧ nodeInfectionProb 𝒟 v < 1)
        (greedyAdaptiveTree 𝒟 (1 / 3)) ∧
      hypergraphErrorProb 𝒟 (greedyAdaptiveTree 𝒟 (1 / 3)) = 0 ∧
      hypergraphSuccessProb 𝒟 (truncatedGreedyAdaptiveTree 𝒟 (1 / 3) 2) = 1 ∧
      hypergraphExpectedCost 𝒟 (regularGreedyAdaptiveTree 𝒟 (1 / 3)) ≤
        InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (3 / 2) + 7 := by
  let e₁ : Finset (Fin 4) := {0, 1}
  let e₂ : Finset (Fin 4) := {1, 2}
  have hne : e₁ ≠ e₂ := by decide
  let 𝒟 : PMF (Finset (Fin 4)) :=
    PMF.ofFintype (fun e ↦ if e = e₁ ∨ e = e₂ then (1 / 2 : ℝ≥0∞) else 0) (by
      have hsum : ∑ e : Finset (Fin 4), (if e = e₁ ∨ e = e₂ then (1 / 2 : ℝ≥0∞) else 0) =
          ∑ e ∈ ({e₁, e₂} : Finset (Finset (Fin 4))), (1 / 2 : ℝ≥0∞) := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
      rw [hsum, Finset.sum_pair hne, one_div]; exact ENNReal.inv_two_add_inv_two)
  have htoReal : ∀ e : Finset (Fin 4),
      (𝒟 e).toReal = if e = e₁ ∨ e = e₂ then (1 / 2 : ℝ) else 0 := fun e ↦ by
    change (if e = e₁ ∨ e = e₂ then (1 / 2 : ℝ≥0∞) else 0).toReal = _
    split_ifs <;> norm_num
  have hsupp : ∀ e : Finset (Fin 4), e ∈ 𝒟.support ↔ e = e₁ ∨ e = e₂ := fun e ↦ by
    rw [mem_support_iff_toReal_pos, htoReal]; split_ifs with h <;> simp [h]
  have hsum_pair : ∀ f : Finset (Fin 4) → ℝ,
      (∑ e : Finset (Fin 4), (𝒟 e).toReal * f e) = (1 / 2 : ℝ) * f e₁ + (1 / 2 : ℝ) * f e₂ := by
    intro f
    have h1 : ∑ e : Finset (Fin 4), (𝒟 e).toReal * f e =
        ∑ e ∈ ({e₁, e₂} : Finset (Finset (Fin 4))), (𝒟 e).toReal * f e := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
      have hnot : ¬ (e = e₁ ∨ e = e₂) := by simpa using he
      simp [htoReal, hnot]
    rw [h1, Finset.sum_pair hne, htoReal, htoReal]; simp
  have hnode : ∀ v : Fin 4, nodeInfectionProb 𝒟 v =
      (if v ∈ e₁ then (1 / 2 : ℝ) else 0) + (if v ∈ e₂ then (1 / 2 : ℝ) else 0) := fun v ↦ by
    rw [nodeInfectionProb_def]
    have h1 : ∑ e : Finset (Fin 4), (if v ∈ e then (𝒟 e).toReal else 0) =
        ∑ e : Finset (Fin 4), (𝒟 e).toReal * (if v ∈ e then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [h1, hsum_pair]; split_ifs <;> norm_num
  have hp0 : nodeInfectionProb 𝒟 0 = 1 / 2 := by
    rw [hnode]; simp [show (0 : Fin 4) ∈ e₁ by decide, show (0 : Fin 4) ∉ e₂ by decide]
  have hp1 : nodeInfectionProb 𝒟 1 = 1 := by
    rw [hnode]; simp [show (1 : Fin 4) ∈ e₁ by decide, show (1 : Fin 4) ∈ e₂ by decide]; norm_num
  have hp2 : nodeInfectionProb 𝒟 2 = 1 / 2 := by
    rw [hnode]; simp [show (2 : Fin 4) ∉ e₁ by decide, show (2 : Fin 4) ∈ e₂ by decide]
  have hp3 : nodeInfectionProb 𝒟 3 = 0 := by
    rw [hnode]; simp [show (3 : Fin 4) ∉ e₁ by decide, show (3 : Fin 4) ∉ e₂ by decide]
  have hreg : ∀ e ∈ 𝒟.support, e.card = 2 := fun e he ↦ by
    rcases (hsupp e).mp he with rfl | rfl <;> decide
  have hμ : expectedInfections 𝒟 = 2 := by
    rw [expectedInfections_eq_sum_card, hsum_pair,
      show e₁.card = 2 by decide, show e₂.card = 2 by decide]; norm_num
  have hH : InformationTheory.pmfEntropyBase 2 𝒟 = 1 := by
    rw [InformationTheory.pmfEntropyBase_def]
    have hsum : ∑ e : Finset (Fin 4), Real.negMulLog (𝒟 e).toReal =
        ∑ e ∈ ({e₁, e₂} : Finset (Finset (Fin 4))), Real.negMulLog (𝒟 e).toReal := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
      have hnot : ¬ (e = e₁ ∨ e = e₂) := by simpa using he
      simp [htoReal, hnot]
    rw [hsum, Finset.sum_pair hne, htoReal, htoReal]
    simp only [true_or, or_true, ↓reduceIte, Real.negMulLog_def, Nat.cast_ofNat]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [one_div, Real.log_inv]; field_simp [hlog2]; ring
  have hsucc : hypergraphSuccessProb 𝒟 (truncatedGreedyAdaptiveTree 𝒟 (1 / 3) 2) = 1 := by
    have hle : hypergraphSuccessProb 𝒟 (truncatedGreedyAdaptiveTree 𝒟 (1 / 3) 2) ≤ 1 := by
      rw [hypergraphSuccessProb_def, ← 𝒟.sum_toReal_eq_one]
      exact Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
    have hge := hypergraphSuccessProb_truncatedGreedyAdaptiveTree_ge 𝒟 2 (c := (1 / 3 : ℝ))
      (by norm_num) le_rfl
    have hfilt : ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin 4) ↦ e.card ≤ 2),
        (𝒟 e).toReal = 1 := by
      rw [Finset.sum_filter, ← 𝒟.sum_toReal_eq_one]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ 𝒟.support
      · simp [hreg e he]
      · have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using he
        simp [h0]
    linarith
  have hcost : hypergraphExpectedCost 𝒟 (regularGreedyAdaptiveTree 𝒟 (1 / 3)) ≤
      InformationTheory.pmfEntropyBase 2 𝒟 / Real.logb 2 (3 / 2) + 7 := by
    have h := hypergraphExpectedCost_regularGreedyAdaptiveTree_le 𝒟 2 hreg (c := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)
    have hfrac : (1 : ℝ) / (1 - (1 / 3 : ℝ)) = 3 / 2 := by norm_num
    rw [hfrac] at h; linarith
  exact ⟨𝒟, hp0, hp1, hp2, hp3, hreg, hμ, hH,
    greedyAdaptiveTree_never_queries_certain_or_zero 𝒟 (by norm_num) (by norm_num),
    hypergraphErrorProb_greedyAdaptiveTree_eq_zero 𝒟 (by norm_num) (by norm_num),
    hsucc, hcost⟩

end Witness

end ProbabilityTheory
