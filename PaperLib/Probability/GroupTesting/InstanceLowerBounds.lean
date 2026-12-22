module

public import PaperLib.Probability.GroupTesting.Hypergraph
public import PaperLib.Probability.GroupTesting.EntropyLowerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Instance-Based and Structural Lower Bounds for Adaptive Group Testing

This module develops deterministic and randomized adaptive group testing lower bounds on
structured hypergraph instances, along with a nested-prefix binary-search separation example, using
only standard Lean axioms:

1. **Missing-block adaptive lower bounds**:
   `ProbabilityTheory.missingBlock_adaptive_lower_bound_subset_nat`,
   `ProbabilityTheory.missingBlock_adaptive_lower_bound`,
   `ProbabilityTheory.missingBlock_adaptive_avg_lower_bound`,
   `ProbabilityTheory.missingBlock_randomized_lower_bound`,
   `ProbabilityTheory.missingBlock_randomized_avg_lower_bound`.
2. **Uniform edge priors, disjoint-clique union bounds, and dense double-counting**:
   `ProbabilityTheory.uniformEdgesPMF`, `ProbabilityTheory.pmfEntropyBase_uniformEdgesPMF`,
   `ProbabilityTheory.missingBlock_uniform_adaptive_lower_bound`,
   `ProbabilityTheory.missingBlock_uniform_randomized_lower_bound`,
   `ProbabilityTheory.disjointCliques_uniform_adaptive_lower_bound`,
   `ProbabilityTheory.disjointCliques_uniform_randomized_lower_bound`,
   `ProbabilityTheory.disjointCliques_uniform_adaptive_sq_lower_bound`,
   `ProbabilityTheory.exists_dense_clique_subset`,
   `ProbabilityTheory.dense_clique_uniform_adaptive_lower_bound`,
   `ProbabilityTheory.dense_clique_uniform_randomized_lower_bound`,
   `ProbabilityTheory.exists_dense_clique_adaptive_lower_bound`.
3. **Downward-closed zero-error lower bounds**:
   `ProbabilityTheory.card_filter_eval_erase_ne_le_hypergraphCost`,
   `ProbabilityTheory.card_le_hypergraphCost_of_downward_closed`,
   `ProbabilityTheory.expectedInfections_le_hypergraphExpectedCost_of_downward_closed`,
   `ProbabilityTheory.expectedInfections_le_randomized_expectedCost_of_downward_closed`,
   `ProbabilityTheory.expectedInfections_le_hypergraphExpectedCost_of_full_support`,
   `ProbabilityTheory.expectedInfections_le_randomized_expectedCost_of_full_support`.
4. **Nested prefix binary-search upper bound and concrete witness**:
   `ProbabilityTheory.nestedPrefixEdge`, `ProbabilityTheory.nestedPrefixEdges`,
   `ProbabilityTheory.expectedInfections_nestedPrefixEdges`,
   `ProbabilityTheory.pmfEntropyBase_nestedPrefixEdges`,
   `ProbabilityTheory.binarySearchPrefixTree`,
   `ProbabilityTheory.hypergraphEval_binarySearchPrefixTree`,
   `ProbabilityTheory.hypergraphErrorProb_binarySearchPrefixTree`,
   `ProbabilityTheory.hypergraphCost_binarySearchPrefixTree_le`,
   `ProbabilityTheory.hypergraphExpectedCost_binarySearchPrefixTree_le`,
   `ProbabilityTheory.exists_instanceLowerBounds_witness`.

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Missing-block and missing-vertex adaptive lower bounds -/

section MissingBlock

private lemma sdiff_injective_of_disjoint {V ι : Type*} [DecidableEq V]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    Function.Injective (fun i ↦ S \ B i) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  obtain ⟨v, hv⟩ := hB_ne i
  have hv_in : v ∈ S \ B j :=
    Finset.mem_sdiff.mpr ⟨hB_sub i hv, Finset.disjoint_left.mp (hB_disj i j hne) hv⟩
  rw [← hij] at hv_in
  exact (Finset.mem_sdiff.mp hv_in).2 hv

private lemma oracle_sdiff_trichotomy {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (S : Finset V) (B : ι → Finset V) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (A : Finset ι) (Q : Finset V) :
    (∃ b : Bool, ∀ i ∈ A, groupOracle (edgeIndicator (S \ B i)) Q = b) ∨
      (∃ i₀ ∈ A, groupOracle (edgeIndicator (S \ B i₀)) Q = false ∧
        ∀ i ∈ A.erase i₀, groupOracle (edgeIndicator (S \ B i)) Q = true) := by
  let F : Finset ι := A.filter (fun i ↦ groupOracle (edgeIndicator (S \ B i)) Q = false)
  rcases Nat.lt_trichotomy F.card 1 with h0 | h1 | h2
  · left
    refine ⟨true, fun i hi ↦ ?_⟩
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    have hnot : i ∉ F := by rw [hF0]; exact Finset.notMem_empty i
    simp only [F, Finset.mem_filter, hi, true_and] at hnot
    exact Bool.eq_true_of_not_eq_false hnot
  · right
    obtain ⟨i₀, hF1⟩ := Finset.card_eq_one.mp h1
    have hi₀F : i₀ ∈ F := by rw [hF1]; exact Finset.mem_singleton_self i₀
    have hi₀ : i₀ ∈ A ∧ groupOracle (edgeIndicator (S \ B i₀)) Q = false := by
      simpa [F] using hi₀F
    refine ⟨i₀, hi₀.1, hi₀.2, fun i hi ↦ ?_⟩
    have hnotF : i ∉ F := by rw [hF1]; simp [(Finset.mem_erase.mp hi).1]
    simp only [F, Finset.mem_filter, (Finset.mem_erase.mp hi).2, true_and] at hnotF
    exact Bool.eq_true_of_not_eq_false hnotF
  · left
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp h2
    have h1F := (groupOracle_edgeIndicator_eq_false_iff _ Q).mp (Finset.mem_filter.mp hi₁).2
    have h2F := (groupOracle_edgeIndicator_eq_false_iff _ Q).mp (Finset.mem_filter.mp hi₂).2
    have hSQ : Disjoint S Q := by
      rw [Finset.disjoint_left]
      intro v hvS hvQ
      have hv1 : v ∈ B i₁ := by_contra fun h ↦
        Finset.disjoint_left.mp h1F (Finset.mem_sdiff.mpr ⟨hvS, h⟩) hvQ
      have hv2 : v ∈ B i₂ := by_contra fun h ↦
        Finset.disjoint_left.mp h2F (Finset.mem_sdiff.mpr ⟨hvS, h⟩) hvQ
      exact Finset.disjoint_left.mp (hB_disj i₁ i₂ hne) hv1 hv2
    exact ⟨false, fun i _ ↦ (groupOracle_edgeIndicator_eq_false_iff _ Q).mpr
      (hSQ.mono_left Finset.sdiff_subset)⟩

/-- Inductive integer invariant for testing a disjoint missing-block family `{S \ B i}`:
`s * |A| ≤ 2 * ∑ i ∈ A, cost(T, S \ B i) + |A|`. -/
theorem missingBlock_adaptive_lower_bound_subset_nat {V ι : Type*} [DecidableEq V]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (A : Finset ι) :
    (A.filter (fun i ↦ hypergraphEval T (S \ B i) = S \ B i)).card * A.card ≤
      2 * (∑ i ∈ A, hypergraphCost T (S \ B i)) + A.card := by
  classical
  induction T generalizing A with
  | leaf o =>
      have hinj := sdiff_injective_of_disjoint S B hB_ne hB_sub hB_disj
      have hs1 : (A.filter (fun i ↦ hypergraphEval (.leaf o) (S \ B i) = S \ B i)).card ≤ 1 :=
        Finset.card_le_one.mpr fun i hi j hj ↦ hinj <| by
          have hi' : o = S \ B i := by simpa using (Finset.mem_filter.mp hi).2
          have hj' : o = S \ B j := by simpa using (Finset.mem_filter.mp hj).2
          exact hi'.symm.trans hj'
      simp only [hypergraphCost_leaf, Finset.sum_const_zero, mul_zero, zero_add]
      exact (Nat.mul_le_mul_right A.card hs1).trans_eq (one_mul A.card)
  | node Q k ih =>
      rcases oracle_sdiff_trichotomy S B hB_disj A Q with ⟨b, hb⟩ | ⟨i₀, hi₀A, _, hi_true⟩
      · have hs : A.filter (fun i ↦ hypergraphEval (.node Q k) (S \ B i) = S \ B i) =
            A.filter (fun i ↦ hypergraphEval (k b) (S \ B i) = S \ B i) := by
          ext i; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hi, hev⟩ ↦ ⟨hi, by rwa [hypergraphEval_node, hb i hi] at hev⟩,
            fun ⟨hi, hev⟩ ↦ ⟨hi, by rwa [hypergraphEval_node, hb i hi]⟩⟩
        have hc : ∑ i ∈ A, hypergraphCost (.node Q k) (S \ B i) =
            A.card + ∑ i ∈ A, hypergraphCost (k b) (S \ B i) := by
          rw [Finset.sum_congr rfl fun i hi ↦ by rw [hypergraphCost_node, hb i hi],
            Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hs, hc]; have hih := ih b A; omega
      · let A' := A.erase i₀
        have hAcard : A.card = A'.card + 1 := (Finset.card_erase_add_one hi₀A).symm
        have hsub : A.filter (fun i ↦ hypergraphEval (.node Q k) (S \ B i) = S \ B i) ⊆
            insert i₀ (A'.filter (fun i ↦ hypergraphEval (k true) (S \ B i) = S \ B i)) := by
          intro i hi; rw [Finset.mem_filter] at hi
          by_cases hie : i = i₀
          · subst hie; exact Finset.mem_insert_self _ _
          · have hiA' : i ∈ A' := Finset.mem_erase.mpr ⟨hie, hi.1⟩
            refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hiA', ?_⟩)
            have := hi.2; rwa [hypergraphEval_node, hi_true i hiA'] at this
        have hs_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hc_ge : A.card + ∑ i ∈ A', hypergraphCost (k true) (S \ B i) ≤
            ∑ i ∈ A, hypergraphCost (.node Q k) (S \ B i) := by
          rw [← Finset.add_sum_erase A (fun i ↦ hypergraphCost (.node Q k) (S \ B i)) hi₀A]
          have h0 : 1 ≤ hypergraphCost (.node Q k) (S \ B i₀) := by rw [hypergraphCost_node]; omega
          have hrest : ∑ i ∈ A', hypergraphCost (.node Q k) (S \ B i) =
              A'.card + ∑ i ∈ A', hypergraphCost (k true) (S \ B i) := by
            rw [Finset.sum_congr rfl fun i hi ↦ by rw [hypergraphCost_node, hi_true i hi],
              Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hAcard]
          change A'.card + 1 + ∑ i ∈ A', hypergraphCost (k true) (S \ B i) ≤
            hypergraphCost (.node Q k) (S \ B i₀) + ∑ i ∈ A', hypergraphCost (.node Q k) (S \ B i)
          rw [hrest]; omega
        have hih := ih true A'
        have hs'_le : (A'.filter (fun i ↦ hypergraphEval (k true) (S \ B i) = S \ B i)).card ≤
            A'.card := Finset.card_filter_le _ _
        set a := A'.card
        set s' := (A'.filter (fun i ↦ hypergraphEval (k true) (S \ B i) = S \ B i)).card
        set c' := ∑ i ∈ A', hypergraphCost (k true) (S \ B i)
        have hmul1 : (A.filter (fun i ↦ hypergraphEval (.node Q k) (S \ B i) = S \ B i)).card *
            A.card ≤ (s' + 1) * (a + 1) := by
          rw [hAcard]; exact Nat.mul_le_mul_right (a + 1) hs_le
        have hmul2 : (s' + 1) * (a + 1) ≤ 2 * c' + 3 * a + 1 := by nlinarith
        have hmul3 : 2 * c' + 3 * a + 3 ≤
            2 * (∑ i ∈ A, hypergraphCost (.node Q k) (S \ B i)) + A.card := by rw [hAcard]; omega
        omega

/-- **Deterministic adaptive missing-block lower bound**. -/
theorem missingBlock_adaptive_lower_bound {V ι : Type*} [DecidableEq V] [Fintype ι]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    ((Fintype.card ι : ℝ) *
        (∑ i : ι, if hypergraphEval T (S \ B i) = S \ B i then (1 : ℝ) else 0) -
      (Fintype.card ι : ℝ)) / 2 ≤
      ∑ i : ι, (hypergraphCost T (S \ B i) : ℝ) := by
  have hcast :
      (((Finset.univ.filter (fun i : ι ↦ hypergraphEval T (S \ B i) = S \ B i)).card *
          (Finset.univ : Finset ι).card : ℕ) : ℝ) ≤
        ((2 * (∑ i : ι, hypergraphCost T (S \ B i)) + (Finset.univ : Finset ι).card : ℕ) : ℝ) := by
    exact_mod_cast missingBlock_adaptive_lower_bound_subset_nat S B hB_ne hB_sub hB_disj T
      Finset.univ
  have hs_eq :
      ((Finset.univ.filter (fun i : ι ↦ hypergraphEval T (S \ B i) = S \ B i)).card : ℝ) =
        ∑ i : ι, if hypergraphEval T (S \ B i) = S \ B i then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [Finset.card_univ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
    hs_eq] at hcast
  linarith

/-- Normalized deterministic adaptive missing-block lower bound per hyperedge. -/
theorem missingBlock_adaptive_avg_lower_bound {V ι : Type*}
    [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    ((Fintype.card ι : ℝ) *
        ((∑ i : ι, if hypergraphEval T (S \ B i) = S \ B i then (1 : ℝ) else 0) /
          (Fintype.card ι : ℝ)) - 1) / 2 ≤
      (∑ i : ι, (hypergraphCost T (S \ B i) : ℝ)) / (Fintype.card ι : ℝ) := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right (missingBlock_adaptive_lower_bound S B hB_ne hB_sub hB_disj T)
      hm_pos.le)
  field_simp [hm_pos.ne']

/-- **Randomized adaptive missing-block lower bound**. -/
theorem missingBlock_randomized_lower_bound {V ι R : Type*}
    [DecidableEq V] [Fintype ι] [Fintype R]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (A : RandomizedGroupTest V R) :
    ((Fintype.card ι : ℝ) *
        (∑ r : R, (A.dist r).toReal *
          ∑ i : ι, if hypergraphEval (A.tree r) (S \ B i) = S \ B i then (1 : ℝ) else 0) -
      (Fintype.card ι : ℝ)) / 2 ≤
      ∑ r : R, (A.dist r).toReal * ∑ i : ι, (hypergraphCost (A.tree r) (S \ B i) : ℝ) := by
  have havg :
      ∑ r : R, (A.dist r).toReal * (((Fintype.card ι : ℝ) *
          (∑ i : ι, if hypergraphEval (A.tree r) (S \ B i) = S \ B i then (1 : ℝ) else 0) -
        (Fintype.card ι : ℝ)) / 2) ≤
        ∑ r : R, (A.dist r).toReal * ∑ i : ι, (hypergraphCost (A.tree r) (S \ B i) : ℝ) :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (missingBlock_adaptive_lower_bound S B hB_ne hB_sub hB_disj (A.tree r))
      ENNReal.toReal_nonneg
  have hterm : ∀ r : R,
      (A.dist r).toReal * (((Fintype.card ι : ℝ) *
          (∑ i : ι, if hypergraphEval (A.tree r) (S \ B i) = S \ B i then (1 : ℝ) else 0) -
        (Fintype.card ι : ℝ)) / 2) =
        ((Fintype.card ι : ℝ) * ((A.dist r).toReal *
            ∑ i : ι, if hypergraphEval (A.tree r) (S \ B i) = S \ B i then (1 : ℝ) else 0) -
          (A.dist r).toReal * (Fintype.card ι : ℝ)) / 2 := fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, A.dist.sum_toReal_eq_one, one_mul] at havg
  exact havg

/-- Normalized randomized adaptive missing-block lower bound per hyperedge. -/
theorem missingBlock_randomized_avg_lower_bound {V ι R : Type*}
    [DecidableEq V] [Fintype ι] [Nonempty ι] [Fintype R]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (A : RandomizedGroupTest V R) :
    ((Fintype.card ι : ℝ) *
        ((∑ r : R, (A.dist r).toReal *
            ∑ i : ι, if hypergraphEval (A.tree r) (S \ B i) = S \ B i then (1 : ℝ) else 0) /
          (Fintype.card ι : ℝ)) - 1) / 2 ≤
      (∑ r : R, (A.dist r).toReal * ∑ i : ι, (hypergraphCost (A.tree r) (S \ B i) : ℝ)) /
        (Fintype.card ι : ℝ) := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right (missingBlock_randomized_lower_bound S B hB_ne hB_sub hB_disj A)
      hm_pos.le)
  field_simp [hm_pos.ne']

end MissingBlock

/-! ### Uniform edge priors, disjoint-clique bounds, and dense double-counting -/

section UniformAndDense

/-- Uniform probability mass function on a nonempty finite hyperedge family `E : Finset (Finset V)`.
-/
noncomputable def uniformEdgesPMF {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (hE : E.Nonempty) : PMF (Finset V) :=
  PMF.ofFinset (fun e ↦ if e ∈ E then (E.card : ℝ≥0∞)⁻¹ else 0) E
    (by
      have hcongr : ∑ e ∈ E, (if e ∈ E then (E.card : ℝ≥0∞)⁻¹ else 0) =
          ∑ _e ∈ E, (E.card : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun h ↦ absurd he h
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel]
      · exact Nat.cast_ne_zero.mpr hE.card_pos.ne'
      · exact ENNReal.natCast_ne_top E.card)
    (fun _ he ↦ ite_eq_right_iff.mpr fun h ↦ absurd h he)

/-- Definitional unfolding of `uniformEdgesPMF`. -/
lemma uniformEdgesPMF_def {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (hE : E.Nonempty) :
    uniformEdgesPMF E hE =
      PMF.ofFinset (fun e ↦ if e ∈ E then (E.card : ℝ≥0∞)⁻¹ else 0) E
        (by
          have hcongr : ∑ e ∈ E, (if e ∈ E then (E.card : ℝ≥0∞)⁻¹ else 0) =
              ∑ _e ∈ E, (E.card : ℝ≥0∞)⁻¹ :=
            Finset.sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun h ↦ absurd he h
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel]
          · exact Nat.cast_ne_zero.mpr hE.card_pos.ne'
          · exact ENNReal.natCast_ne_top E.card)
        (fun _ he ↦ ite_eq_right_iff.mpr fun h ↦ absurd h he) := by
  rfl

/-- Pointwise evaluation of `uniformEdgesPMF` in `ℝ≥0∞`. -/
@[simp] lemma uniformEdgesPMF_apply {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (hE : E.Nonempty) (e : Finset V) :
    uniformEdgesPMF E hE e = if e ∈ E then (E.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformEdgesPMF, PMF.ofFinset_apply]

/-- Pointwise evaluation of `uniformEdgesPMF` in `ℝ`. -/
lemma uniformEdgesPMF_toReal {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (hE : E.Nonempty) (e : Finset V) :
    (uniformEdgesPMF E hE e).toReal = if e ∈ E then (E.card : ℝ)⁻¹ else 0 := by
  rw [uniformEdgesPMF_apply]; split_ifs <;> simp [ENNReal.toReal_inv]

/-- Support of `uniformEdgesPMF E hE` equals `E`. -/
@[simp] lemma uniformEdgesPMF_support {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (hE : E.Nonempty) :
    (uniformEdgesPMF E hE).support = (E : Set (Finset V)) := by
  ext e
  rw [PMF.mem_support_iff, uniformEdgesPMF_apply]
  by_cases he : e ∈ E <;> simp [he, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

/-- Base-2 Shannon entropy of `uniformEdgesPMF E hE` equals `logb 2 E.card`. -/
@[simp] theorem pmfEntropyBase_uniformEdgesPMF {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (hE : E.Nonempty) :
    InformationTheory.pmfEntropyBase 2 (uniformEdgesPMF E hE) = Real.logb 2 (E.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat, Real.logb]
  congr 1
  have hcongr : ∑ e ∈ E, Real.negMulLog (uniformEdgesPMF E hE e).toReal =
      ∑ _e ∈ E, Real.negMulLog (E.card : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun e he ↦ by simp [he]
  rw [← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [he], hcongr,
    Finset.sum_const, nsmul_eq_mul, Real.negMulLog_def]
  dsimp only; rw [Real.log_inv]; field_simp [hcard_pos.ne']

/-- Uniform missing-block adaptive lower bound under `uniformEdgesPMF` on `{S \ B i | i : ι}`. -/
theorem missingBlock_uniform_adaptive_lower_bound {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    let E : Finset (Finset V) := Finset.univ.image (fun i ↦ S \ B i)
    let hE : E.Nonempty := ⟨S \ B (Classical.arbitrary ι),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    ((Fintype.card ι : ℝ) * hypergraphSuccessProb (uniformEdgesPMF E hE) T - 1) / 2 ≤
      hypergraphExpectedCost (uniformEdgesPMF E hE) T := by
  intro E hE
  have hinj := sdiff_injective_of_disjoint S B hB_ne hB_sub hB_disj
  have hEcard : E.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
  have hsucc : hypergraphSuccessProb (uniformEdgesPMF E hE) T =
      (∑ i : ι, if hypergraphEval T (S \ B i) = S \ B i then (1 : ℝ) else 0) /
        (Fintype.card ι : ℝ) := by
    have hterm : ∀ i : ι,
        (if hypergraphEval T (S \ B i) = S \ B i then
          (uniformEdgesPMF E hE (S \ B i)).toReal else 0) =
          (if hypergraphEval T (S \ B i) = S \ B i then (1 : ℝ) else 0) /
            (Fintype.card ι : ℝ) := fun i ↦ by
      have hiE : S \ B i ∈ E := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simp only [uniformEdgesPMF_toReal, hiE, ↓reduceIte, hEcard]
      split_ifs <;> simp [div_eq_mul_inv]
    rw [hypergraphSuccessProb_def,
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [he],
      Finset.sum_image fun _ _ _ _ hij ↦ hinj hij,
      Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
  have hcost : hypergraphExpectedCost (uniformEdgesPMF E hE) T =
      (∑ i : ι, (hypergraphCost T (S \ B i) : ℝ)) / (Fintype.card ι : ℝ) := by
    have hterm : ∀ i : ι,
        (uniformEdgesPMF E hE (S \ B i)).toReal * (hypergraphCost T (S \ B i) : ℝ) =
          (hypergraphCost T (S \ B i) : ℝ) / (Fintype.card ι : ℝ) := fun i ↦ by
      have hiE : S \ B i ∈ E := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simp only [uniformEdgesPMF_toReal, hiE, ↓reduceIte, hEcard]; ring
    rw [hypergraphExpectedCost_def,
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [he],
      Finset.sum_image fun _ _ _ _ hij ↦ hinj hij,
      Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
  rw [hsucc, hcost]
  exact missingBlock_adaptive_avg_lower_bound S B hB_ne hB_sub hB_disj T

private lemma randomized_linear_lower_bound {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]
    (𝒟 : PMF (Finset V)) (c : ℝ) (hc : ∀ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      (c * hypergraphSuccessProb 𝒟 T - 1) / 2 ≤ hypergraphExpectedCost 𝒟 T)
    (A : RandomizedGroupTest V R) :
    (c * A.successProb 𝒟 - 1) / 2 ≤ A.expectedCost 𝒟 := by
  have havg :
      ∑ r : R, (A.dist r).toReal * ((c * hypergraphSuccessProb 𝒟 (A.tree r) - 1) / 2) ≤
        ∑ r : R, (A.dist r).toReal * hypergraphExpectedCost 𝒟 (A.tree r) :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hc (A.tree r)) ENNReal.toReal_nonneg
  have hterm : ∀ r : R,
      (A.dist r).toReal * ((c * hypergraphSuccessProb 𝒟 (A.tree r) - 1) / 2) =
        (c * ((A.dist r).toReal * hypergraphSuccessProb 𝒟 (A.tree r)) - (A.dist r).toReal) / 2 :=
    fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, A.dist.sum_toReal_eq_one, ← RandomizedGroupTest.successProb_def,
    ← RandomizedGroupTest.expectedCost_def] at havg
  exact havg

/-- Uniform missing-block randomized lower bound under `uniformEdgesPMF` on `{S \ B i | i : ι}`.
-/
theorem missingBlock_uniform_randomized_lower_bound {V ι R : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] [Fintype R]
    (S : Finset V) (B : ι → Finset V) (hB_ne : ∀ i, (B i).Nonempty)
    (hB_sub : ∀ i, B i ⊆ S) (hB_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (A : RandomizedGroupTest V R) :
    let E : Finset (Finset V) := Finset.univ.image (fun i ↦ S \ B i)
    let hE : E.Nonempty := ⟨S \ B (Classical.arbitrary ι),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    ((Fintype.card ι : ℝ) * A.successProb (uniformEdgesPMF E hE) - 1) / 2 ≤
      A.expectedCost (uniformEdgesPMF E hE) :=
  randomized_linear_lower_bound _ (Fintype.card ι : ℝ)
    (fun T ↦ missingBlock_uniform_adaptive_lower_bound S B hB_ne hB_sub hB_disj T) A

private lemma card_powersetCard_pred {V : Type*} {d : ℕ}
    {S : Finset V} (hS : S.card = d + 1) : (Finset.powersetCard d S).card = d + 1 := by
  rw [Finset.card_powersetCard, hS]
  have hch := Nat.choose_succ_right_eq (d + 1) d
  rw [Nat.choose_self, one_mul, show d + 1 - d = 1 by omega, mul_one] at hch
  exact hch.symm

private lemma powersetCard_pred_eq_image_sdiff {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset V} (hS : S.card = d + 1) :
    Finset.univ.image (fun v : ↥S ↦ S \ ({v.val} : Finset V)) = Finset.powersetCard d S := by
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, Finset.mem_powersetCard]
  constructor
  · rintro ⟨v, hvS, rfl⟩
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvS), Finset.card_singleton,
      hS]
    omega
  · rintro ⟨heS, hecard⟩
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset heS, hS, hecard]; omega)
    have hv_mem := Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)
    refine ⟨v, hv_mem.1, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun ⟨hxS, hxv⟩ ↦ by_contra fun hxe ↦ ?_, fun hxe ↦
      ⟨heS hxe, fun hxv ↦ hv_mem.2 (hxv ▸ hxe)⟩⟩
    have hxs : x ∈ S \ e := Finset.mem_sdiff.mpr ⟨hxS, hxe⟩
    rw [hv_eq, Finset.mem_singleton] at hxs
    exact hxv hxs

/-- **Disjoint-clique union adaptive lower bound**: on the uniform distribution over a union `E` of
`|ι|` pairwise edge-disjoint `(d + 1)`-cliques, every edge has size `d`, `expectedInfections = d`,
`pmfEntropyBase 2 = logb 2 |E|`, and every adaptive decision tree `T` with success probability `p_s`
satisfies `((d + 1) * p_s - 1) / 2 ≤ E[L]`. -/
theorem disjointCliques_uniform_adaptive_lower_bound {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] {d : ℕ}
    (S : ι → Finset V) (hS_card : ∀ i, (S i).card = d + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.powersetCard d (S i)) (Finset.powersetCard d (S j))) :
    let E : Finset (Finset V) := Finset.univ.biUnion (fun i ↦ Finset.powersetCard d (S i))
    ∃ hE : E.Nonempty,
      E.card = Fintype.card ι * (d + 1) ∧
      (∀ e ∈ E, e.card = d) ∧
      expectedInfections (uniformEdgesPMF E hE) = (d : ℝ) ∧
      InformationTheory.pmfEntropyBase 2 (uniformEdgesPMF E hE) = Real.logb 2 (E.card : ℝ) ∧
      ∀ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
        (((d + 1 : ℕ) : ℝ) * hypergraphSuccessProb (uniformEdgesPMF E hE) T - 1) / 2 ≤
          hypergraphExpectedCost (uniformEdgesPMF E hE) T := by
  classical
  intro E
  have hEcard : E.card = Fintype.card ι * (d + 1) := by
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij,
      Finset.sum_congr rfl fun i _ ↦ card_powersetCard_pred (hS_card i),
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hE : E.Nonempty :=
    Finset.card_pos.mp (by rw [hEcard]; exact mul_pos Fintype.card_pos (by omega))
  have he_card : ∀ e ∈ E, e.card = d := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
    exact (Finset.mem_powersetCard.mp hi).2
  have hexp : expectedInfections (uniformEdgesPMF E hE) = (d : ℝ) := by
    rw [expectedInfections_eq_sum_card,
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [he]]
    have hcongr : ∑ e ∈ E, (uniformEdgesPMF E hE e).toReal * (e.card : ℝ) =
        ∑ _e ∈ E, (E.card : ℝ)⁻¹ * (d : ℝ) :=
      Finset.sum_congr rfl fun e he ↦ by simp [he, he_card e he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hpos : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
    field_simp [hpos]
  refine ⟨hE, hEcard, he_card, hexp, pmfEntropyBase_uniformEdgesPMF E hE, fun T ↦ ?_⟩
  have hclique : ∀ i : ι,
      (((d + 1 : ℕ) : ℝ) *
          (∑ e ∈ Finset.powersetCard d (S i),
            if hypergraphEval T e = e then (1 : ℝ) else 0) - ((d + 1 : ℕ) : ℝ)) / 2 ≤
        ∑ e ∈ Finset.powersetCard d (S i), (hypergraphCost T e : ℝ) := fun i ↦ by
    let B : ↥(S i) → Finset V := fun v ↦ {v.val}
    have hB_ne : ∀ v : ↥(S i), (B v).Nonempty := fun v ↦ Finset.singleton_nonempty v.val
    have hB_sub : ∀ v : ↥(S i), B v ⊆ S i := fun v ↦ Finset.singleton_subset_iff.mpr v.property
    have hB_disj : ∀ v₁ v₂ : ↥(S i), v₁ ≠ v₂ → Disjoint (B v₁) (B v₂) := fun v₁ v₂ hne ↦
      Finset.disjoint_singleton.mpr fun h ↦ hne (Subtype.ext h)
    have hinj := sdiff_injective_of_disjoint (S i) B hB_ne hB_sub hB_disj
    have himg : Finset.univ.image (fun v : ↥(S i) ↦ S i \ B v) = Finset.powersetCard d (S i) :=
      powersetCard_pred_eq_image_sdiff (hS_card i)
    have hcard_Si : Fintype.card ↥(S i) = d + 1 := by rw [Fintype.card_coe, hS_card i]
    have hmb := missingBlock_adaptive_lower_bound (S i) B hB_ne hB_sub hB_disj T
    rw [hcard_Si] at hmb
    have hs1 : ∑ v : ↥(S i), (if hypergraphEval T (S i \ B v) = S i \ B v then (1 : ℝ) else 0) =
        ∑ e ∈ Finset.powersetCard d (S i),
          if hypergraphEval T e = e then (1 : ℝ) else 0 := by
      rw [← himg, Finset.sum_image fun _ _ _ _ hij ↦ hinj hij]
    have hs2 : ∑ v : ↥(S i), (hypergraphCost T (S i \ B v) : ℝ) =
        ∑ e ∈ Finset.powersetCard d (S i), (hypergraphCost T e : ℝ) := by
      rw [← himg, Finset.sum_image fun _ _ _ _ hij ↦ hinj hij]
    rwa [hs1, hs2] at hmb
  have hsum :
      ∑ i : ι, ((((d + 1 : ℕ) : ℝ) *
          (∑ e ∈ Finset.powersetCard d (S i),
            if hypergraphEval T e = e then (1 : ℝ) else 0) - ((d + 1 : ℕ) : ℝ)) / 2) ≤
        ∑ i : ι, ∑ e ∈ Finset.powersetCard d (S i), (hypergraphCost T e : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ hclique i
  have hsucc_sum :
      ∑ i : ι, ∑ e ∈ Finset.powersetCard d (S i),
          (if hypergraphEval T e = e then (1 : ℝ) else 0) =
        (E.card : ℝ) * hypergraphSuccessProb (uniformEdgesPMF E hE) T := by
    rw [← Finset.sum_biUnion fun i _ j _ hij ↦ hdisj i j hij]
    change ∑ e ∈ E, (if hypergraphEval T e = e then (1 : ℝ) else 0) = _
    rw [hypergraphSuccessProb_def,
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [he],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hpos : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
    simp only [uniformEdgesPMF_toReal, he, ↓reduceIte]
    split_ifs <;> simp [mul_inv_cancel₀ hpos]
  have hcost_sum :
      ∑ i : ι, ∑ e ∈ Finset.powersetCard d (S i), (hypergraphCost T e : ℝ) =
        (E.card : ℝ) * hypergraphExpectedCost (uniformEdgesPMF E hE) T := by
    rw [← Finset.sum_biUnion fun i _ j _ hij ↦ hdisj i j hij]
    change ∑ e ∈ E, (hypergraphCost T e : ℝ) = _
    rw [hypergraphExpectedCost_def,
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [he],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hpos : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
    simp only [uniformEdgesPMF_toReal, he, ↓reduceIte]
    field_simp [hpos]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsucc_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcost_sum] at hsum
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hdiv := div_le_div_of_nonneg_right hsum hE_pos.le
  have hEcard_real : (E.card : ℝ) = (Fintype.card ι : ℝ) * ((d + 1 : ℕ) : ℝ) := by
    exact_mod_cast hEcard
  refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
  · rw [hEcard_real]
    have hι_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hι_ne, hd1_ne]
  · field_simp [hE_pos.ne']

/-- Randomized counterpart of `disjointCliques_uniform_adaptive_lower_bound`. -/
theorem disjointCliques_uniform_randomized_lower_bound {V ι R : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] [Fintype R] {d : ℕ}
    (S : ι → Finset V) (hS_card : ∀ i, (S i).card = d + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.powersetCard d (S i)) (Finset.powersetCard d (S j))) :
    let E : Finset (Finset V) := Finset.univ.biUnion (fun i ↦ Finset.powersetCard d (S i))
    ∃ hE : E.Nonempty,
      E.card = Fintype.card ι * (d + 1) ∧
      (∀ e ∈ E, e.card = d) ∧
      expectedInfections (uniformEdgesPMF E hE) = (d : ℝ) ∧
      InformationTheory.pmfEntropyBase 2 (uniformEdgesPMF E hE) = Real.logb 2 (E.card : ℝ) ∧
      ∀ A : RandomizedGroupTest V R,
        (((d + 1 : ℕ) : ℝ) * A.successProb (uniformEdgesPMF E hE) - 1) / 2 ≤
          A.expectedCost (uniformEdgesPMF E hE) := by
  intro E
  obtain ⟨hE, hcard, he, hexp, hent, hdet⟩ :=
    disjointCliques_uniform_adaptive_lower_bound S hS_card hdisj
  exact ⟨hE, hcard, he, hexp, hent, fun A ↦
    randomized_linear_lower_bound _ ((d + 1 : ℕ) : ℝ) hdet A⟩

/-- Quadratic success-probability form of `disjointCliques_uniform_adaptive_lower_bound`:
`((d + 1) * p_s^2 - p_s) / 2 ≤ E[L]`, which is non-negative for `p_s ≥ 1 / (d + 1)` and follows
directly from the stronger linear bound together with `0 ≤ E[L]`. -/
theorem disjointCliques_uniform_adaptive_sq_lower_bound {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] {d : ℕ}
    (S : ι → Finset V) (hS_card : ∀ i, (S i).card = d + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.powersetCard d (S i)) (Finset.powersetCard d (S j))) :
    let E : Finset (Finset V) := Finset.univ.biUnion (fun i ↦ Finset.powersetCard d (S i))
    ∃ hE : E.Nonempty, ∀ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
      let p_s := hypergraphSuccessProb (uniformEdgesPMF E hE) T
      (((d + 1 : ℕ) : ℝ) * p_s ^ 2 - p_s) / 2 ≤
        hypergraphExpectedCost (uniformEdgesPMF E hE) T := by
  intro E
  obtain ⟨hE, _, _, _, _, hdet⟩ :=
    disjointCliques_uniform_adaptive_lower_bound S hS_card hdisj
  refine ⟨hE, fun T ↦ ?_⟩
  let p_s := hypergraphSuccessProb (uniformEdgesPMF E hE) T
  have hp0 : 0 ≤ p_s := hypergraphSuccessProb_nonneg _ T
  have hp1 : p_s ≤ 1 := hypergraphSuccessProb_le_one _ T
  have hlin := hdet T
  by_cases hth : 1 ≤ ((d + 1 : ℕ) : ℝ) * p_s
  · have hdiff : 0 ≤ (1 - p_s) * (((d + 1 : ℕ) : ℝ) * p_s - 1) :=
      mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hth)
    have hsq : (((d + 1 : ℕ) : ℝ) * p_s ^ 2 - p_s) / 2 ≤
        (((d + 1 : ℕ) : ℝ) * p_s - 1) / 2 := by linarith
    exact hsq.trans hlin
  · have hle0 : (((d + 1 : ℕ) : ℝ) * p_s ^ 2 - p_s) / 2 ≤ 0 := by
      have h1 : ((d + 1 : ℕ) : ℝ) * p_s < 1 := lt_of_not_ge hth
      nlinarith
    exact hle0.trans (hypergraphExpectedCost_nonneg _ T)

/-- **Dense double-counting / pigeonhole lemma**. -/
theorem exists_dense_clique_subset {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {r : ℝ} (hd : d < Fintype.card V) (E : Finset (Finset V))
    (hE : E ⊆ Finset.powersetCard d Finset.univ)
    (hcard : r * (Nat.choose (Fintype.card V) d : ℝ) ≤ (E.card : ℝ)) :
    ∃ S : Finset V, S.card = d + 1 ∧ r * ((d + 1 : ℕ) : ℝ) ≤ ((subsetEdgeSet E S).card : ℝ) := by
  let P := Finset.powersetCard (d + 1) (Finset.univ : Finset V)
  have hP_ne : P.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; omega)
  have hdouble : ∑ S ∈ P, (subsetEdgeSet E S).card = E.card * (Fintype.card V - d) := by
    rw [Finset.sum_congr rfl fun S _ ↦ by rw [subsetEdgeSet_def, Finset.card_filter],
      Finset.sum_comm]
    have hinner : ∀ e ∈ E, (∑ S ∈ P, if e ⊆ S then 1 else 0) = Fintype.card V - d := by
      intro e he
      have he_card : e.card = d := (Finset.mem_powersetCard.mp (hE he)).2
      rw [← Finset.sum_filter]
      have hcard_eq : (Finset.univ \ e).card = (P.filter (e ⊆ ·)).card := by
        refine Finset.card_bij (fun v _ ↦ insert v e) ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, he_card]⟩,
            Finset.subset_insert v e⟩
        · intro v₁ hv₁ v₂ _ heq
          rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self v₁ e) with rfl | h
          · rfl
          · exact absurd h (Finset.mem_sdiff.mp hv₁).2
        · intro S hS
          obtain ⟨hS1, heS⟩ := Finset.mem_filter.mp hS
          have hS_card : S.card = d + 1 := (Finset.mem_powersetCard.mp hS1).2
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp
            (by rw [Finset.card_sdiff_of_subset heS, hS_card, he_card]; omega)
          have hv_sdiff := Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)
          refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_sdiff.2⟩,
            Finset.Subset.antisymm (Finset.insert_subset hv_sdiff.1 heS) fun x hx ↦ ?_⟩
          by_cases hxe : x ∈ e
          · exact Finset.mem_insert_of_mem hxe
          · have hxs : x ∈ S \ e := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
            rw [hv_eq, Finset.mem_singleton] at hxs
            exact hxs ▸ Finset.mem_insert_self v e
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← hcard_eq,
        Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, he_card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hdouble_real : ∑ S ∈ P, ((subsetEdgeSet E S).card : ℝ) =
      (E.card : ℝ) * ((Fintype.card V - d : ℕ) : ℝ) := by exact_mod_cast hdouble
  have hchoose : (Nat.choose (Fintype.card V) (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) =
      (Nat.choose (Fintype.card V) d : ℝ) * ((Fintype.card V - d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (Fintype.card V) d
  have hsum_le : ∑ _S ∈ P, r * ((d + 1 : ℕ) : ℝ) ≤ ∑ S ∈ P, ((subsetEdgeSet E S).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, hdouble_real]
    calc
      (Nat.choose (Fintype.card V) (d + 1) : ℝ) * (r * ((d + 1 : ℕ) : ℝ))
          = r * ((Nat.choose (Fintype.card V) (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ)) := by ring
      _ = (r * (Nat.choose (Fintype.card V) d : ℝ)) * ((Fintype.card V - d : ℕ) : ℝ) := by
          rw [hchoose]; ring
      _ ≤ (E.card : ℝ) * ((Fintype.card V - d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
  by_contra hnone
  push Not at hnone
  linarith [Finset.sum_lt_sum_of_nonempty hP_ne
    (fun S hS ↦ hnone S (Finset.mem_powersetCard.mp hS).2)]

private lemma subsetEdgeSet_eq_image_erase {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (E : Finset (Finset V)) (hE : E ⊆ Finset.powersetCard d Finset.univ)
    {S : Finset V} (hS : S.card = d + 1) :
    Finset.univ.image (fun i : {v : V // v ∈ S ∧ S.erase v ∈ E} ↦ S \ ({i.val} : Finset V)) =
      subsetEdgeSet E S := by
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, mem_subsetEdgeSet]
  constructor
  · rintro ⟨v, ⟨_, hvE⟩, rfl⟩
    rw [← Finset.erase_eq]
    exact ⟨hvE, Finset.erase_subset v S⟩
  · rintro ⟨heE, heS⟩
    have he_card : e.card = d := (Finset.mem_powersetCard.mp (hE heE)).2
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset heS, hS, he_card]; omega)
    have hv_mem := Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)
    have h_erase : S \ ({v} : Finset V) = e := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun ⟨hxS, hxv⟩ ↦ by_contra fun hxe ↦ ?_, fun hxe ↦
        ⟨heS hxe, fun hxv ↦ hv_mem.2 (hxv ▸ hxe)⟩⟩
      have hxs : x ∈ S \ e := Finset.mem_sdiff.mpr ⟨hxS, hxe⟩
      rw [hv_eq, Finset.mem_singleton] at hxs
      exact hxv hxs
    refine ⟨v, ⟨hv_mem.1, ?_⟩, h_erase⟩
    rwa [Finset.erase_eq, h_erase]

/-- Lower bound on `uniformEdgesPMF (subsetEdgeSet E S)` obtained from a dense `(d+1)`-clique `S`.
-/
theorem dense_clique_uniform_adaptive_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {r : ℝ} (hr : 0 < r) (E : Finset (Finset V))
    (hE : E ⊆ Finset.powersetCard d Finset.univ)
    {S : Finset V} (hS : S.card = d + 1)
    (hES : r * ((d + 1 : ℕ) : ℝ) ≤ ((subsetEdgeSet E S).card : ℝ)) :
    ∃ hES_ne : (subsetEdgeSet E S).Nonempty,
      let 𝒟 := uniformEdgesPMF (subsetEdgeSet E S) hES_ne
      InformationTheory.pmfEntropyBase 2 𝒟 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) ∧
        ∀ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
          (r * ((d + 1 : ℕ) : ℝ) * hypergraphSuccessProb 𝒟 T - 1) / 2 ≤
            hypergraphExpectedCost 𝒟 T := by
  have hpos_real : (0 : ℝ) < ((subsetEdgeSet E S).card : ℝ) := lt_of_lt_of_le (by positivity) hES
  have hES_ne : (subsetEdgeSet E S).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos_real)
  refine ⟨hES_ne, ?_, ?_⟩
  · rw [pmfEntropyBase_uniformEdgesPMF]
    have hcard_le : (subsetEdgeSet E S).card ≤ d + 1 := by
      rw [← subsetEdgeSet_eq_image_erase E hE hS]
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ]
      let g : {v : V // v ∈ S ∧ S.erase v ∈ E} → ↥S := fun i ↦ ⟨i.val, i.property.1⟩
      have hg : Function.Injective g := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        have hv : _ = _ := congrArg Subtype.val h
        exact Subtype.ext hv
      exact (Fintype.card_le_of_injective g hg).trans_eq (by rw [Fintype.card_coe, hS])
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hES_ne.card_pos)
      (by exact_mod_cast hcard_le)
  · intro T
    let ι := {v : V // v ∈ S ∧ S.erase v ∈ E}
    let B : ι → Finset V := fun i ↦ {i.val}
    have hB_ne : ∀ i : ι, (B i).Nonempty := fun i ↦ Finset.singleton_nonempty i.val
    have hB_sub : ∀ i : ι, B i ⊆ S := fun i ↦ Finset.singleton_subset_iff.mpr i.property.1
    have hB_disj : ∀ i j : ι, i ≠ j → Disjoint (B i) (B j) := fun i j hij ↦
      Finset.disjoint_singleton.mpr fun h ↦ hij (Subtype.ext h)
    have hinj := sdiff_injective_of_disjoint S B hB_ne hB_sub hB_disj
    have himg : Finset.univ.image (fun i : ι ↦ S \ B i) = subsetEdgeSet E S :=
      subsetEdgeSet_eq_image_erase E hE hS
    have hι_card : Fintype.card ι = (subsetEdgeSet E S).card := by
      rw [← himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
    have hι_ne : Nonempty ι := Fintype.card_pos_iff.mp (hι_card ▸ hES_ne.card_pos)
    have hmb := missingBlock_uniform_adaptive_lower_bound S B hB_ne hB_sub hB_disj T
    dsimp only at hmb
    have hcongr_dist : uniformEdgesPMF (Finset.univ.image (fun i : ι ↦ S \ B i))
        ⟨S \ B (Classical.arbitrary ι), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ =
        uniformEdgesPMF (subsetEdgeSet E S) hES_ne := by
      ext e; simp only [uniformEdgesPMF_apply, himg]
    rw [hcongr_dist, hι_card] at hmb
    have hmul := mul_le_mul_of_nonneg_right hES
      (hypergraphSuccessProb_nonneg (uniformEdgesPMF (subsetEdgeSet E S) hES_ne) T)
    linarith

/-- Randomized counterpart of `dense_clique_uniform_adaptive_lower_bound`. -/
theorem dense_clique_uniform_randomized_lower_bound {V R : Type*}
    [Fintype V] [DecidableEq V] [Fintype R]
    {d : ℕ} {r : ℝ} (hr : 0 < r) (E : Finset (Finset V))
    (hE : E ⊆ Finset.powersetCard d Finset.univ)
    {S : Finset V} (hS : S.card = d + 1)
    (hES : r * ((d + 1 : ℕ) : ℝ) ≤ ((subsetEdgeSet E S).card : ℝ)) :
    ∃ hES_ne : (subsetEdgeSet E S).Nonempty,
      let 𝒟 := uniformEdgesPMF (subsetEdgeSet E S) hES_ne
      InformationTheory.pmfEntropyBase 2 𝒟 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) ∧
        ∀ A : RandomizedGroupTest V R,
          (r * ((d + 1 : ℕ) : ℝ) * A.successProb 𝒟 - 1) / 2 ≤ A.expectedCost 𝒟 := by
  obtain ⟨hES_ne, hent, hdet⟩ := dense_clique_uniform_adaptive_lower_bound hr E hE hS hES
  exact ⟨hES_ne, hent, fun A ↦ randomized_linear_lower_bound _ (r * ((d + 1 : ℕ) : ℝ)) hdet A⟩

/-- Combined dense double-counting and adaptive lower bound. -/
theorem exists_dense_clique_adaptive_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {r : ℝ} (hd : d < Fintype.card V) (hr : 0 < r) (E : Finset (Finset V))
    (hE : E ⊆ Finset.powersetCard d Finset.univ)
    (hcard : r * (Nat.choose (Fintype.card V) d : ℝ) ≤ (E.card : ℝ)) :
    ∃ (S : Finset V) (hES_ne : (subsetEdgeSet E S).Nonempty),
      S.card = d + 1 ∧
      let 𝒟 := uniformEdgesPMF (subsetEdgeSet E S) hES_ne
      InformationTheory.pmfEntropyBase 2 𝒟 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) ∧
        ∀ T : QueryComplexity.DTree (Finset V) Bool (Finset V),
          (r * ((d + 1 : ℕ) : ℝ) * hypergraphSuccessProb 𝒟 T - 1) / 2 ≤
            hypergraphExpectedCost 𝒟 T := by
  obtain ⟨S, hS, hES⟩ := exists_dense_clique_subset hd E hE hcard
  obtain ⟨hES_ne, hent, hdet⟩ := dense_clique_uniform_adaptive_lower_bound hr E hE hS hES
  exact ⟨S, hES_ne, hS, hent, hdet⟩

end UniformAndDense

/-! ### Downward-closed zero-error lower bounds -/

section DownwardClosed

/-- Every vertex `v ∈ e` at which `T` separates `e.erase v` from `e` requires a distinct test on
`e`'s root-to-leaf path, bounding the cardinality of such vertices by `hypergraphCost T e`. -/
theorem card_filter_eval_erase_ne_le_hypergraphCost {V : Type*} [DecidableEq V]
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    (e.filter (fun v ↦ hypergraphEval T (e.erase v) ≠ hypergraphEval T e)).card ≤
      hypergraphCost T e := by
  induction T with
  | leaf _ => simp
  | node Q k ih =>
      cases hb : groupOracle (edgeIndicator e) Q
      · have hdisj : Disjoint e Q := (groupOracle_edgeIndicator_eq_false_iff e Q).mp hb
        have hsub : e.filter (fun v ↦ hypergraphEval (.node Q k) (e.erase v) ≠
              hypergraphEval (.node Q k) e) =
            e.filter (fun v ↦ hypergraphEval (k false) (e.erase v) ≠
              hypergraphEval (k false) e) := by
          ext v; simp only [Finset.mem_filter]
          have hd : ∀ _ : v ∈ e, groupOracle (edgeIndicator (e.erase v)) Q = false := fun _ ↦
            (groupOracle_edgeIndicator_eq_false_iff _ Q).mpr
              (hdisj.mono_left (Finset.erase_subset v e))
          exact ⟨fun ⟨hv, hne⟩ ↦ ⟨hv, by simpa [hypergraphEval_node, hb, hd hv] using hne⟩,
            fun ⟨hv, hne⟩ ↦ ⟨hv, by simpa [hypergraphEval_node, hb, hd hv] using hne⟩⟩
        rw [hsub, hypergraphCost_node, hb]; exact (ih false).trans (Nat.le_add_left _ 1)
      · let F := e.filter (fun v ↦ groupOracle (edgeIndicator (e.erase v)) Q = false)
        have hF_le : F.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
          by_contra hne
          have h1 := (groupOracle_edgeIndicator_eq_false_iff _ Q).mp (Finset.mem_filter.mp hv₁).2
          have h2 := (groupOracle_edgeIndicator_eq_false_iff _ Q).mp (Finset.mem_filter.mp hv₂).2
          obtain ⟨x, hx⟩ := (groupOracle_edgeIndicator_eq_true_iff e Q).mp hb
          rcases Finset.mem_inter.mp hx with ⟨hxe, hxQ⟩
          by_cases hxv1 : x = v₁
          · exact Finset.disjoint_left.mp h2
              (Finset.mem_erase.mpr ⟨fun h ↦ hne (hxv1.symm.trans h), hxe⟩) hxQ
          · exact Finset.disjoint_left.mp h1 (Finset.mem_erase.mpr ⟨hxv1, hxe⟩) hxQ
        rcases Nat.lt_or_ge F.card 1 with h0 | h1
        · have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
          have hsub : e.filter (fun v ↦ hypergraphEval (.node Q k) (e.erase v) ≠
                hypergraphEval (.node Q k) e) =
              e.filter (fun v ↦ hypergraphEval (k true) (e.erase v) ≠
                hypergraphEval (k true) e) := by
            ext v; simp only [Finset.mem_filter]
            have hor : ∀ hv : v ∈ e, groupOracle (edgeIndicator (e.erase v)) Q = true := fun hv ↦ by
              have hnotF : v ∉ F := by rw [hF0]; exact Finset.notMem_empty v
              simp only [F, Finset.mem_filter, hv, true_and] at hnotF
              exact Bool.eq_true_of_not_eq_false hnotF
            exact ⟨fun ⟨hv, hne⟩ ↦ ⟨hv, by simpa [hypergraphEval_node, hb, hor hv] using hne⟩,
              fun ⟨hv, hne⟩ ↦ ⟨hv, by simpa [hypergraphEval_node, hb, hor hv] using hne⟩⟩
          rw [hsub, hypergraphCost_node, hb]; exact (ih true).trans (Nat.le_add_left _ 1)
        · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (le_antisymm hF_le h1)
          have hsub : e.filter (fun v ↦ hypergraphEval (.node Q k) (e.erase v) ≠
                hypergraphEval (.node Q k) e) ⊆
              insert v₀ (e.filter (fun v ↦ hypergraphEval (k true) (e.erase v) ≠
                hypergraphEval (k true) e)) := by
            intro v hv; rw [Finset.mem_filter] at hv
            by_cases hvv₀ : v = v₀
            · subst hvv₀; exact Finset.mem_insert_self _ _
            · have hnotF : v ∉ F := by rw [hv₀]; simp [hvv₀]
              have hor : groupOracle (edgeIndicator (e.erase v)) Q = true := by
                simp only [F, Finset.mem_filter, hv.1, true_and] at hnotF
                exact Bool.eq_true_of_not_eq_false hnotF
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨hv.1, by simpa [hypergraphEval_node, hb, hor] using hv.2⟩)
          rw [hypergraphCost_node, hb, add_comm 1]
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih true) 1))

/-- **Pointwise downward-closed zero-error lower bound**. -/
theorem card_le_hypergraphCost_of_downward_closed {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : PMF (Finset V)) (hdown : ∀ e ∈ 𝒟.support, ∀ v ∈ e, e.erase v ∈ 𝒟.support)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V))
    (h0 : hypergraphErrorProb 𝒟 T = 0) {e : Finset V} (he : e ∈ 𝒟.support) :
    e.card ≤ hypergraphCost T e := by
  have heval := (hypergraphErrorProb_eq_zero_iff 𝒟 T).mp h0
  have he_eq : hypergraphEval T e = e := heval e ((𝒟.mem_support_iff e).mp he)
  have hfilt : e.filter (fun v ↦ hypergraphEval T (e.erase v) ≠ hypergraphEval T e) = e := by
    ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hve
    have hv_eq := heval (e.erase v) ((𝒟.mem_support_iff _).mp (hdown e he v hve))
    rw [hv_eq, he_eq]
    exact fun h ↦ (Finset.mem_erase.mp (h.symm ▸ hve)).1 rfl
  calc e.card = (e.filter (fun v ↦ hypergraphEval T (e.erase v) ≠ hypergraphEval T e)).card :=
        congrArg Finset.card hfilt.symm
    _ ≤ hypergraphCost T e := card_filter_eval_erase_ne_le_hypergraphCost T e

/-- **Expected downward-closed zero-error lower bound (deterministic adaptive)**. -/
theorem expectedInfections_le_hypergraphExpectedCost_of_downward_closed
    {V : Type*} [Fintype V] [DecidableEq V] (𝒟 : PMF (Finset V))
    (hdown : ∀ e ∈ 𝒟.support, ∀ v ∈ e, e.erase v ∈ 𝒟.support)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (h0 : hypergraphErrorProb 𝒟 T = 0) :
    expectedInfections 𝒟 ≤ hypergraphExpectedCost 𝒟 T := by
  rw [expectedInfections_eq_sum_card, hypergraphExpectedCost_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : 𝒟 e = 0
  · simp [he]
  · have hcard := card_le_hypergraphCost_of_downward_closed 𝒟 hdown T h0
      ((𝒟.mem_support_iff e).mpr he)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) ENNReal.toReal_nonneg

/-- **Expected downward-closed zero-error lower bound (randomized adaptive)**. -/
theorem expectedInfections_le_randomized_expectedCost_of_downward_closed
    {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] (𝒟 : PMF (Finset V))
    (hdown : ∀ e ∈ 𝒟.support, ∀ v ∈ e, e.erase v ∈ 𝒟.support)
    (A : RandomizedGroupTest V R) (h0 : A.errorProb 𝒟 = 0) :
    expectedInfections 𝒟 ≤ A.expectedCost 𝒟 := by
  rw [RandomizedGroupTest.errorProb_def] at h0
  have hterm0 : ∀ r ∈ (Finset.univ : Finset R),
      (A.dist r).toReal * hypergraphErrorProb 𝒟 (A.tree r) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hypergraphErrorProb_nonneg 𝒟 (A.tree r))).mp h0
  rw [RandomizedGroupTest.expectedCost_def]
  calc expectedInfections 𝒟
      = ∑ r : R, (A.dist r).toReal * expectedInfections 𝒟 := by
        rw [← Finset.sum_mul, A.dist.sum_toReal_eq_one, one_mul]
    _ ≤ ∑ r : R, (A.dist r).toReal * hypergraphExpectedCost 𝒟 (A.tree r) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases hr : (A.dist r).toReal = 0
        · simp [hr]
        · exact mul_le_mul_of_nonneg_left
            (expectedInfections_le_hypergraphExpectedCost_of_downward_closed 𝒟 hdown (A.tree r)
              ((mul_eq_zero.mp (hterm0 r (Finset.mem_univ r))).resolve_left hr))
            ENNReal.toReal_nonneg

/-- Full-support specialization of
`expectedInfections_le_hypergraphExpectedCost_of_downward_closed`. -/
theorem expectedInfections_le_hypergraphExpectedCost_of_full_support
    {V : Type*} [Fintype V] [DecidableEq V] (𝒟 : PMF (Finset V))
    (hfull : ∀ e : Finset V, 𝒟 e ≠ 0)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (h0 : hypergraphErrorProb 𝒟 T = 0) :
    expectedInfections 𝒟 ≤ hypergraphExpectedCost 𝒟 T :=
  expectedInfections_le_hypergraphExpectedCost_of_downward_closed 𝒟
    (fun _ _ _ _ ↦ (𝒟.mem_support_iff _).mpr (hfull _)) T h0

/-- Full-support specialization of
`expectedInfections_le_randomized_expectedCost_of_downward_closed`. -/
theorem expectedInfections_le_randomized_expectedCost_of_full_support
    {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] (𝒟 : PMF (Finset V))
    (hfull : ∀ e : Finset V, 𝒟 e ≠ 0)
    (A : RandomizedGroupTest V R) (h0 : A.errorProb 𝒟 = 0) :
    expectedInfections 𝒟 ≤ A.expectedCost 𝒟 :=
  expectedInfections_le_randomized_expectedCost_of_downward_closed 𝒟
    (fun _ _ _ _ ↦ (𝒟.mem_support_iff _).mpr (hfull _)) A h0

end DownwardClosed

/-! ### Nested prefix binary-search upper bound -/

section NestedPrefix

/-- The `i`-th nested prefix edge `{v : Fin n | v.val ≤ i.val}`. -/
def nestedPrefixEdge (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n ↦ v.val ≤ i.val)

/-- Definitional unfolding of `nestedPrefixEdge`. -/
lemma nestedPrefixEdge_def (n : ℕ) (i : Fin n) :
    nestedPrefixEdge n i = Finset.univ.filter (fun v : Fin n ↦ v.val ≤ i.val) := by
  rfl

@[simp] lemma mem_nestedPrefixEdge {n : ℕ} (i v : Fin n) :
    v ∈ nestedPrefixEdge n i ↔ v.val ≤ i.val := by
  simp [nestedPrefixEdge_def]

@[simp] lemma card_nestedPrefixEdge {n : ℕ} (i : Fin n) :
    (nestedPrefixEdge n i).card = i.val + 1 := by
  have hbij : (nestedPrefixEdge n i).card = (Finset.range (i.val + 1)).card := by
    refine Finset.card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_nestedPrefixEdge i v).mp hv))
    · intro _ _ _ _ h
      exact Fin.ext h
    · intro k hk
      have hk_lt : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) i.isLt
      exact ⟨⟨k, hk_lt⟩, (mem_nestedPrefixEdge i ⟨k, hk_lt⟩).mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩
  rw [hbij, Finset.card_range]

private lemma nestedPrefixEdge_injective (n : ℕ) :
    Function.Injective (nestedPrefixEdge n) := by
  intro i j hij
  have hi : i ∈ nestedPrefixEdge n j := hij ▸ (mem_nestedPrefixEdge i i).mpr le_rfl
  have hj : j ∈ nestedPrefixEdge n i := hij.symm ▸ (mem_nestedPrefixEdge j j).mpr le_rfl
  exact Fin.ext (le_antisymm ((mem_nestedPrefixEdge j i).mp hi) ((mem_nestedPrefixEdge i j).mp hj))

/-- Nested prefix hyperedge family `{nestedPrefixEdge n i | i : Fin n}`. -/
def nestedPrefixEdges (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image (nestedPrefixEdge n)

/-- Definitional unfolding of `nestedPrefixEdges`. -/
lemma nestedPrefixEdges_def (n : ℕ) :
    nestedPrefixEdges n = Finset.univ.image (nestedPrefixEdge n) := by
  rfl

lemma nestedPrefixEdges_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (nestedPrefixEdges n).Nonempty :=
  ⟨nestedPrefixEdge n ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

@[simp] lemma card_nestedPrefixEdges (n : ℕ) :
    (nestedPrefixEdges n).card = n := by
  rw [nestedPrefixEdges_def,
    Finset.card_image_of_injective Finset.univ (nestedPrefixEdge_injective n),
    Finset.card_univ, Fintype.card_fin]

/-- Expected number of infected vertices under the uniform nested-prefix distribution is
`(n + 1) / 2`. -/
@[simp] theorem expectedInfections_nestedPrefixEdges {n : ℕ} (hn : 1 ≤ n) :
    expectedInfections (uniformEdgesPMF (nestedPrefixEdges n) (nestedPrefixEdges_nonempty hn)) =
      ((n : ℝ) + 1) / 2 := by
  have hE := nestedPrefixEdges_nonempty hn
  rw [expectedInfections_eq_sum_card,
    ← Finset.sum_subset (Finset.subset_univ (nestedPrefixEdges n)) fun e _ he ↦ by
      rw [uniformEdgesPMF_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h he, zero_mul]]
  have himg :
      ∑ e ∈ nestedPrefixEdges n,
          (uniformEdgesPMF (nestedPrefixEdges n) hE e).toReal * (e.card : ℝ) =
        ∑ i : Fin n,
          (uniformEdgesPMF (nestedPrefixEdges n) hE (nestedPrefixEdge n i)).toReal *
            ((nestedPrefixEdge n i).card : ℝ) := by
    conv_lhs => arg 1; rw [nestedPrefixEdges_def]
    exact Finset.sum_image fun _ _ _ _ h ↦ nestedPrefixEdge_injective n h
  rw [himg]
  have hterm : ∀ i : Fin n,
      (uniformEdgesPMF (nestedPrefixEdges n) hE (nestedPrefixEdge n i)).toReal *
          ((nestedPrefixEdge n i).card : ℝ) =
        ((i.val : ℝ) + 1) / (n : ℝ) := fun i ↦ by
    have hiE : nestedPrefixEdge n i ∈ nestedPrefixEdges n :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [uniformEdgesPMF_toReal, hiE, ↓reduceIte, card_nestedPrefixEdges,
      card_nestedPrefixEdge, Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
  have hsum_nat : 2 * (∑ i : Fin n, (i.val + 1)) = n * (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1)]
    clear hn hE himg hterm
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hsum_real : ∑ i : Fin n, ((i.val : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have hcast : ((2 * (∑ i : Fin n, (i.val + 1)) : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    push_cast at hcast
    linarith
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum_real]
  field_simp [hn_pos]

/-- Base-2 Shannon entropy of the uniform nested-prefix distribution is `logb 2 n`. -/
theorem pmfEntropyBase_nestedPrefixEdges {n : ℕ} (hn : 1 ≤ n) :
    InformationTheory.pmfEntropyBase 2
        (uniformEdgesPMF (nestedPrefixEdges n) (nestedPrefixEdges_nonempty hn)) =
      Real.logb 2 (n : ℝ) := by
  rw [pmfEntropyBase_uniformEdgesPMF, card_nestedPrefixEdges]

/-- Recursive binary-search decision tree on index interval `[lo, lo + width]` inside `Fin n`. -/
def binarySearchPrefixTreeAux (n : ℕ) :
    (lo width : ℕ) → lo + width < n →
      QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))
  | lo, 0, _ => .leaf (nestedPrefixEdge n ⟨lo, by omega⟩)
  | lo, w + 1, _ =>
      let mid := lo + w / 2 + 1
      .node {⟨mid, by omega⟩} fun b ↦
        if b then
          binarySearchPrefixTreeAux n mid (w - w / 2) (by omega)
        else
          binarySearchPrefixTreeAux n lo (w / 2) (by omega)
termination_by _ width _ => width

/-- Definitional unfolding of `binarySearchPrefixTreeAux` at `width = 0`. -/
@[simp] lemma binarySearchPrefixTreeAux_zero (n lo : ℕ) (h : lo + 0 < n) :
    binarySearchPrefixTreeAux n lo 0 h = .leaf (nestedPrefixEdge n ⟨lo, by omega⟩) := by
  rw [binarySearchPrefixTreeAux]

/-- Definitional unfolding of `binarySearchPrefixTreeAux` at `width = w + 1`. -/
lemma binarySearchPrefixTreeAux_succ (n lo w : ℕ) (h : lo + (w + 1) < n) :
    binarySearchPrefixTreeAux n lo (w + 1) h =
      .node {⟨lo + w / 2 + 1, by omega⟩} fun b ↦
        if b then
          binarySearchPrefixTreeAux n (lo + w / 2 + 1) (w - w / 2) (by omega)
        else
          binarySearchPrefixTreeAux n lo (w / 2) (by omega) := by
  rw [binarySearchPrefixTreeAux]

/-- Adaptive binary-search decision tree identifying every nested prefix `nestedPrefixEdge n i`
with zero error in at most `Nat.clog 2 n` tests. -/
def binarySearchPrefixTree (n : ℕ) (hn : 1 ≤ n) :
    QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n)) :=
  binarySearchPrefixTreeAux n 0 (n - 1) (by omega)

/-- Definitional unfolding of `binarySearchPrefixTree`. -/
lemma binarySearchPrefixTree_def (n : ℕ) (hn : 1 ≤ n) :
    binarySearchPrefixTree n hn = binarySearchPrefixTreeAux n 0 (n - 1) (by omega) := by
  rfl

private lemma groupOracle_nestedPrefix_singleton {n : ℕ} (i v : Fin n) :
    groupOracle (edgeIndicator (nestedPrefixEdge n i)) {v} = decide (v.val ≤ i.val) := by
  by_cases h : v.val ≤ i.val
  · rw [(groupOracle_edgeIndicator_eq_true_iff _ _).mpr
      ⟨v, Finset.mem_inter.mpr ⟨(mem_nestedPrefixEdge i v).mpr h, Finset.mem_singleton_self v⟩⟩]
    simp [h]
  · rw [(groupOracle_edgeIndicator_eq_false_iff _ _).mpr
      (Finset.disjoint_singleton_right.mpr fun hv ↦ h ((mem_nestedPrefixEdge i v).mp hv))]
    simp [h]

private lemma hypergraphEval_binarySearchPrefixTreeAux (n : ℕ) :
    ∀ (width lo : ℕ) (h : lo + width < n) (i : Fin n),
      lo ≤ i.val → i.val ≤ lo + width →
        hypergraphEval (binarySearchPrefixTreeAux n lo width h) (nestedPrefixEdge n i) =
          nestedPrefixEdge n i
  | 0, lo, h, i, hlo, hhi => by
      rw [binarySearchPrefixTreeAux]
      have hieq : ⟨lo, by omega⟩ = i := Fin.ext (by dsimp; omega)
      simp [hieq]
  | w + 1, lo, h, i, hlo, hhi => by
      rw [binarySearchPrefixTreeAux, hypergraphEval_node]
      let mid := lo + w / 2 + 1
      have hmid : mid < n := by omega
      rw [groupOracle_nestedPrefix_singleton i ⟨mid, hmid⟩]
      by_cases hcmp : mid ≤ i.val
      · simp only [hcmp, decide_true, ↓reduceIte]
        exact hypergraphEval_binarySearchPrefixTreeAux n (w -
          w / 2) mid (by omega) i hcmp (by omega)
      · simp only [hcmp, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hypergraphEval_binarySearchPrefixTreeAux n (w / 2) lo (by omega) i hlo (by omega)

/-- `binarySearchPrefixTree n hn` recovers every `nestedPrefixEdge n i` exactly. -/
theorem hypergraphEval_binarySearchPrefixTree {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    hypergraphEval (binarySearchPrefixTree n hn) (nestedPrefixEdge n i) =
      nestedPrefixEdge n i :=
  hypergraphEval_binarySearchPrefixTreeAux n (n - 1) 0 (by omega) i (Nat.zero_le _) (by omega)

/-- `binarySearchPrefixTree n hn` has zero error probability on the uniform nested-prefix prior. -/
theorem hypergraphErrorProb_binarySearchPrefixTree {n : ℕ} (hn : 1 ≤ n) :
    hypergraphErrorProb
        (uniformEdgesPMF (nestedPrefixEdges n) (nestedPrefixEdges_nonempty hn))
        (binarySearchPrefixTree n hn) = 0 := by
  rw [hypergraphErrorProb_eq_zero_iff]
  intro e he
  have he_mem : e ∈ nestedPrefixEdges n := by
    by_contra hnot
    exact he (by simp [hnot])
  rcases Finset.mem_image.mp he_mem with ⟨i, _, rfl⟩
  exact hypergraphEval_binarySearchPrefixTree hn i

private lemma hypergraphCost_binarySearchPrefixTreeAux_le (n : ℕ) :
    ∀ (width lo : ℕ) (h : lo + width < n) (e : Finset (Fin n)),
      hypergraphCost (binarySearchPrefixTreeAux n lo width h) e ≤ Nat.clog 2 (width + 1)
  | 0, lo, h, e => by
      simp
  | w + 1, lo, h, e => by
      rw [binarySearchPrefixTreeAux, hypergraphCost_node]
      set k := Nat.clog 2 (w + 2)
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp hk'.le
        simp at hle
      have hpow : w + 2 ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp le_rfl
      have hpow_half : (w + 3) / 2 ≤ 2 ^ (k - 1) := by
        have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        omega
      have hsub_cost : ∀ b : Bool,
          hypergraphCost (if b then binarySearchPrefixTreeAux n (lo + w / 2 + 1) (w - w / 2)
            (by omega) else binarySearchPrefixTreeAux n lo (w / 2) (by omega)) e ≤ k - 1 := by
        intro b
        cases b
        · have ih := hypergraphCost_binarySearchPrefixTreeAux_le n (w / 2) lo (by omega) e
          have hclog : Nat.clog 2 (w / 2 + 1) ≤ k - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by omega)
          exact ih.trans hclog
        · have ih := hypergraphCost_binarySearchPrefixTreeAux_le n (w - w / 2) (lo + w / 2 + 1)
            (by omega) e
          have hclog : Nat.clog 2 (w - w / 2 + 1) ≤ k - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by omega)
          exact ih.trans hclog
      have hbr := hsub_cost (groupOracle (edgeIndicator e) {⟨lo + w / 2 + 1, by omega⟩})
      omega

/-- Pointwise worst-case test cost of `binarySearchPrefixTree n hn` is at most `Nat.clog 2 n`. -/
theorem hypergraphCost_binarySearchPrefixTree_le {n : ℕ} (hn : 1 ≤ n) (e : Finset (Fin n)) :
    hypergraphCost (binarySearchPrefixTree n hn) e ≤ Nat.clog 2 n := by
  have h := hypergraphCost_binarySearchPrefixTreeAux_le n (n - 1) 0 (by omega) e
  rwa [show n - 1 + 1 = n by omega] at h

/-- Expected test cost of `binarySearchPrefixTree n hn` under the uniform nested-prefix prior is at
most `Nat.clog 2 n`. -/
theorem hypergraphExpectedCost_binarySearchPrefixTree_le {n : ℕ} (hn : 1 ≤ n) :
    hypergraphExpectedCost
        (uniformEdgesPMF (nestedPrefixEdges n) (nestedPrefixEdges_nonempty hn))
        (binarySearchPrefixTree n hn) ≤
      (Nat.clog 2 n : ℝ) := by
  let 𝒟 := uniformEdgesPMF (nestedPrefixEdges n) (nestedPrefixEdges_nonempty hn)
  rw [hypergraphExpectedCost_def]
  calc ∑ e : Finset (Fin n), (𝒟 e).toReal * (hypergraphCost (binarySearchPrefixTree n hn) e : ℝ)
      ≤ ∑ e : Finset (Fin n), (𝒟 e).toReal * (Nat.clog 2 n : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hypergraphCost_binarySearchPrefixTree_le hn e)) ENNReal.toReal_nonneg
    _ = (Nat.clog 2 n : ℝ) := by rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]

end NestedPrefix

/-! ### Non-degenerate witness -/

/-- Non-degenerate concrete witness exhibiting both the disjoint-clique lower bound (two disjoint
`3`-cliques of `2`-edges on `Fin 6`) and the nested-prefix binary-search separation on `Fin 4`
(zero-error recovery in `≤ 2` tests despite `expectedInfections = 5 / 2`). -/
theorem exists_instanceLowerBounds_witness :
    (∃ (S : Fin 2 → Finset (Fin 6))
        (hS : ∀ i, (S i).card = 2 + 1)
        (hdisj : ∀ i j, i ≠ j →
          Disjoint (Finset.powersetCard 2 (S i)) (Finset.powersetCard 2 (S j))),
        let E := Finset.univ.biUnion (fun i ↦ Finset.powersetCard 2 (S i))
        ∃ hE : E.Nonempty,
          E.card = 6 ∧
          expectedInfections (uniformEdgesPMF E hE) = 2 ∧
          ∀ T : QueryComplexity.DTree (Finset (Fin 6)) Bool (Finset (Fin 6)),
            (3 * hypergraphSuccessProb (uniformEdgesPMF E hE) T - 1) / 2 ≤
              hypergraphExpectedCost (uniformEdgesPMF E hE) T) ∧
      (expectedInfections
          (uniformEdgesPMF (nestedPrefixEdges 4) (nestedPrefixEdges_nonempty (by decide))) = 5 / 2 ∧
        hypergraphErrorProb
          (uniformEdgesPMF (nestedPrefixEdges 4) (nestedPrefixEdges_nonempty (by decide)))
          (binarySearchPrefixTree 4 (by decide)) = 0 ∧
        hypergraphExpectedCost
          (uniformEdgesPMF (nestedPrefixEdges 4) (nestedPrefixEdges_nonempty (by decide)))
          (binarySearchPrefixTree 4 (by decide)) ≤ 2) := by
  constructor
  · let S : Fin 2 → Finset (Fin 6) := ![{0, 1, 2}, {3, 4, 5}]
    have hS : ∀ i, (S i).card = 2 + 1 := by decide
    have hdisj : ∀ i j, i ≠ j →
        Disjoint (Finset.powersetCard 2 (S i)) (Finset.powersetCard 2 (S j)) := by decide
    obtain ⟨hE, hcard, _, hexp, _, hdet⟩ :=
      disjointCliques_uniform_adaptive_lower_bound S hS hdisj
    refine ⟨S, hS, hdisj, hE, ?_, hexp, fun T ↦ ?_⟩
    · simpa using hcard
    · simpa using hdet T
  · refine ⟨?_, hypergraphErrorProb_binarySearchPrefixTree (by decide), ?_⟩
    · rw [expectedInfections_nestedPrefixEdges (by decide)]; norm_num
    · exact (hypergraphExpectedCost_binarySearchPrefixTree_le (by decide)).trans
        (by norm_num [show Nat.clog 2 4 = 2 by decide])

end ProbabilityTheory
