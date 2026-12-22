module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.GroupTesting.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probabilistic Group Testing on Hypergraphs

This module develops the general probabilistic group testing framework modeled by a probability
mass function $\mathcal{D}$ on the hyperedges of a finite hypergraph over a vertex set $V$:

1. Hypergraph incidence and marginal infection statistics: `ProbabilityTheory.edgeIndicator`,
   `ProbabilityTheory.finsetHypergraph`, `ProbabilityTheory.nodeInfectionProb`,
   `ProbabilityTheory.expectedInfections`, `ProbabilityTheory.subsetEdgeSet`,
   `ProbabilityTheory.subsetWeight`, and Bayes posterior conditioning
   `ProbabilityTheory.conditionPMF`.
2. Testing models reusing `QueryComplexity.DTree` and `ProbabilityTheory.groupOracle`:
   deterministic adaptive (`ProbabilityTheory.hypergraphEval`, `ProbabilityTheory.hypergraphCost`,
   `ProbabilityTheory.hypergraphExpectedCost`, `ProbabilityTheory.hypergraphSuccessProb`,
   `ProbabilityTheory.hypergraphErrorProb`), randomized adaptive
   (`ProbabilityTheory.RandomizedGroupTest`), non-adaptive
   (`ProbabilityTheory.NonAdaptiveGroupTest`), semi-non-adaptive
   (`ProbabilityTheory.SemiNonAdaptiveGroupTest`), and symmetric noisy adaptive testing
   (`ProbabilityTheory.noisyOutcomePMF`, `ProbabilityTheory.noisyExpectedCost`,
   `ProbabilityTheory.noisySuccessProb`).
3. Structured special-case priors: independent Bernoulli infection priors
   `ProbabilityTheory.indepInfectionPMF` (with exact marginal, mean, and binary Shannon entropy
   formulas) and community-structured infection priors `ProbabilityTheory.communityInfectionPMF`.

## Main declarations

- `ProbabilityTheory.edgeIndicator`, `ProbabilityTheory.finsetHypergraph`
- `ProbabilityTheory.nodeInfectionProb`, `ProbabilityTheory.expectedInfections`
- `ProbabilityTheory.subsetEdgeSet`, `ProbabilityTheory.subsetWeight`
- `ProbabilityTheory.conditionPMF`
- `ProbabilityTheory.hypergraphEval`, `ProbabilityTheory.hypergraphCost`,
  `ProbabilityTheory.hypergraphExpectedCost`, `ProbabilityTheory.hypergraphSuccessProb`,
  `ProbabilityTheory.hypergraphErrorProb`
- `ProbabilityTheory.RandomizedGroupTest`, `ProbabilityTheory.NonAdaptiveGroupTest`,
  `ProbabilityTheory.SemiNonAdaptiveGroupTest`
- `ProbabilityTheory.noisyOutcomePMF`, `ProbabilityTheory.noisyExpectedCost`,
  `ProbabilityTheory.noisySuccessProb`
- `ProbabilityTheory.indepInfectionPMF`, `ProbabilityTheory.communityInfectionPMF`

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace ProbabilityTheory

/-! ### Hypergraph incidence, marginals, subset weights, and posterior conditioning -/

section HypergraphBasics

variable {V : Type*}

/-- Indicator configuration `V → Bool` induced by an infected hyperedge `e : Finset V`. -/
def edgeIndicator [DecidableEq V] (e : Finset V) (v : V) : Bool := decide (v ∈ e)

/-- Definitional unfolding of `edgeIndicator`. -/
lemma edgeIndicator_def [DecidableEq V] (e : Finset V) (v : V) :
    edgeIndicator e v = decide (v ∈ e) := by rfl

@[simp, grind =] lemma edgeIndicator_eq_true_iff [DecidableEq V] (e : Finset V) (v : V) :
    edgeIndicator e v = true ↔ v ∈ e := by
  rw [edgeIndicator_def, decide_eq_true_eq]

@[simp, grind =] lemma edgeIndicator_eq_false_iff [DecidableEq V] (e : Finset V) (v : V) :
    edgeIndicator e v = false ↔ v ∉ e := by
  rw [edgeIndicator_def, decide_eq_false_iff_not]

@[grind =] lemma groupOracle_edgeIndicator_eq_true_iff [DecidableEq V]
    (e T : Finset V) : groupOracle (edgeIndicator e) T = true ↔ (e ∩ T).Nonempty := by
  simp only [groupOracle_eq_true_iff, edgeIndicator_eq_true_iff, Finset.Nonempty, Finset.mem_inter]
  exact ⟨fun ⟨v, hvT, hve⟩ ↦ ⟨v, hve, hvT⟩, fun ⟨v, hve, hvT⟩ ↦ ⟨v, hvT, hve⟩⟩

@[grind =] lemma groupOracle_edgeIndicator_eq_false_iff [DecidableEq V]
    (e T : Finset V) : groupOracle (edgeIndicator e) T = false ↔ Disjoint e T := by
  simp only [groupOracle_eq_false_iff, edgeIndicator_eq_false_iff, Finset.disjoint_right]

/-- Canonical `Hypergraph V` associated with a finite family of hyperedges `E : Finset (Finset V)`.
-/
def finsetHypergraph (E : Finset (Finset V)) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun e : Finset V ↦ (e : Set V)) '' (E : Set (Finset V))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `finsetHypergraph`. -/
lemma finsetHypergraph_def (E : Finset (Finset V)) :
    finsetHypergraph E =
      ⟨Set.univ, (fun e : Finset V ↦ (e : Set V)) '' (E : Set (Finset V)),
        fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp, grind =] lemma finsetHypergraph_vertexSet (E : Finset (Finset V)) :
    (finsetHypergraph E).vertexSet = Set.univ := by rfl

@[simp, grind =] lemma finsetHypergraph_edgeSet (E : Finset (Finset V)) :
    (finsetHypergraph E).edgeSet = (fun e : Finset V ↦ (e : Set V)) '' (E : Set (Finset V)) := by
  rfl

lemma mem_finsetHypergraph_edgeSet_coe (E : Finset (Finset V)) (e : Finset V) :
    (e : Set V) ∈ (finsetHypergraph E).edgeSet ↔ e ∈ E := by
  simp [finsetHypergraph_edgeSet]

/-- Hyperedges in `E` completely contained in `S`: $E(S) = \{e \in E : e \subseteq S\}$. -/
def subsetEdgeSet [DecidableEq V] (E : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  E.filter (· ⊆ S)

/-- Definitional unfolding of `subsetEdgeSet`. -/
lemma subsetEdgeSet_def [DecidableEq V] (E : Finset (Finset V)) (S : Finset V) :
    subsetEdgeSet E S = E.filter (· ⊆ S) := by rfl

@[simp, grind =] lemma mem_subsetEdgeSet [DecidableEq V] (E : Finset (Finset V)) (S e : Finset V) :
    e ∈ subsetEdgeSet E S ↔ e ∈ E ∧ e ⊆ S := by
  rw [subsetEdgeSet_def, Finset.mem_filter]

end HypergraphBasics

section HypergraphModel

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =] lemma subsetEdgeSet_univ (E : Finset (Finset V)) :
    subsetEdgeSet E Finset.univ = E := by
  ext e; simp

/-- Marginal infection probability $p_v = \sum_{e \ni v} \mathcal{D}(e)$ of vertex `v` under
a hyperedge prior `𝒟 : PMF (Finset V)`. -/
def nodeInfectionProb (𝒟 : PMF (Finset V)) (v : V) : ℝ :=
  ∑ e : Finset V, if v ∈ e then (𝒟 e).toReal else 0

/-- Definitional unfolding of `nodeInfectionProb`. -/
lemma nodeInfectionProb_def (𝒟 : PMF (Finset V)) (v : V) :
    nodeInfectionProb 𝒟 v = ∑ e : Finset V, if v ∈ e then (𝒟 e).toReal else 0 := by rfl

lemma nodeInfectionProb_eq_sum_filter (𝒟 : PMF (Finset V)) (v : V) :
    nodeInfectionProb 𝒟 v = ∑ e ∈ Finset.univ.filter (v ∈ ·), (𝒟 e).toReal := by
  rw [nodeInfectionProb_def, Finset.sum_filter]

lemma nodeInfectionProb_nonneg (𝒟 : PMF (Finset V)) (v : V) : 0 ≤ nodeInfectionProb 𝒟 v := by
  rw [nodeInfectionProb_def]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]

lemma nodeInfectionProb_le_one (𝒟 : PMF (Finset V)) (v : V) : nodeInfectionProb 𝒟 v ≤ 1 := by
  rw [nodeInfectionProb_def, ← 𝒟.sum_toReal_eq_one]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

lemma nodeInfectionProb_eq_zero_iff (𝒟 : PMF (Finset V)) (v : V) :
    nodeInfectionProb 𝒟 v = 0 ↔ ∀ e : Finset V, 𝒟 e ≠ 0 → v ∉ e := by
  rw [nodeInfectionProb_eq_sum_filter,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  constructor
  · intro h e he hve
    have h0 : (𝒟 e).toReal = 0 := h e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩)
    rcases (ENNReal.toReal_eq_zero_iff (𝒟 e)).mp h0 with h1 | htop
    · exact he h1
    · exact 𝒟.apply_ne_top e htop
  · intro h e he
    have hve : v ∈ e := (Finset.mem_filter.mp he).2
    by_contra hne
    have h0 : 𝒟 e ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact h e h0 hve

lemma nodeInfectionProb_eq_one_iff (𝒟 : PMF (Finset V)) (v : V) :
    nodeInfectionProb 𝒟 v = 1 ↔ ∀ e : Finset V, 𝒟 e ≠ 0 → v ∈ e := by
  have hcompl : 1 - nodeInfectionProb 𝒟 v =
      ∑ e : Finset V, if v ∉ e then (𝒟 e).toReal else 0 := by
    rw [nodeInfectionProb_def, ← 𝒟.sum_toReal_eq_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hv : v ∈ e <;> simp [hv]
  constructor
  · intro h1 e he
    have hsum0 : ∑ f : Finset V, (if v ∉ f then (𝒟 f).toReal else 0) = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun f _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])).mp hsum0 e (Finset.mem_univ e)
    by_contra hve
    simp only [hve, not_false_eq_true, ↓reduceIte] at hterm
    rcases (ENNReal.toReal_eq_zero_iff (𝒟 e)).mp hterm with h0 | htop
    · exact he h0
    · exact 𝒟.apply_ne_top e htop
  · intro h
    have hsum0 : ∑ f : Finset V, (if v ∉ f then (𝒟 f).toReal else 0) = 0 := by
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      by_cases hf : 𝒟 f = 0
      · simp [hf]
      · simp [h f hf]
    linarith

/-- Expected number of infected vertices $\mu = \sum_{v \in V} p_v$ under `𝒟 : PMF (Finset V)`. -/
def expectedInfections (𝒟 : PMF (Finset V)) : ℝ := ∑ v : V, nodeInfectionProb 𝒟 v

/-- Definitional unfolding of `expectedInfections`. -/
lemma expectedInfections_def (𝒟 : PMF (Finset V)) :
    expectedInfections 𝒟 = ∑ v : V, nodeInfectionProb 𝒟 v := by rfl

/-- Double-counting identity $\mu = \sum_{v \in V} p_v = \sum_{e} \mathcal{D}(e) |e|$. -/
theorem expectedInfections_eq_sum_card (𝒟 : PMF (Finset V)) :
    expectedInfections 𝒟 = ∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) := by
  rw [expectedInfections_def]
  simp only [nodeInfectionProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul, mul_comm]

lemma expectedInfections_nonneg (𝒟 : PMF (Finset V)) : 0 ≤ expectedInfections 𝒟 :=
  Finset.sum_nonneg fun v _ ↦ nodeInfectionProb_nonneg 𝒟 v

lemma expectedInfections_le_card (𝒟 : PMF (Finset V)) :
    expectedInfections 𝒟 ≤ (Fintype.card V : ℝ) := by
  rw [expectedInfections_def]
  calc
    ∑ v : V, nodeInfectionProb 𝒟 v ≤ ∑ _v : V, (1 : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ nodeInfectionProb_le_one 𝒟 v
    _ = (Fintype.card V : ℝ) := by simp

/-- Total probability mass of hyperedges completely contained in `S`:
$w(S) = \sum_{e \subseteq S} \mathcal{D}(e)$. -/
def subsetWeight (𝒟 : PMF (Finset V)) (S : Finset V) : ℝ :=
  ∑ e : Finset V, if e ⊆ S then (𝒟 e).toReal else 0

/-- Definitional unfolding of `subsetWeight`. -/
lemma subsetWeight_def (𝒟 : PMF (Finset V)) (S : Finset V) :
    subsetWeight 𝒟 S = ∑ e : Finset V, if e ⊆ S then (𝒟 e).toReal else 0 := by rfl

lemma subsetWeight_nonneg (𝒟 : PMF (Finset V)) (S : Finset V) : 0 ≤ subsetWeight 𝒟 S := by
  rw [subsetWeight_def]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]

lemma subsetWeight_le_one (𝒟 : PMF (Finset V)) (S : Finset V) : subsetWeight 𝒟 S ≤ 1 := by
  rw [subsetWeight_def, ← 𝒟.sum_toReal_eq_one]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

@[simp, grind =] lemma subsetWeight_univ (𝒟 : PMF (Finset V)) :
    subsetWeight 𝒟 Finset.univ = 1 := by
  rw [subsetWeight_def]
  simp

lemma subsetWeight_mono (𝒟 : PMF (Finset V)) {S T : Finset V} (hST : S ⊆ T) :
    subsetWeight 𝒟 S ≤ subsetWeight 𝒟 T := by
  rw [subsetWeight_def, subsetWeight_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases heS : e ⊆ S
  · simp [heS, heS.trans hST]
  · simp only [heS, ↓reduceIte]
    split_ifs <;> simp [ENNReal.toReal_nonneg]

lemma subsetWeight_sub_erase (𝒟 : PMF (Finset V)) (S : Finset V) (v : V) :
    subsetWeight 𝒟 S - subsetWeight 𝒟 (S.erase v) =
      ∑ e : Finset V, if e ⊆ S ∧ v ∈ e then (𝒟 e).toReal else 0 := by
  rw [subsetWeight_def, subsetWeight_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hS : e ⊆ S
  · by_cases hv : v ∈ e
    · have hne : ¬ e ⊆ S.erase v := fun h ↦ (Finset.mem_erase.mp (h hv)).1 rfl
      simp [hS, hv, hne]
    · have hsub : e ⊆ S.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxv ↦ hv (hxv ▸ hx), hS hx⟩
      simp [hS, hv, hsub]
  · have hne : ¬ e ⊆ S.erase v := fun h ↦ hS (h.trans (Finset.erase_subset v S))
    simp [hS, hne]

/-- Removing a single vertex `v` from `Finset.univ` drops `subsetWeight` by `nodeInfectionProb`:
$w(V \setminus \{v\}) = 1 - p_v$. -/
theorem subsetWeight_erase_univ (𝒟 : PMF (Finset V)) (v : V) :
    subsetWeight 𝒟 (Finset.univ.erase v) = 1 - nodeInfectionProb 𝒟 v := by
  have h := subsetWeight_sub_erase 𝒟 Finset.univ v
  rw [subsetWeight_univ] at h
  have hrhs : (∑ e : Finset V, if e ⊆ Finset.univ ∧ v ∈ e then (𝒟 e).toReal else 0) =
      nodeInfectionProb 𝒟 v := by
    rw [nodeInfectionProb_def]
    refine Finset.sum_congr rfl fun e _ ↦ by simp
  linarith

/-- Test `Finset.univ \ S` returns `false` if and only if the target edge `e` lies inside `S`. -/
lemma groupOracle_compl_eq_false_iff (e S : Finset V) :
    groupOracle (edgeIndicator e) (Finset.univ \ S) = false ↔ e ⊆ S := by
  rw [groupOracle_edgeIndicator_eq_false_iff, Finset.disjoint_left]
  constructor
  · intro h v hv
    by_contra hvS
    exact h hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩)
  · intro h v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 (h hv)

lemma subsetWeight_eq_sum_groupOracle_false (𝒟 : PMF (Finset V)) (S : Finset V) :
    subsetWeight 𝒟 S =
      ∑ e : Finset V,
        if groupOracle (edgeIndicator e) (Finset.univ \ S) = false then (𝒟 e).toReal else 0 := by
  rw [subsetWeight_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [groupOracle_compl_eq_false_iff]

/-- Bayes posterior conditioning of `𝒟 : PMF (Finset V)` on an event `A : Finset (Finset V)`
of positive probability mass (zeroing out edges outside `A` and renormalizing). -/
noncomputable def conditionPMF (𝒟 : PMF (Finset V)) (A : Finset (Finset V))
    (hA : 0 < ∑ e ∈ A, (𝒟 e).toReal) : PMF (Finset V) :=
  PMF.ofFintype
    (fun e ↦ if e ∈ A then ENNReal.ofReal ((𝒟 e).toReal / ∑ f ∈ A, (𝒟 f).toReal) else 0)
    (by
      have hsum_eq : ∑ e : Finset V,
          (if e ∈ A then ENNReal.ofReal ((𝒟 e).toReal / ∑ f ∈ A, (𝒟 f).toReal) else 0) =
          ∑ e ∈ A, ENNReal.ofReal ((𝒟 e).toReal / ∑ f ∈ A, (𝒟 f).toReal) := by
        rw [← Finset.sum_filter]; simp
      rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg
        (fun e _ ↦ div_nonneg ENNReal.toReal_nonneg hA.le),
        ← Finset.sum_div, div_self hA.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `conditionPMF`. -/
lemma conditionPMF_apply (𝒟 : PMF (Finset V)) (A : Finset (Finset V))
    (hA : 0 < ∑ e ∈ A, (𝒟 e).toReal) (e : Finset V) :
    conditionPMF 𝒟 A hA e =
      if e ∈ A then ENNReal.ofReal ((𝒟 e).toReal / ∑ f ∈ A, (𝒟 f).toReal) else 0 := by rfl

@[simp] lemma conditionPMF_toReal_of_mem (𝒟 : PMF (Finset V)) (A : Finset (Finset V))
    (hA : 0 < ∑ e ∈ A, (𝒟 e).toReal) {e : Finset V} (he : e ∈ A) :
    (conditionPMF 𝒟 A hA e).toReal = (𝒟 e).toReal / ∑ f ∈ A, (𝒟 f).toReal := by
  simp only [conditionPMF_apply, he, ↓reduceIte,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hA.le)]

@[simp] lemma conditionPMF_toReal_of_notMem (𝒟 : PMF (Finset V)) (A : Finset (Finset V))
    (hA : 0 < ∑ e ∈ A, (𝒟 e).toReal) {e : Finset V} (he : e ∉ A) :
    (conditionPMF 𝒟 A hA e).toReal = 0 := by
  simp only [conditionPMF_apply, he, ↓reduceIte, ENNReal.toReal_zero]

lemma conditionPMF_support_subset (𝒟 : PMF (Finset V)) (A : Finset (Finset V))
    (hA : 0 < ∑ e ∈ A, (𝒟 e).toReal) :
    (conditionPMF 𝒟 A hA).support ⊆ (A : Set (Finset V)) := by
  intro e he
  by_contra hne
  have hnot : e ∉ A := Finset.mem_coe.not.mp hne
  exact he (by simp only [conditionPMF_apply, hnot, ↓reduceIte])

end HypergraphModel

/-! ### Adaptive, randomized, non-adaptive, semi-non-adaptive, and noisy testing models -/

section DeterministicEval

variable {V : Type*} [DecidableEq V]

/-- Estimated hyperedge returned by a deterministic adaptive decision tree `T` on target `e`. -/
def hypergraphEval (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    Finset V :=
  T.eval (groupOracle (edgeIndicator e))

/-- Definitional unfolding of `hypergraphEval`. -/
lemma hypergraphEval_def (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphEval T e = T.eval (groupOracle (edgeIndicator e)) := by rfl

@[simp, grind =] lemma hypergraphEval_leaf (S e : Finset V) :
    hypergraphEval (.leaf S) e = S := by rfl

@[simp, grind =] lemma hypergraphEval_node (Q : Finset V)
    (k : Bool → QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphEval (.node Q k) e = hypergraphEval (k (groupOracle (edgeIndicator e) Q)) e := by rfl

/-- Number of group tests performed by deterministic adaptive tree `T` on target edge `e`. -/
def hypergraphCost (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) : ℕ :=
  T.cost (groupOracle (edgeIndicator e))

/-- Definitional unfolding of `hypergraphCost`. -/
lemma hypergraphCost_def (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphCost T e = T.cost (groupOracle (edgeIndicator e)) := by rfl

@[simp, grind =] lemma hypergraphCost_leaf (S e : Finset V) :
    hypergraphCost (.leaf S) e = 0 := by rfl

@[simp, grind =] lemma hypergraphCost_node (Q : Finset V)
    (k : Bool → QueryComplexity.DTree (Finset V) Bool (Finset V)) (e : Finset V) :
    hypergraphCost (.node Q k) e =
      1 + hypergraphCost (k (groupOracle (edgeIndicator e) Q)) e := by rfl

/-- Expected number of tests performed by adaptive tree `T` on target edge `e` under i.i.d.
symmetric flip noise with parameter `δ`. -/
def noisyExpectedCost (δ : ℝ) (e : Finset V) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) → ℝ
  | .leaf _ => 0
  | .node Q k =>
      1 + (1 - δ) * noisyExpectedCost δ e (k (groupOracle (edgeIndicator e) Q)) +
        δ * noisyExpectedCost δ e (k (!groupOracle (edgeIndicator e) Q))

/-- Definitional unfolding of `noisyExpectedCost`. -/
lemma noisyExpectedCost_def (δ : ℝ) (e : Finset V)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyExpectedCost δ e T = match T with
      | .leaf _ => 0
      | .node Q k =>
          1 + (1 - δ) * noisyExpectedCost δ e (k (groupOracle (edgeIndicator e) Q)) +
            δ * noisyExpectedCost δ e (k (!groupOracle (edgeIndicator e) Q)) := by
  cases T <;> rfl

@[simp, grind =] lemma noisyExpectedCost_leaf (δ : ℝ) (e S : Finset V) :
    noisyExpectedCost δ e (.leaf S) = 0 := by rfl

@[simp, grind =] lemma noisyExpectedCost_node (δ : ℝ) (e Q : Finset V)
    (k : Bool → QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyExpectedCost δ e (.node Q k) =
      1 + (1 - δ) * noisyExpectedCost δ e (k (groupOracle (edgeIndicator e) Q)) +
        δ * noisyExpectedCost δ e (k (!groupOracle (edgeIndicator e) Q)) := by rfl

@[simp] lemma noisyExpectedCost_zero (e : Finset V)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyExpectedCost 0 e T = (hypergraphCost T e : ℝ) := by
  induction T with
  | leaf _ => simp
  | node Q k ih =>
      simp only [noisyExpectedCost_node, sub_zero, one_mul, zero_mul, add_zero,
        hypergraphCost_node, Nat.cast_add, Nat.cast_one, ih]

/-- Recovery probability of adaptive tree `T` on target edge `e` under i.i.d. symmetric flip
noise with parameter `δ`. -/
def noisySuccessProb (δ : ℝ) (e : Finset V) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) → ℝ
  | .leaf S => if S = e then 1 else 0
  | .node Q k =>
      (1 - δ) * noisySuccessProb δ e (k (groupOracle (edgeIndicator e) Q)) +
        δ * noisySuccessProb δ e (k (!groupOracle (edgeIndicator e) Q))

/-- Definitional unfolding of `noisySuccessProb`. -/
lemma noisySuccessProb_def (δ : ℝ) (e : Finset V)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisySuccessProb δ e T = match T with
      | .leaf S => if S = e then 1 else 0
      | .node Q k =>
          (1 - δ) * noisySuccessProb δ e (k (groupOracle (edgeIndicator e) Q)) +
            δ * noisySuccessProb δ e (k (!groupOracle (edgeIndicator e) Q)) := by
  cases T <;> rfl

@[simp, grind =] lemma noisySuccessProb_leaf (δ : ℝ) (e S : Finset V) :
    noisySuccessProb δ e (.leaf S) = if S = e then 1 else 0 := by rfl

@[simp, grind =] lemma noisySuccessProb_node (δ : ℝ) (e Q : Finset V)
    (k : Bool → QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisySuccessProb δ e (.node Q k) =
      (1 - δ) * noisySuccessProb δ e (k (groupOracle (edgeIndicator e) Q)) +
        δ * noisySuccessProb δ e (k (!groupOracle (edgeIndicator e) Q)) := by rfl

@[simp] lemma noisySuccessProb_zero (e : Finset V)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisySuccessProb 0 e T = if hypergraphEval T e = e then 1 else 0 := by
  induction T with
  | leaf _ => simp
  | node Q k ih =>
      simp only [noisySuccessProb_node, sub_zero, one_mul, zero_mul, add_zero,
        hypergraphEval_node, ih]

end DeterministicEval

/-- Binary symmetric noise channel with flip probability `δ ∈ [0, 1]` applied to true test
outcome `rTrue : Bool`. -/
noncomputable def noisyOutcomePMF (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (rTrue : Bool) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b = rTrue then 1 - δ else δ)) (by
    cases rTrue <;>
    · rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf; exact ENNReal.ofReal_one)

lemma noisyOutcomePMF_apply (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (rTrue b : Bool) :
    noisyOutcomePMF δ h0 h1 rTrue b = ENNReal.ofReal (if b = rTrue then 1 - δ else δ) := by rfl

/-- A deterministic non-adaptive group testing scheme performing `L` predetermined tests
followed by a decoder mapping outcome vectors in `Fin L → Bool` to an estimated edge. -/
structure NonAdaptiveGroupTest (V : Type*) (L : ℕ) where
  /-- Sequence of `L` predetermined test pools. -/
  tests : Fin L → Finset V
  /-- Decoder from the `L` binary test outcomes to an estimated hyperedge. -/
  decode : (Fin L → Bool) → Finset V

namespace NonAdaptiveGroupTest

/-- Outcome vector of a non-adaptive test design on infected edge `e`. -/
def outcome {V : Type*} [DecidableEq V] {L : ℕ} (N : NonAdaptiveGroupTest V L) (e : Finset V) :
    Fin L → Bool :=
  fun i ↦ groupOracle (edgeIndicator e) (N.tests i)

/-- Definitional unfolding of `NonAdaptiveGroupTest.outcome`. -/
lemma outcome_def {V : Type*} [DecidableEq V] {L : ℕ} (N : NonAdaptiveGroupTest V L)
    (e : Finset V) (i : Fin L) :
    N.outcome e i = groupOracle (edgeIndicator e) (N.tests i) := by rfl

/-- Estimated hyperedge returned by non-adaptive scheme `N` on infected edge `e`. -/
def eval {V : Type*} [DecidableEq V] {L : ℕ} (N : NonAdaptiveGroupTest V L) (e : Finset V) :
    Finset V :=
  N.decode (N.outcome e)

/-- Definitional unfolding of `NonAdaptiveGroupTest.eval`. -/
lemma eval_def {V : Type*} [DecidableEq V] {L : ℕ} (N : NonAdaptiveGroupTest V L) (e : Finset V) :
    N.eval e = N.decode (N.outcome e) := by rfl

/-- Recursive helper building a fixed-depth binary decision tree from `L` predetermined tests and
a decoder. -/
def toDTreeAux {V : Type*} :
    (L : ℕ) → (Fin L → Finset V) → ((Fin L → Bool) → Finset V) →
      QueryComplexity.DTree (Finset V) Bool (Finset V)
  | 0, _, dec => .leaf (dec Fin.elim0)
  | L + 1, tests, dec =>
      .node (tests 0) fun b ↦
        toDTreeAux L (fun i ↦ tests i.succ) (fun bs ↦ dec (Fin.cons b bs))

@[simp] lemma toDTreeAux_zero {V : Type*} (tests : Fin 0 → Finset V)
    (dec : (Fin 0 → Bool) → Finset V) :
    toDTreeAux 0 tests dec = .leaf (dec Fin.elim0) := by rfl

@[simp] lemma toDTreeAux_succ {V : Type*} (L : ℕ) (tests : Fin (L + 1) → Finset V)
    (dec : (Fin (L + 1) → Bool) → Finset V) :
    toDTreeAux (L + 1) tests dec =
      .node (tests 0) fun b ↦
        toDTreeAux L (fun i ↦ tests i.succ) (fun bs ↦ dec (Fin.cons b bs)) := by rfl

private lemma toDTreeAux_eval {V : Type*} :
    ∀ (L : ℕ) (tests : Fin L → Finset V) (dec : (Fin L → Bool) → Finset V)
      (y : Finset V → Bool),
      (toDTreeAux L tests dec).eval y = dec (fun i ↦ y (tests i))
  | 0, _, dec, _ => by
      simp only [toDTreeAux_zero, QueryComplexity.DTree.eval_leaf]
      congr 1; ext i; exact Fin.elim0 i
  | L + 1, tests, dec, y => by
      simp only [toDTreeAux_succ, QueryComplexity.DTree.eval_node]
      rw [toDTreeAux_eval L (fun i ↦ tests i.succ) (fun bs ↦ dec (Fin.cons (y (tests 0)) bs)) y]
      congr 1; ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma toDTreeAux_cost {V : Type*} :
    ∀ (L : ℕ) (tests : Fin L → Finset V) (dec : (Fin L → Bool) → Finset V)
      (y : Finset V → Bool),
      (toDTreeAux L tests dec).cost y = L
  | 0, _, _, _ => rfl
  | L + 1, tests, dec, y => by
      simp only [toDTreeAux_succ, QueryComplexity.DTree.cost_node]
      rw [toDTreeAux_cost L]; omega

/-- Canonical embedding of a non-adaptive `L`-test scheme as a depth-`L` adaptive decision tree.
-/
def toDTree {V : Type*} {L : ℕ} (N : NonAdaptiveGroupTest V L) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  toDTreeAux L N.tests N.decode

/-- Definitional unfolding of `NonAdaptiveGroupTest.toDTree`. -/
lemma toDTree_def {V : Type*} {L : ℕ} (N : NonAdaptiveGroupTest V L) :
    N.toDTree = toDTreeAux L N.tests N.decode := by rfl

@[simp] lemma hypergraphEval_toDTree {V : Type*} [DecidableEq V] {L : ℕ}
    (N : NonAdaptiveGroupTest V L) (e : Finset V) :
    hypergraphEval N.toDTree e = N.eval e :=
  toDTreeAux_eval L N.tests N.decode (groupOracle (edgeIndicator e))

@[simp] lemma hypergraphCost_toDTree {V : Type*} [DecidableEq V] {L : ℕ}
    (N : NonAdaptiveGroupTest V L) (e : Finset V) :
    hypergraphCost N.toDTree e = L :=
  toDTreeAux_cost L N.tests N.decode (groupOracle (edgeIndicator e))

end NonAdaptiveGroupTest

/-- A deterministic semi-non-adaptive group testing (SNAGT) scheme: the test sequence `tests`
is fixed a priori up to horizon `horizon`, while the stopping rule `stop` and decoder `decode`
may adapt to the observed outcomes. -/
structure SemiNonAdaptiveGroupTest (V : Type*) where
  /-- Maximum number of predetermined tests before forced termination. -/
  horizon : ℕ
  /-- Predetermined test sequence independent of test outcomes. -/
  tests : ℕ → Finset V
  /-- Adaptive stopping predicate after `k` observed outcomes (`true` = halt and decode). -/
  stop : (k : ℕ) → (Fin k → Bool) → Bool
  /-- Decoder producing an estimated edge upon halting after `k` outcomes. -/
  decode : (k : ℕ) → (Fin k → Bool) → Finset V

namespace SemiNonAdaptiveGroupTest

/-- Recursive adaptive decision tree obtained from a semi-non-adaptive scheme `S` with `rem`
remaining tests after observing `k` outcomes `hist`. -/
def toDTreeFrom {V : Type*} (S : SemiNonAdaptiveGroupTest V) :
    (rem k : ℕ) → (Fin k → Bool) → QueryComplexity.DTree (Finset V) Bool (Finset V)
  | 0, k, hist => .leaf (S.decode k hist)
  | rem + 1, k, hist =>
      if S.stop k hist then
        .leaf (S.decode k hist)
      else
        .node (S.tests k) fun b ↦
          S.toDTreeFrom rem (k + 1) (Fin.snoc hist b)

@[simp] lemma toDTreeFrom_zero {V : Type*} (S : SemiNonAdaptiveGroupTest V)
    (k : ℕ) (hist : Fin k → Bool) :
    S.toDTreeFrom 0 k hist = .leaf (S.decode k hist) := by rfl

@[simp] lemma toDTreeFrom_succ {V : Type*} (S : SemiNonAdaptiveGroupTest V)
    (rem k : ℕ) (hist : Fin k → Bool) :
    S.toDTreeFrom (rem + 1) k hist =
      if S.stop k hist then
        .leaf (S.decode k hist)
      else
        .node (S.tests k) fun b ↦
          S.toDTreeFrom rem (k + 1) (Fin.snoc hist b) := by rfl

/-- Canonical adaptive decision tree realized by a semi-non-adaptive scheme `S`. -/
def toDTree {V : Type*} (S : SemiNonAdaptiveGroupTest V) :
    QueryComplexity.DTree (Finset V) Bool (Finset V) :=
  S.toDTreeFrom S.horizon 0 Fin.elim0

/-- Definitional unfolding of `SemiNonAdaptiveGroupTest.toDTree`. -/
lemma toDTree_def {V : Type*} (S : SemiNonAdaptiveGroupTest V) :
    S.toDTree = S.toDTreeFrom S.horizon 0 Fin.elim0 := by rfl

lemma eval_toDTreeFrom_zero {V : Type*} (S : SemiNonAdaptiveGroupTest V)
    (k : ℕ) (hist : Fin k → Bool) (y : Finset V → Bool) :
    (S.toDTreeFrom 0 k hist).eval y = S.decode k hist := by
  simp

lemma eval_toDTreeFrom_succ {V : Type*} (S : SemiNonAdaptiveGroupTest V)
    (rem k : ℕ) (hist : Fin k → Bool) (y : Finset V → Bool) :
    (S.toDTreeFrom (rem + 1) k hist).eval y =
      if S.stop k hist then S.decode k hist
      else (S.toDTreeFrom rem (k + 1) (Fin.snoc hist (y (S.tests k)))).eval y := by
  rw [toDTreeFrom_succ]
  split_ifs <;> simp

lemma cost_toDTreeFrom_zero {V : Type*} (S : SemiNonAdaptiveGroupTest V)
    (k : ℕ) (hist : Fin k → Bool) (y : Finset V → Bool) :
    (S.toDTreeFrom 0 k hist).cost y = 0 := by
  simp

lemma cost_toDTreeFrom_succ {V : Type*} (S : SemiNonAdaptiveGroupTest V)
    (rem k : ℕ) (hist : Fin k → Bool) (y : Finset V → Bool) :
    (S.toDTreeFrom (rem + 1) k hist).cost y =
      if S.stop k hist then 0
      else (S.toDTreeFrom rem (k + 1) (Fin.snoc hist (y (S.tests k)))).cost y + 1 := by
  rw [toDTreeFrom_succ]
  split_ifs <;> simp [Nat.add_comm]

lemma toDTreeFrom_cost_le {V : Type*} (S : SemiNonAdaptiveGroupTest V) :
    ∀ (rem k : ℕ) (hist : Fin k → Bool) (y : Finset V → Bool),
      (S.toDTreeFrom rem k hist).cost y ≤ rem
  | 0, _, _, _ => le_rfl
  | rem + 1, k, hist, y => by
      rw [cost_toDTreeFrom_succ]
      split_ifs
      · omega
      · have ih := S.toDTreeFrom_cost_le rem (k + 1) (Fin.snoc hist (y (S.tests k))) y
        omega

lemma hypergraphCost_toDTree_le_horizon {V : Type*} [DecidableEq V]
    (S : SemiNonAdaptiveGroupTest V) (e : Finset V) :
    hypergraphCost S.toDTree e ≤ S.horizon :=
  S.toDTreeFrom_cost_le S.horizon 0 Fin.elim0 (groupOracle (edgeIndicator e))

end SemiNonAdaptiveGroupTest

section TestingExpectations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected number of tests $\mathbb{E}[L]$ of a deterministic adaptive tree `T` under `𝒟`. -/
def hypergraphExpectedCost (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) : ℝ :=
  ∑ e : Finset V, (𝒟 e).toReal * (hypergraphCost T e : ℝ)

/-- Definitional unfolding of `hypergraphExpectedCost`. -/
lemma hypergraphExpectedCost_def (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    hypergraphExpectedCost 𝒟 T = ∑ e : Finset V, (𝒟 e).toReal * (hypergraphCost T e : ℝ) := by rfl

@[simp, grind =] lemma hypergraphExpectedCost_leaf (𝒟 : PMF (Finset V)) (S : Finset V) :
    hypergraphExpectedCost 𝒟 (.leaf S) = 0 := by
  simp [hypergraphExpectedCost_def]

lemma hypergraphExpectedCost_nonneg (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    0 ≤ hypergraphExpectedCost 𝒟 T :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Exact recovery probability $\Pr(\hat{e} = e^*)$ of deterministic adaptive tree `T` under `𝒟`.
-/
def hypergraphSuccessProb (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) : ℝ :=
  ∑ e : Finset V, if hypergraphEval T e = e then (𝒟 e).toReal else 0

/-- Definitional unfolding of `hypergraphSuccessProb`. -/
lemma hypergraphSuccessProb_def (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    hypergraphSuccessProb 𝒟 T =
      ∑ e : Finset V, if hypergraphEval T e = e then (𝒟 e).toReal else 0 := by rfl

/-- Error probability $P_e = \Pr(\hat{e} \neq e^*)$ of deterministic adaptive tree `T` under `𝒟`.
-/
def hypergraphErrorProb (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) : ℝ :=
  ∑ e : Finset V, if hypergraphEval T e = e then 0 else (𝒟 e).toReal

/-- Definitional unfolding of `hypergraphErrorProb`. -/
lemma hypergraphErrorProb_def (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    hypergraphErrorProb 𝒟 T =
      ∑ e : Finset V, if hypergraphEval T e = e then 0 else (𝒟 e).toReal := by rfl

lemma hypergraphSuccessProb_nonneg (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    0 ≤ hypergraphSuccessProb 𝒟 T := by
  rw [hypergraphSuccessProb_def]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]

lemma hypergraphErrorProb_nonneg (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    0 ≤ hypergraphErrorProb 𝒟 T := by
  rw [hypergraphErrorProb_def]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]

@[simp] lemma hypergraphSuccessProb_add_errorProb (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    hypergraphSuccessProb 𝒟 T + hypergraphErrorProb 𝒟 T = 1 := by
  rw [hypergraphSuccessProb_def, hypergraphErrorProb_def, ← Finset.sum_add_distrib]
  have h : ∀ e : Finset V,
      (if hypergraphEval T e = e then (𝒟 e).toReal else 0) +
      (if hypergraphEval T e = e then 0 else (𝒟 e).toReal) = (𝒟 e).toReal := fun e ↦ by
    split_ifs <;> ring
  simp_rw [h]
  exact 𝒟.sum_toReal_eq_one

lemma hypergraphSuccessProb_le_one (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    hypergraphSuccessProb 𝒟 T ≤ 1 := by
  linarith [hypergraphSuccessProb_add_errorProb 𝒟 T, hypergraphErrorProb_nonneg 𝒟 T]

lemma hypergraphErrorProb_le_one (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    hypergraphErrorProb 𝒟 T ≤ 1 := by
  linarith [hypergraphSuccessProb_add_errorProb 𝒟 T, hypergraphSuccessProb_nonneg 𝒟 T]

lemma hypergraphErrorProb_eq_zero_iff (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    hypergraphErrorProb 𝒟 T = 0 ↔ ∀ e : Finset V, 𝒟 e ≠ 0 → hypergraphEval T e = e := by
  rw [hypergraphErrorProb_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg])]
  constructor
  · intro h e he
    have h0 := h e (Finset.mem_univ e)
    by_contra hne
    simp only [hne, ↓reduceIte] at h0
    rcases (ENNReal.toReal_eq_zero_iff (𝒟 e)).mp h0 with h1 | htop
    · exact he h1
    · exact 𝒟.apply_ne_top e htop
  · intro h e _
    by_cases he : 𝒟 e = 0
    · simp [he]
    · simp [h e he]

/-- A randomized adaptive group testing algorithm on `V` represented as a finite distribution
over deterministic decision trees. -/
structure RandomizedGroupTest (V R : Type*) [Fintype R] where
  /-- Distribution over random coins `R`. -/
  dist : PMF R
  /-- Deterministic adaptive decision tree executed for coin realization `r : R`. -/
  tree : R → QueryComplexity.DTree (Finset V) Bool (Finset V)

namespace RandomizedGroupTest

/-- Embed a deterministic adaptive tree as a degenerate randomized algorithm. -/
noncomputable def ofDTree (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    RandomizedGroupTest V PUnit where
  dist := PMF.pure PUnit.unit
  tree := fun _ ↦ T

omit [Fintype V] [DecidableEq V] in
/-- Definitional unfolding of `RandomizedGroupTest.ofDTree`. -/
lemma ofDTree_def (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    ofDTree T = ⟨PMF.pure PUnit.unit, fun _ ↦ T⟩ := by rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma ofDTree_dist (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    (ofDTree T).dist = PMF.pure PUnit.unit := by rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma ofDTree_tree (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) (r : PUnit) :
    (ofDTree T).tree r = T := by rfl

/-- Expected number of tests of a randomized adaptive algorithm under prior `𝒟`. -/
def expectedCost {R : Type*} [Fintype R] (A : RandomizedGroupTest V R) (𝒟 : PMF (Finset V)) :
    ℝ :=
  ∑ r : R, (A.dist r).toReal * hypergraphExpectedCost 𝒟 (A.tree r)

/-- Definitional unfolding of `RandomizedGroupTest.expectedCost`. -/
lemma expectedCost_def {R : Type*} [Fintype R] (A : RandomizedGroupTest V R)
    (𝒟 : PMF (Finset V)) :
    A.expectedCost 𝒟 = ∑ r : R, (A.dist r).toReal * hypergraphExpectedCost 𝒟 (A.tree r) := by rfl

/-- Exact recovery probability of a randomized adaptive algorithm under prior `𝒟`. -/
def successProb {R : Type*} [Fintype R] (A : RandomizedGroupTest V R) (𝒟 : PMF (Finset V)) :
    ℝ :=
  ∑ r : R, (A.dist r).toReal * hypergraphSuccessProb 𝒟 (A.tree r)

/-- Definitional unfolding of `RandomizedGroupTest.successProb`. -/
lemma successProb_def {R : Type*} [Fintype R] (A : RandomizedGroupTest V R)
    (𝒟 : PMF (Finset V)) :
    A.successProb 𝒟 = ∑ r : R, (A.dist r).toReal * hypergraphSuccessProb 𝒟 (A.tree r) := by rfl

/-- Error probability of a randomized adaptive algorithm under prior `𝒟`. -/
def errorProb {R : Type*} [Fintype R] (A : RandomizedGroupTest V R) (𝒟 : PMF (Finset V)) : ℝ :=
  ∑ r : R, (A.dist r).toReal * hypergraphErrorProb 𝒟 (A.tree r)

/-- Definitional unfolding of `RandomizedGroupTest.errorProb`. -/
lemma errorProb_def {R : Type*} [Fintype R] (A : RandomizedGroupTest V R) (𝒟 : PMF (Finset V)) :
    A.errorProb 𝒟 = ∑ r : R, (A.dist r).toReal * hypergraphErrorProb 𝒟 (A.tree r) := by rfl

lemma expectedCost_nonneg {R : Type*} [Fintype R] (A : RandomizedGroupTest V R)
    (𝒟 : PMF (Finset V)) : 0 ≤ A.expectedCost 𝒟 :=
  Finset.sum_nonneg fun r _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hypergraphExpectedCost_nonneg 𝒟 (A.tree r))

lemma successProb_nonneg {R : Type*} [Fintype R] (A : RandomizedGroupTest V R)
    (𝒟 : PMF (Finset V)) : 0 ≤ A.successProb 𝒟 :=
  Finset.sum_nonneg fun r _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hypergraphSuccessProb_nonneg 𝒟 (A.tree r))

lemma errorProb_nonneg {R : Type*} [Fintype R] (A : RandomizedGroupTest V R)
    (𝒟 : PMF (Finset V)) : 0 ≤ A.errorProb 𝒟 :=
  Finset.sum_nonneg fun r _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hypergraphErrorProb_nonneg 𝒟 (A.tree r))

@[simp] lemma successProb_add_errorProb {R : Type*} [Fintype R] (A : RandomizedGroupTest V R)
    (𝒟 : PMF (Finset V)) : A.successProb 𝒟 + A.errorProb 𝒟 = 1 := by
  rw [successProb_def, errorProb_def, ← Finset.sum_add_distrib]
  have h : ∀ r : R, (A.dist r).toReal * hypergraphSuccessProb 𝒟 (A.tree r) +
      (A.dist r).toReal * hypergraphErrorProb 𝒟 (A.tree r) = (A.dist r).toReal := fun r ↦ by
    rw [← mul_add, hypergraphSuccessProb_add_errorProb, mul_one]
  simp_rw [h]
  exact A.dist.sum_toReal_eq_one

@[simp] lemma ofDTree_expectedCost (T : QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) : (ofDTree T).expectedCost 𝒟 = hypergraphExpectedCost 𝒟 T := by
  simp [ofDTree, expectedCost_def]

@[simp] lemma ofDTree_successProb (T : QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) : (ofDTree T).successProb 𝒟 = hypergraphSuccessProb 𝒟 T := by
  simp [ofDTree, successProb_def]

@[simp] lemma ofDTree_errorProb (T : QueryComplexity.DTree (Finset V) Bool (Finset V))
    (𝒟 : PMF (Finset V)) : (ofDTree T).errorProb 𝒟 = hypergraphErrorProb 𝒟 T := by
  simp [ofDTree, errorProb_def]

end RandomizedGroupTest

@[simp] lemma NonAdaptiveGroupTest.hypergraphExpectedCost_toDTree {L : ℕ}
    (N : NonAdaptiveGroupTest V L) (𝒟 : PMF (Finset V)) :
    hypergraphExpectedCost 𝒟 N.toDTree = (L : ℝ) := by
  rw [hypergraphExpectedCost_def]
  simp_rw [NonAdaptiveGroupTest.hypergraphCost_toDTree]
  rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]

/-- Exact recovery probability of non-adaptive scheme `N` under prior `𝒟`. -/
def NonAdaptiveGroupTest.successProb {L : ℕ} (N : NonAdaptiveGroupTest V L)
    (𝒟 : PMF (Finset V)) : ℝ :=
  hypergraphSuccessProb 𝒟 N.toDTree

/-- Error probability of non-adaptive scheme `N` under prior `𝒟`. -/
def NonAdaptiveGroupTest.errorProb {L : ℕ} (N : NonAdaptiveGroupTest V L)
    (𝒟 : PMF (Finset V)) : ℝ :=
  hypergraphErrorProb 𝒟 N.toDTree

lemma NonAdaptiveGroupTest.successProb_def {L : ℕ} (N : NonAdaptiveGroupTest V L)
    (𝒟 : PMF (Finset V)) :
    N.successProb 𝒟 = ∑ e : Finset V, if N.eval e = e then (𝒟 e).toReal else 0 := by
  simp [NonAdaptiveGroupTest.successProb, hypergraphSuccessProb_def]

lemma NonAdaptiveGroupTest.errorProb_def {L : ℕ} (N : NonAdaptiveGroupTest V L)
    (𝒟 : PMF (Finset V)) :
    N.errorProb 𝒟 = ∑ e : Finset V, if N.eval e = e then 0 else (𝒟 e).toReal := by
  simp [NonAdaptiveGroupTest.errorProb, hypergraphErrorProb_def]

/-- Expected number of tests of a semi-non-adaptive scheme `S` under prior `𝒟`. -/
def SemiNonAdaptiveGroupTest.expectedCost (S : SemiNonAdaptiveGroupTest V)
    (𝒟 : PMF (Finset V)) : ℝ :=
  hypergraphExpectedCost 𝒟 S.toDTree

/-- Exact recovery probability of a semi-non-adaptive scheme `S` under prior `𝒟`. -/
def SemiNonAdaptiveGroupTest.successProb (S : SemiNonAdaptiveGroupTest V)
    (𝒟 : PMF (Finset V)) : ℝ :=
  hypergraphSuccessProb 𝒟 S.toDTree

/-- Error probability of a semi-non-adaptive scheme `S` under prior `𝒟`. -/
def SemiNonAdaptiveGroupTest.errorProb (S : SemiNonAdaptiveGroupTest V)
    (𝒟 : PMF (Finset V)) : ℝ :=
  hypergraphErrorProb 𝒟 S.toDTree

lemma SemiNonAdaptiveGroupTest.expectedCost_def (S : SemiNonAdaptiveGroupTest V)
    (𝒟 : PMF (Finset V)) : S.expectedCost 𝒟 = hypergraphExpectedCost 𝒟 S.toDTree := by rfl

lemma SemiNonAdaptiveGroupTest.successProb_def (S : SemiNonAdaptiveGroupTest V)
    (𝒟 : PMF (Finset V)) : S.successProb 𝒟 = hypergraphSuccessProb 𝒟 S.toDTree := by rfl

lemma SemiNonAdaptiveGroupTest.errorProb_def (S : SemiNonAdaptiveGroupTest V)
    (𝒟 : PMF (Finset V)) : S.errorProb 𝒟 = hypergraphErrorProb 𝒟 S.toDTree := by rfl

/-- Prior-averaged expected cost under symmetric noise `δ`. -/
def noisyTreeExpectedCost (𝒟 : PMF (Finset V)) (δ : ℝ)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) : ℝ :=
  ∑ e : Finset V, (𝒟 e).toReal * noisyExpectedCost δ e T

/-- Prior-averaged exact recovery probability under symmetric noise `δ`. -/
def noisyTreeSuccessProb (𝒟 : PMF (Finset V)) (δ : ℝ)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) : ℝ :=
  ∑ e : Finset V, (𝒟 e).toReal * noisySuccessProb δ e T

/-- Prior-averaged error probability under symmetric noise `δ`. -/
def noisyTreeErrorProb (𝒟 : PMF (Finset V)) (δ : ℝ)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) : ℝ :=
  1 - noisyTreeSuccessProb 𝒟 δ T

lemma noisyTreeExpectedCost_def (𝒟 : PMF (Finset V)) (δ : ℝ)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyTreeExpectedCost 𝒟 δ T =
      ∑ e : Finset V, (𝒟 e).toReal * noisyExpectedCost δ e T := by rfl

lemma noisyTreeSuccessProb_def (𝒟 : PMF (Finset V)) (δ : ℝ)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyTreeSuccessProb 𝒟 δ T =
      ∑ e : Finset V, (𝒟 e).toReal * noisySuccessProb δ e T := by rfl

lemma noisyTreeErrorProb_def (𝒟 : PMF (Finset V)) (δ : ℝ)
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyTreeErrorProb 𝒟 δ T = 1 - noisyTreeSuccessProb 𝒟 δ T := by rfl

@[simp] lemma noisyTreeExpectedCost_zero (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyTreeExpectedCost 𝒟 0 T = hypergraphExpectedCost 𝒟 T := by
  simp [noisyTreeExpectedCost_def, hypergraphExpectedCost_def]

@[simp] lemma noisyTreeSuccessProb_zero (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    noisyTreeSuccessProb 𝒟 0 T = hypergraphSuccessProb 𝒟 T := by
  simp [noisyTreeSuccessProb_def, hypergraphSuccessProb_def]

end TestingExpectations

/-! ### Independent and community-structured hyperedge priors -/

private lemma sum_powerset_ite_prod {V : Type*} [DecidableEq V] (s : Finset V) (f g : V → ℝ) :
    ∑ e ∈ s.powerset, (∏ v ∈ s, if v ∈ e then f v else g v) = ∏ v ∈ s, (f v + g v) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hes : e ⊆ s := Finset.mem_powerset.mp he
  have h1 : ∏ v ∈ s, (if v ∈ e then f v else g v) =
      (∏ v ∈ s.filter (· ∈ e), f v) * ∏ v ∈ s.filter (· ∉ e), g v := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (· ∈ e) (fun v ↦ if v ∈ e then f v else g v)]
    congr 1
    · refine Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    · refine Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  rw [h1]
  have hf : s.filter (· ∈ e) = e := by
    ext v; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hes h, h⟩⟩
  have hg : s.filter (· ∉ e) = s \ e := by ext v; simp [Finset.mem_sdiff]
  rw [hf, hg]

section IndepPrior

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_indep_weights_eq_one (p : V → ℝ) :
    ∑ e : Finset V, (∏ v : V, if v ∈ e then p v else 1 - p v) = 1 := by
  have h := sum_powerset_ite_prod (Finset.univ : Finset V) p (fun v ↦ 1 - p v)
  have hpow : (Finset.univ : Finset V).powerset = Finset.univ := by ext e; simp
  rw [hpow] at h
  simpa [add_sub_cancel] using h

private lemma indep_weight_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (e : Finset V) :
    0 ≤ ∏ v : V, if v ∈ e then p v else 1 - p v :=
  Finset.prod_nonneg fun v _ ↦ by
    split_ifs
    · exact (hp v).1
    · linarith [(hp v).2]

/-- Independent Bernoulli infection prior on `Finset V`: each vertex `v` is infected
independently with probability `p v ∈ [0, 1]`. -/
noncomputable def indepInfectionPMF (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    PMF (Finset V) :=
  PMF.ofFintype
    (fun e : Finset V ↦ ENNReal.ofReal (∏ v : V, if v ∈ e then p v else 1 - p v))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ indep_weight_nonneg hp e,
        sum_indep_weights_eq_one, ENNReal.ofReal_one])

/-- Evaluation of `indepInfectionPMF` in `ℝ`. -/
@[simp] lemma indepInfectionPMF_toReal (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (e : Finset V) :
    (indepInfectionPMF p hp e).toReal = ∏ v : V, if v ∈ e then p v else 1 - p v := by
  simp [indepInfectionPMF, ENNReal.toReal_ofReal (indep_weight_nonneg hp e)]

private lemma sum_indep_mem_eq (p : V → ℝ) (v₀ : V) :
    ∑ e : Finset V, (if v₀ ∈ e then ∏ v : V, if v ∈ e then p v else 1 - p v else 0) = p v₀ := by
  let s : Finset V := Finset.univ.erase v₀
  have hbi : ∑ e : Finset V, (if v₀ ∈ e then ∏ v : V, if v ∈ e then p v else 1 - p v else 0) =
      ∑ t ∈ s.powerset, p v₀ * ∏ v ∈ s, (if v ∈ t then p v else 1 - p v) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ ↦ e.erase v₀) ?_ ?_ ?_ ?_
    · intro e _
      exact Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : v₀ ∈ e₁ := (Finset.mem_filter.mp he₁).2
      have h2 : v₀ ∈ e₂ := (Finset.mem_filter.mp he₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro t ht
      refine ⟨insert v₀ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
        ?_⟩
      have hnot : v₀ ∉ t := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp ht h)).1 rfl
      exact Finset.erase_insert hnot
    · intro e he
      have hv₀ : v₀ ∈ e := (Finset.mem_filter.mp he).2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
      simp only [hv₀, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      simp [Finset.mem_erase, hne]
  rw [hbi, ← Finset.mul_sum, sum_powerset_ite_prod]
  simp [add_sub_cancel]

private lemma sum_indep_notMem_eq (p : V → ℝ) (v₀ : V) :
    ∑ e : Finset V, (if v₀ ∉ e then ∏ v : V, if v ∈ e then p v else 1 - p v else 0) =
      1 - p v₀ := by
  have hsum := sum_indep_weights_eq_one p
  have hmem := sum_indep_mem_eq p v₀
  have hsplit : ∑ e : Finset V, (∏ v : V, if v ∈ e then p v else 1 - p v) =
      (∑ e : Finset V, if v₀ ∈ e then ∏ v : V, if v ∈ e then p v else 1 - p v else 0) +
      ∑ e : Finset V, if v₀ ∉ e then ∏ v : V, if v ∈ e then p v else 1 - p v else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by by_cases h : v₀ ∈ e <;> simp [h]
  linarith

/-- Under `indepInfectionPMF p hp`, the marginal infection probability of `v` is `p v`. -/
@[simp] theorem nodeInfectionProb_indepInfectionPMF (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (v : V) : nodeInfectionProb (indepInfectionPMF p hp) v = p v := by
  rw [nodeInfectionProb_def]
  simp_rw [indepInfectionPMF_toReal]
  exact sum_indep_mem_eq p v

/-- Under `indepInfectionPMF p hp`, the expected number of infections is `∑ v, p v`. -/
@[simp] theorem expectedInfections_indepInfectionPMF (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    expectedInfections (indepInfectionPMF p hp) = ∑ v : V, p v := by
  rw [expectedInfections_def]
  simp_rw [nodeInfectionProb_indepInfectionPMF]

/-- Exact base-2 Shannon entropy of an independent Bernoulli prior:
$H_2(\mathcal{D}) = \sum_{v \in V} h_2(p_v) / \ln 2$. -/
theorem pmfEntropyBase_indepInfectionPMF (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (indepInfectionPMF p hp) =
      ∑ v : V, Real.binEntropy (p v) / Real.log 2 := by
  rw [InformationTheory.pmfEntropyBase_def, ← Finset.sum_div]
  congr 1
  simp_rw [indepInfectionPMF_toReal]
  let w : Finset V → ℝ := fun e ↦ ∏ v : V, if v ∈ e then p v else 1 - p v
  have hterm : ∀ e : Finset V,
      Real.negMulLog (w e) =
        ∑ v : V, -(w e * Real.log (if v ∈ e then p v else 1 - p v)) := fun e ↦ by
    by_cases hw : w e = 0
    · simp [hw]
    · have hne : ∀ v ∈ (Finset.univ : Finset V), (if v ∈ e then p v else 1 - p v) ≠ 0 := by
        intro v _ hv
        exact hw (Finset.prod_eq_zero (Finset.mem_univ v) hv)
      rw [Real.negMulLog_def]
      dsimp only
      have hlog : Real.log (w e) = ∑ v : V, Real.log (if v ∈ e then p v else 1 - p v) :=
        Real.log_prod hne
      rw [hlog, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp_rw [show ∀ e : Finset V, (∏ v : V, if v ∈ e then p v else 1 - p v) = w e from fun _ ↦ rfl]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsplit : ∑ e : Finset V, -(w e * Real.log (if v ∈ e then p v else 1 - p v)) =
      (∑ e : Finset V, if v ∈ e then -(w e * Real.log (p v)) else 0) +
      ∑ e : Finset V, if v ∉ e then -(w e * Real.log (1 - p v)) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by by_cases hv : v ∈ e <;> simp [hv]
  rw [hsplit]
  have h1 : (∑ e : Finset V, if v ∈ e then -(w e * Real.log (p v)) else 0) =
      Real.negMulLog (p v) := by
    have : (∑ e : Finset V, if v ∈ e then -(w e * Real.log (p v)) else 0) =
        -(∑ e : Finset V, if v ∈ e then w e else 0) * Real.log (p v) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by by_cases hv : v ∈ e <;> simp [hv]
    rw [this, sum_indep_mem_eq p v, Real.negMulLog_def]
  have h2 : (∑ e : Finset V, if v ∉ e then -(w e * Real.log (1 - p v)) else 0) =
      Real.negMulLog (1 - p v) := by
    have : (∑ e : Finset V, if v ∉ e then -(w e * Real.log (1 - p v)) else 0) =
        -(∑ e : Finset V, if v ∉ e then w e else 0) * Real.log (1 - p v) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by by_cases hv : v ∈ e <;> simp [hv]
    rw [this, sum_indep_notMem_eq p v, Real.negMulLog_def]
  rw [h1, h2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

end IndepPrior

section CommunityHelpers

variable {V : Type*} [DecidableEq V]

/-- Single-community infection weight for subset `S` inside community `F`. -/
private def commFactor (q p : ℝ) (F S : Finset V) : ℝ :=
  if (S ∩ F).Nonempty then
    q * p ^ (S ∩ F).card * (1 - p) ^ (F.card - (S ∩ F).card)
  else
    1 - q + q * (1 - p) ^ F.card

private lemma commFactor_nonneg {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F S : Finset V) : 0 ≤ commFactor q p F S := by
  unfold commFactor
  split_ifs
  · exact mul_nonneg (mul_nonneg hq0 (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
  · exact add_nonneg (by linarith) (mul_nonneg hq0 (pow_nonneg (by linarith) _))

private lemma sum_commFactor_powerset (q p : ℝ) (F : Finset V) :
    ∑ T ∈ F.powerset, commFactor q p F T = 1 := by
  have hite : ∀ T ∈ F.powerset, commFactor q p F T =
      (if T = ∅ then 1 - q else 0) +
        q * (∏ v ∈ F, if v ∈ T then p else 1 - p) := fun T hT ↦ by
    have hTF : T ⊆ F := Finset.mem_powerset.mp hT
    have hinter : T ∩ F = T := Finset.inter_eq_left.mpr hTF
    have hprod : (∏ v ∈ F, if v ∈ T then p else 1 - p) =
        p ^ T.card * (1 - p) ^ (F.card - T.card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not F (· ∈ T) (fun v ↦ if v ∈ T then p else 1 - p)]
      have hf : F.filter (· ∈ T) = T := by
        ext v; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTF h, h⟩⟩
      have hg : F.filter (· ∉ T) = F \ T := by ext v; simp [Finset.mem_sdiff]
      have h1 : ∏ v ∈ F.filter (· ∈ T), (if v ∈ T then p else 1 - p) = p ^ T.card := by
        calc
          ∏ v ∈ F.filter (· ∈ T), (if v ∈ T then p else 1 - p)
              = ∏ _v ∈ F.filter (· ∈ T), p :=
            Finset.prod_congr rfl fun v hv ↦ by simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]
          _ = p ^ T.card := by rw [hf, Finset.prod_const]
      have h2 : ∏ v ∈ F.filter (· ∉ T), (if v ∈ T then p else 1 - p) =
          (1 - p) ^ (F.card - T.card) := by
        calc
          ∏ v ∈ F.filter (· ∉ T), (if v ∈ T then p else 1 - p)
              = ∏ _v ∈ F.filter (· ∉ T), (1 - p) :=
            Finset.prod_congr rfl fun v hv ↦ by simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]
          _ = (1 - p) ^ (F.card - T.card) := by
            rw [hg, Finset.prod_const, Finset.card_sdiff_of_subset hTF]
      rw [h1, h2]
    unfold commFactor
    rw [hinter, hprod]
    by_cases hne : T.Nonempty
    · simp only [hne, hne.ne_empty, ↓reduceIte, zero_add]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; simp
  rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_powerset_ite_prod]
  have hempty : ∑ T ∈ F.powerset, (if T = ∅ then (1 - q : ℝ) else 0) = 1 - q := by
    rw [Finset.sum_ite_eq']
    simp
  rw [hempty]
  simp [add_sub_cancel]

private lemma sum_commFactor_mem_powerset (q p : ℝ) (F : Finset V) {v₀ : V} (hv₀ : v₀ ∈ F) :
    ∑ T ∈ F.powerset, (if v₀ ∈ T then commFactor q p F T else 0) = q * p := by
  let F' : Finset V := F.erase v₀
  have hstep : ∑ T ∈ F.powerset, (if v₀ ∈ T then commFactor q p F T else 0) =
      ∑ U ∈ F'.powerset, q * p * (∏ v ∈ F', if v ∈ U then p else 1 - p) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun T _ ↦ T.erase v₀) ?_ ?_ ?_ ?_
    · intro T hT
      have hTF : T ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      exact Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hTF (Finset.mem_erase.mp hx).2⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
    · intro U hU
      have hUF' : U ⊆ F' := Finset.mem_powerset.mp hU
      have hnot : v₀ ∉ U := fun h ↦ (Finset.mem_erase.mp (hUF' h)).1 rfl
      refine ⟨insert v₀ U, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv₀ (hUF'.trans (Finset.erase_subset _ _))),
          Finset.mem_insert_self _ _⟩, Finset.erase_insert hnot⟩
    · intro T hT
      have hTF : T ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hvT : v₀ ∈ T := (Finset.mem_filter.mp hT).2
      have hneT : T.Nonempty := ⟨v₀, hvT⟩
      have hinter : T ∩ F = T := Finset.inter_eq_left.mpr hTF
      unfold commFactor
      rw [hinter]
      simp only [hneT, ↓reduceIte]
      have hprod : (∏ v ∈ F, if v ∈ T then p else 1 - p) =
          p ^ T.card * (1 - p) ^ (F.card - T.card) := by
        rw [← Finset.prod_filter_mul_prod_filter_not F (· ∈ T)
          (fun v ↦ if v ∈ T then p else 1 - p)]
        have hf : F.filter (· ∈ T) = T := by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTF h, h⟩⟩
        have hg : F.filter (· ∉ T) = F \ T := by ext v; simp [Finset.mem_sdiff]
        have h1 : ∏ v ∈ F.filter (· ∈ T), (if v ∈ T then p else 1 - p) = p ^ T.card := by
          calc
            ∏ v ∈ F.filter (· ∈ T), (if v ∈ T then p else 1 - p)
                = ∏ _v ∈ F.filter (· ∈ T), p :=
              Finset.prod_congr rfl fun v hv ↦ by
                simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]
            _ = p ^ T.card := by rw [hf, Finset.prod_const]
        have h2 : ∏ v ∈ F.filter (· ∉ T), (if v ∈ T then p else 1 - p) =
            (1 - p) ^ (F.card - T.card) := by
          calc
            ∏ v ∈ F.filter (· ∉ T), (if v ∈ T then p else 1 - p)
                = ∏ _v ∈ F.filter (· ∉ T), (1 - p) :=
              Finset.prod_congr rfl fun v hv ↦ by
                simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]
            _ = (1 - p) ^ (F.card - T.card) := by
              rw [hg, Finset.prod_const, Finset.card_sdiff_of_subset hTF]
        rw [h1, h2]
      rw [mul_assoc q, ← hprod, ← Finset.mul_prod_erase F _ hv₀]
      simp only [hvT, ↓reduceIte]
      rw [← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne' : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      simp [Finset.mem_erase, hne']
  rw [hstep, ← Finset.mul_sum, sum_powerset_ite_prod]
  simp [add_sub_cancel]

end CommunityHelpers

section CommunityPrior

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

private lemma sum_finset_partition_prod (comm : V → ι) (f : ι → Finset V → ℝ) :
    ∑ e : Finset V, (∏ j : ι, f j (e ∩ Finset.univ.filter (comm · = j))) =
      ∏ j : ι, ∑ T ∈ (Finset.univ.filter (comm · = j)).powerset, f j T := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij
    (fun (e : Finset V) _ ↦ fun j _ ↦ e ∩ Finset.univ.filter (comm · = j))
    ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_pi.mpr fun j _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro e₁ _ e₂ _ heq
    ext v
    have hv := congrFun (congrFun heq (comm v)) (Finset.mem_univ (comm v))
    have hmem : ∀ e : Finset V, v ∈ e ∩ Finset.univ.filter (comm · = comm v) ↔ v ∈ e := fun e ↦ by
      simp
    rw [← hmem e₁, ← hmem e₂, hv]
  · intro g hg
    have hg' := Finset.mem_pi.mp hg
    refine ⟨Finset.univ.biUnion fun j ↦ g j (Finset.mem_univ j), Finset.mem_univ _, ?_⟩
    funext j _
    ext v
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, hvk⟩, hcv⟩
      have hck : comm v = k :=
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (hg' k (Finset.mem_univ k)) hvk)).2
      exact (hck.symm.trans hcv) ▸ hvk
    · intro hvj
      exact ⟨⟨j, hvj⟩,
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (hg' j (Finset.mem_univ j)) hvj)).2⟩
  · intro e _
    exact (Finset.prod_attach (Finset.univ : Finset ι)
      (fun j ↦ f j (e ∩ Finset.univ.filter (comm · = j)))).symm

/-- Community-structured infection prior on `Finset V` partitioned by `comm : V → ι`:
community `j` is infected independently with probability `q j`, and each vertex in an infected
community `j` is independently infected with probability `p j`. -/
noncomputable def communityInfectionPMF (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) : PMF (Finset V) :=
  PMF.ofFintype
    (fun e : Finset V ↦
      ENNReal.ofReal (∏ j : ι, commFactor (q j) (p j) (Finset.univ.filter (comm · = j)) e))
    (by
      have hnonneg : ∀ e : Finset V,
          0 ≤ ∏ j : ι, commFactor (q j) (p j) (Finset.univ.filter (comm · = j)) e := fun e ↦
        Finset.prod_nonneg fun j _ ↦
          commFactor_nonneg (hq j).1 (hq j).2 (hp j).1 (hp j).2 _ _
      rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hnonneg e]
      have heq : ∀ e : Finset V,
          (∏ j : ι, commFactor (q j) (p j) (Finset.univ.filter (comm · = j)) e) =
          ∏ j : ι, commFactor (q j) (p j) (Finset.univ.filter (comm · = j))
            (e ∩ Finset.univ.filter (comm · = j)) := fun e ↦
        Finset.prod_congr rfl fun j _ ↦ by
          simp only [commFactor, Finset.inter_assoc, Finset.inter_self]
      simp_rw [heq]
      rw [sum_finset_partition_prod comm]
      simp_rw [sum_commFactor_powerset]
      simp)

/-- Evaluation of `communityInfectionPMF` in `ℝ≥0∞`. -/
lemma communityInfectionPMF_apply (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (e : Finset V) :
    communityInfectionPMF comm q p hq hp e = ENNReal.ofReal (∏ j : ι,
      let F := Finset.univ.filter (comm · = j)
      if (e ∩ F).Nonempty then q j * p j ^ (e ∩ F).card * (1 - p j) ^ (F.card - (e ∩ F).card)
      else 1 - q j + q j * (1 - p j) ^ F.card) := by
  rw [communityInfectionPMF, PMF.ofFintype_apply]; rfl

/-- Closed-form probability mass formula for `communityInfectionPMF`. -/
@[simp] theorem communityInfectionPMF_toReal (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (e : Finset V) :
    (communityInfectionPMF comm q p hq hp e).toReal =
      ∏ j : ι,
        let F := Finset.univ.filter (comm · = j)
        if (e ∩ F).Nonempty then q j * p j ^ (e ∩ F).card * (1 - p j) ^ (F.card - (e ∩ F).card)
        else 1 - q j + q j * (1 - p j) ^ F.card := by
  have hnonneg : 0 ≤ ∏ j : ι, commFactor (q j) (p j) (Finset.univ.filter (comm · = j)) e :=
    Finset.prod_nonneg fun j _ ↦ commFactor_nonneg (hq j).1 (hq j).2 (hp j).1 (hp j).2 _ _
  rw [communityInfectionPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnonneg]
  rfl

/-- Under `communityInfectionPMF`, each vertex `v` in community `j = comm v` has marginal
infection probability `q (comm v) * p (comm v)`. -/
theorem nodeInfectionProb_communityInfectionPMF (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (v₀ : V) :
    nodeInfectionProb (communityInfectionPMF comm q p hq hp) v₀ = q (comm v₀) * p (comm v₀) := by
  rw [nodeInfectionProb_def]
  let f : ι → Finset V → ℝ := fun j T ↦
    if j = comm v₀ then
      if v₀ ∈ T then commFactor (q j) (p j) (Finset.univ.filter (comm · = j)) T else 0
    else
      commFactor (q j) (p j) (Finset.univ.filter (comm · = j)) T
  have heq : ∀ e : Finset V,
      (if v₀ ∈ e then (communityInfectionPMF comm q p hq hp e).toReal else 0) =
        ∏ j : ι, f j (e ∩ Finset.univ.filter (comm · = j)) := fun e ↦ by
    rw [communityInfectionPMF_toReal]
    by_cases hv : v₀ ∈ e
    · simp only [hv, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = comm v₀
      · subst hj
        have hmem : v₀ ∈ e ∩ Finset.univ.filter (comm · = comm v₀) :=
          Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        simp only [f, ↓reduceIte, hmem, commFactor, Finset.inter_assoc, Finset.inter_self]
      · simp only [f, hj, ↓reduceIte, commFactor, Finset.inter_assoc, Finset.inter_self]
    · simp only [hv, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (comm v₀)) ?_
      have hnot : v₀ ∉ e ∩ Finset.univ.filter (comm · = comm v₀) := fun h ↦
        hv (Finset.mem_inter.mp h).1
      simp only [f, ↓reduceIte, hnot]
  simp_rw [heq]
  rw [sum_finset_partition_prod comm f]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (comm v₀))]
  have hhead : ∑ T ∈ (Finset.univ.filter (comm · = comm v₀)).powerset, f (comm v₀) T =
      q (comm v₀) * p (comm v₀) := by
    simp only [f, ↓reduceIte]
    exact sum_commFactor_mem_powerset (q (comm v₀)) (p (comm v₀)) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have htail : ∏ j ∈ Finset.univ.erase (comm v₀),
      ∑ T ∈ (Finset.univ.filter (comm · = j)).powerset, f j T = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne : j ≠ comm v₀ := (Finset.mem_erase.mp hj).1
    simp only [f, hne, ↓reduceIte]
    exact sum_commFactor_powerset (q j) (p j) _
  rw [hhead, htail, mul_one]

/-- Expected number of infections under `communityInfectionPMF`:
$\mu = \sum_{j} q_j |F_j| p_j$. -/
theorem expectedInfections_communityInfectionPMF (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    expectedInfections (communityInfectionPMF comm q p hq hp) =
      ∑ j : ι, q j * ((Finset.univ.filter (comm · = j)).card : ℝ) * p j := by
  rw [expectedInfections_def]
  simp_rw [nodeInfectionProb_communityInfectionPMF]
  rw [← Finset.sum_fiberwise_of_maps_to (g := comm) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ i ∈ Finset.univ.filter (comm · = j), q (comm i) * p (comm i) =
      ∑ _i ∈ Finset.univ.filter (comm · = j), q j * p j :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]; ring

end CommunityPrior

/-! ### Non-vacuity witness -/

/-- Non-degenerate 5-vertex correlated hypergraph prior witnessing strict correlation and
exact marginal/weight identities. -/
theorem exists_correlated_hypergraph_prior_witness :
    ∃ (𝒟 : PMF (Finset (Fin 5))),
      nodeInfectionProb 𝒟 0 = 1 / 2 ∧
      nodeInfectionProb 𝒟 1 = 3 / 10 ∧
      expectedInfections 𝒟 = 23 / 10 ∧
      subsetWeight 𝒟 ({0, 1, 2, 4} : Finset (Fin 5)) = 1 / 2 := by
  let e₁ : Finset (Fin 5) := {0, 1, 2}
  let e₂ : Finset (Fin 5) := {0, 4}
  let e₃ : Finset (Fin 5) := {3, 4}
  let w : Finset (Fin 5) → ℝ := fun e ↦
    if e = e₁ then 3 / 10 else if e = e₂ then 1 / 5 else if e = e₃ then 1 / 2 else 0
  have h12 : e₁ ≠ e₂ := by decide
  have h13 : e₁ ≠ e₃ := by decide
  have h23 : e₂ ≠ e₃ := by decide
  have hw_nn : ∀ e, 0 ≤ w e := fun e ↦ by
    dsimp only [w]; split_ifs <;> norm_num
  have hw_sum : ∑ e : Finset (Fin 5), w e = 1 := by
    have hsupp : ∀ e ∈ (Finset.univ : Finset (Finset (Fin 5))),
        e ∉ ({e₁, e₂, e₃} : Finset (Finset (Fin 5))) → w e = 0 := by
      intro e _ he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [w, he.1, he.2.1, he.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ {e₁, e₂, e₃}) hsupp]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp only [w, ↓reduceIte, h12.symm, h13.symm, h23.symm]
    norm_num
  let 𝒟 : PMF (Finset (Fin 5)) := PMF.ofFintype (fun e ↦ ENNReal.ofReal (w e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hw_nn e, hw_sum, ENNReal.ofReal_one])
  have h𝒟 : ∀ e, (𝒟 e).toReal = w e := fun e ↦ by
    simp [𝒟, ENNReal.toReal_ofReal (hw_nn e)]
  have hsum_f : ∀ f : Finset (Fin 5) → ℝ,
      (∀ e, e ∉ ({e₁, e₂, e₃} : Finset (Finset (Fin 5))) → f e = 0) →
      ∑ e : Finset (Fin 5), f e = f e₁ + f e₂ + f e₃ := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ {e₁, e₂, e₃}) (fun e _ h ↦ hf e h),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, add_assoc]
  refine ⟨𝒟, ?_, ?_, ?_, ?_⟩
  · rw [nodeInfectionProb_def]
    simp_rw [h𝒟]
    rw [hsum_f _ (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [w, he.1, he.2.1, he.2.2])]
    have m1 : (0 : Fin 5) ∈ e₁ := by decide
    have m2 : (0 : Fin 5) ∈ e₂ := by decide
    have m3 : (0 : Fin 5) ∉ e₃ := by decide
    simp only [m1, m2, m3, ↓reduceIte, w, h12.symm]
    norm_num
  · rw [nodeInfectionProb_def]
    simp_rw [h𝒟]
    rw [hsum_f _ (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [w, he.1, he.2.1, he.2.2])]
    have m1 : (1 : Fin 5) ∈ e₁ := by decide
    have m2 : (1 : Fin 5) ∉ e₂ := by decide
    have m3 : (1 : Fin 5) ∉ e₃ := by decide
    simp only [m1, m2, m3, ↓reduceIte, w]
    norm_num
  · rw [expectedInfections_eq_sum_card]
    simp_rw [h𝒟]
    rw [hsum_f _ (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [w, he.1, he.2.1, he.2.2])]
    have c1 : e₁.card = 3 := by decide
    have c2 : e₂.card = 2 := by decide
    have c3 : e₃.card = 2 := by decide
    simp only [c1, c2, c3, w, ↓reduceIte, h12.symm, h13.symm, h23.symm]
    norm_num
  · rw [subsetWeight_def]
    simp_rw [h𝒟]
    rw [hsum_f _ (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [w, he.1, he.2.1, he.2.2])]
    have s1 : e₁ ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    have s2 : e₂ ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    have s3 : ¬ e₃ ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    simp only [s1, s2, s3, ↓reduceIte, w, h12.symm]
    norm_num

end ProbabilityTheory
