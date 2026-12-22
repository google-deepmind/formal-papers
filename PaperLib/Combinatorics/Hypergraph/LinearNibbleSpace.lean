module

public import PaperLib.Combinatorics.Hypergraph.LinearNibbleStep
public import PaperLib.Probability.Concentration.FiniteDoobFreedman

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combined Nibble Space, Marginals, and Local Supports

This module constructs the combined edge-selection and vertex-thinning probability space for a
single randomized nibble step on a finite linear `k`-uniform hypergraph `H : UniformHypergraph k V`,
proves vertex survival and incident-degree expectation identities, and establishes local support
determinacy and overlap-degree bounds for the Lovász Local Lemma.

## Main declarations

- `PaperLib.Combinatorics.Hypergraph.nibbleWeight`, `isProbWeight_nibbleWeight`, `nibbleMatching`,
  `nibbleMatching_subset`, `nibbleMatching_pairwiseDisjoint`, `nibbleSurvivingVertices`,
  `nibbleThinnedVertices`, `card_nibbleSurvivingVertices_add_thinned`,
  `nibbleIncidentAfter`, `degree_induce_eq_card_nibbleIncidentAfter`.
- `PaperLib.Combinatorics.Hypergraph.sum_configWeight_nibbleWeight_mul`,
  `PaperLib.Combinatorics.Hypergraph.weightedPiProb_nibbleSurvivingVertex_eq`,
  `PaperLib.Combinatorics.Hypergraph.weightedPiProb_nibbleThinnedCoin_eq`,
  `PaperLib.Combinatorics.Hypergraph.sum_configWeight_card_nibbleIncidentAfter_eq`.
- `PaperLib.Combinatorics.Hypergraph.nibbleOneNbrVerts`, `nibbleDirectEdges`, `nibbleSurvSupport`,
  `nibbleBadSupport`, `nibbleSurvSupport_subset_nibbleBadSupport`,
  `mem_nibbleSurvivingVertices_local`, `nibbleThinnedCoin_local`, `nibbleIncidentAfter_local`,
  `card_nibbleOneNbrVerts_le`, `card_nibbleDirectEdges_le`, `card_nibbleBadSupport_le`,
  `card_filter_not_disjoint_nibbleBadSupport_le`.

## Formalization notes

None.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Metric.NaorNeiman PaperLib.Metric.NaorNeiman ProbabilityTheory TauCeti
open TauCeti.UniformHypergraph

namespace PaperLib.Combinatorics.Hypergraph

/-! ### 1. Combined Nibble Space and Vertex Partition -/

section NibbleWeightDefs

variable {k : ℕ} {V : Type*}

/-- Product coordinate weight on `↥H.edges ⊕ V → Bool`: each hyperedge `e` is selected with
probability `p`, and each vertex `v` survives thinning with `thinSurviveProb H p mStar v`. -/
noncomputable def nibbleWeight [DecidableEq V] (H : UniformHypergraph k V) (p mStar : ℝ) :
    ↥H.edges ⊕ V → Bool → ℝ :=
  Sum.elim (edgeBernoulliWeight H p) (fun v ↦ boolProbWeight (thinSurviveProb H p mStar v))

/-- Evaluation of `nibbleWeight H p mStar` on an edge coordinate `Sum.inl e`. -/
@[simp] lemma nibbleWeight_apply_inl [DecidableEq V] (H : UniformHypergraph k V) (p mStar : ℝ)
    (e : ↥H.edges) (b : Bool) :
    nibbleWeight H p mStar (Sum.inl e) b = edgeBernoulliWeight H p e b := by rfl

/-- Evaluation of `nibbleWeight H p mStar` on a vertex coordinate `Sum.inr v`. -/
@[simp] lemma nibbleWeight_apply_inr [DecidableEq V] (H : UniformHypergraph k V) (p mStar : ℝ)
    (v : V) (b : Bool) :
    nibbleWeight H p mStar (Sum.inr v) b = boolProbWeight (thinSurviveProb H p mStar v) b := by rfl

/-- When `0 ≤ p ≤ 1` and `0 ≤ thinSurviveProb H p mStar v ≤ 1` for all `v`, `nibbleWeight` is a
valid product probability weight family. -/
theorem isProbWeight_nibbleWeight [DecidableEq V] (H : UniformHypergraph k V)
    {p mStar : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs0 : ∀ v : V, 0 ≤ thinSurviveProb H p mStar v)
    (hs1 : ∀ v : V, thinSurviveProb H p mStar v ≤ 1) :
    IsProbWeight (nibbleWeight H p mStar) := by
  have he := isProbWeight_edgeBernoulliWeight H hp0 hp1
  have hv := isProbWeight_boolProbWeight hs0 hs1
  exact ⟨fun x b ↦ by cases x with | inl e => simpa using he.1 e b | inr v => simpa using hv.1 v b,
    fun x ↦ by cases x <;> simp⟩

/-- The isolated matching selected by the edge coordinates of `f : ↥H.edges ⊕ V → Bool`. -/
@[expose] def nibbleMatching [DecidableEq V] (H : UniformHypergraph k V)
    (f : ↥H.edges ⊕ V → Bool) :
    Finset (Finset V) := isolatedMatching H (fun e ↦ f (Sum.inl e))

/-- Every hyperedge in `nibbleMatching H f` belongs to `H.edges`. -/
theorem nibbleMatching_subset [DecidableEq V] (H : UniformHypergraph k V)
    (f : ↥H.edges ⊕ V → Bool) : nibbleMatching H f ⊆ H.edges :=
  isolatedMatching_subset H (fun e ↦ f (Sum.inl e))

/-- Distinct hyperedges in `nibbleMatching H f` are pairwise disjoint. -/
theorem nibbleMatching_pairwiseDisjoint [DecidableEq V] (H : UniformHypergraph k V)
    (f : ↥H.edges ⊕ V → Bool) : (nibbleMatching H f : Set (Finset V)).PairwiseDisjoint id :=
  isolatedMatching_pairwiseDisjoint H (fun e ↦ f (Sum.inl e))

end NibbleWeightDefs

section NibbleSpace

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices surviving the nibble step: neither covered by `nibbleMatching H f` nor dropped
by the thinning coin `f (Sum.inr v)`. -/
def nibbleSurvivingVertices (H : UniformHypergraph k V) (f : ↥H.edges ⊕ V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ (nibbleMatching H f).biUnion id ∧ f (Sum.inr v) = true

/-- Membership characterization of `PaperLib.Combinatorics.Hypergraph.nibbleSurvivingVertices`. -/
@[simp] theorem mem_nibbleSurvivingVertices_iff {H : UniformHypergraph k V}
    {f : ↥H.edges ⊕ V → Bool} {v : V} :
    v ∈ nibbleSurvivingVertices H f ↔
      v ∉ (nibbleMatching H f).biUnion id ∧ f (Sum.inr v) = true := by
  simp [nibbleSurvivingVertices]

/-- The unmatched vertices dropped by the thinning coin (`f (Sum.inr v) = false`). -/
def nibbleThinnedVertices (H : UniformHypergraph k V) (f : ↥H.edges ⊕ V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ (nibbleMatching H f).biUnion id ∧ f (Sum.inr v) = false

/-- Membership characterization of `PaperLib.Combinatorics.Hypergraph.nibbleThinnedVertices`. -/
@[simp] theorem mem_nibbleThinnedVertices_iff {H : UniformHypergraph k V}
    {f : ↥H.edges ⊕ V → Bool} {v : V} :
    v ∈ nibbleThinnedVertices H f ↔
      v ∉ (nibbleMatching H f).biUnion id ∧ f (Sum.inr v) = false := by
  simp [nibbleThinnedVertices]

/-- Surviving vertices are disjoint from the vertices covered by `nibbleMatching H f`. -/
theorem disjoint_nibbleSurvivingVertices_nibbleMatching (H : UniformHypergraph k V)
    (f : ↥H.edges ⊕ V → Bool) :
    Disjoint (nibbleSurvivingVertices H f) ((nibbleMatching H f).biUnion id) :=
  Finset.disjoint_left.mpr fun _ hv ↦ (mem_nibbleSurvivingVertices_iff.mp hv).1

/-- Thinned vertices are disjoint from the vertices covered by `nibbleMatching H f`. -/
theorem disjoint_nibbleThinnedVertices_nibbleMatching (H : UniformHypergraph k V)
    (f : ↥H.edges ⊕ V → Bool) :
    Disjoint (nibbleThinnedVertices H f) ((nibbleMatching H f).biUnion id) :=
  Finset.disjoint_left.mpr fun _ hv ↦ (mem_nibbleThinnedVertices_iff.mp hv).1

/-- Surviving vertices and thinned vertices are disjoint. -/
theorem disjoint_nibbleSurvivingVertices_nibbleThinnedVertices (H : UniformHypergraph k V)
    (f : ↥H.edges ⊕ V → Bool) :
    Disjoint (nibbleSurvivingVertices H f) (nibbleThinnedVertices H f) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have ha := (mem_nibbleSurvivingVertices_iff.mp h₁).2
    have hb := (mem_nibbleThinnedVertices_iff.mp h₂).2
    rw [ha] at hb; cases hb

/-- Vertex partition identity: the unmatched vertex count `|V| - k * |nibbleMatching H f|` splits
as the sum of surviving and thinned vertex counts. -/
theorem card_nibbleSurvivingVertices_add_thinned (H : UniformHypergraph k V)
    (f : ↥H.edges ⊕ V → Bool) :
    (Fintype.card V : ℝ) - (k : ℝ) * (#(nibbleMatching H f) : ℝ) =
      (#(nibbleSurvivingVertices H f) : ℝ) + (#(nibbleThinnedVertices H f) : ℝ) := by
  have hM := nibbleMatching_subset H f; have hdisj := nibbleMatching_pairwiseDisjoint H f
  have hpart : Finset.univ \ (nibbleMatching H f).biUnion id =
      nibbleSurvivingVertices H f ∪ nibbleThinnedVertices H f := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      mem_nibbleSurvivingVertices_iff, mem_nibbleThinnedVertices_iff]
    cases f (Sum.inr v) <;> simp
  have hnat : Fintype.card V - k * #(nibbleMatching H f) =
      #(nibbleSurvivingVertices H f) + #(nibbleThinnedVertices H f) := by
    rw [← card_sdiff_biUnion_of_pairwiseDisjoint hM hdisj, hpart,
      Finset.card_union_of_disjoint (disjoint_nibbleSurvivingVertices_nibbleThinnedVertices H f)]
  have hcast : ((Fintype.card V - k * #(nibbleMatching H f) : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - (k : ℝ) * (#(nibbleMatching H f) : ℝ) := by
    rw [Nat.cast_sub (mul_card_le_card_of_pairwiseDisjoint hM hdisj), Nat.cast_mul]
  rw [← hcast, hnat, Nat.cast_add]

/-- Every thinned vertex has `f (Sum.inr v) = false`. -/
theorem card_nibbleThinnedVertices_le (H : UniformHypergraph k V) (f : ↥H.edges ⊕ V → Bool) :
    #(nibbleThinnedVertices H f) ≤ #(Finset.univ.filter fun v : V ↦ f (Sum.inr v) = false) :=
  Finset.card_le_card fun _ hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_nibbleThinnedVertices_iff.mp hv).2⟩

/-- Hyperedges incident to `v` whose remaining vertices `e.erase v` all survive the nibble step. -/
def nibbleIncidentAfter (H : UniformHypergraph k V) (v : V) (f : ↥H.edges ⊕ V → Bool) :
    Finset (Finset V) :=
  (H.incEdges v).filter fun e ↦ ∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f

/-- Membership characterization of `PaperLib.Combinatorics.Hypergraph.nibbleIncidentAfter`. -/
theorem mem_nibbleIncidentAfter_iff {H : UniformHypergraph k V} {v : V}
    {f : ↥H.edges ⊕ V → Bool} {e : Finset V} :
    e ∈ nibbleIncidentAfter H v f ↔
      e ∈ H.incEdges v ∧ ∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f := by
  simp [nibbleIncidentAfter]

/-- When `v` survives the nibble step, its degree in the induced subhypergraph on surviving vertices
equals `#(nibbleIncidentAfter H v f)`. -/
theorem degree_induce_eq_card_nibbleIncidentAfter (H : UniformHypergraph k V) {v : V}
    {f : ↥H.edges ⊕ V → Bool} (hv : v ∈ nibbleSurvivingVertices H f) :
    (H.induce (nibbleSurvivingVertices H f)).degree v = #(nibbleIncidentAfter H v f) := by
  rw [degree_def]; congr 1; ext e
  simp only [mem_incEdges_iff, mem_induce_edges_iff, mem_nibbleIncidentAfter_iff]
  refine ⟨fun ⟨⟨he, hsub⟩, hve⟩ ↦ ⟨⟨he, hve⟩, fun u hu ↦ hsub (Finset.erase_subset v e hu)⟩,
    fun ⟨⟨he, hve⟩, hall⟩ ↦ ⟨⟨he, fun u hu ↦ ?_⟩, hve⟩⟩
  exact if huv : u = v then huv ▸ hv else hall u (Finset.mem_erase.mpr ⟨huv, hu⟩)

end NibbleSpace

/-! ### 2. Marginals and Expectation via `edgeSurviveExpect` -/

section MarginalsAndExpectation

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma prod_ite_one_zero {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∏ u ∈ s, if P u then (1 : ℝ) else 0) = if ∀ u ∈ s, P u then 1 else 0 := by
  by_cases h : ∀ u ∈ s, P u
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
    exact Finset.prod_eq_one fun u hu ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (h u hu))
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)]
    push Not at h; rcases h with ⟨u, hu, hPu⟩
    exact Finset.prod_eq_zero hu (ite_eq_right_iff.mpr fun hp ↦ False.elim (hPu hp))

/-- Product factorization of expectation under `nibbleWeight H p mStar` into edge-selection and
vertex-thinning expectations. -/
theorem sum_configWeight_nibbleWeight_mul (H : UniformHypergraph k V) (p mStar : ℝ)
    (G : (↥H.edges → Bool) → ℝ) (R : (V → Bool) → ℝ) :
    (∑ f : ↥H.edges ⊕ V → Bool, configWeight (nibbleWeight H p mStar) f *
        (G (fun e ↦ f (Sum.inl e)) * R (fun u ↦ f (Sum.inr u)))) =
      (∑ ω : ↥H.edges → Bool, configWeight (edgeBernoulliWeight H p) ω * G ω) *
      (∑ τ : V → Bool,
        configWeight (fun u ↦ boolProbWeight (thinSurviveProb H p mStar u)) τ * R τ) := by
  let equiv := Equiv.sumArrowEquivProdArrow ↥H.edges V Bool
  rw [← Fintype.sum_equiv equiv.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hcw : configWeight (nibbleWeight H p mStar) (equiv.symm (ω, τ)) =
      configWeight (edgeBernoulliWeight H p) ω *
      configWeight (fun u ↦ boolProbWeight (thinSurviveProb H p mStar u)) τ := by
    simp only [configWeight_apply, Fintype.prod_sum_type]; congr 1
  rw [hcw]; change _ * (G ω * R τ) = _; ring

/-- Under `nibbleWeight H p mStar`, every vertex `v` with `matchedVertexProb H p v ≠ 1` survives
with marginal probability `1 - mStar`. -/
theorem weightedPiProb_nibbleSurvivingVertex_eq {H : UniformHypergraph k V} {p mStar : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs0 : ∀ u : V, 0 ≤ thinSurviveProb H p mStar u)
    (hs1 : ∀ u : V, thinSurviveProb H p mStar u ≤ 1)
    (v : V) (hm_ne : matchedVertexProb H p v ≠ 1) :
    weightedPiProb (nibbleWeight H p mStar) (fun f ↦ v ∈ nibbleSurvivingVertices H f) =
      1 - mStar := by
  classical
  have hw := isProbWeight_nibbleWeight H hp0 hp1 hs0 hs1
  let A : Finset (↥H.edges ⊕ V) := Finset.univ.image Sum.inl
  have hindep : weightedPiProb (nibbleWeight H p mStar)
      (fun f ↦ v ∈ nibbleSurvivingVertices H f) =
      weightedPiProb (nibbleWeight H p mStar) (fun f ↦ v ∉ (nibbleMatching H f).biUnion id) *
      weightedPiProb (nibbleWeight H p mStar) (fun f ↦ f (Sum.inr v) = true) := by
    rw [weightedPiProb_congr (fun _ ↦ mem_nibbleSurvivingVertices_iff)]
    refine weightedPiProb_and_eq_mul_of_disjoint_support hw A _ _ (fun f g hfg ↦ ?_)
      (fun f g h ↦ by rw [h (Sum.inr v) (by simp [A])])
    have heq : (fun e : ↥H.edges ↦ f (Sum.inl e)) = (fun e : ↥H.edges ↦ g (Sum.inl e)) :=
      funext fun e ↦ hfg (Sum.inl e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    simp only [nibbleMatching, heq]
  have hP1 : weightedPiProb (nibbleWeight H p mStar)
      (fun f ↦ v ∉ (nibbleMatching H f).biUnion id) = 1 - matchedVertexProb H p v := by
    have hna := weightedPiProb_not_and (nibbleWeight H p mStar)
      (fun f ↦ v ∈ (nibbleMatching H f).biUnion id) (fun _ ↦ True)
    rw [weightedPiProb_true hw] at hna
    have htau1 : (∑ τ : V → Bool,
        configWeight (fun u ↦ boolProbWeight (thinSurviveProb H p mStar u)) τ * (1 : ℝ)) = 1 := by
      simpa [weightedPiProb_eq] using weightedPiProb_true (isProbWeight_boolProbWeight hs0 hs1)
    have hsum := sum_configWeight_nibbleWeight_mul H p mStar
      (fun ω ↦ if v ∈ (isolatedMatching H ω).biUnion id then (1 : ℝ) else 0) (fun _ ↦ 1)
    have hL : weightedPiProb (nibbleWeight H p mStar)
        (fun f ↦ v ∈ (nibbleMatching H f).biUnion id) =
        ∑ f : ↥H.edges ⊕ V → Bool, configWeight (nibbleWeight H p mStar) f *
          ((if v ∈ (isolatedMatching H (fun e ↦ f (Sum.inl e))).biUnion id
            then (1 : ℝ) else 0) * 1) := by
      rw [weightedPiProb_eq_sum_mul]; simp only [mul_one, nibbleMatching]
      exact Finset.sum_congr rfl fun _ _ ↦ by congr 2
    have hω : (∑ ω : ↥H.edges → Bool, configWeight (edgeBernoulliWeight H p) ω *
        (if v ∈ (isolatedMatching H ω).biUnion id then (1 : ℝ) else 0)) =
        matchedVertexProb H p v := by
      rw [← weightedPiProb_mem_biUnion_isolatedMatching_eq hp0 hp1 v, weightedPiProb_eq_sum_mul]
    rw [show weightedPiProb (nibbleWeight H p mStar)
        (fun f ↦ v ∉ (nibbleMatching H f).biUnion id) =
        1 - weightedPiProb (nibbleWeight H p mStar)
          (fun f ↦ v ∈ (nibbleMatching H f).biUnion id) by simpa using hna,
      hL, hsum, htau1, mul_one, hω]
  have hP2 : weightedPiProb (nibbleWeight H p mStar) (fun f ↦ f (Sum.inr v) = true) =
      thinSurviveProb H p mStar v := by
    rw [weightedPiProb_coord hw (Sum.inr v) (fun b ↦ b = true)]
    simp
  rw [hindep, hP1, hP2, one_sub_matchedVertexProb_mul_thinSurviveProb H p mStar v hm_ne]

/-- Under `nibbleWeight H p mStar`, vertex `v` loses its thinning coin (`f (Sum.inr v) = false`)
with marginal probability `1 - thinSurviveProb H p mStar v`. -/
theorem weightedPiProb_nibbleThinnedCoin_eq {H : UniformHypergraph k V} {p mStar : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs0 : ∀ u : V, 0 ≤ thinSurviveProb H p mStar u)
    (hs1 : ∀ u : V, thinSurviveProb H p mStar u ≤ 1) (v : V) :
    weightedPiProb (nibbleWeight H p mStar) (fun f ↦ f (Sum.inr v) = false) =
      1 - thinSurviveProb H p mStar v := by
  have hw := isProbWeight_nibbleWeight H hp0 hp1 hs0 hs1
  rw [weightedPiProb_coord hw (Sum.inr v) (fun b ↦ b = false)]
  simp

/-- Exact expectation identity relating `#(nibbleIncidentAfter H v f)` under `nibbleWeight` to
`∑ e ∈ H.incEdges v, edgeSurviveExpect H p mStar (e.erase v)`. -/
theorem sum_configWeight_card_nibbleIncidentAfter_eq (H : UniformHypergraph k V)
    (p mStar : ℝ) (v : V) :
    ∑ f : ↥H.edges ⊕ V → Bool,
        configWeight (nibbleWeight H p mStar) f * (#(nibbleIncidentAfter H v f) : ℝ) =
      ∑ e ∈ H.incEdges v, edgeSurviveExpect H p mStar (e.erase v) := by
  classical
  let G : Finset V → (↥H.edges → Bool) → ℝ := fun S ω ↦
    if ∀ u ∈ S, u ∉ (isolatedMatching H ω).biUnion id then 1 else 0
  let R : Finset V → (V → Bool) → ℝ := fun S τ ↦ if ∀ u ∈ S, τ u = true then 1 else 0
  have hcard : ∀ f : ↥H.edges ⊕ V → Bool, (#(nibbleIncidentAfter H v f) : ℝ) =
      ∑ e ∈ H.incEdges v, G (e.erase v) (fun g ↦ f (Sum.inl g)) *
        R (e.erase v) (fun u ↦ f (Sum.inr u)) := fun f ↦ by
    rw [nibbleIncidentAfter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; dsimp only [G, R]
    have hiff : (∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f) ↔
        (∀ u ∈ e.erase v, u ∉ (isolatedMatching H fun g ↦ f (Sum.inl g)).biUnion id) ∧
          (∀ u ∈ e.erase v, f (Sum.inr u) = true) := by
      simp only [mem_nibbleSurvivingVertices_iff, nibbleMatching, forall_and]
    by_cases h1 : ∀ u ∈ e.erase v, u ∉ (isolatedMatching H fun g ↦ f (Sum.inl g)).biUnion id <;>
      by_cases h2 : ∀ u ∈ e.erase v, f (Sum.inr u) = true
    · have hL : ∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f := hiff.mpr ⟨h1, h2⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hL),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2)]; norm_num
    · have hL : ¬ ∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f := fun h ↦ h2 (hiff.mp h).2
      rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hL hp),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
        ite_eq_right_iff.mpr fun hp ↦ False.elim (h2 hp)]; norm_num
    · have hL : ¬ ∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f := fun h ↦ h1 (hiff.mp h).1
      rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hL hp),
        ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp)]; norm_num
    · have hL : ¬ ∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f := fun h ↦ h1 (hiff.mp h).1
      rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hL hp),
        ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp)]; norm_num
  simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have htau : (∑ τ : V → Bool,
      configWeight (fun u ↦ boolProbWeight (thinSurviveProb H p mStar u)) τ * R (e.erase v) τ) =
      ∏ u ∈ e.erase v, thinSurviveProb H p mStar u := by
    let g : V → Bool → ℝ := fun u b ↦ boolProbWeight (thinSurviveProb H p mStar u) b *
      (if u ∈ e.erase v then (if b = true then 1 else 0) else 1)
    have hrew : ∀ τ : V → Bool,
        configWeight (fun u ↦ boolProbWeight (thinSurviveProb H p mStar u)) τ * R (e.erase v) τ =
          ∏ u : V, g u (τ u) := fun τ ↦ by
      have hpi : R (e.erase v) τ = ∏ u : V,
          (if u ∈ e.erase v then (if τ u = true then (1 : ℝ) else 0) else 1) := by
        dsimp only [R]; rw [Finset.prod_ite_mem, Finset.univ_inter, prod_ite_one_zero]
        split_ifs <;> rfl
      rw [configWeight_apply, hpi, ← Finset.prod_mul_distrib]
    simp_rw [hrew, ← Fintype.prod_sum]
    have hcoord : ∀ u : V, (∑ b : Bool, g u b) =
        if u ∈ e.erase v then thinSurviveProb H p mStar u else 1 := fun u ↦ by
      by_cases hu : u ∈ e.erase v
      · simp only [g, hu, ↓reduceIte, Fintype.sum_bool, boolProbWeight_apply, Bool.false_eq_true]
        ring
      · simp only [g, hu, ↓reduceIte, mul_one, Fintype.sum_bool, boolProbWeight_apply,
          Bool.false_eq_true]
        ring
    simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter]
  rw [sum_configWeight_nibbleWeight_mul H p mStar (G (e.erase v)) (R (e.erase v)),
    htau, edgeSurviveExpect_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [mul_assoc]; congr 1; dsimp only [G]
  by_cases h : ∀ u ∈ e.erase v, u ∉ (isolatedMatching H ω).biUnion id
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h), one_mul]
    exact Finset.prod_congr rfl fun u hu ↦
      (ite_eq_right_iff.mpr fun hm ↦ False.elim (h u hu hm)).symm
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp), zero_mul]
    push Not at h
    obtain ⟨u, hu, huB⟩ := h
    symm
    exact Finset.prod_eq_zero hu (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn huB))

end MarginalsAndExpectation

/-! ### 3. Local Supports and Overlap Degree -/

section LocalSupports

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Vertices adjacent to `v` in `H` (union of `e.erase v` over edges incident to `v`). -/
def nibbleOneNbrVerts (H : UniformHypergraph k V) (v : V) : Finset V :=
  (H.incEdges v).biUnion (·.erase v)

/-- Membership characterization of `PaperLib.Combinatorics.Hypergraph.nibbleOneNbrVerts`. -/
theorem mem_nibbleOneNbrVerts_iff {H : UniformHypergraph k V} {v u : V} :
    u ∈ nibbleOneNbrVerts H v ↔ ∃ e ∈ H.incEdges v, u ∈ e.erase v := by
  simp [nibbleOneNbrVerts]

/-- Hyperedges meeting `nibbleOneNbrVerts H v` (equivalently, meeting `e.erase v` for some
`e ∈ H.incEdges v`). -/
def nibbleDirectEdges (H : UniformHypergraph k V) (v : V) : Finset ↥H.edges :=
  Finset.univ.filter fun e₀ : ↥H.edges ↦ ∃ e ∈ H.incEdges v, ¬ Disjoint (e.erase v) e₀.val

/-- Membership characterization of `PaperLib.Combinatorics.Hypergraph.nibbleDirectEdges`. -/
theorem mem_nibbleDirectEdges_iff {H : UniformHypergraph k V} {v : V}
    {e₀ : ↥H.edges} :
    e₀ ∈ nibbleDirectEdges H v ↔ ∃ e ∈ H.incEdges v, ¬ Disjoint (e.erase v) e₀.val := by
  simp [nibbleDirectEdges]

/-- Local coordinate support determining whether vertex `v` survives the nibble step. -/
def nibbleSurvSupport (H : UniformHypergraph k V) (v : V) : Finset (↥H.edges ⊕ V) :=
  insert (Sum.inr v)
    ((Finset.univ.filter fun e' : ↥H.edges ↦
      ∃ g ∈ Finset.univ.filter (fun g : ↥H.edges ↦ v ∈ g.val),
        e' = g ∨ ¬ Disjoint g.val e'.val).image Sum.inl)

/-- Local coordinate support governing the degree-after-nibble event at vertex `v`. -/
def nibbleBadSupport (H : UniformHypergraph k V) (v : V) : Finset (↥H.edges ⊕ V) :=
  insert (Sum.inr v)
    (((nibbleOneNbrVerts H v).image Sum.inr) ∪
      ((Finset.univ.filter fun e' : ↥H.edges ↦
        ∃ g ∈ nibbleDirectEdges H v, e' = g ∨ ¬ Disjoint g.val e'.val).image Sum.inl))

/-- Vertex coordinate `Sum.inr v` belongs to `nibbleBadSupport H v`. -/
@[simp] theorem mem_nibbleBadSupport_self (H : UniformHypergraph k V) (v : V) :
    Sum.inr v ∈ nibbleBadSupport H v := by
  rw [nibbleBadSupport]; exact Finset.mem_insert_self _ _

/-- When `2 ≤ k`, `nibbleSurvSupport H v ⊆ nibbleBadSupport H v`. -/
theorem nibbleSurvSupport_subset_nibbleBadSupport (H : UniformHypergraph k V) (hk2 : 2 ≤ k)
    (v : V) : nibbleSurvSupport H v ⊆ nibbleBadSupport H v := by
  classical
  intro a ha
  rw [nibbleSurvSupport, Finset.mem_insert] at ha
  rw [nibbleBadSupport, Finset.mem_insert]
  rcases ha with rfl | ha_img
  · exact Or.inl rfl
  · rcases Finset.mem_image.mp ha_img with ⟨e', he', rfl⟩
    refine Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e', ?_, rfl⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
    rcases he' with ⟨g, hvg, hge⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hvg, H.edge_card g.val g.property]; omega)
    exact ⟨g, mem_nibbleDirectEdges_iff.mpr ⟨g.val, mem_incEdges_iff.mpr ⟨g.property, hvg⟩,
      Finset.not_disjoint_iff.mpr ⟨u, hu, Finset.erase_subset v g.val hu⟩⟩, hge⟩

private lemma mem_biUnion_nibbleMatching_iff_of_agree (H : UniformHypergraph k V)
    {f f' : ↥H.edges ⊕ V → Bool} {u : V}
    (he : ∀ e : ↥H.edges, u ∈ e.val → f (Sum.inl e) = f' (Sum.inl e))
    (hconf : ∀ e f₀ : ↥H.edges, u ∈ e.val → ¬ Disjoint e.val f₀.val →
        f (Sum.inl f₀) = f' (Sum.inl f₀)) :
    u ∈ (nibbleMatching H f).biUnion id ↔ u ∈ (nibbleMatching H f').biUnion id := by
  simp only [Finset.mem_biUnion, id_eq, nibbleMatching, mem_isolatedMatching_iff]
  constructor <;> rintro ⟨e, ⟨h1, h2, h3⟩, hu⟩
  · refine ⟨e, ⟨h1, he ⟨e, h1⟩ hu ▸ h2, fun f₀ hf₀ hnd ↦ ?_⟩, hu⟩
    rw [← hconf ⟨e, h1⟩ f₀ hu hnd]; exact h3 f₀ hf₀ hnd
  · refine ⟨e, ⟨h1, (he ⟨e, h1⟩ hu).symm ▸ h2, fun f₀ hf₀ hnd ↦ ?_⟩, hu⟩
    rw [hconf ⟨e, h1⟩ f₀ hu hnd]; exact h3 f₀ hf₀ hnd

/-- Locality of `v ∈ nibbleSurvivingVertices H f` on `nibbleSurvSupport H v`. -/
theorem mem_nibbleSurvivingVertices_local [Fintype V] (H : UniformHypergraph k V) (v : V)
    {f f' : ↥H.edges ⊕ V → Bool} (hfg : ∀ a ∈ nibbleSurvSupport H v, f a = f' a) :
    v ∈ nibbleSurvivingVertices H f ↔ v ∈ nibbleSurvivingVertices H f' := by
  have hcoin : f (Sum.inr v) = f' (Sum.inr v) :=
    hfg (Sum.inr v) (by rw [nibbleSurvSupport]; exact Finset.mem_insert_self _ _)
  have hmem : ∀ (e f₀ : ↥H.edges), v ∈ e.val → (f₀ = e ∨ ¬ Disjoint e.val f₀.val) →
      Sum.inl f₀ ∈ nibbleSurvSupport H v := fun e f₀ hve hor ↦ by
    rw [nibbleSurvSupport, Finset.mem_insert]
    exact Or.inr (Finset.mem_image.mpr ⟨f₀, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨e, hve, hor⟩, rfl⟩)
  have hmatch := mem_biUnion_nibbleMatching_iff_of_agree H
    (fun e hve ↦ hfg _ (hmem e e hve (Or.inl rfl)))
    (fun e f₀ hve hnd ↦ hfg _ (hmem e f₀ hve (Or.inr hnd)))
  simp only [mem_nibbleSurvivingVertices_iff, hmatch, hcoin]

omit [DecidableEq V] in
/-- Locality of the vertex thinning coin `f (Sum.inr v) = false` on `{Sum.inr v}` (and hence on
`nibbleBadSupport H v`). -/
theorem nibbleThinnedCoin_local (H : UniformHypergraph k V) (v : V)
    {f f' : ↥H.edges ⊕ V → Bool} (hfg : ∀ a ∈ ({Sum.inr v} : Finset (↥H.edges ⊕ V)), f a = f' a) :
    f (Sum.inr v) = false ↔ f' (Sum.inr v) = false := by
  rw [hfg (Sum.inr v) (Finset.mem_singleton_self _)]

/-- Locality of `nibbleIncidentAfter H v f` on `nibbleBadSupport H v`. -/
theorem nibbleIncidentAfter_local [Fintype V] (H : UniformHypergraph k V) (v : V)
    {f f' : ↥H.edges ⊕ V → Bool} (hfg : ∀ a ∈ nibbleBadSupport H v, f a = f' a) :
    nibbleIncidentAfter H v f = nibbleIncidentAfter H v f' := by
  ext e; simp only [mem_nibbleIncidentAfter_iff]
  refine and_congr_right fun he_inc ↦ forall₂_congr fun u hu_er ↦ ?_
  have hcoin : f (Sum.inr u) = f' (Sum.inr u) := hfg (Sum.inr u) (by
    rw [nibbleBadSupport, Finset.mem_insert]
    exact Or.inr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (mem_nibbleOneNbrVerts_iff.mpr ⟨e, he_inc, hu_er⟩))))
  have hmem : ∀ (g f₀ : ↥H.edges), u ∈ g.val → (f₀ = g ∨ ¬ Disjoint g.val f₀.val) →
      Sum.inl f₀ ∈ nibbleBadSupport H v := fun g f₀ hug hor ↦ by
    rw [nibbleBadSupport, Finset.mem_insert]
    refine Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f₀, ?_, rfl⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨g, mem_nibbleDirectEdges_iff.mpr
      ⟨e, he_inc, Finset.not_disjoint_iff.mpr ⟨u, hu_er, hug⟩⟩, hor⟩
  have hmatch := mem_biUnion_nibbleMatching_iff_of_agree H
    (fun g hug ↦ hfg _ (hmem g g hug (Or.inl rfl)))
    (fun g f₀ hug hnd ↦ hfg _ (hmem g f₀ hug (Or.inr hnd)))
  simp only [mem_nibbleSurvivingVertices_iff, hmatch, hcoin]

private lemma card_incEdgesSub_eq_degree (H : UniformHypergraph k V) (u : V) :
    #(Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.val) = H.degree u := by
  have himg : (Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.val).image Subtype.val =
      H.incEdges u := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_incEdges_iff]
    exact ⟨fun ⟨f, hf, heq⟩ ↦ heq ▸ ⟨f.property, hf⟩, fun ⟨hx, hu⟩ ↦ ⟨⟨x, hx⟩, hu, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, degree_def]

/-- Upper bound on `#(nibbleOneNbrVerts H v)` when all vertex degrees are at most `M_deg`. -/
theorem card_nibbleOneNbrVerts_le (H : UniformHypergraph k V) {M_deg : ℕ}
    (hdeg : ∀ u : V, H.degree u ≤ M_deg) (v : V) : #(nibbleOneNbrVerts H v) ≤ k * M_deg := by
  rw [nibbleOneNbrVerts]
  calc _ ≤ ∑ e ∈ H.incEdges v, #(e.erase v) := Finset.card_biUnion_le
    _ ≤ H.degree v * k := (Finset.sum_le_sum fun e he ↦ (Finset.card_le_card
          (Finset.erase_subset v e)).trans_eq (H.edge_card e (mem_incEdges_iff.mp he).1)).trans_eq
          (by rw [Finset.sum_const, ← degree_def, smul_eq_mul])
    _ ≤ M_deg * k := Nat.mul_le_mul_right k (hdeg v)
    _ = k * M_deg := mul_comm _ _

/-- Upper bound on `#(nibbleDirectEdges H v)` when all vertex degrees are at most `M_deg`. -/
theorem card_nibbleDirectEdges_le (H : UniformHypergraph k V) {M_deg : ℕ}
    (hdeg : ∀ u : V, H.degree u ≤ M_deg) (v : V) : #(nibbleDirectEdges H v) ≤ k * M_deg ^ 2 := by
  let inc : V → Finset ↥H.edges := fun z ↦ Finset.univ.filter fun e : ↥H.edges ↦ z ∈ e.val
  have hsub : nibbleDirectEdges H v ⊆ (nibbleOneNbrVerts H v).biUnion inc := fun e₀ he₀ ↦ by
    rcases mem_nibbleDirectEdges_iff.mp he₀ with ⟨e, he_inc, hnd⟩
    obtain ⟨z, hz_er, hz_e₀⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr ⟨z, mem_nibbleOneNbrVerts_iff.mpr ⟨e, he_inc, hz_er⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_e₀⟩⟩
  calc _ ≤ #((nibbleOneNbrVerts H v).biUnion inc) := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ nibbleOneNbrVerts H v, #(inc z) := Finset.card_biUnion_le
    _ ≤ #(nibbleOneNbrVerts H v) * M_deg := (Finset.sum_le_sum fun z _ ↦
          (card_incEdgesSub_eq_degree H z).le.trans (hdeg z)).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul])
    _ ≤ (k * M_deg) * M_deg := Nat.mul_le_mul_right M_deg (card_nibbleOneNbrVerts_le H hdeg v)
    _ = k * M_deg ^ 2 := by ring

private lemma incEdges_empty_of_zero_or_deg_zero (H : UniformHypergraph k V) {M_deg : ℕ}
    (hdeg : ∀ u : V, H.degree u ≤ M_deg) (h0 : k = 0 ∨ M_deg = 0) (w : V) :
    H.incEdges w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro e he
  rcases mem_incEdges_iff.mp he with ⟨he_edges, hw⟩
  rcases h0 with rfl | rfl
  · have hpos := Finset.card_pos.mpr ⟨w, hw⟩; rw [H.edge_card e he_edges] at hpos; omega
  · have := degree_def H w ▸ Finset.card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he_edges, hw⟩⟩
    have := hdeg w; omega

private lemma card_edgeStar_le (H : UniformHypergraph k V) {M_deg : ℕ}
    (hdeg : ∀ u : V, H.degree u ≤ M_deg) (hk1 : 1 ≤ k) (hM1 : 1 ≤ M_deg) (g : ↥H.edges) :
    #(insert g (g.val.biUnion fun u ↦ Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.val)) ≤
      2 * k * M_deg := by
  have h2 : #(g.val.biUnion fun u ↦ Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.val) ≤ k * M_deg :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ ↦
      (card_incEdgesSub_eq_degree H u).le.trans (hdeg u)).trans_eq
      (by rw [Finset.sum_const, H.edge_card g.val g.property, smul_eq_mul]))
  have h1km : 1 ≤ k * M_deg := Nat.mul_le_mul hk1 hM1
  exact (Finset.card_insert_le _ _).trans (by rw [mul_assoc]; omega)

private lemma card_nibbleBadEdges_le (H : UniformHypergraph k V) {M_deg : ℕ}
    (hdeg : ∀ u : V, H.degree u ≤ M_deg) (v : V) :
    #(Finset.univ.filter fun e' : ↥H.edges ↦
      ∃ g ∈ nibbleDirectEdges H v, e' = g ∨ ¬ Disjoint g.val e'.val) ≤ 2 * k ^ 2 * M_deg ^ 3 := by
  by_cases h0 : k = 0 ∨ M_deg = 0
  · have hemp : nibbleDirectEdges H v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e₀ he₀ ↦ by
      rcases mem_nibbleDirectEdges_iff.mp he₀ with ⟨e, he_inc, _⟩
      rw [incEdges_empty_of_zero_or_deg_zero H hdeg h0 v] at he_inc; simp at he_inc
    simp [hemp]
  · push Not at h0
    let star : ↥H.edges → Finset ↥H.edges := fun g ↦
      insert g (g.val.biUnion fun u ↦ Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.val)
    have hsub : (Finset.univ.filter fun e' : ↥H.edges ↦
        ∃ g ∈ nibbleDirectEdges H v, e' = g ∨ ¬ Disjoint g.val e'.val) ⊆
        (nibbleDirectEdges H v).biUnion star := fun e' he' ↦ by
      rcases (Finset.mem_filter.mp he').2 with ⟨g, hg, rfl | hnd⟩
      · exact Finset.mem_biUnion.mpr ⟨e', hg, Finset.mem_insert_self _ _⟩
      · obtain ⟨u, hug, hue'⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨u, hug, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue'⟩⟩)⟩
    calc _ ≤ #((nibbleDirectEdges H v).biUnion star) := Finset.card_le_card hsub
      _ ≤ ∑ g ∈ nibbleDirectEdges H v, #(star g) := Finset.card_biUnion_le
      _ ≤ #(nibbleDirectEdges H v) * (2 * k * M_deg) := (Finset.sum_le_sum fun g _ ↦
            card_edgeStar_le H hdeg (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2) g).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])
      _ ≤ (k * M_deg ^ 2) * (2 * k * M_deg) :=
            Nat.mul_le_mul_right _ (card_nibbleDirectEdges_le H hdeg v)
      _ = 2 * k ^ 2 * M_deg ^ 3 := by ring

/-- Upper bound on `#(nibbleBadSupport H v)` when all vertex degrees are at most `M_deg`. -/
theorem card_nibbleBadSupport_le (H : UniformHypergraph k V) {M_deg : ℕ}
    (hdeg : ∀ u : V, H.degree u ≤ M_deg) (v : V) :
    #(nibbleBadSupport H v) ≤ 1 + k * M_deg + 2 * k ^ 2 * M_deg ^ 3 := by
  rw [nibbleBadSupport]
  have h1 := Finset.card_insert_le (Sum.inr v : ↥H.edges ⊕ V)
    (((nibbleOneNbrVerts H v).image Sum.inr) ∪
      ((Finset.univ.filter fun e' : ↥H.edges ↦
        ∃ g ∈ nibbleDirectEdges H v, e' = g ∨ ¬ Disjoint g.val e'.val).image Sum.inl))
  have h2 := Finset.card_union_le ((nibbleOneNbrVerts H v).image (Sum.inr : V → ↥H.edges ⊕ V))
    ((Finset.univ.filter fun e' : ↥H.edges ↦
      ∃ g ∈ nibbleDirectEdges H v, e' = g ∨ ¬ Disjoint g.val e'.val).image Sum.inl)
  have h3 : #((nibbleOneNbrVerts H v).image (Sum.inr : V → ↥H.edges ⊕ V)) ≤ k * M_deg :=
    Finset.card_image_le.trans (card_nibbleOneNbrVerts_le H hdeg v)
  have h4 : #((Finset.univ.filter fun e' : ↥H.edges ↦
      ∃ g ∈ nibbleDirectEdges H v, e' = g ∨ ¬ Disjoint g.val e'.val).image
        (Sum.inl : ↥H.edges → ↥H.edges ⊕ V)) ≤ 2 * k ^ 2 * M_deg ^ 3 :=
    Finset.card_image_le.trans (card_nibbleBadEdges_le H hdeg v)
  omega

/-- Overlap bound for `nibbleBadSupport`: the number of vertices `w` whose `nibbleBadSupport H w`
intersects `nibbleBadSupport H v` is at most `64 * k ^ 5 * M_deg ^ 5 + 64 * k ^ 3 * M_deg ^ 3 + 1`
whenever every vertex has degree at most `M_deg`. -/
theorem card_filter_not_disjoint_nibbleBadSupport_le [Fintype V] (H : UniformHypergraph k V)
    {M_deg : ℕ} (hdeg : ∀ u : V, H.degree u ≤ M_deg) (v : V) :
    #(Finset.univ.filter fun w : V ↦ ¬ Disjoint (nibbleBadSupport H v) (nibbleBadSupport H w)) ≤
      64 * k ^ 5 * M_deg ^ 5 + 64 * k ^ 3 * M_deg ^ 3 + 1 := by
  by_cases h0 : k = 0 ∨ M_deg = 0
  · have hbad : ∀ w : V, nibbleBadSupport H w = {Sum.inr w} := fun w ↦ by
      simp [nibbleBadSupport, nibbleOneNbrVerts, nibbleDirectEdges,
        incEdges_empty_of_zero_or_deg_zero H hdeg h0 w]
    have hsub : (Finset.univ.filter fun w : V ↦
        ¬ Disjoint (nibbleBadSupport H v) (nibbleBadSupport H w)) ⊆ {v} := fun w hw ↦ by
      have hnd := (Finset.mem_filter.mp hw).2; rw [hbad v, hbad w] at hnd
      obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp hnd
      rw [Finset.mem_singleton] at ha1 ha2
      exact Finset.mem_singleton.mpr (Sum.inr.inj (ha2.symm.trans ha1))
    exact (Finset.card_le_card hsub).trans (by simp)
  · push Not at h0
    obtain ⟨hk1, hM1⟩ : 1 ≤ k ∧ 1 ≤ M_deg := ⟨Nat.pos_of_ne_zero h0.1, Nat.pos_of_ne_zero h0.2⟩
    let revSet : (↥H.edges ⊕ V) → Finset V := fun a ↦
      Finset.univ.filter fun w : V ↦ a ∈ nibbleBadSupport H w
    have hrev_inr : ∀ z : V, #(revSet (Sum.inr z)) ≤ 1 + k * M_deg := fun z ↦ by
      have hsub : revSet (Sum.inr z) ⊆ insert z ((H.incEdges z).biUnion id) := fun w hw ↦ by
        have hm := (Finset.mem_filter.mp hw).2
        rw [nibbleBadSupport, Finset.mem_insert, Finset.mem_union] at hm
        rcases hm with heq | hm | hm
        · exact Finset.mem_insert.mpr (Or.inl (Sum.inr.inj heq).symm)
        · rcases Finset.mem_image.mp hm with ⟨u, hu, hu_eq⟩
          rcases mem_nibbleOneNbrVerts_iff.mp (Sum.inr.inj hu_eq ▸ hu) with ⟨e, he_inc, hz_er⟩
          rcases mem_incEdges_iff.mp he_inc with ⟨he_edges, hw_e⟩
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, mem_incEdges_iff.mpr
            ⟨he_edges, Finset.erase_subset w e hz_er⟩, hw_e⟩)
        · rcases Finset.mem_image.mp hm with ⟨_, _, hf⟩; cases hf
      have hcu : #((H.incEdges z).biUnion id) ≤ k * M_deg :=
        Finset.card_biUnion_le.trans ((Finset.sum_congr rfl fun e he ↦ H.edge_card e
          (mem_incEdges_iff.mp he).1).le.trans (by
            rw [Finset.sum_const, ← degree_def, smul_eq_mul, mul_comm]
            exact Nat.mul_le_mul_left k (hdeg z)))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hrev_inl : ∀ e' : ↥H.edges, #(revSet (Sum.inl e')) ≤ 2 * k ^ 3 * M_deg ^ 2 := fun e' ↦ by
      let candG : Finset ↥H.edges :=
        insert e' (e'.val.biUnion fun u ↦ Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.val)
      let candE : ↥H.edges → Finset (Finset V) := fun g ↦ g.val.biUnion H.incEdges
      have hsub : revSet (Sum.inl e') ⊆ (candG.biUnion candE).biUnion id := fun w hw ↦ by
        have hm := (Finset.mem_filter.mp hw).2
        rw [nibbleBadSupport, Finset.mem_insert, Finset.mem_union] at hm
        rcases hm with heq | hm | hm
        · cases heq
        · rcases Finset.mem_image.mp hm with ⟨_, _, hf⟩; cases hf
        · rcases Finset.mem_image.mp hm with ⟨e'', he'', he''_eq⟩
          rcases (Finset.mem_filter.mp he'').2 with ⟨g, hg_dir, hge⟩
          have hg_cand : g ∈ candG := by
            rcases (Sum.inl.inj he''_eq) ▸ hge with rfl | hnd
            · exact Finset.mem_insert_self _ _
            · obtain ⟨y, hy_g, hy_e'⟩ := Finset.not_disjoint_iff.mp hnd
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨y, hy_e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_g⟩⟩)
          rcases mem_nibbleDirectEdges_iff.mp hg_dir with ⟨e, he_inc, hnd⟩
          obtain ⟨x, hx_er, hx_g⟩ := Finset.not_disjoint_iff.mp hnd
          rcases mem_incEdges_iff.mp he_inc with ⟨he_edges, hw_e⟩
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_biUnion.mpr ⟨g, hg_cand,
            Finset.mem_biUnion.mpr ⟨x, hx_g, mem_incEdges_iff.mpr
              ⟨he_edges, Finset.erase_subset w e hx_er⟩⟩⟩, hw_e⟩
      have hunionE : #(candG.biUnion candE) ≤ 2 * k ^ 2 * M_deg ^ 2 :=
        Finset.card_biUnion_le.trans (((Finset.sum_le_sum fun g _ ↦ Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun x _ ↦ degree_def H x ▸ hdeg x).trans_eq
            (by rw [Finset.sum_const, H.edge_card g.val g.property, smul_eq_mul]))).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])).trans
            ((Nat.mul_le_mul_right _ (card_edgeStar_le H hdeg hk1 hM1 e')).trans_eq (by ring)))
      have hcard_all : #((candG.biUnion candE).biUnion id) ≤ 2 * k ^ 3 * M_deg ^ 2 :=
        Finset.card_biUnion_le.trans (((Finset.sum_congr rfl fun e he ↦ by
          rcases Finset.mem_biUnion.mp he with ⟨_, _, he_g⟩
          rcases Finset.mem_biUnion.mp he_g with ⟨_, _, he_x⟩
          exact H.edge_card e (mem_incEdges_iff.mp he_x).1).le.trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])).trans
            ((Nat.mul_le_mul_right _ hunionE).trans_eq (by ring)))
      exact (Finset.card_le_card hsub).trans hcard_all
    let badE := Finset.univ.filter fun e' : ↥H.edges ↦
      ∃ g ∈ nibbleDirectEdges H v, e' = g ∨ ¬ Disjoint g.val e'.val
    have hcov : (Finset.univ.filter fun w : V ↦
        ¬ Disjoint (nibbleBadSupport H v) (nibbleBadSupport H w)) ⊆
        revSet (Sum.inr v) ∪ (nibbleOneNbrVerts H v).biUnion (fun u ↦ revSet (Sum.inr u)) ∪
          badE.biUnion (fun e' ↦ revSet (Sum.inl e')) := fun w hw ↦ by
      obtain ⟨a, hav, haw⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hw).2
      have hwr : w ∈ revSet a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩
      rw [nibbleBadSupport, Finset.mem_insert, Finset.mem_union] at hav
      rcases hav with rfl | hV | hE
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwr)
      · rcases Finset.mem_image.mp hV with ⟨u, hu, rfl⟩
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hwr⟩))
      · rcases Finset.mem_image.mp hE with ⟨e', he', rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e', he', hwr⟩)
    have hV_sum : #((nibbleOneNbrVerts H v).biUnion fun u ↦ revSet (Sum.inr u)) ≤
        (k * M_deg) * (1 + k * M_deg) :=
      Finset.card_biUnion_le.trans (((Finset.sum_le_sum fun u _ ↦ hrev_inr u).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])).trans
        (Nat.mul_le_mul_right _ (card_nibbleOneNbrVerts_le H hdeg v)))
    have hE_sum : #(badE.biUnion fun e' ↦ revSet (Sum.inl e')) ≤
        (2 * k ^ 2 * M_deg ^ 3) * (2 * k ^ 3 * M_deg ^ 2) :=
      Finset.card_biUnion_le.trans (((Finset.sum_le_sum fun e' _ ↦ hrev_inl e').trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])).trans
        (Nat.mul_le_mul_right _ (card_nibbleBadEdges_le H hdeg v)))
    have hkm2 : k * M_deg ≤ k ^ 3 * M_deg ^ 3 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) k) (Nat.le_self_pow (by decide) M_deg)
    have hkm3 : k ^ 2 * M_deg ^ 2 ≤ k ^ 3 * M_deg ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hk1 (by norm_num))
        (Nat.pow_le_pow_right hM1 (by norm_num))
    calc _ ≤ #(revSet (Sum.inr v) ∪ (nibbleOneNbrVerts H v).biUnion (fun u ↦ revSet (Sum.inr u)) ∪
            badE.biUnion (fun e' ↦ revSet (Sum.inl e'))) := Finset.card_le_card hcov
      _ ≤ #(revSet (Sum.inr v)) +
            #((nibbleOneNbrVerts H v).biUnion fun u ↦ revSet (Sum.inr u)) +
            #(badE.biUnion fun e' ↦ revSet (Sum.inl e')) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ (1 + k * M_deg) + (k * M_deg) * (1 + k * M_deg) +
            (2 * k ^ 2 * M_deg ^ 3) * (2 * k ^ 3 * M_deg ^ 2) :=
            Nat.add_le_add (Nat.add_le_add (hrev_inr v) hV_sum) hE_sum
      _ = 1 + 2 * (k * M_deg) + k ^ 2 * M_deg ^ 2 + 4 * (k ^ 5 * M_deg ^ 5) := by ring
      _ ≤ 64 * k ^ 5 * M_deg ^ 5 + 64 * k ^ 3 * M_deg ^ 3 + 1 := by nlinarith [hkm2, hkm3]

end LocalSupports

end PaperLib.Combinatorics.Hypergraph
