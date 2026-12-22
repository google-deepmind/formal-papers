module

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph

import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Delete

/-!
# Uniform Spanning Forests and the Kahn--Winkler Pairwise Negative Correlation Conjecture

This module develops the uniform spanning forest probability distribution on finite simple
graphs (`SimpleGraph V`) and finite multigraphs (`Graph α β`), states the canonical open
pairwise negative correlation conjectures of Kahn and Winkler (Kahn 2000; Pemantle 2000;
Grimmett--Winkler 2004) as domain `Prop` predicates, proves their universe-polymorphic
characterizations and multigraph-to-simple-graph reduction, and establishes unconditional edge
independence on forests (`pathGraph n`) together with strict negative correlation on the
triangle (`cycleGraph 3`) under standard Lean axioms.

## Main declarations

- `SimpleGraph.forestFinset`, `SimpleGraph.forestCount`, `SimpleGraph.forestEdgeCount`,
  `SimpleGraph.forestPairCount`: finite set of acyclic spanning subgraphs `F ≤ G`, total forest
  count, single-edge forest count, and edge-pair forest count, with isomorphism invariance
  (`SimpleGraph.Iso.forestCount_eq`, `SimpleGraph.Iso.forestEdgeCount_eq`,
  `SimpleGraph.Iso.forestPairCount_eq`).
- `SimpleGraph.uniformForestPMF`, `SimpleGraph.forestProb`, `SimpleGraph.forestJointProb`:
  canonical uniform probability mass function on `G.forestFinset` and marginal/joint
  edge-inclusion probabilities, bridged to `PMF.toOuterMeasure` and `MeasureTheory.Measure.real`
  (`SimpleGraph.toReal_toOuterMeasure_uniformForestPMF_edgeSet`,
  `SimpleGraph.toReal_toOuterMeasure_uniformForestPMF_pair`,
  `SimpleGraph.real_toMeasure_uniformForestPMF_edgeSet`,
  `SimpleGraph.real_toMeasure_uniformForestPMF_pair`).
- `SimpleGraph.ForestPairwiseNegCorrAt`, `SimpleGraph.ForestStrictPairwiseNegCorrAt`,
  `SimpleGraph.KahnWinklerConjecture`: pairwise negative correlation predicates on
  `SimpleGraph V`, integer cross-product characterizations, isomorphism invariance, and the
  Kahn--Winkler conjecture with universe-polymorphic characterization
  `SimpleGraph.kahnWinklerConjecture_iff`.
- `SimpleGraph.IsAcyclic.forestCount_eq_two_pow_ncard`,
  `SimpleGraph.IsAcyclic.forestProb_eq_half`,
  `SimpleGraph.IsAcyclic.forestJointProb_eq_quarter`,
  `SimpleGraph.IsAcyclic.forestPairwiseNegCorrAt`,
  `SimpleGraph.not_forestStrictPairwiseNegCorrAt_pathGraph_three`: Bernoulli(`1/2`) edge
  independence on acyclic graphs and tightness witness on `pathGraph 3`.
- `SimpleGraph.forestCount_cycleGraph_three`, `SimpleGraph.forestEdgeCount_cycleGraph_three`,
  `SimpleGraph.forestPairCount_cycleGraph_three`,
  `SimpleGraph.forestStrictPairwiseNegCorrAt_cycleGraph_three`: exact forest counts
  (`7`, `3`, `1`) and strict pairwise negative correlation (`7 < 9`) on `cycleGraph 3`.
- `Graph.forestSets`, `Graph.forestCount`, `Graph.forestProb`, `Graph.forestJointProb`,
  `Graph.ForestPairwiseNegCorrAt`, `Graph.KahnWinklerMultigraphConjecture`,
  `Graph.KahnWinklerMultigraphConjecture.kahnWinklerConjecture`: multigraph uniform forest
  correlation, universe-polymorphic characterization, agreement on `Graph.ofSimpleGraph`, and
  implication from the multigraph conjecture to `SimpleGraph.KahnWinklerConjecture`.

## References

* Anish Gupta, *Edges of the uniform random forest of $K_n$ are pairwise negatively correlated
  for every $n$*, arXiv:2609.26134 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal Graph

universe u v

namespace SimpleGraph

/-! ### 1. Finite Set of Spanning Forests and Edge-Inclusion Counts -/

section ForestCounts

variable {V W : Type*}

/-- Finite set of acyclic spanning subgraphs (forests) `F ≤ G` of a finite simple graph `G`. -/
noncomputable def forestFinset [Fintype V] (G : SimpleGraph V) : Finset (SimpleGraph V) :=
  (Set.toFinite {F : SimpleGraph V | F ≤ G ∧ F.IsAcyclic}).toFinset

/-- Unfolding identity for `SimpleGraph.forestFinset`. -/
theorem forestFinset_def [Fintype V] (G : SimpleGraph V) :
    G.forestFinset = (Set.toFinite {F : SimpleGraph V | F ≤ G ∧ F.IsAcyclic}).toFinset := by rfl

@[simp, grind =]
theorem mem_forestFinset_iff [Fintype V] {G F : SimpleGraph V} :
    F ∈ G.forestFinset ↔ F ≤ G ∧ F.IsAcyclic := by
  rw [forestFinset_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The empty spanning subgraph `⊥` is always a spanning forest of `G`. -/
theorem bot_mem_forestFinset [Fintype V] (G : SimpleGraph V) :
    (⊥ : SimpleGraph V) ∈ G.forestFinset :=
  mem_forestFinset_iff.mpr ⟨bot_le, isAcyclic_bot⟩

/-- Every finite simple graph has at least one spanning forest. -/
theorem forestFinset_nonempty [Fintype V] (G : SimpleGraph V) : G.forestFinset.Nonempty :=
  ⟨⊥, G.bot_mem_forestFinset⟩

/-- Total number of spanning forests `F ≤ G` of a finite simple graph `G`. -/
noncomputable def forestCount [Fintype V] (G : SimpleGraph V) : ℕ := G.forestFinset.card

/-- Unfolding identity for `SimpleGraph.forestCount`. -/
theorem forestCount_def [Fintype V] (G : SimpleGraph V) :
    G.forestCount = G.forestFinset.card := by rfl

/-- Every finite simple graph has strictly positive `forestCount`. -/
theorem forestCount_pos [Fintype V] (G : SimpleGraph V) : 0 < G.forestCount :=
  Finset.card_pos.mpr G.forestFinset_nonempty

/-- `G.forestCount` is never zero. -/
theorem forestCount_ne_zero [Fintype V] (G : SimpleGraph V) : G.forestCount ≠ 0 :=
  G.forestCount_pos.ne'

/-- The empty simple graph `⊥` has a unique spanning forest. -/
@[simp]
theorem forestCount_bot [Fintype V] : (⊥ : SimpleGraph V).forestCount = 1 := by
  have hEq : (⊥ : SimpleGraph V).forestFinset = {⊥} := by
    ext F; rw [mem_forestFinset_iff, Finset.mem_singleton, le_bot_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ isAcyclic_bot⟩⟩
  rw [forestCount_def, hEq, Finset.card_singleton]

/-- Number of spanning forests `F ≤ G` containing the unordered vertex pair `e`. -/
noncomputable def forestEdgeCount [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  (Set.toFinite {F : SimpleGraph V | F ∈ G.forestFinset ∧ e ∈ F.edgeSet}).toFinset.card

/-- Unfolding identity for `SimpleGraph.forestEdgeCount`. -/
theorem forestEdgeCount_def [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.forestEdgeCount e =
      (Set.toFinite
        {F : SimpleGraph V | F ∈ G.forestFinset ∧ e ∈ F.edgeSet}).toFinset.card := by rfl

/-- Filter-cardinality representation of `SimpleGraph.forestEdgeCount` for any decidability
instance. -/
theorem forestEdgeCount_eq_card_filter [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    [DecidablePred fun F : SimpleGraph V ↦ e ∈ F.edgeSet] :
    G.forestEdgeCount e = (G.forestFinset.filter fun F ↦ e ∈ F.edgeSet).card := by
  rw [forestEdgeCount_def]; congr 1; ext F; simp

/-- Number of spanning forests `F ≤ G` containing both unordered vertex pairs `e` and `f`. -/
noncomputable def forestPairCount [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) : ℕ :=
  (Set.toFinite
    {F : SimpleGraph V | F ∈ G.forestFinset ∧ e ∈ F.edgeSet ∧ f ∈ F.edgeSet}).toFinset.card

/-- Unfolding identity for `SimpleGraph.forestPairCount`. -/
theorem forestPairCount_def [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    G.forestPairCount e f =
      (Set.toFinite
        {F : SimpleGraph V |
          F ∈ G.forestFinset ∧ e ∈ F.edgeSet ∧ f ∈ F.edgeSet}).toFinset.card := by rfl

/-- Filter-cardinality representation of `SimpleGraph.forestPairCount` for any decidability
instance. -/
theorem forestPairCount_eq_card_filter [Fintype V] (G : SimpleGraph V) (e f : Sym2 V)
    [DecidablePred fun F : SimpleGraph V ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet] :
    G.forestPairCount e f =
      (G.forestFinset.filter fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet).card := by
  rw [forestPairCount_def]; congr 1; ext F; simp

/-- At most `G.forestCount` spanning forests of `G` contain `e`. -/
theorem forestEdgeCount_le_forestCount [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.forestEdgeCount e ≤ G.forestCount := by
  classical
  rw [forestEdgeCount_eq_card_filter, forestCount_def]
  exact Finset.card_filter_le _ _

/-- At most `G.forestEdgeCount e` spanning forests of `G` contain both `e` and `f`. -/
theorem forestPairCount_le_forestEdgeCount_left [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    G.forestPairCount e f ≤ G.forestEdgeCount e := by
  classical
  rw [forestPairCount_eq_card_filter, forestEdgeCount_eq_card_filter]
  exact Finset.card_le_card fun F hF ↦ by
    simp only [Finset.mem_filter] at hF ⊢; exact ⟨hF.1, hF.2.1⟩

/-- Symmetry of two-edge spanning forest counts. -/
theorem forestPairCount_comm [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    G.forestPairCount e f = G.forestPairCount f e := by
  classical
  rw [forestPairCount_eq_card_filter, forestPairCount_eq_card_filter]
  congr 1; ext F; simp [and_comm]

/-- Coinciding edges reduce `forestPairCount` to `forestEdgeCount`. -/
@[simp]
theorem forestPairCount_self [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.forestPairCount e e = G.forestEdgeCount e := by
  classical
  rw [forestPairCount_eq_card_filter, forestEdgeCount_eq_card_filter]
  congr 1; ext F; simp

/-- Non-edges of `G` belong to zero spanning forests of `G`. -/
theorem forestEdgeCount_eq_zero_of_notMem [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∉ G.edgeSet) : G.forestEdgeCount e = 0 := by
  classical
  rw [forestEdgeCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ hF heF ↦ he (edgeSet_mono (mem_forestFinset_iff.mp hF).1 heF)

/-- If `e ∉ G.edgeSet`, then zero spanning forests of `G` contain both `e` and `f`. -/
theorem forestPairCount_eq_zero_of_notMem_left [Fintype V] {G : SimpleGraph V} {e f : Sym2 V}
    (he : e ∉ G.edgeSet) : G.forestPairCount e f = 0 :=
  Nat.eq_zero_of_le_zero ((G.forestPairCount_le_forestEdgeCount_left e f).trans
    (forestEdgeCount_eq_zero_of_notMem he).le)

private lemma mem_edgeSet_comap_symm {e : V ≃ W} {F : SimpleGraph V} {a : Sym2 V} :
    Sym2.map e a ∈ (F.comap e.symm).edgeSet ↔ a ∈ F.edgeSet := by
  induction a with | mk u v => simp [mem_edgeSet]

private lemma comap_symm_comap_eq (e : V ≃ W) (K : SimpleGraph W) :
    (K.comap e).comap e.symm = K := by ext u v; simp

private lemma comap_comap_symm_eq (e : V ≃ W) (F : SimpleGraph V) :
    (F.comap e.symm).comap e = F := by ext u v; simp

private lemma comap_symm_inj (e : V ≃ W) {F₁ F₂ : SimpleGraph V}
    (h : F₁.comap e.symm = F₂.comap e.symm) : F₁ = F₂ := by
  rw [← comap_comap_symm_eq e F₁, h, comap_comap_symm_eq e F₂]

private lemma comap_symm_mem_forestFinset_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {F : SimpleGraph V} :
    F.comap φ.toEquiv.symm ∈ H.forestFinset ↔ F ∈ G.forestFinset := by
  rw [mem_forestFinset_iff, mem_forestFinset_iff]
  have hle : F.comap φ.toEquiv.symm ≤ H ↔ F ≤ G := by
    refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
    · have h' : (F.comap φ.toEquiv.symm).Adj (φ u) (φ v) := by
        rw [comap_adj]
        change F.Adj (φ.toEquiv.symm (φ.toEquiv u)) (φ.toEquiv.symm (φ.toEquiv v))
        rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact φ.map_rel_iff.mp (h h')
    · rw [comap_adj] at huv
      have h' := φ.map_rel_iff.mpr (h huv)
      change H.Adj (φ.toEquiv (φ.toEquiv.symm u)) (φ.toEquiv (φ.toEquiv.symm v)) at h'
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact and_congr hle (Iso.comap φ.toEquiv.symm F).isAcyclic_iff

private lemma card_forestFinset_filter_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (P : SimpleGraph V → Prop) (Q : SimpleGraph W → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ F : SimpleGraph V, P F ↔ Q (F.comap φ.toEquiv.symm)) :
    (G.forestFinset.filter P).card = (H.forestFinset.filter Q).card := by
  refine Finset.card_bij (fun F _ ↦ F.comap φ.toEquiv.symm) ?_ ?_ ?_
  · intro F hF; rw [Finset.mem_filter] at hF ⊢
    exact ⟨(comap_symm_mem_forestFinset_iff φ).mpr hF.1, (hPQ F).mp hF.2⟩
  · exact fun _ _ _ _ hEq ↦ comap_symm_inj φ.toEquiv hEq
  · intro K hK; rw [Finset.mem_filter] at hK
    have hK' := comap_symm_comap_eq φ.toEquiv K
    exact ⟨K.comap φ.toEquiv, Finset.mem_filter.mpr
      ⟨(comap_symm_mem_forestFinset_iff φ).mp (hK'.symm ▸ hK.1),
        (hPQ _).mpr (hK'.symm ▸ hK.2)⟩, hK'⟩

/-- Graph isomorphisms preserve `forestCount`. -/
theorem Iso.forestCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.forestCount = H.forestCount := by
  classical
  simpa [forestCount_def] using
    card_forestFinset_filter_iso φ (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ Iff.rfl)

/-- Graph isomorphisms preserve single-edge forest counts along `Sym2.map φ`. -/
theorem Iso.forestEdgeCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) :
    G.forestEdgeCount e = H.forestEdgeCount (Sym2.map φ e) := by
  classical
  rw [forestEdgeCount_eq_card_filter, forestEdgeCount_eq_card_filter]
  exact card_forestFinset_filter_iso φ (fun F ↦ e ∈ F.edgeSet)
    (fun K ↦ Sym2.map φ e ∈ K.edgeSet) (fun _ ↦ mem_edgeSet_comap_symm.symm)

/-- Graph isomorphisms preserve edge-pair forest counts along `Sym2.map φ`. -/
theorem Iso.forestPairCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e f : Sym2 V) :
    G.forestPairCount e f = H.forestPairCount (Sym2.map φ e) (Sym2.map φ f) := by
  classical
  rw [forestPairCount_eq_card_filter, forestPairCount_eq_card_filter]
  exact card_forestFinset_filter_iso φ
    (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet)
    (fun K ↦ Sym2.map φ e ∈ K.edgeSet ∧ Sym2.map φ f ∈ K.edgeSet)
    (fun _ ↦ and_congr mem_edgeSet_comap_symm.symm mem_edgeSet_comap_symm.symm)

end ForestCounts

/-! ### 2. Uniform Forest PMF, Edge-Inclusion Probabilities, and Measure Bridges -/

section UniformForestPMF

variable {V W : Type*}

/-- The canonical uniform probability mass function over all spanning forests `F ≤ G`. -/
noncomputable def uniformForestPMF [Fintype V] (G : SimpleGraph V) : PMF (SimpleGraph V) :=
  PMF.ofFinset
    ((G.forestFinset : Set (SimpleGraph V)).indicator fun _ ↦ (G.forestCount : ℝ≥0∞)⁻¹)
    G.forestFinset
    (by
      have hcongr :
          (∑ F ∈ G.forestFinset,
            (G.forestFinset : Set (SimpleGraph V)).indicator
              (fun _ ↦ (G.forestCount : ℝ≥0∞)⁻¹) F) =
            ∑ _F ∈ G.forestFinset, (G.forestCount : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun _ hF ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hF) _
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← forestCount_def]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr G.forestCount_ne_zero)
        (ENNReal.natCast_ne_top _))
    (fun _ hF ↦ Set.indicator_of_notMem (by simpa using hF) _)

/-- Unfolding identity for `SimpleGraph.uniformForestPMF` on underlying mass values. -/
theorem uniformForestPMF_def [Fintype V] (G : SimpleGraph V) :
    (G.uniformForestPMF : SimpleGraph V → ℝ≥0∞) =
      (G.forestFinset : Set (SimpleGraph V)).indicator
        fun _ ↦ (G.forestCount : ℝ≥0∞)⁻¹ := by rfl

@[simp]
theorem uniformForestPMF_apply [Fintype V] (G : SimpleGraph V) (F : SimpleGraph V) :
    G.uniformForestPMF F =
      (G.forestFinset : Set (SimpleGraph V)).indicator
        (fun _ ↦ (G.forestCount : ℝ≥0∞)⁻¹) F := by rfl

/-- Conditional `if`-expression evaluation of `G.uniformForestPMF F`. -/
theorem uniformForestPMF_apply_ite [Fintype V] (G F : SimpleGraph V)
    [Decidable (F ∈ G.forestFinset)] :
    G.uniformForestPMF F =
      if F ∈ G.forestFinset then (G.forestCount : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformForestPMF_apply, Set.indicator_apply]; congr

/-- Each spanning forest of `G` receives mass `(G.forestCount : ℝ≥0∞)⁻¹`. -/
theorem uniformForestPMF_apply_of_mem [Fintype V] {G F : SimpleGraph V}
    (hF : F ∈ G.forestFinset) :
    G.uniformForestPMF F = (G.forestCount : ℝ≥0∞)⁻¹ := by simp [hF]

/-- Graphs outside `G.forestFinset` receive zero mass under `G.uniformForestPMF`. -/
theorem uniformForestPMF_apply_of_notMem [Fintype V] {G F : SimpleGraph V}
    (hF : F ∉ G.forestFinset) : G.uniformForestPMF F = 0 := by simp [hF]

/-- Support of `G.uniformForestPMF` is precisely `(G.forestFinset : Set (SimpleGraph V))`. -/
@[simp]
theorem support_uniformForestPMF [Fintype V] (G : SimpleGraph V) :
    G.uniformForestPMF.support = (G.forestFinset : Set (SimpleGraph V)) := by
  ext F; by_cases hF : F ∈ G.forestFinset <;>
    simp [PMF.mem_support_iff, hF, ENNReal.natCast_ne_top]

/-- Membership in `G.uniformForestPMF.support` coincides with membership in `G.forestFinset`. -/
theorem mem_support_uniformForestPMF_iff [Fintype V] {G F : SimpleGraph V} :
    F ∈ G.uniformForestPMF.support ↔ F ∈ G.forestFinset := by simp

/-- Marginal probability `ℙ_G(e ∈ F)` that a uniform spanning forest of `G` contains `e`. -/
noncomputable def forestProb [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  (G.forestEdgeCount e : ℝ) / (G.forestCount : ℝ)

/-- Unfolding identity for `SimpleGraph.forestProb`. -/
theorem forestProb_def [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.forestProb e = (G.forestEdgeCount e : ℝ) / (G.forestCount : ℝ) := by rfl

/-- Marginal forest edge-inclusion probabilities are nonnegative. -/
theorem forestProb_nonneg [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    0 ≤ G.forestProb e := by rw [forestProb_def]; positivity

/-- Marginal forest edge-inclusion probabilities are at most `1`. -/
theorem forestProb_le_one [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.forestProb e ≤ 1 := by
  rw [forestProb_def, div_le_one (Nat.cast_pos.mpr G.forestCount_pos)]
  exact_mod_cast G.forestEdgeCount_le_forestCount e

/-- Non-edges of `G` have zero marginal inclusion probability. -/
theorem forestProb_eq_zero_of_notMem [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∉ G.edgeSet) : G.forestProb e = 0 := by
  rw [forestProb_def, forestEdgeCount_eq_zero_of_notMem he, Nat.cast_zero, zero_div]

/-- Joint probability `ℙ_G(e ∈ F ∧ f ∈ F)` that a uniform spanning forest of `G` contains both
`e` and `f`. -/
noncomputable def forestJointProb [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) : ℝ :=
  (G.forestPairCount e f : ℝ) / (G.forestCount : ℝ)

/-- Unfolding identity for `SimpleGraph.forestJointProb`. -/
theorem forestJointProb_def [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    G.forestJointProb e f = (G.forestPairCount e f : ℝ) / (G.forestCount : ℝ) := by rfl

/-- Symmetry of joint forest edge-inclusion probabilities. -/
theorem forestJointProb_comm [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    G.forestJointProb e f = G.forestJointProb f e := by
  rw [forestJointProb_def, forestJointProb_def, forestPairCount_comm]

/-- Coinciding edges reduce `forestJointProb` to `forestProb`. -/
@[simp]
theorem forestJointProb_self [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.forestJointProb e e = G.forestProb e := by
  rw [forestJointProb_def, forestPairCount_self, forestProb_def]

/-- Joint forest edge-inclusion probabilities are nonnegative. -/
theorem forestJointProb_nonneg [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    0 ≤ G.forestJointProb e f := by rw [forestJointProb_def]; positivity

/-- Joint forest inclusion probability is bounded above by marginal inclusion probability. -/
theorem forestJointProb_le_forestProb_left [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    G.forestJointProb e f ≤ G.forestProb e := by
  rw [forestJointProb_def, forestProb_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast G.forestPairCount_le_forestEdgeCount_left e f) (Nat.cast_nonneg _)

/-- If `e ∉ G.edgeSet`, then `G.forestJointProb e f = 0`. -/
theorem forestJointProb_eq_zero_of_notMem_left [Fintype V] {G : SimpleGraph V} {e f : Sym2 V}
    (he : e ∉ G.edgeSet) : G.forestJointProb e f = 0 := by
  rw [forestJointProb_def, forestPairCount_eq_zero_of_notMem_left he, Nat.cast_zero, zero_div]

/-- Graph isomorphisms preserve marginal forest inclusion probabilities. -/
theorem Iso.forestProb_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) :
    G.forestProb e = H.forestProb (Sym2.map φ e) := by
  rw [forestProb_def, forestProb_def, φ.forestEdgeCount_eq e, φ.forestCount_eq]

/-- Graph isomorphisms preserve joint forest inclusion probabilities. -/
theorem Iso.forestJointProb_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e f : Sym2 V) :
    G.forestJointProb e f = H.forestJointProb (Sym2.map φ e) (Sym2.map φ f) := by
  rw [forestJointProb_def, forestJointProb_def, φ.forestPairCount_eq e f, φ.forestCount_eq]

private lemma toOuterMeasure_uniformForestPMF_set [Fintype V] (G : SimpleGraph V)
    (P : SimpleGraph V → Prop) [DecidablePred P] :
    G.uniformForestPMF.toOuterMeasure {F : SimpleGraph V | P F} =
      ((G.forestFinset.filter P).card : ℝ≥0∞) / (G.forestCount : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  have hind : ∀ F : SimpleGraph V,
      {F : SimpleGraph V | P F}.indicator G.uniformForestPMF F =
        if F ∈ G.forestFinset.filter P then (G.forestCount : ℝ≥0∞)⁻¹ else 0 := fun F ↦ by
    by_cases hP : P F <;> by_cases hF : F ∈ G.forestFinset <;> simp [Set.indicator, hP, hF]
  simp_rw [hind]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Outer-measure evaluation of `G.uniformForestPMF` on the single-edge event
`{F | e ∈ E(F)}`. -/
theorem toOuterMeasure_uniformForestPMF_edgeSet [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    G.uniformForestPMF.toOuterMeasure {F : SimpleGraph V | e ∈ F.edgeSet} =
      (G.forestEdgeCount e : ℝ≥0∞) / (G.forestCount : ℝ≥0∞) := by
  classical
  rw [forestEdgeCount_eq_card_filter]
  exact toOuterMeasure_uniformForestPMF_set G (fun F ↦ e ∈ F.edgeSet)

/-- Real-valued outer-measure probability of `{F | e ∈ E(F)}` under `G.uniformForestPMF` equals
`G.forestProb e`. -/
theorem toReal_toOuterMeasure_uniformForestPMF_edgeSet [Fintype V] (G : SimpleGraph V)
    (e : Sym2 V) :
    (G.uniformForestPMF.toOuterMeasure {F : SimpleGraph V | e ∈ F.edgeSet}).toReal =
      G.forestProb e := by
  rw [toOuterMeasure_uniformForestPMF_edgeSet, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, forestProb_def]

/-- Outer-measure evaluation of `G.uniformForestPMF` on the joint two-edge event
`{F | e ∈ E(F) ∧ f ∈ E(F)}`. -/
theorem toOuterMeasure_uniformForestPMF_pair [Fintype V] (G : SimpleGraph V) (e f : Sym2 V) :
    G.uniformForestPMF.toOuterMeasure {F : SimpleGraph V | e ∈ F.edgeSet ∧ f ∈ F.edgeSet} =
      (G.forestPairCount e f : ℝ≥0∞) / (G.forestCount : ℝ≥0∞) := by
  classical
  rw [forestPairCount_eq_card_filter]
  exact toOuterMeasure_uniformForestPMF_set G (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet)

/-- Real-valued outer-measure probability of `{F | e ∈ E(F) ∧ f ∈ E(F)}` under
`G.uniformForestPMF` equals `G.forestJointProb e f`. -/
theorem toReal_toOuterMeasure_uniformForestPMF_pair [Fintype V] (G : SimpleGraph V)
    (e f : Sym2 V) :
    (G.uniformForestPMF.toOuterMeasure
      {F : SimpleGraph V | e ∈ F.edgeSet ∧ f ∈ F.edgeSet}).toReal =
      G.forestJointProb e f := by
  rw [toOuterMeasure_uniformForestPMF_pair, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, forestJointProb_def]

/-- Canonical real-valued probability measure evaluation of `G.uniformForestPMF.toMeasure` on
`{F | e ∈ E(F)}` when singletons are measurable. -/
theorem real_toMeasure_uniformForestPMF_edgeSet [Fintype V] (G : SimpleGraph V)
    [MeasurableSpace (SimpleGraph V)] [MeasurableSingletonClass (SimpleGraph V)]
    (e : Sym2 V) :
    G.uniformForestPMF.toMeasure.real {F : SimpleGraph V | e ∈ F.edgeSet} = G.forestProb e := by
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure,
    toReal_toOuterMeasure_uniformForestPMF_edgeSet]

/-- Canonical real-valued probability measure evaluation of `G.uniformForestPMF.toMeasure` on
`{F | e ∈ E(F) ∧ f ∈ E(F)}` when singletons are measurable. -/
theorem real_toMeasure_uniformForestPMF_pair [Fintype V] (G : SimpleGraph V)
    [MeasurableSpace (SimpleGraph V)] [MeasurableSingletonClass (SimpleGraph V)]
    (e f : Sym2 V) :
    G.uniformForestPMF.toMeasure.real {F : SimpleGraph V | e ∈ F.edgeSet ∧ f ∈ F.edgeSet} =
      G.forestJointProb e f := by
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure,
    toReal_toOuterMeasure_uniformForestPMF_pair]

end UniformForestPMF

/-! ### 3. Pairwise Negative Correlation and the Kahn--Winkler Conjecture -/

section KahnWinkler

variable {V W : Type*}

private lemma nat_div_le_mul_div_iff {a b c d : ℕ} (hd : 0 < d) :
    (a : ℝ) / d ≤ ((b : ℝ) / d) * ((c : ℝ) / d) ↔ a * d ≤ b * c := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_mul_div_comm, div_le_div_iff₀ hdR (mul_pos hdR hdR), ← mul_assoc,
    mul_le_mul_iff_left₀ hdR]
  exact_mod_cast Iff.rfl

private lemma nat_div_lt_mul_div_iff {a b c d : ℕ} (hd : 0 < d) :
    (a : ℝ) / d < ((b : ℝ) / d) * ((c : ℝ) / d) ↔ a * d < b * c := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_mul_div_comm, div_lt_div_iff₀ hdR (mul_pos hdR hdR), ← mul_assoc,
    mul_lt_mul_iff_left₀ hdR]
  exact_mod_cast Iff.rfl

/-- Pairwise negative correlation of distinct edges of `G` under the uniform spanning forest
measure: for all distinct edges `e, f ∈ E(G)`, `ℙ_G(e, f ∈ F) ≤ ℙ_G(e ∈ F) ℙ_G(f ∈ F)`. -/
def ForestPairwiseNegCorrAt [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
    G.forestJointProb e f ≤ G.forestProb e * G.forestProb f

/-- Unfolding identity for `SimpleGraph.ForestPairwiseNegCorrAt`. -/
theorem forestPairwiseNegCorrAt_def [Fintype V] (G : SimpleGraph V) :
    G.ForestPairwiseNegCorrAt =
      ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        G.forestJointProb e f ≤ G.forestProb e * G.forestProb f := by rfl

theorem forestPairwiseNegCorrAt_iff [Fintype V] {G : SimpleGraph V} :
    G.ForestPairwiseNegCorrAt ↔
      ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        G.forestJointProb e f ≤ G.forestProb e * G.forestProb f := by rfl

/-- Integer cross-product characterization of `SimpleGraph.ForestPairwiseNegCorrAt`. -/
theorem forestPairwiseNegCorrAt_iff_mul_le [Fintype V] (G : SimpleGraph V) :
    G.ForestPairwiseNegCorrAt ↔
      ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        G.forestPairCount e f * G.forestCount ≤ G.forestEdgeCount e * G.forestEdgeCount f := by
  rw [forestPairwiseNegCorrAt_iff]
  refine forall_congr' fun e ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [forestJointProb_def, forestProb_def, forestProb_def]
  exact nat_div_le_mul_div_iff G.forestCount_pos

/-- `G.ForestPairwiseNegCorrAt` is equivalent to pairwise negative correlation over all distinct
unordered vertex pairs `e ≠ f` (including non-edges, for which the left-hand side vanishes). -/
theorem forestPairwiseNegCorrAt_iff_forall_ne [Fintype V] (G : SimpleGraph V) :
    G.ForestPairwiseNegCorrAt ↔
      ∀ ⦃e f : Sym2 V⦄, e ≠ f → G.forestJointProb e f ≤ G.forestProb e * G.forestProb f := by
  refine ⟨fun h e f hef ↦ ?_, fun h e f _ _ hef ↦ h hef⟩
  by_cases he : e ∈ G.edgeSet
  · by_cases hf : f ∈ G.edgeSet
    · exact h he hf hef
    · rw [forestJointProb_comm, forestJointProb_eq_zero_of_notMem_left hf]
      exact mul_nonneg (G.forestProb_nonneg e) (G.forestProb_nonneg f)
  · rw [forestJointProb_eq_zero_of_notMem_left he]
    exact mul_nonneg (G.forestProb_nonneg e) (G.forestProb_nonneg f)

/-- Strict pairwise negative correlation of distinct edges of `G` under the uniform spanning
forest measure. -/
def ForestStrictPairwiseNegCorrAt [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
    G.forestJointProb e f < G.forestProb e * G.forestProb f

/-- Unfolding identity for `SimpleGraph.ForestStrictPairwiseNegCorrAt`. -/
theorem forestStrictPairwiseNegCorrAt_def [Fintype V] (G : SimpleGraph V) :
    G.ForestStrictPairwiseNegCorrAt =
      ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        G.forestJointProb e f < G.forestProb e * G.forestProb f := by rfl

theorem forestStrictPairwiseNegCorrAt_iff [Fintype V] {G : SimpleGraph V} :
    G.ForestStrictPairwiseNegCorrAt ↔
      ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        G.forestJointProb e f < G.forestProb e * G.forestProb f := by rfl

/-- Strict pairwise negative correlation implies non-strict pairwise negative correlation. -/
theorem ForestStrictPairwiseNegCorrAt.forestPairwiseNegCorrAt [Fintype V] {G : SimpleGraph V}
    (h : G.ForestStrictPairwiseNegCorrAt) : G.ForestPairwiseNegCorrAt :=
  fun _ _ he hf hef ↦ (h he hf hef).le

/-- Strict integer cross-product characterization of `ForestStrictPairwiseNegCorrAt`. -/
theorem forestStrictPairwiseNegCorrAt_iff_mul_lt [Fintype V] (G : SimpleGraph V) :
    G.ForestStrictPairwiseNegCorrAt ↔
      ∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        G.forestPairCount e f * G.forestCount < G.forestEdgeCount e * G.forestEdgeCount f := by
  rw [forestStrictPairwiseNegCorrAt_iff]
  refine forall_congr' fun e ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [forestJointProb_def, forestProb_def, forestProb_def]
  exact nat_div_lt_mul_div_iff G.forestCount_pos

private lemma map_mem_edgeSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {e : Sym2 V} : Sym2.map φ e ∈ H.edgeSet ↔ e ∈ G.edgeSet := by
  induction e with | mk u v => exact φ.map_rel_iff

private lemma iso_rel_edgePair_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (R : ℝ → ℝ → Prop) :
    (∀ ⦃e f : Sym2 V⦄, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
      R (G.forestJointProb e f) (G.forestProb e * G.forestProb f)) ↔
    (∀ ⦃e f : Sym2 W⦄, e ∈ H.edgeSet → f ∈ H.edgeSet → e ≠ f →
      R (H.forestJointProb e f) (H.forestProb e * H.forestProb f)) := by
  refine ⟨fun h e' f' he' hf' hef' ↦ ?_, fun h e f he hf hef ↦ ?_⟩
  · let e : Sym2 V := Sym2.map φ.symm e'
    let f : Sym2 V := Sym2.map φ.symm f'
    have he_eq : Sym2.map φ e = e' := by simp [e, Sym2.map_map]
    have hf_eq : Sym2.map φ f = f' := by simp [f, Sym2.map_map]
    rw [← he_eq, ← hf_eq, ← φ.forestJointProb_eq, ← φ.forestProb_eq, ← φ.forestProb_eq]
    exact h ((map_mem_edgeSet_iff φ).mp (he_eq.symm ▸ he'))
      ((map_mem_edgeSet_iff φ).mp (hf_eq.symm ▸ hf'))
      fun hEq ↦ hef' (by rw [← he_eq, ← hf_eq, hEq])
  · rw [φ.forestJointProb_eq e f, φ.forestProb_eq e, φ.forestProb_eq f]
    exact h ((map_mem_edgeSet_iff φ).mpr he) ((map_mem_edgeSet_iff φ).mpr hf)
      fun hEq ↦ hef (Sym2.map.injective φ.injective hEq)

/-- Graph isomorphisms preserve `ForestPairwiseNegCorrAt`. -/
theorem Iso.forestPairwiseNegCorrAt_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) :
    G.ForestPairwiseNegCorrAt ↔ H.ForestPairwiseNegCorrAt := by
  rw [SimpleGraph.forestPairwiseNegCorrAt_iff, SimpleGraph.forestPairwiseNegCorrAt_iff]
  exact iso_rel_edgePair_iff φ (· ≤ ·)

/-- Graph isomorphisms preserve `ForestStrictPairwiseNegCorrAt`. -/
theorem Iso.forestStrictPairwiseNegCorrAt_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) :
    G.ForestStrictPairwiseNegCorrAt ↔ H.ForestStrictPairwiseNegCorrAt := by
  rw [SimpleGraph.forestStrictPairwiseNegCorrAt_iff,
    SimpleGraph.forestStrictPairwiseNegCorrAt_iff]
  exact iso_rel_edgePair_iff φ (· < ·)

/-- **Kahn--Winkler Conjecture** (Kahn, *Combin. Probab. Comput.* 9 (2000), Conjecture 10.11;
Pemantle, *J. Math. Phys.* 41 (2000); Grimmett--Winkler, *Combin. Probab. Comput.* 13 (2004)):
in every finite simple graph `G`, distinct edges are negatively correlated under the uniform
spanning forest measure (`G.ForestPairwiseNegCorrAt`). -/
def KahnWinklerConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.ForestPairwiseNegCorrAt

/-- Unfolding identity for `SimpleGraph.KahnWinklerConjecture`. -/
theorem kahnWinklerConjecture_def :
    KahnWinklerConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.ForestPairwiseNegCorrAt := by rfl

theorem kahnWinklerConjecture_iff_fin :
    KahnWinklerConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.ForestPairwiseNegCorrAt := by rfl

/-- Universe-polymorphic characterization of `SimpleGraph.KahnWinklerConjecture` over arbitrary
`Fintype` vertex types. -/
theorem kahnWinklerConjecture_iff :
    KahnWinklerConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.ForestPairwiseNegCorrAt := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    exact (Iso.comap e.symm G).forestPairwiseNegCorrAt_iff.mp
      (h (Fintype.card V) (G.comap e.symm))
  · exact (Iso.comap Equiv.ulift.{u} G).forestPairwiseNegCorrAt_iff.mp
      (h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}))

/-- Elimination of `SimpleGraph.KahnWinklerConjecture` to any finite simple graph `G`. -/
theorem KahnWinklerConjecture.forestPairwiseNegCorrAt (h : KahnWinklerConjecture)
    {V : Type u} [Fintype V] (G : SimpleGraph V) : G.ForestPairwiseNegCorrAt :=
  kahnWinklerConjecture_iff.mp h V G

end KahnWinkler

/-! ### 4. Edge Independence on Forests and Strict Negative Correlation on the Triangle -/

section UnconditionalSpecialCases

variable {V : Type*}

/-- On an acyclic graph `G`, every spanning subgraph `F ≤ G` is a spanning forest of `G`. -/
theorem IsAcyclic.mem_forestFinset_iff [Fintype V] {G F : SimpleGraph V} (hG : G.IsAcyclic) :
    F ∈ G.forestFinset ↔ F ≤ G :=
  ⟨fun h ↦ (SimpleGraph.mem_forestFinset_iff.mp h).1,
    fun hle ↦ SimpleGraph.mem_forestFinset_iff.mpr ⟨hle, hG.anti hle⟩⟩

private lemma fromEdgeSet_le_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : fromEdgeSet s ≤ G := by
  rw [fromEdgeSet_le]; exact Set.sdiff_subset.trans hs

private lemma edgeSet_fromEdgeSet_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun e hes hdiag ↦ G.not_isDiag_of_mem_edgeSet (hs hes) hdiag

private lemma card_filter_le_eq_two_pow [Finite V] (G : SimpleGraph V)
    [Fintype (SimpleGraph V)] [DecidablePred fun F : SimpleGraph V ↦ F ≤ G] :
    (Finset.univ.filter fun F : SimpleGraph V ↦ F ≤ G).card = 2 ^ G.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← Finset.card_powerset]
  refine Finset.card_bij (fun F _ ↦ G.edgeFinset.filter fun e ↦ e ∈ F.edgeSet)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _)) ?_ ?_
  · intro F₁ hF₁ F₂ hF₂ hEq
    rw [Finset.mem_filter] at hF₁ hF₂
    refine edgeSet_injective (Set.ext fun e ↦ ?_)
    have hmem := Finset.ext_iff.mp hEq e
    simp only [Finset.mem_filter, mem_edgeFinset] at hmem
    exact ⟨fun h₁ ↦ (hmem.mp ⟨edgeSet_mono hF₁.2 h₁, h₁⟩).2,
      fun h₂ ↦ (hmem.mpr ⟨edgeSet_mono hF₂.2 h₂, h₂⟩).2⟩
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hSsub : (S : Set (Sym2 V)) ⊆ G.edgeSet :=
      fun _ he ↦ mem_edgeFinset.mp (hS (Finset.mem_coe.mp he))
    refine ⟨fromEdgeSet (S : Set (Sym2 V)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fromEdgeSet_le_of_subset hSsub⟩, ?_⟩
    ext e
    simp only [Finset.mem_filter, mem_edgeFinset, edgeSet_fromEdgeSet_of_subset hSsub,
      Finset.mem_coe]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_edgeFinset.mp (hS h), h⟩⟩

/-- On a finite acyclic graph `G`, the number of spanning forests is `2 ^ G.edgeSet.ncard`. -/
theorem IsAcyclic.forestCount_eq_two_pow_ncard [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.forestCount = 2 ^ G.edgeSet.ncard := by
  classical
  rw [forestCount_def, ← card_filter_le_eq_two_pow G]
  congr 1; ext F; simp [hG.mem_forestFinset_iff]

/-- On a finite acyclic graph `G`, `G.forestCount = 2 ^ G.edgeFinset.card`. -/
theorem IsAcyclic.forestCount_eq_two_pow_card_edgeFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.forestCount = 2 ^ G.edgeFinset.card := by
  rw [hG.forestCount_eq_two_pow_ncard, ← coe_edgeFinset, Set.ncard_coe_finset]

private lemma card_forestFinset_delete_bij [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (P : SimpleGraph V → Prop) [DecidablePred P]
    [DecidablePred fun F : SimpleGraph V ↦ e ∈ F.edgeSet ∧ P F]
    (hP : ∀ F : SimpleGraph V, F ≤ G → e ∈ F.edgeSet → (P F ↔ P (F.deleteEdges {e}))) :
    (G.forestFinset.filter fun F ↦ e ∈ F.edgeSet ∧ P F).card =
      ((G.deleteEdges {e}).forestFinset.filter P).card := by
  have hG' : (G.deleteEdges {e}).IsAcyclic := hG.anti (deleteEdges_le _)
  refine Finset.card_bij (fun F _ ↦ F.deleteEdges {e}) ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_filter, hG.mem_forestFinset_iff] at hF
    exact Finset.mem_filter.mpr ⟨hG'.mem_forestFinset_iff.mpr (deleteEdges_mono hF.1),
      (hP F hF.1 hF.2.1).mp hF.2.2⟩
  · intro F₁ hF₁ F₂ hF₂ hEq
    rw [Finset.mem_filter] at hF₁ hF₂
    apply edgeSet_injective
    have hEdge := congrArg edgeSet hEq
    simp only [edgeSet_deleteEdges] at hEdge
    ext a; by_cases ha : a = e
    · subst ha; simp [hF₁.2.1, hF₂.2.1]
    · simpa [ha] using Set.ext_iff.mp hEdge a
  · intro F₀ hF₀
    rw [Finset.mem_filter, hG'.mem_forestFinset_iff] at hF₀
    have he_le := fromEdgeSet_le_of_subset (Set.singleton_subset_iff.mpr he)
    have he_edge := edgeSet_fromEdgeSet_of_subset (Set.singleton_subset_iff.mpr he)
    have he_not : e ∉ F₀.edgeSet := fun heF₀ ↦ by
      have := edgeSet_mono hF₀.1 heF₀; simp [edgeSet_deleteEdges] at this
    let F₁ := F₀ ⊔ fromEdgeSet ({e} : Set (Sym2 V))
    have hF₁_le : F₁ ≤ G := sup_le (hF₀.1.trans (deleteEdges_le _)) he_le
    have hF₁_mem : e ∈ F₁.edgeSet := by simp [F₁, edgeSet_sup, he_edge]
    have hF₁_del : F₁.deleteEdges {e} = F₀ := by
      apply edgeSet_injective; ext a; by_cases ha : a = e
      · subst ha; simp [edgeSet_deleteEdges, he_not]
      · rw [edgeSet_deleteEdges]; simp [F₁, edgeSet_sup, he_edge, ha]
    exact ⟨F₁, Finset.mem_filter.mpr ⟨hG.mem_forestFinset_iff.mpr hF₁_le, hF₁_mem,
      (hP F₁ hF₁_le hF₁_mem).mpr (hF₁_del.symm ▸ hF₀.2)⟩, hF₁_del⟩

/-- On an acyclic graph `G`, each edge `e ∈ E(G)` belongs to half of all spanning forests. -/
theorem IsAcyclic.two_mul_forestEdgeCount [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : 2 * G.forestEdgeCount e = G.forestCount := by
  classical
  have hG' : (G.deleteEdges {e}).IsAcyclic := hG.anti (deleteEdges_le _)
  have hpart :
      G.forestCount =
        (G.forestFinset.filter fun F ↦ e ∈ F.edgeSet).card +
          (G.forestFinset.filter fun F ↦ e ∉ F.edgeSet).card := by
    rw [forestCount_def, ← Finset.card_filter_add_card_filter_not (fun F ↦ e ∈ F.edgeSet)]
  have hnot_eq :
      G.forestFinset.filter (fun F ↦ e ∉ F.edgeSet) = (G.deleteEdges {e}).forestFinset := by
    ext F; rw [Finset.mem_filter, hG.mem_forestFinset_iff, hG'.mem_forestFinset_iff]
    refine ⟨fun ⟨hle, heF⟩ _ _ huv ↦ deleteEdges_adj.mpr
        ⟨hle huv, fun hEq ↦ heF (hEq ▸ (mem_edgeSet (G := F)).mpr huv)⟩,
      fun hle ↦ ⟨hle.trans (deleteEdges_le _), fun heF ↦ ?_⟩⟩
    have := edgeSet_mono hle heF; simp [edgeSet_deleteEdges] at this
  have hbij := card_forestFinset_delete_bij hG he (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  have hL : (G.forestFinset.filter fun F ↦ e ∈ F.edgeSet ∧ True) =
      G.forestFinset.filter fun F ↦ e ∈ F.edgeSet := by ext F; simp
  have hR : (G.deleteEdges {e}).forestFinset.filter (fun _ ↦ True) =
      (G.deleteEdges {e}).forestFinset := by ext F; simp
  rw [hL, hR] at hbij
  rw [forestEdgeCount_eq_card_filter, hpart, hnot_eq, ← hbij, two_mul]

/-- On an acyclic graph `G`, any two distinct edges `e, f ∈ E(G)` jointly belong to one quarter
of all spanning forests. -/
theorem IsAcyclic.four_mul_forestPairCount [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    4 * G.forestPairCount e f = G.forestCount := by
  classical
  have hG' : (G.deleteEdges {e}).IsAcyclic := hG.anti (deleteEdges_le _)
  have hf' : f ∈ (G.deleteEdges {e}).edgeSet := by simp [edgeSet_deleteEdges, hf, hef.symm]
  have h2G' := hG'.two_mul_forestEdgeCount hf'
  have h2G := hG.two_mul_forestEdgeCount he
  have hbij := card_forestFinset_delete_bij hG he (fun F ↦ f ∈ F.edgeSet) fun F _ _ ↦ by
    simp [edgeSet_deleteEdges, hef.symm]
  have hbij0 := card_forestFinset_delete_bij hG he (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  have hL : (G.forestFinset.filter fun F ↦ e ∈ F.edgeSet ∧ True) =
      G.forestFinset.filter fun F ↦ e ∈ F.edgeSet := by ext F; simp
  have hR : (G.deleteEdges {e}).forestFinset.filter (fun _ ↦ True) =
      (G.deleteEdges {e}).forestFinset := by ext F; simp
  rw [hL, hR, ← forestEdgeCount_eq_card_filter, ← forestCount_def] at hbij0
  rw [← forestPairCount_eq_card_filter, ← forestEdgeCount_eq_card_filter] at hbij
  omega

/-- On an acyclic graph `G`, every edge `e ∈ E(G)` has marginal forest probability `1 / 2`. -/
theorem IsAcyclic.forestProb_eq_half [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : G.forestProb e = 1 / 2 := by
  rw [forestProb_def, div_eq_iff (Nat.cast_ne_zero.mpr G.forestCount_ne_zero)]
  have h2 : (2 : ℝ) * G.forestEdgeCount e = G.forestCount := by
    exact_mod_cast hG.two_mul_forestEdgeCount he
  linarith

/-- On an acyclic graph `G`, any two distinct edges `e, f ∈ E(G)` have joint forest probability
`1 / 4`. -/
theorem IsAcyclic.forestJointProb_eq_quarter [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    G.forestJointProb e f = 1 / 4 := by
  rw [forestJointProb_def, div_eq_iff (Nat.cast_ne_zero.mpr G.forestCount_ne_zero)]
  have h4 : (4 : ℝ) * G.forestPairCount e f = G.forestCount := by
    exact_mod_cast hG.four_mul_forestPairCount he hf hef
  linarith

/-- Distinct edges of an acyclic graph are independent under the uniform forest measure. -/
theorem IsAcyclic.forestJointProb_eq_mul [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    G.forestJointProb e f = G.forestProb e * G.forestProb f := by
  rw [hG.forestJointProb_eq_quarter he hf hef, hG.forestProb_eq_half he,
    hG.forestProb_eq_half hf]
  norm_num

/-- Every finite acyclic graph satisfies `ForestPairwiseNegCorrAt` (with equality). -/
theorem IsAcyclic.forestPairwiseNegCorrAt [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.ForestPairwiseNegCorrAt :=
  fun _ _ he hf hef ↦ (hG.forestJointProb_eq_mul he hf hef).le

/-- No acyclic graph containing at least two distinct edges satisfies
`ForestStrictPairwiseNegCorrAt`. -/
theorem IsAcyclic.not_forestStrictPairwiseNegCorrAt [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    ¬ G.ForestStrictPairwiseNegCorrAt :=
  fun hstrict ↦ (hstrict he hf hef).ne (hG.forestJointProb_eq_mul he hf hef)

/-- Every finite path graph `pathGraph n` satisfies `ForestPairwiseNegCorrAt`. -/
theorem forestPairwiseNegCorrAt_pathGraph (n : ℕ) :
    (pathGraph n).ForestPairwiseNegCorrAt :=
  (isAcyclic_pathGraph n).forestPairwiseNegCorrAt

/-- The 3-vertex path `pathGraph 3` fails `ForestStrictPairwiseNegCorrAt` because its two edges
are independent under the uniform forest measure. -/
theorem not_forestStrictPairwiseNegCorrAt_pathGraph_three :
    ¬ (pathGraph 3).ForestStrictPairwiseNegCorrAt := by
  have he : s((0 : Fin 3), 1) ∈ (pathGraph 3).edgeSet := by simp [mem_edgeSet, pathGraph_adj]
  have hf : s((1 : Fin 3), 2) ∈ (pathGraph 3).edgeSet := by simp [mem_edgeSet, pathGraph_adj]
  exact (isAcyclic_pathGraph 3).not_forestStrictPairwiseNegCorrAt he hf (by decide)

private lemma isAcyclic_fin_three_iff (F : SimpleGraph (Fin 3)) :
    F.IsAcyclic ↔ F ≠ ⊤ := by
  classical
  refine ⟨fun hF htop ↦ ?_, fun hne ↦ ?_⟩
  · subst htop
    exact hF.cliqueFree_three (Finset.univ : Finset (Fin 3)) ⟨by simp [isClique_iff], by decide⟩
  · rw [isAcyclic_iff_forall_not_isCycle]
    intro v c hc; apply hne
    have hsub : c.edges.toFinset ⊆ F.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hcard_c : 3 ≤ c.edges.toFinset.card := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
      exact hc.three_le_length
    have hcard_F : 3 ≤ F.edgeFinset.card := hcard_c.trans (Finset.card_le_card hsub)
    have hle_top : F.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset := edgeFinset_mono le_top
    have htop_card : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hle_top (by omega))

private lemma forestFinset_cycleGraph_three [DecidableEq (SimpleGraph (Fin 3))] :
    (cycleGraph 3).forestFinset = Finset.univ.erase (⊤ : SimpleGraph (Fin 3)) := by
  ext F
  rw [mem_forestFinset_iff, cycleGraph_three_eq_top, Finset.mem_erase]
  simp [isAcyclic_fin_three_iff, le_top, and_comm]

private lemma card_simpleGraph_fin_three :
    Fintype.card (SimpleGraph (Fin 3)) = 8 := by
  classical
  have htop_ncard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  have h := card_filter_le_eq_two_pow (⊤ : SimpleGraph (Fin 3))
  simp only [le_top, Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_univ,
    htop_ncard] at h
  exact h

/-- The triangle `cycleGraph 3` has `7` spanning forests (all `2 ^ 3 - 1` proper edge subsets). -/
theorem forestCount_cycleGraph_three : (cycleGraph 3).forestCount = 7 := by
  classical
  rw [forestCount_def, forestFinset_cycleGraph_three,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_simpleGraph_fin_three]

/-- Every edge of `cycleGraph 3` belongs to `3` of its `7` spanning forests. -/
theorem forestEdgeCount_cycleGraph_three {e : Sym2 (Fin 3)}
    (he : e ∈ (cycleGraph 3).edgeSet) : (cycleGraph 3).forestEdgeCount e = 3 := by
  classical
  have he_top : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := cycleGraph_three_eq_top ▸ he
  have htop_ncard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hdel_ncard : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).edgeSet.ncard = 2 := by
    rw [edgeSet_deleteEdges,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr he_top) (Set.toFinite _),
      htop_ncard, Set.ncard_singleton]
  have hnot_card :
      ((Finset.univ : Finset (SimpleGraph (Fin 3))).filter fun F ↦ e ∉ F.edgeSet).card = 4 := by
    have hEq :
        (Finset.univ.filter fun F : SimpleGraph (Fin 3) ↦ e ∉ F.edgeSet) =
          Finset.univ.filter fun F : SimpleGraph (Fin 3) ↦
            F ≤ (⊤ : SimpleGraph (Fin 3)).deleteEdges {e} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun heF _ _ huv ↦ deleteEdges_adj.mpr
          ⟨huv.ne, fun hEq ↦ heF (hEq ▸ (mem_edgeSet (G := F)).mpr huv)⟩, fun hle heF ↦ ?_⟩
      have := edgeSet_mono hle heF; simp [edgeSet_deleteEdges] at this
    rw [hEq, card_filter_le_eq_two_pow, hdel_ncard]; norm_num
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (SimpleGraph (Fin 3))))
      (fun F ↦ e ∈ F.edgeSet)
  rw [Finset.card_univ, card_simpleGraph_fin_three, hnot_card] at hpart
  let s := (Finset.univ : Finset (SimpleGraph (Fin 3))).filter fun F ↦ e ∈ F.edgeSet
  have hs_card : s.card = 4 := by dsimp only [s]; omega
  have hfilter : ((cycleGraph 3).forestFinset.filter fun F ↦ e ∈ F.edgeSet) = s.erase ⊤ := by
    ext F; simp [s, forestFinset_cycleGraph_three]
  have hmem_top : (⊤ : SimpleGraph (Fin 3)) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_top⟩
  rw [forestEdgeCount_eq_card_filter, hfilter, Finset.card_erase_of_mem hmem_top, hs_card]

/-- Any two distinct edges of `cycleGraph 3` jointly belong to a unique spanning forest. -/
theorem forestPairCount_cycleGraph_three {e f : Sym2 (Fin 3)}
    (he : e ∈ (cycleGraph 3).edgeSet) (hf : f ∈ (cycleGraph 3).edgeSet) (hef : e ≠ f) :
    (cycleGraph 3).forestPairCount e f = 1 := by
  classical
  have he_top : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := cycleGraph_three_eq_top ▸ he
  have hf_top : f ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := cycleGraph_three_eq_top ▸ hf
  have hsub : ({e, f} : Set (Sym2 (Fin 3))) ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
    intro a ha; rcases ha with rfl | rfl <;> assumption
  let F₀ : SimpleGraph (Fin 3) := fromEdgeSet ({e, f} : Set (Sym2 (Fin 3)))
  have hF₀_edge : F₀.edgeSet = {e, f} := edgeSet_fromEdgeSet_of_subset hsub
  have htop_ncard : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hEq :
      ((cycleGraph 3).forestFinset.filter fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) = {F₀} := by
    ext F
    rw [Finset.mem_filter, forestFinset_cycleGraph_three, Finset.mem_erase,
      Finset.mem_singleton]
    refine ⟨fun ⟨⟨hne, _⟩, heF, hfF⟩ ↦ ?_, fun hF ↦ ?_⟩
    · apply edgeSet_injective
      have hsubF : ({e, f} : Set (Sym2 (Fin 3))) ⊆ F.edgeSet := by
        intro a ha; rcases ha with rfl | rfl <;> assumption
      have hcard_ef : ({e, f} : Set (Sym2 (Fin 3))).ncard = 2 := Set.ncard_pair hef
      have hlt : F.edgeSet.ncard < 3 := by
        by_contra hge
        exact hne (edgeSet_injective
          (Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) (by omega) (Set.toFinite _)))
      rw [hF₀_edge]
      exact (Set.eq_of_subset_of_ncard_le hsubF (by omega) (Set.toFinite _)).symm
    · subst hF
      refine ⟨⟨fun htop ↦ ?_, Finset.mem_univ _⟩, by simp [hF₀_edge], by simp [hF₀_edge]⟩
      have h1 : F₀.edgeSet.ncard = 2 := by rw [hF₀_edge, Set.ncard_pair hef]
      have h2 : F₀.edgeSet.ncard = 3 := by rw [htop, htop_ncard]
      omega
  rw [forestPairCount_eq_card_filter, hEq, Finset.card_singleton]

/-- Distinct edges of `cycleGraph 3` are strictly negatively correlated under the uniform
spanning forest measure (`1 / 7 < (3 / 7) * (3 / 7)`). -/
theorem forestStrictPairwiseNegCorrAt_cycleGraph_three :
    (cycleGraph 3).ForestStrictPairwiseNegCorrAt := by
  rw [forestStrictPairwiseNegCorrAt_iff_mul_lt]
  intro e f he hf hef
  rw [forestPairCount_cycleGraph_three he hf hef, forestCount_cycleGraph_three,
    forestEdgeCount_cycleGraph_three he, forestEdgeCount_cycleGraph_three hf]
  norm_num

/-- `cycleGraph 3` satisfies the Kahn--Winkler pairwise negative correlation inequality. -/
theorem forestPairwiseNegCorrAt_cycleGraph_three :
    (cycleGraph 3).ForestPairwiseNegCorrAt :=
  forestStrictPairwiseNegCorrAt_cycleGraph_three.forestPairwiseNegCorrAt

end UnconditionalSpecialCases

end SimpleGraph

namespace Graph

/-! ### 5. Multigraph Uniform Forest Correlation and Simple-Graph Reduction -/

section MultigraphForest

variable {α : Type u} {β : Type v} {α' β' : Type*}

private lemma nat_div_le_mul_div_iff {a b c d : ℕ} (hd : 0 < d) :
    (a : ℝ) / d ≤ ((b : ℝ) / d) * ((c : ℝ) / d) ↔ a * d ≤ b * c := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_mul_div_comm, div_le_div_iff₀ hdR (mul_pos hdR hdR), ← mul_assoc,
    mul_le_mul_iff_left₀ hdR]
  exact_mod_cast Iff.rfl

/-- Set of forest edge subsets `F ⊆ E(G)` of a multigraph `G : Graph α β`. -/
def forestSets (G : Graph α β) : Set (Set β) :=
  {F : Set β | F ⊆ E(G) ∧ (G.restrict F).IsForest}

/-- Unfolding identity for `Graph.forestSets`. -/
theorem forestSets_def (G : Graph α β) :
    G.forestSets = {F : Set β | F ⊆ E(G) ∧ (G.restrict F).IsForest} := by rfl

@[simp, grind =]
theorem mem_forestSets_iff {G : Graph α β} {F : Set β} :
    F ∈ G.forestSets ↔ F ⊆ E(G) ∧ (G.restrict F).IsForest := by rfl

/-- The empty edge set is always a forest subset of `G`. -/
theorem empty_mem_forestSets (G : Graph α β) : (∅ : Set β) ∈ G.forestSets := by
  rw [mem_forestSets_iff]
  have hEq : G.restrict (∅ : Set β) = Graph.noEdge V(G) β := by ext <;> simp
  exact ⟨Set.empty_subset _, hEq ▸ isForest_noEdge V(G)⟩

/-- `G.forestSets` is always nonempty. -/
theorem forestSets_nonempty (G : Graph α β) : G.forestSets.Nonempty :=
  ⟨∅, G.empty_mem_forestSets⟩

/-- When `E(G)` is finite, `G.forestSets` is finite. -/
theorem finite_forestSets (G : Graph α β) [Finite E(G)] : G.forestSets.Finite :=
  (Set.toFinite E(G)).powerset.subset fun _ hF ↦ (mem_forestSets_iff.mp hF).1

/-- Number of forest edge subsets of a multigraph `G`. -/
noncomputable def forestCount (G : Graph α β) : ℕ := G.forestSets.ncard

/-- Unfolding identity for `Graph.forestCount`. -/
theorem forestCount_def (G : Graph α β) : G.forestCount = G.forestSets.ncard := by rfl

/-- Every multigraph with finite edge set has strictly positive `forestCount`. -/
theorem forestCount_pos (G : Graph α β) [Finite E(G)] : 0 < G.forestCount :=
  (Set.ncard_pos G.finite_forestSets).mpr G.forestSets_nonempty

/-- Marginal probability that a uniform forest subset of `G` contains edge `e`. -/
noncomputable def forestProb (G : Graph α β) (e : β) : ℝ :=
  ({F ∈ G.forestSets | e ∈ F}.ncard : ℝ) / (G.forestCount : ℝ)

/-- Unfolding identity for `Graph.forestProb`. -/
theorem forestProb_def (G : Graph α β) (e : β) :
    G.forestProb e = ({F ∈ G.forestSets | e ∈ F}.ncard : ℝ) / (G.forestCount : ℝ) := by rfl

/-- Marginal multigraph forest probabilities are nonnegative. -/
theorem forestProb_nonneg (G : Graph α β) (e : β) : 0 ≤ G.forestProb e := by
  rw [forestProb_def]; positivity

/-- Marginal multigraph forest probabilities are at most `1` when `E(G)` is finite. -/
theorem forestProb_le_one (G : Graph α β) [Finite E(G)] (e : β) : G.forestProb e ≤ 1 := by
  rw [forestProb_def, div_le_one (Nat.cast_pos.mpr G.forestCount_pos), forestCount_def]
  exact_mod_cast Set.ncard_le_ncard (s := {F ∈ G.forestSets | e ∈ F})
    (fun _ h ↦ h.1) G.finite_forestSets

/-- Joint probability that a uniform forest subset of `G` contains both `e` and `f`. -/
noncomputable def forestJointProb (G : Graph α β) (e f : β) : ℝ :=
  ({F ∈ G.forestSets | e ∈ F ∧ f ∈ F}.ncard : ℝ) / (G.forestCount : ℝ)

/-- Unfolding identity for `Graph.forestJointProb`. -/
theorem forestJointProb_def (G : Graph α β) (e f : β) :
    G.forestJointProb e f =
      ({F ∈ G.forestSets | e ∈ F ∧ f ∈ F}.ncard : ℝ) / (G.forestCount : ℝ) := by rfl

/-- Symmetry of joint multigraph forest probabilities. -/
theorem forestJointProb_comm (G : Graph α β) (e f : β) :
    G.forestJointProb e f = G.forestJointProb f e := by
  simp only [forestJointProb_def, and_comm]

/-- Coinciding edges reduce `Graph.forestJointProb` to `Graph.forestProb`. -/
@[simp]
theorem forestJointProb_self (G : Graph α β) (e : β) :
    G.forestJointProb e e = G.forestProb e := by
  simp [forestJointProb_def, forestProb_def]

/-- Pairwise negative correlation of distinct edges of a multigraph `G` under the uniform forest
measure. -/
def ForestPairwiseNegCorrAt (G : Graph α β) : Prop :=
  ∀ ⦃e f : β⦄, e ∈ E(G) → f ∈ E(G) → e ≠ f →
    G.forestJointProb e f ≤ G.forestProb e * G.forestProb f

/-- Unfolding identity for `Graph.ForestPairwiseNegCorrAt`. -/
theorem forestPairwiseNegCorrAt_def (G : Graph α β) :
    G.ForestPairwiseNegCorrAt =
      ∀ ⦃e f : β⦄, e ∈ E(G) → f ∈ E(G) → e ≠ f →
        G.forestJointProb e f ≤ G.forestProb e * G.forestProb f := by rfl

@[simp, grind =]
theorem forestPairwiseNegCorrAt_iff {G : Graph α β} :
    G.ForestPairwiseNegCorrAt ↔
      ∀ ⦃e f : β⦄, e ∈ E(G) → f ∈ E(G) → e ≠ f →
        G.forestJointProb e f ≤ G.forestProb e * G.forestProb f := by rfl

/-- Integer cross-product characterization of `Graph.ForestPairwiseNegCorrAt` on multigraphs
with finite edge set. -/
theorem forestPairwiseNegCorrAt_iff_mul_le (G : Graph α β) [Finite E(G)] :
    G.ForestPairwiseNegCorrAt ↔
      ∀ ⦃e f : β⦄, e ∈ E(G) → f ∈ E(G) → e ≠ f →
        {F ∈ G.forestSets | e ∈ F ∧ f ∈ F}.ncard * G.forestCount ≤
          {F ∈ G.forestSets | e ∈ F}.ncard * {F ∈ G.forestSets | f ∈ F}.ncard := by
  rw [forestPairwiseNegCorrAt_iff]
  refine forall_congr' fun e ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [forestJointProb_def, forestProb_def, forestProb_def]
  exact nat_div_le_mul_div_iff G.forestCount_pos

private def isoRestrict {G : Graph α β} {H : Graph α' β'} (φ : Iso G H) {F : Set β}
    (hF : F ⊆ E(G)) : Iso (G.restrict F) (H.restrict (φ.mapEdgeSet F)) where
  vertexEquiv :=
    (Equiv.subtypeEquivRight fun _ ↦ by rw [G.vertexSet_restrict]).trans
      (φ.vertexEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [H.vertexSet_restrict]))
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨(φ.edgeEquiv ⟨e.val, e.property.1⟩ : β'), by
          rw [H.edgeSet_restrict]
          refine ⟨(φ.edgeEquiv ⟨e.val, e.property.1⟩).property, ?_⟩
          rw [φ.mem_mapEdgeSet_iff F (φ.edgeEquiv ⟨e.val, e.property.1⟩)]
          simpa using e.property.2⟩
      invFun := fun e' ↦
        ⟨(φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩ : β), by
          rw [G.edgeSet_restrict]
          exact ⟨(φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩).property,
            (φ.mem_mapEdgeSet_iff F ⟨e'.val, e'.property.1⟩).mp e'.property.2⟩⟩
      left_inv := fun e ↦ by ext; simp
      right_inv := fun e' ↦ by ext; simp }
  map_isLink_iff := by
    intro e x y
    have heF : e.val ∈ F := e.property.2
    have heG : e.val ∈ E(G) := hF heF
    let xv : α := x.val
    let yv : α := y.val
    have hx : xv ∈ V(G) := by
      have h : xv ∈ V(G.restrict F) := x.property; rwa [G.vertexSet_restrict] at h
    have hy : yv ∈ V(G) := by
      have h : yv ∈ V(G.restrict F) := y.property; rwa [G.vertexSet_restrict] at h
    rw [restrict_isLink, restrict_isLink]
    have hmap := φ.map_isLink_iff ⟨e.val, heG⟩ ⟨xv, hx⟩ ⟨yv, hy⟩
    have hmem : (φ.edgeEquiv ⟨e.val, heG⟩ : β') ∈ φ.mapEdgeSet F := by
      rw [φ.mem_mapEdgeSet_iff F (φ.edgeEquiv ⟨e.val, heG⟩)]; simpa using heF
    exact ⟨fun ⟨_, hl⟩ ↦ ⟨heF, hmap.mp hl⟩, fun ⟨_, hl⟩ ↦ ⟨hmem, hmap.mpr hl⟩⟩

private lemma mapEdgeSet_mem_forestSets_iff {G : Graph α β} {H : Graph α' β'} (φ : Iso G H)
    {F : Set β} (hF : F ⊆ E(G)) :
    φ.mapEdgeSet F ∈ H.forestSets ↔ F ∈ G.forestSets := by
  rw [mem_forestSets_iff, mem_forestSets_iff]
  exact ⟨fun ⟨_, hfor⟩ ↦ ⟨hF, (isoRestrict φ hF).isForest_iff.mp hfor⟩,
    fun ⟨_, hfor⟩ ↦ ⟨φ.mapEdgeSet_subset_edgeSet F, (isoRestrict φ hF).isForest_iff.mpr hfor⟩⟩

private lemma ncard_forestSets_filter_eq {G : Graph α β} {H : Graph α' β'} (φ : Iso G H)
    {P : Set β → Prop} {Q : Set β' → Prop}
    (hPQ : ∀ ⦃F : Set β⦄, F ⊆ E(G) → (P F ↔ Q (φ.mapEdgeSet F))) :
    {F ∈ G.forestSets | P F}.ncard = {F' ∈ H.forestSets | Q F'}.ncard := by
  refine Set.ncard_congr (fun F _ ↦ φ.mapEdgeSet F) ?_ ?_ ?_
  · intro F ⟨hFG, hPF⟩
    have hsub : F ⊆ E(G) := (mem_forestSets_iff.mp hFG).1
    exact ⟨(mapEdgeSet_mem_forestSets_iff φ hsub).mpr hFG, (hPQ hsub).mp hPF⟩
  · intro F₁ F₂ hF₁ hF₂ hEq
    have hsub₁ : F₁ ⊆ E(G) := (mem_forestSets_iff.mp hF₁.1).1
    have hsub₂ : F₂ ⊆ E(G) := (mem_forestSets_iff.mp hF₂.1).1
    rw [← φ.symm_mapEdgeSet_mapEdgeSet hsub₁, hEq, φ.symm_mapEdgeSet_mapEdgeSet hsub₂]
  · intro F' ⟨hF'H, hQF'⟩
    have hsubH : F' ⊆ E(H) := (mem_forestSets_iff.mp hF'H).1
    have hsubG : φ.symm.mapEdgeSet F' ⊆ E(G) := φ.symm.mapEdgeSet_subset_edgeSet F'
    have hback : φ.mapEdgeSet (φ.symm.mapEdgeSet F') = F' := by
      simpa using φ.symm.symm_mapEdgeSet_mapEdgeSet hsubH
    exact ⟨φ.symm.mapEdgeSet F',
      ⟨(mapEdgeSet_mem_forestSets_iff φ hsubG).mp (hback.symm ▸ hF'H),
        (hPQ hsubG).mpr (hback.symm ▸ hQF')⟩, hback⟩

/-- Multigraph isomorphisms preserve `Graph.forestCount`. -/
theorem Iso.forestCount_eq {G : Graph α β} {H : Graph α' β'} (φ : Iso G H) :
    G.forestCount = H.forestCount := by
  have h := ncard_forestSets_filter_eq φ (P := fun _ ↦ True) (Q := fun _ ↦ True)
    (fun _ _ ↦ Iff.rfl)
  simp only [Set.sep_true] at h
  rwa [forestCount_def, forestCount_def]

/-- Multigraph isomorphisms preserve marginal forest inclusion probabilities. -/
theorem Iso.forestProb_eq {G : Graph α β} {H : Graph α' β'} (φ : Iso G H) (e : E(G)) :
    G.forestProb e = H.forestProb (φ.edgeEquiv e) := by
  rw [forestProb_def, forestProb_def, φ.forestCount_eq]
  congr 2; refine ncard_forestSets_filter_eq φ fun F _ ↦ ?_
  rw [φ.mem_mapEdgeSet_iff F (φ.edgeEquiv e), Equiv.symm_apply_apply]

/-- Multigraph isomorphisms preserve joint forest inclusion probabilities. -/
theorem Iso.forestJointProb_eq {G : Graph α β} {H : Graph α' β'} (φ : Iso G H) (e d : E(G)) :
    G.forestJointProb e d = H.forestJointProb (φ.edgeEquiv e) (φ.edgeEquiv d) := by
  rw [forestJointProb_def, forestJointProb_def, φ.forestCount_eq]
  congr 2; refine ncard_forestSets_filter_eq φ fun F _ ↦ ?_
  rw [φ.mem_mapEdgeSet_iff F (φ.edgeEquiv e), φ.mem_mapEdgeSet_iff F (φ.edgeEquiv d),
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Multigraph isomorphisms preserve `Graph.ForestPairwiseNegCorrAt`. -/
theorem Iso.forestPairwiseNegCorrAt_iff {G : Graph α β} {H : Graph α' β'} (φ : Iso G H) :
    G.ForestPairwiseNegCorrAt ↔ H.ForestPairwiseNegCorrAt := by
  refine ⟨fun h e' f' he' hf' hef' ↦ ?_, fun h e f he hf hef ↦ ?_⟩
  · let e : E(G) := φ.edgeEquiv.symm ⟨e', he'⟩
    let f : E(G) := φ.edgeEquiv.symm ⟨f', hf'⟩
    have he_eq : (φ.edgeEquiv e : β') = e' :=
      congrArg Subtype.val (φ.edgeEquiv.apply_symm_apply _)
    have hf_eq : (φ.edgeEquiv f : β') = f' :=
      congrArg Subtype.val (φ.edgeEquiv.apply_symm_apply _)
    have hef : (e : β) ≠ (f : β) := fun hEq ↦ hef' (by
      have hsub : e = f := Subtype.ext hEq; rw [← he_eq, ← hf_eq, hsub])
    rw [← he_eq, ← hf_eq, ← φ.forestJointProb_eq e f, ← φ.forestProb_eq e, ← φ.forestProb_eq f]
    exact h e.property f.property hef
  · rw [φ.forestJointProb_eq ⟨e, he⟩ ⟨f, hf⟩, φ.forestProb_eq ⟨e, he⟩, φ.forestProb_eq ⟨f, hf⟩]
    exact h (φ.edgeEquiv ⟨e, he⟩).property (φ.edgeEquiv ⟨f, hf⟩).property
      fun hEq ↦ hef (congrArg Subtype.val (φ.edgeEquiv.injective (Subtype.ext hEq)))

/-- **Multigraph Kahn--Winkler Conjecture** (Grimmett--Winkler, *Combin. Probab. Comput.* 13
(2004)): in every finite multigraph `G`, distinct edges are negatively correlated under the
uniform forest measure (`G.ForestPairwiseNegCorrAt`). -/
def KahnWinklerMultigraphConjecture : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.ForestPairwiseNegCorrAt

/-- Unfolding identity for `Graph.KahnWinklerMultigraphConjecture`. -/
theorem kahnWinklerMultigraphConjecture_def :
    KahnWinklerMultigraphConjecture =
      ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.ForestPairwiseNegCorrAt := by rfl

@[simp, grind =]
theorem kahnWinklerMultigraphConjecture_iff_fin :
    KahnWinklerMultigraphConjecture ↔
      ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.ForestPairwiseNegCorrAt := by rfl

private noncomputable def reindexGraph {G₀ V₀ E₀ : Type*} (G : Graph G₀ β)
    (ev : V(G) ≃ V₀) (ee : E(G) ≃ E₀) : Graph V₀ E₀ where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink b x y := G.IsLink (ee.symm b) (ev.symm x) (ev.symm y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (G.eq_or_eq_of_isLink_of_isLink h₁ h₂).imp
      (fun h ↦ ev.symm.injective (Subtype.ext h))
      (fun h ↦ ev.symm.injective (Subtype.ext h))
  edge_mem_iff_exists_isLink b := by
    simp only [Set.mem_univ, true_iff]
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (ee.symm b).property
    exact ⟨ev ⟨x, hxy.left_mem⟩, ev ⟨y, hxy.right_mem⟩, by simpa using hxy⟩

private noncomputable def isoReindexGraph {V₀ E₀ : Type*} (G : Graph α β)
    (ev : V(G) ≃ V₀) (ee : E(G) ≃ E₀) : Iso G (reindexGraph G ev ee) where
  vertexEquiv := ev.trans (Equiv.Set.univ V₀).symm
  edgeEquiv := ee.trans (Equiv.Set.univ E₀).symm
  map_isLink_iff e x y := by
    change G.IsLink (ee.symm (ee e)) (ev.symm (ev x)) (ev.symm (ev y)) ↔ G.IsLink e x y
    simp

/-- Universe-polymorphic characterization of `Graph.KahnWinklerMultigraphConjecture` over all
multigraphs `G : Graph α β` with finite vertex and edge sets. -/
theorem kahnWinklerMultigraphConjecture_iff :
    KahnWinklerMultigraphConjecture ↔
      ∀ (α : Type u) (β : Type v) (G : Graph α β) [Finite V(G)] [Finite E(G)],
        G.ForestPairwiseNegCorrAt := by
  refine ⟨fun h α β G _ _ ↦ ?_, fun h n m G ↦ ?_⟩
  · let ev := Finite.equivFin V(G)
    let ee := Finite.equivFin E(G)
    exact (isoReindexGraph G ev ee).forestPairwiseNegCorrAt_iff.mpr
      (h (Nat.card V(G)) (Nat.card E(G)) (reindexGraph G ev ee))
  · let ev : V(G) ≃ ULift.{u} V(G) := Equiv.ulift.symm
    let ee : E(G) ≃ ULift.{v} E(G) := Equiv.ulift.symm
    let H := reindexGraph G ev ee
    have hV : Finite V(H) := by
      change Finite (Set.univ : Set (ULift.{u} V(G))); infer_instance
    have hE : Finite E(H) := by
      change Finite (Set.univ : Set (ULift.{v} E(G))); infer_instance
    exact (isoReindexGraph G ev ee).forestPairwiseNegCorrAt_iff.mpr
      (h (ULift.{u} V(G)) (ULift.{v} E(G)) H)

/-- Elimination of `Graph.KahnWinklerMultigraphConjecture` to any multigraph with finite vertex
and edge sets. -/
theorem KahnWinklerMultigraphConjecture.forestPairwiseNegCorrAt
    (h : KahnWinklerMultigraphConjecture) {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] : G.ForestPairwiseNegCorrAt :=
  kahnWinklerMultigraphConjecture_iff.mp h α β G

private lemma mem_forestSets_ofSimpleGraph_iff {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} :
    S ∈ (Graph.ofSimpleGraph G).forestSets ↔
      S ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet S).IsAcyclic := by
  rw [mem_forestSets_iff, edgeSet_ofSimpleGraph, restrict_eq_deleteEdges, edgeSet_ofSimpleGraph,
    ofSimpleGraph_deleteEdges, isForest_ofSimpleGraph_iff]
  refine and_congr_right fun hS ↦ ?_
  have hEq : G.deleteEdges (G.edgeSet \ S) = SimpleGraph.fromEdgeSet S := by
    apply SimpleGraph.edgeSet_injective
    rw [SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    refine ⟨fun ⟨heG, hnot⟩ ↦ ?_, fun ⟨heS, _⟩ ↦ ⟨hS heS, fun ⟨_, hnS⟩ ↦ hnS heS⟩⟩
    exact ⟨by by_contra hn; exact hnot ⟨heG, hn⟩, G.not_isDiag_of_mem_edgeSet heG⟩
  rw [hEq]

private lemma ncard_ofSimpleGraph_forestSets_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : Set (Sym2 V) → Prop)
    [DecidablePred (fun F : SimpleGraph V ↦ P F.edgeSet)] :
    {S ∈ (Graph.ofSimpleGraph G).forestSets | P S}.ncard =
      (G.forestFinset.filter fun F ↦ P F.edgeSet).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun S _ ↦ SimpleGraph.fromEdgeSet S) ?_ ?_ ?_
  · intro S ⟨hS, hPS⟩
    rw [mem_forestSets_ofSimpleGraph_iff] at hS
    have hedge : (SimpleGraph.fromEdgeSet S).edgeSet = S := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.mpr fun e heS hd ↦ G.not_isDiag_of_mem_edgeSet (hS.1 heS) hd
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_forestFinset_iff]
    refine ⟨⟨?_, hS.2⟩, hedge.symm ▸ hPS⟩
    rw [SimpleGraph.fromEdgeSet_le]; exact Set.sdiff_subset.trans hS.1
  · intro S₁ S₂ ⟨hS₁, _⟩ ⟨hS₂, _⟩ hEq
    rw [mem_forestSets_ofSimpleGraph_iff] at hS₁ hS₂
    have h₁ : (SimpleGraph.fromEdgeSet S₁).edgeSet = S₁ := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.mpr fun e heS hd ↦ G.not_isDiag_of_mem_edgeSet (hS₁.1 heS) hd
    have h₂ : (SimpleGraph.fromEdgeSet S₂).edgeSet = S₂ := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.mpr fun e heS hd ↦ G.not_isDiag_of_mem_edgeSet (hS₂.1 heS) hd
    rw [← h₁, ← h₂, hEq]
  · intro F hF
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_forestFinset_iff] at hF
    refine ⟨F.edgeSet, ⟨?_, hF.2⟩, SimpleGraph.fromEdgeSet_edgeSet F⟩
    rw [mem_forestSets_ofSimpleGraph_iff]
    exact ⟨SimpleGraph.edgeSet_mono hF.1.1, (SimpleGraph.fromEdgeSet_edgeSet F).symm ▸ hF.1.2⟩

/-- The multigraph forest count of `Graph.ofSimpleGraph G` equals `G.forestCount`. -/
@[simp]
theorem forestCount_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).forestCount = G.forestCount := by
  classical
  have h := ncard_ofSimpleGraph_forestSets_filter G (fun _ ↦ True)
  simp only [Set.sep_true, Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at h
  rwa [forestCount_def, SimpleGraph.forestCount_def]

/-- Marginal forest inclusion probabilities on `Graph.ofSimpleGraph G` agree with
`SimpleGraph.forestProb`. -/
@[simp]
theorem forestProb_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    (Graph.ofSimpleGraph G).forestProb e = G.forestProb e := by
  classical
  rw [forestProb_def, forestCount_ofSimpleGraph,
    ncard_ofSimpleGraph_forestSets_filter G (fun S ↦ e ∈ S), SimpleGraph.forestProb_def,
    SimpleGraph.forestEdgeCount_eq_card_filter]

/-- Joint forest inclusion probabilities on `Graph.ofSimpleGraph G` agree with
`SimpleGraph.forestJointProb`. -/
@[simp]
theorem forestJointProb_ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e f : Sym2 V) :
    (Graph.ofSimpleGraph G).forestJointProb e f = G.forestJointProb e f := by
  classical
  rw [forestJointProb_def, forestCount_ofSimpleGraph,
    ncard_ofSimpleGraph_forestSets_filter G (fun S ↦ e ∈ S ∧ f ∈ S),
    SimpleGraph.forestJointProb_def, SimpleGraph.forestPairCount_eq_card_filter]

/-- Pairwise forest negative correlation on `Graph.ofSimpleGraph G` is equivalent to
`G.ForestPairwiseNegCorrAt`. -/
theorem forestPairwiseNegCorrAt_ofSimpleGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).ForestPairwiseNegCorrAt ↔ G.ForestPairwiseNegCorrAt := by
  simp [forestPairwiseNegCorrAt_iff, SimpleGraph.forestPairwiseNegCorrAt_iff]

/-- The multigraph Kahn--Winkler conjecture unconditionally implies the simple-graph
Kahn--Winkler conjecture. -/
theorem KahnWinklerMultigraphConjecture.kahnWinklerConjecture
    (h : KahnWinklerMultigraphConjecture) : SimpleGraph.KahnWinklerConjecture := by
  rw [SimpleGraph.kahnWinklerConjecture_iff_fin]
  intro n G
  have hV : Finite V(Graph.ofSimpleGraph G) := Subtype.finite
  have hE : Finite E(Graph.ofSimpleGraph G) := Subtype.finite
  exact (forestPairwiseNegCorrAt_ofSimpleGraph_iff G).mp
    (h.forestPairwiseNegCorrAt (Graph.ofSimpleGraph G))

end MultigraphForest

end Graph
