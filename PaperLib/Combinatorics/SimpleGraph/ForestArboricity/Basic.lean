module

public import PaperLib.Combinatorics.SimpleGraph.Arboricity

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Forest Arboricity, Reduced Arboricity, and Classical Graph Bounds

This module defines the classical Nash–Williams forest arboricity `PaperLib.SimpleGraph.arboricity`
and the reduced arboricity `PaperLib.SimpleGraph.reducedArboricity` (`arboricity G - 1`) on finite
simple graphs `[Finite V]`, establishes their cover-to-partition and Nash–Williams density
characterizations, proves monotonicity, isomorphism invariance, and edge-count bounds, and computes
exact formulas for complete graphs, complete bipartite graphs, paths, cycles, and concrete
witnesses. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.arboricity`: minimum number of edge-disjoint forests partitioning `E(G)`.
- `PaperLib.SimpleGraph.reducedArboricity`: `arboricity G - 1` (`0` when `G` has no edges).
- `PaperLib.SimpleGraph.bipDensity`: guarded bipartite edge density `s * t / (s + t - 1)`.

## Main results

- **Arboricity and reduced arboricity**: `PaperLib.SimpleGraph.arboricity_def`,
  `PaperLib.SimpleGraph.reducedArboricity_def`, `PaperLib.SimpleGraph.arboricity_le_iff`,
  `PaperLib.SimpleGraph.le_arboricity_iff`, `PaperLib.SimpleGraph.reducedArboricity_le_iff`.
- **Cover-to-partition thinning**:
  `PaperLib.SimpleGraph.exists_acyclic_edgePartition_of_cover`,
  `PaperLib.SimpleGraph.arboricity_le_of_cover`,
  `PaperLib.SimpleGraph.reducedArboricity_le_of_cover`.
- **Nash–Williams characterizations**:
  `PaperLib.SimpleGraph.arboricity_le_iff_maximalOneDensity_le`,
  `PaperLib.SimpleGraph.arboricity_eq_ceil_maximalOneDensity`,
  `PaperLib.SimpleGraph.reducedArboricity_le_iff_maximalOneDensity_le`,
  `PaperLib.SimpleGraph.reducedArboricity_eq_ceil_maximalOneDensity_sub_one`,
  `PaperLib.SimpleGraph.reducedArboricity_eq_sup_finset`,
  `PaperLib.SimpleGraph.subgraph_reducedArboricity_bound`,
  `PaperLib.SimpleGraph.exists_subgraph_attains_reducedArboricity`.
- **Zero and acyclicity characterizations**: `PaperLib.SimpleGraph.arboricity_bot`,
  `PaperLib.SimpleGraph.reducedArboricity_bot`,
  `PaperLib.SimpleGraph.arboricity_eq_zero_iff`,
  `PaperLib.SimpleGraph.one_le_arboricity_iff`,
  `PaperLib.SimpleGraph.reducedArboricity_add_one_eq_arboricity`,
  `PaperLib.SimpleGraph.reducedArboricity_eq_zero_iff_isAcyclic`.
- **Monotonicity, isomorphism invariance, and edge bounds**:
  `PaperLib.SimpleGraph.arboricity_mono`,
  `PaperLib.SimpleGraph.reducedArboricity_mono`,
  `PaperLib.SimpleGraph.arboricity_le_of_isContained`,
  `PaperLib.SimpleGraph.reducedArboricity_le_of_isContained`,
  `PaperLib.SimpleGraph.reducedArboricity_induce_le`,
  `PaperLib.SimpleGraph.reducedArboricity_subgraph_le`,
  `PaperLib.SimpleGraph.Iso.arboricity_eq`,
  `PaperLib.SimpleGraph.Iso.reducedArboricity_eq`,
  `PaperLib.SimpleGraph.ncard_edgeSet_le_arboricity_mul`,
  `PaperLib.SimpleGraph.ncard_edgeSet_le_reducedArboricity_add_one_mul`,
  `PaperLib.SimpleGraph.ncard_edgeSet_induce_le_reducedArboricity_add_one_mul`.
- **Bipartite density and classical graph families**:
  `PaperLib.SimpleGraph.bipDensity_def`, `PaperLib.SimpleGraph.bipDensity_zero_left`,
  `PaperLib.SimpleGraph.bipDensity_zero_right`, `PaperLib.SimpleGraph.bipDensity_of_pos`,
  `PaperLib.SimpleGraph.bipDensity_nonneg`, `PaperLib.SimpleGraph.bipDensity_comm`,
  `PaperLib.SimpleGraph.bipDensity_mono_left`, `PaperLib.SimpleGraph.bipDensity_mono_right`,
  `PaperLib.SimpleGraph.bipDensity_mono`,
  `PaperLib.SimpleGraph.reducedArboricity_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.reducedArboricity_completeBipartiteGraph_fin`,
  `PaperLib.SimpleGraph.reducedArboricity_completeGraph`,
  `PaperLib.SimpleGraph.reducedArboricity_completeGraph_fin`,
  `PaperLib.SimpleGraph.reducedArboricity_pathGraph`,
  `PaperLib.SimpleGraph.isAcyclic_cycleGraph_deleteEdges_singleton`,
  `PaperLib.SimpleGraph.reducedArboricity_cycleGraph`,
  `PaperLib.SimpleGraph.reducedArboricity_cycleGraph_of_three_le`,
  `PaperLib.SimpleGraph.reducedArboricity_cycleGraph_of_lt_three`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.reducedArboricity_completeGraph_four`,
  `PaperLib.SimpleGraph.reducedArboricity_completeGraph_five`,
  `PaperLib.SimpleGraph.reducedArboricity_completeBipartiteGraph_three_four`,
  `PaperLib.SimpleGraph.reducedArboricity_cycleGraph_three`,
  `PaperLib.SimpleGraph.reducedArboricity_pathGraph_four`.

## References

- C. St. J. A. Nash-Williams (1961), *Edge-disjoint spanning trees of finite graphs*, Journal of the
  London Mathematical Society **36**, 445–450, `doi:10.1112/jlms/s1-36.1.445`.
- C. St. J. A. Nash-Williams (1964), *Decomposition of finite graphs into forests*, Journal of the
  London Mathematical Society **39**, 12, `doi:10.1112/jlms/s1-39.1.12`.
- R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-3-662-53622-3`.
- J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-1-84628-970-5`.
* Nursultan Kuanyshov, Islam Yeginbay, *Arboricity and Simplicial Geometric Category of Wedges
  and Joins of Graphs*, arXiv:2609.20606 (2026) (source licensed under CC BY 4.0).

## Tags

simple graph, arboricity, reduced arboricity, forest decomposition, Nash-Williams
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Finset

/-! ### 1. Arboricity and Reduced Arboricity -/

section ArboricityDef

variable {V : Type*}

/-- The *arboricity* of a finite simple graph `G`, defined as the minimum number `k : ℕ` of
pairwise edge-disjoint acyclic spanning subgraphs (forests) partitioning `E(G)`. -/
@[expose]
noncomputable def arboricity [Finite V] (G : SimpleGraph V) : ℕ :=
  let _ : Finite V := inferInstance
  sInf {k : ℕ | ∃ F : Fin k → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)}

/-- Definitional expansion of `PaperLib.SimpleGraph.arboricity`. -/
theorem arboricity_def [Finite V] (G : SimpleGraph V) :
    arboricity G =
      sInf {k : ℕ | ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)} :=
  rfl

/-- The *reduced arboricity* of a finite simple graph `G`, defined as `arboricity G - 1`
(equal to `0` when `G` has no edges). -/
@[expose]
noncomputable def reducedArboricity [Finite V] (G : SimpleGraph V) : ℕ :=
  arboricity G - 1

/-- Definitional expansion of `PaperLib.SimpleGraph.reducedArboricity`. -/
theorem reducedArboricity_def [Finite V] (G : SimpleGraph V) :
    reducedArboricity G = arboricity G - 1 :=
  rfl

private lemma exists_acyclic_edgePartition_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ F : Fin #G.edgeFinset → SimpleGraph V,
      (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  classical
  let eqv : Fin #G.edgeFinset ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let F : Fin #G.edgeFinset → SimpleGraph V := fun i ↦ fromEdgeSet {(eqv i).val}
  have hedge : ∀ i, (F i).edgeSet = {(eqv i).val} := fun i ↦
    edgeSet_fromEdgeSet_of_subset (Set.singleton_subset_iff.mpr (mem_edgeFinset.mp
        (eqv i).property))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hcard : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]
    have hsub : c.edges.toFinset ⊆ {(eqv i).val} := fun e he ↦ by
      rw [Finset.mem_singleton]
      have heF : e ∈ (F i).edgeSet := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rwa [hedge i, Set.mem_singleton_iff] at heF
    have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  · intro i u v huv
    have he : s(u, v) ∈ (F i).edgeSet := huv
    rw [hedge i, Set.mem_singleton_iff] at he
    exact G.mem_edgeSet.mp (he ▸ mem_edgeFinset.mp (eqv i).property)
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
    · have he : s(u, v) ∈ (F i).edgeSet := hi
      rw [hedge i, Set.mem_singleton_iff] at he
      exact G.mem_edgeSet.mp (he ▸ mem_edgeFinset.mp (eqv i).property)
    · let e : G.edgeFinset := ⟨s(u, v), mem_edgeFinset.mpr huv⟩
      refine ⟨eqv.symm e, ?_⟩
      rw [← mem_edgeSet, hedge, eqv.apply_symm_apply]
      exact Set.mem_singleton _
  · intro i j hij
    rw [hedge i, hedge j, Set.disjoint_singleton]
    exact fun h ↦ hij (eqv.injective (Subtype.ext h))

private lemma exists_acyclic_edgePartition_pad {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (F : Fin k → SimpleGraph V) (hAcyc : ∀ i, (F i).IsAcyclic) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) (hDisj : Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) :
    ∃ F' : Fin m → SimpleGraph V,
      (∀ i, (F' i).IsAcyclic) ∧ (∀ i, F' i ≤ G) ∧ (⨆ i, F' i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F' i).edgeSet (F' j).edgeSet) := by
  classical
  let F' : Fin m → SimpleGraph V := fun i ↦ if h : i.val < k then F ⟨i.val, h⟩ else ⊥
  refine ⟨F', fun i ↦ ?_, fun i ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · dsimp only [F']
    split_ifs
    · exact hAcyc _
    · exact isAcyclic_bot
  · dsimp only [F']
    split_ifs
    · exact hLe _
    · exact bot_le
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
    · dsimp only [F'] at hi
      split_ifs at hi
      · exact hLe _ hi
      · simp only [bot_adj] at hi
    · rw [← hSup, iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      refine ⟨⟨i.val, i.isLt.trans_le hkm⟩, ?_⟩
      dsimp only [F']
      simp only [dite_eq_left i.isLt]
      exact hi
  · dsimp only [F']
    split_ifs with hi hj hj
    · exact hDisj (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [edgeSet_bot]
      exact disjoint_bot_right
    · rw [edgeSet_bot]
      exact disjoint_bot_left
    · rw [edgeSet_bot]
      exact disjoint_bot_left

private lemma arboricity_mem [Finite V] (G : SimpleGraph V) :
    ∃ F : Fin (arboricity G) → SimpleGraph V,
      (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  exact Nat.sInf_mem (s := {k : ℕ | ∃ F : Fin k → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)})
    ⟨#G.edgeFinset, exists_acyclic_edgePartition_card_edgeFinset G⟩

/-- A finite simple graph `G` has `arboricity G ≤ k` if and only if `G` admits an edge partition
into `k` acyclic spanning subgraphs (forests). -/
theorem arboricity_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    arboricity G ≤ k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  refine ⟨fun hk ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := arboricity_mem G
  exact exists_acyclic_edgePartition_pad hk F hAcyc hLe hSup hDisj

/-- Lower-bound characterization of `PaperLib.SimpleGraph.arboricity`: `k ≤ arboricity G` if and
only if every forest edge-partition of `G` uses at least `k` forests. -/
theorem le_arboricity_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ arboricity G ↔
      ∀ m, (∃ F : Fin m → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (arboricity_le_iff.mpr hm),
    fun h ↦ h (arboricity G) (arboricity_le_iff.mp le_rfl)⟩

/-- A finite simple graph `G` has `reducedArboricity G ≤ t` if and only if `G` admits an edge
partition into `t + 1` forests. -/
theorem reducedArboricity_le_iff [Finite V] {G : SimpleGraph V} {t : ℕ} :
    reducedArboricity G ≤ t ↔
      ∃ F : Fin (t + 1) → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  rw [reducedArboricity_def, Nat.sub_le_iff_le_add, arboricity_le_iff]

/-- **Cover-to-partition thinning**: any cover of `G` by `k` forests `F : Fin k → SimpleGraph V`
can be thinned (by assigning each edge to the least `i` containing it) into a pairwise
edge-disjoint forest partition of `G`. -/
theorem exists_acyclic_edgePartition_of_cover {G : SimpleGraph V} {k : ℕ}
    (F : Fin k → SimpleGraph V) (hAcyc : ∀ i, (F i).IsAcyclic) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) :
    ∃ F' : Fin k → SimpleGraph V,
      (∀ i, (F' i).IsAcyclic) ∧ (∀ i, F' i ≤ G) ∧ (⨆ i, F' i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F' i).edgeSet (F' j).edgeSet) ∧ (∀ i, F' i ≤ F i) := by
  classical
  let F' : Fin k → SimpleGraph V := fun i ↦
    { Adj := fun u v ↦ (F i).Adj u v ∧ ∀ j : Fin k, j < i → ¬(F j).Adj u v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun j hj hadj ↦ h.2 j hj hadj.symm⟩⟩
      loopless := ⟨fun x h ↦ (F i).loopless.irrefl x h.1⟩ }
  have hF'le : ∀ i, F' i ≤ F i := fun _ _ _ h ↦ h.1
  refine ⟨F', fun i ↦ (hAcyc i).anti (hF'le i), fun i ↦ (hF'le i).trans (hLe i), ?_, ?_, hF'le⟩
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ (hF'le i).trans (hLe i) hi, fun huv ↦ ?_⟩
    rw [← hSup, iSup_adj] at huv
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (F i).Adj u v
    obtain ⟨i₀, hi₀⟩ := huv
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let m := S.min' hSne
    refine ⟨m, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj hadj ↦ ?_⟩
    have hmle : m ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    exact (not_le_of_gt hj) hmle
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hej.2 i hlt hei.1
      · exact hei.2 j hlt hej.1

/-- A finite simple graph covered by `k` forests has `arboricity G ≤ k`. -/
theorem arboricity_le_of_cover [Finite V] {G : SimpleGraph V} {k : ℕ}
    (F : Fin k → SimpleGraph V) (hAcyc : ∀ i, (F i).IsAcyclic) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) : arboricity G ≤ k := by
  obtain ⟨F', hA, hL, hS, hD, _⟩ := exists_acyclic_edgePartition_of_cover F hAcyc hLe hSup
  exact arboricity_le_iff.mpr ⟨F', hA, hL, hS, hD⟩

/-- A finite simple graph covered by `m + 1` forests has `reducedArboricity G ≤ m`. -/
theorem reducedArboricity_le_of_cover [Finite V] {G : SimpleGraph V} {m : ℕ}
    (F : Fin (m + 1) → SimpleGraph V) (hAcyc : ∀ i, (F i).IsAcyclic) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) : reducedArboricity G ≤ m := by
  obtain ⟨F', hA, hL, hS, hD, _⟩ := exists_acyclic_edgePartition_of_cover F hAcyc hLe hSup
  exact reducedArboricity_le_iff.mpr ⟨F', hA, hL, hS, hD⟩

end ArboricityDef

/-! ### 2. Nash–Williams Formulas and Zero / Acyclicity Characterizations -/

section NashWilliamsFormulas

variable {V : Type*}

/-- **Nash–Williams upper-bound equivalence**: `arboricity G ≤ k ↔ G.maximalOneDensity ≤ k`. -/
theorem arboricity_le_iff_maximalOneDensity_le [Finite V] {G : SimpleGraph V} {k : ℕ} :
    arboricity G ≤ k ↔ G.maximalOneDensity ≤ (k : ℝ) :=
  arboricity_le_iff.trans (exists_acyclic_edgePartition_iff_maximalOneDensity_le G k)

/-- **Nash–Williams arboricity formula**: `arboricity G = ⌈G.maximalOneDensity⌉₊`. -/
theorem arboricity_eq_ceil_maximalOneDensity [Finite V] (G : SimpleGraph V) :
    arboricity G = Nat.ceil G.maximalOneDensity := by
  refine le_antisymm ?_ ?_
  · exact arboricity_le_iff_maximalOneDensity_le.mpr (Nat.le_ceil G.maximalOneDensity)
  · exact Nat.ceil_le.mpr (arboricity_le_iff_maximalOneDensity_le.mp le_rfl)

/-- **Nash–Williams bound for reduced arboricity**:
`reducedArboricity G ≤ t ↔ G.maximalOneDensity ≤ t + 1`. -/
theorem reducedArboricity_le_iff_maximalOneDensity_le [Finite V] {G : SimpleGraph V} {t : ℕ} :
    reducedArboricity G ≤ t ↔ G.maximalOneDensity ≤ ((t + 1 : ℕ) : ℝ) := by
  rw [reducedArboricity_def, Nat.sub_le_iff_le_add, arboricity_le_iff_maximalOneDensity_le]

/-- **Nash–Williams reduced arboricity formula**:
`reducedArboricity G = ⌈G.maximalOneDensity⌉₊ - 1`. -/
theorem reducedArboricity_eq_ceil_maximalOneDensity_sub_one [Finite V] (G : SimpleGraph V) :
    reducedArboricity G = Nat.ceil G.maximalOneDensity - 1 := by
  rw [reducedArboricity_def, arboricity_eq_ceil_maximalOneDensity]

/-- Explicit `Finset.sup` form of the Nash–Williams formula for `reducedArboricity G`. -/
theorem reducedArboricity_eq_sup_finset [Fintype V] (G : SimpleGraph V) :
    reducedArboricity G =
      (Finset.univ.filter fun S : Finset V ↦ 2 ≤ #S).sup fun S ↦
        Nat.ceil (((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((#S : ℝ) - 1)) - 1 := by
  rw [reducedArboricity_eq_ceil_maximalOneDensity_sub_one]
  refine le_antisymm ?_ ?_
  · by_cases hV : 2 ≤ Fintype.card V
    · obtain ⟨S, hS, hSeq⟩ :=
        G.exists_ncard_edgeSet_induce_div_sub_eq_maximalAlphaDensity (α := 1) (by norm_num) hV
      rw [← maximalOneDensity_def] at hSeq
      rw [← hSeq]
      exact Finset.le_sup (f := fun T : Finset V ↦
        Nat.ceil (((G.induce (T : Set V)).edgeSet.ncard : ℝ) / ((#T : ℝ) - 1)) - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
    · have hm0 : G.maximalOneDensity = 0 := by
        rw [maximalOneDensity_def]
        exact maximalAlphaDensity_eq_zero_of_card_lt_two G 1 (by omega)
      rw [hm0, Nat.ceil_zero, Nat.zero_sub]
      exact Nat.zero_le _
  · refine Finset.sup_le fun S hS ↦ ?_
    have hS2 : 2 ≤ #S := (Finset.mem_filter.mp hS).2
    have hle := G.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity (α := 1) (by norm_num) hS2
    rw [← maximalOneDensity_def] at hle
    exact Nat.sub_le_sub_right (Nat.ceil_mono hle) 1

/-- Every subgraph `H` of `G` on at least `2` vertices gives a lower bound
`⌈|E(H)| / (|V(H)| - 1)⌉₊ - 1 ≤ reducedArboricity G`. -/
theorem subgraph_reducedArboricity_bound [Finite V] {G : SimpleGraph V} (H : G.Subgraph)
    (hH : 2 ≤ H.verts.ncard) :
    Nat.ceil ((H.coe.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1)) - 1 ≤
      reducedArboricity G := by
  rw [reducedArboricity_eq_ceil_maximalOneDensity_sub_one]
  have hm0 : 0 ≤ G.maximalOneDensity := by
    rw [maximalOneDensity_def]
    exact G.maximalAlphaDensity_nonneg 1
  have hle : (H.coe.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤ G.maximalOneDensity := by
    have hsub := (maximalAlphaDensity_le_iff_forall_subgraph (G := G) (α := 1)
      (m := G.maximalOneDensity) (by norm_num) hm0).mp
      (by rw [maximalOneDensity_def])
    exact hsub H hH
  exact Nat.sub_le_sub_right (Nat.ceil_mono hle) 1

/-- When `G` has at least one edge, some induced subgraph `H` on at least `2` vertices attains
`reducedArboricity G = ⌈|E(H)| / (|V(H)| - 1)⌉₊ - 1`. -/
theorem exists_subgraph_attains_reducedArboricity [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    ∃ H : G.Subgraph, H.IsInduced ∧ 2 ≤ H.verts.ncard ∧
      reducedArboricity G =
        Nat.ceil ((H.coe.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1)) - 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨e, he⟩ := hG
  have hV : 2 ≤ Fintype.card V := by
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he
      exact Fintype.one_lt_card_iff.mpr ⟨u, v, hadj.ne⟩
  obtain ⟨S, hS, hSeq⟩ :=
    G.exists_ncard_edgeSet_induce_div_sub_eq_maximalAlphaDensity (α := 1) (by norm_num) hV
  rw [← maximalOneDensity_def] at hSeq
  let H : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hHind : H.IsInduced := fun _ hu _ hv huv ↦ ⟨hu, hv, huv⟩
  have hverts : H.verts.ncard = #S := by simp [H]
  have hiso : H.coe ≃g G.induce (S : Set V) :=
    ⟨Equiv.refl _, fun {a b} ↦ ⟨fun h ↦ ⟨a.property, b.property, h⟩, fun h ↦ h.2.2⟩⟩
  have hedges : H.coe.edgeSet.ncard = (G.induce (S : Set V)).edgeSet.ncard := by
    rw [← H.coe.coe_edgeFinset, Set.ncard_coe_finset,
      ← (G.induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset, hiso.card_edgeFinset_eq]
  refine ⟨H, hHind, hverts ▸ hS, ?_⟩
  rw [reducedArboricity_eq_ceil_maximalOneDensity_sub_one, hverts, hedges, hSeq]

/-- The empty graph `⊥` has arboricity `0`. -/
@[simp]
theorem arboricity_bot [Finite V] : arboricity (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (by
    rw [arboricity_le_iff_maximalOneDensity_le, maximalOneDensity_def, maximalAlphaDensity_bot]
    norm_num)

/-- The empty graph `⊥` has reduced arboricity `0`. -/
@[simp]
theorem reducedArboricity_bot [Finite V] : reducedArboricity (⊥ : SimpleGraph V) = 0 := by
  rw [reducedArboricity_def, arboricity_bot]

/-- A finite simple graph has arboricity `0` if and only if it is edgeless (`⊥`). -/
theorem arboricity_eq_zero_iff [Finite V] {G : SimpleGraph V} : arboricity G = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ arboricity_bot⟩
  obtain ⟨F, _, _, hSup, _⟩ := arboricity_le_iff.mp h.le
  rw [← hSup, iSup_of_empty]

/-- A finite simple graph has arboricity at least `1` if and only if it has at least one edge. -/
theorem one_le_arboricity_iff [Finite V] {G : SimpleGraph V} :
    1 ≤ arboricity G ↔ G.edgeSet.Nonempty := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, arboricity_eq_zero_iff, edgeSet_nonempty]

/-- When `G` has at least one edge, `reducedArboricity G + 1 = arboricity G`. -/
theorem reducedArboricity_add_one_eq_arboricity [Finite V] {G : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) : reducedArboricity G + 1 = arboricity G := by
  rw [reducedArboricity_def]
  exact Nat.sub_add_cancel (one_le_arboricity_iff.mpr hG)

/-- A finite simple graph has reduced arboricity `0` if and only if it is acyclic (a forest). -/
theorem reducedArboricity_eq_zero_iff_isAcyclic [Finite V] {G : SimpleGraph V} :
    reducedArboricity G = 0 ↔ G.IsAcyclic := by
  rw [← Nat.le_zero, reducedArboricity_le_iff]
  refine ⟨fun ⟨F, hAcyc, _, hSup, _⟩ ↦ ?_, fun hG ↦ ?_⟩
  · have hEq : F 0 = G := by simpa [iSup_unique] using hSup
    exact hEq ▸ hAcyc 0
  · refine ⟨fun _ ↦ G, fun _ ↦ hG, fun _ ↦ le_rfl, iSup_const, fun i j hij ↦ ?_⟩
    exact (hij (Fin.ext (by omega))).elim

end NashWilliamsFormulas

/-! ### 3. Monotonicity, Isomorphism Invariance, and Edge Bounds -/

section MonotonicityAndBounds

variable {V W : Type*}

/-- Subgraph-containment monotonicity of `PaperLib.SimpleGraph.arboricity`: `H ⊑ G` implies
`arboricity H ≤ arboricity G`. -/
theorem arboricity_le_of_isContained [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H ⊑ G) : arboricity H ≤ arboricity G := by
  rw [arboricity_le_iff_maximalOneDensity_le]
  have h1 : H.maximalOneDensity ≤ G.maximalOneDensity := by
    rw [maximalOneDensity_def, maximalOneDensity_def]
    exact maximalAlphaDensity_le_of_isContained h 1
  exact h1.trans (arboricity_le_iff_maximalOneDensity_le.mp le_rfl)

/-- Spanning-subgraph monotonicity of `PaperLib.SimpleGraph.arboricity`. -/
theorem arboricity_mono [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    arboricity H ≤ arboricity G :=
  arboricity_le_of_isContained (IsContained.of_le hHG)

/-- Subgraph-containment monotonicity of `PaperLib.SimpleGraph.reducedArboricity`. -/
theorem reducedArboricity_le_of_isContained [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H ⊑ G) : reducedArboricity H ≤ reducedArboricity G :=
  Nat.sub_le_sub_right (arboricity_le_of_isContained h) 1

/-- Spanning-subgraph monotonicity of `PaperLib.SimpleGraph.reducedArboricity`. -/
theorem reducedArboricity_mono [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    reducedArboricity H ≤ reducedArboricity G :=
  Nat.sub_le_sub_right (arboricity_mono hHG) 1

/-- Induced-subgraph monotonicity of `PaperLib.SimpleGraph.reducedArboricity`. -/
theorem reducedArboricity_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    reducedArboricity (G.induce s) ≤ reducedArboricity G :=
  reducedArboricity_le_of_isContained (Copy.induce G s).isContained

/-- Arbitrary-subgraph monotonicity of `PaperLib.SimpleGraph.reducedArboricity`. -/
theorem reducedArboricity_subgraph_le [Finite V] {G : SimpleGraph V} (H : G.Subgraph) :
    reducedArboricity H.coe ≤ reducedArboricity G :=
  reducedArboricity_le_of_isContained H.coe_isContained

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.arboricity`. -/
theorem Iso.arboricity_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : arboricity G = arboricity H :=
  le_antisymm (arboricity_le_of_isContained e.isContained)
    (arboricity_le_of_isContained e.isContained')

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.reducedArboricity`. -/
theorem Iso.reducedArboricity_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : reducedArboricity G = reducedArboricity H :=
  le_antisymm (reducedArboricity_le_of_isContained e.isContained)
    (reducedArboricity_le_of_isContained e.isContained')

/-- **Arboricity edge bound**: a finite nonempty simple graph `G` has at most
`arboricity G * (Nat.card V - 1)` edges. -/
theorem ncard_edgeSet_le_arboricity_mul [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ arboricity G * (Nat.card V - 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨F, hAcyc, _, hSup, _⟩ := arboricity_le_iff.mp (le_refl (arboricity G))
  have hsub :
      G.edgeFinset ⊆ Finset.univ.biUnion fun i : Fin (arboricity G) ↦ (F i).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, ← hSup, iSup_adj] at he
      obtain ⟨i, hi⟩ := he
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_edgeFinset.mpr hi⟩
  have hsum : G.edgeSet.ncard ≤ ∑ i : Fin (arboricity G), (F i).edgeSet.ncard := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (F i).coe_edgeFinset, Set.ncard_coe_finset]
  have hbound : ∀ i : Fin (arboricity G), (F i).edgeSet.ncard ≤ Nat.card V - 1 := fun i ↦ by
    have hbd := (hAcyc i).ncard_edgeSet_add_one_le_card
    omega
  refine hsum.trans ((Finset.sum_le_sum fun i _ ↦ hbound i).trans_eq ?_)
  simp

/-- **Reduced-arboricity edge bound**: a finite nonempty simple graph `G` has at most
`(reducedArboricity G + 1) * (Nat.card V - 1)` edges. -/
theorem ncard_edgeSet_le_reducedArboricity_add_one_mul [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (reducedArboricity G + 1) * (Nat.card V - 1) := by
  have harb : arboricity G ≤ reducedArboricity G + 1 := by
    rw [reducedArboricity_def]
    omega
  exact (ncard_edgeSet_le_arboricity_mul G).trans (Nat.mul_le_mul_right _ harb)

/-- **Induced-subgraph edge bound**: for every nonempty `S : Finset V`,
`(G.induce (S : Set V)).edgeSet.ncard ≤ (reducedArboricity G + 1) * (#S - 1)`. -/
theorem ncard_edgeSet_induce_le_reducedArboricity_add_one_mul [Finite V] (G : SimpleGraph V)
    {S : Finset V} (hS : S.Nonempty) :
    (G.induce (S : Set V)).edgeSet.ncard ≤ (reducedArboricity G + 1) * (#S - 1) := by
  have hne : Nonempty (S : Set V) := hS.coe_sort
  have hbd := ncard_edgeSet_le_reducedArboricity_add_one_mul (G.induce (S : Set V))
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hbd
  exact hbd.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (reducedArboricity_induce_le G _) 1))

end MonotonicityAndBounds

/-! ### 4. Bipartite Density and Exact Graph Family Formulas -/

section BipartiteDensity

/-- The bipartite edge density `s * t / (s + t - 1)` for nonnegative integers `s, t`,
explicitly guarded to return `0` when `s = 0` or `t = 0`. -/
@[expose]
noncomputable def bipDensity (s t : ℕ) : ℝ :=
  if s = 0 ∨ t = 0 then 0 else ((s * t : ℕ) : ℝ) / ((s + t - 1 : ℕ) : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.bipDensity`. -/
theorem bipDensity_def (s t : ℕ) :
    bipDensity s t = if s = 0 ∨ t = 0 then 0 else ((s * t : ℕ) : ℝ) / ((s + t - 1 : ℕ) : ℝ) :=
  rfl

@[simp]
theorem bipDensity_zero_left (t : ℕ) : bipDensity 0 t = 0 := by
  simp [bipDensity_def]

@[simp]
theorem bipDensity_zero_right (s : ℕ) : bipDensity s 0 = 0 := by
  simp [bipDensity_def]

@[simp]
theorem bipDensity_of_pos {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    bipDensity s t = (s : ℝ) * (t : ℝ) / ((s : ℝ) + (t : ℝ) - 1) := by
  rw [bipDensity_def, ite_eq_right]
  · rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  · omega

/-- `PaperLib.SimpleGraph.bipDensity` is always nonnegative. -/
theorem bipDensity_nonneg (s t : ℕ) : 0 ≤ bipDensity s t := by
  rw [bipDensity_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Symmetry of `PaperLib.SimpleGraph.bipDensity`. -/
theorem bipDensity_comm (s t : ℕ) : bipDensity s t = bipDensity t s := by
  rw [bipDensity_def, bipDensity_def]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht, mul_comm, add_comm]

/-- Monotonicity of `PaperLib.SimpleGraph.bipDensity` in its first argument. -/
theorem bipDensity_mono_left {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (t : ℕ) :
    bipDensity s₁ t ≤ bipDensity s₂ t := by
  rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁
  · simpa using bipDensity_nonneg s₂ t
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs
      rw [bipDensity_of_pos hs₁ ht, bipDensity_of_pos hs₂ ht]
      have hden₁ : (0 : ℝ) < (s₁ : ℝ) + (t : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (s₁ : ℝ) := Nat.one_le_cast.mpr hs₁
        have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
        linarith
      have hden₂ : (0 : ℝ) < (s₂ : ℝ) + (t : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (s₂ : ℝ) := Nat.one_le_cast.mpr hs₂
        have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
        linarith
      rw [div_le_div_iff₀ hden₁ hden₂]
      have hs1r : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
      have ht1r : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      have hdiff : 0 ≤ ((s₂ : ℝ) - (s₁ : ℝ)) * (t : ℝ) * ((t : ℝ) - 1) := by
        have : 0 ≤ (s₂ : ℝ) - (s₁ : ℝ) := sub_nonneg.mpr hs1r
        have : 0 ≤ (t : ℝ) - 1 := sub_nonneg.mpr ht1r
        positivity
      linarith

/-- Monotonicity of `PaperLib.SimpleGraph.bipDensity` in its second argument. -/
theorem bipDensity_mono_right (s : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    bipDensity s t₁ ≤ bipDensity s t₂ := by
  rw [bipDensity_comm s t₁, bipDensity_comm s t₂]
  exact bipDensity_mono_left ht s

/-- Joint monotonicity of `PaperLib.SimpleGraph.bipDensity` in both arguments. -/
theorem bipDensity_mono {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    bipDensity s₁ t₁ ≤ bipDensity s₂ t₂ :=
  (bipDensity_mono_left hs t₁).trans (bipDensity_mono_right s₂ ht)

end BipartiteDensity

section GraphFamilies

private lemma ncard_edgeSet_completeBipartiteGraph {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] :
    (completeBipartiteGraph V₁ V₂).edgeSet.ncard = Nat.card V₁ * Nat.card V₂ := by
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := V₁) (W₂ := V₂)
  rw [← (completeBipartiteGraph V₁ V₂).edgeSet.toFinite.cast_ncard_eq,
    ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard] at h
  exact_mod_cast h

/-- Exact reduced arboricity of a nonempty complete bipartite graph `K_{V₁, V₂}`:
`⌈|V₁| * |V₂| / (|V₁| + |V₂| - 1)⌉₊ - 1`. -/
theorem reducedArboricity_completeBipartiteGraph {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    [Nonempty V₁] [Nonempty V₂] :
    reducedArboricity (completeBipartiteGraph V₁ V₂) =
      Nat.ceil (bipDensity (Nat.card V₁) (Nat.card V₂)) - 1 := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  classical
  let G := completeBipartiteGraph V₁ V₂
  have hV1 : 0 < Nat.card V₁ := Nat.card_pos
  have hV2 : 0 < Nat.card V₂ := Nat.card_pos
  have hm1_eq : G.maximalOneDensity = bipDensity (Nat.card V₁) (Nat.card V₂) := by
    refine le_antisymm ?_ ?_
    · rw [maximalOneDensity_def, maximalAlphaDensity_le_iff (by norm_num) (bipDensity_nonneg _ _)]
      intro S _
      let A : Finset V₁ := Finset.univ.filter fun x ↦ Sum.inl x ∈ S
      let B : Finset V₂ := Finset.univ.filter fun y ↦ Sum.inr y ∈ S
      let eqv : (S : Set (V₁ ⊕ V₂)) ≃ (A : Set V₁) ⊕ (B : Set V₂) :=
        { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
            | Sum.inl x, hx => Sum.inl ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_coe.mp hx⟩)⟩
            | Sum.inr y, hy => Sum.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_coe.mp hy⟩)⟩
          invFun := fun
            | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, Finset.mem_coe.mpr
                (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2⟩
            | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, Finset.mem_coe.mpr
                (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2⟩
          left_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl
          right_inv := fun z ↦ by cases z <;> rfl }
      have hiso : G.induce (S : Set (V₁ ⊕ V₂)) ≃g
          completeBipartiteGraph (A : Set V₁) (B : Set V₂) :=
        { toEquiv := eqv
          map_rel_iff' := fun {u v} ↦ by
            rcases u with ⟨u | u, hu⟩ <;> rcases v with ⟨v | v, hv⟩ <;>
              simp [G, eqv] }
      have hScard : #S = #A + #B := by
        have hc := Fintype.card_congr eqv
        simpa [Fintype.card_sum] using hc
      have hedge : (G.induce (S : Set (V₁ ⊕ V₂))).edgeSet.ncard = #A * #B := by
        have h1 : (G.induce (S : Set (V₁ ⊕ V₂))).edgeSet.ncard =
            (completeBipartiteGraph (A : Set V₁) (B : Set V₂)).edgeSet.ncard := by
          rw [← (G.induce (S : Set (V₁ ⊕ V₂))).coe_edgeFinset, Set.ncard_coe_finset,
            ← (completeBipartiteGraph (A : Set V₁) (B : Set V₂)).coe_edgeFinset,
            Set.ncard_coe_finset, hiso.card_edgeFinset_eq]
        rw [h1, ncard_edgeSet_completeBipartiteGraph, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
          Set.ncard_coe_finset, Set.ncard_coe_finset]
      rw [hedge, hScard]
      rcases Nat.eq_zero_or_pos #A with hA0 | hApos
      · simp [hA0, bipDensity_nonneg]
      · rcases Nat.eq_zero_or_pos #B with hB0 | hBpos
        · simp [hB0, bipDensity_nonneg]
        · push_cast
          rw [← bipDensity_of_pos hApos hBpos]
          refine bipDensity_mono ?_ ?_
          · rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ A
          · rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ B
    · have hS2 : 2 ≤ #(Finset.univ : Finset (V₁ ⊕ V₂)) := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
        omega
      have hbd := G.ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity (α := 1) (by norm_num) hS2
      rw [← maximalOneDensity_def] at hbd
      have hiso : G.induce ((Finset.univ : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) ≃g G := by
        rw [Finset.coe_univ]; exact G.induceUnivIso
      have hedge : (G.induce ((Finset.univ : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂))).edgeSet.ncard =
          Nat.card V₁ * Nat.card V₂ := by
        rw [← (G.induce _).coe_edgeFinset, Set.ncard_coe_finset, hiso.card_edgeFinset_eq,
          ← Set.ncard_coe_finset, G.coe_edgeFinset, ncard_edgeSet_completeBipartiteGraph]
      have hcard : #(Finset.univ : Finset (V₁ ⊕ V₂)) = Nat.card V₁ + Nat.card V₂ := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      rw [hedge, hcard] at hbd
      push_cast at hbd
      rwa [← bipDensity_of_pos hV1 hV2] at hbd
  rw [reducedArboricity_eq_ceil_maximalOneDensity_sub_one, hm1_eq]

/-- Exact reduced arboricity of `completeBipartiteGraph (Fin m) (Fin n)` for `1 ≤ m` and
`1 ≤ n`. -/
theorem reducedArboricity_completeBipartiteGraph_fin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    reducedArboricity (completeBipartiteGraph (Fin m) (Fin n)) =
      Nat.ceil (bipDensity m n) - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Nat.card_fin] using
    (reducedArboricity_completeBipartiteGraph (V₁ := Fin m) (V₂ := Fin n))

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- Exact reduced arboricity of the complete graph `⊤` on `V` with `2 ≤ Nat.card V`:
`⌈|V| / 2⌉₊ - 1`. -/
theorem reducedArboricity_completeGraph {V : Type*} [Finite V] (hV : 2 ≤ Nat.card V) :
    reducedArboricity (⊤ : SimpleGraph V) = Nat.ceil ((Nat.card V : ℝ) / 2) - 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hVr : (2 : ℝ) ≤ (Nat.card V : ℝ) := Nat.ofNat_le_cast.mpr hV
  have hm1 : (⊤ : SimpleGraph V).maximalOneDensity = (Nat.card V : ℝ) / 2 := by
    refine le_antisymm ?_ ?_
    · rw [maximalOneDensity_def, maximalAlphaDensity_le_iff (by norm_num) (by linarith)]
      intro S hS
      have hSr : (2 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS
      have hSle : (#S : ℝ) ≤ (Nat.card V : ℝ) := by
        rw [Nat.card_eq_fintype_card]; exact Nat.cast_le.mpr (Finset.card_le_univ S)
      have hedge : ((⊤ : SimpleGraph V).induce (S : Set V)).edgeSet.ncard ≤ (#S).choose 2 := by
        rw [← ((⊤ : SimpleGraph V).induce (S : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
        have h := ((⊤ : SimpleGraph V).induce (S : Set V)).card_edgeFinset_le_card_choose_two
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
      have hch : (2 : ℝ) * (((#S).choose 2 : ℕ) : ℝ) = (#S : ℝ) * ((#S : ℝ) - 1) := by
        have hc : ((2 * (#S).choose 2 : ℕ) : ℝ) = ((#S * (#S - 1) : ℕ) : ℝ) := by
          exact_mod_cast two_mul_choose_two_eq #S
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #S), Nat.cast_ofNat,
          Nat.cast_one] at hc
        exact hc
      have hedg_r : (((⊤ : SimpleGraph V).induce (S : Set V)).edgeSet.ncard : ℝ) ≤
          (#S : ℝ) * ((#S : ℝ) - 1) / 2 := by
        have h1 : (((⊤ : SimpleGraph V).induce (S : Set V)).edgeSet.ncard : ℝ) ≤
            ((#S).choose 2 : ℝ) := Nat.cast_le.mpr hedge
        linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    · have hS2 : 2 ≤ #(Finset.univ : Finset V) := by
        rwa [Finset.card_univ, Fintype.card_eq_nat_card]
      have hbd := (⊤ : SimpleGraph V).ncard_edgeSet_induce_div_sub_le_maximalAlphaDensity
        (α := 1) (by norm_num) hS2
      rw [← maximalOneDensity_def] at hbd
      have hiso : (⊤ : SimpleGraph V).induce ((Finset.univ : Finset V) : Set V) ≃g
          (⊤ : SimpleGraph V) := by
        rw [Finset.coe_univ]; exact (⊤ : SimpleGraph V).induceUnivIso
      have hedge : ((⊤ : SimpleGraph V).induce
          ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = (Nat.card V).choose 2 := by
        rw [← ((⊤ : SimpleGraph V).induce _).coe_edgeFinset, Set.ncard_coe_finset,
          hiso.card_edgeFinset_eq, card_edgeFinset_top_eq_card_choose_two,
          Fintype.card_eq_nat_card]
      rw [hedge, Finset.card_univ, Fintype.card_eq_nat_card] at hbd
      have hch : (2 : ℝ) * (((Nat.card V).choose 2 : ℕ) : ℝ) =
          (Nat.card V : ℝ) * ((Nat.card V : ℝ) - 1) := by
        have hc : ((2 * (Nat.card V).choose 2 : ℕ) : ℝ) =
            ((Nat.card V * (Nat.card V - 1) : ℕ) : ℝ) := by
          exact_mod_cast two_mul_choose_two_eq (Nat.card V)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Nat.card V), Nat.cast_ofNat,
          Nat.cast_one] at hc
        exact hc
      have heq : (((Nat.card V).choose 2 : ℕ) : ℝ) / ((Nat.card V : ℝ) - 1) =
          (Nat.card V : ℝ) / 2 := by
        rw [div_eq_div_iff (by linarith) (by norm_num)]
        linarith
      rwa [heq] at hbd
  rw [reducedArboricity_eq_ceil_maximalOneDensity_sub_one, hm1]

/-- Exact reduced arboricity of `completeGraph (Fin n)` for `2 ≤ n`. -/
theorem reducedArboricity_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    reducedArboricity (completeGraph (Fin n)) = Nat.ceil ((n : ℝ) / 2) - 1 := by
  simpa only [completeGraph_eq_top, Nat.card_fin] using
    (reducedArboricity_completeGraph (V := Fin n) (by simpa using hn))

/-- Every path graph `pathGraph n` has reduced arboricity `0`. -/
theorem reducedArboricity_pathGraph (n : ℕ) : reducedArboricity (pathGraph n) = 0 :=
  reducedArboricity_eq_zero_iff_isAcyclic.mpr (isAcyclic_pathGraph n)

private lemma isAcyclic_cycleGraph_deleteEdges_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (u : Fin n) : ((cycleGraph n).deleteEdges {s(u, u + 1)}).IsAcyclic := by
  classical
  let G := (cycleGraph n).deleteEdges {s(u, u + 1)}
  have hreach_nat : ∀ (k : ℕ) (hk : k < n), G.Reachable (u + 1) (u + 1 + ⟨k, hk⟩) := by
    intro k hk
    induction k with
    | zero =>
      change G.Reachable (u + 1) (u + 1 + 0)
      rw [add_zero]
    | succ k ih =>
      have hk' : k < n := by omega
      refine (ih hk').trans (Adj.reachable ?_)
      let x : Fin n := u + 1 + ⟨k, hk'⟩
      have hsucc : (⟨k + 1, hk⟩ : Fin n) = ⟨k, hk'⟩ + 1 := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hx_succ : u + 1 + ⟨k + 1, hk⟩ = x + 1 := by
        rw [hsucc]
        exact (add_assoc (u + 1) ⟨k, hk'⟩ 1).symm
      rw [hx_succ, deleteEdges_adj]
      refine ⟨TauCeti.cycleGraph_adj_add_one hn x, fun hmem ↦ ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨hx1, _⟩ | ⟨hx1, hx2⟩
      · have h1k : (1 : Fin n) + ⟨k, hk'⟩ = 0 := by
          apply add_left_cancel (a := u)
          simpa [x, add_assoc] using hx1
        have hval := congrArg Fin.val h1k
        have h1val : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        simp only [Fin.val_add, h1val, Fin.val_zero] at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · have hk0 : (⟨k, hk'⟩ : Fin n) = 0 := by
          apply add_left_cancel (a := u + 1)
          simpa [x] using hx1
        have hkval : k = 0 := congrArg Fin.val hk0
        subst hkval
        have h2 : (2 : Fin n) = 0 := by
          apply add_left_cancel (a := u)
          have h11 : (1 : Fin n) + 1 = 2 := by
            ext
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
              Nat.mod_eq_of_lt (by omega : 2 < n)]
          have h2eq : x + 1 = u + 2 := by
            have hz : (⟨0, hk'⟩ : Fin n) = 0 := rfl
            rw [show x = u + 1 + ⟨0, hk'⟩ from rfl, hz, add_zero, add_assoc, h11]
          simpa [h2eq] using hx2
        have hval := congrArg Fin.val h2
        have h2val : (2 : Fin n).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n)]
        rw [h2val, Fin.val_zero] at hval
        omega
  have hConn : G.Connected := ⟨fun a b ↦ by
    have ha : G.Reachable (u + 1) a := by
      simpa [add_sub_cancel] using hreach_nat (a - (u + 1)).val (a - (u + 1)).isLt
    have hb : G.Reachable (u + 1) b := by
      simpa [add_sub_cancel] using hreach_nat (b - (u + 1)).val (b - (u + 1)).isLt
    exact ha.symm.trans hb⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hcardC : #(cycleGraph (m + 3)).edgeFinset = m + 3 := by
    have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 :=
      fun v ↦ cycleGraph_degree_three_le (n := m) (v := v)
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hedge : Nat.card G.edgeSet + 1 = Nat.card (Fin (m + 3)) := by
    rw [Nat.card_coe_set_eq, ← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]
    have hsub : ({s(u, u + 1)} : Finset (Sym2 (Fin (m + 3)))) ⊆ (cycleGraph (m + 3)).edgeFinset :=
      Finset.singleton_subset_iff.mpr (mem_edgeFinset.mpr (TauCeti.cycleGraph_adj_add_one hn u))
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_singleton, hcardC] at hcard_sdiff
    have hGfin : G.edgeFinset = (cycleGraph (m + 3)).edgeFinset \ {s(u, u + 1)} := by
      ext e
      simp [G, edgeSet_deleteEdges]
    rw [hGfin]
    omega
  exact ((isTree_iff_connected_and_card (G := G)).mpr ⟨hConn, hedge⟩).isAcyclic

/-- Deleting any edge `e ∈ (cycleGraph n).edgeSet` from a cycle graph on `n ≥ 3` vertices leaves
an acyclic graph. -/
theorem isAcyclic_cycleGraph_deleteEdges_singleton {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (cycleGraph n).edgeSet) : ((cycleGraph n).deleteEdges {e}).IsAcyclic := by
  let _ : NeZero n := ⟨by omega⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (cycleGraph n).Adj u v := (cycleGraph n).mem_edgeSet.mp he
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact isAcyclic_cycleGraph_deleteEdges_add_one hn u
    · rw [Sym2.eq_swap]
      exact isAcyclic_cycleGraph_deleteEdges_add_one hn v

/-- Exact reduced arboricity of `cycleGraph n`: `1` for `3 ≤ n`, and `0` for `n < 3`. -/
theorem reducedArboricity_cycleGraph (n : ℕ) :
    reducedArboricity (cycleGraph n) = if 3 ≤ n then 1 else 0 := by
  split_ifs with hn
  · let _ : NeZero n := ⟨by omega⟩
    refine le_antisymm ?_ ?_
    · have hadj : (cycleGraph n).Adj (0 : Fin n) (1 : Fin n) := by
        simpa using TauCeti.cycleGraph_adj_add_one hn (0 : Fin n)
      let e : Sym2 (Fin n) := s((0 : Fin n), (1 : Fin n))
      let F : Fin 2 → SimpleGraph (Fin n) :=
        Fin.cons ((cycleGraph n).deleteEdges {e}) (Fin.cons (fromEdgeSet {e}) Fin.elim0)
      have hAcyc : ∀ i, (F i).IsAcyclic := by
        intro i
        fin_cases i
        · exact isAcyclic_cycleGraph_deleteEdges_singleton hn hadj
        · intro v c hc
          have he : (fromEdgeSet {e}).edgeSet = {e} :=
            edgeSet_fromEdgeSet_of_subset
              (Set.singleton_subset_iff.mpr ((cycleGraph n).mem_edgeSet.mpr hadj))
          have hsub : c.edges.toFinset ⊆ {e} := fun x hx ↦ by
            rw [Finset.mem_singleton]
            have hx' : x ∈ (fromEdgeSet {e}).edgeSet :=
              c.edges_subset_edgeSet (List.mem_toFinset.mp hx)
            rwa [he, Set.mem_singleton_iff] at hx'
          have hcard : c.edges.toFinset.card = c.length := by
            rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]
          have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
          have hlen := hc.three_le_length
          omega
      have hLe : ∀ i, F i ≤ cycleGraph n := by
        intro i
        fin_cases i
        · exact deleteEdges_le _
        · intro u v huv
          have he' : s(u, v) ∈ (fromEdgeSet {e}).edgeSet := huv
          rw [edgeSet_fromEdgeSet_of_subset
            (Set.singleton_subset_iff.mpr ((cycleGraph n).mem_edgeSet.mpr hadj)),
            Set.mem_singleton_iff] at he'
          exact (cycleGraph n).mem_edgeSet.mp (he' ▸ hadj)
      have hSup : ⨆ i, F i = cycleGraph n := by
        ext u v
        rw [iSup_adj]
        refine ⟨fun ⟨i, hi⟩ ↦ hLe i hi, fun huv ↦ ?_⟩
        by_cases heq : s(u, v) = e
        · refine ⟨1, ?_⟩
          change (fromEdgeSet {e}).Adj u v
          rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset
            (Set.singleton_subset_iff.mpr ((cycleGraph n).mem_edgeSet.mpr hadj)),
            Set.mem_singleton_iff]
          exact heq
        · exact ⟨0, deleteEdges_adj.mpr ⟨huv, heq⟩⟩
      exact reducedArboricity_le_of_cover F hAcyc hLe hSup
    · by_contra! hlt
      have h0 : reducedArboricity (cycleGraph n) = 0 := by omega
      have hacyc := reducedArboricity_eq_zero_iff_isAcyclic.mp h0
      have : Nonempty (Fin n) := ⟨0⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hdeg := hacyc.degree_le_one_of_isRegularOfDegree (d := 2)
        (fun v ↦ cycleGraph_degree_three_le (n := m) (v := v))
      omega
  · have hcard : ENat.card (Fin n) ≤ 2 := by
      rw [ENat.card_eq_coe_natCard, Nat.card_fin]
      exact_mod_cast (by omega : n ≤ 2)
    exact reducedArboricity_eq_zero_iff_isAcyclic.mpr (IsAcyclic.of_card_le_two hcard)

/-- For `3 ≤ n`, `reducedArboricity (cycleGraph n) = 1`. -/
theorem reducedArboricity_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    reducedArboricity (cycleGraph n) = 1 := by
  simp [reducedArboricity_cycleGraph, hn]

/-- For `n < 3`, `reducedArboricity (cycleGraph n) = 0`. -/
theorem reducedArboricity_cycleGraph_of_lt_three {n : ℕ} (hn : n < 3) :
    reducedArboricity (cycleGraph n) = 0 := by
  simp [reducedArboricity_cycleGraph, hn.not_ge]

end GraphFamilies

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete witness $K_4$: `reducedArboricity (completeGraph (Fin 4)) = 1`. -/
theorem reducedArboricity_completeGraph_four :
    reducedArboricity (completeGraph (Fin 4)) = 1 := by
  rw [reducedArboricity_completeGraph_fin (by decide)]
  norm_num

/-- Concrete witness $K_5$: `reducedArboricity (completeGraph (Fin 5)) = 2`. -/
theorem reducedArboricity_completeGraph_five :
    reducedArboricity (completeGraph (Fin 5)) = 2 := by
  rw [reducedArboricity_completeGraph_fin (by decide)]
  push_cast
  have hceil : Nat.ceil ((5 : ℝ) / 2) = 3 :=
    (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩
  rw [hceil]

/-- Concrete witness $K_{3,4}$:
`reducedArboricity (completeBipartiteGraph (Fin 3) (Fin 4)) = 1`. -/
theorem reducedArboricity_completeBipartiteGraph_three_four :
    reducedArboricity (completeBipartiteGraph (Fin 3) (Fin 4)) = 1 := by
  rw [reducedArboricity_completeBipartiteGraph_fin (by decide) (by decide),
    bipDensity_of_pos (by decide) (by decide)]
  norm_num

/-- Concrete witness $C_3$: `reducedArboricity (cycleGraph 3) = 1`. -/
theorem reducedArboricity_cycleGraph_three : reducedArboricity (cycleGraph 3) = 1 :=
  reducedArboricity_cycleGraph_of_three_le (by decide)

/-- Concrete witness $P_4$: `reducedArboricity (pathGraph 4) = 0`. -/
theorem reducedArboricity_pathGraph_four : reducedArboricity (pathGraph 4) = 0 :=
  reducedArboricity_pathGraph 4

end Witnesses

end PaperLib.SimpleGraph
