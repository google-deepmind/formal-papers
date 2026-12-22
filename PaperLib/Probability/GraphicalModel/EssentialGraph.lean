module

public import PaperLib.Probability.GraphicalModel.MarkovEquivalence
public import PaperLib.Probability.GraphicalModel.MeekRules
public import PaperLib.Probability.GraphicalModel.PartiallyDirectedGraph

/-!
# Pattern Graphs, Essential Graphs (CPDAGs), and Meek–AMP Characterization

This module defines the pattern graph `Digraph.patternGraph` (directing only immoralities),
the essential graph / completed PDAG `Digraph.essentialGraph` (directing compelled arcs invariant
across the Markov equivalence class), and the class predicate `MixedGraph.IsCPDAG`:

1. **Pattern graphs (`def:gm-pattern-graph`)**:
   - `Digraph.patternGraph`: `arc u v` iff `D.Adj u v ∧ ¬ D.Adj v u` and `(u, v)` belongs to an
     immorality `D.IsImmorality u v w`.
   - `Digraph.IsAcyclic.patternGraph_represents_iff` and
     `Digraph.IsAcyclic.patternGraph_represents_iff_markovEquiv`: consistent DAG extensions of
     `D.patternGraph` are precisely the DAGs Markov equivalent to `D`.
2. **Essential graphs / CPDAGs (`def:gm-essential-graph`)**:
   - `Digraph.essentialGraph` and `MixedGraph.IsCPDAG`.
   - `Digraph.IsAcyclic.essentialGraph_arc_iff`, `Digraph.IsAcyclic.essentialGraph_digon_adj_iff`,
     `Digraph.IsAcyclic.essentialGraph_represents_iff`, and
     `Digraph.IsAcyclic.essentialGraph_eq_of_markovEquiv`.
3. **Meek–Andersson–Madigan–Perlman characterization (`thm:gm-essential-graph`)**:
   - `Digraph.IsAcyclic.not_hasPartiallyDirectedCycle_of_meek13Reach_isMeek13Closed`,
     `Digraph.IsAcyclic.eq_essentialGraph_of_meek13Reach_patternGraph`, and
     `Digraph.IsAcyclic.exists_meek13Reach_patternGraph_eq_essentialGraph`: for every finite
     acyclic digraph `D`, `D.essentialGraph` is the unique Meek 1–3 closure of `D.patternGraph`.
   - `Digraph.IsAcyclic.isMeekClosed_essentialGraph`,
     `Digraph.IsAcyclic.isChainGraph_essentialGraph`, and
     `Digraph.IsAcyclic.isChordal_digon_essentialGraph`.
4. **Canonical finite witnesses (`rem:gm-essential-graph-witnesses`)**:
   - `Digraph.essentialGraph_chainDigraph_eq_ofSimpleGraph`,
     `Digraph.essentialGraph_midColliderDigraph_arc`, and `MixedGraph.not_isPDAG_directedTriangle`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Digraph.patternGraph`, `Digraph.IsAcyclic.patternGraph_represents_self`,
  `Digraph.IsAcyclic.patternGraph_represents_iff`,
  `Digraph.IsAcyclic.patternGraph_represents_iff_markovEquiv`
- `Digraph.essentialGraph`, `Digraph.IsAcyclic.essentialGraph_arc_iff`,
  `Digraph.IsAcyclic.essentialGraph_digon_adj_iff`,
  `Digraph.IsAcyclic.essentialGraph_represents_self`,
  `Digraph.IsAcyclic.essentialGraph_represents_iff`,
  `Digraph.IsAcyclic.essentialGraph_eq_of_markovEquiv`
- `Digraph.IsAcyclic.not_hasPartiallyDirectedCycle_of_meek13Reach_isMeek13Closed`,
  `Digraph.IsAcyclic.eq_essentialGraph_of_meek13Reach_patternGraph`,
  `Digraph.IsAcyclic.exists_meek13Reach_patternGraph_eq_essentialGraph`,
  `Digraph.IsAcyclic.isMeekClosed_essentialGraph`,
  `Digraph.IsAcyclic.isChainGraph_essentialGraph`,
  `Digraph.IsAcyclic.isChordal_digon_essentialGraph`
- `MixedGraph.IsCPDAG`, `MixedGraph.IsCPDAG.isChainGraph`, `MixedGraph.IsCPDAG.isChordal_digon`,
  `MixedGraph.IsCPDAG.isMeekClosed`, `MixedGraph.IsCPDAG.represents_iff_markovEquiv`,
  `MixedGraph.IsCPDAG.eq_essentialGraph_of_represents`
- `Digraph.essentialGraph_chainDigraph_eq_ofSimpleGraph`,
  `Digraph.essentialGraph_midColliderDigraph_arc`, `MixedGraph.not_isPDAG_directedTriangle`

## References

* Christine W. Bang, Vanessa Didelez, *Do we become wiser with time? On causal equivalence with
  tiered background knowledge*, arXiv:2306.01638 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Digraph

section PatternAndEssentialGraph
variable {V : Type*}

private lemma toSimpleGraphInclusive_adj_iff_aux {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- The **pattern graph** of a digraph `D`: it shares the inclusive skeleton of `D`, directs an
arc `u → v` iff `D.Adj u v`, `¬ D.Adj v u`, and `(u, v)` participates in an immorality `u → v ← w`,
and leaves all remaining edges undirected (`digon`). -/
def patternGraph (D : Digraph V) : MixedGraph V where
  digon :=
    ⟨fun u v ↦ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) ∧
        ¬ (D.Adj u v ∧ ¬ D.Adj v u ∧ ∃ w : V, D.IsImmorality u v w) ∧
        ¬ (D.Adj v u ∧ ¬ D.Adj u v ∧ ∃ w : V, D.IsImmorality v u w),
      ⟨fun _ _ ⟨hne, hadj, hn1, hn2⟩ ↦ ⟨hne.symm, hadj.symm, hn2, hn1⟩⟩,
      ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩
  arc u v := D.Adj u v ∧ ¬ D.Adj v u ∧ ∃ w : V, D.IsImmorality u v w
  arc_asymm _ _ h1 h2 := h1.2.1 h2.1
  disjoint_digon_arc _ _ hd ha := hd.2.2.1 ha

/-- Definitional unfolding of `Digraph.patternGraph`. -/
lemma patternGraph_def (D : Digraph V) :
    D.patternGraph =
      ⟨⟨fun u v ↦ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) ∧
          ¬ (D.Adj u v ∧ ¬ D.Adj v u ∧ ∃ w : V, D.IsImmorality u v w) ∧
          ¬ (D.Adj v u ∧ ¬ D.Adj u v ∧ ∃ w : V, D.IsImmorality v u w),
        ⟨fun _ _ ⟨hne, hadj, hn1, hn2⟩ ↦ ⟨hne.symm, hadj.symm, hn2, hn1⟩⟩,
        ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩,
        fun u v ↦ D.Adj u v ∧ ¬ D.Adj v u ∧ ∃ w : V, D.IsImmorality u v w,
        fun _ _ h1 h2 ↦ h1.2.1 h2.1,
        fun _ _ hd ha ↦ hd.2.2.1 ha⟩ := by
  with_unfolding_all rfl

/-- Oriented arc characterization in `D.patternGraph`. -/
@[simp, grind =] theorem patternGraph_arc (D : Digraph V) (u v : V) :
    D.patternGraph.arc u v ↔ D.Adj u v ∧ ¬ D.Adj v u ∧ ∃ w : V, D.IsImmorality u v w := by
  rw [patternGraph_def]

/-- Digon adjacency characterization in `D.patternGraph`. -/
@[simp, grind =] theorem patternGraph_digon_adj (D : Digraph V) (u v : V) :
    D.patternGraph.digon.Adj u v ↔
      u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) ∧
        ¬ D.patternGraph.arc u v ∧ ¬ D.patternGraph.arc v u := by
  rw [patternGraph_def]

/-- The underlying simple graph of `D.patternGraph` equals `D.toSimpleGraphInclusive`. -/
@[simp] theorem patternGraph_underlyingGraph (D : Digraph V) :
    D.patternGraph.underlyingGraph = D.toSimpleGraphInclusive := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, patternGraph_digon_adj, patternGraph_arc,
    toSimpleGraphInclusive_adj_iff_aux]
  constructor
  · rintro (⟨hne, hadj, _⟩ | ⟨huv, hn, _⟩ | ⟨hvu, hn, _⟩)
    · exact ⟨hne, hadj⟩
    · refine ⟨fun h ↦ ?_, .inl huv⟩
      subst h; exact hn huv
    · refine ⟨fun h ↦ ?_, .inr hvu⟩
      subst h; exact hn hvu
  · rintro ⟨hne, hadj⟩
    by_cases ha1 : D.Adj u v ∧ ¬ D.Adj v u ∧ ∃ w, D.IsImmorality u v w
    · exact .inr (.inl ha1)
    · by_cases ha2 : D.Adj v u ∧ ¬ D.Adj u v ∧ ∃ w, D.IsImmorality v u w
      · exact .inr (.inr ha2)
      · exact .inl ⟨hne, hadj, ha1, ha2⟩

/-- In an acyclic digraph `D`, `D.patternGraph.arc u v` simplifies to `D.Adj u v` together with
participation in an immorality `(u, v, w)`. -/
theorem IsAcyclic.patternGraph_arc_iff {D : Digraph V} (hD : D.IsAcyclic) (u v : V) :
    D.patternGraph.arc u v ↔ D.Adj u v ∧ ∃ w : V, D.IsImmorality u v w := by
  rw [patternGraph_arc]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
    fun ⟨h1, h3⟩ ↦ ⟨h1, fun hvu ↦ hD.not_transGen_self u (.head h1 (.single hvu)), h3⟩⟩

/-- Every acyclic digraph `D` is consistently extended by `D.patternGraph`. -/
theorem IsAcyclic.patternGraph_represents_self {D : Digraph V} (hD : D.IsAcyclic) :
    D.patternGraph.Represents D := by
  refine MixedGraph.represents_iff.mpr ⟨hD, (patternGraph_underlyingGraph D).symm,
    fun u v h ↦ ((patternGraph_arc D u v).mp h).1, fun u w v himm ↦ ?_⟩
  rw [MixedGraph.isVStructure_iff, patternGraph_underlyingGraph, toSimpleGraphInclusive_adj_iff_aux]
  refine ⟨himm.1, (hD.patternGraph_arc_iff u w).mpr ⟨himm.2.1, v, himm⟩,
    (hD.patternGraph_arc_iff v w).mpr ⟨himm.2.2.1, u, himm.symm⟩, ?_⟩
  rintro ⟨_, h1 | h2⟩
  exacts [himm.2.2.2.1 h1, himm.2.2.2.2 h2]

/-- Consistent DAG extensions of `D.patternGraph` are exactly the acyclic digraphs sharing `D`'s
skeleton and immoralities. -/
theorem IsAcyclic.patternGraph_represents_iff {D D' : Digraph V} (hD : D.IsAcyclic) :
    D.patternGraph.Represents D' ↔
      D'.IsAcyclic ∧ D'.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧
        ∀ u w v : V, D.IsImmorality u w v ↔ D'.IsImmorality u w v := by
  constructor
  · intro hrep
    refine ⟨hrep.isAcyclic,
      hrep.toSimpleGraphInclusive_eq.trans (patternGraph_underlyingGraph D), fun u w v ↦ ?_⟩
    constructor
    · intro himm
      exact hrep.isImmorality_iff.mpr
        (hD.patternGraph_represents_self.isVStructure_of_isImmorality himm)
    · intro himm'
      exact hD.patternGraph_represents_self.isImmorality_iff.mpr
        (hrep.isVStructure_of_isImmorality himm')
  · rintro ⟨hD', hsk, himm⟩
    refine MixedGraph.represents_iff.mpr
      ⟨hD', hsk.trans (patternGraph_underlyingGraph D).symm, fun u v ha ↦ ?_, fun u w v hi ↦ ?_⟩
    · obtain ⟨_, w, hw⟩ := (hD.patternGraph_arc_iff u v).mp ha
      exact ((himm u v w).mp hw).2.1
    · exact hD.patternGraph_represents_self.isVStructure_of_isImmorality ((himm u w v).mpr hi)

/-- Over arbitrary vertex types, every acyclic digraph Markov equivalent to `D` is consistently
extended by `D.patternGraph`. -/
theorem IsAcyclic.patternGraph_represents_of_markovEquiv {D D' : Digraph V} (hD : D.IsAcyclic)
    (hD' : D'.IsAcyclic) (hmeq : D.MarkovEquiv D') : D.patternGraph.Represents D' :=
  (hD.patternGraph_represents_iff).mpr
    ⟨hD', (hD.toSimpleGraphInclusive_eq_of_markovEquiv hD' hmeq).symm,
      fun u w v ↦ hD.isImmorality_iff_of_markovEquiv hD' hmeq u w v⟩

/-- Over finite vertex types, `D.patternGraph.Represents D'` holds if and only if `D'` is acyclic
and Markov equivalent to `D`. -/
theorem IsAcyclic.patternGraph_represents_iff_markovEquiv [Finite V] {D D' : Digraph V}
    (hD : D.IsAcyclic) : D.patternGraph.Represents D' ↔ D'.IsAcyclic ∧ D.MarkovEquiv D' := by
  refine ⟨fun hrep ↦ ?_, fun ⟨hD', hmeq⟩ ↦ hD.patternGraph_represents_of_markovEquiv hD' hmeq⟩
  obtain ⟨hD', hsk, himm⟩ := hD.patternGraph_represents_iff.mp hrep
  exact ⟨hD', (hD.markovEquiv_iff hD').mpr ⟨hsk.symm, himm⟩⟩

/-- The **essential graph** (CPDAG) of a digraph `D`: it shares `D`'s skeleton, directs an arc
`u → v` iff `D.Adj u v ∧ ¬ D.Adj v u` and every acyclic digraph Markov equivalent to `D` contains
`u → v`, and leaves all remaining edges undirected. -/
def essentialGraph (D : Digraph V) : MixedGraph V where
  digon :=
    ⟨fun u v ↦ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) ∧
        ¬ (D.Adj u v ∧ ¬ D.Adj v u ∧
          ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj u v) ∧
        ¬ (D.Adj v u ∧ ¬ D.Adj u v ∧
          ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj v u),
      ⟨fun _ _ ⟨hne, hadj, hn1, hn2⟩ ↦ ⟨hne.symm, hadj.symm, hn2, hn1⟩⟩,
      ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩
  arc u v := D.Adj u v ∧ ¬ D.Adj v u ∧
    ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj u v
  arc_asymm _ _ h1 h2 := h1.2.1 h2.1
  disjoint_digon_arc _ _ hd ha := hd.2.2.1 ha

/-- Definitional unfolding of `Digraph.essentialGraph`. -/
lemma essentialGraph_def (D : Digraph V) :
    D.essentialGraph =
      ⟨⟨fun u v ↦ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) ∧
          ¬ (D.Adj u v ∧ ¬ D.Adj v u ∧
            ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj u v) ∧
          ¬ (D.Adj v u ∧ ¬ D.Adj u v ∧
            ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj v u),
        ⟨fun _ _ ⟨hne, hadj, hn1, hn2⟩ ↦ ⟨hne.symm, hadj.symm, hn2, hn1⟩⟩,
        ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩,
        fun u v ↦ D.Adj u v ∧ ¬ D.Adj v u ∧
          ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj u v,
        fun _ _ h1 h2 ↦ h1.2.1 h2.1,
        fun _ _ hd ha ↦ hd.2.2.1 ha⟩ := by
  with_unfolding_all rfl

/-- Oriented arc characterization in `D.essentialGraph`. -/
@[simp, grind =] theorem essentialGraph_arc (D : Digraph V) (u v : V) :
    D.essentialGraph.arc u v ↔
      D.Adj u v ∧ ¬ D.Adj v u ∧
        ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj u v := by
  rw [essentialGraph_def]

/-- Digon adjacency characterization in `D.essentialGraph`. -/
@[simp, grind =] theorem essentialGraph_digon_adj (D : Digraph V) (u v : V) :
    D.essentialGraph.digon.Adj u v ↔
      u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) ∧
        ¬ D.essentialGraph.arc u v ∧ ¬ D.essentialGraph.arc v u := by
  rw [essentialGraph_def]

/-- The underlying simple graph of `D.essentialGraph` equals `D.toSimpleGraphInclusive`. -/
@[simp] theorem essentialGraph_underlyingGraph (D : Digraph V) :
    D.essentialGraph.underlyingGraph = D.toSimpleGraphInclusive := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, essentialGraph_digon_adj, essentialGraph_arc,
    toSimpleGraphInclusive_adj_iff_aux]
  constructor
  · rintro (⟨hne, hadj, _⟩ | ⟨huv, hn, _⟩ | ⟨hvu, hn, _⟩)
    · exact ⟨hne, hadj⟩
    · refine ⟨fun h ↦ ?_, .inl huv⟩
      subst h; exact hn huv
    · refine ⟨fun h ↦ ?_, .inr hvu⟩
      subst h; exact hn hvu
  · rintro ⟨hne, hadj⟩
    by_cases ha1 : D.Adj u v ∧ ¬ D.Adj v u ∧
        ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj u v
    · exact .inr (.inl ha1)
    · by_cases ha2 : D.Adj v u ∧ ¬ D.Adj u v ∧
          ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj v u
      · exact .inr (.inr ha2)
      · exact .inl ⟨hne, hadj, ha1, ha2⟩

/-- In an acyclic digraph `D`, an edge `u → v` is directed in `D.essentialGraph` if and only if
every Markov-equivalent DAG `D'` directs `u → v`. -/
theorem IsAcyclic.essentialGraph_arc_iff {D : Digraph V} (hD : D.IsAcyclic) (u v : V) :
    D.essentialGraph.arc u v ↔
      ∀ D' : Digraph V, D'.IsAcyclic → D.MarkovEquiv D' → D'.Adj u v := by
  rw [essentialGraph_arc]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
  have huv : D.Adj u v := h D hD (MarkovEquiv.refl D)
  exact ⟨huv, fun hvu ↦ hD.not_transGen_self u (.head huv (.single hvu)), h⟩

/-- In an acyclic digraph `D`, `{u, v}` is undirected in `D.essentialGraph` if and only if
Markov-equivalent DAGs orient it in both directions. -/
theorem IsAcyclic.essentialGraph_digon_adj_iff {D : Digraph V} (hD : D.IsAcyclic) (u v : V) :
    D.essentialGraph.digon.Adj u v ↔
      ∃ D₁ D₂ : Digraph V, D₁.IsAcyclic ∧ D.MarkovEquiv D₁ ∧
        D₂.IsAcyclic ∧ D.MarkovEquiv D₂ ∧ D₁.Adj u v ∧ D₂.Adj v u := by
  constructor
  · intro hd
    obtain ⟨hne, huv | hvu, hna1, hna2⟩ := (essentialGraph_digon_adj D u v).mp hd
    · rw [hD.essentialGraph_arc_iff] at hna1
      push Not at hna1
      obtain ⟨D₂, hD₂, hmeq₂, hn2⟩ := hna1
      have hsk₂ : D₂.toSimpleGraphInclusive.Adj u v :=
        (hD.toSimpleGraphInclusive_eq_of_markovEquiv hD₂ hmeq₂).symm ▸
          (toSimpleGraphInclusive_adj_iff_aux.mpr ⟨hne, .inl huv⟩)
      rw [toSimpleGraphInclusive_adj_iff_aux] at hsk₂
      exact ⟨D, D₂, hD, .refl D, hD₂, hmeq₂, huv, hsk₂.2.resolve_left hn2⟩
    · rw [hD.essentialGraph_arc_iff] at hna2
      push Not at hna2
      obtain ⟨D₁, hD₁, hmeq₁, hn1⟩ := hna2
      have hsk₁ : D₁.toSimpleGraphInclusive.Adj u v :=
        (hD.toSimpleGraphInclusive_eq_of_markovEquiv hD₁ hmeq₁).symm ▸
          (toSimpleGraphInclusive_adj_iff_aux.mpr ⟨hne, .inr hvu⟩)
      rw [toSimpleGraphInclusive_adj_iff_aux] at hsk₁
      exact ⟨D₁, D, hD₁, hmeq₁, hD, .refl D, hsk₁.2.resolve_right hn1, hvu⟩
  · rintro ⟨D₁, D₂, hD₁, hmeq₁, hD₂, hmeq₂, h1, h2⟩
    have hsk₁ : D.toSimpleGraphInclusive.Adj u v :=
      (hD.toSimpleGraphInclusive_eq_of_markovEquiv hD₁ hmeq₁) ▸
        toSimpleGraphInclusive_adj_iff_aux.mpr ⟨hD₁.isLoopless.ne_of_adj h1, .inl h1⟩
    rw [toSimpleGraphInclusive_adj_iff_aux] at hsk₁
    refine (essentialGraph_digon_adj D u v).mpr ⟨hsk₁.1, hsk₁.2, ?_, ?_⟩
    · intro ha
      exact hD₂.not_transGen_self v
        (.head h2 (.single ((hD.essentialGraph_arc_iff u v).mp ha D₂ hD₂ hmeq₂)))
    · intro ha
      exact hD₁.not_transGen_self u
        (.head h1 (.single ((hD.essentialGraph_arc_iff v u).mp ha D₁ hD₁ hmeq₁)))

/-- Every immorality-forced arc of `D.patternGraph` is compelled in `D.essentialGraph`. -/
theorem IsAcyclic.patternGraph_arc_le_essentialGraph {D : Digraph V} (hD : D.IsAcyclic)
    {u v : V} (ha : D.patternGraph.arc u v) : D.essentialGraph.arc u v := by
  obtain ⟨_, w, himm⟩ := (hD.patternGraph_arc_iff u v).mp ha
  rw [hD.essentialGraph_arc_iff]
  intro D' hD' hmeq
  exact (hD.isImmorality_iff_of_markovEquiv hD' hmeq u v w |>.mp himm).2.1

/-- Over arbitrary vertex types, every acyclic digraph Markov equivalent to `D` is consistently
extended by `D.essentialGraph`. -/
theorem IsAcyclic.essentialGraph_represents {D D' : Digraph V} (hD : D.IsAcyclic)
    (hD' : D'.IsAcyclic) (hmeq : D.MarkovEquiv D') : D.essentialGraph.Represents D' := by
  refine MixedGraph.represents_iff.mpr ⟨hD',
    (hD.toSimpleGraphInclusive_eq_of_markovEquiv hD' hmeq).symm.trans
      (essentialGraph_underlyingGraph D).symm,
    fun u v ha ↦ (hD.essentialGraph_arc_iff u v).mp ha D' hD' hmeq,
    fun u w v himm' ↦ ?_⟩
  have himm := (hD.isImmorality_iff_of_markovEquiv hD' hmeq u w v).mpr himm'
  have hvs := hD.patternGraph_represents_self.isVStructure_of_isImmorality himm
  refine MixedGraph.isVStructure_iff.mpr
    ⟨hvs.ne, hD.patternGraph_arc_le_essentialGraph hvs.arc_left,
      hD.patternGraph_arc_le_essentialGraph hvs.arc_right, ?_⟩
  simpa [essentialGraph_underlyingGraph] using hvs.not_adj

/-- Every acyclic digraph `D` is consistently extended by its own essential graph. -/
theorem IsAcyclic.essentialGraph_represents_self {D : Digraph V} (hD : D.IsAcyclic) :
    D.essentialGraph.Represents D :=
  hD.essentialGraph_represents hD (.refl D)

/-- Over finite vertex types, `D.essentialGraph.Represents D'` holds if and only if `D'` is
acyclic and Markov equivalent to `D`. -/
theorem IsAcyclic.essentialGraph_represents_iff [Finite V] {D D' : Digraph V} (hD : D.IsAcyclic) :
    D.essentialGraph.Represents D' ↔ D'.IsAcyclic ∧ D.MarkovEquiv D' := by
  refine ⟨fun hrep ↦ ?_, fun ⟨hD', hmeq⟩ ↦ hD.essentialGraph_represents hD' hmeq⟩
  rw [← hD.patternGraph_represents_iff_markovEquiv]
  refine MixedGraph.represents_iff.mpr ⟨hrep.isAcyclic,
    hrep.toSimpleGraphInclusive_eq.trans
      ((essentialGraph_underlyingGraph D).trans (patternGraph_underlyingGraph D).symm),
    fun u v ha ↦ hrep.adj_of_arc (hD.patternGraph_arc_le_essentialGraph ha),
    fun u w v himm' ↦ ?_⟩
  have hvs := hrep.isVStructure_of_isImmorality himm'
  have huw : D.Adj u w := ((essentialGraph_arc D u w).mp hvs.arc_left).1
  have hvw : D.Adj v w := ((essentialGraph_arc D v w).mp hvs.arc_right).1
  have hsk : ¬ D.toSimpleGraphInclusive.Adj u v := by
    simpa [essentialGraph_underlyingGraph] using hvs.not_adj
  rw [toSimpleGraphInclusive_adj_iff_aux] at hsk
  have himm : D.IsImmorality u w v :=
    ⟨hvs.ne, huw, hvw, fun h1 ↦ hsk ⟨hvs.ne, .inl h1⟩, fun h2 ↦ hsk ⟨hvs.ne, .inr h2⟩⟩
  exact hD.patternGraph_represents_self.isVStructure_of_isImmorality himm

/-- Markov-equivalent acyclic digraphs have identical essential graphs. -/
theorem IsAcyclic.essentialGraph_eq_of_markovEquiv {D₁ D₂ : Digraph V} (h₁ : D₁.IsAcyclic)
    (h₂ : D₂.IsAcyclic) (hmeq : D₁.MarkovEquiv D₂) :
    D₁.essentialGraph = D₂.essentialGraph := by
  ext u v
  · rw [essentialGraph_digon_adj, essentialGraph_digon_adj, h₁.essentialGraph_arc_iff,
      h₁.essentialGraph_arc_iff, h₂.essentialGraph_arc_iff, h₂.essentialGraph_arc_iff]
    have hsk := h₁.toSimpleGraphInclusive_eq_of_markovEquiv h₂ hmeq
    have hadj : D₁.toSimpleGraphInclusive.Adj u v ↔ D₂.toSimpleGraphInclusive.Adj u v := by rw [hsk]
    simp only [toSimpleGraphInclusive_adj_iff_aux] at hadj
    have heq1 : (∀ D', D'.IsAcyclic → D₁.MarkovEquiv D' → D'.Adj u v) ↔
        (∀ D', D'.IsAcyclic → D₂.MarkovEquiv D' → D'.Adj u v) :=
      forall₂_congr fun _ _ ↦ ⟨fun h m ↦ h (hmeq.trans m), fun h m ↦ h (hmeq.symm.trans m)⟩
    have heq2 : (∀ D', D'.IsAcyclic → D₁.MarkovEquiv D' → D'.Adj v u) ↔
        (∀ D', D'.IsAcyclic → D₂.MarkovEquiv D' → D'.Adj v u) :=
      forall₂_congr fun _ _ ↦ ⟨fun h m ↦ h (hmeq.trans m), fun h m ↦ h (hmeq.symm.trans m)⟩
    tauto
  · rw [h₁.essentialGraph_arc_iff, h₂.essentialGraph_arc_iff]
    exact forall₂_congr fun _ _ ↦ ⟨fun h m ↦ h (hmeq.trans m), fun h m ↦ h (hmeq.symm.trans m)⟩

private def HasPDCycleLen (G : MixedGraph V) (n : ℕ) : Prop :=
  ∃ x : ℕ → V, G.arc (x n) (x 0) ∧ ∀ i < n, G.toDigraph.Adj (x i) (x (i + 1))

private lemma reflTransGen_to_nat_walk {r : V → V → Prop} {v u : V} (h : ReflTransGen r v u) :
    ∃ (n : ℕ) (x : ℕ → V), x 0 = v ∧ x n = u ∧ ∀ i < n, r (x i) (x (i + 1)) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ ↦ u, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | @head v w hvw _ ih =>
    obtain ⟨n, x, hx0, hxn, hsteps⟩ := ih
    refine ⟨n + 1, fun i ↦ match i with | 0 => v | k + 1 => x k, rfl, hxn, fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa [hx0] using hvw
    | succ k => exact hsteps k (Nat.succ_lt_succ_iff.mp hi)

private lemma hasPDCycleLen_of_hasPartiallyDirectedCycle {G : MixedGraph V}
    (h : G.HasPartiallyDirectedCycle) : ∃ n : ℕ, HasPDCycleLen G n := by
  obtain ⟨u, v, huv, hvu⟩ := (MixedGraph.hasPartiallyDirectedCycle_iff).mp h
  obtain ⟨n, x, hx0, hxn, hsteps⟩ := reflTransGen_to_nat_walk hvu
  exact ⟨n, x, by simpa [hx0, hxn] using huv, hsteps⟩

private lemma meek13Reach_to_seq {G G' : MixedGraph V} (h : G.Meek13Reach G') :
    ∃ (M : ℕ) (seq : ℕ → MixedGraph V),
      seq 0 = G ∧ seq M = G' ∧ ∀ t < M, (seq t).Meek13Step (seq (t + 1)) := by
  rw [MixedGraph.meek13Reach_iff] at h
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ ↦ G', rfl, rfl, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  | @head A B hAB _ ih =>
    obtain ⟨M, seq, h0, hM, hsteps⟩ := ih
    refine ⟨M + 1, fun t ↦ match t with | 0 => A | s + 1 => seq s, rfl, hM, fun t ht ↦ ?_⟩
    cases t with
    | zero => simpa [h0] using hAB
    | succ s => exact hsteps s (Nat.succ_lt_succ_iff.mp ht)

private lemma meek13_immorality_forcing {G : MixedGraph V} {D : Digraph V}
    (h13 : G.IsMeek13Closed) (hrep : G.Represents D) {x₁ x₂ y w : V}
    (hne : x₁ ≠ x₂) (hnx : ¬ G.underlyingGraph.Adj x₁ x₂)
    (hx₁y : G.arc x₁ y) (hx₂y : G.arc x₂ y) (hwy : G.digon.Adj w y)
    (hwx₁ : G.underlyingGraph.Adj w x₁) (hwx₂ : G.underlyingGraph.Adj w x₂) :
    D.IsImmorality x₁ w x₂ := by
  have hm1 := (MixedGraph.isMeek1Closed_iff).mp h13.meek1
  have hm2 := (MixedGraph.isMeek2Closed_iff).mp h13.meek2
  have hm3 := (MixedGraph.isMeek3Closed_iff).mp h13.meek3
  have h1 : ¬ G.arc w x₁ := fun ha ↦ hm2 w y ((MixedGraph.meekRule2_iff).mpr ⟨hwy, x₁, ha, hx₁y⟩)
  have h2 : ¬ G.arc w x₂ := fun ha ↦ hm2 w y ((MixedGraph.meekRule2_iff).mpr ⟨hwy, x₂, ha, hx₂y⟩)
  rcases (G.underlyingGraph_adj w x₁).mp hwx₁ with hd1 | ha1 | ha1
  · rcases (G.underlyingGraph_adj w x₂).mp hwx₂ with hd2 | ha2 | ha2
    · exact (hm3 w y ((MixedGraph.meekRule3_iff).mpr
        ⟨hwy, x₁, x₂, hne, hnx, hd1, hd2, hx₁y, hx₂y⟩)).elim
    · exact (h2 ha2).elim
    · exact (hm1 w x₁ ((MixedGraph.meekRule1_iff).mpr ⟨hd1, x₂, ha2, fun h ↦ hnx h.symm⟩)).elim
  · exact (h1 ha1).elim
  · rcases (G.underlyingGraph_adj w x₂).mp hwx₂ with hd2 | ha2 | ha2
    · exact (hm1 w x₂ ((MixedGraph.meekRule1_iff).mpr ⟨hd2, x₁, ha1, hnx⟩)).elim
    · exact (h2 ha2).elim
    · refine ⟨hne, hrep.adj_of_arc ha1, hrep.adj_of_arc ha2, ?_, ?_⟩ <;>
        intro hadj <;> apply hnx <;>
        rw [← hrep.toSimpleGraphInclusive_eq, toSimpleGraphInclusive_adj_iff_aux]
      · exact ⟨hne, .inl hadj⟩
      · exact ⟨hne, .inr hadj⟩

private lemma meek13_not_triangle_arc_digon_digon {D : Digraph V} (hD : D.IsAcyclic)
    {G : MixedGraph V} (hreach : D.patternGraph.Meek13Reach G) (h13 : G.IsMeek13Closed) :
    ∀ a b c : V, ¬ (G.arc a b ∧ G.digon.Adj b c ∧ G.digon.Adj c a) := by
  obtain ⟨M, seq, h0, hM, hsteps⟩ := meek13Reach_to_seq hreach
  have hseq_reach_add : ∀ k t : ℕ, t + k ≤ M → (seq t).Meek13Reach (seq (t + k)) := by
    intro k
    induction k with
    | zero => intro t _; exact (MixedGraph.meek13Reach_iff).mpr .refl
    | succ k ih =>
      intro t htk
      have h1 : (seq t).Meek13Step (seq (t + 1)) := hsteps t (by omega)
      have h2 : (seq (t + 1)).Meek13Reach (seq (t + 1 + k)) := ih (t + 1) (by omega)
      rw [Nat.add_right_comm] at h2
      exact (MixedGraph.meek13Reach_iff).mpr (.head h1 ((MixedGraph.meek13Reach_iff).mp h2))
  have hseq_reach : ∀ t ≤ M, (seq t).Meek13Reach G := by
    intro t ht
    have h := hseq_reach_add (M - t) t (by omega)
    rwa [Nat.add_sub_cancel' ht, hM] at h
  have hseq_from0 : ∀ t : ℕ, D.patternGraph.Meek13Reach (seq t) ∨ t > M := by
    intro t
    by_cases ht : t ≤ M
    · refine .inl ?_
      rw [← h0, MixedGraph.meek13Reach_iff]
      clear h0 hM hseq_reach hseq_reach_add
      induction t with
      | zero => exact .refl
      | succ s ih => exact (ih (Nat.le_of_succ_le ht)).tail (hsteps s ht)
    · exact .inr (Nat.lt_of_not_le ht)
  have hstep_inv : ∀ t ≤ M,
      ∀ a b c : V, ¬ ((seq t).arc a b ∧ G.digon.Adj b c ∧ G.digon.Adj c a) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htM a b c ⟨hab, hbc, hca⟩
      have hreach_t : (seq t).Meek13Reach G := hseq_reach t htM
      have hG_rep : G.Represents D :=
        hreach.meekReach.represents hD.patternGraph_represents_self
      have hGab : G.arc a b := hreach_t.meekReach.arc_le hab
      have hm1 := (MixedGraph.isMeek1Closed_iff).mp h13.meek1
      have hm2 := (MixedGraph.isMeek2Closed_iff).mp h13.meek2
      have hm3 := (MixedGraph.isMeek3Closed_iff).mp h13.meek3
      cases t with
      | zero =>
        rw [h0] at hab
        obtain ⟨_, _, z, himm⟩ := (patternGraph_arc D a b).mp hab
        have hGzb : G.arc z b := hreach.meekReach.arc_le
          ((hD.patternGraph_arc_iff z b).mpr ⟨himm.2.2.1, a, himm.symm⟩)
        have hnaz : ¬ G.underlyingGraph.Adj a z := by
          rw [← hG_rep.toSimpleGraphInclusive_eq, toSimpleGraphInclusive_adj_iff_aux]
          rintro ⟨_, h1 | h2⟩
          exacts [himm.2.2.2.1 h1, himm.2.2.2.2 h2]
        by_cases hzc : G.underlyingGraph.Adj c z
        · rcases (G.underlyingGraph_adj c z).mp hzc with hd | ha | ha
          · exact hm3 c b ((MixedGraph.meekRule3_iff).mpr
              ⟨hbc.symm, a, z, himm.1, hnaz, hca, hd, hGab, hGzb⟩)
          · exact hm2 c b ((MixedGraph.meekRule2_iff).mpr ⟨hbc.symm, z, ha, hGzb⟩)
          · exact hm1 c a ((MixedGraph.meekRule1_iff).mpr ⟨hca, z, ha, fun h ↦ hnaz h.symm⟩)
        · exact hm1 b c ((MixedGraph.meekRule1_iff).mpr ⟨hbc, z, hGzb, fun h ↦ hzc h.symm⟩)
      | succ s =>
        have hlt_s : s < Nat.succ s := Nat.lt_succ_self s
        have hsM : s ≤ M := Nat.le_of_lt htM
        have hs_step := hsteps s htM
        have hreach_s : (seq s).Meek13Reach G := hseq_reach s hsM
        have hs_und : (seq s).underlyingGraph = G.underlyingGraph :=
          hreach_s.meekReach.underlyingGraph_eq.symm
        by_cases hab_s : (seq s).arc a b
        · exact ih s hlt_s hsM a b c ⟨hab_s, hbc, hca⟩
        · rw [MixedGraph.meek13Step_iff, MixedGraph.meek1Step_iff] at hs_step
          rcases hs_step with ⟨b', c', hr1, heq⟩ | ⟨a', c', hr2, heq⟩ | ⟨a', d', hr3, heq⟩
          · rw [heq, MixedGraph.orientArc_arc] at hab
            rcases hab with ha | ⟨_, rfl, rfl⟩
            · exact hab_s ha
            · obtain ⟨_, z, hza, hnzb⟩ := (MixedGraph.meekRule1_iff).mp hr1
              rw [hs_und] at hnzb
              have hGza : G.arc z a := hreach_s.meekReach.arc_le hza
              by_cases hzc : G.underlyingGraph.Adj z c
              · rcases (G.underlyingGraph_adj z c).mp hzc with hd | ha | ha
                · exact ih s hlt_s hsM z a c ⟨hza, hca.symm, hd.symm⟩
                · exact hm1 c b ((MixedGraph.meekRule1_iff).mpr ⟨hbc.symm, z, ha, hnzb⟩)
                · exact hm2 c a ((MixedGraph.meekRule2_iff).mpr ⟨hca, z, ha, hGza⟩)
              · exact hm1 a c ((MixedGraph.meekRule1_iff).mpr ⟨hca.symm, z, hGza, hzc⟩)
          · rw [heq, MixedGraph.orientArc_arc] at hab
            rcases hab with ha | ⟨_, rfl, rfl⟩
            · exact hab_s ha
            · obtain ⟨_, z, haz, hzb⟩ := (MixedGraph.meekRule2_iff).mp hr2
              have hGzb : G.arc z b := hreach_s.meekReach.arc_le hzb
              by_cases hzc : G.underlyingGraph.Adj z c
              · rcases (G.underlyingGraph_adj z c).mp hzc with hd | ha | ha
                · exact ih s hlt_s hsM a z c ⟨haz, hd, hca⟩
                · exact hm2 a c ((MixedGraph.meekRule2_iff).mpr
                    ⟨hca.symm, z, hreach_s.meekReach.arc_le haz, ha⟩)
                · exact hm2 c b ((MixedGraph.meekRule2_iff).mpr ⟨hbc.symm, z, ha, hGzb⟩)
              · exact hm1 b c ((MixedGraph.meekRule1_iff).mpr ⟨hbc, z, hGzb, hzc⟩)
          · rw [heq, MixedGraph.orientArc_arc] at hab
            rcases hab with ha | ⟨_, rfl, rfl⟩
            · exact hab_s ha
            · obtain ⟨_, z₁, z₂, hne, hn12, ha1, ha2, hz₁b, hz₂b⟩ :=
                (MixedGraph.meekRule3_iff).mp hr3
              rw [hs_und] at hn12
              have hGz₁b : G.arc z₁ b := hreach_s.meekReach.arc_le hz₁b
              have hGz₂b : G.arc z₂ b := hreach_s.meekReach.arc_le hz₂b
              have hcz₁ : G.underlyingGraph.Adj c z₁ := by
                by_contra hn
                exact hm1 b c ((MixedGraph.meekRule1_iff).mpr ⟨hbc, z₁, hGz₁b, fun h ↦ hn h.symm⟩)
              have hcz₂ : G.underlyingGraph.Adj c z₂ := by
                by_contra hn
                exact hm1 b c ((MixedGraph.meekRule1_iff).mpr ⟨hbc, z₂, hGz₂b, fun h ↦ hn h.symm⟩)
              have himm_c : D.IsImmorality z₁ c z₂ :=
                meek13_immorality_forcing h13 hG_rep hne hn12 hGz₁b hGz₂b hbc.symm hcz₁ hcz₂
              have hGz₁c : G.arc z₁ c := hreach.meekReach.arc_le
                ((hD.patternGraph_arc_iff z₁ c).mpr ⟨himm_c.2.1, z₂, himm_c⟩)
              have hGz₂c : G.arc z₂ c := hreach.meekReach.arc_le
                ((hD.patternGraph_arc_iff z₂ c).mpr ⟨himm_c.2.2.1, z₁, himm_c.symm⟩)
              have haz₁ : G.underlyingGraph.Adj a z₁ :=
                hs_und ▸ (seq s).adj_underlyingGraph_of_digon ha1
              have haz₂ : G.underlyingGraph.Adj a z₂ :=
                hs_und ▸ (seq s).adj_underlyingGraph_of_digon ha2
              have himm_a : D.IsImmorality z₁ a z₂ :=
                meek13_immorality_forcing h13 hG_rep hne hn12 hGz₁c hGz₂c hca.symm haz₁ haz₂
              have hpat_z₁a : D.patternGraph.arc z₁ a :=
                (hD.patternGraph_arc_iff z₁ a).mpr ⟨himm_a.2.1, z₂, himm_a⟩
              rcases hseq_from0 s with h0s | hgt
              · exact (seq s).disjoint_digon_arc_symm ha1 (h0s.meekReach.arc_le hpat_z₁a)
              · exact absurd hsM (not_le_of_gt hgt)
  intro a b c h
  exact hstep_inv M le_rfl a b c (hM.symm ▸ h)

/-- Any mixed graph `G` obtained from `D.patternGraph` by Meek's Rules 1–3 and closed under
Rules 1–3 has no partially directed cycles. -/
theorem IsAcyclic.not_hasPartiallyDirectedCycle_of_meek13Reach_isMeek13Closed {D : Digraph V}
    (hD : D.IsAcyclic) {G : MixedGraph V} (hreach : D.patternGraph.Meek13Reach G)
    (h13 : G.IsMeek13Closed) : ¬ G.HasPartiallyDirectedCycle := by
  classical
  intro hpd
  have hex : ∃ m, HasPDCycleLen G m := hasPDCycleLen_of_hasPartiallyDirectedCycle hpd
  obtain ⟨n, ⟨x, harc, hsteps⟩, hmin⟩ :
      ∃ n, HasPDCycleLen G n ∧ ∀ m < n, ¬ HasPDCycleLen G m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hm ↦ Nat.find_min hex hm⟩
  have hrep : G.Represents D := hreach.meekReach.represents hD.patternGraph_represents_self
  have hn_ge2 : 2 ≤ n := by
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | hgt
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp h0
      exact (G.arc_irrefl _ harc).elim
    · have h01 : G.toDigraph.Adj (x 0) (x 1) := hsteps 0 (by omega)
      rcases (G.toDigraph_adj _ _).mp h01 with hd | ha
      · exact (G.disjoint_digon_arc_symm hd harc).elim
      · exact (G.arc_asymm ha harc).elim
    · exact hgt
  have hx_inj : ∀ a b : ℕ, a < b → b ≤ n → x a ≠ x b := by
    intro a b hab hbn hxeq
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hbn' : b = n
      · subst hbn'; exact G.arc_irrefl _ (hxeq ▸ harc)
      · refine hmin (n - b) (by omega) ⟨fun i ↦ x (b + i), ?_, fun i hi ↦ ?_⟩
        · simpa [show b + (n - b) = n by omega, show b + 0 = b by omega, ← hxeq] using harc
        · simpa [Nat.add_assoc] using hsteps (b + i) (by omega)
    · let m := n - (b - a)
      refine hmin m (by omega) ⟨fun i ↦ if i ≤ a then x i else x (i + (b - a)), ?_, fun i hi ↦ ?_⟩
      · dsimp only
        split_ifs with hma ha0 <;> try omega
        · obtain rfl : b = n := by omega
          have : m = a := by omega
          rw [this, hxeq]; exact harc
        · rw [show m + (b - a) = n by omega]; exact harc
      · dsimp only
        split_ifs with h1 h2 <;> try omega
        · exact hsteps i (by omega)
        · have hia : i = a := by omega
          rw [hia, show a + 1 + (b - a) = b + 1 by omega, hxeq]
          exact hsteps b (by omega)
        · rw [show i + 1 + (b - a) = (i + (b - a)) + 1 by omega]
          exact hsteps (i + (b - a)) (by omega)
  have hx_nochord : ∀ a b : ℕ, a + 2 ≤ b → b ≤ n → ¬ (a = 0 ∧ b = n) →
      ¬ G.underlyingGraph.Adj (x a) (x b) := by
    intro a b hab hbn hnend hadj
    rcases (G.underlyingGraph_adj _ _).mp hadj with hd | ha | ha
    · have hadj_to : G.toDigraph.Adj (x a) (x b) := (G.toDigraph_adj _ _).mpr (.inl hd)
      let m := n - (b - a) + 1
      refine hmin m (by omega)
        ⟨fun i ↦ if i ≤ a then x i else x (i + (b - a) - 1), ?_, fun i hi ↦ ?_⟩
      · dsimp only
        split_ifs <;> try omega
        rw [show m + (b - a) - 1 = n by omega]; exact harc
      · dsimp only
        split_ifs <;> try omega
        · exact hsteps i (by omega)
        · have hia : i = a := by omega
          rw [hia, show a + 1 + (b - a) - 1 = b by omega]; exact hadj_to
        · rw [show i + 1 + (b - a) - 1 = (i + (b - a) - 1) + 1 by omega]
          exact hsteps (i + (b - a) - 1) (by omega)
    · have hadj_to : G.toDigraph.Adj (x a) (x b) := (G.toDigraph_adj _ _).mpr (.inr ha)
      let m := n - (b - a) + 1
      refine hmin m (by omega)
        ⟨fun i ↦ if i ≤ a then x i else x (i + (b - a) - 1), ?_, fun i hi ↦ ?_⟩
      · dsimp only
        split_ifs <;> try omega
        rw [show m + (b - a) - 1 = n by omega]; exact harc
      · dsimp only
        split_ifs <;> try omega
        · exact hsteps i (by omega)
        · have hia : i = a := by omega
          rw [hia, show a + 1 + (b - a) - 1 = b by omega]; exact hadj_to
        · rw [show i + 1 + (b - a) - 1 = (i + (b - a) - 1) + 1 by omega]
          exact hsteps (i + (b - a) - 1) (by omega)
    · refine hmin (b - a) (by omega) ⟨fun i ↦ x (a + i), ?_, fun i hi ↦ ?_⟩
      · simpa [show a + (b - a) = b by omega, Nat.add_zero] using ha
      · simpa [Nat.add_assoc] using hsteps (a + i) (by omega)
  rcases eq_or_lt_of_le hn_ge2 with hn2 | hn_ge3
  · subst hn2
    rcases (G.toDigraph_adj _ _).mp (hsteps 0 (by omega)) with hd01 | ha01 <;>
      rcases (G.toDigraph_adj _ _).mp (hsteps 1 (by omega)) with hd12 | ha12
    · exact meek13_not_triangle_arc_digon_digon hD hreach h13 (x 2) (x 0) (x 1) ⟨harc, hd01, hd12⟩
    · exact (MixedGraph.isMeek2Closed_iff).mp h13.meek2 (x 1) (x 0)
        ((MixedGraph.meekRule2_iff).mpr ⟨hd01.symm, x 2, ha12, harc⟩)
    · exact (MixedGraph.isMeek2Closed_iff).mp h13.meek2 (x 2) (x 1)
        ((MixedGraph.meekRule2_iff).mpr ⟨hd12.symm, x 0, harc, ha01⟩)
    · exact hD.not_transGen_self (x 0)
        (.head (hrep.adj_of_arc ha01)
          (.head (hrep.adj_of_arc ha12) (.single (hrep.adj_of_arc harc))))
  · let y : Fin (n + 1) → V := fun i ↦ x i.val
    let S : Set V := Set.range y
    have hSfin : Finite S := (Set.finite_range y).to_subtype
    have hSne : Nonempty S := ⟨⟨y 0, 0, rfl⟩⟩
    obtain ⟨⟨s, k, hks⟩, hs_sink⟩ := (hD.induce S).exists_isSink
    have hk_le : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    let prev : ℕ := if k.val = 0 then n else k.val - 1
    let next : ℕ := if k.val = n then 0 else k.val + 1
    have hprev_le : prev ≤ n := by dsimp [prev]; split_ifs <;> omega
    have hnext_le : next ≤ n := by dsimp [next]; split_ifs <;> omega
    have hne_pn : x prev ≠ x next := by
      have hne_nat : prev ≠ next := by dsimp [prev, next]; split_ifs <;> omega
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · exact hx_inj prev next hlt hnext_le
      · exact (hx_inj next prev hgt hprev_le).symm
    have hto_prev : G.toDigraph.Adj (x prev) s := by
      rw [← hks]
      dsimp [prev, y]
      split_ifs with hk0
      · rw [hk0]; exact (G.toDigraph_adj _ _).mpr (.inr harc)
      · have h := hsteps (k.val - 1) (by omega)
        rwa [show k.val - 1 + 1 = k.val by omega] at h
    have hto_next : G.toDigraph.Adj s (x next) := by
      rw [← hks]
      dsimp [next, y]
      split_ifs with hkn
      · rw [hkn]; exact (G.toDigraph_adj _ _).mpr (.inr harc)
      · exact hsteps k.val (by omega)
    have hnund_pn : ¬ G.underlyingGraph.Adj (x prev) (x next) := by
      by_cases hk0 : k.val = 0
      · have hp : prev = n := by simp [prev, hk0]
        have hn' : next = 1 := by simp [next, hk0, show 0 ≠ n by omega]
        rw [hp, hn']
        exact fun h ↦ hx_nochord 1 n (by omega) le_rfl (by omega) h.symm
      · by_cases hkn : k.val = n
        · have hp : prev = n - 1 := by
            have h' : prev = k.val - 1 := by simp [prev, hk0]
            omega
          have hn' : next = 0 := by simp [next, hkn]
          rw [hp, hn']
          exact fun h ↦ hx_nochord 0 (n - 1) (by omega) (by omega) (by omega) h.symm
        · have hp : prev = k.val - 1 := by simp [prev, hk0]
          have hn' : next = k.val + 1 := by simp [next, hkn]
          rw [hp, hn']
          exact hx_nochord (k.val - 1) (k.val + 1) (by omega) (by omega) (by omega)
    have hund_ps : G.underlyingGraph.Adj (x prev) s := by
      rcases (G.toDigraph_adj _ _).mp hto_prev with hd | ha
      exacts [G.adj_underlyingGraph_of_digon hd, G.adj_underlyingGraph_of_arc ha]
    have hund_ns : G.underlyingGraph.Adj (x next) s := by
      rcases (G.toDigraph_adj _ _).mp hto_next with hd | ha
      exacts [G.adj_underlyingGraph_of_digon hd.symm, G.adj_underlyingGraph_of_arc_symm ha]
    have hD_ps : D.Adj (x prev) s := by
      have hsk_ps : D.toSimpleGraphInclusive.Adj (x prev) s :=
        hrep.toSimpleGraphInclusive_eq ▸ hund_ps
      rw [toSimpleGraphInclusive_adj_iff_aux] at hsk_ps
      refine hsk_ps.2.resolve_right fun hs' ↦ ?_
      exact (hs_sink.not_adj ⟨x prev, ⟨⟨prev, Nat.lt_succ_of_le hprev_le⟩, rfl⟩⟩)
        (Digraph.induce_adj.mpr hs')
    have hD_ns : D.Adj (x next) s := by
      have hsk_ns : D.toSimpleGraphInclusive.Adj (x next) s :=
        hrep.toSimpleGraphInclusive_eq ▸ hund_ns
      rw [toSimpleGraphInclusive_adj_iff_aux] at hsk_ns
      refine hsk_ns.2.resolve_right fun hs' ↦ ?_
      exact (hs_sink.not_adj ⟨x next, ⟨⟨next, Nat.lt_succ_of_le hnext_le⟩, rfl⟩⟩)
        (Digraph.induce_adj.mpr hs')
    have hnD_pn : ¬ D.Adj (x prev) (x next) ∧ ¬ D.Adj (x next) (x prev) := by
      have hsk_pn : ¬ D.toSimpleGraphInclusive.Adj (x prev) (x next) :=
        hrep.toSimpleGraphInclusive_eq ▸ hnund_pn
      rw [toSimpleGraphInclusive_adj_iff_aux] at hsk_pn
      exact ⟨fun h ↦ hsk_pn ⟨hne_pn, .inl h⟩, fun h ↦ hsk_pn ⟨hne_pn, .inr h⟩⟩
    have himm : D.IsImmorality (x prev) s (x next) :=
      ⟨hne_pn, hD_ps, hD_ns, hnD_pn.1, hnD_pn.2⟩
    have harc_ns : G.arc (x next) s := (hrep.isVStructure_of_isImmorality himm).arc_right
    rcases (G.toDigraph_adj _ _).mp hto_next with hd | ha
    · exact G.disjoint_digon_arc_symm hd harc_ns
    · exact G.arc_asymm ha harc_ns

/-- **Meek–Andersson–Madigan–Perlman theorem**: for a finite acyclic digraph `D`, any graph `G`
obtained from `D.patternGraph` by Meek's Rules 1–3 and closed under Rules 1–3 equals
`D.essentialGraph`. -/
theorem IsAcyclic.eq_essentialGraph_of_meek13Reach_patternGraph [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {G : MixedGraph V} (hreach : D.patternGraph.Meek13Reach G)
    (h13 : G.IsMeek13Closed) : G = D.essentialGraph := by
  have hrep_D : G.Represents D := hreach.meekReach.represents hD.patternGraph_represents_self
  have hnotpd := hD.not_hasPartiallyDirectedCycle_of_meek13Reach_isMeek13Closed hreach h13
  have hchain : G.IsChainGraph := MixedGraph.isChainGraph_of_not_hasPartiallyDirectedCycle hnotpd
  have hchord : G.digon.IsChordal :=
    hchain.digon_isChordal_of_forall_isImmorality hD hrep_D.toSimpleGraphInclusive_eq
      fun a b c hi ↦
        ⟨(hrep_D.isVStructure_of_isImmorality hi).arc_left,
          (hrep_D.isVStructure_of_isImmorality hi).arc_right⟩
  have hrep_iff : ∀ D' : Digraph V, G.Represents D' ↔ D'.IsAcyclic ∧ D.MarkovEquiv D' := by
    intro D'
    constructor
    · intro hrep'
      rw [← hD.patternGraph_represents_iff_markovEquiv]
      refine MixedGraph.represents_iff.mpr ⟨hrep'.isAcyclic,
        hrep'.toSimpleGraphInclusive_eq.trans hreach.meekReach.underlyingGraph_eq,
        fun u v ha ↦ hrep'.adj_of_arc (hreach.meekReach.arc_le ha),
        fun u w v hi' ↦ ?_⟩
      have hvs := hrep'.isVStructure_of_isImmorality hi'
      have himm_D : D.IsImmorality u w v :=
        hrep_D.isImmorality_iff.mpr hvs
      exact hD.patternGraph_represents_self.isVStructure_of_isImmorality himm_D
    · rintro ⟨hD', hmeq⟩
      exact hreach.meekReach.represents (hD.patternGraph_represents_of_markovEquiv hD' hmeq)
  have harc_iff : ∀ u v : V, G.arc u v ↔ D.essentialGraph.arc u v := by
    intro u v
    rw [hD.essentialGraph_arc_iff]
    constructor
    · intro ha D' hD' hmeq
      exact ((hrep_iff D').mpr ⟨hD', hmeq⟩).adj_of_arc ha
    · intro hall
      have hDu_v : D.Adj u v := hall D hD (.refl D)
      have hund : G.underlyingGraph.Adj u v := by
        rw [← hrep_D.toSimpleGraphInclusive_eq, toSimpleGraphInclusive_adj_iff_aux]
        exact ⟨hD.isLoopless.ne_of_adj hDu_v, .inl hDu_v⟩
      rcases (G.underlyingGraph_adj u v).mp hund with hd | ha | hrev
      · obtain ⟨D', hrep', hD'vu⟩ :=
          hchain.exists_dagExtension_adj_of_isChordal_isMeek1Closed hchord h13.meek1 hd.symm
        obtain ⟨hD', hmeq'⟩ := (hrep_iff D').mp hrep'
        exact (hD'.not_transGen_self u (.head (hall D' hD' hmeq') (.single hD'vu))).elim
      · exact ha
      · exact (hD.not_transGen_self u (.head hDu_v (.single (hrep_D.adj_of_arc hrev)))).elim
  ext u v
  · rw [essentialGraph_digon_adj]
    have hund : G.underlyingGraph.Adj u v ↔ D.toSimpleGraphInclusive.Adj u v := by
      rw [hrep_D.toSimpleGraphInclusive_eq]
    simp only [MixedGraph.underlyingGraph_adj, toSimpleGraphInclusive_adj_iff_aux] at hund
    constructor
    · intro hd
      have h1 := hund.mp (G.adj_underlyingGraph_of_digon hd)
      exact ⟨h1.1, h1.2, (harc_iff u v).not.mp (G.not_digon_of_arc · hd),
        (harc_iff v u).not.mp (G.not_digon_of_arc_symm · hd)⟩
    · rintro ⟨hne, hadj, hna1, hna2⟩
      rcases hund.mpr ⟨hne, hadj⟩ with hd | ha | ha
      · exact hd
      · exact (hna1 ((harc_iff u v).mp ha)).elim
      · exact (hna2 ((harc_iff v u).mp ha)).elim
  · exact harc_iff u v

/-- Over finite vertex types, `D.essentialGraph` is reachable from `D.patternGraph` via Meek's
Rules 1–3. -/
theorem IsAcyclic.exists_meek13Reach_patternGraph_eq_essentialGraph [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) : D.patternGraph.Meek13Reach D.essentialGraph := by
  obtain ⟨G, hreach, h13⟩ := MixedGraph.exists_meek13Reach_isMeek13Closed D.patternGraph
  rwa [hD.eq_essentialGraph_of_meek13Reach_patternGraph hreach h13] at hreach

/-- Over arbitrary vertex types, the essential graph `D.essentialGraph` of an acyclic digraph `D`
is closed under all four of Meek's orientation rules. -/
theorem IsAcyclic.isMeekClosed_essentialGraph {D : Digraph V} (hD : D.IsAcyclic) :
    D.essentialGraph.IsMeekClosed := by
  rw [MixedGraph.isMeekClosed_iff, MixedGraph.isMeek1Closed_iff, MixedGraph.isMeek2Closed_iff,
    MixedGraph.isMeek3Closed_iff, MixedGraph.isMeek4Closed_iff]
  refine ⟨fun b c hr ↦ ?_, fun a c hr ↦ ?_, fun a d hr ↦ ?_, fun c d hr ↦ ?_⟩
  · have harc : D.essentialGraph.arc b c := (hD.essentialGraph_arc_iff b c).mpr
      fun D' hD' hmeq ↦ (hD.essentialGraph_represents hD' hmeq).adj_of_meekRule1 hr
    exact D.essentialGraph.disjoint_digon_arc ((MixedGraph.meekRule1_iff).mp hr).1 harc
  · have harc : D.essentialGraph.arc a c := (hD.essentialGraph_arc_iff a c).mpr
      fun D' hD' hmeq ↦ (hD.essentialGraph_represents hD' hmeq).adj_of_meekRule2 hr
    exact D.essentialGraph.disjoint_digon_arc ((MixedGraph.meekRule2_iff).mp hr).1 harc
  · have harc : D.essentialGraph.arc a d := (hD.essentialGraph_arc_iff a d).mpr
      fun D' hD' hmeq ↦ (hD.essentialGraph_represents hD' hmeq).adj_of_meekRule3 hr
    exact D.essentialGraph.disjoint_digon_arc ((MixedGraph.meekRule3_iff).mp hr).1 harc
  · have harc : D.essentialGraph.arc c d := (hD.essentialGraph_arc_iff c d).mpr
      fun D' hD' hmeq ↦ (hD.essentialGraph_represents hD' hmeq).adj_of_meekRule4 hr
    exact D.essentialGraph.disjoint_digon_arc ((MixedGraph.meekRule4_iff).mp hr).1 harc

/-- Every finite acyclic digraph's essential graph is a chain graph (no partially directed
cycles). -/
theorem IsAcyclic.isChainGraph_essentialGraph [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.essentialGraph.IsChainGraph :=
  MixedGraph.isChainGraph_of_not_hasPartiallyDirectedCycle
    (hD.not_hasPartiallyDirectedCycle_of_meek13Reach_isMeek13Closed
      hD.exists_meek13Reach_patternGraph_eq_essentialGraph hD.isMeekClosed_essentialGraph.meek13)

/-- Every finite acyclic digraph's essential graph has chordal undirected subgraph `digon`. -/
theorem IsAcyclic.isChordal_digon_essentialGraph [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.essentialGraph.digon.IsChordal := by
  have hrep := hD.essentialGraph_represents_self
  exact hD.isChainGraph_essentialGraph.digon_isChordal_of_forall_isImmorality hD
    hrep.toSimpleGraphInclusive_eq fun a b c hi ↦
      ⟨(hrep.isVStructure_of_isImmorality hi).arc_left,
        (hrep.isVStructure_of_isImmorality hi).arc_right⟩

end PatternAndEssentialGraph

end Digraph

namespace MixedGraph

section CPDAG
variable {V : Type*}

/-- A mixed graph `G` is a **completed partially directed acyclic graph (CPDAG)** if `G` is the
essential graph `D.essentialGraph` of some acyclic digraph `D`. -/
def IsCPDAG (G : MixedGraph V) : Prop :=
  ∃ D : Digraph V, D.IsAcyclic ∧ G = D.essentialGraph

/-- Definitional unfolding of `MixedGraph.IsCPDAG`. -/
lemma isCPDAG_def (G : MixedGraph V) :
    G.IsCPDAG = ∃ D : Digraph V, D.IsAcyclic ∧ G = D.essentialGraph := by
  with_unfolding_all rfl

/-- Characterization of `MixedGraph.IsCPDAG`. -/
@[simp, grind =] theorem isCPDAG_iff {G : MixedGraph V} :
    G.IsCPDAG ↔ ∃ D : Digraph V, D.IsAcyclic ∧ G = D.essentialGraph := by
  rw [isCPDAG_def]

/-- Every CPDAG is closed under all four of Meek's orientation rules. -/
theorem IsCPDAG.isMeekClosed {G : MixedGraph V} (h : G.IsCPDAG) : G.IsMeekClosed := by
  obtain ⟨D, hD, rfl⟩ := isCPDAG_iff.mp h
  exact hD.isMeekClosed_essentialGraph

/-- Every CPDAG is closed under Meek's Rule 1. -/
theorem IsCPDAG.isMeek1Closed {G : MixedGraph V} (h : G.IsCPDAG) : G.IsMeek1Closed :=
  h.isMeekClosed.meek1

/-- Every CPDAG is closed under Meek's Rules 1–3. -/
theorem IsCPDAG.isMeek13Closed {G : MixedGraph V} (h : G.IsCPDAG) : G.IsMeek13Closed :=
  h.isMeekClosed.meek13

/-- Every finite CPDAG is a chain graph (in particular, a PDAG without partially directed cycles).
-/
theorem IsCPDAG.isChainGraph [Finite V] {G : MixedGraph V} (h : G.IsCPDAG) : G.IsChainGraph := by
  obtain ⟨D, hD, rfl⟩ := isCPDAG_iff.mp h
  exact hD.isChainGraph_essentialGraph

/-- Every finite CPDAG is a PDAG. -/
theorem IsCPDAG.isPDAG [Finite V] {G : MixedGraph V} (h : G.IsCPDAG) : G.IsPDAG :=
  h.isChainGraph.isPDAG

/-- Every finite CPDAG has no partially directed cycles. -/
theorem IsCPDAG.not_hasPartiallyDirectedCycle [Finite V] {G : MixedGraph V} (h : G.IsCPDAG) :
    ¬ G.HasPartiallyDirectedCycle :=
  h.isChainGraph.not_hasPartiallyDirectedCycle

/-- Every finite CPDAG has chordal undirected subgraph `G.digon`. -/
theorem IsCPDAG.isChordal_digon [Finite V] {G : MixedGraph V} (h : G.IsCPDAG) :
    G.digon.IsChordal := by
  obtain ⟨D, hD, rfl⟩ := isCPDAG_iff.mp h
  exact hD.isChordal_digon_essentialGraph

/-- Every CPDAG has at least one consistent DAG extension. -/
theorem IsCPDAG.exists_represents {G : MixedGraph V} (h : G.IsCPDAG) :
    ∃ D : Digraph V, G.Represents D := by
  obtain ⟨D, hD, rfl⟩ := isCPDAG_iff.mp h
  exact ⟨D, hD.essentialGraph_represents_self⟩

/-- For any finite CPDAG `G` and any consistent DAG extension `D` of `G`, `G = D.essentialGraph`.
-/
theorem IsCPDAG.eq_essentialGraph_of_represents [Finite V] {G : MixedGraph V} (h : G.IsCPDAG)
    {D : Digraph V} (hrep : G.Represents D) : G = D.essentialGraph := by
  obtain ⟨D₀, hD₀, rfl⟩ := isCPDAG_iff.mp h
  obtain ⟨hD, hmeq⟩ := hD₀.essentialGraph_represents_iff.mp hrep
  exact hD₀.essentialGraph_eq_of_markovEquiv hD hmeq

/-- For any finite CPDAG `G`, its consistent DAG extensions are exactly the Markov equivalence
class of any represented DAG. -/
theorem IsCPDAG.represents_iff_markovEquiv [Finite V] {G : MixedGraph V} (h : G.IsCPDAG)
    {D D' : Digraph V} (hrep : G.Represents D) :
    G.Represents D' ↔ D'.IsAcyclic ∧ D.MarkovEquiv D' := by
  rw [h.eq_essentialGraph_of_represents hrep]
  exact hrep.isAcyclic.essentialGraph_represents_iff

/-- In a finite CPDAG `G`, an edge `u → v` is directed if and only if every consistent DAG
extension directs `u → v`. -/
theorem IsCPDAG.arc_iff_forall_represents [Finite V] {G : MixedGraph V} (h : G.IsCPDAG)
    (u v : V) : G.arc u v ↔ ∀ D : Digraph V, G.Represents D → D.Adj u v := by
  obtain ⟨D₀, hD₀, rfl⟩ := isCPDAG_iff.mp h
  rw [hD₀.essentialGraph_arc_iff]
  refine ⟨fun h' D' hrep ↦ ?_, fun h' D' hD' hmeq ↦ ?_⟩
  · obtain ⟨hD', hmeq⟩ := hD₀.essentialGraph_represents_iff.mp hrep
    exact h' D' hD' hmeq
  · exact h' D' (hD₀.essentialGraph_represents hD' hmeq)

/-- Every undirected edge `{u, v}` of a finite CPDAG `G` admits consistent DAG extensions in
both directions. -/
theorem IsCPDAG.exists_dagExtension_adj [Finite V] {G : MixedGraph V} (h : G.IsCPDAG)
    {u v : V} (huv : G.digon.Adj u v) : ∃ D : Digraph V, G.Represents D ∧ D.Adj u v :=
  h.isChainGraph.exists_dagExtension_adj_of_isChordal_isMeek1Closed h.isChordal_digon
    h.isMeek1Closed huv

/-- For any vertex `x` and clique `S ⊆ G.digon.neighborSet x` in a finite CPDAG `G`, some
consistent DAG extension `D` of `G` satisfies `D.inNeighborSet x = {p | G.arc p x} ∪ S`. -/
theorem IsCPDAG.exists_dagExtension_inNeighborSet_eq [Finite V] {G : MixedGraph V}
    (h : G.IsCPDAG) (x : V) {S : Set V} (hS_sub : S ⊆ G.digon.neighborSet x)
    (hS_cl : G.digon.IsClique S) :
    ∃ D : Digraph V, G.Represents D ∧ D.inNeighborSet x = {p | G.arc p x} ∪ S :=
  h.isChainGraph.exists_dagExtension_inNeighborSet_eq_of_isChordal_isMeek1Closed
    h.isChordal_digon h.isMeek1Closed x hS_sub hS_cl

end CPDAG

end MixedGraph

namespace Digraph

/-- The essential graph of any acyclic digraph is a CPDAG. -/
theorem IsAcyclic.isCPDAG_essentialGraph {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    D.essentialGraph.IsCPDAG :=
  MixedGraph.isCPDAG_iff.mpr ⟨D, hD, rfl⟩

end Digraph

/-! ### 4. Canonical Finite Witnesses -/

section Witnesses

namespace Digraph

/-- The essential graph of the 3-vertex chain `0 → 1 → 2` is purely undirected on its skeleton. -/
theorem essentialGraph_chainDigraph_eq_ofSimpleGraph :
    chainDigraph.essentialGraph =
      MixedGraph.ofSimpleGraph chainDigraph.toSimpleGraphInclusive := by
  have hpat_noarc : ∀ u v : Fin 3, ¬ chainDigraph.patternGraph.arc u v := by
    intro u v h
    obtain ⟨_, w, hw⟩ := (isAcyclic_chainDigraph.patternGraph_arc_iff u v).mp h
    rcases hw with ⟨hne, huw, hvw, hnuv, hnvu⟩
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [chainDigraph_adj]
  have hpat_eq : chainDigraph.patternGraph =
      MixedGraph.ofSimpleGraph chainDigraph.toSimpleGraphInclusive := by
    ext u v
    · simp only [patternGraph_digon_adj, MixedGraph.ofSimpleGraph_digon,
        toSimpleGraphInclusive_adj_iff_aux, hpat_noarc, not_false_eq_true, and_true]
    · simp only [MixedGraph.ofSimpleGraph_arc, iff_false]
      exact hpat_noarc u v
  have h13 : chainDigraph.patternGraph.IsMeek13Closed := by
    rw [hpat_eq, MixedGraph.isMeek13Closed_iff, MixedGraph.isMeek1Closed_iff,
      MixedGraph.isMeek2Closed_iff, MixedGraph.isMeek3Closed_iff]
    refine ⟨fun b c h ↦ ?_, fun a c h ↦ ?_, fun a d h ↦ ?_⟩
    · obtain ⟨_, a, ha, _⟩ := (MixedGraph.meekRule1_iff).mp h; simp at ha
    · obtain ⟨_, b, ha, _⟩ := (MixedGraph.meekRule2_iff).mp h; simp at ha
    · obtain ⟨_, b, c, _, _, _, _, ha, _⟩ := (MixedGraph.meekRule3_iff).mp h; simp at ha
  have hreach : chainDigraph.patternGraph.Meek13Reach chainDigraph.patternGraph :=
    (MixedGraph.meek13Reach_iff).mpr .refl
  exact (isAcyclic_chainDigraph.eq_essentialGraph_of_meek13Reach_patternGraph
    hreach h13).symm.trans hpat_eq

/-- The essential graph of the 3-vertex unshielded collider `0 → 1 ← 2` directs both `0 → 1`
and `2 → 1` and has no undirected edges. -/
theorem essentialGraph_midColliderDigraph_arc :
    midColliderDigraph.essentialGraph.arc 0 1 ∧
      midColliderDigraph.essentialGraph.arc 2 1 ∧
      midColliderDigraph.essentialGraph.digon = ⊥ := by
  have himm : midColliderDigraph.IsImmorality 0 1 2 := by
    simp [isImmorality_iff, midColliderDigraph_adj]
  have h01 : midColliderDigraph.essentialGraph.arc 0 1 :=
    isAcyclic_midColliderDigraph.patternGraph_arc_le_essentialGraph
      ((isAcyclic_midColliderDigraph.patternGraph_arc_iff 0 1).mpr ⟨by simp, 2, himm⟩)
  have h21 : midColliderDigraph.essentialGraph.arc 2 1 :=
    isAcyclic_midColliderDigraph.patternGraph_arc_le_essentialGraph
      ((isAcyclic_midColliderDigraph.patternGraph_arc_iff 2 1).mpr ⟨by simp, 0, himm.symm⟩)
  refine ⟨h01, h21, ?_⟩
  ext u v
  simp only [essentialGraph_digon_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨_, huv | hvu, hna1, hna2⟩
  · rcases (midColliderDigraph_adj u v).mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hna1 h01, hna1 h21]
  · rcases (midColliderDigraph_adj v u).mp hvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hna2 h01, hna2 h21]

end Digraph

namespace MixedGraph

/-- The directed 3-cycle `MixedGraph.directedTriangle` is not a PDAG. -/
theorem not_isPDAG_directedTriangle : ¬ directedTriangle.IsPDAG := by
  rw [isPDAG_iff, Digraph.isAcyclic_iff]
  push Not
  refine ⟨0, TransGen.head (b := 1) ?_ (TransGen.head (b := 2) ?_ (TransGen.single ?_))⟩ <;>
    rw [directedDigraph_adj] <;> decide

end MixedGraph

end Witnesses
