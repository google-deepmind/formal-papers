module

public import PaperLib.Statistics.Causal.DirectedMixedGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import PaperLib.Statistics.Causal.AncestralGraph
import PaperLib.Statistics.Causal.LatentProjection

/-!
# Mixed Graphs, Acyclic Directed Mixed Graphs, Canonical DAGs, and Graph Fixing

This module provides the `ProbabilityTheory.MixedGraph` compatibility alias and fixing/projection
API over the canonical directed mixed graph carrier `Statistics.DirectedMixedGraph`
(`PaperLib.Statistics.Causal.DirectedMixedGraph`), acyclic directed mixed graphs (`IsADMG`),
genealogical hulls and bidirected districts (`parents`, `parentSet`, `children`, `childSet`,
`ancestors`, `descendants`, `siblings`, `district`, `districtSet`, `IsBidirectedConnected`), the
canonical directed acyclic graph representation (`canonicalDAG`) on `V ⊕ G.bidir.edgeSet` factored
via `PaperLib.Statistics.Causal.AncestralGraph`, conditional graph fixing (`IsFixable`,
`IsFixableIn`, `markovBlanket`, `fixSet`, `IsFixingSeqFrom`, `IsFixingSeq`, `IsReachableSet`,
`IsIntrinsicSet`), latent projection (`latentProjection`) onto `↥(Lᶜ)` factored via
`PaperLib.Statistics.Causal.LatentProjection`, and concrete finite ADMG witnesses
(`ivMixedGraphFinThree`, `vermaMixedGraphFinFour`) on arbitrary universe-polymorphic vertex types
`V : Type*`, under standard Lean axioms (Verma and Pearl 1990; Richardson 2003,
*Scand. J. Stat.* 30(1):145–157; Richardson, Evans, Robins, and Shpitser 2023, *Ann. Statist.*
51(1):334–361).

## Main declarations

- `ProbabilityTheory.MixedGraph`, `ProbabilityTheory.MixedGraph.ofDigraph`,
  `ProbabilityTheory.MixedGraph.ofSimpleGraph`, `ProbabilityTheory.MixedGraph.induce`,
  `ProbabilityTheory.MixedGraph.deleteVertices`, `ProbabilityTheory.MixedGraph.IsADMG`,
  `ProbabilityTheory.MixedGraph.Adj`, `ProbabilityTheory.MixedGraph.HasBow`
- `ProbabilityTheory.MixedGraph.parents`, `ProbabilityTheory.MixedGraph.parentSet`,
  `ProbabilityTheory.MixedGraph.children`, `ProbabilityTheory.MixedGraph.childSet`,
  `ProbabilityTheory.MixedGraph.compl_parentSet_univ_eq_sinks`,
  `ProbabilityTheory.MixedGraph.ancestors`, `ProbabilityTheory.MixedGraph.descendants`,
  `ProbabilityTheory.MixedGraph.siblings`, `ProbabilityTheory.MixedGraph.district`,
  `ProbabilityTheory.MixedGraph.districtSet`, `ProbabilityTheory.MixedGraph.IsBidirectedConnected`
- `ProbabilityTheory.MixedGraph.canonicalDAG`,
  `ProbabilityTheory.MixedGraph.isSource_canonicalDAG_inr`,
  `ProbabilityTheory.MixedGraph.outNeighborSet_canonicalDAG_inr`,
  `ProbabilityTheory.MixedGraph.isAcyclic_canonicalDAG_iff`,
  `ProbabilityTheory.MixedGraph.IsADMG.isAcyclic_canonicalDAG`
- `ProbabilityTheory.MixedGraph.IsFixable`, `ProbabilityTheory.MixedGraph.IsFixableIn`,
  `ProbabilityTheory.MixedGraph.markovBlanket`, `ProbabilityTheory.MixedGraph.fixSet`,
  `ProbabilityTheory.MixedGraph.fixSet_union`,
  `ProbabilityTheory.MixedGraph.induce_fixSet_compl`,
  `ProbabilityTheory.MixedGraph.isFixableIn_iff_isFixable_fixSet_compl`,
  `ProbabilityTheory.MixedGraph.IsFixingSeqFrom`, `ProbabilityTheory.MixedGraph.IsFixingSeq`,
  `ProbabilityTheory.MixedGraph.IsReachableSet`, `ProbabilityTheory.MixedGraph.IsIntrinsicSet`
- `ProbabilityTheory.MixedGraph.latentDirRel`, `ProbabilityTheory.MixedGraph.latentProjection`,
  `ProbabilityTheory.MixedGraph.reflTransGen_latentProjection_dir_iff`,
  `ProbabilityTheory.MixedGraph.IsADMG.latentProjection`,
  `ProbabilityTheory.MixedGraph.ivMixedGraphFinThree`,
  `ProbabilityTheory.MixedGraph.vermaMixedGraphFinFour`
## References
* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021) (CC
  BY 4.0).
-/

public section

open Function Relation Set

namespace ProbabilityTheory

/-- Canonical alias for directed mixed graphs `Statistics.DirectedMixedGraph V`, pairing a
directed graph `dir : Digraph V` of direct causal arcs with a loopless undirected simple graph
`bidir : SimpleGraph V` of bidirected confounding edges. -/
abbrev MixedGraph (V : Type*) := Statistics.DirectedMixedGraph V

namespace MixedGraph
open Statistics (DirectedMixedGraph)

section CarrierAndLattice
variable {V : Type*}

/-- The directed edge component `u → v` of a mixed graph. -/
abbrev dir (G : MixedGraph V) : Digraph V := G.directed

/-- The bidirected edge component `u ↔ v` of a mixed graph, as a `SimpleGraph V`. -/
abbrev bidir (G : MixedGraph V) : SimpleGraph V := G.bidirected

/-- Componentwise extensionality for `MixedGraph`. -/
theorem ext {G₁ G₂ : MixedGraph V} (hdir : G₁.dir = G₂.dir) (hbidir : G₁.bidir = G₂.bidir) :
    G₁ = G₂ :=
  Statistics.DirectedMixedGraph.ext hdir hbidir

/-- Componentwise extensionality equivalence for `MixedGraph`. -/
theorem ext_iff {G₁ G₂ : MixedGraph V} :
    G₁ = G₂ ↔ G₁.dir = G₂.dir ∧ G₁.bidir = G₂.bidir :=
  Statistics.DirectedMixedGraph.ext_iff

/-- Embed a directed graph `D` as a mixed graph `(D, ⊥)` with no bidirected edges. -/
abbrev ofDigraph (D : Digraph V) : MixedGraph V := Statistics.DirectedMixedGraph.pureDirected D

theorem ofDigraph_def (D : Digraph V) : ofDigraph D = ⟨D, ⊥⟩ := by
  ext <;> simp [DirectedMixedGraph.pureDirected_directed,
    DirectedMixedGraph.pureDirected_bidirected]

@[grind =] theorem dir_ofDigraph (D : Digraph V) : (ofDigraph D).dir = D :=
  DirectedMixedGraph.pureDirected_directed D

@[grind =] theorem bidir_ofDigraph (D : Digraph V) : (ofDigraph D).bidir = ⊥ :=
  DirectedMixedGraph.pureDirected_bidirected D

/-- Embedding directed graphs into mixed graphs via `ofDigraph` is injective. -/
theorem ofDigraph_injective : Injective (ofDigraph (V := V)) :=
  DirectedMixedGraph.pureDirected_injective

/-- Embed a simple graph `B` as a purely bidirected mixed graph `(⊥, B)` with no directed arcs. -/
abbrev ofSimpleGraph (B : SimpleGraph V) : MixedGraph V :=
  Statistics.DirectedMixedGraph.pureBidirected B

theorem ofSimpleGraph_def (B : SimpleGraph V) : ofSimpleGraph B = ⟨⊥, B⟩ := by
  ext <;> simp [DirectedMixedGraph.pureBidirected_directed,
    DirectedMixedGraph.pureBidirected_bidirected]

@[grind =] theorem dir_ofSimpleGraph (B : SimpleGraph V) : (ofSimpleGraph B).dir = ⊥ :=
  DirectedMixedGraph.pureBidirected_directed B

@[grind =] theorem bidir_ofSimpleGraph (B : SimpleGraph V) : (ofSimpleGraph B).bidir = B :=
  DirectedMixedGraph.pureBidirected_bidirected B

/-- Embedding simple graphs into mixed graphs via `ofSimpleGraph` is injective. -/
theorem ofSimpleGraph_injective : Injective (ofSimpleGraph (V := V)) :=
  DirectedMixedGraph.pureBidirected_injective

@[grind =] theorem le_iff {G₁ G₂ : MixedGraph V} :
    G₁ ≤ G₂ ↔ G₁.dir ≤ G₂.dir ∧ G₁.bidir ≤ G₂.bidir := DirectedMixedGraph.le_iff

@[grind =] theorem dir_bot : (⊥ : MixedGraph V).dir = ⊥ := DirectedMixedGraph.bot_directed

@[grind =] theorem bidir_bot : (⊥ : MixedGraph V).bidir = ⊥ :=
  DirectedMixedGraph.bot_bidirected

theorem ofDigraph_bot : ofDigraph (⊥ : Digraph V) = ⊥ :=
  DirectedMixedGraph.pureDirected_bot

theorem ofSimpleGraph_bot : ofSimpleGraph (⊥ : SimpleGraph V) = ⊥ :=
  DirectedMixedGraph.pureBidirected_bot

@[grind =] theorem dir_top : (⊤ : MixedGraph V).dir = ⊤ := DirectedMixedGraph.top_directed

@[grind =] theorem bidir_top : (⊤ : MixedGraph V).bidir = ⊤ :=
  DirectedMixedGraph.top_bidirected

@[grind =] theorem dir_sup (G₁ G₂ : MixedGraph V) : (G₁ ⊔ G₂).dir = G₁.dir ⊔ G₂.dir :=
  DirectedMixedGraph.sup_directed G₁ G₂

@[grind =] theorem bidir_sup (G₁ G₂ : MixedGraph V) :
    (G₁ ⊔ G₂).bidir = G₁.bidir ⊔ G₂.bidir := DirectedMixedGraph.sup_bidirected G₁ G₂

@[grind =] theorem dir_inf (G₁ G₂ : MixedGraph V) : (G₁ ⊓ G₂).dir = G₁.dir ⊓ G₂.dir :=
  DirectedMixedGraph.inf_directed G₁ G₂

@[grind =] theorem bidir_inf (G₁ G₂ : MixedGraph V) :
    (G₁ ⊓ G₂).bidir = G₁.bidir ⊓ G₂.bidir := DirectedMixedGraph.inf_bidirected G₁ G₂

@[simp, grind =] theorem dir_sSup (s : Set (MixedGraph V)) :
    (sSup s).dir = sSup (MixedGraph.dir '' s) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨G, hG, h⟩ ↦
    h ▸ DirectedMixedGraph.directed_mono (le_sSup hG))
  exact DirectedMixedGraph.directed_mono
    (sSup_le (fun G hG ↦ le_iff.mpr ⟨le_sSup ⟨G, hG, rfl⟩,
      DirectedMixedGraph.bidirected_mono (G₂ := sSup s) (le_sSup hG)⟩ :
      ∀ G ∈ s, G ≤ ⟨sSup (dir '' s), (sSup s).bidir⟩))

@[simp, grind =] theorem bidir_sSup (s : Set (MixedGraph V)) :
    (sSup s).bidir = sSup (MixedGraph.bidir '' s) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨G, hG, h⟩ ↦
    h ▸ DirectedMixedGraph.bidirected_mono (le_sSup hG))
  exact DirectedMixedGraph.bidirected_mono
    (sSup_le (fun G hG ↦ le_iff.mpr
      ⟨DirectedMixedGraph.directed_mono (G₂ := sSup s) (le_sSup hG),
        le_sSup ⟨G, hG, rfl⟩⟩ :
      ∀ G ∈ s, G ≤ ⟨(sSup s).dir, sSup (bidir '' s)⟩))

@[simp, grind =] theorem dir_sInf (s : Set (MixedGraph V)) :
    (sInf s).dir = sInf (MixedGraph.dir '' s) := by
  refine le_antisymm (le_sInf fun _ ⟨G, hG, h⟩ ↦
    h ▸ DirectedMixedGraph.directed_mono (sInf_le hG)) ?_
  exact DirectedMixedGraph.directed_mono
    (le_sInf (fun G hG ↦ le_iff.mpr ⟨sInf_le ⟨G, hG, rfl⟩,
      DirectedMixedGraph.bidirected_mono (G₁ := sInf s) (sInf_le hG)⟩ :
      ∀ G ∈ s, ⟨sInf (dir '' s), (sInf s).bidir⟩ ≤ G))

@[simp, grind =] theorem bidir_sInf (s : Set (MixedGraph V)) :
    (sInf s).bidir = sInf (MixedGraph.bidir '' s) := by
  refine le_antisymm (le_sInf fun _ ⟨G, hG, h⟩ ↦
    h ▸ DirectedMixedGraph.bidirected_mono (sInf_le hG)) ?_
  exact DirectedMixedGraph.bidirected_mono
    (le_sInf (fun G hG ↦ le_iff.mpr
      ⟨DirectedMixedGraph.directed_mono (G₁ := sInf s) (sInf_le hG),
        sInf_le ⟨G, hG, rfl⟩⟩ :
      ∀ G ∈ s, ⟨(sInf s).dir, sInf (bidir '' s)⟩ ≤ G))

@[simp] theorem dir_iSup {ι : Sort*} (f : ι → MixedGraph V) : (⨆ i, f i).dir = ⨆ i, (f i).dir := by
  simp [iSup, dir_sSup, ← Set.range_comp, Function.comp_def]

@[simp] theorem bidir_iSup {ι : Sort*} (f : ι → MixedGraph V) :
    (⨆ i, f i).bidir = ⨆ i, (f i).bidir := by
  simp [iSup, bidir_sSup, ← Set.range_comp, Function.comp_def]

@[simp] theorem dir_iInf {ι : Sort*} (f : ι → MixedGraph V) : (⨅ i, f i).dir = ⨅ i, (f i).dir := by
  simp [iInf, dir_sInf, ← Set.range_comp, Function.comp_def]

@[simp] theorem bidir_iInf {ι : Sort*} (f : ι → MixedGraph V) :
    (⨅ i, f i).bidir = ⨅ i, (f i).bidir := by
  simp [iInf, bidir_sInf, ← Set.range_comp, Function.comp_def]

/-- Every mixed graph decomposes as the supremum of its directed and bidirected embeddings. -/
theorem ofDigraph_sup_ofSimpleGraph (D : Digraph V) (B : SimpleGraph V) :
    ofDigraph D ⊔ ofSimpleGraph B = ⟨D, B⟩ := by ext <;> simp

/-- The induced mixed subgraph `G[S]` on a vertex subset `S : Set V`. -/
abbrev induce (G : MixedGraph V) (S : Set V) : MixedGraph S :=
  Statistics.DirectedMixedGraph.induce G S

theorem induce_def (G : MixedGraph V) (S : Set V) :
    G.induce S = ⟨G.dir.induce S, G.bidir.induce S⟩ := by
  ext <;> simp [DirectedMixedGraph.induce_directed, DirectedMixedGraph.induce_bidirected]

@[grind =] theorem dir_induce (G : MixedGraph V) (S : Set V) :
    (G.induce S).dir = G.dir.induce S := DirectedMixedGraph.induce_directed G S

@[grind =] theorem bidir_induce (G : MixedGraph V) (S : Set V) :
    (G.induce S).bidir = G.bidir.induce S := DirectedMixedGraph.induce_bidirected G S

/-- Inducing on a vertex subset `S` is monotone in the ambient mixed graph. -/
@[gcongr] theorem induce_mono_graph {G₁ G₂ : MixedGraph V} (h : G₁ ≤ G₂) (S : Set V) :
    G₁.induce S ≤ G₂.induce S := DirectedMixedGraph.induce_mono h S

@[simp] theorem induce_bot (S : Set V) : (⊥ : MixedGraph V).induce S = ⊥ := by
  ext u v <;> simp [Digraph.induce_adj]

/-- Delete a subset `D : Set V` of vertices from `G`, yielding `G.induce Dᶜ` on `↥(Dᶜ)`. -/
def deleteVertices (G : MixedGraph V) (D : Set V) : MixedGraph ↥(Dᶜ) := G.induce Dᶜ

theorem deleteVertices_def (G : MixedGraph V) (D : Set V) : G.deleteVertices D = G.induce Dᶜ := by
  rfl

@[simp, grind =] theorem dir_deleteVertices (G : MixedGraph V) (D : Set V) :
    (G.deleteVertices D).dir = G.dir.induce Dᶜ := G.dir_induce Dᶜ

@[simp, grind =] theorem bidir_deleteVertices (G : MixedGraph V) (D : Set V) :
    (G.deleteVertices D).bidir = G.bidir.induce Dᶜ := G.bidir_induce Dᶜ

/-- A mixed graph `G` is an acyclic directed mixed graph (ADMG) if `G.dir` is acyclic. -/
abbrev IsADMG (G : MixedGraph V) : Prop := Statistics.DirectedMixedGraph.IsADMG G

theorem isADMG_def (G : MixedGraph V) : G.IsADMG = G.dir.IsAcyclic :=
  propext DirectedMixedGraph.isADMG_iff

@[grind =] theorem isADMG_iff {G : MixedGraph V} : G.IsADMG ↔ G.dir.IsAcyclic :=
  DirectedMixedGraph.isADMG_iff

/-- The directed component of an ADMG is acyclic. -/
theorem IsADMG.isAcyclic_dir {G : MixedGraph V} (h : G.IsADMG) : G.dir.IsAcyclic :=
  isADMG_iff.mp h

/-- The directed component of an ADMG has no self-loops. -/
theorem IsADMG.isLoopless_dir {G : MixedGraph V} (h : G.IsADMG) : G.dir.IsLoopless :=
  Statistics.DirectedMixedGraph.IsADMG.isLoopless h

/-- The directed component of an ADMG is oriented (has no symmetric pair of directed arcs). -/
theorem IsADMG.isOriented_dir {G : MixedGraph V} (h : G.IsADMG) : G.dir.IsOriented :=
  Statistics.DirectedMixedGraph.IsADMG.isOriented h

/-- Any induced mixed subgraph of an ADMG is an ADMG. -/
theorem IsADMG.induce {G : MixedGraph V} (h : G.IsADMG) (S : Set V) : (G.induce S).IsADMG :=
  Statistics.DirectedMixedGraph.IsADMG.induce h S

/-- Deleting any set of vertices from an ADMG yields an ADMG. -/
theorem IsADMG.deleteVertices {G : MixedGraph V} (h : G.IsADMG) (D : Set V) :
    (G.deleteVertices D).IsADMG := h.induce Dᶜ

/-- The ADMG property is downward closed under mixed-graph inclusion. -/
theorem IsADMG.anti {H G : MixedGraph V} (hle : H ≤ G) (hG : G.IsADMG) : H.IsADMG :=
  Statistics.DirectedMixedGraph.IsADMG.anti hle hG

/-- The empty mixed graph `⊥` is an ADMG. -/
theorem isADMG_bot : (⊥ : MixedGraph V).IsADMG := Statistics.DirectedMixedGraph.isADMG_bot

/-- Every purely bidirected mixed graph `ofSimpleGraph B` is an ADMG. -/
theorem isADMG_ofSimpleGraph (B : SimpleGraph V) : (ofSimpleGraph B).IsADMG :=
  Statistics.DirectedMixedGraph.isADMG_pureBidirected B

/-- Two distinct vertices `u` and `v` are adjacent in `G` if they are joined by a directed arc in
either direction or by a bidirected edge. -/
def Adj (G : MixedGraph V) (u v : V) : Prop :=
  u ≠ v ∧ (G.dir.Adj u v ∨ G.dir.Adj v u ∨ G.bidir.Adj u v)

theorem adj_def (G : MixedGraph V) (u v : V) :
    G.Adj u v = (u ≠ v ∧ (G.dir.Adj u v ∨ G.dir.Adj v u ∨ G.bidir.Adj u v)) := by rfl

@[grind =] theorem adj_iff {G : MixedGraph V} {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ (G.dir.Adj u v ∨ G.dir.Adj v u ∨ G.bidir.Adj u v) := by rfl

/-- Adjacent vertices in a mixed graph are distinct. -/
theorem Adj.ne {G : MixedGraph V} {u v : V} (h : G.Adj u v) : u ≠ v := h.1

@[simp] theorem not_adj_self (G : MixedGraph V) (v : V) : ¬ G.Adj v v := fun h ↦ h.1 rfl

/-- Total adjacency in a mixed graph is symmetric. -/
@[symm] theorem Adj.symm {G : MixedGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u := by
  rcases h with ⟨hne, hdir | hrev | hbi⟩
  exacts [⟨hne.symm, .inr (.inl hdir)⟩, ⟨hne.symm, .inl hrev⟩, ⟨hne.symm, .inr (.inr hbi.symm)⟩]

/-- Total adjacency in a mixed graph commutes in its two arguments. -/
theorem adj_comm {G : MixedGraph V} {u v : V} : G.Adj u v ↔ G.Adj v u := ⟨Adj.symm, Adj.symm⟩

/-- Total adjacency is monotone in the mixed graph. -/
theorem Adj.mono {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) {u v : V} (h : G₁.Adj u v) :
    G₂.Adj u v := by
  rcases h with ⟨hne, hdir | hrev | hbi⟩
  exacts [⟨hne, .inl (Statistics.DirectedMixedGraph.directed_mono hle hdir)⟩,
    ⟨hne, .inr (.inl (Statistics.DirectedMixedGraph.directed_mono hle hrev))⟩,
    ⟨hne, .inr (.inr (Statistics.DirectedMixedGraph.bidirected_mono hle hbi))⟩]

@[simp] theorem not_adj_bot (u v : V) : ¬ (⊥ : MixedGraph V).Adj u v := by simp [adj_iff]

/-- Two vertices `u` and `v` form a bow in `G` if they are joined by both a directed arc (in either
direction) and a bidirected edge. -/
def HasBow (G : MixedGraph V) (u v : V) : Prop :=
  (G.dir.Adj u v ∨ G.dir.Adj v u) ∧ G.bidir.Adj u v

theorem hasBow_def (G : MixedGraph V) (u v : V) :
    G.HasBow u v = ((G.dir.Adj u v ∨ G.dir.Adj v u) ∧ G.bidir.Adj u v) := by rfl

@[grind =] theorem hasBow_iff {G : MixedGraph V} {u v : V} :
    G.HasBow u v ↔ (G.dir.Adj u v ∨ G.dir.Adj v u) ∧ G.bidir.Adj u v := by rfl

/-- Having a bow is symmetric in the two vertices. -/
@[symm] theorem HasBow.symm {G : MixedGraph V} {u v : V} (h : G.HasBow u v) : G.HasBow v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Symmetry equivalence for `HasBow`. -/
theorem hasBow_comm {G : MixedGraph V} {u v : V} : G.HasBow u v ↔ G.HasBow v u :=
  ⟨HasBow.symm, HasBow.symm⟩

/-- Vertices forming a bow are distinct. -/
theorem HasBow.ne {G : MixedGraph V} {u v : V} (h : G.HasBow u v) : u ≠ v := h.2.ne

/-- Every bow pair is adjacent in the mixed graph. -/
theorem HasBow.adj {G : MixedGraph V} {u v : V} (h : G.HasBow u v) : G.Adj u v :=
  ⟨h.ne, .inr (.inr h.2)⟩

@[simp] theorem not_hasBow_self (G : MixedGraph V) (v : V) : ¬ G.HasBow v v := fun h ↦ h.ne rfl

@[simp] theorem not_hasBow_bot (u v : V) : ¬ (⊥ : MixedGraph V).HasBow u v := by simp [hasBow_iff]

/-- The bow relation is monotone with respect to mixed-graph inclusion. -/
theorem HasBow.mono {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) {u v : V} (h : G₁.HasBow u v) :
    G₂.HasBow u v :=
  ⟨h.1.imp (Statistics.DirectedMixedGraph.directed_mono hle ·)
      (Statistics.DirectedMixedGraph.directed_mono hle ·),
    Statistics.DirectedMixedGraph.bidirected_mono hle h.2⟩

end CarrierAndLattice

section GenealogyAndDistricts
variable {V : Type*}

/-- The set of directed parents `{u | G.dir.Adj u v}` of a vertex `v` in `G`. -/
abbrev parents (G : MixedGraph V) (v : V) : Set V :=
  Statistics.DirectedMixedGraph.parents G v

theorem parents_def (G : MixedGraph V) (v : V) : G.parents v = G.dir.inNeighborSet v :=
  DirectedMixedGraph.parents_eq_inNeighborSet G v

@[grind =] theorem mem_parents_iff {G : MixedGraph V} {v u : V} :
    u ∈ G.parents v ↔ G.dir.Adj u v := DirectedMixedGraph.mem_parents_iff

/-- The set of directed parents `{u | ∃ v ∈ S, G.dir.Adj u v}` of a vertex set `S` in `G`. -/
abbrev parentSet (G : MixedGraph V) (S : Set V) : Set V :=
  Statistics.DirectedMixedGraph.parentSet G S

theorem parentSet_def (G : MixedGraph V) (S : Set V) :
    G.parentSet S = {u | ∃ v ∈ S, G.dir.Adj u v} := by
  ext; simp [DirectedMixedGraph.mem_parentSet_iff]

@[grind =] theorem mem_parentSet_iff {G : MixedGraph V} {S : Set V} {u : V} :
    u ∈ G.parentSet S ↔ ∃ v ∈ S, G.dir.Adj u v := DirectedMixedGraph.mem_parentSet_iff

/-- `G.parentSet S` is the indexed union of `G.parents v` over `v ∈ S`. -/
theorem parentSet_eq_biUnion_parents (G : MixedGraph V) (S : Set V) :
    G.parentSet S = ⋃ v ∈ S, G.parents v := DirectedMixedGraph.parentSet_def G S

theorem parentSet_empty (G : MixedGraph V) : G.parentSet ∅ = ∅ :=
  DirectedMixedGraph.parentSet_empty G

theorem parentSet_singleton (G : MixedGraph V) (v : V) :
    G.parentSet {v} = G.parents v := DirectedMixedGraph.parentSet_singleton G v

theorem parentSet_union (G : MixedGraph V) (S T : Set V) :
    G.parentSet (S ∪ T) = G.parentSet S ∪ G.parentSet T :=
  DirectedMixedGraph.parentSet_union G S T

@[gcongr] theorem parentSet_mono (G : MixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.parentSet S ⊆ G.parentSet T := DirectedMixedGraph.parentSet_mono G h

/-- The set of directed children `{w | G.dir.Adj v w}` of a vertex `v` in `G`. -/
abbrev children (G : MixedGraph V) (v : V) : Set V :=
  Statistics.DirectedMixedGraph.children G v

theorem children_def (G : MixedGraph V) (v : V) : G.children v = G.dir.outNeighborSet v :=
  DirectedMixedGraph.children_eq_outNeighborSet G v

@[grind =] theorem mem_children_iff {G : MixedGraph V} {v w : V} :
    w ∈ G.children v ↔ G.dir.Adj v w := DirectedMixedGraph.mem_children_iff

/-- A vertex `v` has empty child set in `G` if and only if `v` is a directed sink of `G.dir`. -/
theorem children_eq_empty_iff_isSink {G : MixedGraph V} {v : V} :
    G.children v = ∅ ↔ G.dir.IsSink v := by
  rw [children_def, Digraph.isSink_iff_outNeighborSet_eq_empty]

/-- The set of directed children `{w | ∃ v ∈ S, G.dir.Adj v w}` of a vertex set `S` in `G`. -/
abbrev childSet (G : MixedGraph V) (S : Set V) : Set V :=
  Statistics.DirectedMixedGraph.childSet G S

theorem childSet_def (G : MixedGraph V) (S : Set V) :
    G.childSet S = {w | ∃ v ∈ S, G.dir.Adj v w} := by
  ext; simp [DirectedMixedGraph.mem_childSet_iff]

@[grind =] theorem mem_childSet_iff {G : MixedGraph V} {S : Set V} {w : V} :
    w ∈ G.childSet S ↔ ∃ v ∈ S, G.dir.Adj v w := DirectedMixedGraph.mem_childSet_iff

/-- `G.childSet S` is the indexed union of `G.children v` over `v ∈ S`. -/
theorem childSet_eq_biUnion_children (G : MixedGraph V) (S : Set V) :
    G.childSet S = ⋃ v ∈ S, G.children v := DirectedMixedGraph.childSet_def G S

theorem childSet_empty (G : MixedGraph V) : G.childSet ∅ = ∅ :=
  DirectedMixedGraph.childSet_empty G

theorem childSet_singleton (G : MixedGraph V) (v : V) :
    G.childSet {v} = G.children v := DirectedMixedGraph.childSet_singleton G v

theorem childSet_union (G : MixedGraph V) (S T : Set V) :
    G.childSet (S ∪ T) = G.childSet S ∪ G.childSet T := DirectedMixedGraph.childSet_union G S T

@[gcongr] theorem childSet_mono (G : MixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.childSet S ⊆ G.childSet T := DirectedMixedGraph.childSet_mono G h

/-- A vertex lies outside `G.parentSet Set.univ` if and only if its child set in `G` is empty. -/
theorem mem_compl_parentSet_univ_iff {G : MixedGraph V} {v : V} :
    v ∈ Set.univ \ G.parentSet Set.univ ↔ G.children v = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- The complement `Set.univ \ G.parentSet Set.univ` is the set of childless vertices (directed
sinks) of `G`. -/
theorem compl_parentSet_univ_eq_sinks (G : MixedGraph V) :
    Set.univ \ G.parentSet Set.univ = {v : V | G.children v = ∅} := by
  ext v; exact mem_compl_parentSet_univ_iff

/-- Every finite nonempty ADMG possesses at least one vertex outside `G.parentSet Set.univ`. -/
theorem IsADMG.nonempty_compl_parentSet_univ [Finite V] [Nonempty V] {G : MixedGraph V}
    (hG : G.IsADMG) : (Set.univ \ G.parentSet Set.univ).Nonempty := by
  obtain ⟨v, hv⟩ := (isADMG_iff.mp hG).exists_isSink
  exact ⟨v, mem_compl_parentSet_univ_iff.mpr (children_eq_empty_iff_isSink.mpr hv)⟩

/-- The inclusive ancestor set `G.dir.ancestorSet S` of `S` in `G`. -/
abbrev ancestors (G : MixedGraph V) (S : Set V) : Set V :=
  Statistics.DirectedMixedGraph.ancestorSet G S

theorem ancestors_def (G : MixedGraph V) (S : Set V) : G.ancestors S = G.dir.ancestorSet S :=
  DirectedMixedGraph.ancestorSet_eq_digraph_ancestorSet G S

@[grind =] theorem mem_ancestors_iff {G : MixedGraph V} {S : Set V} {u : V} :
    u ∈ G.ancestors S ↔ ∃ v ∈ S, ReflTransGen G.dir.Adj u v :=
  DirectedMixedGraph.mem_ancestorSet_iff_reflTransGen

theorem subset_ancestors (G : MixedGraph V) (S : Set V) : S ⊆ G.ancestors S :=
  DirectedMixedGraph.subset_ancestorSet G S

theorem ancestors_empty (G : MixedGraph V) : G.ancestors ∅ = ∅ :=
  DirectedMixedGraph.ancestorSet_empty G

theorem ancestors_union (G : MixedGraph V) (S T : Set V) :
    G.ancestors (S ∪ T) = G.ancestors S ∪ G.ancestors T :=
  DirectedMixedGraph.ancestorSet_union G S T

theorem ancestors_idem (G : MixedGraph V) (S : Set V) :
    G.ancestors (G.ancestors S) = G.ancestors S := DirectedMixedGraph.ancestorSet_idem G S

@[gcongr] theorem ancestors_mono (G : MixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.ancestors S ⊆ G.ancestors T := DirectedMixedGraph.ancestorSet_mono G h

/-- The inclusive descendant set `G.dir.descendantSet S` of `S` in `G`. -/
abbrev descendants (G : MixedGraph V) (S : Set V) : Set V :=
  Statistics.DirectedMixedGraph.descendantSet G S

theorem descendants_def (G : MixedGraph V) (S : Set V) :
    G.descendants S = G.dir.descendantSet S :=
  DirectedMixedGraph.descendantSet_eq_digraph_descendantSet G S

@[grind =] theorem mem_descendants_iff {G : MixedGraph V} {S : Set V} {w : V} :
    w ∈ G.descendants S ↔ ∃ v ∈ S, ReflTransGen G.dir.Adj v w :=
  DirectedMixedGraph.mem_descendantSet_iff_reflTransGen

theorem subset_descendants (G : MixedGraph V) (S : Set V) : S ⊆ G.descendants S :=
  DirectedMixedGraph.subset_descendantSet G S

theorem descendants_empty (G : MixedGraph V) : G.descendants ∅ = ∅ :=
  DirectedMixedGraph.descendantSet_empty G

theorem descendants_union (G : MixedGraph V) (S T : Set V) :
    G.descendants (S ∪ T) = G.descendants S ∪ G.descendants T :=
  DirectedMixedGraph.descendantSet_union G S T

theorem descendants_idem (G : MixedGraph V) (S : Set V) :
    G.descendants (G.descendants S) = G.descendants S :=
  DirectedMixedGraph.descendantSet_idem G S

@[gcongr] theorem descendants_mono (G : MixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.descendants S ⊆ G.descendants T := DirectedMixedGraph.descendantSet_mono G h

/-- The set of bidirected neighbors (siblings) `G.bidir.neighborSet v` of a vertex `v` in `G`. -/
def siblings (G : MixedGraph V) (v : V) : Set V := G.bidir.neighborSet v

theorem siblings_def (G : MixedGraph V) (v : V) : G.siblings v = G.bidir.neighborSet v := by rfl

@[simp, grind =] theorem mem_siblings_iff {G : MixedGraph V} {v w : V} :
    w ∈ G.siblings v ↔ G.bidir.Adj v w := G.bidir.mem_neighborSet v w

theorem notMem_siblings_self (G : MixedGraph V) (v : V) : v ∉ G.siblings v := by simp

/-- The district (or c-component) `{w | G.bidir.Reachable v w}` of `v` in `G`, consisting of all
vertices reachable from `v` via bidirected paths. -/
abbrev district (G : MixedGraph V) (v : V) : Set V :=
  Statistics.DirectedMixedGraph.district G v

theorem district_def (G : MixedGraph V) (v : V) : G.district v = {w | G.bidir.Reachable v w} := by
  ext w
  simp [Statistics.DirectedMixedGraph.mem_district_iff,
    Statistics.DirectedMixedGraph.sameDistrict_iff_reachable, SimpleGraph.reachable_comm]

@[grind =] theorem mem_district_iff {G : MixedGraph V} {v w : V} :
    w ∈ G.district v ↔ G.bidir.Reachable v w := by
  simp [Statistics.DirectedMixedGraph.mem_district_iff,
    Statistics.DirectedMixedGraph.sameDistrict_iff_reachable, SimpleGraph.reachable_comm]

/-- Every vertex belongs to its own district. -/
theorem self_mem_district (G : MixedGraph V) (v : V) : v ∈ G.district v :=
  Statistics.DirectedMixedGraph.mem_district_self G v

theorem district_nonempty (G : MixedGraph V) (v : V) : (G.district v).Nonempty :=
  ⟨v, G.self_mem_district v⟩

/-- Every sibling of `v` belongs to the district of `v`. -/
theorem siblings_subset_district (G : MixedGraph V) (v : V) : G.siblings v ⊆ G.district v :=
  fun _ hw ↦ mem_district_iff.mpr (SimpleGraph.Adj.reachable (mem_siblings_iff.mp hw))

/-- District membership is symmetric: `u ∈ G.district v ↔ v ∈ G.district u`. -/
theorem mem_district_comm {G : MixedGraph V} {u v : V} :
    u ∈ G.district v ↔ v ∈ G.district u :=
  Statistics.DirectedMixedGraph.mem_district_comm

/-- If `u ∈ G.district v`, then `u` and `v` have the same district. -/
theorem district_eq_of_mem {G : MixedGraph V} {u v : V} (h : u ∈ G.district v) :
    G.district u = G.district v :=
  Statistics.DirectedMixedGraph.district_eq_district_iff.mpr
    (Statistics.DirectedMixedGraph.mem_district_iff.mp h)

/-- Any two districts in `G` either coincide or are disjoint, partitioning `V`. -/
theorem district_eq_or_disjoint (G : MixedGraph V) (u v : V) :
    G.district u = G.district v ∨ Disjoint (G.district u) (G.district v) :=
  Statistics.DirectedMixedGraph.district_eq_or_disjoint G u v

/-- The districts of `G` cover the entire vertex type `V`. -/
theorem iUnion_district (G : MixedGraph V) : (⋃ v : V, G.district v) = Set.univ :=
  Statistics.DirectedMixedGraph.iUnion_district G

theorem district_mono_graph {G₁ G₂ : MixedGraph V} (h : G₁.bidir ≤ G₂.bidir) (v : V) :
    G₁.district v ⊆ G₂.district v := fun _ hw ↦
  mem_district_iff.mpr (SimpleGraph.Reachable.mono h (mem_district_iff.mp hw))

/-- The district hull `{w | ∃ v ∈ S, G.bidir.Reachable v w}` of a vertex subset `S` in `G`. -/
def districtSet (G : MixedGraph V) (S : Set V) : Set V := {w | ∃ v ∈ S, G.bidir.Reachable v w}

theorem districtSet_def (G : MixedGraph V) (S : Set V) :
    G.districtSet S = {w | ∃ v ∈ S, G.bidir.Reachable v w} := by rfl

@[grind =] theorem mem_districtSet_iff {G : MixedGraph V} {S : Set V} {w : V} :
    w ∈ G.districtSet S ↔ ∃ v ∈ S, G.bidir.Reachable v w := by rfl

theorem districtSet_eq_biUnion_district (G : MixedGraph V) (S : Set V) :
    G.districtSet S = ⋃ v ∈ S, G.district v := by
  ext; simp only [mem_districtSet_iff, Set.mem_iUnion, mem_district_iff, exists_prop]

/-- Every subset `S` is contained in its district hull `G.districtSet S`. -/
theorem subset_districtSet (G : MixedGraph V) (S : Set V) : S ⊆ G.districtSet S :=
  fun v hv ↦ ⟨v, hv, .refl v⟩

@[simp] theorem districtSet_empty (G : MixedGraph V) : G.districtSet ∅ = ∅ := by
  ext; simp [mem_districtSet_iff]

@[simp] theorem districtSet_singleton (G : MixedGraph V) (v : V) :
    G.districtSet {v} = G.district v := by
  ext; simp only [mem_districtSet_iff, Set.mem_singleton_iff, mem_district_iff, exists_eq_left]

theorem districtSet_union (G : MixedGraph V) (S T : Set V) :
    G.districtSet (S ∪ T) = G.districtSet S ∪ G.districtSet T := by
  ext; simp [mem_districtSet_iff, or_and_right, exists_or]

/-- The district hull operator `G.districtSet` is idempotent. -/
@[simp] theorem districtSet_idem (G : MixedGraph V) (S : Set V) :
    G.districtSet (G.districtSet S) = G.districtSet S := by
  refine Subset.antisymm ?_ (G.subset_districtSet _)
  rintro w ⟨u, ⟨v, hv, hvu⟩, huw⟩; exact ⟨v, hv, hvu.trans huw⟩

@[gcongr] theorem districtSet_mono (G : MixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.districtSet S ⊆ G.districtSet T := fun _ ⟨v, hv, hvw⟩ ↦ ⟨v, h hv, hvw⟩

theorem districtSet_mono_graph {G₁ G₂ : MixedGraph V} (h : G₁.bidir ≤ G₂.bidir) (S : Set V) :
    G₁.districtSet S ⊆ G₂.districtSet S :=
  fun _ ⟨v, hv, hvw⟩ ↦ ⟨v, hv, SimpleGraph.Reachable.mono h hvw⟩

/-- A subset `S : Set V` is bidirected-connected in `G` if `G.bidir.induce S` is connected. -/
def IsBidirectedConnected (G : MixedGraph V) (S : Set V) : Prop := (G.bidir.induce S).Connected

theorem isBidirectedConnected_def (G : MixedGraph V) (S : Set V) :
    G.IsBidirectedConnected S = (G.bidir.induce S).Connected := by rfl

theorem isBidirectedConnected_iff_connected {G : MixedGraph V} {S : Set V} :
    G.IsBidirectedConnected S ↔ (G.bidir.induce S).Connected := by rfl

/-- Explicit characterization of `G.IsBidirectedConnected S` via nonemptiness of `S` and pairwise
reachability inside `G.bidir.induce S`. -/
@[grind =] theorem isBidirectedConnected_iff {G : MixedGraph V} {S : Set V} :
    G.IsBidirectedConnected S ↔
      S.Nonempty ∧ ∀ ⦃u : V⦄ (hu : u ∈ S) ⦃v : V⦄ (hv : v ∈ S),
        (G.bidir.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨fun h ↦ ⟨Set.nonempty_coe_sort.mp h.nonempty, fun u hu v hv ↦ h.preconnected ⟨u, hu⟩ ⟨v, hv⟩⟩,
    fun ⟨hne, hr⟩ ↦
      { preconnected := fun u v ↦ hr u.property v.property, nonempty :=
          Set.nonempty_coe_sort.mpr hne }⟩

theorem IsBidirectedConnected.nonempty {G : MixedGraph V} {S : Set V}
    (h : G.IsBidirectedConnected S) : S.Nonempty := (isBidirectedConnected_iff.mp h).1

/-- The empty set is never bidirected-connected. -/
@[simp] theorem not_isBidirectedConnected_empty (G : MixedGraph V) :
    ¬ G.IsBidirectedConnected ∅ := fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Every singleton `{v}` is bidirected-connected in `G`. -/
@[simp] theorem isBidirectedConnected_singleton (G : MixedGraph V) (v : V) :
    G.IsBidirectedConnected {v} := by
  rw [isBidirectedConnected_iff]
  refine ⟨⟨v, rfl⟩, fun u hu w hw ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hu with rfl
  rcases Set.mem_singleton_iff.mp hw with rfl
  exact .refl _

private lemma walk_induce_district {G : MixedGraph V} {v : V} :
    ∀ {x y : V}, G.bidir.Walk x y → ∀ (hx : x ∈ G.district v),
      ∃ hy : y ∈ G.district v, (G.bidir.induce (G.district v)).Reachable ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, hx => ⟨hx, .refl _⟩
  | _, _, @SimpleGraph.Walk.cons _ _ _ z _ hadj p, hx => by
    have hz : z ∈ G.district v :=
      mem_district_iff.mpr ((mem_district_iff.mp hx).trans hadj.reachable)
    obtain ⟨hy, hreach⟩ := walk_induce_district p hz
    have hadj' : (G.bidir.induce (G.district v)).Adj ⟨_, hx⟩ ⟨z, hz⟩ := hadj
    exact ⟨hy, hadj'.reachable.trans hreach⟩

/-- Every district `G.district v` is bidirected-connected in `G`. -/
theorem isBidirectedConnected_district (G : MixedGraph V) (v : V) :
    G.IsBidirectedConnected (G.district v) := by
  rw [isBidirectedConnected_iff]
  refine ⟨G.district_nonempty v, fun u hu w hw ↦ ?_⟩
  obtain ⟨p⟩ := mem_district_iff.mp hu
  obtain ⟨_, hvu⟩ := walk_induce_district p (G.self_mem_district v)
  obtain ⟨q⟩ := mem_district_iff.mp hw
  obtain ⟨_, hvw⟩ := walk_induce_district q (G.self_mem_district v)
  exact hvu.symm.trans hvw

/-- Bidirected connectivity of `S` is monotone with respect to inclusion of the bidirected graph. -/
theorem IsBidirectedConnected.mono_graph {G₁ G₂ : MixedGraph V} (hle : G₁.bidir ≤ G₂.bidir)
    {S : Set V} (h : G₁.IsBidirectedConnected S) : G₂.IsBidirectedConnected S := by
  rw [isBidirectedConnected_iff] at h ⊢
  exact ⟨h.1, fun _ hu _ hv ↦ SimpleGraph.Reachable.mono (fun _ _ hadj ↦ hle hadj) (h.2 hu hv)⟩

end GenealogyAndDistricts

section CanonicalDAG
variable {V : Type*}

private def canonicalSumMap (G : MixedGraph V) :
    V ⊕ G.bidir.edgeSet → V ⊕ {e : Sym2 V // G.bidirEdgePred e}
  | .inl v => .inl v
  | .inr ⟨e, he⟩ => .inr ⟨e, Sym2.ind (fun _ _ h ↦ by simpa using h) e he⟩

/-- The canonical directed graph of a mixed graph `G` on `V ⊕ G.bidir.edgeSet`, factored onto
`Statistics.DirectedMixedGraph.canonicalDAG`, replacing each bidirected edge
`e = s(u, v) ∈ G.bidir.edgeSet` by a latent source vertex `.inr e` with outgoing arcs to `.inl u`
and `.inl v`. -/
def canonicalDAG (G : MixedGraph V) : Digraph (V ⊕ G.bidir.edgeSet) where
  Adj x y :=
    (Statistics.DirectedMixedGraph.canonicalDAG G).Adj (canonicalSumMap G x) (canonicalSumMap G y)

theorem canonicalDAG_def (G : MixedGraph V) :
    G.canonicalDAG = ⟨fun x y ↦ match x, y with
      | .inl u, .inl v => G.dir.Adj u v
      | .inr e, .inl v => v ∈ (e.val : Sym2 V)
      | _, .inr _ => False⟩ := by
  ext x y
  change (Statistics.DirectedMixedGraph.canonicalDAG G).Adj
    (canonicalSumMap G x) (canonicalSumMap G y) ↔ _
  rw [Statistics.DirectedMixedGraph.canonicalDAG_adj]
  cases x <;> cases y <;> rfl

@[simp, grind =] theorem canonicalDAG_adj_inl_inl (G : MixedGraph V) (u v : V) :
    G.canonicalDAG.Adj (.inl u) (.inl v) ↔ G.dir.Adj u v :=
  Statistics.DirectedMixedGraph.canonicalDAG_adj G (.inl u) (.inl v)

@[simp, grind =] theorem canonicalDAG_adj_inr_inl (G : MixedGraph V) (e : G.bidir.edgeSet) (v : V) :
    G.canonicalDAG.Adj (.inr e) (.inl v) ↔ v ∈ (e.val : Sym2 V) := by
  rcases e with ⟨e, he⟩
  exact Statistics.DirectedMixedGraph.canonicalDAG_adj G (canonicalSumMap G (.inr ⟨e, he⟩)) (.inl v)

@[simp] theorem canonicalDAG_adj_inr (G : MixedGraph V) (x : V ⊕ G.bidir.edgeSet)
    (e : G.bidir.edgeSet) : ¬ G.canonicalDAG.Adj x (.inr e) := by
  rcases e with ⟨e, he⟩
  have h := Statistics.DirectedMixedGraph.canonicalDAG_adj G
    (canonicalSumMap G x) (canonicalSumMap G (.inr ⟨e, he⟩))
  cases x <;> exact h.not.mpr not_false

/-- Every latent bidirected-edge vertex `.inr e` is a directed source in `G.canonicalDAG`. -/
theorem isSource_canonicalDAG_inr (G : MixedGraph V) (e : G.bidir.edgeSet) :
    G.canonicalDAG.IsSource (.inr e) :=
  Digraph.isSource_iff.mpr fun x ↦ G.canonicalDAG_adj_inr x e

/-- For any bidirected edge `u ↔ v` in `G`, its endpoints in `G.canonicalDAG` are distinct. -/
theorem inl_ne_inl_of_bidir_adj {G : MixedGraph V} {u v : V} (h : G.bidir.Adj u v) :
    (Sum.inl u : V ⊕ G.bidir.edgeSet) ≠ Sum.inl v := fun heq ↦ h.ne (Sum.inl.inj heq)

/-- The out-neighborhood in `G.canonicalDAG` of the latent vertex corresponding to `u ↔ v` is
`{.inl u, .inl v}`. -/
@[simp] theorem outNeighborSet_canonicalDAG_inr {G : MixedGraph V} {u v : V}
    (h : G.bidir.Adj u v) :
    G.canonicalDAG.outNeighborSet (.inr ⟨s(u, v), G.bidir.mem_edgeSet.mpr h⟩) =
      {.inl u, .inl v} := by
  ext y; cases y <;> simp [Set.mem_insert_iff]

private lemma transGen_canonicalDAG_map {G : MixedGraph V} {x y : V ⊕ G.bidir.edgeSet}
    (h : TransGen G.canonicalDAG.Adj x y) :
    TransGen (Statistics.DirectedMixedGraph.canonicalDAG G).Adj
      (canonicalSumMap G x) (canonicalSumMap G y) := by
  induction h with
  | single hadj => exact .single hadj
  | tail _ hadj ih => exact ih.tail hadj

/-- Nonempty directed reachability (`TransGen`) in `G.canonicalDAG` between observed vertices
`.inl u` and `.inl v` coincides with nonempty directed reachability in `G.dir`. -/
@[simp] theorem transGen_canonicalDAG_inl_iff {G : MixedGraph V} {u v : V} :
    TransGen G.canonicalDAG.Adj (.inl u) (.inl v) ↔ TransGen G.dir.Adj u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : TransGen (Statistics.DirectedMixedGraph.canonicalDAG G).Adj (.inl u) (.inl v) :=
      transGen_canonicalDAG_map h
    obtain ⟨w, hw, huw⟩ := Statistics.DirectedMixedGraph.transGen_canonicalDAG_inl_iff G |>.mp h'
    exact Sum.inl.inj hw ▸ huw
  · induction h with
    | single hzw => exact .single ((G.canonicalDAG_adj_inl_inl _ _).mpr hzw)
    | tail _ hzw ih => exact ih.tail ((G.canonicalDAG_adj_inl_inl _ _).mpr hzw)

/-- Directed reachability (`ReflTransGen`) in `G.canonicalDAG` between observed vertices `.inl u`
and `.inl v` coincides with directed reachability in `G.dir`. -/
@[simp] theorem reflTransGen_canonicalDAG_inl_iff {G : MixedGraph V} {u v : V} :
    ReflTransGen G.canonicalDAG.Adj (.inl u) (.inl v) ↔ ReflTransGen G.dir.Adj u v := by
  simp only [reflTransGen_iff_eq_or_transGen, Sum.inl.inj_iff, transGen_canonicalDAG_inl_iff]

/-- The canonical digraph `G.canonicalDAG` is acyclic if and only if `G` is an ADMG. -/
theorem isAcyclic_canonicalDAG_iff {G : MixedGraph V} : G.canonicalDAG.IsAcyclic ↔ G.IsADMG := by
  refine ⟨fun h ↦ ?_, fun hG x hxx ↦ ?_⟩
  · rw [isADMG_iff, Digraph.isAcyclic_iff]
    exact fun v hvv ↦ h (.inl v) (transGen_canonicalDAG_inl_iff.mpr hvv)
  · exact (Statistics.DirectedMixedGraph.isAcyclic_canonicalDAG_iff.mpr hG)
      (canonicalSumMap G x) (transGen_canonicalDAG_map hxx)

/-- If `G` is an ADMG, then its canonical directed graph `G.canonicalDAG` is acyclic. -/
theorem IsADMG.isAcyclic_canonicalDAG {G : MixedGraph V} (hG : G.IsADMG) :
    G.canonicalDAG.IsAcyclic := isAcyclic_canonicalDAG_iff.mpr hG

end CanonicalDAG

section FixingAndLatentProjection
variable {V : Type*}
/-- A vertex `r` is fixable in `G` if `G.district r` is disjoint from `G.descendants {r} \ {r}`. -/
def IsFixable (G : MixedGraph V) (r : V) : Prop :=
  Disjoint (G.district r) (G.descendants {r} \ {r})

theorem isFixable_def (G : MixedGraph V) (r : V) :
    G.IsFixable r = Disjoint (G.district r) (G.descendants {r} \ {r}) := by rfl

@[grind =] theorem isFixable_iff_disjoint {G : MixedGraph V} {r : V} :
    G.IsFixable r ↔ Disjoint (G.district r) (G.descendants {r} \ {r}) := by rfl

/-- Pointwise characterization of fixability: `r` is fixable in `G` iff every vertex `u` that is
both bidirected-reachable from `r` and a directed descendant of `r` equals `r`. -/
theorem isFixable_iff_forall {G : MixedGraph V} {r : V} :
    G.IsFixable r ↔ ∀ u : V, G.bidir.Reachable r u → ReflTransGen G.dir.Adj r u → u = r := by
  rw [isFixable_iff_disjoint, Set.disjoint_left]
  refine ⟨fun h u hbi hdir ↦ by_contra fun hne ↦
      h (mem_district_iff.mpr hbi) ⟨mem_descendants_iff.mpr ⟨r, rfl, hdir⟩, hne⟩,
    fun h u hdis ⟨hdesc, hne⟩ ↦ ?_⟩
  rcases mem_descendants_iff.mp hdesc with ⟨_, rfl, hdir⟩
  exact hne (h u (mem_district_iff.mp hdis) hdir)

/-- Every vertex with no directed children in `G` is fixable in `G`. -/
theorem isFixable_of_children_eq_empty {G : MixedGraph V} {r : V} (h : G.children r = ∅) :
    G.IsFixable r :=
  isFixable_iff_forall.mpr fun _ _ hdir ↦
    (children_eq_empty_iff_isSink.mp h).eq_of_reflTransGen hdir

/-- A vertex `r : V` is fixable relative to `S : Set V` in `G` if `r ∈ S` and `⟨r, hr⟩` is fixable
in the induced mixed subgraph `G.induce S`. -/
def IsFixableIn (G : MixedGraph V) (S : Set V) (r : V) : Prop :=
  ∃ hr : r ∈ S, ∀ (u : V) (hu : u ∈ S),
    (G.induce S).bidir.Reachable ⟨r, hr⟩ ⟨u, hu⟩ →
    ReflTransGen (G.induce S).dir.Adj ⟨r, hr⟩ ⟨u, hu⟩ → u = r

theorem isFixableIn_def (G : MixedGraph V) (S : Set V) (r : V) :
    G.IsFixableIn S r = ∃ hr : r ∈ S, ∀ (u : V) (hu : u ∈ S),
      (G.induce S).bidir.Reachable ⟨r, hr⟩ ⟨u, hu⟩ →
      ReflTransGen (G.induce S).dir.Adj ⟨r, hr⟩ ⟨u, hu⟩ → u = r := by rfl

/-- If `G.IsFixableIn S r`, then `r ∈ S`. -/
theorem IsFixableIn.mem {G : MixedGraph V} {S : Set V} {r : V} (h : G.IsFixableIn S r) : r ∈ S :=
  h.1

/-- Relative fixability `G.IsFixableIn S r` is equivalent to `r ∈ S` together with fixability of
`⟨r, hr⟩` in `G.induce S`. -/
theorem isFixableIn_iff_isFixable_induce {G : MixedGraph V} {S : Set V} {r : V} :
    G.IsFixableIn S r ↔ ∃ hr : r ∈ S, (G.induce S).IsFixable ⟨r, hr⟩ := by
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, isFixable_iff_forall.mpr fun u hbi hdir ↦ Subtype.ext
      (h u.val u.property hbi hdir)⟩,
    fun ⟨hr, h⟩ ↦ ⟨hr, fun u hu hbi hdir ↦ congrArg Subtype.val
      (isFixable_iff_forall.mp h ⟨u, hu⟩ hbi hdir)⟩⟩

/-- Disjointness characterization of relative fixability `G.IsFixableIn S r` for `r ∈ S`. -/
theorem isFixableIn_iff_disjoint {G : MixedGraph V} {S : Set V} {r : V} (hr : r ∈ S) :
    G.IsFixableIn S r ↔
      Disjoint ((G.induce S).district ⟨r, hr⟩)
        ((G.induce S).descendants {⟨r, hr⟩} \ {⟨r, hr⟩}) := by
  rw [isFixableIn_iff_isFixable_induce]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hr, h⟩⟩

/-- Pointwise characterization of relative fixability `G.IsFixableIn S r` when `r ∈ S`. -/
theorem isFixableIn_iff_forall_of_mem {G : MixedGraph V} {S : Set V} {r : V} (hr : r ∈ S) :
    G.IsFixableIn S r ↔ ∀ (u : V) (hu : u ∈ S),
      (G.induce S).bidir.Reachable ⟨r, hr⟩ ⟨u, hu⟩ →
      ReflTransGen (G.induce S).dir.Adj ⟨r, hr⟩ ⟨u, hu⟩ → u = r :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hr, h⟩⟩

private lemma reflTransGen_induce_univ_iff {D : Digraph V} {a b : V} :
    ReflTransGen (D.induce Set.univ).Adj ⟨a, trivial⟩ ⟨b, trivial⟩ ↔ ReflTransGen D.Adj a b :=
  ⟨fun h ↦ by
    have : ∀ {x y : (Set.univ : Set V)},
        ReflTransGen (D.induce Set.univ).Adj x y → ReflTransGen D.Adj x.val y.val := fun hxy ↦
      hxy.rec .refl fun _ hadj ih ↦ ih.tail (Digraph.induce_adj.mp hadj)
    exact this h,
  fun h ↦ h.rec .refl fun _ hadj ih ↦ ih.tail (Digraph.induce_adj.mpr hadj)⟩

/-- Relative fixability in `Set.univ` coincides with global fixability `G.IsFixable r`. -/
@[simp] theorem isFixableIn_univ_iff {G : MixedGraph V} {r : V} :
    G.IsFixableIn Set.univ r ↔ G.IsFixable r := by
  rw [isFixableIn_iff_forall_of_mem trivial, isFixable_iff_forall]
  let φ : G.bidir.induce Set.univ ≃g G.bidir := G.bidir.induceUnivIso
  refine ⟨fun h u hbi hdir ↦ h u trivial ?_ ?_, fun h u _ hbi hdir ↦ h u ?_ ?_⟩
  · rw [bidir_induce]; exact SimpleGraph.Reachable.map φ.symm.toHom hbi
  · rw [dir_induce]; exact reflTransGen_induce_univ_iff.mpr hdir
  · rw [bidir_induce] at hbi; exact SimpleGraph.Reachable.map φ.toHom hbi
  · rw [dir_induce] at hdir; exact reflTransGen_induce_univ_iff.mp hdir

/-- Any vertex `r ∈ S` with no directed children inside `S` is fixable in `S`. -/
theorem isFixableIn_of_forall_not_adj {G : MixedGraph V} {S : Set V} {r : V} (hr : r ∈ S)
    (hno : ∀ w ∈ S, ¬ G.dir.Adj r w) : G.IsFixableIn S r := by
  rw [isFixableIn_iff_isFixable_induce]
  refine ⟨hr, isFixable_of_children_eq_empty ?_⟩
  ext ⟨w, hw⟩; simp [Digraph.induce_adj, hno w hw]

/-- The Markov blanket `(G.district v ∪ G.parentSet (G.district v)) \ {v}` of `v` in `G`. -/
def markovBlanket (G : MixedGraph V) (v : V) : Set V :=
  (G.district v ∪ G.parentSet (G.district v)) \ {v}

theorem markovBlanket_def (G : MixedGraph V) (v : V) :
    G.markovBlanket v = (G.district v ∪ G.parentSet (G.district v)) \ {v} := by rfl

@[simp, grind =] theorem mem_markovBlanket_iff {G : MixedGraph V} {v u : V} :
    u ∈ G.markovBlanket v ↔
      (u ∈ G.district v ∨ u ∈ G.parentSet (G.district v)) ∧ u ≠ v := by rfl

theorem notMem_markovBlanket_self (G : MixedGraph V) (v : V) :
    v ∉ G.markovBlanket v := by simp

theorem siblings_subset_markovBlanket (G : MixedGraph V) (v : V) :
    G.siblings v ⊆ G.markovBlanket v :=
  fun _ hu ↦ ⟨.inl (G.siblings_subset_district v hu), (G.mem_siblings_iff.mp hu).ne.symm⟩

/-- Fix a set `R : Set V` of vertices in `G`, removing all incoming directed arcs into `R` and all
bidirected edges incident to `R`. -/
def fixSet (G : MixedGraph V) (R : Set V) : MixedGraph V where
  directed := G.dir.deleteInEdges R
  bidirected :=
    { Adj := fun u v ↦ u ∉ R ∧ v ∉ R ∧ G.bidir.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun v ⟨_, _, h⟩ ↦ G.bidir.loopless.irrefl v h⟩ }

theorem fixSet_def (G : MixedGraph V) (R : Set V) :
    G.fixSet R = ⟨G.dir.deleteInEdges R,
      { Adj := fun u v ↦ u ∉ R ∧ v ∉ R ∧ G.bidir.Adj u v
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
        loopless := ⟨fun v ⟨_, _, h⟩ ↦ G.bidir.loopless.irrefl v h⟩ }⟩ := by rfl

@[simp, grind =] theorem dir_fixSet (G : MixedGraph V) (R : Set V) :
    (G.fixSet R).dir = G.dir.deleteInEdges R := by rfl

@[simp, grind =] theorem bidir_fixSet_adj (G : MixedGraph V) (R : Set V) (u v : V) :
    (G.fixSet R).bidir.Adj u v ↔ u ∉ R ∧ v ∉ R ∧ G.bidir.Adj u v := by rfl

/-- Graph fixing yields a spanning mixed subgraph `G.fixSet R ≤ G`. -/
theorem fixSet_le (G : MixedGraph V) (R : Set V) : G.fixSet R ≤ G :=
  le_iff.mpr ⟨G.dir.deleteInEdges_le R, fun _ _ h ↦ h.2.2⟩

/-- Fixing the empty set leaves `G` unchanged. -/
@[simp] theorem fixSet_empty (G : MixedGraph V) : G.fixSet ∅ = G := by ext u v <;> simp

/-- Graph fixing is additive (order-independent): fixing `R₁` then `R₂` equals fixing `R₁ ∪ R₂`. -/
@[simp] theorem fixSet_union (G : MixedGraph V) (R₁ R₂ : Set V) :
    (G.fixSet R₁).fixSet R₂ = G.fixSet (R₁ ∪ R₂) := by
  ext u v <;> simp [Digraph.deleteInEdges_deleteInEdges, and_assoc, and_left_comm]

/-- Fixing two vertex sets commutes. -/
theorem fixSet_comm (G : MixedGraph V) (R₁ R₂ : Set V) :
    (G.fixSet R₁).fixSet R₂ = (G.fixSet R₂).fixSet R₁ := by
  rw [fixSet_union, fixSet_union, Set.union_comm]

theorem fixSet_idem (G : MixedGraph V) (R : Set V) :
    (G.fixSet R).fixSet R = G.fixSet R := by rw [fixSet_union, Set.union_self]

/-- Graph fixing preserves the ADMG property. -/
theorem IsADMG.fixSet {G : MixedGraph V} (hG : G.IsADMG) (R : Set V) : (G.fixSet R).IsADMG :=
  hG.anti (G.fixSet_le R)

/-- Fixing the complement `Sᶜ` of `S` preserves the induced mixed subgraph on `S`. -/
@[simp] theorem induce_fixSet_compl (G : MixedGraph V) (S : Set V) :
    (G.fixSet Sᶜ).induce S = G.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩ <;> simp [Digraph.induce_adj, hu, hv]

private lemma bidir_reachable_fixSet_compl_iff {G : MixedGraph V} {S : Set V} {r : V} (hr : r ∈ S)
    {u : V} :
    (G.fixSet Sᶜ).bidir.Reachable r u ↔
      ∃ hu : u ∈ S, (G.induce S).bidir.Reachable ⟨r, hr⟩ ⟨u, hu⟩ := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨hr, .refl _⟩
    | @cons x y _ hadj _ ih =>
      have hy : y ∈ S := notMem_compl_iff.mp hadj.2.1
      obtain ⟨hu, hrest⟩ := ih hy
      have hadj' : (G.induce S).bidir.Adj ⟨x, hr⟩ ⟨y, hy⟩ := by
        rw [bidir_induce, SimpleGraph.induce_adj]; exact hadj.2.2
      exact ⟨hu, hadj'.reachable.trans hrest⟩
  · rintro ⟨_, h⟩
    let φ : (G.induce S).bidir →g (G.fixSet Sᶜ).bidir :=
      ⟨Subtype.val, fun hadj ↦ ⟨notMem_compl_iff.mpr (Subtype.prop _),
        notMem_compl_iff.mpr (Subtype.prop _),
        by rwa [bidir_induce, SimpleGraph.induce_adj] at hadj⟩⟩
    exact SimpleGraph.Reachable.map φ h

private lemma dir_reflTransGen_fixSet_compl_iff {G : MixedGraph V} {S : Set V} {r : V} (hr : r ∈ S)
    {u : V} :
    ReflTransGen (G.fixSet Sᶜ).dir.Adj r u ↔
      ∃ hu : u ∈ S, ReflTransGen (G.induce S).dir.Adj ⟨r, hr⟩ ⟨u, hu⟩ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨hr, .refl⟩
    | @tail _ y _ hadj ih =>
      obtain ⟨_, ihx⟩ := ih
      exact ⟨notMem_compl_iff.mp hadj.1,
        ihx.tail (by rw [dir_induce, Digraph.induce_adj]; exact hadj.2)⟩
  · rintro ⟨_, h⟩
    have : ∀ {a b : S}, ReflTransGen (G.induce S).dir.Adj a b →
        ReflTransGen (G.fixSet Sᶜ).dir.Adj a.val b.val := fun h' ↦
      h'.rec .refl fun _ hadj ih ↦
        ih.tail ⟨notMem_compl_iff.mpr (Subtype.prop _),
          by rwa [dir_induce, Digraph.induce_adj] at hadj⟩
    exact this h

/-- For any vertex `r ∈ S`, relative fixability of `r` in `S` in `G` is equivalent to fixability of
`r` in the CADMG `G.fixSet Sᶜ`. -/
theorem isFixableIn_iff_isFixable_fixSet_compl {G : MixedGraph V} {S : Set V} {r : V}
    (hr : r ∈ S) : G.IsFixableIn S r ↔ (G.fixSet Sᶜ).IsFixable r := by
  rw [isFixableIn_iff_forall_of_mem hr, isFixable_iff_forall]
  refine ⟨fun h u hbi hdir ↦ ?_, fun h u hu hbi hdir ↦ ?_⟩
  · obtain ⟨hu, hbi'⟩ := (bidir_reachable_fixSet_compl_iff hr).mp hbi
    obtain ⟨hu', hdir'⟩ := (dir_reflTransGen_fixSet_compl_iff hr).mp hdir
    exact h u hu hbi' hdir'
  · exact h u ((bidir_reachable_fixSet_compl_iff hr).mpr ⟨hu, hbi⟩)
      ((dir_reflTransGen_fixSet_compl_iff hr).mpr ⟨hu, hdir⟩)

/-- Sequential vertex fixing starting from an active subset `S : Set V`: `[]` reaches `S`, while
`r :: rs` requires `G.IsFixableIn S r` and continues with `rs` from `S \ {r}`. -/
def IsFixingSeqFrom (G : MixedGraph V) (S : Set V) : List V → Set V → Prop
  | [], R => R = S
  | r :: rs, R => G.IsFixableIn S r ∧ G.IsFixingSeqFrom (S \ {r}) rs R

@[simp, grind =] theorem isFixingSeqFrom_nil {G : MixedGraph V} {S R : Set V} :
    G.IsFixingSeqFrom S [] R ↔ R = S := by rfl

@[simp, grind =] theorem isFixingSeqFrom_cons {G : MixedGraph V} {S R : Set V} {r : V}
    {rs : List V} :
    G.IsFixingSeqFrom S (r :: rs) R ↔
      G.IsFixableIn S r ∧ G.IsFixingSeqFrom (S \ {r}) rs R := by rfl

/-- Concatenating two fixing sequences composes the two sequential fixing stages. -/
theorem isFixingSeqFrom_append {G : MixedGraph V} {S R : Set V} (seq₁ seq₂ : List V) :
    G.IsFixingSeqFrom S (seq₁ ++ seq₂) R ↔
      ∃ T : Set V, G.IsFixingSeqFrom S seq₁ T ∧ G.IsFixingSeqFrom T seq₂ R := by
  induction seq₁ generalizing S with
  | nil => simp
  | cons r rs ih =>
    simp only [List.cons_append, isFixingSeqFrom_cons, ih]
    exact ⟨fun ⟨hr, T, h1, h2⟩ ↦ ⟨T, ⟨hr, h1⟩, h2⟩, fun ⟨T, ⟨hr, h1⟩, h2⟩ ↦ ⟨hr, T, h1, h2⟩⟩

/-- Every entry fixed along `G.IsFixingSeqFrom S seq R` belongs to `S`. -/
theorem IsFixingSeqFrom.subset_of_mem {G : MixedGraph V} {S R : Set V} {seq : List V}
    (h : G.IsFixingSeqFrom S seq R) {x : V} (hx : x ∈ seq) : x ∈ S := by
  induction seq generalizing S with
  | nil => cases hx
  | cons r rs ih =>
    rcases h with ⟨hr, hrs⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    exacts [hr.mem, (ih hrs hmem).1]

/-- Every valid fixing sequence has pairwise distinct vertices (`seq.Nodup`). -/
theorem IsFixingSeqFrom.nodup {G : MixedGraph V} {S R : Set V} {seq : List V}
    (h : G.IsFixingSeqFrom S seq R) : seq.Nodup := by
  induction seq generalizing S with
  | nil => exact List.nodup_nil
  | cons _ _ ih =>
    rcases h with ⟨_, hrs⟩
    exact List.nodup_cons.mpr ⟨fun hmem ↦ (hrs.subset_of_mem hmem).2 rfl, ih hrs⟩

/-- The target set `R` reached by `G.IsFixingSeqFrom S seq R` equals `S \ {x | x ∈ seq}`. -/
theorem IsFixingSeqFrom.eq_sdiff {G : MixedGraph V} {S R : Set V} {seq : List V}
    (h : G.IsFixingSeqFrom S seq R) : R = S \ {x | x ∈ seq} := by
  induction seq generalizing S with
  | nil => simp [isFixingSeqFrom_nil.mp h]
  | cons _ _ ih => rcases h with ⟨_, hrs⟩; rw [ih hrs]; ext; simp [and_assoc]

/-- A list `seq : List V` is a fixing sequence reaching `R : Set V` in `G` if it sequentially fixes
vertices starting from `Set.univ` down to `R`. -/
def IsFixingSeq (G : MixedGraph V) (seq : List V) (R : Set V) : Prop :=
  G.IsFixingSeqFrom Set.univ seq R

theorem isFixingSeq_def (G : MixedGraph V) (seq : List V) (R : Set V) :
    G.IsFixingSeq seq R = G.IsFixingSeqFrom Set.univ seq R := by rfl

@[simp, grind =] theorem isFixingSeq_nil {G : MixedGraph V} {R : Set V} :
    G.IsFixingSeq [] R ↔ R = Set.univ := by rfl

theorem isFixingSeq_cons {G : MixedGraph V} {r : V} {rs : List V} {R : Set V} :
    G.IsFixingSeq (r :: rs) R ↔ G.IsFixable r ∧ G.IsFixingSeqFrom (Set.univ \ {r}) rs R := by
  rw [isFixingSeq_def, isFixingSeqFrom_cons, isFixableIn_univ_iff]

/-- Appending a vertex `r` fixable in `S` extends a fixing sequence reaching `S` to `S \ {r}`. -/
theorem IsFixingSeq.snoc {G : MixedGraph V} {seq : List V} {S : Set V} {r : V}
    (hseq : G.IsFixingSeq seq S) (hr : G.IsFixableIn S r) :
    G.IsFixingSeq (seq ++ [r]) (S \ {r}) := by
  rw [isFixingSeq_def, isFixingSeqFrom_append]; exact ⟨S, hseq, hr, rfl⟩

theorem IsFixingSeq.nodup {G : MixedGraph V} {seq : List V} {R : Set V}
    (h : G.IsFixingSeq seq R) : seq.Nodup := IsFixingSeqFrom.nodup h

theorem IsFixingSeq.eq_compl {G : MixedGraph V} {seq : List V} {R : Set V}
    (h : G.IsFixingSeq seq R) : R = {x | x ∈ seq}ᶜ := by
  rw [IsFixingSeqFrom.eq_sdiff h]; ext; simp

/-- A vertex subset `R : Set V` is reachable in `G` if some fixing sequence reaches `R`. -/
def IsReachableSet (G : MixedGraph V) (R : Set V) : Prop := ∃ seq : List V, G.IsFixingSeq seq R

theorem isReachableSet_def (G : MixedGraph V) (R : Set V) :
    G.IsReachableSet R = ∃ seq : List V, G.IsFixingSeq seq R := by rfl

@[grind =] theorem isReachableSet_iff {G : MixedGraph V} {R : Set V} :
    G.IsReachableSet R ↔ ∃ seq : List V, G.IsFixingSeq seq R := by rfl

@[simp] theorem isReachableSet_univ (G : MixedGraph V) : G.IsReachableSet Set.univ := ⟨[], rfl⟩

/-- If `S` is reachable in `G` and `r` is fixable in `S`, then `S \ {r}` is reachable in `G`. -/
theorem IsReachableSet.sdiff_singleton {G : MixedGraph V} {S : Set V} {r : V}
    (hS : G.IsReachableSet S) (hr : G.IsFixableIn S r) : G.IsReachableSet (S \ {r}) :=
  let ⟨seq, hseq⟩ := hS; ⟨seq ++ [r], hseq.snoc hr⟩

/-- A vertex subset `C : Set V` is intrinsic in `G` if `C` is both reachable and
bidirected-connected in `G`. -/
def IsIntrinsicSet (G : MixedGraph V) (C : Set V) : Prop :=
  G.IsReachableSet C ∧ G.IsBidirectedConnected C

theorem isIntrinsicSet_def (G : MixedGraph V) (C : Set V) :
    G.IsIntrinsicSet C = (G.IsReachableSet C ∧ G.IsBidirectedConnected C) := by rfl

@[grind =] theorem isIntrinsicSet_iff {G : MixedGraph V} {C : Set V} :
    G.IsIntrinsicSet C ↔ G.IsReachableSet C ∧ G.IsBidirectedConnected C := by rfl

theorem IsIntrinsicSet.isReachableSet {G : MixedGraph V} {C : Set V} (h : G.IsIntrinsicSet C) :
    G.IsReachableSet C := h.1

theorem IsIntrinsicSet.isBidirectedConnected {G : MixedGraph V} {C : Set V}
    (h : G.IsIntrinsicSet C) : G.IsBidirectedConnected C := h.2

theorem IsIntrinsicSet.nonempty {G : MixedGraph V} {C : Set V} (h : G.IsIntrinsicSet C) :
    C.Nonempty := h.2.nonempty

@[simp] theorem not_isIntrinsicSet_empty (G : MixedGraph V) : ¬ G.IsIntrinsicSet ∅ :=
  fun h ↦ G.not_isBidirectedConnected_empty h.2

/-- Single directed-step relation out of latent vertices `x ∈ L`: `G.latentDirRel L x y` holds iff
`x ∈ L` and `G.dir.Adj x y`. -/
def latentDirRel (G : MixedGraph V) (L : Set V) (x y : V) : Prop := x ∈ L ∧ G.dir.Adj x y

theorem latentDirRel_def (G : MixedGraph V) (L : Set V) (x y : V) :
    G.latentDirRel L x y = (x ∈ L ∧ G.dir.Adj x y) := by rfl

@[simp, grind =] theorem latentDirRel_iff {G : MixedGraph V} {L : Set V} {x y : V} :
    G.latentDirRel L x y ↔ x ∈ L ∧ G.dir.Adj x y := by rfl

/-- Unfolding `ReflTransGen (G.latentDirRel L) a u.1` at an observed target `u : ↥(Lᶜ)`. -/
theorem reflTransGen_latentDirRel_coe_iff {G : MixedGraph V} {L : Set V} {a : V} {u : ↥(Lᶜ)} :
    ReflTransGen (G.latentDirRel L) a u.val ↔
      a = u.val ∨ (a ∈ L ∧ ∃ z : V, G.dir.Adj a z ∧ ReflTransGen (G.latentDirRel L) z u.val) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases ReflTransGen.cases_head h with rfl | ⟨z, ⟨haL, haz⟩, hzu⟩
    exacts [.inl rfl, .inr ⟨haL, z, haz, hzu⟩]
  · rintro (rfl | ⟨haL, z, haz, hzu⟩)
    exacts [.refl, .head ⟨haL, haz⟩ hzu]

/-- The latent projection `σ(G, L)` of a mixed graph `G` marginalizing out a latent vertex set `L`,
factored onto `Statistics.DirectedMixedGraph.latentProjection G Lᶜ` on the observed vertex
subtype `↥(Lᶜ)`. -/
def latentProjection (G : MixedGraph V) (L : Set V) : MixedGraph ↥(Lᶜ) :=
  Statistics.DirectedMixedGraph.latentProjection G Lᶜ

@[simp, grind =] theorem latentProjection_dir_adj (G : MixedGraph V) (L : Set V) (u v : ↥(Lᶜ)) :
    (G.latentProjection L).dir.Adj u v ↔
      u ≠ v ∧ ∃ z : V, G.dir.Adj u.val z ∧ ReflTransGen (G.latentDirRel L) z v.val := by
  rw [latentProjection,
    Statistics.DirectedMixedGraph.latentProjection_directed_adj_iff_exists_reflTransGen]
  simp only [Set.notMem_compl_iff]
  rfl

@[simp, grind =] theorem latentProjection_bidir_adj (G : MixedGraph V) (L : Set V) (u v : ↥(Lᶜ)) :
    (G.latentProjection L).bidir.Adj u v ↔
      u ≠ v ∧
        ((∃ l ∈ L, ReflTransGen (G.latentDirRel L) l u.val ∧
            ReflTransGen (G.latentDirRel L) l v.val) ∨
          ∃ a b : V, G.bidir.Adj a b ∧
            ReflTransGen (G.latentDirRel L) a u.val ∧
            ReflTransGen (G.latentDirRel L) b v.val) := by
  rw [latentProjection,
    Statistics.DirectedMixedGraph.latentProjection_bidirected_adj_iff_exists_reflTransGen]
  simp only [Set.notMem_compl_iff]
  rfl

/-- Latent projection `G.latentProjection L` is monotone in `G`. -/
@[gcongr] theorem latentProjection_mono {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) (L : Set V) :
    G₁.latentProjection L ≤ G₂.latentProjection L :=
  Statistics.DirectedMixedGraph.latentProjection_mono hle Lᶜ

/-- When `G.dir` is loopless, `G.deleteVertices L` is a spanning subgraph of
`G.latentProjection L`. -/
theorem deleteVertices_le_latentProjection {G : MixedGraph V} (hloop : G.dir.IsLoopless)
    (L : Set V) : G.deleteVertices L ≤ G.latentProjection L := by
  rw [le_iff]
  refine ⟨fun u v hadj ↦ ?_, fun u v hadj ↦ ?_⟩
  · rw [dir_deleteVertices, Digraph.induce_adj] at hadj
    exact Statistics.DirectedMixedGraph.directed_adj_latentProjection_of_adj
      (fun h ↦ hloop.ne_of_adj hadj (congrArg Subtype.val h)) hadj
  · rw [bidir_deleteVertices, SimpleGraph.induce_adj] at hadj
    exact Statistics.DirectedMixedGraph.bidirected_adj_latentProjection_of_adj hadj

private lemma reflTransGen_split_first_obs {G : MixedGraph V} {L : Set V} {x : V} {v : ↥(Lᶜ)}
    (h : ReflTransGen G.dir.Adj x v.val) :
    ∃ w : ↥(Lᶜ), ReflTransGen (G.latentDirRel L) x w.val ∧
      ReflTransGen (G.latentProjection L).dir.Adj w v := by
  refine ReflTransGen.head_induction_on h ⟨v, .refl, .refl⟩ ?_
  intro a b hab _ ih
  obtain ⟨w, hbw, hwv⟩ := ih
  by_cases ha : a ∈ L
  · exact ⟨w, .head ⟨ha, hab⟩ hbw, hwv⟩
  · let a' : ↥(Lᶜ) := ⟨a, ha⟩
    by_cases haw : a' = w
    · exact ⟨a', .refl, haw ▸ hwv⟩
    · exact ⟨a', .refl, .head (latentProjection_dir_adj G L a' w |>.mpr ⟨haw, b, hab, hbw⟩) hwv⟩

/-- Directed reachability (`ReflTransGen`) in `G.latentProjection L` between observed vertices
`u, v : ↥(Lᶜ)` coincides with directed reachability in `G.dir`. -/
theorem reflTransGen_latentProjection_dir_iff (G : MixedGraph V) (L : Set V) (u v : ↥(Lᶜ)) :
    ReflTransGen (G.latentProjection L).dir.Adj u v ↔ ReflTransGen G.dir.Adj u.val v.val := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
    · exact .refl
    · exact (Statistics.DirectedMixedGraph.transGen_latentProjection_directed_le
        G Lᶜ ht).to_reflTransGen
  · obtain ⟨w, huw, hwv⟩ := reflTransGen_split_first_obs h
    rcases ReflTransGen.cases_head huw with hval | ⟨_, ⟨huL, _⟩, _⟩
    · exact Subtype.ext hval ▸ hwv
    · exact False.elim (u.property huL)

/-- Latent projection preserves the ADMG property: if `G` is an ADMG, then `G.latentProjection L`
is an ADMG for every latent vertex set `L : Set V`. -/
theorem IsADMG.latentProjection {G : MixedGraph V} (hG : G.IsADMG) (L : Set V) :
    (G.latentProjection L).IsADMG :=
  Statistics.DirectedMixedGraph.IsADMG.latentProjection hG Lᶜ

end FixingAndLatentProjection

section FiniteWitnesses

/-- The three-vertex instrumental-variable bow ADMG on `Fin 3`, with directed chain `0 → 1 → 2` and
confounding bidirected edge `1 ↔ 2`. -/
def ivMixedGraphFinThree : MixedGraph (Fin 3) where
  directed := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide))
        (fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide))⟩ }

private lemma ivMixedGraphFinThree_dir_lt {u v : Fin 3}
    (h : ivMixedGraphFinThree.dir.Adj u v) : u < v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma transGen_lt_of_step_lt {n : ℕ} {D : Digraph (Fin n)}
    (hlt : ∀ ⦃u v : Fin n⦄, D.Adj u v → u < v) {u v : Fin n} (h : TransGen D.Adj u v) :
    u < v := by
  induction h with
  | single hadj => exact hlt hadj
  | tail _ hadj ih => exact ih.trans (hlt hadj)

/-- Comprehensive verification of `ivMixedGraphFinThree`: it is an ADMG with a bow on `(1, 2)` and
no bow on `(0, 1)`; `0` and `2` are fixable while `1` is not globally fixable yet becomes fixable in
`{0, 1}`; `{1, 2}` and `{1}` are intrinsic sets; and `{2}` is bidirected-connected but not
reachable by any fixing sequence. -/
theorem ivMixedGraphFinThree_properties :
    ivMixedGraphFinThree.IsADMG ∧
      ivMixedGraphFinThree.HasBow 1 2 ∧
      ¬ ivMixedGraphFinThree.HasBow 0 1 ∧
      ivMixedGraphFinThree.IsFixable 0 ∧
      ¬ ivMixedGraphFinThree.IsFixable 1 ∧
      ivMixedGraphFinThree.IsFixable 2 ∧
      ivMixedGraphFinThree.IsFixableIn ({0, 1} : Set (Fin 3)) 1 ∧
      ivMixedGraphFinThree.IsIntrinsicSet ({1, 2} : Set (Fin 3)) ∧
      ivMixedGraphFinThree.IsIntrinsicSet ({1} : Set (Fin 3)) ∧
      ivMixedGraphFinThree.IsBidirectedConnected ({2} : Set (Fin 3)) ∧
      ¬ ivMixedGraphFinThree.IsReachableSet ({2} : Set (Fin 3)) := by
  have hadmg : ivMixedGraphFinThree.IsADMG := by
    rw [isADMG_iff, Digraph.isAcyclic_iff]
    exact fun v hvv ↦
      lt_irrefl v (transGen_lt_of_step_lt (fun _ _ ↦ ivMixedGraphFinThree_dir_lt) hvv)
  have hbow12 : ivMixedGraphFinThree.HasBow 1 2 := ⟨.inl (.inr ⟨rfl, rfl⟩), .inl ⟨rfl, rfl⟩⟩
  have hnobow01 : ¬ ivMixedGraphFinThree.HasBow 0 1 := by
    rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> exact absurd h (by decide)
  have hfix0 : ivMixedGraphFinThree.IsFixable 0 := by
    rw [isFixable_iff_forall]; intro u hbi _; rcases hbi with ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ => rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hnofix1 : ¬ ivMixedGraphFinThree.IsFixable 1 := by
    rw [isFixable_iff_forall]; intro h
    exact absurd (h 2 (SimpleGraph.Adj.reachable (.inl ⟨rfl, rfl⟩))
      (ReflTransGen.single (.inr ⟨rfl, rfl⟩))) (by decide)
  have hfix2 : ivMixedGraphFinThree.IsFixable 2 := by
    refine isFixable_of_children_eq_empty ?_
    ext w; simp only [mem_children_iff, Set.mem_empty_iff_false, iff_false]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
  have hfix1_in_01 : ivMixedGraphFinThree.IsFixableIn ({0, 1} : Set (Fin 3)) 1 := by
    refine isFixableIn_of_forall_not_adj (.inr rfl) ?_
    rintro w (rfl | rfl) (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
  have hset0 : (Set.univ : Set (Fin 3)) \ {0} = {1, 2} := by ext x; fin_cases x <;> simp
  have hreach12 : ivMixedGraphFinThree.IsReachableSet ({1, 2} : Set (Fin 3)) :=
    ⟨[0], isFixingSeq_cons.mpr ⟨hfix0, isFixingSeqFrom_nil.mpr hset0.symm⟩⟩
  have hconn12 : ivMixedGraphFinThree.IsBidirectedConnected ({1, 2} : Set (Fin 3)) := by
    rw [isBidirectedConnected_iff]; refine ⟨⟨1, .inl rfl⟩, fun u hu v hv ↦ ?_⟩
    have h12 : (ivMixedGraphFinThree.bidir.induce ({1, 2} : Set (Fin 3))).Adj
        ⟨1, .inl rfl⟩ ⟨2, .inr rfl⟩ := .inl ⟨rfl, rfl⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [.refl _, h12.reachable, h12.symm.reachable, .refl _]
  have hint12 : ivMixedGraphFinThree.IsIntrinsicSet ({1, 2} : Set (Fin 3)) := ⟨hreach12, hconn12⟩
  have hfix2_in_12 : ivMixedGraphFinThree.IsFixableIn ({1, 2} : Set (Fin 3)) 2 := by
    refine isFixableIn_of_forall_not_adj (.inr rfl) ?_
    rintro w (rfl | rfl) (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
  have hint1 : ivMixedGraphFinThree.IsIntrinsicSet ({1} : Set (Fin 3)) := by
    refine ⟨?_, ivMixedGraphFinThree.isBidirectedConnected_singleton 1⟩
    have hset : ({1, 2} : Set (Fin 3)) \ {2} = {1} := by ext x; fin_cases x <;> simp
    exact hset ▸ hreach12.sdiff_singleton hfix2_in_12
  have hnofix1_in_12 : ¬ ivMixedGraphFinThree.IsFixableIn ({1, 2} : Set (Fin 3)) 1 := by
    intro h
    have hbi : (ivMixedGraphFinThree.induce ({1, 2} : Set (Fin 3))).bidir.Reachable
        ⟨1, .inl rfl⟩ ⟨2, .inr rfl⟩ := by
      rw [bidir_induce]; exact SimpleGraph.Adj.reachable (.inl ⟨rfl, rfl⟩)
    have hadj12 : (ivMixedGraphFinThree.induce ({1, 2} : Set (Fin 3))).dir.Adj
        ⟨1, .inl rfl⟩ ⟨2, .inr rfl⟩ := by
      rw [dir_induce, Digraph.induce_adj]; exact .inr ⟨rfl, rfl⟩
    exact absurd (h.2 2 (.inr rfl) hbi (ReflTransGen.single hadj12)) (by decide)
  have hnoreach2 : ¬ ivMixedGraphFinThree.IsReachableSet ({2} : Set (Fin 3)) := by
    rintro ⟨seq, hseq⟩
    have heq := hseq.eq_compl
    cases seq with
    | nil =>
      have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := by rw [heq]; simp
      exact absurd this (by decide)
    | cons r rs =>
      rw [isFixingSeq_cons] at hseq; rcases hseq with ⟨hr, hrs⟩
      have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
      rcases hr012 with rfl | rfl | rfl
      · rw [hset0] at hrs
        cases rs with
        | nil =>
          rw [isFixingSeqFrom_nil] at hrs
          have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := by rw [hrs]; simp
          exact absurd this (by decide)
        | cons r₂ rs₂ =>
          rw [isFixingSeqFrom_cons] at hrs; rcases hrs with ⟨hr₂, hrs₂⟩
          rcases hr₂.mem with h1 | h2
          · subst h1; exact hnofix1_in_12 hr₂
          · have h2' : r₂ = 2 := h2; subst h2'
            have h2mem : (2 : Fin 3) ∈ ({2} : Set (Fin 3)) := rfl
            rw [hrs₂.eq_sdiff] at h2mem; exact h2mem.1.2 rfl
      · exact hnofix1 hr
      · have h2mem : (2 : Fin 3) ∈ ({2} : Set (Fin 3)) := rfl
        rw [heq] at h2mem; exact h2mem List.mem_cons_self
  exact ⟨hadmg, hbow12, hnobow01, hfix0, hnofix1, hfix2, hfix1_in_01, hint12, hint1,
    ivMixedGraphFinThree.isBidirectedConnected_singleton 2, hnoreach2⟩

/-- Non-vacuity witness on `Fin 3`: there exists an ADMG with a bow, both fixable and non-fixable
vertices, intrinsic sets of sizes `1` and `2`, and a bidirected-connected singleton that is not
reachable by any fixing sequence. -/
theorem exists_fin_three_admg_bow_and_nonReachable :
    ∃ G : MixedGraph (Fin 3),
      G.IsADMG ∧ G.HasBow 1 2 ∧ G.IsFixable 0 ∧ ¬ G.IsFixable 1 ∧
        G.IsIntrinsicSet ({1, 2} : Set (Fin 3)) ∧
        G.IsBidirectedConnected ({2} : Set (Fin 3)) ∧
        ¬ G.IsReachableSet ({2} : Set (Fin 3)) := by
  obtain ⟨h1, h2, _, h4, h5, _, _, h8, _, h10, h11⟩ := ivMixedGraphFinThree_properties
  exact ⟨ivMixedGraphFinThree, h1, h2, h4, h5, h8, h10, h11⟩

/-- The four-vertex Verma ADMG on `Fin 4`, with directed chain `1 → 2 → 3` and bidirected edges
`0 ↔ 1` and `1 ↔ 3`. -/
def vermaMixedGraphFinFour : MixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)⟩
  bidirected :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }

private lemma vermaMixedGraphFinFour_dir_lt {u v : Fin 4}
    (h : vermaMixedGraphFinFour.dir.Adj u v) : u < v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma verma_latentDirRel_one_eq_iff {a b : Fin 4} :
    ReflTransGen (vermaMixedGraphFinFour.latentDirRel ({1} : Set (Fin 4))) a b ↔
      a = b ∨ (a = 1 ∧ b = 2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @tail x _ _ hxy ih =>
      rcases hxy with ⟨rfl : x = 1, ⟨_, rfl⟩ | ⟨h, _⟩⟩
      · rcases ih with rfl | ⟨_, h2⟩
        exacts [.inr ⟨rfl, rfl⟩, absurd h2 (by decide)]
      · exact absurd h (by decide)
  · rintro (rfl | ⟨rfl, rfl⟩)
    exacts [.refl, ReflTransGen.single ⟨rfl, .inl ⟨rfl, rfl⟩⟩]

/-- Comprehensive verification of `vermaMixedGraphFinFour`: it is a bow-free ADMG with
`district 1 = {0, 1, 3}`, vertex `1` is not fixable while `2` is fixable, `{0, 1, 3}` is an
intrinsic set reached by fixing `[2]`, projecting out `L = {1}` induces `0 ↔ 2` and a bow `(2, 3)`
while blocking `0 ↔ 3` at collider `1`, and projecting out `L = {1, 2}` induces `0 ↔ 3`. -/
theorem vermaMixedGraphFinFour_properties :
    vermaMixedGraphFinFour.IsADMG ∧
      (∀ u v : Fin 4, ¬ vermaMixedGraphFinFour.HasBow u v) ∧
      vermaMixedGraphFinFour.district 1 = ({0, 1, 3} : Set (Fin 4)) ∧
      ¬ vermaMixedGraphFinFour.IsFixable 1 ∧
      vermaMixedGraphFinFour.IsFixable 2 ∧
      vermaMixedGraphFinFour.IsIntrinsicSet ({0, 1, 3} : Set (Fin 4)) ∧
      (vermaMixedGraphFinFour.latentProjection ({1} : Set (Fin 4))).bidir.Adj
        ⟨0, by simp⟩ ⟨2, by simp⟩ ∧
      (vermaMixedGraphFinFour.latentProjection ({1} : Set (Fin 4))).HasBow
        ⟨2, by simp⟩ ⟨3, by simp⟩ ∧
      ¬ (vermaMixedGraphFinFour.latentProjection ({1} : Set (Fin 4))).bidir.Adj
          ⟨0, by simp⟩ ⟨3, by simp⟩ ∧
      (vermaMixedGraphFinFour.latentProjection ({1, 2} : Set (Fin 4))).bidir.Adj
        ⟨0, by simp⟩ ⟨3, by simp⟩ := by
  have hadmg : vermaMixedGraphFinFour.IsADMG := by
    rw [isADMG_iff, Digraph.isAcyclic_iff]
    exact fun v hvv ↦
      lt_irrefl v (transGen_lt_of_step_lt (fun _ _ ↦ vermaMixedGraphFinFour_dir_lt) hvv)
  have hnobow : ∀ u v : Fin 4, ¬ vermaMixedGraphFinFour.HasBow u v := by
    rintro u v ⟨hdir, hbi⟩
    rcases hdir with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases hbi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  have h10 : vermaMixedGraphFinFour.bidir.Adj 1 0 := .inr (.inl ⟨rfl, rfl⟩)
  have h13 : vermaMixedGraphFinFour.bidir.Adj 1 3 := .inr (.inr (.inl ⟨rfl, rfl⟩))
  have hno2 : ∀ w : Fin 4, ¬ vermaMixedGraphFinFour.bidir.Adj 2 w := by
    rintro w (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
  have h2not : (2 : Fin 4) ∉ vermaMixedGraphFinFour.district 1 := by
    intro h2; rw [mem_district_iff] at h2; rcases h2.symm with ⟨p⟩
    cases p with | @cons _ w _ hadj _ => exact hno2 w hadj
  have hdis1 : vermaMixedGraphFinFour.district 1 = ({0, 1, 3} : Set (Fin 4)) := by
    ext x; rw [mem_district_iff]
    fin_cases x <;> simp [h10.reachable, mt mem_district_iff.mpr h2not, h13.reachable]
  have hnofix1 : ¬ vermaMixedGraphFinFour.IsFixable 1 := by
    rw [isFixable_iff_forall]; intro h
    have hdir13 : ReflTransGen vermaMixedGraphFinFour.dir.Adj 1 3 :=
      (ReflTransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)
    exact absurd (h 3 h13.reachable hdir13) (by decide)
  have hfix2 : vermaMixedGraphFinFour.IsFixable 2 := by
    rw [isFixable_iff_forall]; intro u hbi _; rcases hbi with ⟨p⟩
    cases p with | nil => rfl | @cons _ w _ hadj _ => exact False.elim (hno2 w hadj)
  have hint013 : vermaMixedGraphFinFour.IsIntrinsicSet ({0, 1, 3} : Set (Fin 4)) := by
    refine ⟨⟨[2], ?_⟩, hdis1 ▸ vermaMixedGraphFinFour.isBidirectedConnected_district 1⟩
    rw [isFixingSeq_cons]; refine ⟨hfix2, ?_⟩
    rw [isFixingSeqFrom_nil]; ext x; fin_cases x <;> simp
  have hstep12 : vermaMixedGraphFinFour.latentDirRel ({1} : Set (Fin 4)) 1 2 :=
    ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have hproj1_02 : (vermaMixedGraphFinFour.latentProjection ({1} : Set (Fin 4))).bidir.Adj
      ⟨0, by simp⟩ ⟨2, by simp⟩ :=
    latentProjection_bidir_adj _ _ _ _ |>.mpr
      ⟨by decide, .inr ⟨0, 1, .inl ⟨rfl, rfl⟩, .refl, ReflTransGen.single hstep12⟩⟩
  have hproj1_bow23 : (vermaMixedGraphFinFour.latentProjection ({1} : Set (Fin 4))).HasBow
      ⟨2, by simp⟩ ⟨3, by simp⟩ :=
    ⟨.inl ((latentProjection_dir_adj _ _ _ _).mpr ⟨by decide, 3, .inr ⟨rfl, rfl⟩, .refl⟩),
      (latentProjection_bidir_adj _ _ _ _).mpr
        ⟨by decide, .inr ⟨1, 3, h13, ReflTransGen.single hstep12, .refl⟩⟩⟩
  have hproj1_no03 : ¬ (vermaMixedGraphFinFour.latentProjection ({1} : Set (Fin 4))).bidir.Adj
      ⟨0, by simp⟩ ⟨3, by simp⟩ := by
    rw [latentProjection_bidir_adj]
    rintro ⟨_, ⟨l, rfl : l = 1, hl0, _⟩ | ⟨a, b, hab, ha0, hb3⟩⟩
    · rcases verma_latentDirRel_one_eq_iff.mp hl0 with h | ⟨_, h⟩ <;> exact absurd h (by decide)
    · rw [verma_latentDirRel_one_eq_iff] at ha0 hb3
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | (rcases hb3 with h | ⟨_, h⟩ <;> exact absurd h (by decide))
              | (rcases ha0 with h | ⟨_, h⟩ <;> exact absurd h (by decide))
  have hproj12_03 : (vermaMixedGraphFinFour.latentProjection ({1, 2} : Set (Fin 4))).bidir.Adj
      ⟨0, by simp⟩ ⟨3, by simp⟩ := by
    have hs1 : vermaMixedGraphFinFour.latentDirRel ({1, 2} : Set (Fin 4)) 1 2 :=
      ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩
    have hs2 : vermaMixedGraphFinFour.latentDirRel ({1, 2} : Set (Fin 4)) 2 3 :=
      ⟨.inr rfl, .inr ⟨rfl, rfl⟩⟩
    exact (latentProjection_bidir_adj _ _ _ _).mpr
      ⟨by decide, .inr ⟨0, 1, .inl ⟨rfl, rfl⟩, .refl, (ReflTransGen.single hs1).tail hs2⟩⟩
  exact ⟨hadmg, hnobow, hdis1, hnofix1, hfix2, hint013, hproj1_02, hproj1_bow23, hproj1_no03,
    hproj12_03⟩

/-- Non-vacuity witness on `Fin 4`: there exists a bow-free ADMG possessing a non-fixable vertex,
a size-`3` intrinsic district reached by graph fixing, a latent projection creating a bow while
blocking collider paths, and a two-vertex latent projection inducing confounding across a chain. -/
theorem exists_fin_four_verma_admg_fixing_and_latentProjection :
    ∃ G : MixedGraph (Fin 4),
      G.IsADMG ∧ (∀ u v : Fin 4, ¬ G.HasBow u v) ∧
        ¬ G.IsFixable 1 ∧ G.IsFixable 2 ∧
        G.IsIntrinsicSet ({0, 1, 3} : Set (Fin 4)) ∧
        (G.latentProjection ({1} : Set (Fin 4))).HasBow ⟨2, by simp⟩ ⟨3, by simp⟩ ∧
        ¬ (G.latentProjection ({1} : Set (Fin 4))).bidir.Adj ⟨0, by simp⟩ ⟨3, by simp⟩ ∧
        (G.latentProjection ({1, 2} : Set (Fin 4))).bidir.Adj ⟨0, by simp⟩ ⟨3, by simp⟩ := by
  obtain ⟨h1, h2, _, h4, h5, h6, _, h8, h9, h10⟩ := vermaMixedGraphFinFour_properties
  exact ⟨vermaMixedGraphFinFour, h1, h2, h4, h5, h6, h8, h9, h10⟩

end FiniteWitnesses

end MixedGraph

end ProbabilityTheory
