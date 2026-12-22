module

public import PaperLib.Statistics.Causal.DSeparation

/-!
# Directed Mixed Graphs, Familial Relations, and Districts

This module develops the foundational lattice algebra, acyclicity hierarchy, surgical mutilations,
familial closure calculus, converse duality, and bidirected district partitions of directed mixed
graphs (`Statistics.DirectedMixedGraph V`) on arbitrary universe-polymorphic vertex types
`V : Type*` without finiteness or decidability assumptions:

1. **Directed mixed graphs, Boolean algebra structure, subgraphs, surgical mutilation, and
   converse**: `Statistics.DirectedMixedGraph V` pairing `directed : Digraph V` with
   `bidirected : SimpleGraph V`; its `CompleteAtomicBooleanAlgebra` lattice and order isomorphism
   `prodOrderIso` with `Digraph V × SimpleGraph V`; canonical embeddings `pureDirected` and
   `pureBidirected`; induced subgraphs `induce`; outgoing-arc surgical mutilation `deleteOutEdges`;
   directed-arc converse `reverse` ($G^{\mathrm{op}}$) and `reverseOrderIso`; and acyclicity
   predicates `IsADMG` and `IsDAG`.
2. **Familial sets, strict and reflexive ancestry, and ancestral sets**: `parents`, `children`,
   `strictAncestors`, `strictDescendants`, `ancestors`, `descendants`, `parentSet`, `childSet`,
   `strictAncestorSet`, `strictDescendantSet`, `ancestorSet`, `descendantSet`, `IsAncestralSet`,
   digraph bridges `ancestorSet_eq_digraph_ancestorSet` and
   `descendantSet_eq_digraph_descendantSet`, idempotence, union distributivity, monotonicity,
   converse duality, and ADMG irreflexivity/asymmetry laws.
3. **Districts ($c$-components) and finite witnesses**: `SameDistrict`, `district`,
   `sameDistrictSetoid`, partition and restriction properties, singleton collapse on DAGs, and
   finite witnesses `bowADMGFinTwo`, `chainBidirectedADMGFinThree`, and `directedCycleFinThree`.

## Main declarations

- `Statistics.DirectedMixedGraph`, `Statistics.DirectedMixedGraph.prodOrderIso`,
  `Statistics.DirectedMixedGraph.pureDirected`, `Statistics.DirectedMixedGraph.pureBidirected`,
  `Statistics.DirectedMixedGraph.induce`, `Statistics.DirectedMixedGraph.deleteOutEdges`,
  `Statistics.DirectedMixedGraph.reverse`, `Statistics.DirectedMixedGraph.reverseOrderIso`
- `Statistics.DirectedMixedGraph.IsADMG`, `Statistics.DirectedMixedGraph.IsDAG`
- `Statistics.DirectedMixedGraph.parents`, `Statistics.DirectedMixedGraph.children`,
  `Statistics.DirectedMixedGraph.strictAncestors`,
  `Statistics.DirectedMixedGraph.strictDescendants`, `Statistics.DirectedMixedGraph.ancestors`,
  `Statistics.DirectedMixedGraph.descendants`, `Statistics.DirectedMixedGraph.parentSet`,
  `Statistics.DirectedMixedGraph.childSet`, `Statistics.DirectedMixedGraph.strictAncestorSet`,
  `Statistics.DirectedMixedGraph.strictDescendantSet`,
  `Statistics.DirectedMixedGraph.ancestorSet`, `Statistics.DirectedMixedGraph.descendantSet`,
  `Statistics.DirectedMixedGraph.IsAncestralSet`
- `Statistics.DirectedMixedGraph.SameDistrict`, `Statistics.DirectedMixedGraph.district`,
  `Statistics.DirectedMixedGraph.sameDistrictSetoid`,
  `Statistics.DirectedMixedGraph.bowADMGFinTwo`,
  `Statistics.DirectedMixedGraph.chainBidirectedADMGFinThree`,
  `Statistics.DirectedMixedGraph.directedCycleFinThree`

## References

* F. Richard Guo, Qingyuan Zhao, *Confounder selection via iterative graph expansion*,
  arXiv:2309.06053 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Statistics

/-- A directed mixed graph $G = (V, D, B)$ on a vertex type `V`, consisting of a directed graph
`directed : Digraph V` encoding direct causal arcs and an undirected simple graph
`bidirected : SimpleGraph V` encoding symmetric loopless confounding edges. -/
@[ext]
structure DirectedMixedGraph (V : Type*) where
  /-- The directed component $D$ of the directed mixed graph. -/
  directed : Digraph V
  /-- The bidirected simple-graph component $B$ of the directed mixed graph. -/
  bidirected : SimpleGraph V

namespace DirectedMixedGraph

section Lattice
variable {V : Type*}

/-- Canonical bijection between `DirectedMixedGraph V` and `Digraph V × SimpleGraph V`. -/
def equivProd (V : Type*) : DirectedMixedGraph V ≃ Digraph V × SimpleGraph V where
  toFun G := (G.directed, G.bidirected)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivProd_apply (G : DirectedMixedGraph V) :
    equivProd V G = (G.directed, G.bidirected) := by rfl

@[simp, grind =] theorem equivProd_symm_apply (p : Digraph V × SimpleGraph V) :
    (equivProd V).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Under spanning mixed subgraph inclusion, `DirectedMixedGraph V` forms a
`CompleteAtomicBooleanAlgebra` with componentwise lattice operations. -/
instance instCompleteAtomicBooleanAlgebra :
    CompleteAtomicBooleanAlgebra (DirectedMixedGraph V) :=
  (equivProd V).completeAtomicBooleanAlgebra

lemma le_def (G₁ G₂ : DirectedMixedGraph V) :
    (G₁ ≤ G₂) = (G₁.directed ≤ G₂.directed ∧ G₁.bidirected ≤ G₂.bidirected) := by rfl

/-- Spanning mixed subgraph inclusion holds iff both components are spanning subgraphs. -/
@[grind =] theorem le_iff {G₁ G₂ : DirectedMixedGraph V} :
    G₁ ≤ G₂ ↔ G₁.directed ≤ G₂.directed ∧ G₁.bidirected ≤ G₂.bidirected := by rfl

@[simp, grind =] theorem mk_le_mk {D₁ D₂ : Digraph V} {B₁ B₂ : SimpleGraph V} :
    (⟨D₁, B₁⟩ : DirectedMixedGraph V) ≤ ⟨D₂, B₂⟩ ↔ D₁ ≤ D₂ ∧ B₁ ≤ B₂ := by rfl

@[gcongr] theorem directed_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) :
    G₁.directed ≤ G₂.directed := h.1

@[gcongr] theorem bidirected_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) :
    G₁.bidirected ≤ G₂.bidirected := h.2

@[simp, grind =] theorem bot_directed : (⊥ : DirectedMixedGraph V).directed = ⊥ := by rfl

@[simp, grind =] theorem bot_bidirected : (⊥ : DirectedMixedGraph V).bidirected = ⊥ := by rfl

@[simp, grind =] theorem top_directed : (⊤ : DirectedMixedGraph V).directed = ⊤ := by rfl

@[simp, grind =] theorem top_bidirected : (⊤ : DirectedMixedGraph V).bidirected = ⊤ := by rfl

@[simp, grind =] theorem sup_directed (G₁ G₂ : DirectedMixedGraph V) :
    (G₁ ⊔ G₂).directed = G₁.directed ⊔ G₂.directed := by rfl

@[simp, grind =] theorem sup_bidirected (G₁ G₂ : DirectedMixedGraph V) :
    (G₁ ⊔ G₂).bidirected = G₁.bidirected ⊔ G₂.bidirected := by rfl

@[simp, grind =] theorem inf_directed (G₁ G₂ : DirectedMixedGraph V) :
    (G₁ ⊓ G₂).directed = G₁.directed ⊓ G₂.directed := by rfl

@[simp, grind =] theorem inf_bidirected (G₁ G₂ : DirectedMixedGraph V) :
    (G₁ ⊓ G₂).bidirected = G₁.bidirected ⊓ G₂.bidirected := by rfl

@[simp, grind =] theorem sdiff_directed (G₁ G₂ : DirectedMixedGraph V) :
    (G₁ \ G₂).directed = G₁.directed \ G₂.directed := by rfl

@[simp, grind =] theorem sdiff_bidirected (G₁ G₂ : DirectedMixedGraph V) :
    (G₁ \ G₂).bidirected = G₁.bidirected \ G₂.bidirected := by rfl

@[simp, grind =] theorem compl_directed (G : DirectedMixedGraph V) :
    Gᶜ.directed = G.directedᶜ := by rfl

@[simp, grind =] theorem compl_bidirected (G : DirectedMixedGraph V) :
    Gᶜ.bidirected = G.bidirectedᶜ := by rfl

/-- Canonical order isomorphism between `DirectedMixedGraph V` and `Digraph V × SimpleGraph V`. -/
def prodOrderIso (V : Type*) : DirectedMixedGraph V ≃o Digraph V × SimpleGraph V where
  toEquiv := equivProd V
  map_rel_iff' := .rfl

@[simp] theorem prodOrderIso_apply (G : DirectedMixedGraph V) :
    prodOrderIso V G = (G.directed, G.bidirected) := by rfl

@[simp] theorem prodOrderIso_symm_apply (p : Digraph V × SimpleGraph V) :
    (prodOrderIso V).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Default inhabited instance on `DirectedMixedGraph V` given by `⊥`. -/
instance instInhabited : Inhabited (DirectedMixedGraph V) := ⟨⊥⟩

@[simp] theorem default_eq_bot : (default : DirectedMixedGraph V) = ⊥ := by rfl

/-- On an empty vertex type, `⊥` is the unique directed mixed graph. -/
instance instUnique [IsEmpty V] : Unique (DirectedMixedGraph V) where
  default := ⊥
  uniq _ := DirectedMixedGraph.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- On any nonempty vertex type, `DirectedMixedGraph V` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty V] : Nontrivial (DirectedMixedGraph V) :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg directed h)⟩⟩

end Lattice

section ConverseAndSubgraphs
variable {V : Type*}

/-- Canonical embedding of a digraph `D` as the purely directed mixed graph `(V, D, ⊥)`. -/
def pureDirected (D : Digraph V) : DirectedMixedGraph V := ⟨D, ⊥⟩

lemma pureDirected_def (D : Digraph V) : pureDirected D = ⟨D, ⊥⟩ := by rfl

@[simp, grind =] theorem pureDirected_directed (D : Digraph V) :
    (pureDirected D).directed = D := by rfl

@[simp, grind =] theorem pureDirected_bidirected (D : Digraph V) :
    (pureDirected D).bidirected = ⊥ := by rfl

@[simp] theorem pureDirected_bot : pureDirected (⊥ : Digraph V) = ⊥ := by rfl

theorem pureDirected_injective : Injective (pureDirected (V := V)) :=
  fun _ _ h ↦ congrArg directed h

@[simp] theorem pureDirected_inj {D₁ D₂ : Digraph V} :
    pureDirected D₁ = pureDirected D₂ ↔ D₁ = D₂ := pureDirected_injective.eq_iff

@[gcongr, mono] theorem pureDirected_mono : Monotone (pureDirected (V := V)) :=
  fun _ _ h ↦ ⟨h, le_rfl⟩

@[simp] theorem pureDirected_le_pureDirected_iff {D₁ D₂ : Digraph V} :
    pureDirected D₁ ≤ pureDirected D₂ ↔ D₁ ≤ D₂ := ⟨fun h ↦ h.1, fun h ↦ pureDirected_mono h⟩

theorem pureDirected_directed_le (G : DirectedMixedGraph V) : pureDirected G.directed ≤ G :=
  ⟨le_rfl, bot_le⟩

/-- Canonical embedding of a simple graph `B` as the purely bidirected mixed graph `(V, ⊥, B)`. -/
def pureBidirected (B : SimpleGraph V) : DirectedMixedGraph V := ⟨⊥, B⟩

lemma pureBidirected_def (B : SimpleGraph V) : pureBidirected B = ⟨⊥, B⟩ := by rfl

@[simp, grind =] theorem pureBidirected_directed (B : SimpleGraph V) :
    (pureBidirected B).directed = ⊥ := by rfl

@[simp, grind =] theorem pureBidirected_bidirected (B : SimpleGraph V) :
    (pureBidirected B).bidirected = B := by rfl

@[simp] theorem pureBidirected_bot : pureBidirected (⊥ : SimpleGraph V) = ⊥ := by rfl

theorem pureBidirected_injective : Injective (pureBidirected (V := V)) :=
  fun _ _ h ↦ congrArg bidirected h

@[simp] theorem pureBidirected_inj {B₁ B₂ : SimpleGraph V} :
    pureBidirected B₁ = pureBidirected B₂ ↔ B₁ = B₂ := pureBidirected_injective.eq_iff

@[gcongr, mono] theorem pureBidirected_mono : Monotone (pureBidirected (V := V)) :=
  fun _ _ h ↦ ⟨le_rfl, h⟩

@[simp] theorem pureBidirected_le_pureBidirected_iff {B₁ B₂ : SimpleGraph V} :
    pureBidirected B₁ ≤ pureBidirected B₂ ↔ B₁ ≤ B₂ := ⟨fun h ↦ h.2, fun h ↦ pureBidirected_mono h⟩

theorem pureBidirected_bidirected_le (G : DirectedMixedGraph V) :
    pureBidirected G.bidirected ≤ G := ⟨bot_le, le_rfl⟩

@[simp] theorem pureDirected_sup_pureBidirected (G : DirectedMixedGraph V) :
    pureDirected G.directed ⊔ pureBidirected G.bidirected = G := by ext <;> simp

/-- The induced mixed subgraph $G[S] = (S, D[S], B[S])$ of `G` on `S : Set V`. -/
def induce (G : DirectedMixedGraph V) (S : Set V) : DirectedMixedGraph S :=
  ⟨G.directed.induce S, G.bidirected.induce S⟩

lemma induce_def (G : DirectedMixedGraph V) (S : Set V) :
    G.induce S = ⟨G.directed.induce S, G.bidirected.induce S⟩ := by rfl

@[simp, grind =] theorem induce_directed (G : DirectedMixedGraph V) (S : Set V) :
    (G.induce S).directed = G.directed.induce S := by rfl

@[simp, grind =] theorem induce_bidirected (G : DirectedMixedGraph V) (S : Set V) :
    (G.induce S).bidirected = G.bidirected.induce S := by rfl

@[gcongr] theorem induce_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) (S : Set V) :
    G₁.induce S ≤ G₂.induce S :=
  ⟨fun _ _ hadj ↦ Digraph.induce_adj.mpr (h.1 (Digraph.induce_adj.mp hadj)),
    fun _ _ hadj ↦ SimpleGraph.induce_adj.mpr (h.2 (SimpleGraph.induce_adj.mp hadj))⟩

/-- Surgical outgoing-directed-arc deletion $G_{\underline{S}} = (V, D_{\underline{S}}, B)$. -/
def deleteOutEdges (G : DirectedMixedGraph V) (S : Set V) : DirectedMixedGraph V :=
  ⟨G.directed.deleteOutEdges S, G.bidirected⟩

lemma deleteOutEdges_def (G : DirectedMixedGraph V) (S : Set V) :
    G.deleteOutEdges S = ⟨G.directed.deleteOutEdges S, G.bidirected⟩ := by rfl

@[simp, grind =] theorem deleteOutEdges_directed (G : DirectedMixedGraph V) (S : Set V) :
    (G.deleteOutEdges S).directed = G.directed.deleteOutEdges S := by rfl

@[simp, grind =] theorem deleteOutEdges_bidirected (G : DirectedMixedGraph V) (S : Set V) :
    (G.deleteOutEdges S).bidirected = G.bidirected := by rfl

theorem deleteOutEdges_le (G : DirectedMixedGraph V) (S : Set V) : G.deleteOutEdges S ≤ G :=
  ⟨G.directed.deleteOutEdges_le S, le_rfl⟩

@[simp] theorem deleteOutEdges_empty (G : DirectedMixedGraph V) : G.deleteOutEdges ∅ = G := by
  ext <;> simp [Digraph.deleteOutEdges_empty]

@[simp] theorem deleteOutEdges_pureDirected (D : Digraph V) (S : Set V) :
    (pureDirected D).deleteOutEdges S = pureDirected (D.deleteOutEdges S) := by rfl

/-- The directed-arc converse $G^{\mathrm{op}} = (V, D^{\mathrm{op}}, B)$ of `G`. -/
def reverse (G : DirectedMixedGraph V) : DirectedMixedGraph V := ⟨G.directed.reverse, G.bidirected⟩

lemma reverse_def (G : DirectedMixedGraph V) :
    G.reverse = ⟨G.directed.reverse, G.bidirected⟩ := by rfl

@[simp, grind =] theorem reverse_directed (G : DirectedMixedGraph V) :
    G.reverse.directed = G.directed.reverse := by rfl

@[simp, grind =] theorem reverse_bidirected (G : DirectedMixedGraph V) :
    G.reverse.bidirected = G.bidirected := by rfl

@[simp, grind =] theorem reverse_reverse (G : DirectedMixedGraph V) :
    G.reverse.reverse = G := by rfl

@[simp, grind =] theorem reverse_bot : (⊥ : DirectedMixedGraph V).reverse = ⊥ := by rfl

@[gcongr, mono] theorem reverse_mono : Monotone (reverse (V := V)) :=
  fun _ _ h ↦ ⟨Digraph.reverse_mono h.1, h.2⟩

@[simp] theorem reverse_le_reverse_iff {G₁ G₂ : DirectedMixedGraph V} :
    G₁.reverse ≤ G₂.reverse ↔ G₁ ≤ G₂ :=
  ⟨fun h ↦ ⟨Digraph.reverse_le_reverse_iff.mp h.1, h.2⟩, fun h ↦ reverse_mono h⟩

@[simp, grind =] theorem reverse_induce (G : DirectedMixedGraph V) (S : Set V) :
    (G.induce S).reverse = G.reverse.induce S := by ext <;> simp

@[simp] theorem reverse_pureDirected (D : Digraph V) :
    (pureDirected D).reverse = pureDirected D.reverse := by rfl

/-- Directed-arc reversal as an involutive order automorphism of `DirectedMixedGraph V`. -/
def reverseOrderIso (V : Type*) : DirectedMixedGraph V ≃o DirectedMixedGraph V where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  map_rel_iff' := reverse_le_reverse_iff

@[simp] theorem reverseOrderIso_apply (G : DirectedMixedGraph V) :
    reverseOrderIso V G = G.reverse := by rfl

@[simp] theorem reverseOrderIso_symm_apply (G : DirectedMixedGraph V) :
    (reverseOrderIso V).symm G = G.reverse := by rfl

/-- Positive-length directed reachability in `G.reverse` reverses endpoints in `G`. -/
theorem transGen_reverse_directed_iff {G : DirectedMixedGraph V} {x y : V} :
    TransGen G.reverse.directed.Adj x y ↔ TransGen G.directed.Adj y x :=
  Digraph.transGen_reverse_iff

/-- Reflexive-transitive directed reachability in `G.reverse` reverses endpoints in `G`. -/
theorem reflTransGen_reverse_directed_iff {G : DirectedMixedGraph V} {x y : V} :
    ReflTransGen G.reverse.directed.Adj x y ↔ ReflTransGen G.directed.Adj y x :=
  Digraph.reflTransGen_reverse_iff

end ConverseAndSubgraphs

section Acyclicity
variable {V : Type*}

/-- `G` is an acyclic directed mixed graph (ADMG) if `G.directed` is acyclic. -/
def IsADMG (G : DirectedMixedGraph V) : Prop := G.directed.IsAcyclic

lemma isADMG_def (G : DirectedMixedGraph V) : G.IsADMG = G.directed.IsAcyclic := by rfl

@[grind =] theorem isADMG_iff {G : DirectedMixedGraph V} :
    G.IsADMG ↔ G.directed.IsAcyclic := by rfl

/-- `G` is an ADMG iff no vertex reaches itself in one or more directed steps. -/
theorem isADMG_iff_forall_not_transGen {G : DirectedMixedGraph V} :
    G.IsADMG ↔ ∀ v : V, ¬ TransGen G.directed.Adj v v := Digraph.isAcyclic_iff

/-- `G` is a directed acyclic graph (DAG) if `G.IsADMG` and `G.bidirected = ⊥`. -/
def IsDAG (G : DirectedMixedGraph V) : Prop := G.IsADMG ∧ G.bidirected = ⊥

lemma isDAG_def (G : DirectedMixedGraph V) : G.IsDAG = (G.IsADMG ∧ G.bidirected = ⊥) := by rfl

@[grind =] theorem isDAG_iff {G : DirectedMixedGraph V} :
    G.IsDAG ↔ G.IsADMG ∧ G.bidirected = ⊥ := by rfl

theorem IsDAG.isADMG {G : DirectedMixedGraph V} (h : G.IsDAG) : G.IsADMG := h.1

theorem IsDAG.bidirected_eq_bot {G : DirectedMixedGraph V} (h : G.IsDAG) : G.bidirected = ⊥ := h.2

@[simp] theorem isADMG_pureDirected_iff {D : Digraph V} :
    (pureDirected D).IsADMG ↔ D.IsAcyclic := by rfl

@[simp] theorem isDAG_pureDirected_iff {D : Digraph V} :
    (pureDirected D).IsDAG ↔ D.IsAcyclic := by simp [isDAG_iff]

@[simp] theorem isADMG_pureBidirected (B : SimpleGraph V) : (pureBidirected B).IsADMG :=
  Digraph.isAcyclic_bot

@[simp] theorem isDAG_pureBidirected_iff {B : SimpleGraph V} :
    (pureBidirected B).IsDAG ↔ B = ⊥ := by simp [isDAG_iff]

@[simp] theorem isADMG_bot : (⊥ : DirectedMixedGraph V).IsADMG := Digraph.isAcyclic_bot

@[simp] theorem isDAG_bot : (⊥ : DirectedMixedGraph V).IsDAG := ⟨isADMG_bot, by rfl⟩

/-- Downward closure of `IsADMG` under spanning mixed subgraph inclusion. -/
theorem IsADMG.anti {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) (hG₂ : G₂.IsADMG) :
    G₁.IsADMG := Digraph.IsAcyclic.anti hle.1 hG₂

/-- Downward closure of `IsDAG` under spanning mixed subgraph inclusion. -/
theorem IsDAG.anti {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) (hG₂ : G₂.IsDAG) : G₁.IsDAG :=
  ⟨hG₂.1.anti hle, le_bot_iff.mp (hG₂.2 ▸ hle.2)⟩

theorem IsADMG.deleteOutEdges {G : DirectedMixedGraph V} (hG : G.IsADMG) (S : Set V) :
    (G.deleteOutEdges S).IsADMG := hG.anti (G.deleteOutEdges_le S)

theorem IsADMG.isDAG_pureDirected {G : DirectedMixedGraph V} (hG : G.IsADMG) :
    (pureDirected G.directed).IsDAG := ⟨hG, by rfl⟩

theorem IsADMG.induce {G : DirectedMixedGraph V} (hG : G.IsADMG) (S : Set V) :
    (G.induce S).IsADMG := Digraph.IsAcyclic.induce hG S

theorem IsDAG.induce {G : DirectedMixedGraph V} (hG : G.IsDAG) (S : Set V) :
    (G.induce S).IsDAG := ⟨hG.1.induce S, by simp [hG.2]⟩

@[simp] theorem isADMG_reverse_iff {G : DirectedMixedGraph V} : G.reverse.IsADMG ↔ G.IsADMG :=
  Digraph.isAcyclic_reverse_iff

theorem IsADMG.reverse {G : DirectedMixedGraph V} (hG : G.IsADMG) : G.reverse.IsADMG :=
  isADMG_reverse_iff.mpr hG

@[simp] theorem isDAG_reverse_iff {G : DirectedMixedGraph V} : G.reverse.IsDAG ↔ G.IsDAG := by
  simp [isDAG_iff]

theorem IsDAG.reverse {G : DirectedMixedGraph V} (hG : G.IsDAG) : G.reverse.IsDAG :=
  isDAG_reverse_iff.mpr hG

end Acyclicity

section Familial
variable {V : Type*}

/-- The parent set $\mathrm{pa}_G(v) = \{u \in V : u \to_D v\}$. -/
def parents (G : DirectedMixedGraph V) (v : V) : Set V := {u | G.directed.Adj u v}

lemma parents_def (G : DirectedMixedGraph V) (v : V) :
    G.parents v = {u | G.directed.Adj u v} := by rfl

@[simp, grind =] theorem mem_parents_iff {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.parents v ↔ G.directed.Adj u v := by rfl

theorem parents_eq_inNeighborSet (G : DirectedMixedGraph V) (v : V) :
    G.parents v = G.directed.inNeighborSet v := by rfl

/-- The child set $\mathrm{ch}_G(v) = \{w \in V : v \to_D w\}$. -/
def children (G : DirectedMixedGraph V) (v : V) : Set V := {w | G.directed.Adj v w}

lemma children_def (G : DirectedMixedGraph V) (v : V) :
    G.children v = {w | G.directed.Adj v w} := by rfl

@[simp, grind =] theorem mem_children_iff {G : DirectedMixedGraph V} {v w : V} :
    w ∈ G.children v ↔ G.directed.Adj v w := by rfl

theorem children_eq_outNeighborSet (G : DirectedMixedGraph V) (v : V) :
    G.children v = G.directed.outNeighborSet v := by rfl

/-- The strict ancestor set $\mathrm{an}_G(v) = \{u \in V : u \to_D^+ v\}$. -/
def strictAncestors (G : DirectedMixedGraph V) (v : V) : Set V :=
  {u | TransGen G.directed.Adj u v}

lemma strictAncestors_def (G : DirectedMixedGraph V) (v : V) :
    G.strictAncestors v = {u | TransGen G.directed.Adj u v} := by rfl

@[simp, grind =] theorem mem_strictAncestors_iff {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.strictAncestors v ↔ TransGen G.directed.Adj u v := by rfl

/-- The strict descendant set $\mathrm{de}_G(v) = \{w \in V : v \to_D^+ w\}$. -/
def strictDescendants (G : DirectedMixedGraph V) (v : V) : Set V :=
  {w | TransGen G.directed.Adj v w}

lemma strictDescendants_def (G : DirectedMixedGraph V) (v : V) :
    G.strictDescendants v = {w | TransGen G.directed.Adj v w} := by rfl

@[simp, grind =] theorem mem_strictDescendants_iff {G : DirectedMixedGraph V} {v w : V} :
    w ∈ G.strictDescendants v ↔ TransGen G.directed.Adj v w := by rfl

/-- The reflexive ancestor set $\overline{\mathrm{an}}_G(v) = \mathrm{an}_G(v) \cup \{v\}$. -/
def ancestors (G : DirectedMixedGraph V) (v : V) : Set V := G.strictAncestors v ∪ {v}

lemma ancestors_def (G : DirectedMixedGraph V) (v : V) :
    G.ancestors v = G.strictAncestors v ∪ {v} := by rfl

@[simp, grind =] theorem mem_ancestors_iff {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.ancestors v ↔ u ∈ G.strictAncestors v ∨ u = v := by
  rw [ancestors_def, Set.mem_union, Set.mem_singleton_iff]

/-- The reflexive descendant set $\overline{\mathrm{de}}_G(v) = \mathrm{de}_G(v) \cup \{v\}$. -/
def descendants (G : DirectedMixedGraph V) (v : V) : Set V := G.strictDescendants v ∪ {v}

lemma descendants_def (G : DirectedMixedGraph V) (v : V) :
    G.descendants v = G.strictDescendants v ∪ {v} := by rfl

@[simp, grind =] theorem mem_descendants_iff {G : DirectedMixedGraph V} {v w : V} :
    w ∈ G.descendants v ↔ w ∈ G.strictDescendants v ∨ w = v := by
  rw [descendants_def, Set.mem_union, Set.mem_singleton_iff]

/-- The parent set $\mathrm{pa}_G(S) = \bigcup_{v \in S} \mathrm{pa}_G(v)$. -/
def parentSet (G : DirectedMixedGraph V) (S : Set V) : Set V := ⋃ v ∈ S, G.parents v

lemma parentSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.parentSet S = ⋃ v ∈ S, G.parents v := by rfl

@[simp, grind =] theorem mem_parentSet_iff {G : DirectedMixedGraph V} {S : Set V} {u : V} :
    u ∈ G.parentSet S ↔ ∃ v ∈ S, G.directed.Adj u v := by simp [parentSet]

/-- The child set $\mathrm{ch}_G(S) = \bigcup_{v \in S} \mathrm{ch}_G(v)$. -/
def childSet (G : DirectedMixedGraph V) (S : Set V) : Set V := ⋃ v ∈ S, G.children v

lemma childSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.childSet S = ⋃ v ∈ S, G.children v := by rfl

@[simp, grind =] theorem mem_childSet_iff {G : DirectedMixedGraph V} {S : Set V} {w : V} :
    w ∈ G.childSet S ↔ ∃ v ∈ S, G.directed.Adj v w := by simp [childSet]

/-- The strict ancestor set $\mathrm{an}_G(S) = \bigcup_{v \in S} \mathrm{an}_G(v)$. -/
def strictAncestorSet (G : DirectedMixedGraph V) (S : Set V) : Set V :=
  ⋃ v ∈ S, G.strictAncestors v

lemma strictAncestorSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.strictAncestorSet S = ⋃ v ∈ S, G.strictAncestors v := by rfl

@[simp, grind =] theorem mem_strictAncestorSet_iff {G : DirectedMixedGraph V} {S : Set V}
    {u : V} : u ∈ G.strictAncestorSet S ↔ ∃ v ∈ S, TransGen G.directed.Adj u v := by
  simp [strictAncestorSet]

/-- The strict descendant set $\mathrm{de}_G(S) = \bigcup_{v \in S} \mathrm{de}_G(v)$. -/
def strictDescendantSet (G : DirectedMixedGraph V) (S : Set V) : Set V :=
  ⋃ v ∈ S, G.strictDescendants v

lemma strictDescendantSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.strictDescendantSet S = ⋃ v ∈ S, G.strictDescendants v := by rfl

@[simp, grind =] theorem mem_strictDescendantSet_iff {G : DirectedMixedGraph V} {S : Set V}
    {w : V} : w ∈ G.strictDescendantSet S ↔ ∃ v ∈ S, TransGen G.directed.Adj v w := by
  simp [strictDescendantSet]

/-- The reflexive ancestor closure $\overline{\mathrm{an}}_G(S) = \mathrm{an}_G(S) \cup S$. -/
def ancestorSet (G : DirectedMixedGraph V) (S : Set V) : Set V := G.strictAncestorSet S ∪ S

lemma ancestorSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.ancestorSet S = G.strictAncestorSet S ∪ S := by rfl

@[simp, grind =] theorem mem_ancestorSet_iff {G : DirectedMixedGraph V} {S : Set V} {u : V} :
    u ∈ G.ancestorSet S ↔ u ∈ G.strictAncestorSet S ∨ u ∈ S := by rfl

/-- The reflexive descendant closure $\overline{\mathrm{de}}_G(S) = \mathrm{de}_G(S) \cup S$. -/
def descendantSet (G : DirectedMixedGraph V) (S : Set V) : Set V := G.strictDescendantSet S ∪ S

lemma descendantSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.descendantSet S = G.strictDescendantSet S ∪ S := by rfl

@[simp, grind =] theorem mem_descendantSet_iff {G : DirectedMixedGraph V} {S : Set V} {w : V} :
    w ∈ G.descendantSet S ↔ w ∈ G.strictDescendantSet S ∨ w ∈ S := by rfl

/-- A vertex subset `S` is ancestral in `G` if `G.directed.Adj u v` and `v ∈ S` imply `u ∈ S`. -/
def IsAncestralSet (G : DirectedMixedGraph V) (S : Set V) : Prop := G.directed.IsAncestralSet S

lemma isAncestralSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.IsAncestralSet S = G.directed.IsAncestralSet S := by rfl

@[grind =] theorem isAncestralSet_iff {G : DirectedMixedGraph V} {S : Set V} :
    G.IsAncestralSet S ↔ ∀ ⦃u v : V⦄, G.directed.Adj u v → v ∈ S → u ∈ S :=
  Digraph.isAncestralSet_iff

@[simp] theorem parentSet_empty (G : DirectedMixedGraph V) : G.parentSet ∅ = ∅ := by
  simp [parentSet]

@[simp] theorem childSet_empty (G : DirectedMixedGraph V) : G.childSet ∅ = ∅ := by simp [childSet]

@[simp] theorem strictAncestorSet_empty (G : DirectedMixedGraph V) :
    G.strictAncestorSet ∅ = ∅ := by simp [strictAncestorSet]

@[simp] theorem strictDescendantSet_empty (G : DirectedMixedGraph V) :
    G.strictDescendantSet ∅ = ∅ := by simp [strictDescendantSet]

@[simp] theorem ancestorSet_empty (G : DirectedMixedGraph V) : G.ancestorSet ∅ = ∅ := by
  simp [ancestorSet]

@[simp] theorem descendantSet_empty (G : DirectedMixedGraph V) : G.descendantSet ∅ = ∅ := by
  simp [descendantSet]

@[simp] theorem parentSet_singleton (G : DirectedMixedGraph V) (v : V) :
    G.parentSet {v} = G.parents v := by simp [parentSet]

@[simp] theorem childSet_singleton (G : DirectedMixedGraph V) (v : V) :
    G.childSet {v} = G.children v := by simp [childSet]

@[simp] theorem strictAncestorSet_singleton (G : DirectedMixedGraph V) (v : V) :
    G.strictAncestorSet {v} = G.strictAncestors v := by simp [strictAncestorSet]

@[simp] theorem strictDescendantSet_singleton (G : DirectedMixedGraph V) (v : V) :
    G.strictDescendantSet {v} = G.strictDescendants v := by simp [strictDescendantSet]

@[simp] theorem ancestorSet_singleton (G : DirectedMixedGraph V) (v : V) :
    G.ancestorSet {v} = G.ancestors v := by simp [ancestorSet, ancestors]

@[simp] theorem descendantSet_singleton (G : DirectedMixedGraph V) (v : V) :
    G.descendantSet {v} = G.descendants v := by simp [descendantSet, descendants]

/-- Reflexive-transitive reachability characterization of `G.ancestors v`. -/
theorem mem_ancestors_iff_reflTransGen {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.ancestors v ↔ ReflTransGen G.directed.Adj u v := by
  rw [mem_ancestors_iff, mem_strictAncestors_iff, reflTransGen_iff_eq_or_transGen, eq_comm,
    or_comm]

/-- Reflexive-transitive reachability characterization of `G.descendants v`. -/
theorem mem_descendants_iff_reflTransGen {G : DirectedMixedGraph V} {v w : V} :
    w ∈ G.descendants v ↔ ReflTransGen G.directed.Adj v w := by
  rw [mem_descendants_iff, mem_strictDescendants_iff, reflTransGen_iff_eq_or_transGen, or_comm]

/-- Reflexive-transitive hull characterization of `G.ancestorSet S`. -/
theorem mem_ancestorSet_iff_reflTransGen {G : DirectedMixedGraph V} {S : Set V} {u : V} :
    u ∈ G.ancestorSet S ↔ ∃ v ∈ S, ReflTransGen G.directed.Adj u v := by
  rw [mem_ancestorSet_iff, mem_strictAncestorSet_iff]
  refine ⟨?_, fun ⟨v, hv, huv⟩ ↦ ?_⟩
  · rintro (⟨v, hv, huv⟩ | hu); exacts [⟨v, hv, huv.to_reflTransGen⟩, ⟨u, hu, .refl⟩]
  · rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | huv'
    exacts [.inr hv, .inl ⟨v, hv, huv'⟩]

/-- Reflexive-transitive hull characterization of `G.descendantSet S`. -/
theorem mem_descendantSet_iff_reflTransGen {G : DirectedMixedGraph V} {S : Set V} {w : V} :
    w ∈ G.descendantSet S ↔ ∃ v ∈ S, ReflTransGen G.directed.Adj v w := by
  rw [mem_descendantSet_iff, mem_strictDescendantSet_iff]
  refine ⟨?_, fun ⟨v, hv, hvw⟩ ↦ ?_⟩
  · rintro (⟨v, hv, hvw⟩ | hw); exacts [⟨v, hv, hvw.to_reflTransGen⟩, ⟨w, hw, .refl⟩]
  · rcases reflTransGen_iff_eq_or_transGen.mp hvw with rfl | hvw'
    exacts [.inr hv, .inl ⟨v, hv, hvw'⟩]

/-- `G.ancestorSet S` coincides with `G.directed.ancestorSet S`. -/
theorem ancestorSet_eq_digraph_ancestorSet (G : DirectedMixedGraph V) (S : Set V) :
    G.ancestorSet S = G.directed.ancestorSet S := by
  ext u; rw [mem_ancestorSet_iff_reflTransGen, Digraph.mem_ancestorSet_iff]

/-- `G.descendantSet S` coincides with `G.directed.descendantSet S`. -/
theorem descendantSet_eq_digraph_descendantSet (G : DirectedMixedGraph V) (S : Set V) :
    G.descendantSet S = G.directed.descendantSet S := by
  ext w; rw [mem_descendantSet_iff_reflTransGen, Digraph.mem_descendantSet_iff]

/-- Deleting outgoing arcs from `X` preserves `ancestorSet Z` when `Z` avoids `descendantSet X`. -/
theorem ancestorSet_deleteOutEdges_eq {G : DirectedMixedGraph V} {X Z : Set V}
    (hdisj : Disjoint Z (G.descendantSet X)) :
    (G.deleteOutEdges X).ancestorSet Z = G.ancestorSet Z := by
  rw [ancestorSet_eq_digraph_ancestorSet, ancestorSet_eq_digraph_ancestorSet,
    deleteOutEdges_directed]
  exact Digraph.ancestorSet_deleteOutEdges_eq
    (by rwa [descendantSet_eq_digraph_descendantSet] at hdisj)

theorem mem_ancestors_self (G : DirectedMixedGraph V) (v : V) : v ∈ G.ancestors v := by simp

theorem mem_descendants_self (G : DirectedMixedGraph V) (v : V) : v ∈ G.descendants v := by simp

theorem subset_ancestorSet (G : DirectedMixedGraph V) (S : Set V) : S ⊆ G.ancestorSet S :=
  Set.subset_union_right

theorem subset_descendantSet (G : DirectedMixedGraph V) (S : Set V) : S ⊆ G.descendantSet S :=
  Set.subset_union_right

@[simp] theorem ancestorSet_idem (G : DirectedMixedGraph V) (S : Set V) :
    G.ancestorSet (G.ancestorSet S) = G.ancestorSet S := by
  rw [ancestorSet_eq_digraph_ancestorSet, ancestorSet_eq_digraph_ancestorSet,
    Digraph.ancestorSet_idem]

@[simp] theorem descendantSet_idem (G : DirectedMixedGraph V) (S : Set V) :
    G.descendantSet (G.descendantSet S) = G.descendantSet S := by
  rw [descendantSet_eq_digraph_descendantSet, descendantSet_eq_digraph_descendantSet,
    Digraph.descendantSet_idem]

theorem parents_subset_strictAncestors (G : DirectedMixedGraph V) (v : V) :
    G.parents v ⊆ G.strictAncestors v := fun _ h ↦ .single h

theorem children_subset_strictDescendants (G : DirectedMixedGraph V) (v : V) :
    G.children v ⊆ G.strictDescendants v := fun _ h ↦ .single h

theorem parentSet_subset_strictAncestorSet (G : DirectedMixedGraph V) (S : Set V) :
    G.parentSet S ⊆ G.strictAncestorSet S :=
  fun _ hu ↦ let ⟨v, hv, huv⟩ := mem_parentSet_iff.mp hu
    mem_strictAncestorSet_iff.mpr ⟨v, hv, .single huv⟩

theorem strictAncestorSet_subset_ancestorSet (G : DirectedMixedGraph V) (S : Set V) :
    G.strictAncestorSet S ⊆ G.ancestorSet S := Set.subset_union_left

theorem childSet_subset_strictDescendantSet (G : DirectedMixedGraph V) (S : Set V) :
    G.childSet S ⊆ G.strictDescendantSet S :=
  fun _ hw ↦ let ⟨v, hv, hvw⟩ := mem_childSet_iff.mp hw
    mem_strictDescendantSet_iff.mpr ⟨v, hv, .single hvw⟩

theorem strictDescendantSet_subset_descendantSet (G : DirectedMixedGraph V) (S : Set V) :
    G.strictDescendantSet S ⊆ G.descendantSet S := Set.subset_union_left

theorem isAncestralSet_iff_ancestorSet_eq {G : DirectedMixedGraph V} {S : Set V} :
    G.IsAncestralSet S ↔ G.ancestorSet S = S := by
  rw [isAncestralSet_def, Digraph.isAncestralSet_iff_ancestorSet_eq,
    ancestorSet_eq_digraph_ancestorSet]

theorem isAncestralSet_iff_parentSet_subset {G : DirectedMixedGraph V} {S : Set V} :
    G.IsAncestralSet S ↔ G.parentSet S ⊆ S := by
  rw [isAncestralSet_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u v huv hv ↦ h (mem_parentSet_iff.mpr ⟨v, hv, huv⟩)⟩
  obtain ⟨v, hv, huv⟩ := mem_parentSet_iff.mp hu; exact h huv hv

theorem isAncestralSet_ancestorSet (G : DirectedMixedGraph V) (S : Set V) :
    G.IsAncestralSet (G.ancestorSet S) := by
  rw [ancestorSet_eq_digraph_ancestorSet]; exact G.directed.isAncestralSet_ancestorSet S

@[simp] theorem isAncestralSet_empty (G : DirectedMixedGraph V) : G.IsAncestralSet ∅ :=
  G.directed.isAncestralSet_empty

@[simp] theorem isAncestralSet_univ (G : DirectedMixedGraph V) : G.IsAncestralSet Set.univ :=
  G.directed.isAncestralSet_univ

theorem IsAncestralSet.union {G : DirectedMixedGraph V} {A B : Set V}
    (hA : G.IsAncestralSet A) (hB : G.IsAncestralSet B) : G.IsAncestralSet (A ∪ B) :=
  Digraph.IsAncestralSet.union hA hB

theorem IsAncestralSet.inter {G : DirectedMixedGraph V} {A B : Set V}
    (hA : G.IsAncestralSet A) (hB : G.IsAncestralSet B) : G.IsAncestralSet (A ∩ B) :=
  Digraph.IsAncestralSet.inter hA hB

@[simp] theorem parentSet_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.parentSet (S ∪ T) = G.parentSet S ∪ G.parentSet T := by ext; simp [or_and_right, exists_or]

@[simp] theorem childSet_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.childSet (S ∪ T) = G.childSet S ∪ G.childSet T := by ext; simp [or_and_right, exists_or]

@[simp] theorem strictAncestorSet_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.strictAncestorSet (S ∪ T) = G.strictAncestorSet S ∪ G.strictAncestorSet T := by
  ext; simp [or_and_right, exists_or]

@[simp] theorem strictDescendantSet_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.strictDescendantSet (S ∪ T) = G.strictDescendantSet S ∪ G.strictDescendantSet T := by
  ext; simp [or_and_right, exists_or]

@[simp] theorem ancestorSet_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.ancestorSet (S ∪ T) = G.ancestorSet S ∪ G.ancestorSet T := by
  simp only [ancestorSet_eq_digraph_ancestorSet, Digraph.ancestorSet_union]

@[simp] theorem descendantSet_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.descendantSet (S ∪ T) = G.descendantSet S ∪ G.descendantSet T := by
  simp only [descendantSet_eq_digraph_descendantSet, Digraph.descendantSet_union]

theorem parentSet_iUnion {ι : Sort*} (G : DirectedMixedGraph V) (S : ι → Set V) :
    G.parentSet (⋃ i, S i) = ⋃ i, G.parentSet (S i) := by
  ext u; simp only [mem_parentSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨v, ⟨i, hv⟩, huv⟩ ↦ ⟨i, v, hv, huv⟩, fun ⟨i, v, hv, huv⟩ ↦ ⟨v, ⟨i, hv⟩, huv⟩⟩

theorem childSet_iUnion {ι : Sort*} (G : DirectedMixedGraph V) (S : ι → Set V) :
    G.childSet (⋃ i, S i) = ⋃ i, G.childSet (S i) := by
  ext w; simp only [mem_childSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨v, ⟨i, hv⟩, hvw⟩ ↦ ⟨i, v, hv, hvw⟩, fun ⟨i, v, hv, hvw⟩ ↦ ⟨v, ⟨i, hv⟩, hvw⟩⟩

theorem strictAncestorSet_iUnion {ι : Sort*} (G : DirectedMixedGraph V) (S : ι → Set V) :
    G.strictAncestorSet (⋃ i, S i) = ⋃ i, G.strictAncestorSet (S i) := by
  ext u; simp only [mem_strictAncestorSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨v, ⟨i, hv⟩, huv⟩ ↦ ⟨i, v, hv, huv⟩, fun ⟨i, v, hv, huv⟩ ↦ ⟨v, ⟨i, hv⟩, huv⟩⟩

theorem strictDescendantSet_iUnion {ι : Sort*} (G : DirectedMixedGraph V) (S : ι → Set V) :
    G.strictDescendantSet (⋃ i, S i) = ⋃ i, G.strictDescendantSet (S i) := by
  ext w; simp only [mem_strictDescendantSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨v, ⟨i, hv⟩, hvw⟩ ↦ ⟨i, v, hv, hvw⟩, fun ⟨i, v, hv, hvw⟩ ↦ ⟨v, ⟨i, hv⟩, hvw⟩⟩

theorem ancestorSet_iUnion {ι : Sort*} (G : DirectedMixedGraph V) (S : ι → Set V) :
    G.ancestorSet (⋃ i, S i) = ⋃ i, G.ancestorSet (S i) := by
  ext u; simp only [mem_ancestorSet_iff, strictAncestorSet_iUnion, Set.mem_iUnion, exists_or]

theorem descendantSet_iUnion {ι : Sort*} (G : DirectedMixedGraph V) (S : ι → Set V) :
    G.descendantSet (⋃ i, S i) = ⋃ i, G.descendantSet (S i) := by
  ext w; simp only [mem_descendantSet_iff, strictDescendantSet_iUnion, Set.mem_iUnion, exists_or]

@[gcongr] theorem parentSet_mono (G : DirectedMixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.parentSet S ⊆ G.parentSet T :=
  fun _ hu ↦ let ⟨v, hv, huv⟩ := mem_parentSet_iff.mp hu; mem_parentSet_iff.mpr ⟨v, h hv, huv⟩

@[gcongr] theorem childSet_mono (G : DirectedMixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.childSet S ⊆ G.childSet T :=
  fun _ hw ↦ let ⟨v, hv, hvw⟩ := mem_childSet_iff.mp hw; mem_childSet_iff.mpr ⟨v, h hv, hvw⟩

@[gcongr] theorem strictAncestorSet_mono (G : DirectedMixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.strictAncestorSet S ⊆ G.strictAncestorSet T :=
  fun _ hu ↦ let ⟨v, hv, huv⟩ := mem_strictAncestorSet_iff.mp hu
    mem_strictAncestorSet_iff.mpr ⟨v, h hv, huv⟩

@[gcongr] theorem strictDescendantSet_mono (G : DirectedMixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.strictDescendantSet S ⊆ G.strictDescendantSet T :=
  fun _ hw ↦ let ⟨v, hv, hvw⟩ := mem_strictDescendantSet_iff.mp hw
    mem_strictDescendantSet_iff.mpr ⟨v, h hv, hvw⟩

@[gcongr] theorem ancestorSet_mono (G : DirectedMixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.ancestorSet S ⊆ G.ancestorSet T := Set.union_subset_union (G.strictAncestorSet_mono h) h

@[gcongr] theorem descendantSet_mono (G : DirectedMixedGraph V) {S T : Set V} (h : S ⊆ T) :
    G.descendantSet S ⊆ G.descendantSet T :=
  Set.union_subset_union (G.strictDescendantSet_mono h) h

@[gcongr] theorem parents_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) (v : V) :
    G₁.parents v ⊆ G₂.parents v := fun _ hu ↦ h.1 hu

@[gcongr] theorem children_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) (v : V) :
    G₁.children v ⊆ G₂.children v := fun _ hw ↦ h.1 hw

@[gcongr] theorem strictAncestors_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) (v : V) :
    G₁.strictAncestors v ⊆ G₂.strictAncestors v := fun u hu ↦ TransGen.mono h.1 u v hu

@[gcongr] theorem strictDescendants_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) (v : V) :
    G₁.strictDescendants v ⊆ G₂.strictDescendants v := fun w hw ↦ TransGen.mono h.1 v w hw

@[gcongr] theorem ancestors_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) (v : V) :
    G₁.ancestors v ⊆ G₂.ancestors v := Set.union_subset_union_left _ (strictAncestors_mono h v)

@[gcongr] theorem descendants_mono {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂) (v : V) :
    G₁.descendants v ⊆ G₂.descendants v :=
  Set.union_subset_union_left _ (strictDescendants_mono h v)

@[gcongr] theorem ancestorSet_mono_graph {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂)
    (S : Set V) : G₁.ancestorSet S ⊆ G₂.ancestorSet S :=
  Set.union_subset_union_left _ (Set.iUnion₂_mono fun v _ ↦ strictAncestors_mono h v)

@[gcongr] theorem descendantSet_mono_graph {G₁ G₂ : DirectedMixedGraph V} (h : G₁ ≤ G₂)
    (S : Set V) : G₁.descendantSet S ⊆ G₂.descendantSet S :=
  Set.union_subset_union_left _ (Set.iUnion₂_mono fun v _ ↦ strictDescendants_mono h v)

@[simp] theorem parents_reverse (G : DirectedMixedGraph V) (v : V) :
    G.reverse.parents v = G.children v := by rfl

@[simp] theorem children_reverse (G : DirectedMixedGraph V) (v : V) :
    G.reverse.children v = G.parents v := by rfl

@[simp] theorem strictAncestors_reverse (G : DirectedMixedGraph V) (v : V) :
    G.reverse.strictAncestors v = G.strictDescendants v := by
  ext; exact Digraph.transGen_reverse_iff

@[simp] theorem strictDescendants_reverse (G : DirectedMixedGraph V) (v : V) :
    G.reverse.strictDescendants v = G.strictAncestors v := by
  ext; exact Digraph.transGen_reverse_iff

@[simp] theorem ancestors_reverse (G : DirectedMixedGraph V) (v : V) :
    G.reverse.ancestors v = G.descendants v := by simp [ancestors, descendants]

@[simp] theorem descendants_reverse (G : DirectedMixedGraph V) (v : V) :
    G.reverse.descendants v = G.ancestors v := by simp [ancestors, descendants]

@[simp] theorem parentSet_reverse (G : DirectedMixedGraph V) (S : Set V) :
    G.reverse.parentSet S = G.childSet S := by rfl

@[simp] theorem childSet_reverse (G : DirectedMixedGraph V) (S : Set V) :
    G.reverse.childSet S = G.parentSet S := by rfl

@[simp] theorem strictAncestorSet_reverse (G : DirectedMixedGraph V) (S : Set V) :
    G.reverse.strictAncestorSet S = G.strictDescendantSet S := by
  simp [strictAncestorSet, strictDescendantSet]

@[simp] theorem strictDescendantSet_reverse (G : DirectedMixedGraph V) (S : Set V) :
    G.reverse.strictDescendantSet S = G.strictAncestorSet S := by
  simp [strictAncestorSet, strictDescendantSet]

@[simp] theorem ancestorSet_reverse (G : DirectedMixedGraph V) (S : Set V) :
    G.reverse.ancestorSet S = G.descendantSet S := by simp [ancestorSet, descendantSet]

@[simp] theorem descendantSet_reverse (G : DirectedMixedGraph V) (S : Set V) :
    G.reverse.descendantSet S = G.ancestorSet S := by simp [ancestorSet, descendantSet]

/-- Irreflexivity of `strictAncestors` in an ADMG: `v ∉ G.strictAncestors v`. -/
theorem IsADMG.notMem_strictAncestors_self {G : DirectedMixedGraph V} (hG : G.IsADMG) (v : V) :
    v ∉ G.strictAncestors v := hG.not_transGen_self v

/-- Irreflexivity of `strictDescendants` in an ADMG: `v ∉ G.strictDescendants v`. -/
theorem IsADMG.notMem_strictDescendants_self {G : DirectedMixedGraph V} (hG : G.IsADMG) (v : V) :
    v ∉ G.strictDescendants v := hG.not_transGen_self v

theorem IsADMG.notMem_strictAncestors_of_mem_strictAncestors {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {u v : V} (huv : u ∈ G.strictAncestors v) : v ∉ G.strictAncestors u :=
  hG.not_transGen_symm huv

theorem IsADMG.notMem_strictDescendants_of_mem_strictDescendants {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {u v : V} (huv : u ∈ G.strictDescendants v) : v ∉ G.strictDescendants u :=
  fun hvu ↦ hG.not_transGen_symm hvu huv

theorem IsADMG.notMem_parents_self {G : DirectedMixedGraph V} (hG : G.IsADMG) (v : V) :
    v ∉ G.parents v :=
  fun hv ↦ hG.notMem_strictAncestors_self v (G.parents_subset_strictAncestors v hv)

theorem IsADMG.notMem_children_self {G : DirectedMixedGraph V} (hG : G.IsADMG) (v : V) :
    v ∉ G.children v :=
  fun hv ↦ hG.notMem_strictDescendants_self v (G.children_subset_strictDescendants v hv)

theorem IsADMG.isLoopless {G : DirectedMixedGraph V} (hG : G.IsADMG) : G.directed.IsLoopless :=
  Digraph.IsAcyclic.isLoopless hG

theorem IsADMG.isOriented {G : DirectedMixedGraph V} (hG : G.IsADMG) : G.directed.IsOriented :=
  Digraph.IsAcyclic.isOriented hG

theorem IsADMG.ancestors_diff_singleton {G : DirectedMixedGraph V} (hG : G.IsADMG) (v : V) :
    G.ancestors v \ {v} = G.strictAncestors v := by
  ext u; simp only [Set.mem_sdiff, mem_ancestors_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne,
    fun h ↦ ⟨.inl h, fun heq ↦ hG.notMem_strictAncestors_self v (heq ▸ h)⟩⟩

theorem IsADMG.descendants_diff_singleton {G : DirectedMixedGraph V} (hG : G.IsADMG) (v : V) :
    G.descendants v \ {v} = G.strictDescendants v := by
  rw [← ancestors_reverse, ← strictAncestors_reverse]
  exact hG.reverse.ancestors_diff_singleton v

theorem IsADMG.strictAncestors_inter_strictDescendants {G : DirectedMixedGraph V} (hG : G.IsADMG)
    (v : V) : G.strictAncestors v ∩ G.strictDescendants v = ∅ := by
  ext x; simp only [Set.mem_inter_iff, mem_strictAncestors_iff, mem_strictDescendants_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hxv hvx ↦ hG.not_transGen_symm hxv hvx

theorem IsADMG.disjoint_strictAncestors_strictDescendants {G : DirectedMixedGraph V}
    (hG : G.IsADMG) (v : V) : Disjoint (G.strictAncestors v) (G.strictDescendants v) :=
  Set.disjoint_iff_inter_eq_empty.mpr (hG.strictAncestors_inter_strictDescendants v)

end Familial

section Districts
variable {V : Type*}

/-- Vertices `u` and `v` lie in the same district ($c$-component) of `G`, written
$u \leftrightarrow_G^* v$, if `ReflTransGen G.bidirected.Adj u v`. -/
def SameDistrict (G : DirectedMixedGraph V) (u v : V) : Prop :=
  ReflTransGen G.bidirected.Adj u v

lemma sameDistrict_def (G : DirectedMixedGraph V) (u v : V) :
    G.SameDistrict u v = ReflTransGen G.bidirected.Adj u v := by rfl

@[grind =] theorem sameDistrict_iff {G : DirectedMixedGraph V} {u v : V} :
    G.SameDistrict u v ↔ ReflTransGen G.bidirected.Adj u v := by rfl

theorem sameDistrict_iff_reachable {G : DirectedMixedGraph V} {u v : V} :
    G.SameDistrict u v ↔ G.bidirected.Reachable u v :=
  (SimpleGraph.reachable_iff_reflTransGen u v).symm

theorem SameDistrict.of_adj {G : DirectedMixedGraph V} {u v : V} (h : G.bidirected.Adj u v) :
    G.SameDistrict u v := .single h

/-- The district ($c$-component) $\mathrm{dis}_G(v) = \{u \in V : u \leftrightarrow_G^* v\}$. -/
def district (G : DirectedMixedGraph V) (v : V) : Set V := {u | G.SameDistrict u v}

lemma district_def (G : DirectedMixedGraph V) (v : V) :
    G.district v = {u | G.SameDistrict u v} := by rfl

@[simp, grind =] theorem mem_district_iff {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.district v ↔ G.SameDistrict u v := by rfl

@[refl, simp] theorem SameDistrict.refl (G : DirectedMixedGraph V) (v : V) :
    G.SameDistrict v v := ReflTransGen.refl

@[symm] theorem SameDistrict.symm {G : DirectedMixedGraph V} {u v : V} (h : G.SameDistrict u v) :
    G.SameDistrict v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih => exact ReflTransGen.head hxy.symm ih

@[trans] theorem SameDistrict.trans {G : DirectedMixedGraph V} {u v w : V}
    (huv : G.SameDistrict u v) (hvw : G.SameDistrict v w) : G.SameDistrict u w :=
  ReflTransGen.trans huv hvw

theorem sameDistrict_comm {G : DirectedMixedGraph V} {u v : V} :
    G.SameDistrict u v ↔ G.SameDistrict v u := ⟨SameDistrict.symm, SameDistrict.symm⟩

theorem equivalence_sameDistrict (G : DirectedMixedGraph V) : Equivalence G.SameDistrict :=
  ⟨SameDistrict.refl G, SameDistrict.symm, SameDistrict.trans⟩

/-- The `Setoid` on `V` whose equivalence classes are the districts of `G`. -/
def sameDistrictSetoid (G : DirectedMixedGraph V) : Setoid V where
  r := G.SameDistrict
  iseqv := G.equivalence_sameDistrict

@[simp] theorem sameDistrictSetoid_rel {G : DirectedMixedGraph V} {u v : V} :
    G.sameDistrictSetoid u v ↔ G.SameDistrict u v := by rfl

@[simp] theorem sameDistrict_reverse_iff {G : DirectedMixedGraph V} {u v : V} :
    G.reverse.SameDistrict u v ↔ G.SameDistrict u v := by rfl

@[simp] theorem district_reverse (G : DirectedMixedGraph V) (v : V) :
    G.reverse.district v = G.district v := by rfl

theorem mem_district_self (G : DirectedMixedGraph V) (v : V) : v ∈ G.district v :=
  SameDistrict.refl G v

theorem mem_district_comm {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.district v ↔ v ∈ G.district u := sameDistrict_comm

theorem district_eq_district_iff {G : DirectedMixedGraph V} {u v : V} :
    G.district u = G.district v ↔ G.SameDistrict u v := by
  refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
  · have hu : u ∈ G.district u := G.mem_district_self u
    rwa [h, mem_district_iff] at hu
  · ext w; simp only [mem_district_iff]
    exact ⟨fun hwu ↦ hwu.trans huv, fun hwv ↦ hwv.trans huv.symm⟩

/-- Any two districts of `G` are either identical or disjoint. -/
theorem district_eq_or_disjoint (G : DirectedMixedGraph V) (u v : V) :
    G.district u = G.district v ∨ Disjoint (G.district u) (G.district v) := by
  by_cases h : G.SameDistrict u v
  · exact .inl (district_eq_district_iff.mpr h)
  · exact .inr (Set.disjoint_left.mpr fun _ hwu hwv ↦
      h ((mem_district_iff.mp hwu).symm.trans (mem_district_iff.mp hwv)))

/-- The districts `{G.district v : v ∈ V}` cover `V`. -/
@[simp] theorem iUnion_district (G : DirectedMixedGraph V) :
    ⋃ v : V, G.district v = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨v, G.mem_district_self v⟩

@[gcongr] theorem SameDistrict.mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (h : G₁.SameDistrict u v) : G₂.SameDistrict u v := ReflTransGen.mono hle.2 u v h

@[gcongr] theorem district_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) (v : V) :
    G₁.district v ⊆ G₂.district v := fun _ hu ↦ hu.mono hle

theorem SameDistrict.of_induce {G : DirectedMixedGraph V} {S : Set V} {u v : S}
    (h : (G.induce S).SameDistrict u v) : G.SameDistrict u.val v.val := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hxy ih => exact ReflTransGen.tail ih hxy

/-- For `S ⊆ V` and `v : S`, the image of `(G.induce S).district v` lies in
`G.district v.1 ∩ S`. -/
theorem image_val_district_induce_subset (G : DirectedMixedGraph V) (S : Set V) (v : S) :
    Subtype.val '' ((G.induce S).district v) ⊆ G.district v.val ∩ S := by
  rintro _ ⟨u, hu, rfl⟩; exact ⟨(mem_district_iff.mp hu).of_induce, u.property⟩

theorem sameDistrict_of_bidirected_eq_bot {G : DirectedMixedGraph V} (hB : G.bidirected = ⊥)
    {u v : V} : G.SameDistrict u v ↔ u = v := by
  rw [sameDistrict_iff, hB]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ReflTransGen.refl⟩
  cases h with | refl => rfl | tail _ hadj => exact hadj.elim

theorem district_of_bidirected_eq_bot {G : DirectedMixedGraph V} (hB : G.bidirected = ⊥)
    (v : V) : G.district v = {v} := by
  ext u; rw [mem_district_iff, sameDistrict_of_bidirected_eq_bot hB, Set.mem_singleton_iff]

@[simp] theorem sameDistrict_pureDirected_iff {D : Digraph V} {u v : V} :
    (pureDirected D).SameDistrict u v ↔ u = v :=
  sameDistrict_of_bidirected_eq_bot (pureDirected_bidirected D)

@[simp] theorem district_pureDirected (D : Digraph V) (v : V) :
    (pureDirected D).district v = {v} :=
  district_of_bidirected_eq_bot (pureDirected_bidirected D) v

theorem IsDAG.sameDistrict_iff {G : DirectedMixedGraph V} (hG : G.IsDAG) {u v : V} :
    G.SameDistrict u v ↔ u = v := sameDistrict_of_bidirected_eq_bot hG.2

theorem IsDAG.district_eq_singleton {G : DirectedMixedGraph V} (hG : G.IsDAG) (v : V) :
    G.district v = {v} := district_of_bidirected_eq_bot hG.2 v

end Districts

section Witnesses

private lemma isAcyclic_of_lt_val {n : ℕ} {D : Digraph (Fin n)}
    (hstep : ∀ u v : Fin n, D.Adj u v → u < v) : D.IsAcyclic := by
  have hlt : ∀ {u v : Fin n}, TransGen D.Adj u v → u < v := by
    intro u v h; induction h with
    | single hadj => exact hstep _ _ hadj
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  exact fun v hv ↦ lt_irrefl v (hlt hv)

/-- The canonical two-vertex bow ADMG on `Fin 2` (`0 → 1` and `0 ↔ 1`). -/
def bowADMGFinTwo : DirectedMixedGraph (Fin 2) where
  directed := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem bowADMGFinTwo_directed_adj (u v : Fin 2) :
    bowADMGFinTwo.directed.Adj u v ↔ u = 0 ∧ v = 1 := by rfl

@[simp, grind =] theorem bowADMGFinTwo_bidirected_adj (u v : Fin 2) :
    bowADMGFinTwo.bidirected.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by rfl

theorem isADMG_bowADMGFinTwo : bowADMGFinTwo.IsADMG :=
  isAcyclic_of_lt_val (by rintro u v ⟨rfl, rfl⟩; decide)

theorem not_isDAG_bowADMGFinTwo : ¬ bowADMGFinTwo.IsDAG := fun h ↦ by
  have hadj : bowADMGFinTwo.bidirected.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  rw [h.bidirected_eq_bot] at hadj; exact hadj

/-- The three-vertex chain-and-bidirected-path ADMG on `Fin 3` (`0 → 1 → 2` and `0 ↔ 1 ↔ 2`). -/
def chainBidirectedADMGFinThree : DirectedMixedGraph (Fin 3) where
  directed := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩,
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))]⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem chainBidirectedADMGFinThree_directed_adj (u v : Fin 3) :
    chainBidirectedADMGFinThree.directed.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by rfl

@[simp, grind =] theorem chainBidirectedADMGFinThree_bidirected_adj (u v : Fin 3) :
    chainBidirectedADMGFinThree.bidirected.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

theorem isADMG_chainBidirectedADMGFinThree : chainBidirectedADMGFinThree.IsADMG :=
  isAcyclic_of_lt_val (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- Separation properties of `chainBidirectedADMGFinThree`. -/
theorem chainBidirectedADMGFinThree_spec :
    chainBidirectedADMGFinThree.SameDistrict 0 2 ∧
      ¬ chainBidirectedADMGFinThree.bidirected.Adj 0 2 ∧
      (0 : Fin 3) ∈
        chainBidirectedADMGFinThree.strictAncestors 2 \ chainBidirectedADMGFinThree.parents 2 ∧
      Subtype.val ''
          ((chainBidirectedADMGFinThree.induce ({0, 2} : Set (Fin 3))).district ⟨0, by simp⟩) =
        ({0} : Set (Fin 3)) := by
  have hsd : chainBidirectedADMGFinThree.SameDistrict 0 2 :=
    (SameDistrict.of_adj (Or.inl ⟨rfl, rfl⟩)).trans
      (SameDistrict.of_adj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have h01 : chainBidirectedADMGFinThree.directed.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : chainBidirectedADMGFinThree.directed.Adj 1 2 := Or.inr ⟨rfl, rfl⟩
  let S : Set (Fin 3) := {0, 2}
  have hB_bot : (chainBidirectedADMGFinThree.induce S).bidirected = ⊥ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_bidirected, SimpleGraph.induce_adj,
      chainBidirectedADMGFinThree_bidirected_adj, SimpleGraph.bot_adj, iff_false]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  refine ⟨hsd, by simp, ⟨(TransGen.single h01).tail h12, by simp⟩, ?_⟩
  rw [district_of_bidirected_eq_bot hB_bot ⟨0, by simp [S]⟩, Set.image_singleton]

/-- The purely directed three-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def directedCycleFinThree : DirectedMixedGraph (Fin 3) :=
  pureDirected ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩

@[simp, grind =] theorem directedCycleFinThree_directed_adj (u v : Fin 3) :
    directedCycleFinThree.directed.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl

@[simp, grind =] theorem directedCycleFinThree_bidirected :
    directedCycleFinThree.bidirected = ⊥ := by rfl

theorem not_isADMG_directedCycleFinThree :
    directedCycleFinThree.directed.IsOriented ∧ ¬ directedCycleFinThree.IsADMG := by
  have h01 : directedCycleFinThree.directed.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : directedCycleFinThree.directed.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h20 : directedCycleFinThree.directed.Adj 2 0 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨Digraph.isOriented_iff.mpr ?_, fun h ↦ h.notMem_strictAncestors_self 0
    (mem_strictAncestors_iff.mpr (((TransGen.single h01).tail h12).tail h20))⟩
  rintro u v huv hvu
  rw [directedCycleFinThree_directed_adj] at huv hvu
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hvu (by decide)

end Witnesses

end DirectedMixedGraph
end Statistics
