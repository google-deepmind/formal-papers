module

public import PaperLib.Statistics.Causal.MSeparation
public import Mathlib.Data.Sym.Sym2

/-!
# Ancestral Graphs, Inducing Paths, Maximal Ancestral Graphs, and Canonical DAGs

This module extends `Statistics.DirectedMixedGraph` (`PaperLib.Statistics.Causal.MSeparation`)
with the theory of ancestral graphs, maximal ancestral graphs (MAGs without undirected edges),
canonical latent-confounder DAG expansions, Spirtes–Glymour–Scheines inducing paths and
Theorem 6.1, inducing path graphs, and finite separating witnesses on arbitrary
universe-polymorphic vertex types `V : Type*`, following Spirtes–Glymour–Scheines (2000),
Richardson–Spirtes (2002), Zhang (2008), and Evans (2023). All results are proved under standard
Lean axioms.

## Main declarations

- `Statistics.DirectedMixedGraph.AreAdjacent`,
  `Statistics.DirectedMixedGraph.HasAlmostDirectedCycle`,
  `Statistics.DirectedMixedGraph.IsAncestral`, `Statistics.DirectedMixedGraph.IsOrdinary`,
  `Statistics.DirectedMixedGraph.IsAncestral.isOrdinary`,
  `Statistics.DirectedMixedGraph.IsDAG.isAncestral`
- `Statistics.DirectedMixedGraph.bidirEdgePred`, `Statistics.DirectedMixedGraph.canonicalDAG`,
  `Statistics.DirectedMixedGraph.isSource_canonicalDAG_inr`,
  `Statistics.DirectedMixedGraph.bidirected_adj_iff_exists_canonicalDAG_common_parent`,
  `Statistics.DirectedMixedGraph.isAcyclic_canonicalDAG_iff`
- `Statistics.DirectedMixedGraph.Walk.IsInducing`,
  `Statistics.DirectedMixedGraph.HasInducingPath`,
  `Statistics.DirectedMixedGraph.HasInducingPath.exists_walk_isAncestrallyUnblocked`,
  `Statistics.DirectedMixedGraph.HasInducingPath.mConnected`,
  `Statistics.DirectedMixedGraph.HasInducingPath.not_isMSeparated`,
  `Statistics.DirectedMixedGraph.HasInducingPath.not_isMSeparated_of_subset_diff`
- `Statistics.DirectedMixedGraph.inducingPathGraph`,
  `Statistics.DirectedMixedGraph.IsADMG.isAncestral_inducingPathGraph`,
  `Statistics.DirectedMixedGraph.IsMAG`, `Statistics.DirectedMixedGraph.IsDAG.isMAG`,
  `Statistics.DirectedMixedGraph.isMAG_pureDirected_iff`,
  `Statistics.DirectedMixedGraph.IsMAG.inducingPathGraph_univ_eq`
- `Statistics.DirectedMixedGraph.threeVertexMAG`,
  `Statistics.DirectedMixedGraph.almostDirectedCycleFinThree`,
  `Statistics.DirectedMixedGraph.nonMaximalAncestralFinFour`

## References

* Xudong Sun, Alex Markham, Pratik Misra, Carsten Marr, *Addressing pitfalls in implicit
  unobserved confounding synthesis using explicit block hierarchical ancestral sampling*,
  arXiv:2503.09194 (2025) (source licensed under CC BY 4.0).
-/

public section

open Relation

namespace Statistics
namespace DirectedMixedGraph

section Ancestrality
variable {V : Type*}

/-- Two vertices `u` and `v` are adjacent in `G : DirectedMixedGraph V` if they are joined by a
directed edge in either direction or by a bidirected edge. -/
def AreAdjacent (G : DirectedMixedGraph V) (u v : V) : Prop :=
  G.directed.Adj u v ∨ G.directed.Adj v u ∨ G.bidirected.Adj u v

/-- Definitional equation for `DirectedMixedGraph.AreAdjacent`. -/
lemma areAdjacent_def (G : DirectedMixedGraph V) (u v : V) :
    G.AreAdjacent u v = (G.directed.Adj u v ∨ G.directed.Adj v u ∨ G.bidirected.Adj u v) := by rfl

/-- Characterization of `G.AreAdjacent u v`. -/
@[simp, grind =] theorem areAdjacent_iff {G : DirectedMixedGraph V} {u v : V} :
    G.AreAdjacent u v ↔ G.directed.Adj u v ∨ G.directed.Adj v u ∨ G.bidirected.Adj u v := .rfl

/-- Adjacency in a directed mixed graph is symmetric. -/
theorem AreAdjacent.symm {G : DirectedMixedGraph V} {u v : V} (h : G.AreAdjacent u v) :
    G.AreAdjacent v u := by
  rcases h with h₁ | h₂ | h₃
  exacts [.inr (.inl h₁), .inl h₂, .inr (.inr h₃.symm)]

/-- Symmetry equivalence for `DirectedMixedGraph.AreAdjacent`. -/
theorem areAdjacent_comm {G : DirectedMixedGraph V} {u v : V} :
    G.AreAdjacent u v ↔ G.AreAdjacent v u :=
  ⟨AreAdjacent.symm, AreAdjacent.symm⟩

/-- Two vertices are adjacent in `G` if and only if there is a polarized mixed step between them. -/
theorem areAdjacent_iff_nonempty_step {G : DirectedMixedGraph V} {u v : V} :
    G.AreAdjacent u v ↔ Nonempty (G.Step u v) := by
  constructor
  · rintro (h | h | h)
    exacts [⟨.fwd h⟩, ⟨.bwd h⟩, ⟨.bidir h⟩]
  · rintro ⟨s⟩
    cases s with
    | fwd h => exact .inl h
    | bwd h => exact .inr (.inl h)
    | bidir h => exact .inr (.inr h)

/-- Adjacent vertices outside a conditioning set `S` are never $m$-separated by `S`. -/
theorem not_isMSeparated_of_areAdjacent {G : DirectedMixedGraph V} {A B : V} {S : Set V}
    (hadj : G.AreAdjacent A B) (hA : A ∉ S) (hB : B ∉ S) :
    ¬ G.IsMSeparated {A} {B} S := by
  obtain ⟨s⟩ := areAdjacent_iff_nonempty_step.mp hadj
  intro hsep
  exact isMSeparated_iff.mp hsep
    ⟨A, rfl, B, rfl, Walk.single s, Walk.isActive_iff.mpr ⟨hA, hB,
      Walk.isAncestrallyUnblocked_cons_nil s⟩⟩

/-- A directed mixed graph `G` has an almost-directed cycle if there exist bidirected neighbors
`u ↔ v` such that `u` is a strict directed ancestor of `v`. -/
def HasAlmostDirectedCycle (G : DirectedMixedGraph V) : Prop :=
  ∃ u v : V, G.bidirected.Adj u v ∧ u ∈ G.strictAncestors v

/-- Definitional equation for `DirectedMixedGraph.HasAlmostDirectedCycle`. -/
lemma hasAlmostDirectedCycle_def (G : DirectedMixedGraph V) :
    G.HasAlmostDirectedCycle = ∃ u v : V, G.bidirected.Adj u v ∧ u ∈ G.strictAncestors v := by rfl

/-- Characterization of `G.HasAlmostDirectedCycle`. -/
theorem hasAlmostDirectedCycle_iff {G : DirectedMixedGraph V} :
    G.HasAlmostDirectedCycle ↔ ∃ u v : V, G.bidirected.Adj u v ∧ u ∈ G.strictAncestors v := .rfl

/-- Since `G.bidirected` is loopless, `G.HasAlmostDirectedCycle` is equivalent to the existence of
bidirected neighbors `u ↔ v` with `u ∈ G.ancestors v`. -/
theorem hasAlmostDirectedCycle_iff_mem_ancestors {G : DirectedMixedGraph V} :
    G.HasAlmostDirectedCycle ↔ ∃ u v : V, G.bidirected.Adj u v ∧ u ∈ G.ancestors v := by
  refine ⟨fun ⟨u, v, hb, hs⟩ ↦ ⟨u, v, hb, mem_ancestors_iff.mpr (Or.inl hs)⟩,
    fun ⟨u, v, hb, ha⟩ ↦ ?_⟩
  rcases mem_ancestors_iff.mp ha with hs | rfl
  exacts [⟨u, v, hb, hs⟩, (hb.ne rfl).elim]

/-- A directed mixed graph `G` (without undirected edges) is **ancestral** if it is an ADMG
(`G.directed` is acyclic) and has no almost-directed cycle. -/
def IsAncestral (G : DirectedMixedGraph V) : Prop :=
  G.IsADMG ∧ ¬ G.HasAlmostDirectedCycle

/-- Definitional equation for `DirectedMixedGraph.IsAncestral`. -/
lemma isAncestral_def (G : DirectedMixedGraph V) :
    G.IsAncestral = (G.IsADMG ∧ ¬ G.HasAlmostDirectedCycle) := by rfl

/-- Characterization of `G.IsAncestral`. -/
@[grind =] theorem isAncestral_iff {G : DirectedMixedGraph V} :
    G.IsAncestral ↔ G.IsADMG ∧ ¬ G.HasAlmostDirectedCycle := .rfl

/-- Every ancestral directed mixed graph is an ADMG. -/
theorem IsAncestral.isADMG {G : DirectedMixedGraph V} (h : G.IsAncestral) : G.IsADMG := h.1

/-- An ancestral directed mixed graph has no almost-directed cycle. -/
theorem IsAncestral.not_hasAlmostDirectedCycle {G : DirectedMixedGraph V} (h : G.IsAncestral) :
    ¬ G.HasAlmostDirectedCycle := h.2

/-- Characterization of `G.IsAncestral`: `G` is an ADMG and no vertex is a strict directed ancestor
of any of its bidirected neighbors. -/
theorem isAncestral_iff_forall_bidir_not_strictAncestor {G : DirectedMixedGraph V} :
    G.IsAncestral ↔ G.IsADMG ∧ ∀ u v : V, G.bidirected.Adj u v → u ∉ G.strictAncestors v := by
  rw [isAncestral_iff, hasAlmostDirectedCycle_iff]
  push Not
  rfl

/-- Characterization of `G.IsAncestral`: `G` is an ADMG and no vertex is a directed ancestor of
any of its bidirected neighbors. -/
theorem isAncestral_iff_forall_bidir_not_ancestor {G : DirectedMixedGraph V} :
    G.IsAncestral ↔ G.IsADMG ∧ ∀ u v : V, G.bidirected.Adj u v → u ∉ G.ancestors v := by
  rw [isAncestral_iff, hasAlmostDirectedCycle_iff_mem_ancestors]
  push Not
  rfl

/-- A purely directed mixed graph `pureDirected D` is ancestral if and only if `D` is acyclic. -/
@[simp] theorem isAncestral_pureDirected_iff {D : Digraph V} :
    (pureDirected D).IsAncestral ↔ D.IsAcyclic := by
  simp [isAncestral_iff, hasAlmostDirectedCycle_iff]

/-- Every DAG is ancestral. -/
theorem IsDAG.isAncestral {G : DirectedMixedGraph V} (hG : G.IsDAG) : G.IsAncestral := by
  refine ⟨hG.isADMG, ?_⟩
  rintro ⟨u, v, hb, -⟩
  rw [hG.bidirected_eq_bot] at hb
  exact hb

/-- The empty directed mixed graph `⊥` is ancestral. -/
@[simp] theorem isAncestral_bot : (⊥ : DirectedMixedGraph V).IsAncestral :=
  isDAG_bot.isAncestral

/-- Downward closure of `IsAncestral` under spanning mixed subgraph inclusion. -/
theorem IsAncestral.anti {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) (hG₂ : G₂.IsAncestral) :
    G₁.IsAncestral := by
  refine ⟨hG₂.1.anti hle, fun ⟨u, v, hb, hs⟩ ↦ hG₂.2 ⟨u, v, bidirected_mono hle hb, ?_⟩⟩
  exact strictAncestors_mono hle v hs

/-- Every induced mixed subgraph of an ancestral graph is ancestral. -/
theorem IsAncestral.induce {G : DirectedMixedGraph V} (hG : G.IsAncestral) (S : Set V) :
    (G.induce S).IsAncestral := by
  refine ⟨hG.1.induce S, fun ⟨u, v, hb, hs⟩ ↦ ?_⟩
  have hbuv : G.bidirected.Adj u.val v.val := SimpleGraph.induce_adj.mp (G.induce_bidirected S ▸ hb)
  have hsuv : u.val ∈ G.strictAncestors v.val := by
    rw [mem_strictAncestors_iff] at hs ⊢
    clear hb hbuv
    induction hs with
    | single hadj => exact .single (Digraph.induce_adj.mp (G.induce_directed S ▸ hadj))
    | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp (G.induce_directed S ▸ hadj))
  exact hG.2 ⟨u.val, v.val, hbuv, hsuv⟩

/-- A directed mixed graph `G` is **ordinary** (oriented and bow-free) if no pair of vertices has
antiparallel directed edges (`u → v` and `v → u`) or a bow (`u → v` and `u ↔ v`). -/
def IsOrdinary (G : DirectedMixedGraph V) : Prop :=
  ∀ u v : V, ¬ (G.directed.Adj u v ∧ G.directed.Adj v u) ∧
    ¬ (G.directed.Adj u v ∧ G.bidirected.Adj u v)

/-- Definitional equation for `DirectedMixedGraph.IsOrdinary`. -/
lemma isOrdinary_def (G : DirectedMixedGraph V) :
    G.IsOrdinary =
      ∀ u v : V, ¬ (G.directed.Adj u v ∧ G.directed.Adj v u) ∧
        ¬ (G.directed.Adj u v ∧ G.bidirected.Adj u v) := by rfl

/-- Characterization of `G.IsOrdinary`. -/
theorem isOrdinary_iff {G : DirectedMixedGraph V} :
    G.IsOrdinary ↔
      ∀ u v : V, ¬ (G.directed.Adj u v ∧ G.directed.Adj v u) ∧
        ¬ (G.directed.Adj u v ∧ G.bidirected.Adj u v) := .rfl

/-- Every ancestral directed mixed graph is ordinary. -/
theorem IsAncestral.isOrdinary {G : DirectedMixedGraph V} (hG : G.IsAncestral) : G.IsOrdinary := by
  intro u v
  refine ⟨fun ⟨huv, hvu⟩ ↦ hG.1.isOriented huv hvu,
    fun ⟨huv, hb⟩ ↦ hG.2 ⟨u, v, hb, mem_strictAncestors_iff.mpr (.single huv)⟩⟩

end Ancestrality

section CanonicalDAG
variable {V : Type*}

/-- Unordered-pair predicate lifted from the symmetric bidirected relation `G.bidirected.Adj` to
`Sym2 V`. -/
def bidirEdgePred (G : DirectedMixedGraph V) : Sym2 V → Prop :=
  Sym2.lift ⟨G.bidirected.Adj, fun _ _ ↦ propext ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩⟩

/-- Definitional equation for `DirectedMixedGraph.bidirEdgePred`. -/
lemma bidirEdgePred_def (G : DirectedMixedGraph V) :
    G.bidirEdgePred =
      Sym2.lift ⟨G.bidirected.Adj, fun _ _ ↦ propext ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩⟩ := by rfl

/-- Evaluation of `G.bidirEdgePred` on an unordered pair `s(u, v)`. -/
@[simp, grind =] theorem bidirEdgePred_mk (G : DirectedMixedGraph V) (u v : V) :
    G.bidirEdgePred s(u, v) ↔ G.bidirected.Adj u v := .rfl

/-- The canonical latent-confounder DAG expansion of a directed mixed graph `G`, replacing each
unordered bidirected edge `e = {u, v}` by a latent source vertex `Sum.inr e` with directed arcs
`Sum.inr e → Sum.inl u` and `Sum.inr e → Sum.inl v`, while preserving all directed arcs
`Sum.inl u → Sum.inl v` of `G.directed`. -/
def canonicalDAG (G : DirectedMixedGraph V) :
    Digraph (V ⊕ {e : Sym2 V // G.bidirEdgePred e}) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.directed.Adj u v
    | .inr e, .inl v => v ∈ e.val
    | _, .inr _ => False

/-- Definitional equation for `DirectedMixedGraph.canonicalDAG`. -/
lemma canonicalDAG_def (G : DirectedMixedGraph V) :
    G.canonicalDAG =
      ⟨fun x y ↦ match x, y with
        | .inl u, .inl v => G.directed.Adj u v
        | .inr e, .inl v => v ∈ e.val
        | _, .inr _ => False⟩ := by rfl

/-- Characterization of directed adjacency in `G.canonicalDAG`. -/
@[simp, grind =] theorem canonicalDAG_adj (G : DirectedMixedGraph V)
    (x y : V ⊕ {e : Sym2 V // G.bidirEdgePred e}) :
    G.canonicalDAG.Adj x y ↔
      match x, y with
      | .inl u, .inl v => G.directed.Adj u v
      | .inr e, .inl v => v ∈ e.val
      | _, .inr _ => False := .rfl

/-- Directed adjacency between observed vertices in `G.canonicalDAG` coincides with
`G.directed.Adj`. -/
theorem canonicalDAG_adj_inl_inl (G : DirectedMixedGraph V) (u v : V) :
    G.canonicalDAG.Adj (.inl u) (.inl v) ↔ G.directed.Adj u v := .rfl

/-- A latent edge vertex `Sum.inr e` points to an observed vertex `Sum.inl v` in `G.canonicalDAG`
if and only if `v ∈ e.1`. -/
theorem canonicalDAG_adj_inr_inl (G : DirectedMixedGraph V)
    (e : {e : Sym2 V // G.bidirEdgePred e}) (v : V) :
    G.canonicalDAG.Adj (.inr e) (.inl v) ↔ v ∈ e.val := .rfl

/-- No directed arc in `G.canonicalDAG` enters a latent edge vertex `Sum.inr e`. -/
theorem canonicalDAG_adj_inr (G : DirectedMixedGraph V)
    (x : V ⊕ {e : Sym2 V // G.bidirEdgePred e}) (e : {e : Sym2 V // G.bidirEdgePred e}) :
    G.canonicalDAG.Adj x (.inr e) ↔ False := by
  cases x <;> rfl

/-- Every latent edge vertex `Sum.inr e` is a source in `G.canonicalDAG`. -/
theorem isSource_canonicalDAG_inr (G : DirectedMixedGraph V)
    (e : {e : Sym2 V // G.bidirEdgePred e}) :
    G.canonicalDAG.IsSource (.inr e) :=
  fun x h ↦ (G.canonicalDAG_adj_inr x e).mp h

/-- Bidirected adjacency `G.bidirected.Adj u v` holds if and only if `u ≠ v` and `Sum.inl u`,
`Sum.inl v` share a latent source parent `Sum.inr e` in `G.canonicalDAG`. -/
theorem bidirected_adj_iff_exists_canonicalDAG_common_parent (G : DirectedMixedGraph V) {u v : V} :
    G.bidirected.Adj u v ↔ u ≠ v ∧ ∃ e : {e : Sym2 V // G.bidirEdgePred e},
      G.canonicalDAG.Adj (.inr e) (.inl u) ∧ G.canonicalDAG.Adj (.inr e) (.inl v) := by
  constructor
  · intro hb
    refine ⟨hb.ne, ⟨s(u, v), hb⟩, ?_, ?_⟩
    · exact Sym2.mem_mk_left u v
    · exact Sym2.mem_mk_right u v
  · rintro ⟨hne, ⟨e, he⟩, hu, hv⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [canonicalDAG_adj, Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact he
      · exact he.symm
      · exact (hne rfl).elim

/-- Any positive-length directed path in `G.canonicalDAG` starting at an observed vertex `Sum.inl u`
stays entirely inside observed vertices and corresponds to a positive-length path in `G.directed`.
-/
theorem transGen_canonicalDAG_inl_iff (G : DirectedMixedGraph V) {u : V}
    {y : V ⊕ {e : Sym2 V // G.bidirEdgePred e}} :
    TransGen G.canonicalDAG.Adj (.inl u) y ↔
      ∃ v : V, y = .inl v ∧ TransGen G.directed.Adj u v := by
  constructor
  · intro ht
    induction ht with
    | @single z hadj =>
      cases z with
      | inl v => exact ⟨v, rfl, .single hadj⟩
      | inr e => exact ((G.canonicalDAG_adj_inr (.inl u) e).mp hadj).elim
    | @tail w z _ hadj ih =>
      obtain ⟨v, rfl, huv⟩ := ih
      cases z with
      | inl t => exact ⟨t, rfl, huv.tail hadj⟩
      | inr e => exact ((G.canonicalDAG_adj_inr (.inl v) e).mp hadj).elim
  · rintro ⟨v, rfl, ht⟩
    induction ht with
    | single hadj => exact .single hadj
    | tail _ hadj ih => exact ih.tail hadj

/-- The canonical latent-confounder DAG expansion `G.canonicalDAG` is acyclic if and only if
`G` is an ADMG. -/
theorem isAcyclic_canonicalDAG_iff {G : DirectedMixedGraph V} :
    G.canonicalDAG.IsAcyclic ↔ G.IsADMG := by
  constructor
  · intro hAcyc
    rw [isADMG_iff]
    intro u huu
    exact hAcyc (.inl u) (G.transGen_canonicalDAG_inl_iff.mpr ⟨u, rfl, huu⟩)
  · intro hG x hxx
    cases x with
    | inl u =>
      obtain ⟨v, heq, huv⟩ := G.transGen_canonicalDAG_inl_iff.mp hxx
      cases heq
      exact (isADMG_iff.mp hG) u huv
    | inr e =>
      obtain ⟨z, -, hze⟩ := TransGen.tail'_iff.mp hxx
      exact (G.canonicalDAG_adj_inr z e).mp hze

/-- The canonical latent-confounder DAG expansion of any ADMG is an acyclic digraph. -/
theorem IsADMG.isAcyclic_canonicalDAG {G : DirectedMixedGraph V} (hG : G.IsADMG) :
    G.canonicalDAG.IsAcyclic :=
  isAcyclic_canonicalDAG_iff.mpr hG

end CanonicalDAG

section InducingPaths
variable {V : Type*}

namespace Walk
variable {G : DirectedMixedGraph V}

/-- Inducing-walk predicate relative to an observable vertex set `O : Set V`: a positive-length
mixed walk `p : G.Walk A B` is inducing relative to `O` if every interior non-collider of `p` lies
outside `O` (equivalently, every interior vertex of `p` in `O` is a collider) and every interior
collider of `p` is an ancestor of `A` or `B`. -/
def IsInducing (O : Set V) {A B : V} (p : G.Walk A B) : Prop :=
  0 < p.length ∧ (∀ v ∈ p.nonColliders, v ∉ O) ∧
    (∀ v ∈ p.colliders, v ∈ G.ancestors A ∨ v ∈ G.ancestors B)

/-- Definitional equation for `Walk.IsInducing`. -/
lemma isInducing_def (O : Set V) {A B : V} (p : G.Walk A B) :
    p.IsInducing O =
      (0 < p.length ∧ (∀ v ∈ p.nonColliders, v ∉ O) ∧
        (∀ v ∈ p.colliders, v ∈ G.ancestors A ∨ v ∈ G.ancestors B)) := by rfl

/-- Characterization of `p.IsInducing O`. -/
theorem isInducing_iff {O : Set V} {A B : V} {p : G.Walk A B} :
    p.IsInducing O ↔
      0 < p.length ∧ (∀ v ∈ p.nonColliders, v ∉ O) ∧
        (∀ v ∈ p.colliders, v ∈ G.ancestors A ∨ v ∈ G.ancestors B) := .rfl

/-- Characterization of `p.IsInducing O` using `G.ancestorSet {A, B}`. -/
theorem isInducing_iff_ancestorSet {O : Set V} {A B : V} {p : G.Walk A B} :
    p.IsInducing O ↔
      0 < p.length ∧ (∀ v ∈ p.nonColliders, v ∉ O) ∧
        (∀ v ∈ p.colliders, v ∈ G.ancestorSet ({A, B} : Set V)) := by
  have hpair : G.ancestorSet ({A, B} : Set V) = G.ancestors A ∪ G.ancestors B := by
    rw [Set.insert_eq, G.ancestorSet_union, G.ancestorSet_singleton, G.ancestorSet_singleton]
  simp only [isInducing_iff, hpair, Set.mem_union]

/-- The zero-length walk `Walk.nil` is never an inducing walk. -/
@[simp] theorem not_isInducing_nil {O : Set V} {A : V} :
    ¬ (nil : G.Walk A A).IsInducing O :=
  fun h ↦ by simpa using h.1

/-- Every single-step walk `Walk.single s` is an inducing walk relative to any `O`. -/
@[simp] theorem isInducing_single {O : Set V} {A B : V} (s : G.Step A B) :
    (single s).IsInducing O :=
  ⟨by simp, by simp, by simp⟩

/-- Reversing a walk preserves the inducing-walk property relative to `O`. -/
@[simp] theorem isInducing_reverse {O : Set V} {A B : V} {p : G.Walk A B} :
    p.reverse.IsInducing O ↔ p.IsInducing O := by
  simp only [isInducing_iff, length_reverse, nonColliders_reverse, colliders_reverse,
    List.mem_reverse, or_comm]

/-- Reversing an inducing walk relative to `O` yields an inducing walk relative to `O`. -/
theorem IsInducing.reverse {O : Set V} {A B : V} {p : G.Walk A B} (hp : p.IsInducing O) :
    p.reverse.IsInducing O :=
  isInducing_reverse.mpr hp

end Walk

/-- Existence of an inducing walk in `G` between `A` and `B` relative to an observable set `O`. -/
def HasInducingPath (G : DirectedMixedGraph V) (O : Set V) (A B : V) : Prop :=
  ∃ p : G.Walk A B, p.IsInducing O

/-- Definitional equation for `DirectedMixedGraph.HasInducingPath`. -/
lemma hasInducingPath_def (G : DirectedMixedGraph V) (O : Set V) (A B : V) :
    G.HasInducingPath O A B = ∃ p : G.Walk A B, p.IsInducing O := by rfl

/-- Characterization of `G.HasInducingPath O A B`. -/
theorem hasInducingPath_iff {G : DirectedMixedGraph V} {O : Set V} {A B : V} :
    G.HasInducingPath O A B ↔ ∃ p : G.Walk A B, p.IsInducing O := .rfl

/-- Inducing-path existence is symmetric in its endpoints. -/
theorem HasInducingPath.symm {G : DirectedMixedGraph V} {O : Set V} {A B : V}
    (h : G.HasInducingPath O A B) : G.HasInducingPath O B A :=
  let ⟨p, hp⟩ := h
  ⟨p.reverse, hp.reverse⟩

/-- Symmetry equivalence for `DirectedMixedGraph.HasInducingPath`. -/
theorem hasInducingPath_comm {G : DirectedMixedGraph V} {O : Set V} {A B : V} :
    G.HasInducingPath O A B ↔ G.HasInducingPath O B A :=
  ⟨HasInducingPath.symm, HasInducingPath.symm⟩

/-- Every pair of adjacent vertices is connected by a single-step inducing walk relative to any
observable set `O`. -/
theorem hasInducingPath_of_areAdjacent {G : DirectedMixedGraph V} {O : Set V} {A B : V}
    (hadj : G.AreAdjacent A B) : G.HasInducingPath O A B :=
  let ⟨s⟩ := areAdjacent_iff_nonempty_step.mp hadj
  ⟨Walk.single s, Walk.isInducing_single s⟩

private theorem isAncestrallyUnblocked_append_iff {G : DirectedMixedGraph V} {S : Set V}
    {u v w : V} {p : G.Walk u v} {q : G.Walk v w} (hp : 0 < p.length) (hq : 0 < q.length) :
    (p.append q).IsAncestrallyUnblocked S ↔
      p.IsAncestrallyUnblocked S ∧ q.IsAncestrallyUnblocked S ∧
        (if p.hasTermHead && q.hasInitHead then v ∈ G.ancestorSet S else v ∉ S) := by
  simp only [Walk.isAncestrallyUnblocked_iff, Walk.colliders_append hp hq,
    Walk.nonColliders_append hp hq]
  cases h : p.hasTermHead && q.hasInitHead
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false]
    constructor <;> intro H
    · exact ⟨⟨fun x hx ↦ H.1 x (.inl (.inl hx)), fun x hx ↦ H.2 x (.inl hx)⟩,
        ⟨fun x hx ↦ H.1 x (.inr hx), fun x hx ↦ H.2 x (.inr hx)⟩,
        H.1 v (.inl (.inr rfl))⟩
    · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases hx with (hx | rfl) | hx
        exacts [H.1.1 x hx, H.2.2, H.2.1.1 x hx]
      · rcases hx with hx | hx
        exacts [H.1.2 x hx, H.2.1.2 x hx]
  · simp only [↓reduceIte, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    constructor <;> intro H
    · exact ⟨⟨fun x hx ↦ H.1 x (.inl hx), fun x hx ↦ H.2 x (.inl (.inl hx))⟩,
        ⟨fun x hx ↦ H.1 x (.inr hx), fun x hx ↦ H.2 x (.inr hx)⟩,
        H.2 v (.inl (.inr rfl))⟩
    · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases hx with hx | hx
        exacts [H.1.1 x hx, H.2.1.1 x hx]
      · rcases hx with (hx | rfl) | hx
        exacts [H.1.2 x hx, H.2.2, H.2.1.2 x hx]

private theorem hasInitHead_eq_false_of_isDirected {G : DirectedMixedGraph V} {u v : V}
    {p : G.Walk u v} (hp : 0 < p.length) (hdir : p.IsDirected) : p.hasInitHead = false := by
  cases p with
  | nil => simp at hp
  | cons s _ =>
    rw [Walk.hasInitHead_cons]
    exact (Walk.isDirected_cons.mp hdir).1.hasInitHead

private theorem hasTermHead_eq_true_of_isDirected {G : DirectedMixedGraph V} {u v : V}
    {p : G.Walk u v} (hp : 0 < p.length) (hdir : p.IsDirected) : p.hasTermHead = true := by
  induction p with
  | nil => simp at hp
  | cons s rest ih =>
    obtain ⟨hs, hrest⟩ := Walk.isDirected_cons.mp hdir
    cases rest with
    | nil =>
      rw [Walk.hasTermHead_cons_nil]
      exact hs.hasTermHead
    | cons s₂ r =>
      rw [Walk.hasTermHead_cons_cons]
      exact ih (by simp) hrest

private theorem exists_fwd_walk_of_mem_strictAncestors {G : DirectedMixedGraph V} {S : Set V}
    {c w : V} (hc : c ∉ G.ancestorSet S) (ht : c ∈ G.strictAncestors w) :
    ∃ d : G.Walk c w, 0 < d.length ∧ d.IsAncestrallyUnblocked S ∧
      d.hasInitHead = false ∧ d.hasTermHead = true := by
  obtain ⟨d, hlen, hdir⟩ := Walk.exists_isDirected_of_transGen (mem_strictAncestors_iff.mp ht)
  refine ⟨d, hlen, ?_, hasInitHead_eq_false_of_isDirected hlen hdir,
    hasTermHead_eq_true_of_isDirected hlen hdir⟩
  have hcf : d.IsColliderFree := hdir.isColliderFree
  rw [Walk.isAncestrallyUnblocked_iff, Walk.isColliderFree_iff.mp hcf]
  refine ⟨fun x hx hxS ↦ hc ?_, by simp⟩
  have hsupp : x ∈ d.support := d.interiorSupport_subset_support
    (hcf.nonColliders_eq_interiorSupport ▸ hx)
  exact mem_ancestorSet_iff_reflTransGen.mpr ⟨x, hxS, hdir.reflTransGen_of_mem_support hsupp⟩

private theorem exists_bwd_walk_of_mem_strictAncestors {G : DirectedMixedGraph V} {S : Set V}
    {c w : V} (hc : c ∉ G.ancestorSet S) (ht : c ∈ G.strictAncestors w) :
    ∃ d : G.Walk w c, 0 < d.length ∧ d.IsAncestrallyUnblocked S ∧
      d.hasInitHead = true ∧ d.hasTermHead = false := by
  obtain ⟨d, hlen, hunb, hI, hT⟩ := exists_fwd_walk_of_mem_strictAncestors hc ht
  exact ⟨d.reverse, by simpa using hlen, hunb.reverse, by simp [hT], by simp [hI]⟩

private theorem exists_unblocked_of_inducing_suffix {G : DirectedMixedGraph V} {O S : Set V}
    (hSO : S ⊆ O) {A B : V} :
    ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
      (∀ x ∈ p.nonColliders, x ∉ O) →
      (∀ x ∈ p.colliders, x ∈ G.ancestors A ∨ x ∈ G.ancestors B) →
      p.IsAncestrallyUnblocked S ∨
        (∃ q : G.Walk u B, 0 < q.length ∧ q.IsAncestrallyUnblocked S ∧
          q.hasInitHead = p.hasInitHead) ∨
        (∃ q : G.Walk A v, 0 < q.length ∧ q.IsAncestrallyUnblocked S ∧
          q.hasTermHead = p.hasTermHead) ∨
        (∃ q : G.Walk A B, 0 < q.length ∧ q.IsAncestrallyUnblocked S)
  | _, _, .nil, hlen, _, _ => by simp at hlen
  | _, _, .cons s .nil, _, _, _ => .inl (Walk.isAncestrallyUnblocked_cons_nil s)
  | u, v, .cons (v := m) s (.cons s₂ r), _, hnc, hcol => by
    let rest : G.Walk m v := .cons s₂ r
    have hrest_len : 0 < rest.length := by simp [rest]
    have hp_eq : Walk.cons s rest = (Walk.single s).append rest := by simp
    have ih := exists_unblocked_of_inducing_suffix hSO rest hrest_len
      (fun x hx ↦ hnc x (hp_eq ▸ Walk.nonColliders_subset_append_right (Walk.single s) rest hx))
      (fun x hx ↦ hcol x (hp_eq ▸ Walk.colliders_subset_append_right (Walk.single s) rest hx))
    have hterm_eq : (Walk.cons s rest).hasTermHead = rest.hasTermHead :=
      Walk.hasTermHead_cons_cons s s₂ r
    by_cases hmcol : s.hasTermHead = true ∧ s₂.hasInitHead = true
    · have hbool : (s.hasTermHead && rest.hasInitHead) = true := by
        simp [rest, hmcol.1, hmcol.2]
      have hm_in_col : m ∈ (Walk.cons s rest).colliders := by
        simp [rest, hmcol.1, hmcol.2]
      by_cases hmAncS : m ∈ G.ancestorSet S
      · rcases ih with h1 | ⟨q, hqlen, hq, hqI⟩ | ⟨q, hqlen, hq, hqT⟩ | ⟨q, hqlen, hq⟩
        · refine .inl ?_
          rw [hp_eq, isAncestrallyUnblocked_append_iff (by simp) hrest_len]
          exact ⟨Walk.isAncestrallyUnblocked_cons_nil s, h1, by simpa [hbool] using hmAncS⟩
        · refine .inr (.inl ⟨(Walk.single s).append q, by simp, ?_, by simp⟩)
          rw [isAncestrallyUnblocked_append_iff (by simp) hqlen]
          exact ⟨Walk.isAncestrallyUnblocked_cons_nil s, hq,
            by simpa [hqI, hbool] using hmAncS⟩
        · exact .inr (.inr (.inl ⟨q, hqlen, hq, hqT.trans hterm_eq.symm⟩))
        · exact .inr (.inr (.inr ⟨q, hqlen, hq⟩))
      · have hmS : m ∉ S := fun hm ↦ hmAncS (G.subset_ancestorSet S hm)
        rcases hcol m hm_in_col with hmA | hmB
        · rcases mem_ancestors_iff.mp hmA with hstrict | rfl
          · obtain ⟨d, hdlen, hd, -, hdT⟩ :=
              exists_bwd_walk_of_mem_strictAncestors hmAncS hstrict
            rcases ih with h1 | ⟨q, hqlen, hq, _⟩ | ⟨q, hqlen, hq, hqT⟩ | ⟨q, hqlen, hq⟩
            · refine .inr (.inr (.inl ⟨d.append rest, by simp; omega, ?_,
                (Walk.hasTermHead_append_of_length_pos d hrest_len).trans hterm_eq.symm⟩))
              rw [isAncestrallyUnblocked_append_iff hdlen hrest_len]
              exact ⟨hd, h1, by simp [hdT, hmS]⟩
            · refine .inr (.inr (.inr ⟨d.append q, by simp; omega, ?_⟩))
              rw [isAncestrallyUnblocked_append_iff hdlen hqlen]
              exact ⟨hd, hq, by simp [hdT, hmS]⟩
            · exact .inr (.inr (.inl ⟨q, hqlen, hq, hqT.trans hterm_eq.symm⟩))
            · exact .inr (.inr (.inr ⟨q, hqlen, hq⟩))
          · rcases ih with h1 | ⟨q, hqlen, hq, _⟩ | ⟨q, hqlen, hq, hqT⟩ | ⟨q, hqlen, hq⟩
            · exact .inr (.inr (.inl ⟨rest, hrest_len, h1, hterm_eq.symm⟩))
            · exact .inr (.inr (.inr ⟨q, hqlen, hq⟩))
            · exact .inr (.inr (.inl ⟨q, hqlen, hq, hqT.trans hterm_eq.symm⟩))
            · exact .inr (.inr (.inr ⟨q, hqlen, hq⟩))
        · rcases mem_ancestors_iff.mp hmB with hstrict | rfl
          · obtain ⟨d, hdlen, hd, hdI, -⟩ :=
              exists_fwd_walk_of_mem_strictAncestors hmAncS hstrict
            refine .inr (.inl ⟨(Walk.single s).append d, by simp, ?_, by simp⟩)
            rw [isAncestrallyUnblocked_append_iff (by simp) hdlen]
            exact ⟨Walk.isAncestrallyUnblocked_cons_nil s, hd, by simp [hdI, hmS]⟩
          · exact .inr (.inl ⟨Walk.single s, by simp,
              Walk.isAncestrallyUnblocked_cons_nil s, by simp⟩)
    · have hbool : (s.hasTermHead && rest.hasInitHead) = false := by
        simpa [rest, Bool.and_eq_true] using hmcol
      have hm_in_nc : m ∈ (Walk.cons s rest).nonColliders := by
        have hb : (s.hasTermHead && s₂.hasInitHead) = false := by simpa [rest] using hbool
        simp [rest, hb]
      have hmS : m ∉ S := fun hm ↦ hnc m hm_in_nc (hSO hm)
      rcases ih with h1 | ⟨q, hqlen, hq, hqI⟩ | ⟨q, hqlen, hq, hqT⟩ | ⟨q, hqlen, hq⟩
      · refine .inl ?_
        rw [hp_eq, isAncestrallyUnblocked_append_iff (by simp) hrest_len]
        exact ⟨Walk.isAncestrallyUnblocked_cons_nil s, h1, by simpa [hbool] using hmS⟩
      · refine .inr (.inl ⟨(Walk.single s).append q, by simp, ?_, by simp⟩)
        rw [isAncestrallyUnblocked_append_iff (by simp) hqlen]
        exact ⟨Walk.isAncestrallyUnblocked_cons_nil s, hq, by simpa [hqI, hbool] using hmS⟩
      · exact .inr (.inr (.inl ⟨q, hqlen, hq, hqT.trans hterm_eq.symm⟩))
      · exact .inr (.inr (.inr ⟨q, hqlen, hq⟩))

/-- **Spirtes–Glymour–Scheines Theorem 6.1 (ancestrally unblocked walk form)**: if `A` and `B` are
connected by an inducing walk relative to `O : Set V`, then for every subset `S ⊆ O` there exists
a positive-length `S`-ancestrally-unblocked walk between `A` and `B`. -/
theorem HasInducingPath.exists_walk_isAncestrallyUnblocked {G : DirectedMixedGraph V}
    {O S : Set V} {A B : V} (hp : G.HasInducingPath O A B) (hSO : S ⊆ O) :
    ∃ q : G.Walk A B, 0 < q.length ∧ q.IsAncestrallyUnblocked S := by
  obtain ⟨p, hlen, hnc, hcol⟩ := hp
  rcases exists_unblocked_of_inducing_suffix hSO p hlen hnc hcol with
    h1 | ⟨q, hqlen, hq, -⟩ | ⟨q, hqlen, hq, -⟩ | ⟨q, hqlen, hq⟩
  exacts [⟨p, hlen, h1⟩, ⟨q, hqlen, hq⟩, ⟨q, hqlen, hq⟩, ⟨q, hqlen, hq⟩]

/-- In an ADMG `G`, distinct vertices `A ≠ B` connected by an inducing path relative to `O` are
$m$-connected given every subset `S ⊆ O`. -/
theorem HasInducingPath.mConnected {G : DirectedMixedGraph V} (hG : G.IsADMG) {O S : Set V}
    {A B : V} (hne : A ≠ B) (hp : G.HasInducingPath O A B) (hSO : S ⊆ O) :
    G.MConnected A B S := by
  obtain ⟨q, -, hq⟩ := hp.exists_walk_isAncestrallyUnblocked hSO
  obtain ⟨r, hrpath, hrunb⟩ := hG.exists_isPath_isAncestrallyUnblocked hq
  exact mConnected_iff.mpr ⟨r, r.length_pos_of_ne hne, hrpath, hrunb⟩

/-- **Spirtes–Glymour–Scheines Theorem 6.1**: if `A` and `B` are connected by an inducing path
relative to `O : Set V` in `G`, then no conditioning subset `S ⊆ O` disjoint from `{A, B}` can
$m$-separate `{A}` and `{B}` in `G`. -/
theorem HasInducingPath.not_isMSeparated {G : DirectedMixedGraph V} {O S : Set V} {A B : V}
    (hp : G.HasInducingPath O A B) (hSO : S ⊆ O) (hA : A ∉ S) (hB : B ∉ S) :
    ¬ G.IsMSeparated {A} {B} S := by
  obtain ⟨q, -, hq⟩ := hp.exists_walk_isAncestrallyUnblocked hSO
  intro hsep
  exact isMSeparated_iff.mp hsep ⟨A, rfl, B, rfl, q, Walk.isActive_iff.mpr ⟨hA, hB, hq⟩⟩

/-- Corollary of Spirtes–Glymour–Scheines Theorem 6.1 for conditioning sets `S ⊆ O \ {A, B}`. -/
theorem HasInducingPath.not_isMSeparated_of_subset_diff {G : DirectedMixedGraph V} {O S : Set V}
    {A B : V} (hp : G.HasInducingPath O A B) (hSO : S ⊆ O \ {A, B}) :
    ¬ G.IsMSeparated {A} {B} S :=
  hp.not_isMSeparated (hSO.trans Set.sdiff_subset)
    (fun hA ↦ (hSO hA).2 (Or.inl rfl)) (fun hB ↦ (hSO hB).2 (Or.inr rfl))

end InducingPaths

section InducingPathGraphAndMAG
variable {V : Type*}

/-- The inducing path graph (latent projection) of a directed mixed graph `G` relative to an
observable set `O : Set V`:
- `u → v` holds when `u, v ∈ O`, `u ≠ v`, `G.HasInducingPath O u v`, `u ∈ G.ancestors v`, and
  `v ∉ G.ancestors u`;
- `u ↔ v` holds when `u, v ∈ O`, `u ≠ v`, `G.HasInducingPath O u v`, `u ∉ G.ancestors v`, and
  `v ∉ G.ancestors u`. -/
def inducingPathGraph (G : DirectedMixedGraph V) (O : Set V) : DirectedMixedGraph V where
  directed :=
    { Adj u v := u ∈ O ∧ v ∈ O ∧ u ≠ v ∧ G.HasInducingPath O u v ∧
        u ∈ G.ancestors v ∧ v ∉ G.ancestors u }
  bidirected :=
    { Adj u v := u ∈ O ∧ v ∈ O ∧ u ≠ v ∧ G.HasInducingPath O u v ∧
        u ∉ G.ancestors v ∧ v ∉ G.ancestors u
      symm := ⟨fun _ _ ⟨hu, hv, hne, hp, huv, hvu⟩ ↦ ⟨hv, hu, hne.symm, hp.symm, hvu, huv⟩⟩
      loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ }

/-- Definitional equation for `DirectedMixedGraph.inducingPathGraph`. -/
lemma inducingPathGraph_def (G : DirectedMixedGraph V) (O : Set V) :
    G.inducingPathGraph O =
      ⟨⟨fun u v ↦ u ∈ O ∧ v ∈ O ∧ u ≠ v ∧ G.HasInducingPath O u v ∧
          u ∈ G.ancestors v ∧ v ∉ G.ancestors u⟩,
        { Adj u v := u ∈ O ∧ v ∈ O ∧ u ≠ v ∧ G.HasInducingPath O u v ∧
            u ∉ G.ancestors v ∧ v ∉ G.ancestors u
          symm := ⟨fun _ _ ⟨hu, hv, hne, hp, huv, hvu⟩ ↦ ⟨hv, hu, hne.symm, hp.symm, hvu, huv⟩⟩
          loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ }⟩ := by rfl

/-- Directed adjacency characterization in `G.inducingPathGraph O`. -/
@[simp, grind =] theorem inducingPathGraph_directed_adj (G : DirectedMixedGraph V) (O : Set V)
    (u v : V) :
    (G.inducingPathGraph O).directed.Adj u v ↔
      u ∈ O ∧ v ∈ O ∧ u ≠ v ∧ G.HasInducingPath O u v ∧
        u ∈ G.ancestors v ∧ v ∉ G.ancestors u := .rfl

/-- Bidirected adjacency characterization in `G.inducingPathGraph O`. -/
@[simp, grind =] theorem inducingPathGraph_bidirected_adj (G : DirectedMixedGraph V) (O : Set V)
    (u v : V) :
    (G.inducingPathGraph O).bidirected.Adj u v ↔
      u ∈ O ∧ v ∈ O ∧ u ≠ v ∧ G.HasInducingPath O u v ∧
        u ∉ G.ancestors v ∧ v ∉ G.ancestors u := .rfl

/-- Every inducing path graph of an ADMG is ancestral. -/
theorem IsADMG.isAncestral_inducingPathGraph {G : DirectedMixedGraph V} (hG : G.IsADMG)
    (O : Set V) : (G.inducingPathGraph O).IsAncestral := by
  have hstep : ∀ {u v : V}, (G.inducingPathGraph O).directed.Adj u v → u ∈ G.strictAncestors v := by
    rintro u v ⟨-, -, hne, -, huv, -⟩
    rcases mem_ancestors_iff.mp huv with hs | rfl
    exacts [hs, (hne rfl).elim]
  have htrans : ∀ {u v : V}, TransGen (G.inducingPathGraph O).directed.Adj u v →
      u ∈ G.strictAncestors v := by
    intro u v ht
    induction ht with
    | single hadj => exact hstep hadj
    | tail _ hadj ih =>
      exact mem_strictAncestors_iff.mpr
        (TransGen.trans (mem_strictAncestors_iff.mp ih) (mem_strictAncestors_iff.mp (hstep hadj)))
  refine ⟨isADMG_iff.mpr (fun v hv ↦ hG.notMem_strictAncestors_self v (htrans hv)),
    fun ⟨u, v, hb, hs⟩ ↦ ?_⟩
  exact hb.2.2.2.2.1 (mem_ancestors_iff.mpr (Or.inl (htrans (mem_strictAncestors_iff.mp hs))))

/-- In an ADMG `G`, two vertices are adjacent in `G.inducingPathGraph O` if and only if they are
distinct elements of `O` joined by an inducing path relative to `O`. -/
theorem IsADMG.areAdjacent_inducingPathGraph_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {O : Set V} {u v : V} :
    (G.inducingPathGraph O).AreAdjacent u v ↔
      u ∈ O ∧ v ∈ O ∧ u ≠ v ∧ G.HasInducingPath O u v := by
  constructor
  · rintro (h | h | h)
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · rintro ⟨hu, hv, hne, hp⟩
    by_cases huv : u ∈ G.ancestors v
    · have hvu : v ∉ G.ancestors u := by
        intro hvu
        have hs1 : u ∈ G.strictAncestors v := (mem_ancestors_iff.mp huv).resolve_right hne
        have hs2 : v ∈ G.strictAncestors u := (mem_ancestors_iff.mp hvu).resolve_right hne.symm
        exact hG.notMem_strictAncestors_of_mem_strictAncestors hs1 hs2
      exact .inl ⟨hu, hv, hne, hp, huv, hvu⟩
    · by_cases hvu : v ∈ G.ancestors u
      · exact .inr (.inl ⟨hv, hu, hne.symm, hp.symm, hvu, huv⟩)
      · exact .inr (.inr ⟨hu, hv, hne, hp, huv, hvu⟩)

/-- A directed mixed graph `G` (without undirected edges) is a **maximal ancestral graph** (MAG) if
it is ancestral and no pair of distinct non-adjacent vertices is connected by an inducing path
relative to `Set.univ`. -/
def IsMAG (G : DirectedMixedGraph V) : Prop :=
  G.IsAncestral ∧
    ∀ u v : V, u ≠ v → ¬ G.AreAdjacent u v → ¬ G.HasInducingPath Set.univ u v

/-- Definitional equation for `DirectedMixedGraph.IsMAG`. -/
lemma isMAG_def (G : DirectedMixedGraph V) :
    G.IsMAG =
      (G.IsAncestral ∧
        ∀ u v : V, u ≠ v → ¬ G.AreAdjacent u v → ¬ G.HasInducingPath Set.univ u v) := by rfl

/-- Characterization of `G.IsMAG`. -/
theorem isMAG_iff {G : DirectedMixedGraph V} :
    G.IsMAG ↔
      G.IsAncestral ∧
        ∀ u v : V, u ≠ v → ¬ G.AreAdjacent u v → ¬ G.HasInducingPath Set.univ u v := .rfl

/-- Every maximal ancestral graph is ancestral. -/
theorem IsMAG.isAncestral {G : DirectedMixedGraph V} (hG : G.IsMAG) : G.IsAncestral := hG.1

/-- Every maximal ancestral graph is an ADMG. -/
theorem IsMAG.isADMG {G : DirectedMixedGraph V} (hG : G.IsMAG) : G.IsADMG := hG.1.1

/-- In a maximal ancestral graph, any distinct vertices joined by an inducing path relative to
`Set.univ` must be adjacent. -/
theorem IsMAG.areAdjacent_of_hasInducingPath {G : DirectedMixedGraph V} (hG : G.IsMAG)
    {u v : V} (hne : u ≠ v) (hp : G.HasInducingPath Set.univ u v) : G.AreAdjacent u v := by
  by_contra hnot
  exact hG.2 u v hne hnot hp

/-- Every DAG is a maximal ancestral graph. -/
theorem IsDAG.isMAG {G : DirectedMixedGraph V} (hG : G.IsDAG) : G.IsMAG := by
  refine ⟨hG.isAncestral, fun u v _ hnot ⟨p, hlen, hnc, hcol⟩ ↦ ?_⟩
  cases p with
  | nil => simp at hlen
  | @cons _ m _ s rest =>
    cases rest with
    | nil => exact hnot (areAdjacent_iff_nonempty_step.mpr ⟨s⟩)
    | @cons _ w _ s₂ r =>
      have hmid_col : (s.hasTermHead && s₂.hasInitHead) = true := by
        by_contra hfalse
        have hfalse' : (s.hasTermHead && s₂.hasInitHead) = false :=
          Bool.eq_false_iff.mpr hfalse
        exact hnc m (by simp [hfalse']) (Set.mem_univ m)
      obtain ⟨hT1, hI2⟩ := Bool.and_eq_true_iff.mp hmid_col
      have hs1_fwd : s.IsFwd := by
        cases s with
        | fwd h => exact Step.isFwd_fwd h
        | bwd _ => simp at hT1
        | bidir h => rw [hG.bidirected_eq_bot] at h; exact h.elim
      have hs2_bwd : s₂.IsBwd := by
        cases s₂ with
        | fwd _ => simp at hI2
        | bwd h => exact Step.isBwd_bwd h
        | bidir h => rw [hG.bidirected_eq_bot] at h; exact h.elim
      cases r with
      | nil =>
        have hcol_m : m ∈ G.ancestors u ∨ m ∈ G.ancestors v := hcol m (by simp [hT1, hI2])
        rcases hcol_m with hmu | hmv
        · have htrans : TransGen G.directed.Adj u u :=
            TransGen.head' hs1_fwd.adj (mem_ancestors_iff_reflTransGen.mp hmu)
          exact hG.isADMG.notMem_strictAncestors_self u (mem_strictAncestors_iff.mpr htrans)
        · have htrans : TransGen G.directed.Adj v v :=
            TransGen.head' hs2_bwd.adj (mem_ancestors_iff_reflTransGen.mp hmv)
          exact hG.isADMG.notMem_strictAncestors_self v (mem_strictAncestors_iff.mpr htrans)
      | cons s₃ r' =>
        have hT2 : s₂.hasTermHead = false := hs2_bwd.hasTermHead
        exact hnc w (by simp [hT1, hI2, hT2]) (Set.mem_univ w)

/-- A purely directed mixed graph `pureDirected D` is a MAG if and only if `D` is acyclic. -/
@[simp] theorem isMAG_pureDirected_iff {D : Digraph V} :
    (pureDirected D).IsMAG ↔ D.IsAcyclic :=
  ⟨fun h ↦ isADMG_pureDirected_iff.mp h.isADMG, fun h ↦ (isDAG_pureDirected_iff.mpr h).isMAG⟩

/-- The empty directed mixed graph `⊥` is a maximal ancestral graph. -/
@[simp] theorem isMAG_bot : (⊥ : DirectedMixedGraph V).IsMAG :=
  isDAG_bot.isMAG

/-- **Inducing-path invariance of maximal ancestral graphs**: every maximal ancestral graph `G`
(without undirected edges) equals its own inducing path graph over `Set.univ`. -/
theorem IsMAG.inducingPathGraph_univ_eq {G : DirectedMixedGraph V} (hG : G.IsMAG) :
    G.inducingPathGraph Set.univ = G := by
  ext u v
  · constructor
    · rintro ⟨-, -, hne, hp, huv, hvu⟩
      rcases hG.areAdjacent_of_hasInducingPath hne hp with hdir | hrev | hbidir
      · exact hdir
      · exact (hvu (mem_ancestors_iff.mpr
          (Or.inl (mem_strictAncestors_iff.mpr (.single hrev))))).elim
      · exact ((isAncestral_iff_forall_bidir_not_ancestor.mp hG.isAncestral).2 u v hbidir huv).elim
    · intro huv
      have hne : u ≠ v := hG.isADMG.step_ne (.fwd huv)
      have hstrict : u ∈ G.strictAncestors v := mem_strictAncestors_iff.mpr (.single huv)
      refine ⟨Set.mem_univ u, Set.mem_univ v, hne, hasInducingPath_of_areAdjacent (.inl huv),
        mem_ancestors_iff.mpr (Or.inl hstrict), fun hvu ↦ ?_⟩
      rcases mem_ancestors_iff.mp hvu with hstrict' | rfl
      exacts [hG.isADMG.notMem_strictAncestors_of_mem_strictAncestors hstrict hstrict', hne rfl]
  · constructor
    · rintro ⟨-, -, hne, hp, huv, hvu⟩
      rcases hG.areAdjacent_of_hasInducingPath hne hp with hdir | hrev | hbidir
      · exact (huv (mem_ancestors_iff.mpr
          (Or.inl (mem_strictAncestors_iff.mpr (.single hdir))))).elim
      · exact (hvu (mem_ancestors_iff.mpr
          (Or.inl (mem_strictAncestors_iff.mpr (.single hrev))))).elim
      · exact hbidir
    · intro hb
      have hanc := (isAncestral_iff_forall_bidir_not_ancestor.mp hG.isAncestral).2
      exact ⟨Set.mem_univ u, Set.mem_univ v, hb.ne,
        hasInducingPath_of_areAdjacent (.inr (.inr hb)), hanc u v hb, hanc v u hb.symm⟩

end InducingPathGraphAndMAG

section Witnesses

private lemma isAcyclic_of_rank {V : Type*} {D : Digraph V} (r : V → ℕ)
    (hr : ∀ u v, D.Adj u v → r u < r v) : D.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen D.Adj u v → r u < r v := by
    intro u v h
    induction h with
    | single hadj => exact hr _ _ hadj
    | tail _ hadj ih => exact lt_trans ih (hr _ _ hadj)
  exact fun v hv ↦ lt_irrefl (r v) (hlt hv)

/-- A three-vertex maximal ancestral graph on `Fin 3` (`0 → 1 ↔ 2`) exhibiting a bidirected edge
and a mixed collider at vertex `1`. -/
def threeVertexMAG : DirectedMixedGraph (Fin 3) where
  directed := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> exact absurd h' (by decide)⟩ }

/-- Directed adjacency characterization for `threeVertexMAG`. -/
@[simp, grind =] theorem threeVertexMAG_directed_adj (u v : Fin 3) :
    threeVertexMAG.directed.Adj u v ↔ u = 0 ∧ v = 1 := .rfl

/-- Bidirected adjacency characterization for `threeVertexMAG`. -/
@[simp, grind =] theorem threeVertexMAG_bidirected_adj (u v : Fin 3) :
    threeVertexMAG.bidirected.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := .rfl

private lemma transGen_threeVertexMAG_directed {u v : Fin 3}
    (h : TransGen threeVertexMAG.directed.Adj u v) : u = 0 ∧ v = 1 := by
  induction h with
  | single hadj => exact hadj
  | tail _ hadj ih => exact absurd (ih.2.symm.trans hadj.1) (by decide)

/-- `threeVertexMAG` (`0 → 1 ↔ 2`) is a maximal ancestral graph. -/
theorem isMAG_threeVertexMAG : threeVertexMAG.IsMAG := by
  refine ⟨⟨isADMG_iff.mpr (fun v hv ↦ ?_), ?_⟩, ?_⟩
  · obtain ⟨h0, h1⟩ := transGen_threeVertexMAG_directed hv
    exact absurd (h0.symm.trans h1) (by decide)
  · rintro ⟨u, v, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht⟩
    · exact absurd (transGen_threeVertexMAG_directed (mem_strictAncestors_iff.mp ht)).1 (by decide)
    · exact absurd (transGen_threeVertexMAG_directed (mem_strictAncestors_iff.mp ht)).1 (by decide)
  · intro u v hne hnot ⟨p, hp⟩
    have h02 : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
      fin_cases u <;> fin_cases v
      all_goals first
        | exact (hne rfl).elim
        | exact (hnot (.inl ⟨rfl, rfl⟩)).elim
        | exact (hnot (.inr (.inl ⟨rfl, rfl⟩))).elim
        | exact (hnot (.inr (.inr (.inl ⟨rfl, rfl⟩)))).elim
        | exact (hnot (.inr (.inr (.inr ⟨rfl, rfl⟩)))).elim
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨rfl, rfl⟩
    have hno : ¬ ∃ q : threeVertexMAG.Walk 0 2, q.IsInducing Set.univ := by
      rintro ⟨q, -, -, hcol⟩
      cases q with
      | cons s rest =>
        cases s with
        | fwd h =>
          have hm : _ = (1 : Fin 3) := h.2
          subst hm
          cases rest with
          | cons s₂ r =>
            have hI2 : s₂.hasInitHead = true := by
              cases s₂ with
              | fwd h' => exact absurd h'.1 (by decide)
              | bwd _ => exact Step.hasInitHead_bwd _
              | bidir _ => exact Step.hasInitHead_bidir _
            have h1_anc : (1 : Fin 3) ∈ threeVertexMAG.ancestors 0 ∨
                (1 : Fin 3) ∈ threeVertexMAG.ancestors 2 :=
              hcol 1 (by simp [hI2])
            rcases h1_anc with h10 | h12
            · rcases mem_ancestors_iff.mp h10 with hs | hEq
              · exact absurd
                  (transGen_threeVertexMAG_directed (mem_strictAncestors_iff.mp hs)).1 (by decide)
              · exact absurd hEq (by decide)
            · rcases mem_ancestors_iff.mp h12 with hs | hEq
              · exact absurd
                  (transGen_threeVertexMAG_directed (mem_strictAncestors_iff.mp hs)).1 (by decide)
              · exact absurd hEq (by decide)
        | bwd h => exact absurd h.2 (by decide)
        | bidir h => rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
    rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno ⟨p, hp⟩
    · exact hno ⟨p.reverse, hp.reverse⟩

/-- In `threeVertexMAG` (`0 → 1 ↔ 2`), vertices `0` and `2` are $m$-separated by `∅`. -/
theorem isMSeparated_threeVertexMAG_empty : threeVertexMAG.IsMSeparated {0} {2} ∅ := by
  rw [isMSeparated_iff]
  rintro ⟨_, rfl, _, rfl, p, hp⟩
  cases p with
  | cons s rest =>
    cases s with
    | fwd h =>
      have hm : _ = (1 : Fin 3) := h.2
      subst hm
      cases rest with
      | cons s₂ r =>
        have hI2 : s₂.hasInitHead = true := by
          cases s₂ with
          | fwd h' => exact absurd h'.1 (by decide)
          | bwd _ => exact Step.hasInitHead_bwd _
          | bidir _ => exact Step.hasInitHead_bidir _
        have h1 : (1 : Fin 3) ∈ threeVertexMAG.ancestorSet ∅ :=
          (Walk.isAncestrallyUnblocked_iff.mp (Walk.isActive_iff.mp hp).2.2).2 1 (by simp [hI2])
        simp at h1
    | bwd h => exact absurd h.2 (by decide)
    | bidir h => rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)

/-- Conditioning on the mixed collider `1` in `threeVertexMAG` (`0 → 1 ↔ 2`) opens the walk
between `0` and `2`, so `{0}` and `{2}` are not $m$-separated by `{1}`. -/
theorem not_isMSeparated_threeVertexMAG_singleton : ¬ threeVertexMAG.IsMSeparated {0} {2} {1} := by
  intro hsep
  let s₁ : threeVertexMAG.Step 0 1 := .fwd ⟨rfl, rfl⟩
  let s₂ : threeVertexMAG.Step 1 2 := .bidir (.inl ⟨rfl, rfl⟩)
  let p : threeVertexMAG.Walk 0 2 := .cons s₁ (.single s₂)
  refine isMSeparated_iff.mp hsep ⟨0, rfl, 2, rfl, p,
    Walk.isActive_iff.mpr ⟨by decide, by decide, ?_⟩⟩
  rw [Walk.isAncestrallyUnblocked_iff]
  have h1 : s₁.hasTermHead = true := Step.hasTermHead_fwd _
  have h2 : s₂.hasInitHead = true := Step.hasInitHead_bidir _
  refine ⟨by simp [p, h1, h2], ?_⟩
  intro x hx
  simp only [p, Walk.colliders_cons_cons, h1, h2, Bool.and_self, ↓reduceIte,
    Walk.colliders_cons_nil, List.mem_singleton] at hx
  subst hx
  exact threeVertexMAG.subset_ancestorSet {1} rfl

/-- A three-vertex ordinary ADMG on `Fin 3` (`0 → 1 → 2` with `0 ↔ 2`) containing an
almost-directed cycle, separating `IsAncestral` from `IsADMG ∧ IsOrdinary`. -/
def almostDirectedCycleFinThree : DirectedMixedGraph (Fin 3) where
  directed := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> exact absurd h' (by decide)⟩ }

/-- Directed adjacency characterization for `almostDirectedCycleFinThree`. -/
@[simp, grind =] theorem almostDirectedCycleFinThree_directed_adj (u v : Fin 3) :
    almostDirectedCycleFinThree.directed.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := .rfl

/-- Bidirected adjacency characterization for `almostDirectedCycleFinThree`. -/
@[simp, grind =] theorem almostDirectedCycleFinThree_bidirected_adj (u v : Fin 3) :
    almostDirectedCycleFinThree.bidirected.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := .rfl

/-- `almostDirectedCycleFinThree` (`0 → 1 → 2` with `0 ↔ 2`) is an ADMG. -/
theorem isADMG_almostDirectedCycleFinThree : almostDirectedCycleFinThree.IsADMG :=
  isADMG_iff.mpr <| isAcyclic_of_rank (fun x : Fin 3 ↦ x.val)
    (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- `almostDirectedCycleFinThree` is ordinary (no antiparallel directed edges and no bow). -/
theorem isOrdinary_almostDirectedCycleFinThree : almostDirectedCycleFinThree.IsOrdinary := by
  intro u v
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- `almostDirectedCycleFinThree` contains an almost-directed cycle (`0 → 1 → 2` and `0 ↔ 2`). -/
theorem hasAlmostDirectedCycle_almostDirectedCycleFinThree :
    almostDirectedCycleFinThree.HasAlmostDirectedCycle :=
  ⟨0, 2, .inl ⟨rfl, rfl⟩,
    mem_strictAncestors_iff.mpr ((TransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩))⟩

/-- `almostDirectedCycleFinThree` is not ancestral despite being an ordinary ADMG. -/
theorem not_isAncestral_almostDirectedCycleFinThree :
    ¬ almostDirectedCycleFinThree.IsAncestral :=
  fun h ↦ h.2 hasAlmostDirectedCycle_almostDirectedCycleFinThree

/-- The canonical four-vertex non-maximal ancestral graph on `Fin 4` (`0 ↔ 1 ↔ 2 ↔ 3`, `1 → 3`,
`2 → 0`): it is ancestral yet has an inducing path between the non-adjacent vertices `0` and `3`,
separating `IsMAG` from `IsAncestral`. -/
def nonMaximalAncestralFinFour : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 0)⟩
  bidirected :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
        · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
        · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          exact absurd h' (by decide)⟩ }

/-- Directed adjacency characterization for `nonMaximalAncestralFinFour`. -/
@[simp, grind =] theorem nonMaximalAncestralFinFour_directed_adj (u v : Fin 4) :
    nonMaximalAncestralFinFour.directed.Adj u v ↔ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 0) := .rfl

/-- Bidirected adjacency characterization for `nonMaximalAncestralFinFour`. -/
@[simp, grind =] theorem nonMaximalAncestralFinFour_bidirected_adj (u v : Fin 4) :
    nonMaximalAncestralFinFour.bidirected.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := .rfl

private lemma transGen_nonMaximalAncestralFinFour_directed {u v : Fin 4}
    (h : TransGen nonMaximalAncestralFinFour.directed.Adj u v) :
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 0) := by
  induction h with
  | single hadj => exact hadj
  | tail _ hadj ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)

/-- `nonMaximalAncestralFinFour` is ancestral. -/
theorem isAncestral_nonMaximalAncestralFinFour : nonMaximalAncestralFinFour.IsAncestral := by
  refine ⟨isADMG_iff.mpr (fun v hv ↦ ?_), ?_⟩
  · rcases transGen_nonMaximalAncestralFinFour_directed hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)
  · rintro ⟨u, v, hb, ht⟩
    rcases transGen_nonMaximalAncestralFinFour_directed (mem_strictAncestors_iff.mp ht) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- Vertices `0` and `3` are not adjacent in `nonMaximalAncestralFinFour`. -/
theorem not_areAdjacent_nonMaximalAncestralFinFour :
    ¬ nonMaximalAncestralFinFour.AreAdjacent 0 3 := by
  rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
    (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)) <;> exact absurd h (by decide)

/-- The bidirected walk `0 ↔ 1 ↔ 2 ↔ 3` is an inducing walk between `0` and `3` relative to
`Set.univ` in `nonMaximalAncestralFinFour`. -/
theorem hasInducingPath_nonMaximalAncestralFinFour :
    nonMaximalAncestralFinFour.HasInducingPath Set.univ 0 3 := by
  let s₁ : nonMaximalAncestralFinFour.Step 0 1 := .bidir (.inl ⟨rfl, rfl⟩)
  let s₂ : nonMaximalAncestralFinFour.Step 1 2 := .bidir (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  let s₃ : nonMaximalAncestralFinFour.Step 2 3 :=
    .bidir (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
  let p : nonMaximalAncestralFinFour.Walk 0 3 := .cons s₁ (.cons s₂ (.single s₃))
  have hT1 : s₁.hasTermHead = true := Step.hasTermHead_bidir _
  have hI2 : s₂.hasInitHead = true := Step.hasInitHead_bidir _
  have hT2 : s₂.hasTermHead = true := Step.hasTermHead_bidir _
  have hI3 : s₃.hasInitHead = true := Step.hasInitHead_bidir _
  refine ⟨p, by simp [p], by simp [p, hT1, hI2, hT2, hI3], ?_⟩
  intro x hx
  simp only [p, Walk.colliders_cons_cons, hT1, hI2, hT2, hI3, Bool.and_self, ↓reduceIte,
    Walk.colliders_cons_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inr (mem_ancestors_iff.mpr (Or.inl (mem_strictAncestors_iff.mpr
      (.single (.inl ⟨rfl, rfl⟩)))))
  · exact Or.inl (mem_ancestors_iff.mpr (Or.inl (mem_strictAncestors_iff.mpr
      (.single (.inr ⟨rfl, rfl⟩)))))

/-- `nonMaximalAncestralFinFour` is ancestral yet not a maximal ancestral graph. -/
theorem not_isMAG_nonMaximalAncestralFinFour : ¬ nonMaximalAncestralFinFour.IsMAG :=
  fun h ↦ h.2 0 3 (by decide) not_areAdjacent_nonMaximalAncestralFinFour
    hasInducingPath_nonMaximalAncestralFinFour

/-- By Spirtes–Glymour–Scheines Theorem 6.1, vertices `0` and `3` in `nonMaximalAncestralFinFour`
are not $m$-separated by any conditioning set `S : Set (Fin 4)` disjoint from `{0, 3}`. -/
theorem not_isMSeparated_nonMaximalAncestralFinFour (S : Set (Fin 4))
    (h0 : (0 : Fin 4) ∉ S) (h3 : (3 : Fin 4) ∉ S) :
    ¬ nonMaximalAncestralFinFour.IsMSeparated {0} {3} S :=
  hasInducingPath_nonMaximalAncestralFinFour.not_isMSeparated (Set.subset_univ S) h0 h3

end Witnesses

end DirectedMixedGraph
end Statistics
