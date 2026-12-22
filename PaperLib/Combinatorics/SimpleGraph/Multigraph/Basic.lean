module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Edge-Indexed Undirected Multigraphs

This module establishes a canonical, universe-polymorphic formalization of edge-indexed undirected
multigraphs allowing both parallel edges and self-loops, together with multiplicity, loop-aware
vertex degrees, the finite handshaking theorem, morphisms and isomorphisms, deletion, disjoint
union, edge contraction, and the line and bipartite incidence simple graphs.

## Main declarations

- `Combinatorics.Multigraph`: undirected multigraph `(V, E, ends)` with `ends : E → Sym2 V`.
- `Combinatorics.Multigraph.IsLink`, `Combinatorics.Multigraph.Inc`,
  `Combinatorics.Multigraph.IsLoop`, `Combinatorics.Multigraph.Adj`,
  `Combinatorics.Multigraph.IsIsolated`, `Combinatorics.Multigraph.IsLoopless`,
  `Combinatorics.Multigraph.IsSimpleMultigraph`: incidence, loop, and simplicity predicates.
- `Combinatorics.Multigraph.toSimpleGraph`, `Combinatorics.Multigraph.ofSimpleGraph`:
  canonical underlying simple graph and faithful embedding of `SimpleGraph V`.
- `Combinatorics.Multigraph.edgeMultiplicity`, `Combinatorics.Multigraph.edgeIncidenceCount`,
  `Combinatorics.Multigraph.vertexDegree`: edge multiplicity, loop-double incidence weight, and
  vertex degree.
- `Combinatorics.Multigraph.handshaking_sum_degree`,
  `Combinatorics.Multigraph.even_card_oddDegreeVertices`: finite handshaking identity
  `∑ v, G.vertexDegree v = 2 * Fintype.card E` and evenness of the odd-degree vertex count.
- `Combinatorics.Multigraph.Hom`, `Combinatorics.Multigraph.Iso`: multigraph homomorphisms and
  isomorphisms, preserving simplicity, multiplicity, degrees, and underlying simple graphs.
- `Combinatorics.Multigraph.deleteEdges`, `Combinatorics.Multigraph.deleteVertices`,
  `Combinatorics.Multigraph.disjointUnion`, `Combinatorics.Multigraph.contractSetoid`,
  `Combinatorics.Multigraph.contractEdge`: edge deletion, vertex deletion, disjoint union, and
  edge contraction preserving all non-contracted edges.
- `Combinatorics.Multigraph.lineGraph`, `Combinatorics.Multigraph.incidenceGraph`:
  line simple graph on `E` and bipartite incidence simple graph on `V ⊕ E`.
- `Combinatorics.Multigraph.thetaMultigraph`, `Combinatorics.Multigraph.bouquetMultigraph`,
  `Combinatorics.Multigraph.mixedMultigraph`: concrete non-degenerate witnesses exhibiting
  parallel edges, loops, contraction, line graphs, and incidence graphs.

## Source correspondence

- `sec:mg_basic`: overview of edge-indexed multigraphs and incidence conventions.
- `def:mg_multigraph`: `Combinatorics.Multigraph`, `Combinatorics.Multigraph.IsLink`,
  `Combinatorics.Multigraph.Inc`, `Combinatorics.Multigraph.IsLoop`,
  `Combinatorics.Multigraph.Adj`, `Combinatorics.Multigraph.IsIsolated`,
  `Combinatorics.Multigraph.IsLoopless`, `Combinatorics.Multigraph.IsSimpleMultigraph`.
- `prop:mg_simple_bridge`: `Combinatorics.Multigraph.toSimpleGraph`,
  `Combinatorics.Multigraph.ofSimpleGraph`, `Combinatorics.Multigraph.toSimpleGraph_ofSimpleGraph`,
  `Combinatorics.Multigraph.Iso.ofSimpleGraphToSimpleGraph`.
- `def:mg_multiplicity_degree`: `Combinatorics.Multigraph.edgeMultiplicity`,
  `Combinatorics.Multigraph.edgeIncidenceCount`, `Combinatorics.Multigraph.vertexDegree`,
  `Combinatorics.Multigraph.isSimpleMultigraph_iff_edgeMultiplicity`.
- `thm:mg_handshaking`: `Combinatorics.Multigraph.handshaking_sum_degree`,
  `Combinatorics.Multigraph.even_card_oddDegreeVertices`,
  `Combinatorics.Multigraph.vertexDegree_eq_sum_edgeMultiplicity`.
- `def:mg_hom_iso`: `Combinatorics.Multigraph.Hom`, `Combinatorics.Multigraph.Iso`,
  `Combinatorics.Multigraph.Iso.vertexDegree_map`,
  `Combinatorics.Multigraph.Iso.edgeMultiplicity_map`.
- `def:mg_operations`: `Combinatorics.Multigraph.deleteEdges`,
  `Combinatorics.Multigraph.deleteVertices`, `Combinatorics.Multigraph.disjointUnion`,
  `Combinatorics.Multigraph.contractSetoid`, `Combinatorics.Multigraph.contractEdge`.
- `prop:mg_contraction_degree`: `Combinatorics.Multigraph.contractEdge_card_edges`,
  `Combinatorics.Multigraph.contractEdge_vertexDegree_of_not_mem`,
  `Combinatorics.Multigraph.contractEdge_vertexDegree_contracted`.
- `def:mg_line_incidence`: `Combinatorics.Multigraph.lineGraph`,
  `Combinatorics.Multigraph.lineGraph_ofSimpleGraph`,
  `Combinatorics.Multigraph.Iso.toLineGraphIso`,
  `Combinatorics.Multigraph.incidenceGraph`,
  `Combinatorics.Multigraph.incidenceGraph_isBipartiteWith`,
  `Combinatorics.Multigraph.incidenceGraph_degree_inr_of_not_isLoop`,
  `Combinatorics.Multigraph.incidenceGraph_degree_inr_of_isLoop`,
  `Combinatorics.Multigraph.incidenceGraph_degree_inl_of_isLoopless`,
  `Combinatorics.Multigraph.Iso.toIncidenceGraphIso`.
- `ex:mg_witnesses`: `Combinatorics.Multigraph.thetaMultigraph`,
  `Combinatorics.Multigraph.bouquetMultigraph`, `Combinatorics.Multigraph.mixedMultigraph`.
-/

public section

namespace Combinatorics

universe u v u' v' u'' v''

/-- An undirected edge-indexed multigraph on vertex type `V` and edge type `E`, assigning to each
edge `e : E` its unordered pair of endpoints `ends e : Sym2 V`. Both parallel edges (distinct edges
with the same endpoint pair) and self-loops (diagonal pairs `s(v, v)`) are permitted. -/
@[ext]
structure Multigraph (V : Type u) (E : Type v) : Type (max u v) where
  /-- The unordered pair of endpoints of each edge. -/
  ends : E → Sym2 V

namespace Multigraph

section Incidence

variable {V : Type u} {E : Type v}

/-- Edge `e` links vertices `u` and `v` in `G` if `G.ends e = s(u, v)`. -/
def IsLink (G : Multigraph V E) (e : E) (u v : V) : Prop :=
  G.ends e = s(u, v)

/-- Vertex `v` is incident to edge `e` in `G` if `v ∈ G.ends e`. -/
def Inc (G : Multigraph V E) (e : E) (v : V) : Prop :=
  v ∈ G.ends e

/-- Edge `e` is a self-loop in `G` if its endpoint pair `G.ends e` is diagonal. -/
def IsLoop (G : Multigraph V E) (e : E) : Prop :=
  (G.ends e).IsDiag

/-- Distinct vertices `u` and `v` are adjacent in `G` if some edge of `G` links them. -/
def Adj (G : Multigraph V E) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e : E, G.ends e = s(u, v)

/-- Vertex `v` is isolated in `G` if no edge of `G` is incident to `v`. -/
def IsIsolated (G : Multigraph V E) (v : V) : Prop :=
  ∀ e : E, v ∉ G.ends e

/-- Multigraph `G` is loopless if no edge of `G` is a self-loop. -/
def IsLoopless (G : Multigraph V E) : Prop :=
  ∀ e : E, ¬ G.IsLoop e

/-- Multigraph `G` is simple if it is loopless and has no parallel edges (`G.ends` is injective). -/
def IsSimpleMultigraph (G : Multigraph V E) : Prop :=
  G.IsLoopless ∧ Function.Injective G.ends

@[simp, grind =]
theorem isLink_iff (G : Multigraph V E) {e : E} {u v : V} :
    G.IsLink e u v ↔ G.ends e = s(u, v) :=
  Iff.rfl

theorem IsLink.ends_eq {G : Multigraph V E} {e : E} {u v : V} (h : G.IsLink e u v) :
    G.ends e = s(u, v) :=
  h

theorem exists_isLink (G : Multigraph V E) (e : E) : ∃ u v : V, G.IsLink e u v := by
  induction h : G.ends e using Sym2.ind with
  | _ a b => exact ⟨a, b, h⟩

theorem IsLink.symm {G : Multigraph V E} {e : E} {u v : V} (h : G.IsLink e u v) :
    G.IsLink e v u := by
  simpa [IsLink, Sym2.eq_swap] using h

theorem isLink_comm (G : Multigraph V E) {e : E} {u v : V} :
    G.IsLink e u v ↔ G.IsLink e v u :=
  ⟨IsLink.symm, IsLink.symm⟩

theorem IsLink.left_mem {G : Multigraph V E} {e : E} {u v : V} (h : G.IsLink e u v) :
    u ∈ G.ends e := by
  rw [h]
  exact Sym2.mem_mk_left u v

theorem IsLink.right_mem {G : Multigraph V E} {e : E} {u v : V} (h : G.IsLink e u v) :
    v ∈ G.ends e := by
  rw [h]
  exact Sym2.mem_mk_right u v

@[simp, grind =]
theorem inc_iff (G : Multigraph V E) {e : E} {v : V} : G.Inc e v ↔ v ∈ G.ends e :=
  Iff.rfl

theorem inc_iff_exists_isLink (G : Multigraph V E) {e : E} {v : V} :
    G.Inc e v ↔ ∃ w : V, G.IsLink e v w := by
  constructor
  · intro hv
    rcases G.exists_isLink e with ⟨a, b, hab⟩
    rw [inc_iff, hab, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, hab⟩
    · exact ⟨a, hab.symm⟩
  · rintro ⟨w, hw⟩
    exact hw.left_mem

@[simp, grind =]
theorem isLoop_iff_isDiag (G : Multigraph V E) {e : E} : G.IsLoop e ↔ (G.ends e).IsDiag :=
  Iff.rfl

theorem isLoop_iff_exists (G : Multigraph V E) {e : E} :
    G.IsLoop e ↔ ∃ v : V, G.ends e = s(v, v) := by
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  rw [isLoop_iff_isDiag, hab, Sym2.mk_isDiag_iff]
  constructor
  · rintro rfl
    exact ⟨a, rfl⟩
  · rintro ⟨v, hv⟩
    rcases Sym2.eq_iff.1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem isLoop_of_isLink_self (G : Multigraph V E) {e : E} {v : V} (h : G.IsLink e v v) :
    G.IsLoop e :=
  (G.isLoop_iff_exists).2 ⟨v, h⟩

@[simp, grind =]
theorem adj_iff (G : Multigraph V E) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ ∃ e : E, G.ends e = s(u, v) :=
  Iff.rfl

theorem Adj.ne {G : Multigraph V E} {u v : V} (h : G.Adj u v) : u ≠ v :=
  h.1

theorem Adj.symm {G : Multigraph V E} {u v : V} (h : G.Adj u v) : G.Adj v u := by
  rcases h with ⟨hne, e, he⟩
  exact ⟨hne.symm, e, by simpa [Sym2.eq_swap] using he⟩

theorem adj_comm (G : Multigraph V E) {u v : V} : G.Adj u v ↔ G.Adj v u :=
  ⟨Adj.symm, Adj.symm⟩

@[simp, grind =]
theorem isIsolated_iff (G : Multigraph V E) {v : V} : G.IsIsolated v ↔ ∀ e : E, v ∉ G.ends e :=
  Iff.rfl

theorem not_isIsolated_iff (G : Multigraph V E) {v : V} :
    ¬ G.IsIsolated v ↔ ∃ e : E, v ∈ G.ends e := by
  simp [IsIsolated]

@[simp, grind =]
theorem isLoopless_iff (G : Multigraph V E) : G.IsLoopless ↔ ∀ e : E, ¬ (G.ends e).IsDiag :=
  Iff.rfl

theorem IsLoopless.ne_of_isLink {G : Multigraph V E} (hG : G.IsLoopless) {e : E} {u v : V}
    (h : G.IsLink e u v) : u ≠ v := by
  rintro rfl
  exact hG e (G.isLoop_of_isLink_self h)

@[simp, grind =]
theorem isSimpleMultigraph_iff (G : Multigraph V E) :
    G.IsSimpleMultigraph ↔ G.IsLoopless ∧ Function.Injective G.ends :=
  Iff.rfl

theorem IsSimpleMultigraph.isLoopless {G : Multigraph V E} (hG : G.IsSimpleMultigraph) :
    G.IsLoopless :=
  hG.1

theorem IsSimpleMultigraph.injective_ends {G : Multigraph V E} (hG : G.IsSimpleMultigraph) :
    Function.Injective G.ends :=
  hG.2

end Incidence

section SimpleGraphBridge

variable {V : Type u} {E : Type v}

/-- The underlying loopless simple graph of a multigraph `G`, obtained by discarding self-loops
and collapsing parallel edges. -/
def toSimpleGraph (G : Multigraph V E) : SimpleGraph V where
  Adj u v := G.Adj u v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem toSimpleGraph_adj (G : Multigraph V E) {u v : V} :
    G.toSimpleGraph.Adj u v ↔ G.Adj u v := by
  rfl

/-- The canonical embedding of a simple graph `H : SimpleGraph V` as an edge-indexed multigraph
whose edge type is `H.edgeSet`. -/
def ofSimpleGraph (H : SimpleGraph V) : Multigraph V H.edgeSet where
  ends e := e.val

@[simp, grind =]
theorem ofSimpleGraph_ends (H : SimpleGraph V) (e : H.edgeSet) :
    (ofSimpleGraph H).ends e = e.val := by
  rfl

theorem ofSimpleGraph_isLoopless (H : SimpleGraph V) : (ofSimpleGraph H).IsLoopless := by
  intro e he
  exact H.not_isDiag_of_mem_edgeSet e.property he

theorem ofSimpleGraph_isSimpleMultigraph (H : SimpleGraph V) :
    (ofSimpleGraph H).IsSimpleMultigraph :=
  ⟨ofSimpleGraph_isLoopless H, Subtype.val_injective⟩

/-- Taking the underlying simple graph of `ofSimpleGraph H` recovers `H`. -/
@[simp, grind =]
theorem toSimpleGraph_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).toSimpleGraph = H := by
  ext u v
  simp only [toSimpleGraph_adj, adj_iff, ofSimpleGraph_ends]
  constructor
  · rintro ⟨_, ⟨e, he⟩, hEq⟩
    exact H.mem_edgeSet.1 (hEq ▸ he)
  · intro huv
    exact ⟨H.ne_of_adj huv, ⟨s(u, v), H.mem_edgeSet.2 huv⟩, rfl⟩

end SimpleGraphBridge

section MultiplicityAndDegree

variable {V : Type u} {E : Type v}

/-- The number of edges of a finite-edge multigraph `G` having endpoint pair `s(u, v)`. -/
noncomputable def edgeMultiplicity [Fintype E] (G : Multigraph V E) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : E ↦ G.ends e = s(u, v))).card

theorem edgeMultiplicity_def [Fintype E] [DecidableEq V] (G : Multigraph V E) (u v : V) :
    G.edgeMultiplicity u v = (Finset.univ.filter (fun e : E ↦ G.ends e = s(u, v))).card := by
  classical
  simp only [edgeMultiplicity]
  congr 1
  ext e
  simp

theorem edgeMultiplicity_comm [Fintype E] (G : Multigraph V E) (u v : V) :
    G.edgeMultiplicity u v = G.edgeMultiplicity v u := by
  classical
  simp only [edgeMultiplicity_def, Sym2.eq_swap]

theorem edgeMultiplicity_pos_iff [Fintype E] (G : Multigraph V E) {u v : V} :
    0 < G.edgeMultiplicity u v ↔ ∃ e : E, G.ends e = s(u, v) := by
  classical
  simp [edgeMultiplicity_def, Finset.card_pos, Finset.filter_nonempty_iff]

theorem edgeMultiplicity_eq_zero_iff [Fintype E] (G : Multigraph V E) {u v : V} :
    G.edgeMultiplicity u v = 0 ↔ ∀ e : E, G.ends e ≠ s(u, v) := by
  classical
  simp [edgeMultiplicity_def, Finset.filter_eq_empty_iff]

theorem isLoopless_iff_edgeMultiplicity_self_eq_zero [Fintype E] (G : Multigraph V E) :
    G.IsLoopless ↔ ∀ v : V, G.edgeMultiplicity v v = 0 := by
  simp only [IsLoopless, isLoop_iff_exists, edgeMultiplicity_eq_zero_iff, not_exists]
  exact ⟨fun h v e ↦ h e v, fun h e v ↦ h v e⟩

/-- A finite-edge multigraph is simple iff it is loopless and every pair has multiplicity `≤ 1`. -/
theorem isSimpleMultigraph_iff_edgeMultiplicity [Fintype E] (G : Multigraph V E) :
    G.IsSimpleMultigraph ↔ G.IsLoopless ∧ ∀ u v : V, G.edgeMultiplicity u v ≤ 1 := by
  classical
  constructor
  · rintro ⟨hloop, hinj⟩
    refine ⟨hloop, fun u v ↦ ?_⟩
    rw [edgeMultiplicity_def, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact hinj (he₁.trans he₂.symm)
  · rintro ⟨hloop, hmult⟩
    refine ⟨hloop, fun e₁ e₂ heq ↦ ?_⟩
    rcases G.exists_isLink e₁ with ⟨u, v, huv⟩
    have hcard := hmult u v
    rw [edgeMultiplicity_def, Finset.card_le_one] at hcard
    have h1 : e₁ ∈ Finset.univ.filter (fun e : E ↦ G.ends e = s(u, v)) := by
      simp [huv.ends_eq]
    have h2 : e₂ ∈ Finset.univ.filter (fun e : E ↦ G.ends e = s(u, v)) := by
      simp [← heq, huv.ends_eq]
    exact hcard e₁ h1 e₂ h2

theorem edgeMultiplicity_ofSimpleGraph (H : SimpleGraph V) [Fintype H.edgeSet]
    [DecidableRel H.Adj] (u v : V) :
    (ofSimpleGraph H).edgeMultiplicity u v = if H.Adj u v then 1 else 0 := by
  classical
  rw [edgeMultiplicity_def]
  by_cases huv : H.Adj u v
  · have hmem : s(u, v) ∈ H.edgeSet := H.mem_edgeSet.2 huv
    have hfilt : (Finset.univ.filter (fun e : H.edgeSet ↦ (ofSimpleGraph H).ends e = s(u, v))) =
        {⟨s(u, v), hmem⟩} := by
      ext ⟨e, he⟩
      simp [ofSimpleGraph_ends]
    rw [hfilt, Finset.card_singleton]
    simp [huv]
  · have hfilt : (Finset.univ.filter (fun e : H.edgeSet ↦ (ofSimpleGraph H).ends e = s(u, v))) =
        ∅ := by
      ext ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        ofSimpleGraph_ends]
      intro hEq
      exact huv (H.mem_edgeSet.1 (hEq ▸ he))
    rw [hfilt, Finset.card_empty]
    simp [huv]

/-- The incidence multiplicity of edge `e` at vertex `v`: `2` if `e` is a self-loop at `v`, `1` if
`e` is a non-loop edge incident to `v`, and `0` otherwise. -/
noncomputable def edgeIncidenceCount (G : Multigraph V E) (v : V) (e : E) : ℕ := by
  classical
  exact Sym2.lift ⟨fun a b ↦ (if a = v then 1 else 0) + (if b = v then 1 else 0),
    fun a b ↦ add_comm _ _⟩ (G.ends e)

theorem edgeIncidenceCount_of_isLink [DecidableEq V] (G : Multigraph V E) {e : E} {u w : V}
    (h : G.IsLink e u w) (v : V) :
    G.edgeIncidenceCount v e = (if u = v then 1 else 0) + (if w = v then 1 else 0) := by
  classical
  simp only [edgeIncidenceCount, h.ends_eq]
  rw [Sym2.lift_mk]
  dsimp only
  congr 1 <;> split_ifs <;> rfl

theorem edgeIncidenceCount_def [DecidableEq V] (G : Multigraph V E) (v : V) (e : E) :
    G.edgeIncidenceCount v e =
      if G.ends e = s(v, v) then 2 else if v ∈ G.ends e then 1 else 0 := by
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  rw [G.edgeIncidenceCount_of_isLink hab v, hab.ends_eq]
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb; simp
  · subst ha; simp [hb]
  · subst hb; simp [ha]
  · have hmem : v ∉ s(a, b) := by simp [Sym2.mem_iff, Ne.symm ha, Ne.symm hb]
    have hneq : s(a, b) ≠ s(v, v) := by
      intro hEq
      exact ha ((Sym2.eq_iff.1 hEq).elim And.left And.left)
    simp [ha, hb, hmem, hneq]

theorem edgeIncidenceCount_eq_two_iff (G : Multigraph V E) {v : V} {e : E} :
    G.edgeIncidenceCount v e = 2 ↔ G.ends e = s(v, v) := by
  classical
  rw [edgeIncidenceCount_def]
  split_ifs with h1 h2 <;> simp [h1]

theorem edgeIncidenceCount_eq_one_iff (G : Multigraph V E) {v : V} {e : E} :
    G.edgeIncidenceCount v e = 1 ↔ v ∈ G.ends e ∧ G.ends e ≠ s(v, v) := by
  classical
  rw [edgeIncidenceCount_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · simp [h1, h2]

theorem edgeIncidenceCount_eq_zero_iff (G : Multigraph V E) {v : V} {e : E} :
    G.edgeIncidenceCount v e = 0 ↔ v ∉ G.ends e := by
  classical
  rw [edgeIncidenceCount_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h2]

theorem edgeIncidenceCount_pos_iff (G : Multigraph V E) {v : V} {e : E} :
    0 < G.edgeIncidenceCount v e ↔ v ∈ G.ends e := by
  rw [Nat.pos_iff_ne_zero, ne_eq, edgeIncidenceCount_eq_zero_iff, not_not]

theorem edgeIncidenceCount_le_two (G : Multigraph V E) (v : V) (e : E) :
    G.edgeIncidenceCount v e ≤ 2 := by
  classical
  rw [edgeIncidenceCount_def]
  split_ifs <;> omega

theorem sum_edgeIncidenceCount_eq_two [Fintype V] (G : Multigraph V E) (e : E) :
    ∑ v : V, G.edgeIncidenceCount v e = 2 := by
  classical
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  simp_rw [G.edgeIncidenceCount_of_isLink hab]
  rw [Finset.sum_add_distrib]
  simp

/-- The degree of a vertex `v` in a finite-edge multigraph `G`, counting each incident non-loop
edge once and each self-loop at `v` twice. -/
noncomputable def vertexDegree [Fintype E] (G : Multigraph V E) (v : V) : ℕ :=
  ∑ e : E, G.edgeIncidenceCount v e

theorem vertexDegree_def [Fintype E] (G : Multigraph V E) (v : V) :
    G.vertexDegree v = ∑ e : E, G.edgeIncidenceCount v e := by
  rfl

theorem vertexDegree_eq_zero_iff_isIsolated [Fintype E] (G : Multigraph V E) {v : V} :
    G.vertexDegree v = 0 ↔ G.IsIsolated v := by
  rw [vertexDegree_def, Finset.sum_eq_zero_iff]
  simp [edgeIncidenceCount_eq_zero_iff, isIsolated_iff]

theorem vertexDegree_pos_iff [Fintype E] (G : Multigraph V E) {v : V} :
    0 < G.vertexDegree v ↔ ¬ G.IsIsolated v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, vertexDegree_eq_zero_iff_isIsolated]

theorem vertexDegree_eq_card_nonloop_add_two_mul_card_loop [Fintype E] [DecidableEq V]
    (G : Multigraph V E) (v : V) :
    G.vertexDegree v =
      (Finset.univ.filter (fun e : E ↦ v ∈ G.ends e ∧ G.ends e ≠ s(v, v))).card +
        2 * (Finset.univ.filter (fun e : E ↦ G.ends e = s(v, v))).card := by
  classical
  rw [vertexDegree_def]
  simp_rw [edgeIncidenceCount_def]
  have h1 : ∀ e : E,
      (if G.ends e = s(v, v) then (2 : ℕ) else if v ∈ G.ends e then 1 else 0) =
      (if v ∈ G.ends e ∧ G.ends e ≠ s(v, v) then 1 else 0) +
        (if G.ends e = s(v, v) then 2 else 0) := by
    intro e
    by_cases hloop : G.ends e = s(v, v)
    · simp [hloop]
    · by_cases hmem : v ∈ G.ends e <;> simp [hloop, hmem]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_comm, Nat.cast_id]

/-- Vertex degree equals the sum of incident edge multiplicities, counting self-loops twice. -/
theorem vertexDegree_eq_sum_edgeMultiplicity [Fintype V] [Fintype E] (G : Multigraph V E) (v : V) :
    G.vertexDegree v = (∑ w : V, G.edgeMultiplicity v w) + G.edgeMultiplicity v v := by
  classical
  simp_rw [edgeMultiplicity_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [← Finset.sum_add_distrib, vertexDegree_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  rw [G.edgeIncidenceCount_of_isLink hab v, hab.ends_eq]
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb
    simp
  · subst ha
    have hne : s(a, b) ≠ s(a, a) := by
      intro hEq
      exact hb (Sym2.congr_right.1 hEq)
    simp [hb, hne]
  · subst hb
    have hne : s(a, b) ≠ s(b, b) := by
      intro hEq
      exact ha (Sym2.congr_left.1 hEq)
    have hswap : ∀ w : V, s(a, b) = s(b, w) ↔ w = a := by
      intro w
      rw [Sym2.eq_swap (a := a) (b := b), Sym2.congr_right, eq_comm]
    simp [ha, hne, hswap]
  · have hne : s(a, b) ≠ s(v, v) := by
      intro hEq
      exact ha ((Sym2.eq_iff.1 hEq).elim And.left And.left)
    have hzero : ∀ w : V, s(a, b) ≠ s(v, w) := by
      intro w hEq
      rcases Sym2.eq_iff.1 hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ha rfl
      · exact hb rfl
    simp [ha, hb, hne, hzero]

theorem vertexDegree_eq_sum_edgeMultiplicity_of_isLoopless [Fintype V] [Fintype E]
    (G : Multigraph V E) (hG : G.IsLoopless) (v : V) :
    G.vertexDegree v = ∑ w : V, G.edgeMultiplicity v w := by
  rw [vertexDegree_eq_sum_edgeMultiplicity,
    (isLoopless_iff_edgeMultiplicity_self_eq_zero G).1 hG v, add_zero]

theorem vertexDegree_ofSimpleGraph [Fintype V] (H : SimpleGraph V) [Fintype H.edgeSet]
    [DecidableRel H.Adj] (v : V) :
    (ofSimpleGraph H).vertexDegree v = H.degree v := by
  rw [vertexDegree_eq_sum_edgeMultiplicity_of_isLoopless _ (ofSimpleGraph_isLoopless H)]
  simp_rw [edgeMultiplicity_ofSimpleGraph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- The finite handshaking theorem for multigraphs (with loops counted twice): the sum of all
vertex degrees equals twice the number of edges. -/
theorem handshaking_sum_degree [Fintype V] [Fintype E] (G : Multigraph V E) :
    ∑ v : V, G.vertexDegree v = 2 * Fintype.card E := by
  simp_rw [vertexDegree_def]
  rw [Finset.sum_comm]
  simp_rw [sum_edgeIncidenceCount_eq_two]
  simp [mul_comm]

/-- In any finite multigraph, the number of vertices of odd degree is even. -/
theorem even_card_oddDegreeVertices [Fintype V] [Fintype E] (G : Multigraph V E) :
    Even (Finset.univ.filter (fun v : V ↦ Odd (G.vertexDegree v))).card := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hcast : ((∑ v : V, G.vertexDegree v : ℕ) : ZMod 2) = 0 := by
    rw [handshaking_sum_degree, Nat.cast_mul, Nat.cast_ofNat, htwo, zero_mul]
  have hsum : ((∑ v : V, G.vertexDegree v : ℕ) : ZMod 2) =
      ((Finset.univ.filter (fun v : V ↦ Odd (G.vertexDegree v))).card : ZMod 2) := by
    rw [Nat.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hodd : Odd (G.vertexDegree v)
    · rcases hodd with ⟨k, hk⟩
      simp [hk, htwo]
    · have heven : Even (G.vertexDegree v) := Nat.not_odd_iff_even.1 hodd
      rcases heven with ⟨k, hk⟩
      simp [hk, ← two_mul, htwo]
  rw [hsum, ZMod.natCast_eq_zero_iff] at hcast
  exact even_iff_two_dvd.2 hcast

end MultiplicityAndDegree

section Morphisms

variable {V : Type u} {E : Type v} {W : Type u'} {F : Type v'} {U : Type u''} {K : Type v''}

/-- A homomorphism of edge-indexed multigraphs from `G` to `H`, consisting of maps on vertices and
edges preserving endpoint pairs. -/
@[ext]
structure Hom (G : Multigraph V E) (H : Multigraph W F) : Type (max u v u' v') where
  /-- The map on vertices. -/
  toVertex : V → W
  /-- The map on edges. -/
  toEdge : E → F
  /-- Endpoint preservation. -/
  map_ends : ∀ e : E, H.ends (toEdge e) = (G.ends e).map toVertex

namespace Hom

/-- The identity multigraph homomorphism. -/
def id (G : Multigraph V E) : Hom G G where
  toVertex := _root_.id
  toEdge := _root_.id
  map_ends e := by simp

/-- Composition of multigraph homomorphisms. -/
def comp {G : Multigraph V E} {H : Multigraph W F} {M : Multigraph U K}
    (g : Hom H M) (f : Hom G H) : Hom G M where
  toVertex := g.toVertex ∘ f.toVertex
  toEdge := g.toEdge ∘ f.toEdge
  map_ends e := by simp [g.map_ends, f.map_ends, Sym2.map_map]

@[simp, grind =]
theorem id_toVertex (G : Multigraph V E) (x : V) : (id G).toVertex x = x := by
  rfl

@[simp, grind =]
theorem id_toEdge (G : Multigraph V E) (e : E) : (id G).toEdge e = e := by
  rfl

@[simp, grind =]
theorem comp_toVertex {G : Multigraph V E} {H : Multigraph W F} {M : Multigraph U K}
    (g : Hom H M) (f : Hom G H) (x : V) : (g.comp f).toVertex x = g.toVertex (f.toVertex x) := by
  rfl

@[simp, grind =]
theorem comp_toEdge {G : Multigraph V E} {H : Multigraph W F} {M : Multigraph U K}
    (g : Hom H M) (f : Hom G H) (e : E) : (g.comp f).toEdge e = g.toEdge (f.toEdge e) := by
  rfl

theorem map_isLink {G : Multigraph V E} {H : Multigraph W F} (f : Hom G H) {e : E} {x y : V}
    (h : G.IsLink e x y) : H.IsLink (f.toEdge e) (f.toVertex x) (f.toVertex y) := by
  simp [IsLink, f.map_ends, h.ends_eq]

theorem map_inc {G : Multigraph V E} {H : Multigraph W F} (f : Hom G H) {e : E} {x : V}
    (h : G.Inc e x) : H.Inc (f.toEdge e) (f.toVertex x) := by
  rw [inc_iff, f.map_ends, Sym2.mem_map]
  exact ⟨x, h, rfl⟩

theorem map_isLoop {G : Multigraph V E} {H : Multigraph W F} (f : Hom G H) {e : E}
    (h : G.IsLoop e) : H.IsLoop (f.toEdge e) := by
  rcases (G.isLoop_iff_exists).1 h with ⟨x, hx⟩
  exact H.isLoop_of_isLink_self (f.map_isLink hx)

end Hom

/-- An isomorphism of edge-indexed multigraphs from `G` to `H`, consisting of bijections on
vertices and edges preserving endpoint pairs. -/
@[ext]
structure Iso (G : Multigraph V E) (H : Multigraph W F) : Type (max u v u' v') where
  /-- The bijection on vertices. -/
  vertexEquiv : V ≃ W
  /-- The bijection on edges. -/
  edgeEquiv : E ≃ F
  /-- Endpoint preservation. -/
  map_ends : ∀ e : E, H.ends (edgeEquiv e) = (G.ends e).map vertexEquiv

namespace Iso

/-- View a multigraph isomorphism as a homomorphism. -/
def toHom {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) : Hom G H where
  toVertex := φ.vertexEquiv
  toEdge := φ.edgeEquiv
  map_ends := φ.map_ends

/-- The identity isomorphism of a multigraph. -/
def refl (G : Multigraph V E) : Iso G G where
  vertexEquiv := Equiv.refl V
  edgeEquiv := Equiv.refl E
  map_ends e := by simp

/-- The inverse of a multigraph isomorphism. -/
def symm {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) : Iso H G where
  vertexEquiv := φ.vertexEquiv.symm
  edgeEquiv := φ.edgeEquiv.symm
  map_ends f := by
    have h := congrArg (Sym2.map φ.vertexEquiv.symm) (φ.map_ends (φ.edgeEquiv.symm f))
    simpa [Sym2.map_map] using h.symm

/-- Transitivity (composition) of multigraph isomorphisms. -/
def trans {G : Multigraph V E} {H : Multigraph W F} {M : Multigraph U K}
    (φ : Iso G H) (ψ : Iso H M) : Iso G M where
  vertexEquiv := φ.vertexEquiv.trans ψ.vertexEquiv
  edgeEquiv := φ.edgeEquiv.trans ψ.edgeEquiv
  map_ends e := by
    simp [ψ.map_ends, φ.map_ends, Sym2.map_map]

@[simp, grind =]
theorem refl_vertexEquiv (G : Multigraph V E) : (refl G).vertexEquiv = Equiv.refl V := by
  rfl

@[simp, grind =]
theorem refl_edgeEquiv (G : Multigraph V E) : (refl G).edgeEquiv = Equiv.refl E := by
  rfl

@[simp, grind =]
theorem symm_vertexEquiv {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) :
    φ.symm.vertexEquiv = φ.vertexEquiv.symm := by
  rfl

@[simp, grind =]
theorem symm_edgeEquiv {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) :
    φ.symm.edgeEquiv = φ.edgeEquiv.symm := by
  rfl

@[simp, grind =]
theorem trans_vertexEquiv {G : Multigraph V E} {H : Multigraph W F} {M : Multigraph U K}
    (φ : Iso G H) (ψ : Iso H M) :
    (φ.trans ψ).vertexEquiv = φ.vertexEquiv.trans ψ.vertexEquiv := by
  rfl

@[simp, grind =]
theorem trans_edgeEquiv {G : Multigraph V E} {H : Multigraph W F} {M : Multigraph U K}
    (φ : Iso G H) (ψ : Iso H M) : (φ.trans ψ).edgeEquiv = φ.edgeEquiv.trans ψ.edgeEquiv := by
  rfl

theorem isLink_iff {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) {e : E} {x y : V} :
    H.IsLink (φ.edgeEquiv e) (φ.vertexEquiv x) (φ.vertexEquiv y) ↔ G.IsLink e x y := by
  constructor
  · intro h
    have h' := φ.symm.toHom.map_isLink h
    simpa [Iso.toHom] using h'
  · exact φ.toHom.map_isLink

theorem isLoop_iff {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) {e : E} :
    H.IsLoop (φ.edgeEquiv e) ↔ G.IsLoop e := by
  constructor
  · intro h
    have h' := φ.symm.toHom.map_isLoop h
    simpa [Iso.toHom] using h'
  · exact φ.toHom.map_isLoop

theorem isLoopless_iff {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) :
    G.IsLoopless ↔ H.IsLoopless := by
  constructor
  · intro hG f hf
    have h' := (φ.isLoop_iff (e := φ.edgeEquiv.symm f)).1 (by simpa using hf)
    exact hG (φ.edgeEquiv.symm f) h'
  · intro hH e he
    exact hH (φ.edgeEquiv e) ((φ.isLoop_iff).2 he)

theorem isSimpleMultigraph_iff {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) :
    G.IsSimpleMultigraph ↔ H.IsSimpleMultigraph := by
  rw [Multigraph.isSimpleMultigraph_iff, Multigraph.isSimpleMultigraph_iff, φ.isLoopless_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hG f₁ f₂ hEq
    have heq : (G.ends (φ.edgeEquiv.symm f₁)).map φ.vertexEquiv =
        (G.ends (φ.edgeEquiv.symm f₂)).map φ.vertexEquiv := by
      rw [← φ.map_ends, ← φ.map_ends]
      simpa using hEq
    have hmap : Function.Injective (Sym2.map φ.vertexEquiv) :=
      Sym2.map.injective φ.vertexEquiv.injective
    exact φ.edgeEquiv.symm.injective (hG (hmap heq))
  · intro hH e₁ e₂ hEq
    have heq : H.ends (φ.edgeEquiv e₁) = H.ends (φ.edgeEquiv e₂) := by
      rw [φ.map_ends, φ.map_ends, hEq]
    exact φ.edgeEquiv.injective (hH heq)

/-- A multigraph isomorphism preserves edge multiplicities. -/
theorem edgeMultiplicity_map [Fintype E] [Fintype F] {G : Multigraph V E} {H : Multigraph W F}
    (φ : Iso G H) (x y : V) :
    H.edgeMultiplicity (φ.vertexEquiv x) (φ.vertexEquiv y) = G.edgeMultiplicity x y := by
  classical
  simp only [edgeMultiplicity_def]
  refine Finset.card_bij (fun f _ ↦ φ.edgeEquiv.symm f) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact (φ.isLink_iff (e := φ.edgeEquiv.symm f)).1 (by simpa [IsLink] using hf)
  · intro f₁ _ f₂ _ hEq
    exact φ.edgeEquiv.symm.injective hEq
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨φ.edgeEquiv e, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (φ.isLink_iff).2 he

theorem edgeIncidenceCount_map {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H)
    (x : V) (e : E) :
    H.edgeIncidenceCount (φ.vertexEquiv x) (φ.edgeEquiv e) = G.edgeIncidenceCount x e := by
  classical
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  have hab' : H.IsLink (φ.edgeEquiv e) (φ.vertexEquiv a) (φ.vertexEquiv b) :=
    (φ.isLink_iff).2 hab
  rw [H.edgeIncidenceCount_of_isLink hab', G.edgeIncidenceCount_of_isLink hab]
  simp

/-- A multigraph isomorphism preserves vertex degrees. -/
theorem vertexDegree_map [Fintype E] [Fintype F] {G : Multigraph V E} {H : Multigraph W F}
    (φ : Iso G H) (x : V) :
    H.vertexDegree (φ.vertexEquiv x) = G.vertexDegree x := by
  simp only [vertexDegree_def]
  refine Fintype.sum_equiv φ.edgeEquiv.symm _ _ fun f ↦ ?_
  simpa using φ.edgeIncidenceCount_map x (φ.edgeEquiv.symm f)

/-- A multigraph isomorphism induces a simple-graph isomorphism between the underlying simple
graphs. -/
def toSimpleGraphIso {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) :
    G.toSimpleGraph ≃g H.toSimpleGraph where
  toEquiv := φ.vertexEquiv
  map_rel_iff' {x y} := by
    simp only [toSimpleGraph_adj, adj_iff]
    refine and_congr (not_congr φ.vertexEquiv.apply_eq_iff_eq) ?_
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨φ.edgeEquiv.symm f,
        (φ.isLink_iff (e := φ.edgeEquiv.symm f)).1 (by simpa [IsLink] using hf)⟩
    · rintro ⟨e, he⟩
      exact ⟨φ.edgeEquiv e, (φ.isLink_iff).2 he⟩

/-- Every simple multigraph is canonically isomorphic to `ofSimpleGraph G.toSimpleGraph`. -/
noncomputable def ofSimpleGraphToSimpleGraph {G : Multigraph V E} (hG : G.IsSimpleMultigraph) :
    Iso G (ofSimpleGraph G.toSimpleGraph) := by
  have hmem : ∀ e : E, G.ends e ∈ G.toSimpleGraph.edgeSet := by
    intro e
    rcases G.exists_isLink e with ⟨a, b, hab⟩
    rw [hab.ends_eq, SimpleGraph.mem_edgeSet, toSimpleGraph_adj, adj_iff]
    exact ⟨hG.isLoopless.ne_of_isLink hab, e, hab⟩
  have hbij : Function.Bijective (fun e : E ↦ (⟨G.ends e, hmem e⟩ : G.toSimpleGraph.edgeSet)) := by
    refine ⟨fun e₁ e₂ h ↦ hG.injective_ends (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, toSimpleGraph_adj, adj_iff] at hp
      rcases hp.2 with ⟨e, he⟩
      exact ⟨e, Subtype.ext he⟩
  exact
    { vertexEquiv := Equiv.refl V
      edgeEquiv := Equiv.ofBijective _ hbij
      map_ends := fun e ↦ by simp [ofSimpleGraph_ends] }

end Iso

end Morphisms

section Operations

variable {V : Type u} {E : Type v} {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'}

/-- Delete a set of edges `S : Set E` from `G`, keeping the same vertex set and the remaining edges
`{e : E // e ∉ S}`. -/
def deleteEdges (G : Multigraph V E) (S : Set E) : Multigraph V {e : E // e ∉ S} where
  ends e := G.ends e.val

@[simp, grind =]
theorem deleteEdges_ends (G : Multigraph V E) (S : Set E) (e : {e : E // e ∉ S}) :
    (G.deleteEdges S).ends e = G.ends e.val := by
  rfl

theorem deleteEdges_isLink_iff (G : Multigraph V E) (S : Set E) {e : {e : E // e ∉ S}} {u v : V} :
    (G.deleteEdges S).IsLink e u v ↔ G.IsLink e.val u v := by
  rfl

theorem deleteEdges_isLoopless (G : Multigraph V E) (S : Set E) (hG : G.IsLoopless) :
    (G.deleteEdges S).IsLoopless :=
  fun e he ↦ hG e.val he

theorem deleteEdges_isSimpleMultigraph (G : Multigraph V E) (S : Set E)
    (hG : G.IsSimpleMultigraph) :
    (G.deleteEdges S).IsSimpleMultigraph :=
  ⟨G.deleteEdges_isLoopless S hG.1, fun _ _ h ↦ Subtype.ext (hG.2 h)⟩

theorem deleteEdges_edgeIncidenceCount (G : Multigraph V E) (S : Set E) (v : V)
    (e : {e : E // e ∉ S}) :
    (G.deleteEdges S).edgeIncidenceCount v e = G.edgeIncidenceCount v e.val := by
  classical
  simp [edgeIncidenceCount_def]

theorem deleteEdges_vertexDegree_add [Fintype E] (G : Multigraph V E) (S : Set E)
    [Fintype {e : E // e ∉ S}] [DecidablePred (· ∈ S)] (v : V) :
    (G.deleteEdges S).vertexDegree v +
        ∑ e ∈ Finset.univ.filter (· ∈ S), G.edgeIncidenceCount v e =
      G.vertexDegree v := by
  classical
  rw [vertexDegree_def, vertexDegree_def]
  simp_rw [deleteEdges_edgeIncidenceCount]
  have hpart : ∑ e : {e : E // e ∉ S}, G.edgeIncidenceCount v e.val =
      ∑ e ∈ Finset.univ.filter (· ∉ S), G.edgeIncidenceCount v e := by
    refine Finset.sum_bij (fun e _ ↦ e.val) ?_ ?_ ?_ ?_
    · intro e _; simp [e.property]
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hpart, add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) _

theorem deleteEdges_vertexDegree_le [Fintype E] (G : Multigraph V E) (S : Set E)
    [Fintype {e : E // e ∉ S}] (v : V) :
    (G.deleteEdges S).vertexDegree v ≤ G.vertexDegree v := by
  classical
  have h := G.deleteEdges_vertexDegree_add S v
  omega

theorem deleteEdges_singleton_vertexDegree [Fintype E] (G : Multigraph V E) (e₀ : E)
    [Fintype {e : E // e ∉ ({e₀} : Set E)}] (v : V) :
    (G.deleteEdges {e₀}).vertexDegree v + G.edgeIncidenceCount v e₀ = G.vertexDegree v := by
  classical
  have h := G.deleteEdges_vertexDegree_add ({e₀} : Set E) v
  have hfilt : Finset.univ.filter (· ∈ ({e₀} : Set E)) = {e₀} := by
    ext e; simp
  rw [hfilt, Finset.sum_singleton] at h
  exact h

/-- Delete a set of vertices `S : Set V` from `G`, retaining vertices outside `S` and all edges
whose endpoints both lie outside `S`. -/
def deleteVertices (G : Multigraph V E) (S : Set V) :
    Multigraph {v : V // v ∉ S} {e : E // ∀ v ∈ G.ends e, v ∉ S} where
  ends e := Sym2.pmap (fun v hv ↦ ⟨v, hv⟩) (G.ends e.val) e.property

@[simp, grind =]
theorem deleteVertices_ends_map (G : Multigraph V E) (S : Set V)
    (e : {e : E // ∀ v ∈ G.ends e, v ∉ S}) :
    ((G.deleteVertices S).ends e).map Subtype.val = G.ends e.val := by
  rcases e with ⟨e, he⟩
  change Sym2.map Subtype.val (Sym2.pmap (fun v hv ↦ ⟨v, hv⟩) (G.ends e) he) = G.ends e
  have hpmap : ∀ (p : Sym2 V) (hp : ∀ v ∈ p, v ∉ S),
      Sym2.map Subtype.val (Sym2.pmap (fun v hv ↦ (⟨v, hv⟩ : {v : V // v ∉ S})) p hp) = p := by
    intro p
    induction p using Sym2.ind with
    | _ a b =>
      intro hp
      rfl
  exact hpmap (G.ends e) he

theorem deleteVertices_isLink_iff (G : Multigraph V E) (S : Set V)
    (e : {e : E // ∀ v ∈ G.ends e, v ∉ S}) (u w : {v : V // v ∉ S}) :
    (G.deleteVertices S).IsLink e u w ↔ G.IsLink e.val u.val w.val := by
  constructor
  · intro h
    have hmap := congrArg (Sym2.map Subtype.val) h
    simpa [IsLink, deleteVertices_ends_map] using hmap
  · intro h
    have hinj : Function.Injective (Sym2.map (Subtype.val : {v : V // v ∉ S} → V)) :=
      Sym2.map.injective Subtype.val_injective
    apply hinj
    simpa [IsLink, deleteVertices_ends_map] using h

/-- The disjoint union of two edge-indexed multigraphs. -/
def disjointUnion (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) :
    Multigraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  ends
    | Sum.inl e₁ => (G₁.ends e₁).map Sum.inl
    | Sum.inr e₂ => (G₂.ends e₂).map Sum.inr

@[simp, grind =]
theorem disjointUnion_ends_inl (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) (e₁ : E₁) :
    (disjointUnion G₁ G₂).ends (Sum.inl e₁) = (G₁.ends e₁).map Sum.inl := by
  rfl

@[simp, grind =]
theorem disjointUnion_ends_inr (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) (e₂ : E₂) :
    (disjointUnion G₁ G₂).ends (Sum.inr e₂) = (G₂.ends e₂).map Sum.inr := by
  rfl

private theorem isDiag_map_iff_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (p : Sym2 α) :
    (p.map f).IsDiag ↔ p.IsDiag := by
  induction p using Sym2.ind with
  | _ a b =>
    simp [Sym2.mk_isDiag_iff, hf.eq_iff]

theorem disjointUnion_isLoopless_iff (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) :
    (disjointUnion G₁ G₂).IsLoopless ↔ G₁.IsLoopless ∧ G₂.IsLoopless := by
  simp only [isLoopless_iff, Sum.forall, disjointUnion_ends_inl, disjointUnion_ends_inr,
    isDiag_map_iff_of_injective Sum.inl_injective, isDiag_map_iff_of_injective Sum.inr_injective]

theorem disjointUnion_vertexDegree_inl [Fintype E₁] [Fintype E₂]
    (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) (v : V₁) :
    (disjointUnion G₁ G₂).vertexDegree (Sum.inl v) = G₁.vertexDegree v := by
  classical
  rw [vertexDegree_def, vertexDegree_def, Fintype.sum_sum_type]
  have h1 : ∀ e₁ : E₁,
      (disjointUnion G₁ G₂).edgeIncidenceCount (Sum.inl v) (Sum.inl e₁) =
        G₁.edgeIncidenceCount v e₁ := by
    intro e₁
    rcases G₁.exists_isLink e₁ with ⟨a, b, hab⟩
    have hab' : (disjointUnion G₁ G₂).IsLink (Sum.inl e₁) (Sum.inl a) (Sum.inl b) := by
      simp [IsLink, hab.ends_eq]
    rw [(disjointUnion G₁ G₂).edgeIncidenceCount_of_isLink hab',
      G₁.edgeIncidenceCount_of_isLink hab]
    simp
  have h2 : ∀ e₂ : E₂,
      (disjointUnion G₁ G₂).edgeIncidenceCount (Sum.inl v) (Sum.inr e₂) = 0 := by
    intro e₂
    rw [edgeIncidenceCount_eq_zero_iff, disjointUnion_ends_inr]
    simp
  simp [h1, h2]

theorem disjointUnion_vertexDegree_inr [Fintype E₁] [Fintype E₂]
    (G₁ : Multigraph V₁ E₁) (G₂ : Multigraph V₂ E₂) (v : V₂) :
    (disjointUnion G₁ G₂).vertexDegree (Sum.inr v) = G₂.vertexDegree v := by
  classical
  rw [vertexDegree_def, vertexDegree_def, Fintype.sum_sum_type]
  have h1 : ∀ e₁ : E₁,
      (disjointUnion G₁ G₂).edgeIncidenceCount (Sum.inr v) (Sum.inl e₁) = 0 := by
    intro e₁
    rw [edgeIncidenceCount_eq_zero_iff, disjointUnion_ends_inl]
    simp
  have h2 : ∀ e₂ : E₂,
      (disjointUnion G₁ G₂).edgeIncidenceCount (Sum.inr v) (Sum.inr e₂) =
        G₂.edgeIncidenceCount v e₂ := by
    intro e₂
    rcases G₂.exists_isLink e₂ with ⟨a, b, hab⟩
    have hab' : (disjointUnion G₁ G₂).IsLink (Sum.inr e₂) (Sum.inr a) (Sum.inr b) := by
      simp [IsLink, hab.ends_eq]
    rw [(disjointUnion G₁ G₂).edgeIncidenceCount_of_isLink hab',
      G₂.edgeIncidenceCount_of_isLink hab]
    simp
  simp [h1, h2]

/-- The vertex equivalence relation identifying the two endpoints of edge `e₀` in `G`. -/
def contractSetoid (G : Multigraph V E) (e₀ : E) : Setoid V where
  r u v := u = v ∨ G.ends e₀ = s(u, v)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro u v (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (by simpa [Sym2.eq_swap] using h)
      trans := by
        rintro u v w (rfl | h₁) (rfl | h₂)
        · exact Or.inl rfl
        · exact Or.inr h₂
        · exact Or.inr h₁
        · have heq : s(u, v) = s(v, w) := h₁.symm.trans h₂
          rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inl rfl }

@[simp]
theorem contractSetoid_rel (G : Multigraph V E) (e₀ : E) {u v : V} :
    (G.contractSetoid e₀).r u v ↔ u = v ∨ G.ends e₀ = s(u, v) := by
  rfl

theorem contractQuotient_mk_eq_iff (G : Multigraph V E) (e₀ : E) {u v : V} :
    Quotient.mk (G.contractSetoid e₀) u = Quotient.mk (G.contractSetoid e₀) v ↔
      u = v ∨ G.ends e₀ = s(u, v) :=
  Quotient.eq (r := G.contractSetoid e₀)

/-- Contract edge `e₀` in `G`, identifying the endpoints of `e₀` via `G.contractSetoid e₀` and
retaining the full non-contracted edge set `{e : E // e ≠ e₀}`. Parallel edges to `e₀` become
self-loops at the contracted vertex. -/
def contractEdge (G : Multigraph V E) (e₀ : E) :
    Multigraph (Quotient (G.contractSetoid e₀)) {e : E // e ≠ e₀} where
  ends e := (G.ends e.val).map (Quotient.mk (G.contractSetoid e₀))

@[simp, grind =]
theorem contractEdge_ends (G : Multigraph V E) (e₀ : E) (e : {e : E // e ≠ e₀}) :
    (G.contractEdge e₀).ends e = (G.ends e.val).map (Quotient.mk (G.contractSetoid e₀)) := by
  rfl

/-- Contracting an edge removes exactly one edge from a finite edge set. -/
theorem contractEdge_card_edges [Fintype E] [DecidableEq E] (_G : Multigraph V E) (e₀ : E) :
    Fintype.card {e : E // e ≠ e₀} + 1 = Fintype.card E := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e₀⟩
  omega

/-- Contracting an edge `e₀` preserves the degree of every vertex not incident to `e₀`. -/
theorem contractEdge_vertexDegree_of_not_mem [Fintype E] [DecidableEq E] (G : Multigraph V E)
    (e₀ : E) {w : V} (hw : w ∉ G.ends e₀) :
    (G.contractEdge e₀).vertexDegree (Quotient.mk (G.contractSetoid e₀) w) = G.vertexDegree w := by
  classical
  have hq : ∀ x : V, Quotient.mk (G.contractSetoid e₀) x = Quotient.mk (G.contractSetoid e₀) w ↔
      x = w := by
    intro x
    rw [contractQuotient_mk_eq_iff]
    refine ⟨fun h ↦ h.elim _root_.id fun hEq ↦ ?_, Or.inl⟩
    exact False.elim (hw (hEq ▸ Sym2.mem_mk_right x w))
  have hinc : ∀ e : {e : E // e ≠ e₀},
      (G.contractEdge e₀).edgeIncidenceCount (Quotient.mk (G.contractSetoid e₀) w) e =
        G.edgeIncidenceCount w e.val := by
    intro e
    rcases G.exists_isLink e.val with ⟨a, b, hab⟩
    have hab' : (G.contractEdge e₀).IsLink e
        (Quotient.mk (G.contractSetoid e₀) a) (Quotient.mk (G.contractSetoid e₀) b) := by
      simp [IsLink, hab.ends_eq]
    rw [(G.contractEdge e₀).edgeIncidenceCount_of_isLink hab', G.edgeIncidenceCount_of_isLink hab]
    simp [hq]
  have hzero : G.edgeIncidenceCount w e₀ = 0 := (G.edgeIncidenceCount_eq_zero_iff).2 hw
  have hdel := G.deleteEdges_singleton_vertexDegree e₀ w
  rw [hzero, add_zero] at hdel
  rw [← hdel, vertexDegree_def, vertexDegree_def]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e ↦ by simp) _ _ fun e ↦ ?_
  simpa [deleteEdges_edgeIncidenceCount] using hinc e

/-- Contracting a non-loop edge `e₀` linking distinct vertices `u ≠ v` yields a merged vertex of
degree `deg(u) + deg(v) - 2`. -/
theorem contractEdge_vertexDegree_contracted [Fintype E] [DecidableEq E] (G : Multigraph V E)
    {e₀ : E} {u v : V} (hlink : G.IsLink e₀ u v) (hne : u ≠ v) :
    (G.contractEdge e₀).vertexDegree (Quotient.mk (G.contractSetoid e₀) u) + 2 =
      G.vertexDegree u + G.vertexDegree v := by
  classical
  have hq : ∀ x : V, Quotient.mk (G.contractSetoid e₀) x = Quotient.mk (G.contractSetoid e₀) u ↔
      x = u ∨ x = v := by
    intro x
    rw [contractQuotient_mk_eq_iff, hlink.ends_eq, Sym2.eq_iff]
    constructor
    · rintro (rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hinc : ∀ e : {e : E // e ≠ e₀},
      (G.contractEdge e₀).edgeIncidenceCount (Quotient.mk (G.contractSetoid e₀) u) e =
        G.edgeIncidenceCount u e.val + G.edgeIncidenceCount v e.val := by
    intro e
    rcases G.exists_isLink e.val with ⟨a, b, hab⟩
    have hab' : (G.contractEdge e₀).IsLink e
        (Quotient.mk (G.contractSetoid e₀) a) (Quotient.mk (G.contractSetoid e₀) b) := by
      simp [IsLink, hab.ends_eq]
    rw [(G.contractEdge e₀).edgeIncidenceCount_of_isLink hab',
      G.edgeIncidenceCount_of_isLink hab u, G.edgeIncidenceCount_of_isLink hab v]
    have hsplit : ∀ x : V, (if x = u ∨ x = v then (1 : ℕ) else 0) =
        (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
      intro x
      by_cases hxu : x = u
      · subst hxu; simp [hne]
      · by_cases hxv : x = v
        · subst hxv; simp [hne.symm]
        · simp [hxu, hxv]
    simp only [hq, hsplit]
    omega
  have hu0 : G.edgeIncidenceCount u e₀ = 1 := by
    rw [G.edgeIncidenceCount_of_isLink hlink u]
    simp [hne.symm]
  have hv0 : G.edgeIncidenceCount v e₀ = 1 := by
    rw [G.edgeIncidenceCount_of_isLink hlink v]
    simp [hne]
  have hdelu := G.deleteEdges_singleton_vertexDegree e₀ u
  have hdelv := G.deleteEdges_singleton_vertexDegree e₀ v
  rw [hu0] at hdelu
  rw [hv0] at hdelv
  have hsum : (G.contractEdge e₀).vertexDegree (Quotient.mk (G.contractSetoid e₀) u) =
      (G.deleteEdges {e₀}).vertexDegree u + (G.deleteEdges {e₀}).vertexDegree v := by
    rw [vertexDegree_def, vertexDegree_def, vertexDegree_def]
    have heq : ∑ e : {e : E // e ≠ e₀},
          (G.contractEdge e₀).edgeIncidenceCount (Quotient.mk (G.contractSetoid e₀) u) e =
        ∑ e : {e : E // e ≠ e₀}, (G.edgeIncidenceCount u e.val + G.edgeIncidenceCount v e.val) :=
      Finset.sum_congr rfl fun e _ ↦ hinc e
    rw [heq, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e ↦ by simp) _ _ fun e ↦ ?_
      simp [deleteEdges_edgeIncidenceCount]
    · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e ↦ by simp) _ _ fun e ↦ ?_
      simp [deleteEdges_edgeIncidenceCount]
  omega

end Operations

section LineAndIncidence

variable {V : Type u} {E : Type v} {W : Type u'} {F : Type v'}

/-- The line simple graph `L(G)` of a multigraph `G`, with vertex set `E` where two distinct edges
are adjacent iff they share at least one endpoint in `G`. -/
def lineGraph (G : Multigraph V E) : SimpleGraph E where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hv ↦ ⟨hv.2, hv.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem lineGraph_adj (G : Multigraph V E) {e₁ e₂ : E} :
    G.lineGraph.Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ ∃ v : V, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂ := by
  rfl

/-- The multigraph line graph of `ofSimpleGraph H` coincides with `H.lineGraph`. -/
theorem lineGraph_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).lineGraph = H.lineGraph := by
  ext e₁ e₂
  simp [lineGraph_adj, SimpleGraph.lineGraph_adj_iff_exists, ofSimpleGraph_ends]

/-- A multigraph isomorphism induces a simple-graph isomorphism of line graphs. -/
def Iso.toLineGraphIso {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) :
    G.lineGraph ≃g H.lineGraph where
  toEquiv := φ.edgeEquiv
  map_rel_iff' {e₁ e₂} := by
    simp only [lineGraph_adj]
    refine and_congr (not_congr φ.edgeEquiv.apply_eq_iff_eq) ?_
    constructor
    · rintro ⟨w, hw₁, hw₂⟩
      refine ⟨φ.vertexEquiv.symm w, ?_, ?_⟩
      · have h1 := φ.symm.toHom.map_inc (e := φ.edgeEquiv e₁) (x := w) hw₁
        simpa [Iso.toHom] using h1
      · have h2 := φ.symm.toHom.map_inc (e := φ.edgeEquiv e₂) (x := w) hw₂
        simpa [Iso.toHom] using h2
    · rintro ⟨v, hv₁, hv₂⟩
      exact ⟨φ.vertexEquiv v, φ.toHom.map_inc hv₁, φ.toHom.map_inc hv₂⟩

/-- The bipartite incidence (subdivision) simple graph `I(G)` of a multigraph `G` on vertex set
`V ⊕ E`, joining `Sum.inl v` and `Sum.inr e` iff `v ∈ G.ends e`. -/
def incidenceGraph (G : Multigraph V E) : SimpleGraph (V ⊕ E) where
  Adj x y :=
    (∃ v e, x = Sum.inl v ∧ y = Sum.inr e ∧ v ∈ G.ends e) ∨
      (∃ v e, x = Sum.inr e ∧ y = Sum.inl v ∧ v ∈ G.ends e)
  symm := ⟨by
    rintro x y (⟨v, e, hx, hy, hv⟩ | ⟨v, e, hx, hy, hv⟩)
    · exact Or.inr ⟨v, e, hy, hx, hv⟩
    · exact Or.inl ⟨v, e, hy, hx, hv⟩⟩
  loopless := ⟨by
    rintro x (⟨v, e, hx, hy, _⟩ | ⟨v, e, hx, hy, _⟩)
    · exact Sum.inl_ne_inr (hx.symm.trans hy)
    · exact Sum.inr_ne_inl (hx.symm.trans hy)⟩

@[simp, grind =]
theorem incidenceGraph_adj_inl_inr (G : Multigraph V E) (v : V) (e : E) :
    G.incidenceGraph.Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ G.ends e := by
  simp [incidenceGraph]

@[simp, grind =]
theorem incidenceGraph_adj_inr_inl (G : Multigraph V E) (e : E) (v : V) :
    G.incidenceGraph.Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ G.ends e := by
  simp [incidenceGraph]

@[simp]
theorem incidenceGraph_adj_inl_inl (G : Multigraph V E) (u v : V) :
    ¬ G.incidenceGraph.Adj (Sum.inl u) (Sum.inl v) := by
  simp [incidenceGraph]

@[simp]
theorem incidenceGraph_adj_inr_inr (G : Multigraph V E) (e₁ e₂ : E) :
    ¬ G.incidenceGraph.Adj (Sum.inr e₁) (Sum.inr e₂) := by
  simp [incidenceGraph]

/-- The incidence graph `I(G)` is canonically bipartite between `V` and `E`. -/
theorem incidenceGraph_isBipartiteWith (G : Multigraph V E) :
    G.incidenceGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.2 fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)
  mem_of_adj := by
    rintro x y (⟨v, e, rfl, rfl, _⟩ | ⟨v, e, rfl, rfl, _⟩)
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨e, rfl⟩⟩
    · exact Or.inr ⟨⟨e, rfl⟩, ⟨v, rfl⟩⟩

theorem incidenceGraph_isBipartite (G : Multigraph V E) : G.incidenceGraph.IsBipartite :=
  G.incidenceGraph_isBipartiteWith.isBipartite

/-- Every non-loop edge has degree `2` in the incidence graph `I(G)`. -/
theorem incidenceGraph_degree_inr_of_not_isLoop [Fintype V] [Fintype E]
    (G : Multigraph V E) [DecidableRel G.incidenceGraph.Adj] {e : E} (he : ¬ G.IsLoop e) :
    G.incidenceGraph.degree (Sum.inr e) = 2 := by
  classical
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  have hne : a ≠ b := by
    rintro rfl
    exact he (G.isLoop_of_isLink_self hab)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : G.incidenceGraph.neighborFinset (Sum.inr e) = {Sum.inl a, Sum.inl b} := by
    ext x
    cases x with
    | inl v =>
      simp [SimpleGraph.mem_neighborFinset, incidenceGraph_adj_inr_inl, hab.ends_eq]
    | inr e' =>
      simp [SimpleGraph.mem_neighborFinset]
  rw [hnb, Finset.card_pair (by simpa using hne)]

/-- Every self-loop edge has degree `1` in the incidence graph `I(G)`. -/
theorem incidenceGraph_degree_inr_of_isLoop [Fintype V] [Fintype E]
    (G : Multigraph V E) [DecidableRel G.incidenceGraph.Adj] {e : E} (he : G.IsLoop e) :
    G.incidenceGraph.degree (Sum.inr e) = 1 := by
  classical
  rcases (G.isLoop_iff_exists).1 he with ⟨v, hv⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : G.incidenceGraph.neighborFinset (Sum.inr e) = {Sum.inl v} := by
    ext x
    cases x with
    | inl u =>
      simp [SimpleGraph.mem_neighborFinset, hv, Sym2.mem_iff]
    | inr e' =>
      simp [SimpleGraph.mem_neighborFinset]
  rw [hnb, Finset.card_singleton]

/-- In a loopless finite multigraph, the incidence-graph degree of each vertex `v` equals
`G.vertexDegree v`. -/
theorem incidenceGraph_degree_inl_of_isLoopless [Fintype V] [Fintype E]
    (G : Multigraph V E) [DecidableRel G.incidenceGraph.Adj] (hG : G.IsLoopless) (v : V) :
    G.incidenceGraph.degree (Sum.inl v) = G.vertexDegree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, vertexDegree_def]
  have hinc : ∀ e : E, G.edgeIncidenceCount v e = if v ∈ G.ends e then 1 else 0 := by
    intro e
    rw [edgeIncidenceCount_def]
    have hnl : G.ends e ≠ s(v, v) := fun hEq ↦ hG e (G.isLoop_of_isLink_self hEq)
    simp [hnl]
  simp_rw [hinc]
  rw [Finset.sum_boole, Nat.cast_id]
  symm
  refine Finset.card_bij (fun e _ ↦ (Sum.inr e : V ⊕ E)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [SimpleGraph.mem_neighborFinset, he]
  · intro e₁ _ e₂ _ hEq
    exact Sum.inr.inj hEq
  · intro x hx
    cases x with
    | inl u =>
      simp [SimpleGraph.mem_neighborFinset] at hx
    | inr e =>
      simp only [SimpleGraph.mem_neighborFinset, incidenceGraph_adj_inl_inr] at hx
      exact ⟨e, by simp [hx], rfl⟩

/-- A multigraph isomorphism induces a simple-graph isomorphism of bipartite incidence graphs. -/
def Iso.toIncidenceGraphIso {G : Multigraph V E} {H : Multigraph W F} (φ : Iso G H) :
    G.incidenceGraph ≃g H.incidenceGraph where
  toEquiv := Equiv.sumCongr φ.vertexEquiv φ.edgeEquiv
  map_rel_iff' {x y} := by
    cases x with
    | inl v =>
      cases y with
      | inl u => simp
      | inr e =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, incidenceGraph_adj_inl_inr]
        constructor
        · intro h
          have h' := φ.symm.toHom.map_inc (e := φ.edgeEquiv e) (x := φ.vertexEquiv v) h
          simpa [Iso.toHom] using h'
        · exact fun h ↦ φ.toHom.map_inc h
    | inr e =>
      cases y with
      | inl v =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, incidenceGraph_adj_inr_inl]
        constructor
        · intro h
          have h' := φ.symm.toHom.map_inc (e := φ.edgeEquiv e) (x := φ.vertexEquiv v) h
          simpa [Iso.toHom] using h'
        · exact fun h ↦ φ.toHom.map_inc h
      | inr e' => simp

end LineAndIncidence

section Witnesses

/-- The 3-edge dipole (theta) multigraph on two vertices `Fin 2` with three parallel edges
`Fin 3`, providing a non-degenerate loopless non-simple witness. -/
def thetaMultigraph : Multigraph (Fin 2) (Fin 3) where
  ends _ := s((0 : Fin 2), (1 : Fin 2))

/-- The 2-loop bouquet multigraph on one vertex `Unit` with two self-loops `Fin 2`, providing a
non-degenerate loopy witness whose underlying simple graph is empty while its vertex has degree
`4`. -/
def bouquetMultigraph : Multigraph Unit (Fin 2) where
  ends _ := s((), ())

/-- A mixed multigraph on `Fin 2` with three edges: two parallel edges between `0` and `1` and one
self-loop at `0`. -/
def mixedMultigraph : Multigraph (Fin 2) (Fin 3) where
  ends e := if e = 0 then s((0 : Fin 2), (0 : Fin 2)) else s((0 : Fin 2), (1 : Fin 2))

@[simp, grind =]
theorem thetaMultigraph_ends (e : Fin 3) :
    thetaMultigraph.ends e = s((0 : Fin 2), (1 : Fin 2)) := by
  rfl

@[simp, grind =]
theorem bouquetMultigraph_ends (e : Fin 2) :
    bouquetMultigraph.ends e = s((), ()) := by
  rfl

@[simp, grind =]
theorem mixedMultigraph_ends (e : Fin 3) :
    mixedMultigraph.ends e =
      if e = 0 then s((0 : Fin 2), (0 : Fin 2)) else s((0 : Fin 2), (1 : Fin 2)) := by
  rfl

theorem thetaMultigraph_isLoopless : thetaMultigraph.IsLoopless := by
  intro e he
  simp [thetaMultigraph, IsLoop, Sym2.mk_isDiag_iff] at he

theorem thetaMultigraph_not_isSimpleMultigraph : ¬ thetaMultigraph.IsSimpleMultigraph := by
  intro h
  have h01 : (0 : Fin 3) = 1 := h.injective_ends rfl
  exact absurd h01 (by decide)

theorem thetaMultigraph_edgeMultiplicity :
    thetaMultigraph.edgeMultiplicity 0 1 = 3 := by
  classical
  rw [edgeMultiplicity_def]
  have h : Finset.univ.filter (fun e : Fin 3 ↦ thetaMultigraph.ends e = s((0 : Fin 2), 1)) =
      Finset.univ := by
    ext e; simp [thetaMultigraph]
  rw [h, Finset.card_univ, Fintype.card_fin]

theorem thetaMultigraph_vertexDegree (v : Fin 2) :
    thetaMultigraph.vertexDegree v = 3 := by
  classical
  rw [vertexDegree_def]
  fin_cases v <;>
    simp [thetaMultigraph, edgeIncidenceCount_def]

theorem bouquetMultigraph_not_isLoopless : ¬ bouquetMultigraph.IsLoopless := by
  intro h
  exact h 0 (by simp [bouquetMultigraph, IsLoop])

theorem bouquetMultigraph_vertexDegree :
    bouquetMultigraph.vertexDegree () = 4 := by
  classical
  rw [vertexDegree_def]
  simp [bouquetMultigraph, edgeIncidenceCount_def]

theorem bouquetMultigraph_toSimpleGraph :
    bouquetMultigraph.toSimpleGraph = ⊥ := by
  ext u v
  cases u; cases v
  simp

theorem mixedMultigraph_vertexDegree_zero :
    mixedMultigraph.vertexDegree 0 = 4 := by
  classical
  rw [vertexDegree_def]
  simp [mixedMultigraph, edgeIncidenceCount_def, Fin.sum_univ_three]

theorem mixedMultigraph_vertexDegree_one :
    mixedMultigraph.vertexDegree 1 = 2 := by
  classical
  rw [vertexDegree_def]
  simp [mixedMultigraph, edgeIncidenceCount_def, Fin.sum_univ_three]

theorem mixedMultigraph_contractEdge_degree :
    (mixedMultigraph.contractEdge 1).vertexDegree
        (Quotient.mk (mixedMultigraph.contractSetoid 1) 0) = 4 := by
  have hlink : mixedMultigraph.IsLink 1 0 1 := by simp [IsLink, mixedMultigraph]
  have h := mixedMultigraph.contractEdge_vertexDegree_contracted hlink (by decide)
  rw [mixedMultigraph_vertexDegree_zero, mixedMultigraph_vertexDegree_one] at h
  omega

end Witnesses

end Multigraph

end Combinatorics
