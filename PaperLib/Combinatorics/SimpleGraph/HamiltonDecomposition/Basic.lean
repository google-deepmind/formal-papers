module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import PaperLib.Combinatorics.Graph.Eulerian
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Hamiltonian Subgraphs and Hamilton Decompositions

Hamiltonian path subgraphs, Hamiltonian cycle subgraphs, and Hamilton decompositions in simple
graphs (`SimpleGraph V`) and multigraphs (`Graph α β`), equivalences with connected $2$-factors and
connected $2$-regular spanning subgraphs, isomorphism invariance, the `Graph.ofSimpleGraph` bridge,
and concrete witnesses on `cycleGraph n`, $K_4$, and a $4$-regular non-simple banana multigraph.

## Main declarations
* `PaperLib.SimpleGraph.IsHamiltonianPathSubgraph`,
  `PaperLib.SimpleGraph.IsHamiltonianPathDecomposition`,
  `PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph`,
  `PaperLib.SimpleGraph.IsHamiltonDecomposition`,
  `PaperLib.SimpleGraph.IsHamiltonDecomposableInto`,
  `PaperLib.SimpleGraph.IsHamiltonDecomposable`,
  `PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected`,
  `PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_isHamiltonian`,
  `PaperLib.SimpleGraph.exists_isHamiltonianCycleSubgraph_iff_isHamiltonian`,
  `PaperLib.SimpleGraph.isHamiltonDecomposition_iff_isKFactorization_two_and_connected`,
  `PaperLib.SimpleGraph.isHamiltonDecomposable_iff_of_isRegularOfDegree`.
* `PaperLib.Graph.Walk.IsHamiltonian`, `PaperLib.Graph.Walk.IsHamiltonCycle`,
  `PaperLib.Graph.IsHamiltonianCycleSubgraph`,
  `PaperLib.Graph.isHamiltonianCycleSubgraph_iff_spanning_two_regular_connected`,
  `PaperLib.Graph.IsHamiltonDecomposition`, `PaperLib.Graph.IsHamiltonDecomposableInto`,
  `PaperLib.Graph.IsHamiltonDecomposable`,
  `PaperLib.Graph.isHamiltonDecomposableInto_ofSimpleGraph_iff`.
* `PaperLib.SimpleGraph.isHamiltonDecomposableInto_cycleGraph`,
  `PaperLib.SimpleGraph.not_isHamiltonDecomposable_top_fin_four`,
  `PaperLib.Graph.isHamiltonDecomposableInto_banana_bool_fin_four`.

## References

* Vaidy Sivaraman, Thomas Zaslavsky, *Two Hamiltonian cycles*, arXiv:2106.10368 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Sym2

private theorem list_nodup_of_card_toFinset_eq_length {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, hcard => by
    rw [List.toFinset_cons, List.length_cons] at hcard
    by_cases hat : a ∈ t
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hat)] at hcard
      exact absurd (List.toFinset_card_le t) (by omega)
    · rw [Finset.card_insert_of_notMem (mt List.mem_toFinset.mp hat)] at hcard
      exact List.nodup_cons.mpr ⟨hat, list_nodup_of_card_toFinset_eq_length (by omega)⟩

private theorem list_nodup_of_ncard_setOf_mem_eq_length {α : Type*} {l : List α}
    (h : {x : α | x ∈ l}.ncard = l.length) : l.Nodup := by
  classical
  refine list_nodup_of_card_toFinset_eq_length ((Set.ncard_coe_finset _).symm.trans ?_)
  exact (congrArg Set.ncard (Set.ext fun _ ↦ List.mem_toFinset)).trans h

private theorem ncard_setOf_mem_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) :
    {x : α | x ∈ l}.ncard = l.length := by
  classical
  rw [show {x : α | x ∈ l} = (l.toFinset : Set α) from Set.ext fun _ ↦ List.mem_toFinset.symm,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hl]

/-! ### Part 1: Simple-Graph Hamiltonian Subgraphs and Decompositions -/

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

section Defs
variable {V W : Type*} {G C P : SimpleGraph V} {G' : SimpleGraph W} {u v : V}

private def mapIso (f : V ≃ W) : P ≃g P.map f.toEmbedding :=
  { toEquiv := f, map_rel_iff' := map_adj_apply }

private theorem map_symm_map (f : V ≃ W) : (P.map f.toEmbedding).map f.symm.toEmbedding = P := by
  ext x y; rw [_root_.SimpleGraph.map_map]
  change (P.map (f.trans f.symm).toEmbedding).Adj x y ↔ P.Adj x y; simp

private theorem map_le_of_le (hle : P ≤ G) (e : G ≃g G') : P.map e.toEquiv.toEmbedding ≤ G' :=
  fun x y hxy ↦ by
    obtain ⟨a, b, hab, rfl, rfl⟩ := (P.map_adj e.toEquiv.toEmbedding x y).mp hxy
    exact e.map_adj_iff.mpr (hle hab)

private theorem map_adj_iff_mem_edges_map {a b : V} (p : P.Walk a b)
    (hadj : ∀ x y : V, P.Adj x y ↔ s(x, y) ∈ p.edges) (f : V ≃ W) (x' y' : W) :
    (P.map f.toEmbedding).Adj x' y' ↔ s(x', y') ∈ (p.map (mapIso (P := P) f).toHom).edges := by
  let eP : P ≃g P.map f.toEmbedding := mapIso f
  obtain ⟨x, rfl⟩ := f.surjective x'; obtain ⟨y, rfl⟩ := f.surjective y'
  have hinj : Injective (Sym2.map eP.toHom) :=
    Sym2.map.injective (show Injective eP.toHom from eP.injective)
  change (P.map f.toEmbedding).Adj (eP x) (eP y) ↔ Sym2.map eP.toHom s(x, y) ∈ _
  rw [eP.map_adj_iff, hadj x y, Walk.edges_map, List.mem_map_of_injective hinj]

private theorem map_disjoint_and_iSup {ι : Type*} {H : ι → SimpleGraph V}
    (hd : Pairwise (fun i j ↦ Disjoint (H i) (H j))) (hs : ⨆ i, H i = G) (e : G ≃g G') :
    Pairwise (fun i j ↦ Disjoint ((H i).map e.toEquiv.toEmbedding)
      ((H j).map e.toEquiv.toEmbedding)) ∧ (⨆ i, (H i).map e.toEquiv.toEmbedding) = G' := by
  refine ⟨fun _ _ hij ↦ ?_, ?_⟩
  · dsimp only; rw [← disjoint_edgeSet, edgeSet_map, edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective)
      (disjoint_edgeSet.mpr (hd hij))
  · ext w₁ w₂; obtain ⟨v₁, rfl⟩ := e.surjective w₁; obtain ⟨v₂, rfl⟩ := e.surjective w₂
    have hG : (⨆ i, H i).Adj v₁ v₂ ↔ G.Adj v₁ v₂ := by rw [hs]
    rw [_root_.SimpleGraph.iSup_adj, e.map_adj_iff, ← hG, _root_.SimpleGraph.iSup_adj]
    exact exists_congr fun i ↦ map_adj_apply (f := e.toEquiv.toEmbedding) (G := H i)

/-- `P` is a **Hamiltonian path subgraph** of `G` from `u` to `v` if `P ≤ G` and the edges of `P`
are precisely the edges of some Hamiltonian path in `P` from `u` to `v`. -/
def IsHamiltonianPathSubgraph (G P : SimpleGraph V) (u v : V) : Prop :=
  let _ := Classical.typeDecidableEq V
  P ≤ G ∧ ∃ p : P.Walk u v, p.IsHamiltonian ∧ ∀ x y : V, P.Adj x y ↔ s(x, y) ∈ p.edges

theorem isHamiltonianPathSubgraph_def [DecidableEq V] (G P : SimpleGraph V) (u v : V) :
    IsHamiltonianPathSubgraph G P u v =
      (P ≤ G ∧ ∃ p : P.Walk u v, p.IsHamiltonian ∧ ∀ x y : V, P.Adj x y ↔ s(x, y) ∈ p.edges) := by
  unfold IsHamiltonianPathSubgraph
  rw [Subsingleton.elim (Classical.typeDecidableEq V) ‹DecidableEq V›]

@[grind =] theorem isHamiltonianPathSubgraph_iff [DecidableEq V] :
    IsHamiltonianPathSubgraph G P u v ↔
      P ≤ G ∧ ∃ p : P.Walk u v, p.IsHamiltonian ∧ ∀ x y : V, P.Adj x y ↔ s(x, y) ∈ p.edges := by
  rw [isHamiltonianPathSubgraph_def]

/-- A Hamiltonian path subgraph of `G` is a spanning subgraph (`P ≤ G`). -/
theorem IsHamiltonianPathSubgraph.le (h : IsHamiltonianPathSubgraph G P u v) : P ≤ G := h.1

/-- Reversing the witnessing Hamiltonian path swaps the endpoints of `IsHamiltonianPathSubgraph`. -/
theorem IsHamiltonianPathSubgraph.symm (h : IsHamiltonianPathSubgraph G P u v) :
    IsHamiltonianPathSubgraph G P v u := by
  classical
  obtain ⟨hle, p, hp, hadj⟩ := isHamiltonianPathSubgraph_iff.mp h
  refine isHamiltonianPathSubgraph_iff.mpr ⟨hle, p.reverse, hp.reverse, fun x y ↦ ?_⟩
  rw [hadj x y, Walk.edges_reverse, List.mem_reverse]

/-- Any graph admitting a Hamiltonian path subgraph has finitely many vertices. -/
theorem IsHamiltonianPathSubgraph.finite (h : IsHamiltonianPathSubgraph G P u v) : Finite V := by
  classical exact let ⟨_, _, hp, _⟩ := isHamiltonianPathSubgraph_iff.mp h; hp.finite

/-- Every Hamiltonian path subgraph is connected. -/
theorem IsHamiltonianPathSubgraph.connected (h : IsHamiltonianPathSubgraph G P u v) :
    P.Connected := by
  classical exact let ⟨_, _, hp, _⟩ := isHamiltonianPathSubgraph_iff.mp h; hp.connected

/-- Any graph admitting a Hamiltonian path subgraph has a nonempty vertex type. -/
theorem IsHamiltonianPathSubgraph.nonempty (h : IsHamiltonianPathSubgraph G P u v) : Nonempty V :=
  h.connected.nonempty

/-- A Hamiltonian path subgraph on `V` has `Nat.card V - 1` edges. -/
theorem IsHamiltonianPathSubgraph.ncard_edgeSet (h : IsHamiltonianPathSubgraph G P u v) :
    P.edgeSet.ncard = Nat.card V - 1 := by
  classical
  obtain ⟨_, p, hp, hadj⟩ := isHamiltonianPathSubgraph_iff.mp h
  rw [show P.edgeSet = {e : Sym2 V | e ∈ p.edges} from
    Set.ext fun e ↦ Sym2.ind (fun x y ↦ P.mem_edgeSet.trans (hadj x y)) e,
    ncard_setOf_mem_of_nodup hp.isPath.edges_nodup, Walk.length_edges]
  exact (Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq.mp hp).2.2

/-- Transporting `IsHamiltonianPathSubgraph` along a graph isomorphism `e : G ≃g G'`. -/
theorem IsHamiltonianPathSubgraph.congr (h : IsHamiltonianPathSubgraph G P u v) (e : G ≃g G') :
    IsHamiltonianPathSubgraph G' (P.map e.toEquiv.toEmbedding) (e u) (e v) := by
  classical
  obtain ⟨hle, p, hp, hadj⟩ := isHamiltonianPathSubgraph_iff.mp h
  exact isHamiltonianPathSubgraph_iff.mpr ⟨map_le_of_le hle e, p.map (mapIso e.toEquiv).toHom,
    hp.map (mapIso e.toEquiv).bijective, map_adj_iff_mem_edges_map p hadj e.toEquiv⟩

/-- Graph isomorphisms preserve and reflect `IsHamiltonianPathSubgraph`. -/
theorem Iso.isHamiltonianPathSubgraph_iff (e : G ≃g G') : IsHamiltonianPathSubgraph G P u v ↔
    IsHamiltonianPathSubgraph G' (P.map e.toEquiv.toEmbedding) (e u) (e v) :=
  ⟨fun h ↦ h.congr e, fun h ↦ by simpa [map_symm_map e.toEquiv] using h.congr e.symm⟩

/-- A family `P : ι → SimpleGraph V` with endpoints `(u i, v i)` is a **Hamiltonian path
decomposition** of `G` if each `P i` is a Hamiltonian path subgraph and they partition `G`. -/
def IsHamiltonianPathDecomposition (G : SimpleGraph V) {ι : Type*} (P : ι → SimpleGraph V)
    (u v : ι → V) : Prop := (∀ i, IsHamiltonianPathSubgraph G (P i) (u i) (v i)) ∧
    Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ ⨆ i, P i = G

theorem isHamiltonianPathDecomposition_def (G : SimpleGraph V) {ι : Type*}
    (P : ι → SimpleGraph V) (u v : ι → V) : IsHamiltonianPathDecomposition G P u v =
      ((∀ i, IsHamiltonianPathSubgraph G (P i) (u i) (v i)) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ ⨆ i, P i = G) := by rfl

@[grind =] theorem isHamiltonianPathDecomposition_iff {ι : Type*} {P : ι → SimpleGraph V}
    {u v : ι → V} : IsHamiltonianPathDecomposition G P u v ↔
      (∀ i, IsHamiltonianPathSubgraph G (P i) (u i) (v i)) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ ⨆ i, P i = G := by
  rw [isHamiltonianPathDecomposition_def]

/-- Reindexing a Hamiltonian path decomposition along an equivalence of index types. -/
theorem IsHamiltonianPathDecomposition.comp_equiv {ι ι' : Type*} {P : ι → SimpleGraph V}
    {u v : ι → V} (hP : IsHamiltonianPathDecomposition G P u v) (e : ι' ≃ ι) :
    IsHamiltonianPathDecomposition G (P ∘ e) (u ∘ e) (v ∘ e) :=
  ⟨fun i ↦ hP.1 (e i), fun _ _ hij ↦ hP.2.1 (e.injective.ne hij), hP.2.2 ▸ e.iSup_comp (g := P)⟩

/-- Transporting a Hamiltonian path decomposition across a graph isomorphism `e : G ≃g G'`. -/
theorem IsHamiltonianPathDecomposition.congr {ι : Type*} {P : ι → SimpleGraph V} {u v : ι → V}
    (hP : IsHamiltonianPathDecomposition G P u v) (e : G ≃g G') :
    IsHamiltonianPathDecomposition G' (fun i ↦ (P i).map e.toEquiv.toEmbedding)
      (e ∘ u) (e ∘ v) := ⟨fun i ↦ (hP.1 i).congr e, map_disjoint_and_iSup hP.2.1 hP.2.2 e⟩

/-- `C` is a **Hamiltonian cycle subgraph** of `G` if `C ≤ G` and the edges of `C` are precisely
the edges of some Hamiltonian cycle in `C`. -/
def IsHamiltonianCycleSubgraph (G C : SimpleGraph V) : Prop :=
  let _ := Classical.typeDecidableEq V
  C ≤ G ∧ ∃ (w : V) (p : C.Walk w w),
    p.IsHamiltonianCycle ∧ ∀ x y : V, C.Adj x y ↔ s(x, y) ∈ p.edges

theorem isHamiltonianCycleSubgraph_def [DecidableEq V] (G C : SimpleGraph V) :
    IsHamiltonianCycleSubgraph G C = (C ≤ G ∧ ∃ (w : V) (p : C.Walk w w),
      p.IsHamiltonianCycle ∧ ∀ x y : V, C.Adj x y ↔ s(x, y) ∈ p.edges) := by
  unfold IsHamiltonianCycleSubgraph
  rw [Subsingleton.elim (Classical.typeDecidableEq V) ‹DecidableEq V›]

@[grind =] theorem isHamiltonianCycleSubgraph_iff [DecidableEq V] :
    IsHamiltonianCycleSubgraph G C ↔ C ≤ G ∧ ∃ (w : V) (p : C.Walk w w),
      p.IsHamiltonianCycle ∧ ∀ x y : V, C.Adj x y ↔ s(x, y) ∈ p.edges := by
  rw [isHamiltonianCycleSubgraph_def]

/-- A Hamiltonian cycle subgraph of `G` is a spanning subgraph (`C ≤ G`). -/
theorem IsHamiltonianCycleSubgraph.le (h : IsHamiltonianCycleSubgraph G C) : C ≤ G := h.1

/-- Any graph admitting a Hamiltonian cycle subgraph has finitely many vertices. -/
theorem IsHamiltonianCycleSubgraph.finite (h : IsHamiltonianCycleSubgraph G C) : Finite V := by
  classical exact let ⟨_, _, _, hp, _⟩ := isHamiltonianCycleSubgraph_iff.mp h; hp.finite

/-- Every Hamiltonian cycle subgraph is connected. -/
theorem IsHamiltonianCycleSubgraph.connected (h : IsHamiltonianCycleSubgraph G C) :
    C.Connected := by
  classical exact let ⟨_, _, _, hp, _⟩ := isHamiltonianCycleSubgraph_iff.mp h; hp.connected

/-- Any graph admitting a Hamiltonian cycle subgraph has a nonempty vertex type. -/
theorem IsHamiltonianCycleSubgraph.nonempty (h : IsHamiltonianCycleSubgraph G C) : Nonempty V :=
  h.connected.nonempty

/-- Any graph admitting a Hamiltonian cycle subgraph has at least `3` vertices. -/
theorem IsHamiltonianCycleSubgraph.three_le_natCard (h : IsHamiltonianCycleSubgraph G C) :
    3 ≤ Nat.card V := by
  classical
  have hfin : Finite V := h.finite; cases nonempty_fintype V
  obtain ⟨_, _, p, hp, _⟩ := isHamiltonianCycleSubgraph_iff.mp h
  rw [Nat.card_eq_fintype_card, ← hp.length_eq]; exact hp.three_le_length

/-- A Hamiltonian cycle subgraph on `V` has `Nat.card V` edges. -/
theorem IsHamiltonianCycleSubgraph.ncard_edgeSet (h : IsHamiltonianCycleSubgraph G C) :
    C.edgeSet.ncard = Nat.card V := by
  classical
  obtain ⟨_, _, p, hp, hadj⟩ := isHamiltonianCycleSubgraph_iff.mp h
  rw [show C.edgeSet = {e : Sym2 V | e ∈ p.edges} from
    Set.ext fun e ↦ Sym2.ind (fun x y ↦ C.mem_edgeSet.trans (hadj x y)) e,
    ncard_setOf_mem_of_nodup hp.isCycle.edges_nodup, Walk.length_edges]
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq_natCard.mp hp).2

/-- Transporting `IsHamiltonianCycleSubgraph` along a graph isomorphism `e : G ≃g G'`. -/
theorem IsHamiltonianCycleSubgraph.congr (h : IsHamiltonianCycleSubgraph G C) (e : G ≃g G') :
    IsHamiltonianCycleSubgraph G' (C.map e.toEquiv.toEmbedding) := by
  classical
  obtain ⟨hle, w, p, hp, hadj⟩ := isHamiltonianCycleSubgraph_iff.mp h
  exact isHamiltonianCycleSubgraph_iff.mpr ⟨map_le_of_le hle e, e w,
    p.map (mapIso e.toEquiv).toHom, hp.map (mapIso e.toEquiv).bijective,
    map_adj_iff_mem_edges_map p hadj e.toEquiv⟩

/-- Graph isomorphisms preserve and reflect `IsHamiltonianCycleSubgraph`. -/
theorem Iso.isHamiltonianCycleSubgraph_iff (e : G ≃g G') : IsHamiltonianCycleSubgraph G C ↔
    IsHamiltonianCycleSubgraph G' (C.map e.toEquiv.toEmbedding) :=
  ⟨fun h ↦ h.congr e, fun h ↦ by simpa [map_symm_map e.toEquiv] using h.congr e.symm⟩

/-- A family `H : ι → SimpleGraph V` is a **Hamilton decomposition** of `G` if each `H i` is a
Hamiltonian cycle subgraph of `G`, distinct factors are edge-disjoint, and `⨆ i, H i = G`. -/
def IsHamiltonDecomposition (G : SimpleGraph V) {ι : Type*} (H : ι → SimpleGraph V) : Prop :=
  (∀ i, IsHamiltonianCycleSubgraph G (H i)) ∧
    Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G

theorem isHamiltonDecomposition_def (G : SimpleGraph V) {ι : Type*} (H : ι → SimpleGraph V) :
    IsHamiltonDecomposition G H = ((∀ i, IsHamiltonianCycleSubgraph G (H i)) ∧
      Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G) := by rfl

@[grind =] theorem isHamiltonDecomposition_iff {ι : Type*} {H : ι → SimpleGraph V} :
    IsHamiltonDecomposition G H ↔ (∀ i, IsHamiltonianCycleSubgraph G (H i)) ∧
      Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧ ⨆ i, H i = G := by
  rw [isHamiltonDecomposition_def]

/-- Any graph admitting a nonempty Hamilton decomposition is connected. -/
theorem IsHamiltonDecomposition.connected {ι : Type*} [Nonempty ι] {H : ι → SimpleGraph V}
    (hH : IsHamiltonDecomposition G H) : G.Connected :=
  let ⟨i₀⟩ := ‹Nonempty ι›; (hH.1 i₀).connected.mono (hH.1 i₀).le

/-- Reindexing a Hamilton decomposition along an equivalence of index types. -/
theorem IsHamiltonDecomposition.comp_equiv {ι ι' : Type*} {H : ι → SimpleGraph V}
    (hH : IsHamiltonDecomposition G H) (e : ι' ≃ ι) : IsHamiltonDecomposition G (H ∘ e) :=
  ⟨fun i ↦ hH.1 (e i), fun _ _ hij ↦ hH.2.1 (e.injective.ne hij), hH.2.2 ▸ e.iSup_comp (g := H)⟩

/-- Transporting a Hamilton decomposition along a graph isomorphism `e : G ≃g G'`. -/
theorem IsHamiltonDecomposition.congr {ι : Type*} {H : ι → SimpleGraph V}
    (hH : IsHamiltonDecomposition G H) (e : G ≃g G') :
    IsHamiltonDecomposition G' (fun i ↦ (H i).map e.toEquiv.toEmbedding) :=
  ⟨fun i ↦ (hH.1 i).congr e, map_disjoint_and_iSup hH.2.1 hH.2.2 e⟩

/-- Graph isomorphisms preserve and reflect `IsHamiltonDecomposition`. -/
theorem Iso.isHamiltonDecomposition_iff {ι : Type*} {H : ι → SimpleGraph V} (e : G ≃g G') :
    IsHamiltonDecomposition G H ↔
      IsHamiltonDecomposition G' (fun i ↦ (H i).map e.toEquiv.toEmbedding) :=
  ⟨fun h ↦ h.congr e, fun h ↦ by simpa [map_symm_map e.toEquiv] using h.congr e.symm⟩

/-- `G` is **Hamilton-decomposable into `h` cycles** if it has a `Fin h`-indexed decomposition. -/
def IsHamiltonDecomposableInto (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ H : Fin h → SimpleGraph V, IsHamiltonDecomposition G H

theorem isHamiltonDecomposableInto_def (G : SimpleGraph V) (h : ℕ) :
    IsHamiltonDecomposableInto G h = ∃ H : Fin h → SimpleGraph V, IsHamiltonDecomposition G H := by
  rfl

@[grind =] theorem isHamiltonDecomposableInto_iff {h : ℕ} :
    IsHamiltonDecomposableInto G h ↔ ∃ H : Fin h → SimpleGraph V, IsHamiltonDecomposition G H := by
  rw [isHamiltonDecomposableInto_def]

/-- `G` is **Hamilton-decomposable** if `IsHamiltonDecomposableInto G h` for some `h > 0`. -/
def IsHamiltonDecomposable (G : SimpleGraph V) : Prop := ∃ h > 0, IsHamiltonDecomposableInto G h

theorem isHamiltonDecomposable_def (G : SimpleGraph V) :
    IsHamiltonDecomposable G = ∃ h > 0, IsHamiltonDecomposableInto G h := by rfl

@[grind =] theorem isHamiltonDecomposable_iff :
    IsHamiltonDecomposable G ↔ ∃ h > 0, IsHamiltonDecomposableInto G h := by
  rw [isHamiltonDecomposable_def]

/-- Graph isomorphisms preserve and reflect `IsHamiltonDecomposableInto`. -/
theorem Iso.isHamiltonDecomposableInto_iff {h : ℕ} (e : G ≃g G') :
    IsHamiltonDecomposableInto G h ↔ IsHamiltonDecomposableInto G' h :=
  ⟨fun ⟨_, hH⟩ ↦ ⟨_, hH.congr e⟩, fun ⟨_, hH⟩ ↦ ⟨_, hH.congr e.symm⟩⟩

/-- Graph isomorphisms preserve and reflect `IsHamiltonDecomposable`. -/
theorem Iso.isHamiltonDecomposable_iff (e : G ≃g G') :
    IsHamiltonDecomposable G ↔ IsHamiltonDecomposable G' :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ Iso.isHamiltonDecomposableInto_iff e
end Defs
end PaperLib.SimpleGraph

/-! ### Part 2: Multigraph Hamiltonian Cycles and Hamilton Decompositions -/

namespace PaperLib.Graph
open _root_.Graph

section WalkHamiltonian
variable {α β : Type*} {G : Graph α β}

/-- A walk `p : G.Walk x y` is **Hamiltonian** if it is a path visiting every `v ∈ V(G)`. -/
def Walk.IsHamiltonian {x y : α} (p : G.Walk x y) : Prop := p.IsPath ∧ ∀ v ∈ V(G), v ∈ p.support

theorem Walk.isHamiltonian_def {x y : α} (p : G.Walk x y) :
    Walk.IsHamiltonian p = (p.IsPath ∧ ∀ v ∈ V(G), v ∈ p.support) := by rfl

@[grind =] theorem Walk.isHamiltonian_iff {x y : α} {p : G.Walk x y} :
    Walk.IsHamiltonian p ↔ p.IsPath ∧ ∀ v ∈ V(G), v ∈ p.support := by
  rw [Walk.isHamiltonian_def]

/-- Reversing a multigraph Hamiltonian path yields a Hamiltonian path. -/
theorem Walk.IsHamiltonian.reverse {x y : α} {p : G.Walk x y} (hp : Walk.IsHamiltonian p) :
    Walk.IsHamiltonian p.reverse :=
  ⟨(Walk.isPath_reverse p).mpr hp.1, fun _ hv ↦ by simpa [Walk.support_reverse] using hp.2 _ hv⟩

/-- Any multigraph admitting a Hamiltonian walk has finite vertex set. -/
theorem Walk.IsHamiltonian.finite_vertexSet {x y : α} {p : G.Walk x y}
    (hp : Walk.IsHamiltonian p) : V(G).Finite :=
  (List.finite_toSet p.support).subset fun _ hv ↦ hp.2 _ hv

/-- A Hamiltonian walk starting at `x ∈ V(G)` witnesses `V(G).Nonempty`. -/
theorem Walk.IsHamiltonian.nonempty_vertexSet {x y : α} {p : G.Walk x y}
    (_hp : Walk.IsHamiltonian p) (hx : x ∈ V(G)) : V(G).Nonempty := ⟨x, hx⟩

/-- A Hamiltonian walk starting at `x ∈ V(G)` has length `V(G).ncard - 1`. -/
theorem Walk.IsHamiltonian.length_eq {x y : α} {p : G.Walk x y} (hp : Walk.IsHamiltonian p)
    (hx : x ∈ V(G)) : p.length = V(G).ncard - 1 := by
  rw [show V(G) = {v : α | v ∈ p.support} from
    Subset.antisymm (fun _ hv ↦ hp.2 _ hv) (p.support_subset_vertexSet hx),
    ncard_setOf_mem_of_nodup hp.1.support_nodup, Walk.length_support]; omega

/-- `p : G.Walk x x` is a **Hamiltonian cycle** of `G` if `x ∈ V(G)`, `p.IsCycle`, and `p` visits
every actual vertex of `G`. -/
def Walk.IsHamiltonCycle {x : α} (p : G.Walk x x) : Prop :=
  x ∈ V(G) ∧ p.IsCycle ∧ ∀ v ∈ V(G), v ∈ p.support

theorem Walk.isHamiltonCycle_def {x : α} (p : G.Walk x x) :
    Walk.IsHamiltonCycle p = (x ∈ V(G) ∧ p.IsCycle ∧ ∀ v ∈ V(G), v ∈ p.support) := by rfl

@[grind =] theorem Walk.isHamiltonCycle_iff {x : α} {p : G.Walk x x} :
    Walk.IsHamiltonCycle p ↔ x ∈ V(G) ∧ p.IsCycle ∧ ∀ v ∈ V(G), v ∈ p.support := by
  rw [Walk.isHamiltonCycle_def]

/-- Any multigraph admitting a Hamiltonian cycle has finite vertex set. -/
theorem Walk.IsHamiltonCycle.finite_vertexSet {x : α} {p : G.Walk x x}
    (hp : Walk.IsHamiltonCycle p) : V(G).Finite :=
  (List.finite_toSet p.support).subset fun _ hv ↦ hp.2.2 _ hv

/-- Any multigraph admitting a Hamiltonian cycle has nonempty vertex set. -/
theorem Walk.IsHamiltonCycle.nonempty_vertexSet {x : α} {p : G.Walk x x}
    (hp : Walk.IsHamiltonCycle p) : V(G).Nonempty := ⟨x, hp.1⟩

private theorem Walk.support_isSuffix_append {a b c : α} (r : G.Walk a b) (s : G.Walk b c) :
    s.support <:+ (r.append s).support := by
  induction r with
  | nil => rw [Walk.nil_append]
  | cons _ _ _ ih =>
    rw [Walk.cons_append, Walk.support_cons]; exact (ih s).trans (List.suffix_cons _ _)

/-- In a multigraph with `2 ≤ V(G).encard`, no edge traversed by a Hamiltonian cycle is a loop. -/
theorem Walk.IsHamiltonCycle.not_isLoopAt {x : α} {p : G.Walk x x}
    (hp : Walk.IsHamiltonCycle p) (h2 : 2 ≤ V(G).encard) {e : β} (he : e ∈ p.edges) (z : α) :
    ¬ G.IsLoopAt e z := by
  intro hloop
  obtain ⟨x₁, y₁, hlink₁, q₁, q₂, hp_eq⟩ := Walk.mem_edges_iff_exists_append.mp he; rw [hp_eq] at hp
  obtain ⟨rfl, rfl⟩ : x₁ = z ∧ y₁ = z := by
    rcases hlink₁.eq_and_eq_or_eq_and_eq hloop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  cases q₁ with
  | nil =>
    rw [Walk.nil_append] at hp
    have hq₂_nil : q₂ = .nil :=
      (Walk.isPath_iff_nil.mp ((Walk.cons_isCycle_iff e hlink₁ q₂).mp hp.2.1).1).eq_nil
    subst hq₂_nil
    have henc : V(G).encard ≤ 1 := encard_singleton x ▸ encard_mono fun v hv ↦ by
      simpa using hp.2.2 v hv
    exact absurd (h2.trans henc) (by decide)
  | cons _ _ r₁ =>
    have htail : (r₁.append (.cons e hlink₁ q₂)).support.Nodup := by
      simpa only [Walk.cons_append, Walk.support_cons, List.tail_cons] using
        hp.2.1.support_tail_nodup
    have hcons := (Walk.support_isSuffix_append r₁ (.cons e hlink₁ q₂)).sublist.nodup htail
    rw [Walk.support_cons, List.nodup_cons] at hcons; exact hcons.1 q₂.start_mem_support

/-- The length of any multigraph Hamiltonian cycle equals `V(G).ncard`. -/
theorem Walk.IsHamiltonCycle.length_eq {x : α} {p : G.Walk x x} (hp : Walk.IsHamiltonCycle p) :
    p.length = V(G).ncard := by
  cases p with
  | nil => exact absurd rfl hp.2.1.ne_nil
  | @cons _ y₀ _ e₀ he₀ q =>
    have htail_set : V(G) = {v : α | v ∈ q.support} := Subset.antisymm
      (fun v hv ↦ by
        have hm := hp.2.2 v hv; rw [Walk.support_cons, List.mem_cons] at hm
        exact hm.elim (fun h ↦ h ▸ q.end_mem_support) id)
      (q.support_subset_vertexSet he₀.right_mem)
    have hq_nodup : q.support.Nodup := by simpa using hp.2.1.support_tail_nodup
    rw [htail_set, ncard_setOf_mem_of_nodup hq_nodup, Walk.length_support, Walk.length_cons]
end WalkHamiltonian

section MultigraphDecomposition
variable {α β α' β' : Type*} {G C : Graph α β} {G' : Graph α' β'}

private theorem inc_edges_insert {w a b z : α} {e₀ : β} (he₀ : C.IsLink e₀ a b) (q : C.Walk b z)
    (hinc₀ : C.Inc e₀ w) : {e ∈ C.incidenceSet w | e ∈ (Walk.cons e₀ he₀ q).edges} =
      insert e₀ {e ∈ C.incidenceSet w | e ∈ q.edges} := by
  ext e; simp only [mem_incidenceSet, Walk.edges_cons, List.mem_cons, mem_insert_iff]
  exact ⟨fun ⟨hinc, hm⟩ ↦ hm.elim .inl fun hmq ↦ .inr ⟨hinc, hmq⟩,
    fun hm ↦ hm.elim (fun h ↦ by subst h; exact ⟨hinc₀, .inl rfl⟩)
      fun ⟨hinc, hmq⟩ ↦ ⟨hinc, .inr hmq⟩⟩

private theorem inc_edges_skip {w a b z : α} {e₀ : β} (he₀ : C.IsLink e₀ a b) (q : C.Walk b z)
    (hwa : w ≠ a) (hwb : w ≠ b) : {e ∈ C.incidenceSet w | e ∈ (Walk.cons e₀ he₀ q).edges} =
      {e ∈ C.incidenceSet w | e ∈ q.edges} := by
  ext e; simp only [mem_incidenceSet, Walk.edges_cons, List.mem_cons]
  exact and_congr_right fun hinc ↦ or_iff_right fun he_eq ↦
    ((he_eq ▸ hinc : C.Inc e₀ w).eq_or_eq_of_isLink he₀).elim hwa hwb

private theorem isPath_encard_incidence_edges {u v : α} {p : C.Walk u v}
    (hp : p.IsPath) (huv : u ≠ v) : {e ∈ C.incidenceSet u | e ∈ p.edges}.encard = 1 ∧
      {e ∈ C.incidenceSet v | e ∈ p.edges}.encard = 1 ∧
      ∀ w ∈ p.support, w ≠ u → w ≠ v → {e ∈ C.incidenceSet w | e ∈ p.edges}.encard = 2 := by
  induction p with
  | nil => exact absurd rfl huv
  | @cons u u' v e₀ he₀ q ih =>
    obtain ⟨hq, hu_not⟩ := (Walk.isPath_cons e₀ he₀ q).mp hp
    have he₀_not : e₀ ∉ q.edges := ((Walk.isTrail_cons e₀ he₀ q).mp hp.isTrail).2
    have hleft : {e ∈ C.incidenceSet u | e ∈ (Walk.cons e₀ he₀ q).edges} = {e₀} := by
      ext e; simp only [mem_incidenceSet, Walk.edges_cons, List.mem_cons, mem_singleton_iff]
      refine ⟨fun ⟨⟨b, hb⟩, hm⟩ ↦ hm.elim id fun heq ↦
        absurd (q.mem_support_of_isLink_of_mem_edges hb heq) hu_not, ?_⟩
      rintro rfl; exact ⟨he₀.inc_left, .inl rfl⟩
    cases q with
    | nil =>
      have hright : {e ∈ C.incidenceSet u' | e ∈ (Walk.cons e₀ he₀ .nil).edges} = {e₀} := by
        ext e; simp only [mem_incidenceSet, Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
        exact ⟨And.right, fun h ↦ by subst h; exact ⟨he₀.inc_right, rfl⟩⟩
      refine ⟨by rw [hleft, encard_singleton], by rw [hright, encard_singleton],
        fun w hw hwu hwv ↦ ?_⟩
      rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hw
      exact hw.elim (fun h ↦ absurd h hwu) (fun h ↦ absurd h hwv)
    | @cons _ u'' _ e₁ he₁ r =>
      have hu'v : u' ≠ v := fun h ↦ by
        subst h; exact ((Walk.isPath_cons e₁ he₁ r).mp hq).2 r.end_mem_support
      obtain ⟨ih1, ih2, ih3⟩ := ih hq hu'v
      have hv_ne_u : v ≠ u := fun h ↦ hu_not (h ▸ (Walk.cons e₁ he₁ r).end_mem_support)
      refine ⟨by rw [hleft, encard_singleton], ?_, fun w hw hwu hwv ↦ ?_⟩
      · rw [inc_edges_skip he₀ _ hv_ne_u hu'v.symm]; exact ih2
      · rw [Walk.support_cons] at hw
        have hw_supp : w ∈ (Walk.cons e₁ he₁ r).support := (List.mem_cons.mp hw).resolve_left hwu
        by_cases hwu' : w = u'
        · subst hwu'
          have hnot : e₀ ∉ {e ∈ C.incidenceSet w | e ∈ (Walk.cons e₁ he₁ r).edges} :=
            fun hm ↦ he₀_not hm.2
          rw [inc_edges_insert he₀ _ he₀.inc_right, encard_insert_of_notMem hnot, ih1]; rfl
        · rw [inc_edges_skip he₀ _ hwu hwu']; exact ih3 w hw_supp hwu' hwv

/-- `C` is a **Hamiltonian cycle subgraph** of a multigraph `G` if `C ≤s G` and `E(C)` is the set
of edges of some Hamiltonian cycle in `C`. -/
def IsHamiltonianCycleSubgraph (G C : Graph α β) : Prop :=
  C ≤s G ∧ ∃ (x : α) (p : C.Walk x x), Walk.IsHamiltonCycle p ∧ E(C) = {e | e ∈ p.edges}

theorem isHamiltonianCycleSubgraph_def (G C : Graph α β) : IsHamiltonianCycleSubgraph G C =
    (C ≤s G ∧ ∃ (x : α) (p : C.Walk x x), Walk.IsHamiltonCycle p ∧ E(C) = {e | e ∈ p.edges}) := by
  rfl

@[grind =] theorem isHamiltonianCycleSubgraph_iff : IsHamiltonianCycleSubgraph G C ↔
    C ≤s G ∧ ∃ (x : α) (p : C.Walk x x), Walk.IsHamiltonCycle p ∧ E(C) = {e | e ∈ p.edges} := by
  rw [isHamiltonianCycleSubgraph_def]

/-- A Hamiltonian cycle subgraph of `G` is a spanning subgraph (`C ≤s G`). -/
theorem IsHamiltonianCycleSubgraph.isSpanningSubgraph (h : IsHamiltonianCycleSubgraph G C) :
    C ≤s G := h.1

/-- A Hamiltonian cycle subgraph of `G` is a subgraph (`C ≤ G`). -/
theorem IsHamiltonianCycleSubgraph.le (h : IsHamiltonianCycleSubgraph G C) : C ≤ G := h.1.le

/-- A Hamiltonian cycle subgraph of `G` has the same vertex set as `G`. -/
theorem IsHamiltonianCycleSubgraph.vertexSet_eq (h : IsHamiltonianCycleSubgraph G C) :
    V(C) = V(G) := h.1.vertexSet_eq

/-- Any multigraph admitting a Hamiltonian cycle subgraph has finite vertex set. -/
theorem IsHamiltonianCycleSubgraph.finite_vertexSet (h : IsHamiltonianCycleSubgraph G C) :
    V(G).Finite := let ⟨hspan, _, _, hp, _⟩ := h; hspan.vertexSet_eq ▸ hp.finite_vertexSet

/-- Any multigraph admitting a Hamiltonian cycle subgraph has nonempty vertex set. -/
theorem IsHamiltonianCycleSubgraph.nonempty_vertexSet (h : IsHamiltonianCycleSubgraph G C) :
    V(G).Nonempty := let ⟨hspan, _, _, hp, _⟩ := h; hspan.vertexSet_eq ▸ hp.nonempty_vertexSet

/-- Every Hamiltonian cycle subgraph has finite edge set. -/
theorem IsHamiltonianCycleSubgraph.finite_edgeSet (h : IsHamiltonianCycleSubgraph G C) :
    E(C).Finite := let ⟨_, _, p, _, hE⟩ := h; hE ▸ List.finite_toSet p.edges

/-- Every Hamiltonian cycle subgraph is connected. -/
theorem IsHamiltonianCycleSubgraph.connected (h : IsHamiltonianCycleSubgraph G C) :
    C.Connected := by
  obtain ⟨_, x₀, p, hp, _⟩ := h
  have hreach : ∀ y ∈ V(C), C.Reachable x₀ y := fun _ hy ↦
    let ⟨q, _, _⟩ := Walk.mem_support_iff_exists_append.mp (hp.2.2 _ hy); q.reachable hp.1
  exact connected_iff_forall_reachable.mpr
    ⟨⟨x₀, hp.1⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩

/-- A Hamiltonian cycle subgraph `C` of `G` has `E(C).ncard = V(G).ncard`. -/
theorem IsHamiltonianCycleSubgraph.ncard_edgeSet (h : IsHamiltonianCycleSubgraph G C) :
    E(C).ncard = V(G).ncard := by
  obtain ⟨hspan, _, p, hp, hE⟩ := h
  rw [hE, ncard_setOf_mem_of_nodup ((Walk.isTrail_def p).mp hp.2.1.isTrail),
    Walk.length_edges, hp.length_eq, hspan.vertexSet_eq]

/-- When `2 ≤ V(G).encard`, any Hamiltonian cycle subgraph `C` of `G` is loopless. -/
theorem IsHamiltonianCycleSubgraph.loopless_of_two_le_encard (h : IsHamiltonianCycleSubgraph G C)
    (h2 : 2 ≤ V(G).encard) : C.Loopless where
  not_isLoopAt e z hloop := by
    obtain ⟨hspan, _, p, hp, hE⟩ := h
    exact hp.not_isLoopAt (hspan.vertexSet_eq.symm ▸ h2)
      (hE ▸ hloop.edge_mem : e ∈ {d | d ∈ p.edges}) z hloop

/-- Any Hamiltonian cycle subgraph of a loopless multigraph is loopless. -/
theorem IsHamiltonianCycleSubgraph.loopless [G.Loopless] (h : IsHamiltonianCycleSubgraph G C) :
    C.Loopless := Loopless.anti h.le

private theorem eDegree_eq_two_of_loopless (h : IsHamiltonianCycleSubgraph G C)
    [C.Loopless] : ∀ x ∈ V(C), C.eDegree x = 2 := by
  obtain ⟨_, w, p, hp, hE⟩ := h; intro x hx
  rw [C.eDegree_eq_encard_incidenceSet x]
  rw [show C.incidenceSet x = {e ∈ C.incidenceSet x | e ∈ p.edges} from Subset.antisymm
    (fun e he ↦ ⟨he, (hE ▸ C.incidenceSet_subset_edgeSet x he : e ∈ {d | d ∈ p.edges})⟩)
    (fun _ he ↦ he.1)]
  cases p with
  | nil => exact absurd rfl hp.2.1.ne_nil
  | @cons _ y₀ _ e₀ he₀ q =>
    obtain ⟨hq_path, he₀_not⟩ := (Walk.cons_isCycle_iff e₀ he₀ q).mp hp.2.1
    obtain ⟨hq_y₀, hq_w, hq_int⟩ := isPath_encard_incidence_edges hq_path he₀.ne.symm
    have hnot : e₀ ∉ {e ∈ C.incidenceSet x | e ∈ q.edges} := fun hm ↦ he₀_not hm.2
    by_cases hxw : x = w
    · subst hxw; rw [inc_edges_insert he₀ q he₀.inc_left, encard_insert_of_notMem hnot, hq_w]; rfl
    · by_cases hxy₀ : x = y₀
      · subst hxy₀
        rw [inc_edges_insert he₀ q he₀.inc_right, encard_insert_of_notMem hnot, hq_y₀]; rfl
      · have hm_supp := hp.2.2 x hx; rw [Walk.support_cons, List.mem_cons] at hm_supp
        rw [inc_edges_skip he₀ q hxw hxy₀]; exact hq_int x (hm_supp.resolve_left hxw) hxy₀ hxw

/-- In a loopless multigraph `G`, every Hamiltonian cycle subgraph `C` is `2`-regular. -/
theorem IsHamiltonianCycleSubgraph.isRegularOfDegree_two [G.Loopless]
    (h : IsHamiltonianCycleSubgraph G C) : ∀ x ∈ V(C), C.eDegree x = 2 :=
  let _ := h.loopless; eDegree_eq_two_of_loopless h

/-- When `2 ≤ V(G).encard`, every Hamiltonian cycle subgraph `C` of `G` is `2`-regular. -/
theorem IsHamiltonianCycleSubgraph.isRegularOfDegree_two_of_two_le_encard
    (h : IsHamiltonianCycleSubgraph G C) (h2 : 2 ≤ V(G).encard) :
    ∀ x ∈ V(C), C.eDegree x = 2 :=
  let _ := h.loopless_of_two_le_encard h2; eDegree_eq_two_of_loopless h

/-- **Connected $2$-Regular Characterization**: on loopless `G`, `C` is a Hamiltonian cycle
subgraph iff `C ≤s G`, `V(G)` is finite and nonempty, `C` is `2`-regular, and `C.Connected`. -/
theorem isHamiltonianCycleSubgraph_iff_spanning_two_regular_connected [G.Loopless] :
    IsHamiltonianCycleSubgraph G C ↔
      C ≤s G ∧ V(G).Finite ∧ V(G).Nonempty ∧ (∀ x ∈ V(C), C.eDegree x = 2) ∧ C.Connected := by
  refine ⟨fun h ↦ ⟨h.isSpanningSubgraph, h.finite_vertexSet, h.nonempty_vertexSet,
    h.isRegularOfDegree_two, h.connected⟩, ?_⟩
  rintro ⟨hspan, hfinVG, hneVG, hreg, hconn⟩
  have hCloop : C.Loopless := Loopless.anti hspan.le
  have hfinVC : V(C).Finite := hspan.vertexSet_eq ▸ hfinVG
  have hneVC : V(C).Nonempty := hspan.vertexSet_eq ▸ hneVG
  have hinc_fin : ∀ x ∈ V(C), (C.incidenceSet x).Finite := fun x hx ↦
    (C.finite_incidenceSet_iff_eDegree_lt_top x).mpr (hreg x hx ▸ ENat.natCast_lt_top 2)
  have hfinEC : E(C).Finite := (hfinVC.biUnion hinc_fin).subset fun e he ↦
    let ⟨_, _, hxy⟩ := C.exists_isLink_of_mem_edgeSet he; mem_biUnion hxy.left_mem hxy.inc_left
  have instFinVC : Finite V(C) := hfinVC.to_subtype
  have instFinEC : Finite E(C) := hfinEC.to_subtype
  have hdeg2 : ∀ x ∈ V(C), C.degree x = 2 := fun x hx ↦ by
    exact_mod_cast (C.cast_degree_eq (hinc_fin x hx)).trans (hreg x hx)
  obtain ⟨x, hx, p, hp_eul⟩ := C.hasEulerianCircuit_def.mp (C.hasEulerianCircuit_iff.mpr
    ⟨hneVC, hconn.isActiveConnected, C.isEven_iff_forall_even_degree.mpr fun x hx ↦
      hdeg2 x hx ▸ ⟨1, rfl⟩⟩)
  obtain ⟨hp_trail, hp_edges⟩ := (Walk.isEulerianTrail_iff_setOf_mem_edges_eq p).mp hp_eul
  have hinc_ne : ∀ v ∈ V(C), (C.incidenceSet v).Nonempty := fun v hv ↦ by
    rw [← encard_pos, ← C.eDegree_eq_encard_incidenceSet v, hreg v hv]; decide
  have hsupp_all : ∀ v ∈ V(C), v ∈ p.support := fun v hv ↦ by
    obtain ⟨e, _, hvy⟩ := hinc_ne v hv
    have he_mem : e ∈ {d | d ∈ p.edges} := hp_edges.symm ▸ hvy.edge_mem
    exact p.mem_support_of_isLink_of_mem_edges hvy he_mem
  have hp_ne_nil : p ≠ .nil := fun hnil ↦ by
    obtain ⟨e, he⟩ := hinc_ne x hx
    have he_mem : e ∈ {d | d ∈ p.edges} := hp_edges.symm ▸ C.incidenceSet_subset_edgeSet x he
    rw [hnil, mem_ofPred_eq, Walk.edges_nil] at he_mem; exact List.not_mem_nil he_mem
  have hhand := C.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hsum_eq : ∑ v ∈ (toFinite V(C)).toFinset, C.degree v = 2 * V(C).ncard := by
    rw [Finset.sum_congr rfl fun v hv ↦ hdeg2 v ((Set.Finite.mem_toFinset _).mp hv),
      Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hp_len : p.length = V(C).ncard := by
    rw [← Walk.length_edges, ← ncard_setOf_mem_of_nodup ((Walk.isTrail_def p).mp hp_trail),
      hp_edges]; omega
  have htail_nodup : p.support.tail.Nodup := by
    cases p with
    | nil => exact absurd rfl hp_ne_nil
    | @cons _ y₀ _ e₀ he₀ q =>
      apply list_nodup_of_ncard_setOf_mem_eq_length
      have hset : {v : α | v ∈ q.support} = V(C) := Subset.antisymm
        (q.support_subset_vertexSet he₀.right_mem) fun v hv ↦ by
          have hm := hsupp_all v hv; rw [Walk.support_cons, List.mem_cons] at hm
          exact hm.elim (fun h ↦ h ▸ q.end_mem_support) id
      rw [Walk.support_cons, List.tail_cons, hset, ← hp_len, Walk.length_cons, Walk.length_support]
  exact ⟨hspan, x, p, ⟨hx, (Walk.isCycle_def _).mpr
    ⟨hp_ne_nil, (Walk.isTrail_def p).mp hp_trail, htail_nodup⟩, hsupp_all⟩, hp_edges.symm⟩

/-- `H : ι → Graph α β` is a **Hamilton decomposition** of `G` if each `H i` is a Hamiltonian cycle
subgraph and the edge sets `E(H i)` are pairwise disjoint with union `E(G)`. -/
def IsHamiltonDecomposition (G : Graph α β) {ι : Type*} (H : ι → Graph α β) : Prop :=
  (∀ i, IsHamiltonianCycleSubgraph G (H i)) ∧
    Pairwise (fun i j ↦ Disjoint E(H i) E(H j)) ∧ (⋃ i, E(H i)) = E(G)

theorem isHamiltonDecomposition_def (G : Graph α β) {ι : Type*} (H : ι → Graph α β) :
    IsHamiltonDecomposition G H = ((∀ i, IsHamiltonianCycleSubgraph G (H i)) ∧
      Pairwise (fun i j ↦ Disjoint E(H i) E(H j)) ∧ (⋃ i, E(H i)) = E(G)) := by rfl

@[grind =] theorem isHamiltonDecomposition_iff {ι : Type*} {H : ι → Graph α β} :
    IsHamiltonDecomposition G H ↔ (∀ i, IsHamiltonianCycleSubgraph G (H i)) ∧
      Pairwise (fun i j ↦ Disjoint E(H i) E(H j)) ∧ (⋃ i, E(H i)) = E(G) := by
  rw [isHamiltonDecomposition_def]

/-- When `2 ≤ V(G).encard`, any multigraph `G` admitting a Hamilton decomposition is loopless. -/
theorem IsHamiltonDecomposition.loopless_of_two_le_encard {ι : Type*} {H : ι → Graph α β}
    (hH : IsHamiltonDecomposition G H) (h2 : 2 ≤ V(G).encard) : G.Loopless where
  not_isLoopAt e _ hloop := by
    obtain ⟨i, hei⟩ := mem_iUnion.mp (hH.2.2.symm ▸ hloop.edge_mem)
    obtain ⟨u, v, huv⟩ := (H i).exists_isLink_of_mem_edgeSet hei
    rcases (huv.mono (hH.1 i).le).eq_and_eq_or_eq_and_eq hloop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ((hH.1 i).loopless_of_two_le_encard h2).not_isLoopAt e _ huv

/-- Loopless `G` with a `Fintype` Hamilton decomposition is `(2 * Fintype.card ι)`-regular. -/
theorem IsHamiltonDecomposition.isRegularOfDegree [G.Loopless] {ι : Type*} [Fintype ι]
    {H : ι → Graph α β} (hH : IsHamiltonDecomposition G H) :
    ∀ x ∈ V(G), G.eDegree x = (2 * Fintype.card ι : ℕ) := by
  classical
  intro x hx; rw [G.eDegree_eq_encard_incidenceSet x]
  have hcov : G.incidenceSet x = ⋃ i, (H i).incidenceSet x := by
    refine Subset.antisymm (fun e ⟨y, hxy⟩ ↦ ?_) (iUnion_subset fun i _ he ↦ he.mono (hH.1 i).le)
    obtain ⟨i, hei⟩ := mem_iUnion.mp (hH.2.2.symm ▸ hxy.edge_mem)
    obtain ⟨u, v, huv⟩ := (H i).exists_isLink_of_mem_edgeSet hei
    rcases (huv.mono (hH.1 i).le).eq_and_eq_or_eq_and_eq hxy with ⟨rfl, _⟩ | ⟨_, rfl⟩
    exacts [mem_iUnion.mpr ⟨i, huv.inc_left⟩, mem_iUnion.mpr ⟨i, huv.inc_right⟩]
  have hfin_i : ∀ i : ι, ((H i).incidenceSet x).Finite := fun i ↦
    ((H i).finite_incidenceSet_iff_eDegree_lt_top x).mpr
      (((hH.1 i).isRegularOfDegree_two x ((hH.1 i).vertexSet_eq.symm ▸ hx)) ▸ ENat.natCast_lt_top 2)
  rw [← (hcov ▸ finite_iUnion hfin_i : (G.incidenceSet x).Finite).cast_ncard_eq, Nat.cast_inj]
  let F : ι → Finset β := fun i ↦ (hfin_i i).toFinset
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint F := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun _ hei hej ↦ disjoint_left.mp (hH.2.1 hij)
      ((H i).incidenceSet_subset_edgeSet x ((Set.Finite.mem_toFinset _).mp hei))
      ((H j).incidenceSet_subset_edgeSet x ((Set.Finite.mem_toFinset _).mp hej))
  rw [show G.incidenceSet x = (Finset.univ.biUnion F : Set β) by rw [hcov]; ext; simp [F],
    Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  have hcard_i : ∀ i : ι, (F i).card = 2 := fun i ↦ by
    have _ : (H i).Loopless := (hH.1 i).loopless
    have hdeg_i : ((H i).incidenceSet x).encard = (2 : ℕ) := by
      rw [← (H i).eDegree_eq_encard_incidenceSet x]
      exact (hH.1 i).isRegularOfDegree_two x ((hH.1 i).vertexSet_eq.symm ▸ hx)
    rw [← ENat.natCast_inj, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      (hfin_i i).cast_ncard_eq, hdeg_i]
  simp [hcard_i, Finset.sum_const, mul_comm]

/-- Reindexing a multigraph Hamilton decomposition along an equivalence of index types. -/
theorem IsHamiltonDecomposition.comp_equiv {ι ι' : Type*} {H : ι → Graph α β}
    (hH : IsHamiltonDecomposition G H) (e : ι' ≃ ι) : IsHamiltonDecomposition G (H ∘ e) :=
  ⟨fun i ↦ hH.1 (e i), fun _ _ hij ↦ hH.2.1 (e.injective.ne hij),
    by ext d; simp [← hH.2.2, e.exists_congr_left]⟩

/-- `G` is **Hamilton-decomposable into `h` cycles** if it has a `Fin h`-indexed decomposition. -/
def IsHamiltonDecomposableInto (G : Graph α β) (h : ℕ) : Prop :=
  ∃ H : Fin h → Graph α β, IsHamiltonDecomposition G H

theorem isHamiltonDecomposableInto_def (G : Graph α β) (h : ℕ) :
    IsHamiltonDecomposableInto G h = ∃ H : Fin h → Graph α β, IsHamiltonDecomposition G H := by
  rfl

@[grind =] theorem isHamiltonDecomposableInto_iff {h : ℕ} :
    IsHamiltonDecomposableInto G h ↔ ∃ H : Fin h → Graph α β, IsHamiltonDecomposition G H := by
  rw [isHamiltonDecomposableInto_def]

/-- `G` is **Hamilton-decomposable** if `IsHamiltonDecomposableInto G h` for some `h > 0`. -/
def IsHamiltonDecomposable (G : Graph α β) : Prop := ∃ h > 0, IsHamiltonDecomposableInto G h

theorem isHamiltonDecomposable_def (G : Graph α β) :
    IsHamiltonDecomposable G = ∃ h > 0, IsHamiltonDecomposableInto G h := by rfl

@[grind =] theorem isHamiltonDecomposable_iff :
    IsHamiltonDecomposable G ↔ ∃ h > 0, IsHamiltonDecomposableInto G h := by
  rw [isHamiltonDecomposable_def]

private theorem restrict_symm_mapEdgeSet (f : G.Iso G') (hCG : C ≤s G) :
    G.restrict (f.symm.mapEdgeSet E(G'.restrict (f.mapEdgeSet E(C)))) = C := by
  rw [edgeSet_restrict, inter_eq_right.mpr (f.mapEdgeSet_subset_edgeSet E(C)),
    f.symm_mapEdgeSet_mapEdgeSet hCG.le.edgeSet_mono]
  exact (Compatible.of_le_le restrict_le hCG.le).ext hCG.vertexSet_eq.symm
    (inter_eq_right.mpr hCG.le.edgeSet_mono)

private def isoSpanning (f : G.Iso G') (hCG : C ≤s G) :
    C.Iso (G'.restrict (f.mapEdgeSet E(C))) where
  vertexEquiv := (Set.equivOfEq hCG.vertexSet_eq).trans f.vertexEquiv
  edgeEquiv :=
    { toFun := fun e ↦
        let eg : E(G) := ⟨e.val, hCG.le.edgeSet_mono e.property⟩
        ⟨f.edgeEquiv eg, (f.edgeEquiv eg).property,
          (f.mem_mapEdgeSet_iff E(C) (f.edgeEquiv eg)).mpr (by simp [eg])⟩
      invFun := fun e' ↦ ⟨(f.edgeEquiv.symm ⟨e'.val, e'.property.1⟩).val,
        (f.mem_mapEdgeSet_iff E(C) ⟨e'.val, e'.property.1⟩).mp e'.property.2⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  map_isLink_iff e x y := by
    let eg : E(G) := ⟨e.val, hCG.le.edgeSet_mono e.property⟩
    let xg : V(G) := ⟨x.val, hCG.vertexSet_eq ▸ x.property⟩; let yg : V(G) :=
        ⟨y.val, hCG.vertexSet_eq ▸ y.property⟩
    have hlink_eq : G.IsLink e.val x.val y.val ↔ C.IsLink e.val x.val y.val :=
      ⟨fun hg ↦ by
        obtain ⟨u, v, huv⟩ := C.exists_isLink_of_mem_edgeSet e.property
        rcases (huv.mono hCG.le).eq_and_eq_or_eq_and_eq hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [huv, huv.symm], fun hc ↦ hc.mono hCG.le⟩
    change (f.edgeEquiv eg : β') ∈ f.mapEdgeSet E(C) ∧
      G'.IsLink (f.edgeEquiv eg) (f.vertexEquiv xg) (f.vertexEquiv yg) ↔ C.IsLink e.val x.val y.val
    rw [f.map_isLink_iff eg xg yg, hlink_eq]
    exact ⟨And.right, fun hc ↦
      ⟨(f.mem_mapEdgeSet_iff E(C) (f.edgeEquiv eg)).mpr (by simp [eg]), hc⟩⟩

/-- Transporting `IsHamiltonianCycleSubgraph` along a multigraph isomorphism `f : G.Iso G'`. -/
theorem IsHamiltonianCycleSubgraph.map_iso (hC : IsHamiltonianCycleSubgraph G C) (f : G.Iso G') :
    IsHamiltonianCycleSubgraph G' (G'.restrict (f.mapEdgeSet E(C))) := by
  obtain ⟨hCG, x, p, hp, hE⟩ := hC
  let ψ := isoSpanning f hCG; let x₀ : V(C) := ⟨x, hp.1⟩; let q := ψ.mapWalk (x := x₀) (y := x₀) p
  refine ⟨⟨restrict_le, rfl⟩, (ψ.vertexEquiv x₀).val, q,
    ⟨(ψ.vertexEquiv x₀).property, (ψ.isCycle_mapWalk (x := x₀) p).mpr hp.2.1, fun v' hv' ↦ ?_⟩, ?_⟩
  · let z : V(C) := ψ.vertexEquiv.symm ⟨v', hv'⟩
    have hz := (ψ.vertexEquiv_mem_support_mapWalk_iff (x := x₀) (y :=
        x₀) p z).mpr (hp.2.2 z z.property)
    simpa [q, z] using hz
  · refine Subset.antisymm (fun e' he' ↦ ?_) fun _ he' ↦ q.edges_subset_edgeSet he'
    let d : E(C) := ψ.edgeEquiv.symm ⟨e', he'⟩
    have hd : (d : β) ∈ {e | e ∈ p.edges} := hE ▸ d.property
    simpa [q, d] using (ψ.edgeEquiv_mem_edges_mapWalk_iff (x := x₀) (y := x₀) p d).mpr hd

/-- Multigraph isomorphisms preserve and reflect `IsHamiltonianCycleSubgraph` on `C ≤s G`. -/
theorem Iso.isHamiltonianCycleSubgraph_iff (f : G.Iso G') (hCG : C ≤s G) :
    IsHamiltonianCycleSubgraph G' (G'.restrict (f.mapEdgeSet E(C))) ↔
      IsHamiltonianCycleSubgraph G C :=
  ⟨fun h' ↦ restrict_symm_mapEdgeSet f hCG ▸ h'.map_iso f.symm, fun h ↦ h.map_iso f⟩

/-- Transporting `PaperLib.Graph.IsHamiltonDecomposition` along `f : G.Iso G'`. -/
theorem IsHamiltonDecomposition.map_iso {ι : Type*} {H : ι → Graph α β}
    (hH : IsHamiltonDecomposition G H) (f : G.Iso G') :
    IsHamiltonDecomposition G' (fun i ↦ G'.restrict (f.mapEdgeSet E(H i))) := by
  have hE_i : ∀ i, E(G'.restrict (f.mapEdgeSet E(H i))) = f.mapEdgeSet E(H i) := fun i ↦
    (edgeSet_restrict G' _).trans (inter_eq_right.mpr (f.mapEdgeSet_subset_edgeSet E(H i)))
  refine ⟨fun i ↦ (hH.1 i).map_iso f, fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [hE_i i, hE_i j, disjoint_left]; intro e' hei hej
    have heG' : e' ∈ E(G') := f.mapEdgeSet_subset_edgeSet _ hei
    exact disjoint_left.mp (hH.2.1 hij) ((f.mem_mapEdgeSet_iff E(H i) ⟨e', heG'⟩).mp hei)
      ((f.mem_mapEdgeSet_iff E(H j) ⟨e', heG'⟩).mp hej)
  · simp_rw [hE_i]
    refine Subset.antisymm (iUnion_subset fun _ ↦ f.mapEdgeSet_subset_edgeSet _) fun e' he' ↦ ?_
    have heG : (f.edgeEquiv.symm ⟨e', he'⟩ : β) ∈ ⋃ i, E(H i) := by
      rw [hH.2.2]; exact (f.edgeEquiv.symm ⟨e', he'⟩).property
    obtain ⟨i, hi⟩ := mem_iUnion.mp heG
    exact mem_iUnion.mpr ⟨i, (f.mem_mapEdgeSet_iff E(H i) ⟨e', he'⟩).mpr hi⟩

/-- Multigraph isomorphisms preserve and reflect `IsHamiltonDecomposition` for spanning families. -/
theorem Iso.isHamiltonDecomposition_iff {ι : Type*} {H : ι → Graph α β} (f : G.Iso G')
    (hHG : ∀ i, H i ≤s G) : IsHamiltonDecomposition G' (fun i ↦ G'.restrict (f.mapEdgeSet E(H i))) ↔
      IsHamiltonDecomposition G H :=
  ⟨fun h' ↦ (funext fun i ↦ restrict_symm_mapEdgeSet f (hHG i)) ▸ h'.map_iso f.symm,
    fun h ↦ h.map_iso f⟩

/-- Multigraph isomorphisms preserve and reflect `IsHamiltonDecomposableInto`. -/
theorem Iso.isHamiltonDecomposableInto_iff (f : G.Iso G') {h : ℕ} :
    IsHamiltonDecomposableInto G' h ↔ IsHamiltonDecomposableInto G h :=
  ⟨fun ⟨_, hH⟩ ↦ ⟨_, hH.map_iso f.symm⟩, fun ⟨_, hH⟩ ↦ ⟨_, hH.map_iso f⟩⟩

/-- Multigraph isomorphisms preserve and reflect `IsHamiltonDecomposable`. -/
theorem Iso.isHamiltonDecomposable_iff (f : G.Iso G') :
    IsHamiltonDecomposable G' ↔ IsHamiltonDecomposable G :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ Iso.isHamiltonDecomposableInto_iff f

private theorem ofSimpleGraph_isSpanningSubgraph_iff {V : Type*} {S C : SimpleGraph V} :
    _root_.Graph.ofSimpleGraph C ≤s _root_.Graph.ofSimpleGraph S ↔ C ≤ S :=
  ⟨fun h x y hxy ↦ (ofSimpleGraph_adj_iff x y).mp (((ofSimpleGraph_adj_iff x y).mpr hxy).mono h.le),
    fun h ↦ ⟨⟨subset_rfl, fun _ _ _ he ↦ by
      rw [ofSimpleGraph_isLink] at he ⊢; exact ⟨he.1, _root_.SimpleGraph.edgeSet_mono h he.2⟩⟩,
      rfl⟩⟩

/-- `ofSimpleGraph C` is a Hamiltonian cycle subgraph of `ofSimpleGraph S` iff `C` is of `S`. -/
theorem isHamiltonianCycleSubgraph_ofSimpleGraph_iff {V : Type*} {S C : SimpleGraph V} :
    IsHamiltonianCycleSubgraph (_root_.Graph.ofSimpleGraph S) (_root_.Graph.ofSimpleGraph C) ↔
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph S C := by
  classical
  rw [isHamiltonianCycleSubgraph_iff, PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff,
    ofSimpleGraph_isSpanningSubgraph_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, p, hp, hE⟩ ↦ ?_, fun ⟨w, p, hp, hadj⟩ ↦ ?_⟩
  · refine ⟨w, p.toSimpleGraph,
      _root_.SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
        ⟨(Walk.isCycle_toSimpleGraph_iff p).mpr hp.2.1,
          fun v ↦ Walk.support_toSimpleGraph p ▸ hp.2.2 v (by simp)⟩, fun x y ↦ ?_⟩
    rw [← C.mem_edgeSet, ← edgeSet_ofSimpleGraph, hE, Walk.edges_toSimpleGraph, mem_ofPred_eq]
  · refine ⟨w, p.toGraph, ⟨by simp, (_root_.SimpleGraph.Walk.isCycle_toGraph_iff p).mpr hp.isCycle,
      fun v _ ↦ _root_.SimpleGraph.Walk.support_toGraph p ▸ hp.mem_support v⟩, ?_⟩
    rw [edgeSet_ofSimpleGraph, _root_.SimpleGraph.Walk.edges_toGraph]
    exact Set.ext fun e ↦ Sym2.ind (fun x y ↦ C.mem_edgeSet.trans (hadj x y)) e

/-- `Graph.ofSimpleGraph ∘ H` is a Hamilton decomposition of `Graph.ofSimpleGraph S` iff `H` is. -/
theorem isHamiltonDecomposition_ofSimpleGraph_iff {V ι : Type*} {S : SimpleGraph V}
    {H : ι → SimpleGraph V} :
    IsHamiltonDecomposition (_root_.Graph.ofSimpleGraph S)
      (fun i ↦ _root_.Graph.ofSimpleGraph (H i)) ↔
        PaperLib.SimpleGraph.IsHamiltonDecomposition S H := by
  rw [isHamiltonDecomposition_iff, PaperLib.SimpleGraph.isHamiltonDecomposition_iff]
  simp_rw [isHamiltonianCycleSubgraph_ofSimpleGraph_iff, edgeSet_ofSimpleGraph,
    ← _root_.SimpleGraph.disjoint_edgeSet, ← _root_.SimpleGraph.edgeSet_iSup,
    _root_.SimpleGraph.edgeSet_inj]

/-- **Simple-to-Multigraph Bridge**: `Graph.ofSimpleGraph S` is Hamilton-decomposable into `h`
cycles if and only if `S` is. -/
theorem isHamiltonDecomposableInto_ofSimpleGraph_iff {V : Type*} {S : SimpleGraph V} {h : ℕ} :
    IsHamiltonDecomposableInto (_root_.Graph.ofSimpleGraph S) h ↔
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto S h := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨H, hH⟩ ↦ ⟨_, isHamiltonDecomposition_ofSimpleGraph_iff.mpr hH⟩⟩
  let H : Fin h → SimpleGraph V := fun i ↦ _root_.SimpleGraph.fromEdgeSet E(M i)
  have hM_eq : ∀ i, M i = _root_.Graph.ofSimpleGraph (H i) := fun i ↦ by
    have hspan : M i ≤s _root_.Graph.ofSimpleGraph S := (hM.1 i).isSpanningSubgraph
    have hsub : E(M i) ⊆ S.edgeSet := by simpa using hspan.le.edgeSet_mono
    have hdiag : Disjoint E(M i) Sym2.diagSet :=
      disjoint_left.mpr fun _ he hd ↦ S.not_isDiag_of_mem_edgeSet (hsub he) hd
    have hedge : (H i).edgeSet = E(M i) := by
      rw [_root_.SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdiag]
    have hCS : H i ≤ S := _root_.SimpleGraph.edgeSet_subset_edgeSet.mp (hedge ▸ hsub)
    exact (Compatible.of_le_le hspan.le (ofSimpleGraph_isSpanningSubgraph_iff.mpr hCS).le).ext
      hspan.vertexSet_eq (by rw [edgeSet_ofSimpleGraph, hedge])
  rw [funext hM_eq] at hM; exact ⟨H, isHamiltonDecomposition_ofSimpleGraph_iff.mp hM⟩

/-- `Graph.ofSimpleGraph S` is Hamilton-decomposable if and only if `S` is Hamilton-decomposable. -/
theorem isHamiltonDecomposable_ofSimpleGraph_iff {V : Type*} {S : SimpleGraph V} :
    IsHamiltonDecomposable (_root_.Graph.ofSimpleGraph S) ↔
      PaperLib.SimpleGraph.IsHamiltonDecomposable S :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ isHamiltonDecomposableInto_ofSimpleGraph_iff
end MultigraphDecomposition
end PaperLib.Graph

/-! ### Part 1 (Continued): Simple-Graph Degree & $2$-Factor Characterizations -/

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

section Characterizations
variable {V : Type*} {G C P : SimpleGraph V}

private theorem encard_incidenceSet_ofSimpleGraph (C : SimpleGraph V) (v : V) :
    ((_root_.Graph.ofSimpleGraph C).incidenceSet v).encard = (C.neighborSet v).encard := by
  have hinj : Injective (fun w : V ↦ s(v, w)) := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [_root_.Graph.incidenceSet_ofSimpleGraph, ← hinj.encard_image]; congr 1
  refine (Set.ext fun e ↦ Sym2.ind (fun x y ↦ ?_) e).symm
  simp only [mem_image, mem_neighborSet, C.mk'_mem_incidenceSet_iff]
  exact ⟨fun ⟨w, hvw, heq⟩ ↦ (Sym2.eq_iff.mp heq).elim
    (fun ⟨hx, hy⟩ ↦ by subst hx hy; exact ⟨hvw, .inl rfl⟩)
    (fun ⟨hx, hy⟩ ↦ by subst hx hy; exact ⟨hvw.symm, .inr rfl⟩),
    fun ⟨hxy, hvx⟩ ↦ hvx.elim (fun h ↦ by subst h; exact ⟨y, hxy, rfl⟩)
      (fun h ↦ by subst h; exact ⟨x, hxy.symm, Sym2.eq_swap⟩)⟩

private theorem path_incidence_eq_ofSimpleGraph {u v : V} {p : P.Walk u v}
    (hadj : ∀ x y : V, P.Adj x y ↔ s(x, y) ∈ p.edges) (w : V) :
    {e ∈ (_root_.Graph.ofSimpleGraph P).incidenceSet w | e ∈ p.toGraph.edges} =
      (_root_.Graph.ofSimpleGraph P).incidenceSet w := by
  refine Subset.antisymm (fun _ h ↦ h.1) fun e he ↦ ⟨he, ?_⟩
  rw [_root_.SimpleGraph.Walk.edges_toGraph]
  have heE : e ∈ P.edgeSet :=
    P.incidenceSet_subset w (_root_.Graph.incidenceSet_ofSimpleGraph P w ▸ he)
  exact Sym2.ind (fun x y hxy ↦ (hadj x y).mp (P.mem_edgeSet.mp hxy)) e heE

/-- When `u ≠ v`, the start vertex `u` has neighbor-set `encard` equal to `1` in `P`. -/
theorem IsHamiltonianPathSubgraph.encard_neighborSet_left {u v : V}
    (h : IsHamiltonianPathSubgraph G P u v) (huv : u ≠ v) : (P.neighborSet u).encard = 1 := by
  classical
  obtain ⟨_, p, hp, hadj⟩ := isHamiltonianPathSubgraph_iff.mp h
  rw [← encard_incidenceSet_ofSimpleGraph P u, ← path_incidence_eq_ofSimpleGraph hadj u]
  exact (PaperLib.Graph.isPath_encard_incidence_edges
    ((Walk.isPath_toGraph_iff p).mpr hp.isPath) huv).1

/-- When `u ≠ v`, the end vertex `v` has neighbor-set `encard` equal to `1` in `P`. -/
theorem IsHamiltonianPathSubgraph.encard_neighborSet_right {u v : V}
    (h : IsHamiltonianPathSubgraph G P u v) (huv : u ≠ v) : (P.neighborSet v).encard = 1 :=
  h.symm.encard_neighborSet_left huv.symm

/-- Any internal vertex `w` (`w ≠ u`, `w ≠ v`) has neighbor-set `encard` equal to `2` in `P`. -/
theorem IsHamiltonianPathSubgraph.encard_neighborSet_of_ne {u v w : V}
    (h : IsHamiltonianPathSubgraph G P u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (P.neighborSet w).encard = 2 := by
  classical
  obtain ⟨_, p, hp, hadj⟩ := isHamiltonianPathSubgraph_iff.mp h
  have huv : u ≠ v := fun heq ↦ by
    subst heq; have hsupp := Walk.nil_iff_support_eq.mp (Walk.isPath_iff_nil.mp hp.isPath)
    have hmem := hp.mem_support w; rw [hsupp, List.mem_singleton] at hmem; exact hwu hmem
  rw [← encard_incidenceSet_ofSimpleGraph P w, ← path_incidence_eq_ofSimpleGraph hadj w]
  refine (PaperLib.Graph.isPath_encard_incidence_edges ((Walk.isPath_toGraph_iff p).mpr hp.isPath)
    huv).2.2 w ?_ hwu hwv
  rw [Walk.support_toGraph]; exact hp.mem_support w

/-- **Connected $2$-Factor Characterization**: `C` is a Hamiltonian cycle subgraph of `G` iff `V` is
finite and nonempty, `C` is a `2`-factor of `G`, and `C.Connected`. -/
theorem isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected :
    IsHamiltonianCycleSubgraph G C ↔
      Finite V ∧ Nonempty V ∧ G.IsKFactor C 2 ∧ C.Connected := by
  have hconn : (_root_.Graph.ofSimpleGraph C).Connected ↔ C.Connected := by
    rw [_root_.Graph.connected_iff_forall_reachable, _root_.SimpleGraph.connected_iff,
      _root_.Graph.vertexSet_ofSimpleGraph, ← Set.nonempty_iff_univ_nonempty, and_comm]
    simp [_root_.SimpleGraph.Preconnected, _root_.SimpleGraph.reachable_ofSimpleGraph_iff]
  rw [← PaperLib.Graph.isHamiltonianCycleSubgraph_ofSimpleGraph_iff,
    PaperLib.Graph.isHamiltonianCycleSubgraph_iff_spanning_two_regular_connected,
    PaperLib.Graph.ofSimpleGraph_isSpanningSubgraph_iff,
    hconn, isKFactor_iff]
  simp only [_root_.Graph.vertexSet_ofSimpleGraph, finite_univ_iff,
    ← Set.nonempty_iff_univ_nonempty, mem_univ, forall_true_left,
    _root_.Graph.eDegree_eq_encard_incidenceSet, encard_incidenceSet_ofSimpleGraph]; tauto

/-- Every Hamiltonian cycle subgraph of `G` is a `2`-factor of `G`. -/
theorem IsHamiltonianCycleSubgraph.isKFactor_two (h : IsHamiltonianCycleSubgraph G C) :
    G.IsKFactor C 2 := (isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.mp h).2.2.1

/-- On a finite vertex type, `C` is a Hamiltonian cycle subgraph of `G` iff `C` is a `2`-factor of
`G` and `C.IsHamiltonian`. -/
theorem isHamiltonianCycleSubgraph_iff_isKFactor_two_and_isHamiltonian
    [Fintype V] [DecidableEq V] : IsHamiltonianCycleSubgraph G C ↔
      G.IsKFactor C 2 ∧ C.IsHamiltonian :=
  ⟨fun h ↦ ⟨h.isKFactor_two,
    let ⟨_, _, _, hp, _⟩ := isHamiltonianCycleSubgraph_iff.mp h; hp.isHamiltonian⟩,
    fun ⟨hfac, hham⟩ ↦ isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.mpr
      ⟨inferInstance, hham.nonempty, hfac, hham.connected⟩⟩

/-- A finite simple graph `G` has a Hamiltonian cycle subgraph iff `Fintype.card V ≠ 1` and
`G.IsHamiltonian`. -/
theorem exists_isHamiltonianCycleSubgraph_iff_isHamiltonian [Fintype V] [DecidableEq V] :
    (∃ C, IsHamiltonianCycleSubgraph G C) ↔ Fintype.card V ≠ 1 ∧ G.IsHamiltonian := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨hne1, hham⟩ ↦ ?_⟩
  · have h3 := hC.three_le_natCard; rw [Nat.card_eq_fintype_card] at h3
    exact ⟨by omega,
      ((isHamiltonianCycleSubgraph_iff_isKFactor_two_and_isHamiltonian.mp hC).2).mono hC.le⟩
  · obtain ⟨w, p, hp⟩ := hham hne1
    let C₀ : SimpleGraph V := fromEdgeSet {e : Sym2 V | e ∈ p.edges}
    have hCG : C₀ ≤ G := fun _ _ hxy ↦ by
      dsimp only [C₀] at hxy; rw [fromEdgeSet_adj] at hxy
      exact G.mem_edgeSet.mp (p.edges_subset_edgeSet hxy.1)
    have hpC : ∀ e ∈ p.edges, e ∈ C₀.edgeSet := fun e he ↦
      Sym2.ind (fun x y he ↦ by
        rw [C₀.mem_edgeSet]; dsimp only [C₀]; rw [fromEdgeSet_adj]
        exact ⟨he, (G.mem_edgeSet.mp (p.edges_subset_edgeSet he)).ne⟩) e he
    refine ⟨C₀, isHamiltonianCycleSubgraph_iff.mpr ⟨hCG, w, p.transfer C₀ hpC, hp.transfer hpC,
      fun x y ↦ ?_⟩⟩
    rw [Walk.edges_transfer]; dsimp only [C₀]; rw [fromEdgeSet_adj, mem_ofPred_eq]
    exact ⟨And.left, fun hm ↦ ⟨hm, (G.mem_edgeSet.mp (p.edges_subset_edgeSet hm)).ne⟩⟩

/-- Every Hamilton decomposition of `G` is a `2`-factorization of `G`. -/
theorem IsHamiltonDecomposition.isKFactorization {ι : Type*} {H : ι → SimpleGraph V}
    (hH : IsHamiltonDecomposition G H) : G.IsKFactorization 2 H :=
  isKFactorization_iff.mpr ⟨fun i ↦ (hH.1 i).isKFactor_two, hH.2.1, hH.2.2⟩

/-- A locally finite graph with a `Fintype` Hamilton decomposition has degree `2 * Fintype.card ι`.
-/
theorem IsHamiltonDecomposition.isRegularOfDegree [G.LocallyFinite] {ι : Type*} [Fintype ι]
    {H : ι → SimpleGraph V} (hH : IsHamiltonDecomposition G H) :
    G.IsRegularOfDegree (2 * Fintype.card ι) :=
  Nat.mul_comm (Fintype.card ι) 2 ▸ hH.isKFactorization.isRegularOfDegree

/-- Over nonempty `ι`, `H` is a Hamilton decomposition iff `V` is finite and nonempty, `H` is a
`2`-factorization, and each `H i` is connected. -/
theorem isHamiltonDecomposition_iff_isKFactorization_two_and_connected {ι : Type*} [Nonempty ι]
    {H : ι → SimpleGraph V} : IsHamiltonDecomposition G H ↔
      Finite V ∧ Nonempty V ∧ G.IsKFactorization 2 H ∧ ∀ i, (H i).Connected := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [isHamiltonDecomposition_iff, isKFactorization_iff]
  simp_rw [isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected]
  exact ⟨fun ⟨hall, hdisj, hsup⟩ ↦
    ⟨(hall i₀).1, (hall i₀).2.1, ⟨fun i ↦ (hall i).2.2.1, hdisj, hsup⟩, fun i ↦ (hall i).2.2.2⟩,
    fun ⟨hfin, hne, ⟨hfac, hdisj, hsup⟩, hconn⟩ ↦
      ⟨fun i ↦ ⟨hfin, hne, hfac i, hconn i⟩, hdisj, hsup⟩⟩

/-- For `(2 * h)`-regular locally finite `G` with `0 < h`, `IsHamiltonDecomposable G` iff
`IsHamiltonDecomposableInto G h`. -/
theorem isHamiltonDecomposable_iff_of_isRegularOfDegree [G.LocallyFinite] {h : ℕ} (hh : 0 < h)
    (hreg : G.IsRegularOfDegree (2 * h)) :
    IsHamiltonDecomposable G ↔ IsHamiltonDecomposableInto G h := by
  refine ⟨fun ⟨h', hh', H, hH⟩ ↦ ?_, fun hd ↦ ⟨h, hh, hd⟩⟩
  obtain ⟨v₀⟩ := (hH.1 ⟨0, hh'⟩).nonempty
  have h1 : G.degree v₀ = 2 * h := hreg v₀
  have h2 : G.degree v₀ = 2 * h' := by simpa using hH.isRegularOfDegree v₀
  exact (show h' = h by omega) ▸ ⟨H, hH⟩
end Characterizations

/-! ### Part 3: Domain-Authentic Positive and Negative Witnesses -/

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is Hamilton-decomposable into `1` cycle. -/
theorem isHamiltonDecomposableInto_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsHamiltonDecomposableInto (cycleGraph n) 1 := by
  have hreg : (cycleGraph n).IsRegularOfDegree 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact fun _ ↦ cycleGraph_degree_three_le
  have hcyc : IsHamiltonianCycleSubgraph (cycleGraph n) (cycleGraph n) :=
    isHamiltonianCycleSubgraph_iff_isKFactor_two_and_isHamiltonian.mpr
      ⟨isKFactor_iff_isRegularOfDegree.mpr ⟨le_rfl, hreg⟩, isHamiltonian_cycleGraph hn⟩
  exact ⟨fun _ ↦ cycleGraph n, fun _ ↦ hcyc, Subsingleton.pairwise, iSup_const⟩

/-- Negative witness on `Fin 4`: $K_4$ is Hamiltonian yet not Hamilton-decomposable. -/
theorem not_isHamiltonDecomposable_top_fin_four :
    ¬ IsHamiltonDecomposable (⊤ : SimpleGraph (Fin 4)) := by
  rintro ⟨h, -, _, hH⟩
  have hdeg0 : (⊤ : SimpleGraph (Fin 4)).degree 0 = 2 * h := by
    simpa using hH.isRegularOfDegree 0
  have htop : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by simp
  omega
end PaperLib.SimpleGraph

namespace PaperLib.Graph
open _root_.Graph

/-- The $4$-edge banana multigraph on `Bool` and `Fin 4` is loopless. -/
local instance instLooplessBananaBoolFinFour :
    (_root_.Graph.banana false true (Set.univ : Set (Fin 4))).Loopless where
  not_isLoopAt _ _ := by simp [banana_isLoopAt]

/-- The $4$-edge banana multigraph on `Bool` is not simple (`0 ≠ 1` are parallel edges). -/
theorem not_simple_banana_bool_fin_four :
    ¬ (_root_.Graph.banana false true (Set.univ : Set (Fin 4))).Simple := by
  intro _
  have h0 : (_root_.Graph.banana false true (Set.univ : Set (Fin 4))).IsLink 0 false true := by
    simp [banana_isLink]
  have h1 : (_root_.Graph.banana false true (Set.univ : Set (Fin 4))).IsLink 1 false true := by
    simp [banana_isLink]
  exact absurd (h0.eq h1) (by decide)

/-- The $4$-edge banana multigraph `Graph.banana false true (Set.univ : Set (Fin 4))` is
$4$-regular. -/
theorem isRegularOfDegree_banana_bool_fin_four :
    ∀ x ∈ V(_root_.Graph.banana false true (Set.univ : Set (Fin 4))),
      (_root_.Graph.banana false true (Set.univ : Set (Fin 4))).eDegree x = 4 := by
  have hcard : (Set.univ : Set (Fin 4)).encard = (4 : ℕ) := by
    rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rintro (_ | _) _
  · rw [eDegree_banana_left _ (by decide), hcard]; rfl
  · rw [eDegree_banana_right _ (by decide), hcard]; rfl

/-- Positive non-simple multigraph witness: `Graph.banana false true (Set.univ : Set (Fin 4))` is
Hamilton-decomposable into `2` digon Hamiltonian cycles. -/
theorem isHamiltonDecomposableInto_banana_bool_fin_four :
    IsHamiltonDecomposableInto (_root_.Graph.banana false true (Set.univ : Set (Fin 4))) 2 := by
  let F : Fin 2 → Set (Fin 4) := ![{0, 1}, {2, 3}]
  let H : Fin 2 → Graph Bool (Fin 4) := fun i ↦ _root_.Graph.banana false true (F i)
  refine ⟨H, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hFne : (F i).Nonempty := by fin_cases i <;> exact ⟨_, .inl rfl⟩
    refine isHamiltonianCycleSubgraph_iff_spanning_two_regular_connected.mpr
      ⟨IsSpanningSubgraph.banana_mono (subset_univ _), Set.toFinite _, ⟨false, by simp⟩,
        ?_, componentCount_eq_one_iff.mp (componentCount_banana hFne)⟩
    have hFi : (F i).encard = (2 : ℕ) := by
      fin_cases i <;> [exact encard_pair (by decide); exact encard_pair (by decide)]
    rintro (_ | _) _
    · rw [eDegree_banana_left _ (by decide), hFi]; rfl
    · rw [eDegree_banana_right _ (by decide), hFi]; rfl
  · fin_cases i <;> fin_cases j <;> [exact absurd rfl hij; skip; skip; exact absurd rfl hij] <;>
      · rw [disjoint_left]; rintro e (rfl | rfl) (h | h) <;> nomatch h
  · ext e; simp only [mem_iUnion, H, edgeSet_banana]
    fin_cases e <;> [exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, .inl rfl⟩⟩;
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, .inr rfl⟩⟩;
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, .inl rfl⟩⟩;
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, .inr rfl⟩⟩]
end PaperLib.Graph
