module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Pancyclicity

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Vertex-Pancyclicity, Edge-Pancyclicity, and Separating Witnesses

This module develops local pancyclicity on finite simple graphs: vertex-pancyclicity at a single
vertex (`PaperLib.SimpleGraph.IsPancyclicVertex`) and globally
(`PaperLib.SimpleGraph.IsVertexPancyclic`), as well as edge-pancyclicity at an edge
(`PaperLib.SimpleGraph.IsPancyclicEdge`) and globally (`PaperLib.SimpleGraph.IsEdgePancyclic`). It
establishes monotonicity under spanning-subgraph inclusion (for vertex-pancyclicity and individual
pancyclic vertices/edges), graph-isomorphism invariance, rotation and `cycleGraph`-homomorphism
characterizations, the implication hierarchy from edge-pancyclicity
through vertex-pancyclicity to pancyclicity and Hamiltonicity, and concrete separating witnesses
including the diamond graph $K_4 - e$ (`PaperLib.SimpleGraph.diamondGraphZeroOne`).

## Main declarations

* `PaperLib.SimpleGraph.IsPancyclicVertex`, `PaperLib.SimpleGraph.isPancyclicVertex_def`,
  `PaperLib.SimpleGraph.isPancyclicVertex_iff`, `PaperLib.SimpleGraph.IsPancyclicVertex.mono`,
  `PaperLib.SimpleGraph.Iso.isPancyclicVertex_iff`,
  `PaperLib.SimpleGraph.isPancyclicVertex_iff_exists_mem_support`,
  `PaperLib.SimpleGraph.isPancyclicVertex_iff_exists_cycleGraph_hom`: single-vertex pancyclicity,
  monotonicity, isomorphism transfer, rotation characterization, and injective `cycleGraph`
  homomorphism characterization.
* `PaperLib.SimpleGraph.IsVertexPancyclic`, `PaperLib.SimpleGraph.isVertexPancyclic_def`,
  `PaperLib.SimpleGraph.isVertexPancyclic_iff`, `PaperLib.SimpleGraph.IsVertexPancyclic.mono`,
  `PaperLib.SimpleGraph.Iso.isVertexPancyclic_iff`,
  `PaperLib.SimpleGraph.IsVertexPancyclic.isPancyclic`,
  `PaperLib.SimpleGraph.IsVertexPancyclic.isHamiltonian`: global vertex-pancyclicity and
  implications to pancyclicity and Hamiltonicity.
* `PaperLib.SimpleGraph.IsPancyclicEdge`, `PaperLib.SimpleGraph.isPancyclicEdge_def`,
  `PaperLib.SimpleGraph.isPancyclicEdge_iff`, `PaperLib.SimpleGraph.IsPancyclicEdge.mono`,
  `PaperLib.SimpleGraph.Iso.isPancyclicEdge_iff`, `PaperLib.SimpleGraph.isPancyclicEdge_sym2_iff`,
  `PaperLib.SimpleGraph.IsPancyclicEdge.isPancyclicVertex`: single-edge pancyclicity, unordered-pair
  form, and propagation to incident vertices.
* `PaperLib.SimpleGraph.IsEdgePancyclic`, `PaperLib.SimpleGraph.isEdgePancyclic_def`,
  `PaperLib.SimpleGraph.isEdgePancyclic_iff`, `PaperLib.SimpleGraph.Iso.isEdgePancyclic_iff`,
  `PaperLib.SimpleGraph.IsEdgePancyclic.isVertexPancyclic`,
  `PaperLib.SimpleGraph.IsEdgePancyclic.isPancyclic`: global edge-pancyclicity and implications to
  vertex-pancyclicity and pancyclicity.
* `PaperLib.SimpleGraph.isEdgePancyclic_top_fin4`,
  `PaperLib.SimpleGraph.isVertexPancyclic_top_fin4`,
  `PaperLib.SimpleGraph.not_isVertexPancyclic_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isPancyclicEdge_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isEdgePancyclic_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isVertexPancyclic_top_fin2`,
  `PaperLib.SimpleGraph.diamondGraphZeroOne`, `PaperLib.SimpleGraph.diamondGraphZeroOne_def`,
  `PaperLib.SimpleGraph.diamondGraphZeroOne_adj`,
  `PaperLib.SimpleGraph.isVertexPancyclic_diamondGraphZeroOne`,
  `PaperLib.SimpleGraph.not_isPancyclicEdge_diamondGraphZeroOne_two_three`,
  `PaperLib.SimpleGraph.not_isEdgePancyclic_diamondGraphZeroOne`: positive, negative, order-guard,
  and $K_4 - e$ separating witnesses.

## References

* Leyou Xu, Bo Zhou, *On $k$-connected vertex-pancyclic graphs without pancyclic edges*,
  arXiv:2605.21165 (2026) (source licensed under CC BY 4.0).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Vertex-pancyclicity predicates and API -/

section VertexPancyclicityAPI

/-- A vertex `v` of a finite simple graph `G` is *pancyclic* if `3 ≤ Fintype.card V` and for every
integer `m` with `3 ≤ m ≤ Fintype.card V`, there is a cycle in `G` based at `v` of length `m`. -/
@[expose]
def IsPancyclicVertex {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  3 ≤ Fintype.card V ∧
    ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V → ∃ c : G.Walk v v, c.IsCycle ∧ c.length = m

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPancyclicVertex`. -/
theorem isPancyclicVertex_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    IsPancyclicVertex G v =
      (3 ≤ Fintype.card V ∧
        ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V → ∃ c : G.Walk v v, c.IsCycle ∧ c.length = m) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPancyclicVertex`. -/
@[grind =]
theorem isPancyclicVertex_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} :
    IsPancyclicVertex G v ↔
      3 ≤ Fintype.card V ∧
        ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V → ∃ c : G.Walk v v, c.IsCycle ∧ c.length = m :=
  Iff.rfl

/-- Vertex-level pancyclicity is upward closed under spanning-subgraph inclusion. -/
theorem IsPancyclicVertex.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    {v : V} (hG : IsPancyclicVertex G v) : IsPancyclicVertex H v := by
  obtain ⟨hcard, hall⟩ := isPancyclicVertex_iff.mp hG
  refine isPancyclicVertex_iff.mpr ⟨hcard, fun m hm3 hm_le ↦ ?_⟩
  obtain ⟨c, hc, hlen⟩ := hall m hm3 hm_le
  exact ⟨c.mapLe hle, hc.mapLe hle, (Walk.length_mapLe hle c).trans hlen⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsPancyclicVertex`. -/
theorem Iso.isPancyclicVertex_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    IsPancyclicVertex G v ↔ IsPancyclicVertex H (e v) := by
  have hcard : Fintype.card V = Fintype.card W := e.card_eq
  constructor
  · intro hv
    obtain ⟨h3, hall⟩ := PaperLib.SimpleGraph.isPancyclicVertex_iff.mp hv
    refine PaperLib.SimpleGraph.isPancyclicVertex_iff.mpr ⟨hcard ▸ h3, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨c, hc, hlen⟩ := hall m hm3 (hcard ▸ hm_le)
    exact ⟨c.map e.toHom, hc.map e.injective, (Walk.length_map e.toHom c).trans hlen⟩
  · intro hv
    obtain ⟨h3, hall⟩ := PaperLib.SimpleGraph.isPancyclicVertex_iff.mp hv
    refine PaperLib.SimpleGraph.isPancyclicVertex_iff.mpr ⟨hcard.symm ▸ h3, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨c, hc, hlen⟩ := hall m hm3 (hcard.symm ▸ hm_le)
    refine ⟨(c.map e.symm.toHom).copy (e.symm_apply_apply v) (e.symm_apply_apply v), ?_, ?_⟩
    · rw [Walk.isCycle_copy]
      exact hc.map e.symm.injective
    · simpa using hlen

/-- A vertex `v` is pancyclic in `G` if and only if `3 ≤ Fintype.card V` and for every
`3 ≤ m ≤ Fintype.card V` there exists some cycle of length `m` in `G` whose support contains
`v`. -/
theorem isPancyclicVertex_iff_exists_mem_support {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : V} :
    IsPancyclicVertex G v ↔
      3 ≤ Fintype.card V ∧
        ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V →
          ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m ∧ v ∈ c.support := by
  classical
  constructor
  · intro hv
    obtain ⟨hcard, hall⟩ := isPancyclicVertex_iff.mp hv
    refine ⟨hcard, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨c, hc, hlen⟩ := hall m hm3 hm_le
    exact ⟨v, c, hc, hlen, c.start_mem_support⟩
  · rintro ⟨hcard, hv⟩
    refine isPancyclicVertex_iff.mpr ⟨hcard, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨u, c, hc, hlen, hv_supp⟩ := hv m hm3 hm_le
    exact ⟨c.rotate v hv_supp, (c.isCycle_rotate hv_supp).mpr hc,
      (c.length_rotate v hv_supp).trans hlen⟩

/-- A vertex `v` is pancyclic in `G` if and only if `3 ≤ Fintype.card V` and for every
`3 ≤ m ≤ Fintype.card V` there exists an injective graph homomorphism `f : cycleGraph m →g G`
whose range contains `v`. -/
theorem isPancyclicVertex_iff_exists_cycleGraph_hom {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : V} :
    IsPancyclicVertex G v ↔
      3 ≤ Fintype.card V ∧
        ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V →
          ∃ f : cycleGraph m →g G, Function.Injective f ∧ v ∈ Set.range f := by
  classical
  constructor
  · intro hv
    obtain ⟨hcard, hall⟩ := isPancyclicVertex_iff.mp hv
    refine ⟨hcard, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := hall m hm3 hm_le
    have hc3 : 3 ≤ c.length := hc.three_le_length
    have : NeZero c.length := ⟨by omega⟩
    let fFun : Fin c.length → V := fun i ↦ c.getVert i.val
    have hf_inj : Function.Injective fFun := fun i j hij ↦ Fin.ext <|
      hc.getVert_injOn' i.isLt j.isLt hij
    have hf_step : ∀ i : Fin c.length, G.Adj (fFun i) (fFun (i + 1)) := fun i ↦ by
      dsimp only [fFun]
      have hone : (1 : Fin c.length).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : i.val + 1 = c.length
      · have hi1 : (i + 1).val = 0 := by rw [Fin.val_add, hone, hlast, Nat.mod_self]
        have hi_pen : i.val = c.length - 1 := by omega
        rw [hi1, Walk.getVert_zero, hi_pen]
        exact c.adj_penultimate hc.not_nil
      · have hi1 : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]
        rw [hi1]
        exact c.adj_getVert_succ (by omega)
    refine ⟨⟨fFun, fun {a b} hab ↦ ?_⟩, hf_inj, ⟨⟨0, by omega⟩, c.getVert_zero⟩⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
    · exact hf_step a
    · exact (hf_step b).symm
  · rintro ⟨hcard, hv⟩
    rw [isPancyclicVertex_iff_exists_mem_support]
    refine ⟨hcard, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨f, hf_inj, i, rfl⟩ := hv m hm3 hm_le
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    refine ⟨f 0, (cycleGraph.cycle k).map f, cycleGraph.isCycle_cycle.map hf_inj, ?_, ?_⟩
    · rw [Walk.length_map, cycleGraph.length_cycle]
    · rw [Walk.support_map]
      exact List.mem_map_of_mem (cycleGraph.mem_support_cycle i)

/-- A finite simple graph `G` is *vertex-pancyclic* if `3 ≤ Fintype.card V` and every vertex
`v : V` is pancyclic in `G`. -/
@[expose]
def IsVertexPancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, IsPancyclicVertex G v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsVertexPancyclic`. -/
theorem isVertexPancyclic_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsVertexPancyclic G = (3 ≤ Fintype.card V ∧ ∀ v : V, IsPancyclicVertex G v) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsVertexPancyclic`. -/
@[grind =]
theorem isVertexPancyclic_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsVertexPancyclic G ↔ 3 ≤ Fintype.card V ∧ ∀ v : V, IsPancyclicVertex G v :=
  Iff.rfl

/-- Vertex-pancyclicity is upward closed under spanning-subgraph inclusion. -/
theorem IsVertexPancyclic.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : IsVertexPancyclic G) : IsVertexPancyclic H :=
  isVertexPancyclic_iff.mpr ⟨(isVertexPancyclic_iff.mp hG).1,
    fun v ↦ ((isVertexPancyclic_iff.mp hG).2 v).mono hle⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsVertexPancyclic`. -/
theorem Iso.isVertexPancyclic_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsVertexPancyclic G ↔ IsVertexPancyclic H := by
  have hcard : Fintype.card V = Fintype.card W := e.card_eq
  simp only [PaperLib.SimpleGraph.isVertexPancyclic_iff, hcard, e.surjective.forall]
  exact and_congr_right fun _ ↦ forall_congr' fun v ↦ Iso.isPancyclicVertex_iff e v

end VertexPancyclicityAPI

/-! ### 2. Edge-pancyclicity predicates and API -/

section EdgePancyclicityAPI

/-- An unordered pair `e : Sym2 V` is a *pancyclic edge* of a finite simple graph `G` if
`3 ≤ Fintype.card V`, `e ∈ G.edgeSet`, and for every `3 ≤ m ≤ Fintype.card V`, there is a cycle
in `G` of length `m` whose edge list contains `e`. -/
@[expose]
def IsPancyclicEdge {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  3 ≤ Fintype.card V ∧
    e ∈ G.edgeSet ∧
    ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m ∧ e ∈ c.edges

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPancyclicEdge`. -/
theorem isPancyclicEdge_def {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    IsPancyclicEdge G e =
      (3 ≤ Fintype.card V ∧
        e ∈ G.edgeSet ∧
        ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V →
          ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m ∧ e ∈ c.edges) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPancyclicEdge`. -/
@[grind =]
theorem isPancyclicEdge_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    IsPancyclicEdge G e ↔
      3 ≤ Fintype.card V ∧
        e ∈ G.edgeSet ∧
        ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V →
          ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m ∧ e ∈ c.edges :=
  Iff.rfl

/-- Edge-level pancyclicity at a given edge is upward closed under spanning-subgraph inclusion. -/
theorem IsPancyclicEdge.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    {e : Sym2 V} (hG : IsPancyclicEdge G e) : IsPancyclicEdge H e := by
  obtain ⟨hcard, he_mem, hcyc⟩ := isPancyclicEdge_iff.mp hG
  refine isPancyclicEdge_iff.mpr ⟨hcard, edgeSet_mono hle he_mem, fun m hm3 hm_le ↦ ?_⟩
  obtain ⟨u, c, hc, hlen, hec⟩ := hcyc m hm3 hm_le
  exact ⟨u, c.mapLe hle, hc.mapLe hle, (Walk.length_mapLe hle c).trans hlen,
    (Walk.edges_mapLe_eq_edges hle c).symm ▸ hec⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsPancyclicEdge` along `Sym2.map`. -/
theorem Iso.isPancyclicEdge_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (x : Sym2 V) :
    IsPancyclicEdge G x ↔ IsPancyclicEdge H (x.map e) := by
  have hcard : Fintype.card V = Fintype.card W := e.card_eq
  have hinv : (x.map e).map e.symm = x := by
    induction x using Sym2.ind with | _ a b => simp
  simp only [PaperLib.SimpleGraph.isPancyclicEdge_iff, e.map_mem_edgeSet_iff, hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun m ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨u, c, hc, hlen, hmem⟩
    exact ⟨e u, c.map e.toHom, hc.map e.injective, (Walk.length_map e.toHom c).trans hlen,
      Walk.edges_map e.toHom c ▸ List.mem_map_of_mem hmem⟩
  · rintro ⟨w, d, hd, hlen, hmem⟩
    refine ⟨e.symm w, d.map e.symm.toHom, hd.map e.symm.injective,
      (Walk.length_map e.symm.toHom d).trans hlen, ?_⟩
    rw [Walk.edges_map, ← hinv]
    exact List.mem_map_of_mem hmem

/-- Characterization of `PaperLib.SimpleGraph.IsPancyclicEdge` on an explicit edge `s(u, v)` using
cycles based at `u`. -/
theorem isPancyclicEdge_sym2_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} :
    IsPancyclicEdge G s(u, v) ↔
      3 ≤ Fintype.card V ∧
        G.Adj u v ∧
          ∀ m : ℕ, 3 ≤ m → m ≤ Fintype.card V →
            ∃ c : G.Walk u u, c.IsCycle ∧ c.length = m ∧ s(u, v) ∈ c.edges := by
  classical
  constructor
  · intro h
    obtain ⟨hcard, hadj, hcyc⟩ := isPancyclicEdge_iff.mp h
    refine ⟨hcard, G.mem_edgeSet.mp hadj, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨w, c, hc, hlen, hmem⟩ := hcyc m hm3 hm_le
    have hu_supp : u ∈ c.support := c.fst_mem_support_of_mem_edges hmem
    exact ⟨c.rotate u hu_supp, (c.isCycle_rotate hu_supp).mpr hc,
      (c.length_rotate u hu_supp).trans hlen, (c.rotate_edges u hu_supp).mem_iff.mpr hmem⟩
  · rintro ⟨hcard, hadj, hcyc⟩
    refine isPancyclicEdge_iff.mpr ⟨hcard, G.mem_edgeSet.mpr hadj, fun m hm3 hm_le ↦ ?_⟩
    obtain ⟨c, hc, hlen, hmem⟩ := hcyc m hm3 hm_le
    exact ⟨u, c, hc, hlen, hmem⟩

/-- A finite simple graph `G` is *edge-pancyclic* if `3 ≤ Fintype.card V`, `G` has at least one
edge, and every edge `e ∈ G.edgeSet` is pancyclic in `G`. -/
@[expose]
def IsEdgePancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.edgeSet.Nonempty ∧ ∀ e ∈ G.edgeSet, IsPancyclicEdge G e

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEdgePancyclic`. -/
theorem isEdgePancyclic_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsEdgePancyclic G =
      (3 ≤ Fintype.card V ∧ G.edgeSet.Nonempty ∧ ∀ e ∈ G.edgeSet, IsPancyclicEdge G e) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsEdgePancyclic`. -/
@[grind =]
theorem isEdgePancyclic_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsEdgePancyclic G ↔
      3 ≤ Fintype.card V ∧ G.edgeSet.Nonempty ∧ ∀ e ∈ G.edgeSet, IsPancyclicEdge G e :=
  Iff.rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsEdgePancyclic`. -/
theorem Iso.isEdgePancyclic_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : IsEdgePancyclic G ↔ IsEdgePancyclic H := by
  have hcard : Fintype.card V = Fintype.card W := e.card_eq
  have hne : G.edgeSet.Nonempty ↔ H.edgeSet.Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.map e, e.map_mem_edgeSet_iff.mpr hx⟩
    · rintro ⟨y, hy⟩
      exact ⟨y.map e.symm, e.symm.map_mem_edgeSet_iff.mpr hy⟩
  simp only [PaperLib.SimpleGraph.isEdgePancyclic_iff, hcard, hne]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hG y hy ↦ ?_, fun hH x hx ↦ ?_⟩
  · have hx_mem : y.map e.symm ∈ G.edgeSet := e.symm.map_mem_edgeSet_iff.mpr hy
    have heq : (y.map e.symm).map e = y := by
      induction y using Sym2.ind with | _ a b => simp
    exact heq ▸ (Iso.isPancyclicEdge_iff e (y.map e.symm)).mp (hG _ hx_mem)
  · exact (Iso.isPancyclicEdge_iff e x).mpr (hH _ (e.map_mem_edgeSet_iff.mpr hx))

end EdgePancyclicityAPI

/-! ### 3. Implication hierarchy between local and global pancyclicity -/

section LocalPancyclicityHierarchy

/-- Any endpoint of a pancyclic edge in `G` is a pancyclic vertex of `G`. -/
theorem IsPancyclicEdge.isPancyclicVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (he : IsPancyclicEdge G e) {v : V} (hv : v ∈ e) :
    IsPancyclicVertex G v := by
  classical
  obtain ⟨hcard, _, hall⟩ := isPancyclicEdge_iff.mp he
  refine isPancyclicVertex_iff.mpr ⟨hcard, fun m hm3 hm_le ↦ ?_⟩
  obtain ⟨u, c, hc, hlen, hmem⟩ := hall m hm3 hm_le
  have hv_supp : v ∈ c.support := Walk.mem_support_of_mem_edges hmem hv
  exact ⟨c.rotate v hv_supp, (c.isCycle_rotate hv_supp).mpr hc,
    (c.length_rotate v hv_supp).trans hlen⟩

/-- Every vertex-pancyclic graph is pancyclic. -/
theorem IsVertexPancyclic.isPancyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsVertexPancyclic G) : IsPancyclic G := by
  obtain ⟨hcard, hall⟩ := isVertexPancyclic_iff.mp hG
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine isPancyclic_iff.mpr ⟨hcard, fun ℓ h3 hℓ ↦ ?_⟩
  obtain ⟨c, hc, hlen⟩ := (isPancyclicVertex_iff.mp (hall v)).2 ℓ h3 hℓ
  exact (cycleGraph_isContained_iff (by omega)).mpr ⟨v, c, hc, hlen⟩

/-- Every vertex-pancyclic graph is Hamiltonian. -/
theorem IsVertexPancyclic.isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsVertexPancyclic G) : G.IsHamiltonian :=
  hG.isPancyclic.isHamiltonian

/-- Every edge-pancyclic graph is vertex-pancyclic. -/
theorem IsEdgePancyclic.isVertexPancyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsEdgePancyclic G) : IsVertexPancyclic G := by
  classical
  obtain ⟨hcard, hne, hall⟩ := isEdgePancyclic_iff.mp hG
  refine isVertexPancyclic_iff.mpr ⟨hcard, fun v ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨u, c, hc, hlen, _⟩ :=
    (isPancyclicEdge_iff.mp (hall e₀ he₀)).2.2 (Fintype.card V) hcard le_rfl
  have hham : c.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen⟩
  obtain ⟨e, he_edges, hv_e⟩ :=
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp (hham.mem_support v)
  exact (hall e (c.edges_subset_edgeSet he_edges)).isPancyclicVertex hv_e

/-- Every edge-pancyclic graph is pancyclic. -/
theorem IsEdgePancyclic.isPancyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsEdgePancyclic G) : IsPancyclic G :=
  hG.isVertexPancyclic.isPancyclic

end LocalPancyclicityHierarchy

/-! ### 4. Concrete positive, negative, and separating witnesses -/

section LocalPancyclicityWitnesses

private lemma isCycle_three_of_adj {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  simp [hab.ne, hab.ne.symm, hbc.ne, hca.ne, hca.ne.symm]

private lemma isCycle_four_of_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda .nil)))).IsCycle := by
  rw [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  simp [hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, hac, hac.symm, hbd]

/-- Positive witness: the complete graph `(⊤ : SimpleGraph (Fin 4))` is edge-pancyclic. -/
theorem isEdgePancyclic_top_fin4 : IsEdgePancyclic (⊤ : SimpleGraph (Fin 4)) := by
  refine isEdgePancyclic_iff.mpr ⟨by decide, ⟨s(0, 1), by decide⟩, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using he
    have hcard2 : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
        Finset.card_pair hab]
    obtain ⟨c, d, hcd, hset⟩ := Finset.card_eq_two.mp hcard2
    have hc_mem : c ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by
      rw [hset]; exact Finset.mem_insert_self c {d}
    have hd_mem : d ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hc_mem hd_mem
    refine isPancyclicEdge_sym2_iff.mpr ⟨by decide, (top_adj a b).mpr hab, fun m hm3 hm_le ↦ ?_⟩
    rw [Fintype.card_fin] at hm_le
    rcases (by omega : m = 3 ∨ m = 4) with rfl | rfl
    · let w := Walk.cons ((top_adj a b).mpr hab) (Walk.cons ((top_adj b c).mpr (Ne.symm hc_mem.2))
        (Walk.cons ((top_adj c a).mpr hc_mem.1) .nil))
      exact ⟨w, isCycle_three_of_adj _ _ _, rfl, by simp [w]⟩
    · let w := Walk.cons ((top_adj a b).mpr hab) (Walk.cons ((top_adj b c).mpr (Ne.symm hc_mem.2))
        (Walk.cons ((top_adj c d).mpr hcd) (Walk.cons ((top_adj d a).mpr hd_mem.1) .nil)))
      exact ⟨w, isCycle_four_of_adj _ _ _ _ (Ne.symm hc_mem.1) (Ne.symm hd_mem.2), rfl,
        by simp [w]⟩

/-- Positive witness: the complete graph `(⊤ : SimpleGraph (Fin 4))` is vertex-pancyclic. -/
theorem isVertexPancyclic_top_fin4 : IsVertexPancyclic (⊤ : SimpleGraph (Fin 4)) :=
  isEdgePancyclic_top_fin4.isVertexPancyclic

private lemma not_exists_three_walk_cycleGraph_four :
    ¬ ∃ (u : Fin 4) (c : (cycleGraph 4).Walk u u), c.length = 3 := by
  rintro ⟨u, c, hlen⟩
  have hpar : ∀ x y : Fin 4, (cycleGraph 4).Adj x y → x.val % 2 ≠ y.val % 2 := fun x y hadj ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · rw [Fin.val_add, Fin.val_one']; omega
    · rw [Fin.val_add, Fin.val_one']; omega
  have h01 := hpar (c.getVert 0) (c.getVert 1) (c.adj_getVert_succ (by omega))
  have h12 := hpar (c.getVert 1) (c.getVert 2) (c.adj_getVert_succ (by omega))
  have h23 := hpar (c.getVert 2) (c.getVert 3) (c.adj_getVert_succ (by omega))
  have h3eq0 : c.getVert 3 = c.getVert 0 := by
    rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
  rw [h3eq0] at h23
  omega

/-- Negative witness: `cycleGraph 4` is not vertex-pancyclic because it contains no `3`-cycle. -/
theorem not_isVertexPancyclic_cycleGraph_four : ¬ IsVertexPancyclic (cycleGraph 4) := by
  intro h
  obtain ⟨c, _, hlen⟩ :=
    (isPancyclicVertex_iff.mp ((isVertexPancyclic_iff.mp h).2 0)).2 3 (by decide) (by decide)
  exact not_exists_three_walk_cycleGraph_four ⟨0, c, hlen⟩

/-- Negative witness: no pair `e : Sym2 (Fin 4)` is a pancyclic edge of `cycleGraph 4`. -/
theorem not_isPancyclicEdge_cycleGraph_four (e : Sym2 (Fin 4)) :
    ¬ IsPancyclicEdge (cycleGraph 4) e := by
  intro h
  obtain ⟨u, c, _, hlen, _⟩ := (isPancyclicEdge_iff.mp h).2.2 3 (by decide) (by decide)
  exact not_exists_three_walk_cycleGraph_four ⟨u, c, hlen⟩

/-- Negative witness: `cycleGraph 4` is not edge-pancyclic. -/
theorem not_isEdgePancyclic_cycleGraph_four : ¬ IsEdgePancyclic (cycleGraph 4) := by
  intro h
  have h01 := (isEdgePancyclic_iff.mp h).2.2 s(0, 1) (by decide)
  exact not_isPancyclicEdge_cycleGraph_four s(0, 1) h01

/-- Order-guard witness: `(⊤ : SimpleGraph (Fin 2))` is not vertex-pancyclic, showing the
necessity of the `3 ≤ Fintype.card V` guard in `PaperLib.SimpleGraph.IsVertexPancyclic`. -/
theorem not_isVertexPancyclic_top_fin2 : ¬ IsVertexPancyclic (⊤ : SimpleGraph (Fin 2)) := by
  intro h
  have hcard : 3 ≤ Fintype.card (Fin 2) := (isVertexPancyclic_iff.mp h).1
  rw [Fintype.card_fin] at hcard
  omega

/-- The diamond graph $K_4 - e$ on `Fin 4`, obtained from the complete graph on four vertices by
deleting the single edge `s(0, 1)`. -/
@[expose]
def diamondGraphZeroOne : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 1)
  symm.symm _ _ h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.diamondGraphZeroOne`. -/
theorem diamondGraphZeroOne_def :
    diamondGraphZeroOne = SimpleGraph.mk
      (fun u v : Fin 4 ↦ u ≠ v ∧ s(u, v) ≠ s(0, 1))
      ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      ⟨fun _ h ↦ h.1 rfl⟩ :=
  rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.diamondGraphZeroOne`. -/
@[simp, grind =]
theorem diamondGraphZeroOne_adj (u v : Fin 4) :
    diamondGraphZeroOne.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 1) :=
  Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.diamondGraphZeroOne`. -/
instance instDecidableRelDiamondGraphZeroOne : DecidableRel diamondGraphZeroOne.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(0, 1)))

/-- Separating witness (positive half): `diamondGraphZeroOne` is vertex-pancyclic. -/
theorem isVertexPancyclic_diamondGraphZeroOne : IsVertexPancyclic diamondGraphZeroOne := by
  refine isVertexPancyclic_iff.mpr
    ⟨by decide, fun v ↦ isPancyclicVertex_iff.mpr ⟨by decide, fun m hm3 hm_le ↦ ?_⟩⟩
  rw [Fintype.card_fin] at hm_le
  rcases (by omega : m = 3 ∨ m = 4) with rfl | rfl
  · by_cases hv1 : v = 1
    · subst hv1
      let c := Walk.cons (by decide : diamondGraphZeroOne.Adj 1 2)
        (Walk.cons (by decide : diamondGraphZeroOne.Adj 2 3)
          (Walk.cons (by decide : diamondGraphZeroOne.Adj 3 1) .nil))
      exact ⟨c, isCycle_three_of_adj _ _ _, rfl⟩
    · let c := Walk.cons (by decide : diamondGraphZeroOne.Adj 0 2)
        (Walk.cons (by decide : diamondGraphZeroOne.Adj 2 3)
          (Walk.cons (by decide : diamondGraphZeroOne.Adj 3 0) .nil))
      have hv_supp : v ∈ c.support := by
        fin_cases v <;> simp_all [c, Walk.support_cons]
      exact ⟨c.rotate v hv_supp, (c.isCycle_rotate hv_supp).mpr (isCycle_three_of_adj _ _ _),
        c.length_rotate v hv_supp⟩
  · let c := Walk.cons (by decide : diamondGraphZeroOne.Adj 0 2)
      (Walk.cons (by decide : diamondGraphZeroOne.Adj 2 1)
        (Walk.cons (by decide : diamondGraphZeroOne.Adj 1 3)
          (Walk.cons (by decide : diamondGraphZeroOne.Adj 3 0) .nil)))
    have hv_supp : v ∈ c.support := by
      fin_cases v <;> simp [c, Walk.support_cons]
    exact ⟨c.rotate v hv_supp,
      (c.isCycle_rotate hv_supp).mpr (isCycle_four_of_adj _ _ _ _ (by decide) (by decide)),
      c.length_rotate v hv_supp⟩

private lemma not_diamondGraphZeroOne_adj_of_ne_two_three {x y : Fin 4}
    (hx2 : x ≠ 2) (hx3 : x ≠ 3) (hy2 : y ≠ 2) (hy3 : y ≠ 3) (hxy : x ≠ y)
    (hadj : diamondGraphZeroOne.Adj x y) : False := by
  have hx01 : x = 0 ∨ x = 1 := by omega
  have hy01 : y = 0 ∨ y = 1 := by omega
  rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
  · exact hxy rfl
  · exact absurd hadj (by decide)
  · exact absurd hadj.symm (by decide)
  · exact hxy rfl

/-- Separating witness (negative half): the central edge `s(2, 3)` of `diamondGraphZeroOne` does
not lie on any `4`-cycle, so `¬ IsPancyclicEdge diamondGraphZeroOne s(2, 3)`. -/
theorem not_isPancyclicEdge_diamondGraphZeroOne_two_three :
    ¬ IsPancyclicEdge diamondGraphZeroOne s(2, 3) := by
  intro h
  obtain ⟨u, c, hc, hlen, hs23⟩ := (isPancyclicEdge_iff.mp h).2.2 4 (by decide) (by decide)
  have h2_supp : (2 : Fin 4) ∈ c.support := c.fst_mem_support_of_mem_edges hs23
  let c' := c.rotate 2 h2_supp
  have hc' : c'.IsCycle := (c.isCycle_rotate h2_supp).mpr hc
  have hlen' : c'.length = 4 := (c.length_rotate 2 h2_supp).trans hlen
  have hs23' : s(2, 3) ∈ c'.edges := (c.rotate_edges 2 h2_supp).mem_iff.mpr hs23
  have hinj : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → c'.getVert i = c'.getVert j → i = j :=
    fun i j hi hj ↦ hc'.getVert_injOn' (by rw [Set.mem_Iio, hlen']; omega)
      (by rw [Set.mem_Iio, hlen']; omega)
  have hv0 : c'.getVert 0 = 2 := c'.getVert_zero
  have hv12 : c'.getVert 1 ≠ c'.getVert 2 := fun heq ↦ by
    have := hinj 1 2 (by omega) (by omega) heq; omega
  have hv23 : c'.getVert 2 ≠ c'.getVert 3 := fun heq ↦ by
    have := hinj 2 3 (by omega) (by omega) heq; omega
  have hv13 : c'.getVert 1 ≠ c'.getVert 3 := fun heq ↦ by
    have := hinj 1 3 (by omega) (by omega) heq; omega
  have hv10 : c'.getVert 1 ≠ 2 := fun heq ↦ by
    have := hinj 1 0 (by omega) (by omega) (heq.trans hv0.symm); omega
  have hv20 : c'.getVert 2 ≠ 2 := fun heq ↦ by
    have := hinj 2 0 (by omega) (by omega) (heq.trans hv0.symm); omega
  have hv30 : c'.getVert 3 ≠ 2 := fun heq ↦ by
    have := hinj 3 0 (by omega) (by omega) (heq.trans hv0.symm); omega
  rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hs23' with h1 | h3
  · have hv1 : c'.getVert 1 = 3 := h1.symm
    have hv23_3 : c'.getVert 2 ≠ 3 := fun heq ↦ hv12 (hv1.trans heq.symm)
    have hv33_3 : c'.getVert 3 ≠ 3 := fun heq ↦ hv13 (hv1.trans heq.symm)
    exact not_diamondGraphZeroOne_adj_of_ne_two_three hv20 hv23_3 hv30 hv33_3 hv23
      (c'.adj_getVert_succ (by omega))
  · have hv3 : c'.getVert 3 = 3 := by
      simpa only [Walk.penultimate, hlen'] using h3.symm
    have hv13_3 : c'.getVert 1 ≠ 3 := fun heq ↦ by
      have := hinj 1 3 (by omega) (by omega) (heq.trans hv3.symm); omega
    have hv23_3 : c'.getVert 2 ≠ 3 := fun heq ↦ hv23 (heq.trans hv3.symm)
    exact not_diamondGraphZeroOne_adj_of_ne_two_three hv10 hv13_3 hv20 hv23_3 hv12
      (c'.adj_getVert_succ (by omega))

/-- Separating witness: `diamondGraphZeroOne` is vertex-pancyclic without being edge-pancyclic. -/
theorem not_isEdgePancyclic_diamondGraphZeroOne : ¬ IsEdgePancyclic diamondGraphZeroOne := fun h ↦
  not_isPancyclicEdge_diamondGraphZeroOne_two_three
    ((isEdgePancyclic_iff.mp h).2.2 s(2, 3) (by decide))

end LocalPancyclicityWitnesses

end PaperLib.SimpleGraph
