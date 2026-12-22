module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card

/-!
# Monitoring Edge-Geodetic Sets in Simple Graphs

An edge $e$ of a simple graph $G$ is *monitored* by a pair of vertices $\{x, y\}$ if $x$ and $y$
lie in the same connected component of $G$ and $e$ belongs to every shortest walk (equivalently,
every shortest path) between $x$ and $y$ in $G$. Equivalently, deleting $e$ strictly increases the
extended graph distance between $x$ and $y$. A *monitoring edge-geodetic set* (MEG-set) of $G$ is
a vertex subset $M \subseteq V(G)$ such that every edge of $G$ is monitored by some pair of
vertices in $M$, and for a finite graph $G$ its *monitoring edge-geodetic number* $\mathrm{meg}(G)$
is the minimum cardinality of a monitoring edge-geodetic set.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.MonitorsEdge`: an edge `e` of `G` is monitored by the vertex pair `{x, y}`.
* `PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet`: a subset `M : Set V` such that every edge of
  `G` is monitored by some pair `x, y ∈ M`.
* `PaperLib.SimpleGraph.monitoringEdgeGeodeticNum`: the minimum cardinality of a finite monitoring
  edge-geodetic set of a finite simple graph `G`.

## Main results

* `PaperLib.SimpleGraph.monitorsEdge_iff_edist_lt_deleteEdges`: `G` has edge `e` monitored by
  `{x, y}` if and only if `G.edist x y < (G.deleteEdges {e}).edist x y`.
* `PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one`: every degree-`1` vertex
  (leaf) belongs to every monitoring edge-geodetic set of `G`.
* `PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.diff_singleton_of_adj_leaf`: removing a
  non-leaf neighbor `u` of a leaf `v` from a monitoring edge-geodetic set yields a monitoring
  edge-geodetic set.
* `PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.diff_finset_of_forall_adj_leaf`: iterated
  removal of any finite set of non-leaf vertices each adjacent to a leaf.
* `PaperLib.SimpleGraph.Iso.monitoringEdgeGeodeticNum_eq`: isomorphism invariance of the monitoring
  edge-geodetic number.

## References

* F. Foucaud, K. Narayanan, and L. Ramasubramony Sulochana, *Monitoring Edge-Geodetic Sets in
  Graphs*, Algorithms and Discrete Applied Mathematics (CALDAM 2023), Lecture Notes in Computer
  Science **13947**, Springer (2023), 245–256, doi:10.1007/978-3-031-25211-2_19.
* J. Haslegrave, *Monitoring edge-geodetic sets: Hardness and graph products*, Discrete Applied
  Mathematics **340** (2023), 79–84, doi:10.1016/j.dam.2023.06.033.
* Giordano Colli, *Monitoring graph edges via shortest paths: computational complexity and
  approximation algorithms*, arXiv:2506.12021 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-! ### Edge Monitoring -/

/-- An edge `e` of a simple graph `G` is **monitored** by the vertex pair `{x, y}` if `e` is an
edge of `G`, `x` and `y` are reachable in `G`, and `e` belongs to every shortest walk from `x` to
`y` in `G`. -/
def MonitorsEdge (G : _root_.SimpleGraph V) (x y : V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ G.Reachable x y ∧
    ∀ p : G.Walk x y, (p.length : ℕ∞) = G.edist x y → e ∈ p.edges

/-- Explicit characterization of `MonitorsEdge`. -/
theorem monitorsEdge_iff {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V} :
    MonitorsEdge G x y e ↔
      e ∈ G.edgeSet ∧ G.Reachable x y ∧
        ∀ p : G.Walk x y, (p.length : ℕ∞) = G.edist x y → e ∈ p.edges :=
  Iff.rfl

/-- Monitoring is symmetric in the two probe vertices. -/
theorem MonitorsEdge.symm {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V}
    (h : MonitorsEdge G x y e) : MonitorsEdge G y x e := by
  refine ⟨h.1, h.2.1.symm, fun p hp => ?_⟩
  have hrev : (p.reverse.length : ℕ∞) = G.edist x y := by
    rw [_root_.SimpleGraph.Walk.length_reverse, hp, _root_.SimpleGraph.edist_comm]
  have he := h.2.2 p.reverse hrev
  simpa only [_root_.SimpleGraph.Walk.edges_reverse, List.mem_reverse] using he

/-- Monitoring is symmetric as an equivalence. -/
theorem monitorsEdge_comm {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V} :
    MonitorsEdge G x y e ↔ MonitorsEdge G y x e :=
  ⟨MonitorsEdge.symm, MonitorsEdge.symm⟩

/-- A repeated vertex `{x, x}` monitors no edge. -/
@[simp]
theorem not_monitorsEdge_self (G : _root_.SimpleGraph V) (x : V) (e : Sym2 V) :
    ¬ MonitorsEdge G x x e := by
  intro h
  have hnil := h.2.2 _root_.SimpleGraph.Walk.nil (by simp)
  simp at hnil

/-- Any two distinct endpoints of a monitored pair are unequal. -/
theorem MonitorsEdge.ne {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V}
    (h : MonitorsEdge G x y e) : x ≠ y := by
  rintro rfl
  exact not_monitorsEdge_self G x e h

/-- Every edge `s(u, v)` is monitored by its own endpoints `{u, v}`. -/
theorem monitorsEdge_adj {G : _root_.SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    MonitorsEdge G u v s(u, v) := by
  refine ⟨huv, huv.reachable, fun p hp => ?_⟩
  have hlen : p.length = 1 := by
    rw [G.edist_eq_one_iff_adj.2 huv] at hp
    exact Nat.cast_injective hp
  cases p with
  | nil => simp at hlen
  | cons hadj q =>
    simp only [_root_.SimpleGraph.Walk.length_cons, Nat.add_eq_right] at hlen
    cases q with
    | nil => simp
    | cons _ _ => simp at hlen

/-- If `e` is monitored by `{x, y}`, then `e` is an edge of `G`. -/
theorem MonitorsEdge.mem_edgeSet {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V}
    (h : MonitorsEdge G x y e) : e ∈ G.edgeSet :=
  h.1

/-- If `e` is monitored by `{x, y}`, then `x` and `y` are reachable in `G`. -/
theorem MonitorsEdge.reachable {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V}
    (h : MonitorsEdge G x y e) : G.Reachable x y :=
  h.2.1

/-- Transferring a walk that avoids a set of edges into `G.deleteEdges s`. -/
private def walkToDeleteEdges {G : _root_.SimpleGraph V} {s : Set (Sym2 V)} :
    ∀ {x y : V} (p : G.Walk x y), (∀ e ∈ p.edges, e ∉ s) → (G.deleteEdges s).Walk x y
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, h =>
    .cons (by
      rw [_root_.SimpleGraph.deleteEdges_adj]
      exact ⟨hadj, h _ List.mem_cons_self⟩)
      (walkToDeleteEdges q fun e he => h e (List.mem_cons_of_mem _ he))

private theorem length_walkToDeleteEdges {G : _root_.SimpleGraph V} {s : Set (Sym2 V)}
    {x y : V} (p : G.Walk x y) (h : ∀ e ∈ p.edges, e ∉ s) :
    (walkToDeleteEdges p h).length = p.length := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [walkToDeleteEdges, _root_.SimpleGraph.Walk.length_cons]
    rw [ih]

private theorem edges_mapLe {G H : _root_.SimpleGraph V} (h : G ≤ H) {x y : V} (q : G.Walk x y) :
    (q.mapLe h).edges = q.edges := by
  induction q with
  | nil => rfl
  | cons hadj r ih =>
    simp only [_root_.SimpleGraph.Walk.mapLe, _root_.SimpleGraph.Walk.map_cons,
      _root_.SimpleGraph.Walk.edges_cons] at ih ⊢
    exact congrArg (s(_, _) :: ·) ih

/-- **Distance-increase characterization of edge monitoring**: an edge `e` is monitored by `{x, y}`
in `G` if and only if removing `e` strictly increases the extended distance between `x` and `y`. -/
theorem monitorsEdge_iff_edist_lt_deleteEdges {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V} :
    MonitorsEdge G x y e ↔ G.edist x y < (G.deleteEdges {e}).edist x y := by
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hfin : G.edist x y ≠ ⊤ := _root_.SimpleGraph.edist_ne_top_iff_reachable.2 h.2.1
    have hfin' : (G.deleteEdges {e}).edist x y ≠ ⊤ := ne_top_of_le_ne_top hfin hle
    obtain ⟨q, hqlen⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top hfin'
    let q' : G.Walk x y := q.mapLe (G.deleteEdges_le {e})
    have hq'_len : (q'.length : ℕ∞) = G.edist x y := by
      apply le_antisymm
      · calc
          (q'.length : ℕ∞) = (q.length : ℕ∞) := by simp [q']
          _ = (G.deleteEdges {e}).edist x y := hqlen
          _ ≤ G.edist x y := hle
      · exact _root_.SimpleGraph.edist_le q'
    have hemem : e ∈ q'.edges := h.2.2 q' hq'_len
    rw [edges_mapLe] at hemem
    have hsub := q.edges_subset_edgeSet hemem
    rw [_root_.SimpleGraph.edgeSet_deleteEdges] at hsub
    exact hsub.2 (Set.mem_singleton e)
  · intro hlt
    have hfin : G.edist x y ≠ ⊤ := ne_top_of_lt hlt
    have hreach : G.Reachable x y := _root_.SimpleGraph.edist_ne_top_iff_reachable.1 hfin
    have he : e ∈ G.edgeSet := by
      by_contra hne
      have hdel : G.deleteEdges {e} = G := by
        rw [_root_.SimpleGraph.deleteEdges_eq_inter_edgeSet,
          Set.singleton_inter_eq_empty.2 hne, _root_.SimpleGraph.deleteEdges_empty]
      rw [hdel] at hlt
      exact lt_irrefl _ hlt
    refine ⟨he, hreach, fun p hp => ?_⟩
    by_contra hnot
    let q := walkToDeleteEdges (s := {e}) p fun e' he' hmem =>
      hnot ((Set.mem_singleton_iff.1 hmem) ▸ he')
    have hle : (G.deleteEdges {e}).edist x y ≤ G.edist x y := by
      rw [← hp, ← length_walkToDeleteEdges p]
      exact _root_.SimpleGraph.edist_le q
    exact not_lt_of_ge hle hlt

/-- Equivalent form of `MonitorsEdge` using `SimpleGraph.Walk.IsPath`: every shortest walk is a
path, so quantifying over shortest paths is equivalent to quantifying over shortest walks. -/
theorem monitorsEdge_iff_forall_isPath {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V} :
    MonitorsEdge G x y e ↔
      e ∈ G.edgeSet ∧ G.Reachable x y ∧
        ∀ p : G.Walk x y, p.IsPath → (p.length : ℕ∞) = G.edist x y → e ∈ p.edges := by
  classical
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun p _ hp => h.2.2 p hp⟩
  · rintro ⟨he, hreach, hall⟩
    refine ⟨he, hreach, fun p hp => ?_⟩
    have hbypass_len : (p.bypass.length : ℕ∞) = G.edist x y := by
      apply le_antisymm
      · calc
          (p.bypass.length : ℕ∞) ≤ (p.length : ℕ∞) :=
            Nat.cast_le.2 p.length_bypass_le_length
          _ = G.edist x y := hp
      · exact _root_.SimpleGraph.edist_le p.bypass
    have he_bypass := hall p.bypass p.bypass_isPath hbypass_len
    exact _root_.SimpleGraph.Walk.edges_bypass_subset_edges p he_bypass

/-- Graph isomorphisms preserve `MonitorsEdge`. -/
theorem Iso.monitorsEdge_iff {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (φ : G ≃g H) {x y : V} {e : Sym2 V} :
    MonitorsEdge H (φ x) (φ y) (Sym2.map φ e) ↔ MonitorsEdge G x y e := by
  rw [monitorsEdge_iff_edist_lt_deleteEdges, monitorsEdge_iff_edist_lt_deleteEdges]
  have h1 : H.edist (φ x) (φ y) = G.edist x y := φ.edist_eq x y
  let ψ : G.deleteEdges {e} ≃g H.deleteEdges {Sym2.map φ e} :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
          RelIso.coe_fn_toEquiv, _root_.SimpleGraph.Iso.map_adj_iff]
        have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
        constructor
        · rintro ⟨hab, hne⟩
          exact ⟨hab, fun heq => hne (congrArg (Sym2.map φ) heq)⟩
        · rintro ⟨hab, hne⟩
          exact ⟨hab, fun heq => hne (hinj heq)⟩ }
  have h2 : (H.deleteEdges {Sym2.map φ e}).edist (φ x) (φ y) =
      (G.deleteEdges {e}).edist x y := ψ.edist_eq x y
  rw [h1, h2]

/-! ### Monitoring Edge-Geodetic Sets -/

/-- A subset `M` of vertices of `G` is a **monitoring edge-geodetic set** (MEG-set) if every edge
of `G` is monitored by some pair of vertices in `M`. -/
def IsMonitoringEdgeGeodeticSet (G : _root_.SimpleGraph V) (M : Set V) : Prop :=
  ∀ e ∈ G.edgeSet, ∃ x ∈ M, ∃ y ∈ M, MonitorsEdge G x y e

/-- Explicit characterization of `IsMonitoringEdgeGeodeticSet`. -/
theorem isMonitoringEdgeGeodeticSet_iff {G : _root_.SimpleGraph V} {M : Set V} :
    IsMonitoringEdgeGeodeticSet G M ↔
      ∀ e ∈ G.edgeSet, ∃ x ∈ M, ∃ y ∈ M, MonitorsEdge G x y e :=
  Iff.rfl

/-- The full vertex set is always a monitoring edge-geodetic set. -/
theorem isMonitoringEdgeGeodeticSet_univ (G : _root_.SimpleGraph V) :
    IsMonitoringEdgeGeodeticSet G Set.univ := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    exact ⟨u, Set.mem_univ u, v, Set.mem_univ v, monitorsEdge_adj he⟩

/-- Any superset of a monitoring edge-geodetic set is a monitoring edge-geodetic set. -/
theorem IsMonitoringEdgeGeodeticSet.mono {G : _root_.SimpleGraph V} {M N : Set V}
    (hM : IsMonitoringEdgeGeodeticSet G M) (hMN : M ⊆ N) :
    IsMonitoringEdgeGeodeticSet G N := fun e he => by
  obtain ⟨x, hx, y, hy, hmon⟩ := hM e he
  exact ⟨x, hMN hx, y, hMN hy, hmon⟩

/-- Every vertex subset is a monitoring edge-geodetic set of the edgeless graph. -/
@[simp]
theorem isMonitoringEdgeGeodeticSet_bot (M : Set V) :
    IsMonitoringEdgeGeodeticSet (⊥ : _root_.SimpleGraph V) M := fun _ he => by
  simp at he

/-- The empty set is a monitoring edge-geodetic set if and only if `G` has no edges. -/
@[simp]
theorem isMonitoringEdgeGeodeticSet_empty_iff {G : _root_.SimpleGraph V} :
    IsMonitoringEdgeGeodeticSet G ∅ ↔ G = ⊥ := by
  constructor
  · intro h
    ext u v
    simp only [_root_.SimpleGraph.bot_adj, iff_false]
    intro huv
    obtain ⟨_, hx, _, _, _⟩ := h s(u, v) huv
    exact hx
  · rintro rfl
    exact isMonitoringEdgeGeodeticSet_bot ∅

/-- Graph isomorphisms preserve monitoring edge-geodetic sets under images. -/
theorem Iso.isMonitoringEdgeGeodeticSet_image_iff {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) (M : Set V) :
    IsMonitoringEdgeGeodeticSet H (φ '' M) ↔ IsMonitoringEdgeGeodeticSet G M := by
  constructor
  · intro hH e he
    have he' : Sym2.map φ e ∈ H.edgeSet := by
      induction e using Sym2.ind with
      | _ u v => exact φ.map_rel_iff.2 he
    obtain ⟨x', ⟨x, hx, rfl⟩, y', ⟨y, hy, rfl⟩, hmon⟩ := hH _ he'
    exact ⟨x, hx, y, hy, (Iso.monitorsEdge_iff φ).1 hmon⟩
  · intro hG e he
    have he' : Sym2.map φ.symm e ∈ G.edgeSet := by
      induction e using Sym2.ind with
      | _ u v => exact φ.symm.map_rel_iff.2 he
    obtain ⟨x, hx, y, hy, hmon⟩ := hG _ he'
    have hmap : Sym2.map φ (Sym2.map φ.symm e) = e := by
      induction e using Sym2.ind with
      | _ a b =>
        change s(φ (φ.symm a), φ (φ.symm b)) = s(a, b)
        simp
    refine ⟨φ x, ⟨x, hx, rfl⟩, φ y, ⟨y, hy, rfl⟩, ?_⟩
    rw [← hmap]
    exact (Iso.monitorsEdge_iff φ).2 hmon

/-- Graph isomorphisms preserve monitoring edge-geodetic sets under preimages. -/
theorem Iso.isMonitoringEdgeGeodeticSet_preimage_iff {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) (N : Set W) :
    IsMonitoringEdgeGeodeticSet G (φ ⁻¹' N) ↔ IsMonitoringEdgeGeodeticSet H N := by
  have himg : φ '' (φ ⁻¹' N) = N := Set.image_preimage_eq N φ.surjective
  rw [← Iso.isMonitoringEdgeGeodeticSet_image_iff φ, himg]

/-! ### Monitoring Edge-Geodetic Number -/

/-- The **monitoring edge-geodetic number** of a simple graph `G`: the minimum cardinality of a
finite monitoring edge-geodetic set of `G` (or `0` if none exists). -/
noncomputable def monitoringEdgeGeodeticNum (G : _root_.SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ M : Finset V, IsMonitoringEdgeGeodeticSet G (M : Set V) ∧ M.card = k}

/-- Every finite simple graph attains its monitoring edge-geodetic number. -/
theorem exists_isMonitoringEdgeGeodeticSet_card_eq [Finite V] (G : _root_.SimpleGraph V) :
    ∃ M : Finset V,
      IsMonitoringEdgeGeodeticSet G (M : Set V) ∧ M.card = monitoringEdgeGeodeticNum G := by
  have := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ M : Finset V,
      IsMonitoringEdgeGeodeticSet G (M : Set V) ∧ M.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simpa using isMonitoringEdgeGeodeticSet_univ G,
      Finset.card_univ⟩
  exact Nat.sInf_mem hne

/-- The monitoring edge-geodetic number is at most the cardinality of any finite MEG-set. -/
theorem monitoringEdgeGeodeticNum_le_card {G : _root_.SimpleGraph V} {M : Finset V}
    (hM : IsMonitoringEdgeGeodeticSet G (M : Set V)) :
    monitoringEdgeGeodeticNum G ≤ M.card :=
  Nat.sInf_le ⟨M, hM, rfl⟩

/-- Lower-bound characterization of `monitoringEdgeGeodeticNum`. -/
theorem le_monitoringEdgeGeodeticNum_iff [Finite V] {G : _root_.SimpleGraph V} {k : ℕ} :
    k ≤ monitoringEdgeGeodeticNum G ↔
      ∀ M : Finset V, IsMonitoringEdgeGeodeticSet G (M : Set V) → k ≤ M.card := by
  constructor
  · intro hk M hM
    exact hk.trans (monitoringEdgeGeodeticNum_le_card hM)
  · intro h
    obtain ⟨M, hM, hcard⟩ := exists_isMonitoringEdgeGeodeticSet_card_eq G
    rw [← hcard]
    exact h M hM

/-- The monitoring edge-geodetic number never exceeds the number of vertices. -/
theorem monitoringEdgeGeodeticNum_le_fintype_card [Fintype V] (G : _root_.SimpleGraph V) :
    monitoringEdgeGeodeticNum G ≤ Fintype.card V := by
  simpa using monitoringEdgeGeodeticNum_le_card (M := Finset.univ) (by
    simpa using isMonitoringEdgeGeodeticSet_univ G)

/-- The monitoring edge-geodetic number of the edgeless graph is `0`. -/
@[simp]
theorem monitoringEdgeGeodeticNum_bot :
    monitoringEdgeGeodeticNum (⊥ : _root_.SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (by
    have h0 : IsMonitoringEdgeGeodeticSet (⊥ : _root_.SimpleGraph V) ((∅ : Finset V) : Set V) := by
      simp
    simpa using monitoringEdgeGeodeticNum_le_card h0)

/-- The monitoring edge-geodetic number vanishes if and only if the graph has no edges. -/
@[simp]
theorem monitoringEdgeGeodeticNum_eq_zero_iff [Finite V] {G : _root_.SimpleGraph V} :
    monitoringEdgeGeodeticNum G = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    obtain ⟨M, hM, hcard⟩ := exists_isMonitoringEdgeGeodeticSet_card_eq G
    rw [h0, Finset.card_eq_zero] at hcard
    subst hcard
    simpa using hM
  · rintro rfl
    exact monitoringEdgeGeodeticNum_bot

/-- Every finite graph with at least one edge has monitoring edge-geodetic number at least `2`. -/
theorem two_le_monitoringEdgeGeodeticNum_of_ne_bot [Finite V] {G : _root_.SimpleGraph V}
    (hG : G ≠ ⊥) : 2 ≤ monitoringEdgeGeodeticNum G := by
  rw [le_monitoringEdgeGeodeticNum_iff]
  intro M hM
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra hall
    push Not at hall
    apply hG
    ext u v
    simp [hall u v]
  obtain ⟨u, v, huv⟩ := hex
  obtain ⟨x, hx, y, hy, hmon⟩ := hM s(u, v) huv
  have hxy : x ≠ y := hmon.ne
  exact Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩

/-- Isomorphic finite simple graphs have the same monitoring edge-geodetic number. -/
theorem Iso.monitoringEdgeGeodeticNum_eq [Finite V] [Finite W] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) :
    monitoringEdgeGeodeticNum G = monitoringEdgeGeodeticNum H := by
  classical
  apply le_antisymm
  · obtain ⟨N, hN, hcard⟩ := exists_isMonitoringEdgeGeodeticSet_card_eq H
    let M : Finset V := N.image φ.symm
    have hM : IsMonitoringEdgeGeodeticSet G (M : Set V) := by
      have hcoe : (M : Set V) = φ ⁻¹' (N : Set W) := by
        ext v
        simp only [M, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_preimage]
        exact ⟨fun ⟨w, hw, hvw⟩ => by rwa [← hvw, φ.apply_symm_apply],
          fun hv => ⟨φ v, hv, φ.symm_apply_apply v⟩⟩
      rw [hcoe]
      exact (Iso.isMonitoringEdgeGeodeticSet_preimage_iff φ (N : Set W)).2 hN
    calc
      monitoringEdgeGeodeticNum G ≤ M.card := monitoringEdgeGeodeticNum_le_card hM
      _ = N.card := Finset.card_image_of_injective N φ.symm.injective
      _ = monitoringEdgeGeodeticNum H := hcard
  · obtain ⟨M, hM, hcard⟩ := exists_isMonitoringEdgeGeodeticSet_card_eq G
    let N : Finset W := M.image φ
    have hN : IsMonitoringEdgeGeodeticSet H (N : Set W) := by
      have hcoe : (N : Set W) = φ '' (M : Set V) := by simp [N]
      rw [hcoe]
      exact (Iso.isMonitoringEdgeGeodeticSet_image_iff φ (M : Set V)).2 hM
    calc
      monitoringEdgeGeodeticNum H ≤ N.card := monitoringEdgeGeodeticNum_le_card hN
      _ = M.card := Finset.card_image_of_injective M φ.injective
      _ = monitoringEdgeGeodeticNum G := hcard

/-! ### Structural Leaf Lemmas -/

/-- A simple path containing an edge incident to `v` has `v` either as an endpoint or with two
distinct neighbors in `G`. -/
private theorem eq_endpoint_or_exists_two_adj_of_mem_edges {G : _root_.SimpleGraph V} {x y v : V}
    (p : G.Walk x y) (hp : p.IsPath) {u : V} (he : s(u, v) ∈ p.edges) :
    v = x ∨ v = y ∨ ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := by
  induction p with
  | nil => simp at he
  | @cons a b c hab q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have ha_notMem : a ∉ q.support := (List.nodup_cons.1 hp.support_nodup).1
    simp only [_root_.SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with hhead | htail
    · rw [Sym2.eq_iff] at hhead
      rcases hhead with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h2
        cases q with
        | nil => exact Or.inr (Or.inl rfl)
        | @cons _ d _ hbd r =>
          refine Or.inr (Or.inr ⟨a, d, ?_, hab.symm, hbd⟩)
          rintro rfl
          exact ha_notMem (List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support r))
      · exact Or.inl h2
    · rcases ih hq_path htail with rfl | rfl | htwo
      · cases q with
        | nil => exact Or.inr (Or.inl rfl)
        | @cons _ d _ hbd r =>
          refine Or.inr (Or.inr ⟨a, d, ?_, hab.symm, hbd⟩)
          rintro rfl
          exact ha_notMem (List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support r))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr htwo)

/-- **Leaf Lemma**: every vertex of degree `1` belongs to every monitoring edge-geodetic set of
`G`. -/
theorem IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one {G : _root_.SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] (hv : G.degree v = 1) {M : Set V}
    (hM : IsMonitoringEdgeGeodeticSet G M) : v ∈ M := by
  classical
  obtain ⟨u, hvu, huniq⟩ := _root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hv
  obtain ⟨x, hx, y, hy, hmon⟩ := hM s(u, v) hvu.symm
  have hfin : G.edist x y ≠ ⊤ := _root_.SimpleGraph.edist_ne_top_iff_reachable.2 hmon.2.1
  obtain ⟨p, hp_len⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top hfin
  have hb_len : (p.bypass.length : ℕ∞) = G.edist x y :=
    le_antisymm ((Nat.cast_le.2 p.length_bypass_le_length).trans_eq hp_len)
      (_root_.SimpleGraph.edist_le p.bypass)
  have he : s(u, v) ∈ p.bypass.edges := hmon.2.2 p.bypass hb_len
  rcases eq_endpoint_or_exists_two_adj_of_mem_edges p.bypass p.bypass_isPath he with
    rfl | rfl | ⟨w₁, w₂, hne, hw₁, hw₂⟩
  · exact hx
  · exact hy
  · exact absurd ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm) hne

/-- Any walk starting at a leaf `v` (with sole neighbor `u`) to a vertex `y ≠ v` factors as the
edge `v ~ u` followed by a walk from `u` to `y`. -/
private theorem edist_leaf_eq_add_one {G : _root_.SimpleGraph V} {u v y : V}
    (huv : G.Adj u v) (huniq : ∀ w, G.Adj v w → w = u) (hvy : v ≠ y) :
    G.edist v y = G.edist u y + 1 := by
  apply le_antisymm
  · calc
      G.edist v y ≤ G.edist v u + G.edist u y := _root_.SimpleGraph.edist_triangle
      _ = 1 + G.edist u y := by rw [G.edist_eq_one_iff_adj.2 huv.symm]
      _ = G.edist u y + 1 := add_comm _ _
  · by_cases hreach : G.Reachable v y
    · obtain ⟨p, hp_len⟩ :=
        _root_.SimpleGraph.exists_walk_of_edist_ne_top
          (_root_.SimpleGraph.edist_ne_top_iff_reachable.2 hreach)
      cases p with
      | nil => exact absurd rfl hvy
      | @cons _ w _ hvw q =>
        have hwu : w = u := huniq w hvw
        subst hwu
        rw [← hp_len, _root_.SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (_root_.SimpleGraph.edist_le q) 1
    · rw [_root_.SimpleGraph.edist_eq_top_of_not_reachable hreach]
      exact le_top

/-- Every walk from a leaf `v` (sole neighbor `u`) to `y ≠ v` begins with the edge `s(v, u)`. -/
private theorem mem_edges_of_leaf_start {G : _root_.SimpleGraph V} {u v y : V}
    (huniq : ∀ w, G.Adj v w → w = u) (hvy : v ≠ y) (p : G.Walk v y) :
    s(u, v) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl hvy
  | @cons _ w _ hvw q =>
    have hwu : w = u := huniq w hvw
    subst hwu
    simp [Sym2.eq_swap]

/-- Replacing a leaf's sole neighbor `u` by the leaf `v` preserves monitoring of every edge
different from `s(u, v)`. -/
private theorem monitorsEdge_leaf_of_adj {G : _root_.SimpleGraph V} {u v y : V} {e : Sym2 V}
    (huv : G.Adj u v) (huniq : ∀ w, G.Adj v w → w = u)
    (hmon : MonitorsEdge G u y e) (he : e ≠ s(u, v)) :
    MonitorsEdge G v y e := by
  have hvy : v ≠ y := by
    rintro rfl
    have h1 := hmon.2.2 (_root_.SimpleGraph.Walk.cons huv .nil)
      (by simp [G.edist_eq_one_iff_adj.2 huv])
    simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
      List.mem_singleton] at h1
    exact he h1
  refine ⟨hmon.1, huv.symm.reachable.trans hmon.2.1, fun p hp => ?_⟩
  cases p with
  | nil => exact absurd rfl hvy
  | @cons _ w _ hvw q =>
    have hwu : w = u := huniq w hvw
    cases hwu
    rw [edist_leaf_eq_add_one huv huniq hvy, _root_.SimpleGraph.Walk.length_cons,
      Nat.cast_add, Nat.cast_one] at hp
    have hq_len : (q.length : ℕ∞) = G.edist u y := by
      have hfin : G.edist u y ≠ ⊤ := _root_.SimpleGraph.edist_ne_top_iff_reachable.2 hmon.2.1
      lift G.edist u y to ℕ using hfin with d hd
      norm_cast at hp ⊢
      omega
    exact List.mem_cons_of_mem _ (hmon.2.2 q hq_len)

/-- **Superior Leaf Lemma**: if `s(u, v)` is an edge with `v` a leaf (`deg v = 1`) and `u` not a
leaf (`deg u ≠ 1`), then removing `u` from any monitoring edge-geodetic set `M` leaves a
monitoring edge-geodetic set. -/
theorem IsMonitoringEdgeGeodeticSet.diff_singleton_of_adj_leaf {G : _root_.SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet v)] [Fintype (G.neighborSet u)]
    (huv : G.Adj u v) (hv : G.degree v = 1) (hu : G.degree u ≠ 1) {M : Set V}
    (hM : IsMonitoringEdgeGeodeticSet G M) :
    IsMonitoringEdgeGeodeticSet G (M \ {u}) := by
  classical
  obtain ⟨u', hvu', huniq'⟩ := _root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hv
  have huniq : ∀ w, G.Adj v w → w = u := fun w hw =>
    (huniq' w hw).trans (huniq' u huv.symm).symm
  have hvM : v ∈ M := hM.mem_of_degree_eq_one hv
  have hv_mem : v ∈ M \ {u} := ⟨hvM, huv.ne.symm⟩
  intro e he
  by_cases heuv : e = s(u, v)
  · subst heuv
    -- Since `u` is not a leaf and `u ~ v`, `u` has another neighbor `z ≠ v`.
    have hex_z : ∃ z : V, G.Adj u z ∧ z ≠ v := by
      by_contra hno
      push Not at hno
      apply hu
      rw [_root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      exact ⟨v, huv, fun w hw => hno w hw⟩
    obtain ⟨z, huz, hzv⟩ := hex_z
    obtain ⟨x, hxM, y, hyM, hmon_uz⟩ := hM s(u, z) huz
    -- At least one of `x, y` lies outside `{u, v}`.
    have hex_w : ∃ w ∈ M \ {u}, w ≠ v ∧ G.Reachable u w := by
      have hreach_xu : G.Reachable x u := by
        obtain ⟨p, hp⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top
          (_root_.SimpleGraph.edist_ne_top_iff_reachable.2 hmon_uz.2.1)
        have hmem_e := hmon_uz.2.2 p hp
        have hu_supp : u ∈ p.support :=
          _root_.SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem_e
        exact ⟨p.takeUntil u hu_supp⟩
      by_cases hxuv : x = u ∨ x = v
      · by_cases hyuv : y = u ∨ y = v
        · exfalso
          rcases hxuv with rfl | rfl <;> rcases hyuv with rfl | rfl
          · exact not_monitorsEdge_self G _ _ hmon_uz
          · have h1 := hmon_uz.2.2 (_root_.SimpleGraph.Walk.cons huv .nil)
              (by simp [G.edist_eq_one_iff_adj.2 huv])
            simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
              List.mem_singleton, Sym2.eq_iff] at h1
            rcases h1 with ⟨_, rfl⟩ | ⟨h1a, _⟩
            · exact hzv rfl
            · exact huv.ne h1a
          · have h1 := hmon_uz.2.2 (_root_.SimpleGraph.Walk.cons huv.symm .nil)
              (by simp [G.edist_eq_one_iff_adj.2 huv.symm])
            simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
              List.mem_singleton, Sym2.eq_iff] at h1
            rcases h1 with ⟨h1a, _⟩ | ⟨_, rfl⟩
            · exact huv.ne h1a
            · exact hzv rfl
          · exact not_monitorsEdge_self G _ _ hmon_uz
        · push Not at hyuv
          exact ⟨y, ⟨hyM, hyuv.1⟩, hyuv.2, hreach_xu.symm.trans hmon_uz.2.1⟩
      · push Not at hxuv
        exact ⟨x, ⟨hxM, hxuv.1⟩, hxuv.2, hreach_xu.symm⟩
    obtain ⟨w, hwM, hwv, hreach_uw⟩ := hex_w
    refine ⟨v, hv_mem, w, hwM, huv, huv.symm.reachable.trans hreach_uw, fun p _ => ?_⟩
    exact mem_edges_of_leaf_start huniq hwv.symm p
  · obtain ⟨x, hxM, y, hyM, hmon⟩ := hM e he
    by_cases hxu : x = u
    · subst hxu
      have hyu : y ≠ x := hmon.ne.symm
      exact ⟨v, hv_mem, y, ⟨hyM, hyu⟩, monitorsEdge_leaf_of_adj huv huniq hmon heuv⟩
    · by_cases hyu : y = u
      · subst hyu
        exact ⟨x, ⟨hxM, hxu⟩, v, hv_mem,
          (monitorsEdge_leaf_of_adj huv huniq hmon.symm heuv).symm⟩
      · exact ⟨x, ⟨hxM, hxu⟩, y, ⟨hyM, hyu⟩, hmon⟩

/-- Iterated Superior Leaf Lemma: removing any finite set `S` of non-leaf vertices each adjacent
to a leaf preserves the property of being a monitoring edge-geodetic set. -/
theorem IsMonitoringEdgeGeodeticSet.diff_finset_of_forall_adj_leaf
    {G : _root_.SimpleGraph V} [∀ v : V, Fintype (G.neighborSet v)] {S : Finset V}
    (hS : ∀ u ∈ S, G.degree u ≠ 1 ∧ ∃ v : V, G.Adj u v ∧ G.degree v = 1)
    {M : Set V} (hM : IsMonitoringEdgeGeodeticSet G M) :
    IsMonitoringEdgeGeodeticSet G (M \ (S : Set V)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hM
  | @insert u T huT ih =>
    have hT : ∀ w ∈ T, G.degree w ≠ 1 ∧ ∃ v : V, G.Adj w v ∧ G.degree v = 1 :=
      fun w hw => hS w (Finset.mem_insert_of_mem hw)
    have hM' : IsMonitoringEdgeGeodeticSet G (M \ (T : Set V)) := ih hT
    obtain ⟨hu, v, huv, hv⟩ := hS u (Finset.mem_insert_self u T)
    have hM'' := hM'.diff_singleton_of_adj_leaf huv hv hu
    have hset : M \ (insert u T : Finset V) = (M \ (T : Set V)) \ {u} := by
      ext w
      simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe,
        Set.mem_singleton_iff, not_or]
      tauto
    rwa [hset]

/-! ### Private Non-Vacuity and Sharpness Examples -/

private theorem pathGraph_three_isMEG :
    IsMonitoringEdgeGeodeticSet (_root_.SimpleGraph.pathGraph 3)
      ({(0 : Fin 3), (2 : Fin 3)} : Set (Fin 3)) := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    refine ⟨0, Or.inl rfl, 2, Or.inr rfl, he, ?_, fun p hp => ?_⟩
    · have h01 : (_root_.SimpleGraph.pathGraph 3).Adj 0 1 := by
        simp [_root_.SimpleGraph.pathGraph_adj]
      have h12 : (_root_.SimpleGraph.pathGraph 3).Adj 1 2 := by
        simp [_root_.SimpleGraph.pathGraph_adj]
      exact h01.reachable.trans h12.reachable
    · have hdist : (_root_.SimpleGraph.pathGraph 3).edist 0 2 = 2 := by
        apply le_antisymm
        · have h01 : (_root_.SimpleGraph.pathGraph 3).Adj 0 1 := by
            simp [_root_.SimpleGraph.pathGraph_adj]
          have h12 : (_root_.SimpleGraph.pathGraph 3).Adj 1 2 := by
            simp [_root_.SimpleGraph.pathGraph_adj]
          exact _root_.SimpleGraph.edist_le (.cons h01 (.cons h12 .nil))
        · by_contra hlt
          rw [not_le] at hlt
          obtain ⟨q, hq⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
          rw [← hq] at hlt
          have hqlt : q.length < 2 := Nat.cast_lt.1 hlt
          cases q with
          | @cons _ w _ h0w r =>
            cases r with
            | nil =>
              simp [_root_.SimpleGraph.pathGraph_adj] at h0w
            | cons _ _ =>
              simp only [_root_.SimpleGraph.Walk.length_cons] at hqlt
              omega
      rw [hdist] at hp
      have hlen : p.length = 2 := Nat.cast_injective hp
      cases p with
      | @cons _ w _ h0w q =>
        cases q with
        | nil => simp at hlen
        | @cons _ z _ hwz r =>
          cases r with
          | nil =>
            have hw1 : w = 1 := by
              fin_cases w <;> simp [_root_.SimpleGraph.pathGraph_adj] at h0w hwz ⊢
            subst hw1
            simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false]
            fin_cases a <;> fin_cases b <;>
              simp [_root_.SimpleGraph.pathGraph_adj] at he ⊢
          | cons _ _ =>
            simp only [_root_.SimpleGraph.Walk.length_cons] at hlen
            omega

private theorem pathGraph_three_not_isMEG_zero_one :
    ¬ IsMonitoringEdgeGeodeticSet (_root_.SimpleGraph.pathGraph 3)
      ({(0 : Fin 3), (1 : Fin 3)} : Set (Fin 3)) := by
  intro hM
  have hdeg : (_root_.SimpleGraph.pathGraph 3).degree 2 = 1 := by
    rw [_root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨1, by simp [_root_.SimpleGraph.pathGraph_adj], fun w hw => ?_⟩
    fin_cases w <;> simp [_root_.SimpleGraph.pathGraph_adj] at hw ⊢
  have h2 := hM.mem_of_degree_eq_one hdeg
  simp at h2

end SimpleGraph

end PaperLib
