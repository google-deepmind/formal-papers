module

public import PaperLib.Combinatorics.Graph.Biadjacency
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Simple

import Mathlib.Topology.Compactness.Compact

/-!
# Rooted Locally Finite Multigraphs and the Benjamini--Schramm Space

This module develops locally finite multigraphs (`Graph.IsLocallyFinite`), closed radius-`r`
balls and induced ball subgraphs (`Graph.closedBallSet`, `Graph.ballSubgraph`),
multiplicity-preserving multigraph isomorphisms (`Graph.IsMultigraphIso`,
`Graph.IsRootedMultigraphIso`) with König's compactness criterion across finite balls, and the
canonical small quotient `Graph.RootedMultigraphClass : Type` equipped with its
Benjamini--Schramm ultrametric, second-countable Borel structure, and component observables.

## Main declarations

* `Graph.IsLocallyFinite`, `Graph.IsLocallyFinite.locallyFiniteToSimpleGraph`.
* `Graph.closedBallSet`, `Graph.ballSubgraph`, `Graph.ballSubgraph_ballSubgraph_add`,
  `Graph.lt_encard_connectedComponentOf_iff`,
  `Graph.IsLocallyFinite.finite_and_ncard_connectedComponentOf_le_iff`.
* `Graph.IsMultigraphIso`, `Graph.IsRootedMultigraphIso`, `Graph.isMultigraphIso_iff_nonempty_iso`,
  `Graph.forall_ballSubgraph_isRootedMultigraphIso_iff`.
* `Graph.RootedMultigraph`, `Graph.RootedMultigraphClass`, `Graph.rootedComponentClass`,
  `Graph.rootedComponentClass_eq_iff`, `Graph.RootedMultigraphClass.ball`,
  `Graph.RootedMultigraphClass.componentENCard`, `Graph.RootedMultigraphClass.invComponentCard`,
  `Graph.RootedMultigraphClass.instMetricSpace`, `Graph.RootedMultigraphClass.instBorelSpace`.

## References

* Remco van der Hofstad, Manish Pandey, *Connectivity of random graphs after centrality-based
  vertex removal*, arXiv:2303.16596 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Function TopologicalSpace
open scoped Graph Sym2 Topology

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace Graph

/-! ### Locally Finite Multigraphs -/

section LocallyFinite

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- A multigraph `G` is locally finite if every vertex in `V(G)` has a finite incidence set. -/
def IsLocallyFinite (G : Graph α β) : Prop := ∀ x ∈ V(G), (G.incidenceSet x).Finite

/-- Unfolding characterization of `Graph.IsLocallyFinite`. -/
theorem isLocallyFinite_def (G : Graph α β) :
    G.IsLocallyFinite ↔ ∀ x ∈ V(G), (G.incidenceSet x).Finite := Iff.rfl

/-- Vertexwise characterization of `Graph.IsLocallyFinite`. -/
@[simp] theorem isLocallyFinite_iff (G : Graph α β) :
    G.IsLocallyFinite ↔ ∀ x ∈ V(G), (G.incidenceSet x).Finite := Iff.rfl

/-- Every ambient vertex has finite incidence set under `G.IsLocallyFinite`. -/
theorem IsLocallyFinite.finite_incidenceSet (hG : G.IsLocallyFinite) (x : α) :
    (G.incidenceSet x).Finite := by
  by_cases hx : x ∈ V(G); · exact hG x hx
  rw [G.incidenceSet_eq_empty_of_notMem hx]; exact Set.finite_empty

/-- Every multigraph with a finite edge set is locally finite. -/
theorem IsLocallyFinite.of_finite_edgeSet (G : Graph α β) [Finite E(G)] : G.IsLocallyFinite :=
  fun x _ ↦ (Set.toFinite E(G)).subset (G.incidenceSet_subset_edgeSet x)

/-- Local finiteness is inherited by subgraphs `H ≤ G`. -/
theorem IsLocallyFinite.mono (hG : G.IsLocallyFinite) (h : H ≤ G) : H.IsLocallyFinite :=
  fun x hx ↦ (hG x (h.vertexSet_mono hx)).subset fun _ he ↦ he.mono h

/-- Local finiteness is preserved by inducing on an arbitrary ambient set `X`. -/
theorem IsLocallyFinite.induce (hG : G.IsLocallyFinite) (X : Set α) :
    (G.induce X).IsLocallyFinite :=
  fun x _ ↦ (hG.finite_incidenceSet x).subset fun _ ⟨_, hy⟩ ↦ hy.1.inc_left

/-- Local finiteness is preserved by deleting an arbitrary vertex subset `X`. -/
theorem IsLocallyFinite.deleteVerts (hG : G.IsLocallyFinite) (X : Set α) :
    (G.deleteVerts X).IsLocallyFinite := hG.mono deleteVerts_le

/-- Under `G.IsLocallyFinite`, every parallel-edge set `G.linkEdgeSet x y` is finite. -/
theorem IsLocallyFinite.finite_linkEdgeSet (hG : G.IsLocallyFinite) (x y : α) :
    (G.linkEdgeSet x y).Finite :=
  (hG.finite_incidenceSet x).subset (G.linkEdgeSet_subset_incidenceSet_left x y)

/-- Under `G.IsLocallyFinite`, every vertex of `G.toSimpleGraph` has finitely many neighbors. -/
theorem IsLocallyFinite.finite_neighborSet_toSimpleGraph (hG : G.IsLocallyFinite) (v : V(G)) :
    (G.toSimpleGraph.neighborSet v).Finite := by
  have : Finite (G.incidenceSet v.val) := hG v.val v.property
  refine (Set.finite_univ.image fun e : G.incidenceSet v.val ↦
      (⟨e.property.other, e.property.isLink_other.right_mem⟩ : V(G))).subset fun w ⟨_, e, hlink⟩ ↦
    ⟨⟨e, hlink.inc_left⟩, Set.mem_univ _,
      Subtype.ext (hlink.inc_left.isLink_other.right_unique hlink)⟩

/-- A locally finite multigraph has a locally finite underlying simple graph. -/
@[instance_reducible]
noncomputable def IsLocallyFinite.locallyFiniteToSimpleGraph (hG : G.IsLocallyFinite) :
    G.toSimpleGraph.LocallyFinite := fun v ↦ (hG.finite_neighborSet_toSimpleGraph v).fintype

end LocallyFinite

/-! ### Closed Balls, Ball Subgraphs, and Component-versus-Ball Size -/

section Balls

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Closed metric `r`-ball around `o` in `G`, measured in `G.toSimpleGraph.edist`. -/
def closedBallSet (G : Graph α β) (o : α) (r : ℕ) : Set α :=
  {x ∈ V(G) | ∃ (ho : o ∈ V(G)) (hx : x ∈ V(G)), G.toSimpleGraph.edist ⟨o, ho⟩ ⟨x, hx⟩ ≤ r}

/-- Subgraph induced on the closed metric `r`-ball around `o` in `G`. -/
@[expose] def ballSubgraph (G : Graph α β) (o : α) (r : ℕ) : Graph α β :=
  G.induce (G.closedBallSet o r)

@[simp] theorem mem_closedBallSet_iff {o x : α} {r : ℕ} :
    x ∈ G.closedBallSet o r ↔
      ∃ (ho : o ∈ V(G)) (hx : x ∈ V(G)), G.toSimpleGraph.edist ⟨o, ho⟩ ⟨x, hx⟩ ≤ r :=
  ⟨fun h ↦ h.2, fun ⟨ho, hx, hd⟩ ↦ ⟨hx, ho, hx, hd⟩⟩

@[simp] theorem vertexSet_ballSubgraph (G : Graph α β) (o : α) (r : ℕ) :
    V(G.ballSubgraph o r) = G.closedBallSet o r := (rfl)

/-- Every closed ball is a subset of `V(G)`. -/
theorem closedBallSet_subset_vertexSet (G : Graph α β) (o : α) (r : ℕ) :
    G.closedBallSet o r ⊆ V(G) := fun _ hx ↦ hx.1

/-- An actual vertex `o ∈ V(G)` belongs to every closed ball `G.closedBallSet o r`. -/
theorem self_mem_closedBallSet (G : Graph α β) {o : α} (ho : o ∈ V(G)) (r : ℕ) :
    o ∈ G.closedBallSet o r := mem_closedBallSet_iff.mpr ⟨ho, ho, by simp⟩

/-- Membership of `o ∈ V(G)` in `V(G.ballSubgraph o r)`. -/
theorem self_mem_vertexSet_ballSubgraph (G : Graph α β) {o : α} (ho : o ∈ V(G)) (r : ℕ) :
    o ∈ V(G.ballSubgraph o r) := G.self_mem_closedBallSet ho r

/-- The closed `0`-ball around `o ∈ V(G)` is the singleton `{o}`. -/
@[simp] theorem closedBallSet_zero_eq_singleton (G : Graph α β) {o : α} (ho : o ∈ V(G)) :
    G.closedBallSet o 0 = {o} := by
  ext x; simp only [mem_closedBallSet_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    SimpleGraph.edist_eq_zero_iff, Subtype.mk.injEq, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨ho, h ▸ ho, h.symm⟩⟩

/-- Closed balls expand monotonically with the radius. -/
@[gcongr] theorem closedBallSet_mono (G : Graph α β) (o : α) {r s : ℕ} (hrs : r ≤ s) :
    G.closedBallSet o r ⊆ G.closedBallSet o s :=
  fun _ hx ↦ let ⟨ho, hxV, hd⟩ := mem_closedBallSet_iff.mp hx
    mem_closedBallSet_iff.mpr ⟨ho, hxV, hd.trans (Nat.cast_le.mpr hrs)⟩

/-- Under `G.IsLocallyFinite`, every closed ball `G.closedBallSet o r` is finite. -/
theorem IsLocallyFinite.finite_closedBallSet (hG : G.IsLocallyFinite) (o : α) (r : ℕ) :
    (G.closedBallSet o r).Finite := by
  by_cases ho : o ∈ V(G)
  · induction r with
    | zero => rw [G.closedBallSet_zero_eq_singleton ho]; exact Set.finite_singleton o
    | succ r ih =>
      refine (ih.union ((ih.preimage Subtype.val_injective.injOn).biUnion fun y _ ↦
          (hG.finite_neighborSet_toSimpleGraph y).image Subtype.val)).subset fun x hx ↦ ?_
      obtain ⟨_, hxV, hd⟩ := mem_closedBallSet_iff.mp hx
      rcases eq_or_lt_of_le hd with heq | hlt
      · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (k := r + 1)
          (by simpa [Nat.cast_add, Nat.cast_one] using heq)
        have hprev : p.reverse.length = r + 1 := by simp [hp]
        cases hrp : p.reverse with
        | nil => simp [hrp] at hprev
        | @cons _ y _ hadj q =>
          have hq : q.length = r := by simpa [hrp] using hprev
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, mem_closedBallSet_iff.mpr ⟨ho, y.property,
            (SimpleGraph.edist_le q.reverse).trans (by simp [hq])⟩, ⟨x, hxV⟩, hadj.symm, rfl⟩)
      · exact Or.inl (mem_closedBallSet_iff.mpr ⟨ho, hxV,
          (ENat.lt_add_one_iff (ENat.natCast_ne_top r)).mp (by simpa using hlt)⟩)
  · convert Set.finite_empty; ext x; simp [ho]

/-- Under `G.IsLocallyFinite`, every ball subgraph has finitely many edges. -/
theorem IsLocallyFinite.finite_edgeSet_ballSubgraph (hG : G.IsLocallyFinite) (o : α) (r : ℕ) :
    E(G.ballSubgraph o r).Finite :=
  ((hG.finite_closedBallSet o r).biUnion fun x _ ↦ hG.finite_incidenceSet x).subset
    fun _ ⟨x, _, hxy, hx, _⟩ ↦ Set.mem_iUnion₂.mpr ⟨x, hx, hxy.inc_left⟩

/-- Every ball subgraph of a locally finite multigraph is locally finite. -/
theorem ballSubgraph_isLocallyFinite (hG : G.IsLocallyFinite) (o : α) (r : ℕ) :
    (G.ballSubgraph o r).IsLocallyFinite := hG.induce _

private theorem liftWalk_induce {X : Set α} {o : α} {r : ℕ} (ho : o ∈ V(G))
    (hBX : G.closedBallSet o r ⊆ X) :
    ∀ {u v : V(G)} (p : G.toSimpleGraph.Walk u v), G.toSimpleGraph.edist ⟨o, ho⟩ u + p.length ≤ r →
      ∀ (hu : u.val ∈ X) (hv : v.val ∈ X),
        ∃ q : (G.induce X).toSimpleGraph.Walk ⟨u.val, hu⟩ ⟨v.val, hv⟩, q.length = p.length
  | _, _, .nil, _, _, _ => ⟨.nil, rfl⟩
  | u, _, .cons (v := w) hadj p, hlen, hu, hv => by
    have hw : G.toSimpleGraph.edist ⟨o, ho⟩ w + p.length ≤ r := by
      calc G.toSimpleGraph.edist ⟨o, ho⟩ w + p.length
        _ ≤ G.toSimpleGraph.edist ⟨o, ho⟩ u + 1 + p.length := add_le_add_left
            (G.toSimpleGraph.edist_triangle.trans
              (add_le_add_right (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le _)) _
        _ = G.toSimpleGraph.edist ⟨o, ho⟩ u + (p.length + 1 : ℕ) := by push_cast; ring
        _ ≤ r := hlen
    have hwX : w.val ∈ X := hBX (mem_closedBallSet_iff.mpr ⟨ho, w.property, le_self_add.trans hw⟩)
    obtain ⟨hne, e, hlink⟩ := hadj
    obtain ⟨q, hq⟩ := liftWalk_induce ho hBX p hw hwX hv
    exact ⟨.cons ⟨fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), e, hlink, hu, hwX⟩ q,
      congrArg Nat.succ hq⟩

private theorem closedBallSet_induce_eq {X : Set α} {o : α} {r : ℕ} (ho : o ∈ V(G))
    (hBX : G.closedBallSet o r ⊆ X) (hXV : X ⊆ V(G)) :
    (G.induce X).closedBallSet o r = G.closedBallSet o r := by
  have hoX : o ∈ X := hBX (G.self_mem_closedBallSet ho r)
  let hom : (G.induce X).toSimpleGraph →g G.toSimpleGraph :=
    ⟨fun v ↦ ⟨v.val, hXV v.property⟩, fun ⟨hne, e, hl, _, _⟩ ↦
      ⟨fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), e, hl⟩⟩
  ext x; simp only [mem_closedBallSet_iff]
  refine ⟨fun ⟨_, hxX, hd⟩ ↦ ⟨ho, hXV hxX, (hom.edist_le ⟨o, hoX⟩ ⟨x, hxX⟩).trans hd⟩, ?_⟩
  rintro ⟨_, hxV, hd⟩
  have hxX : x ∈ X := hBX (mem_closedBallSet_iff.mpr ⟨ho, hxV, hd⟩)
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt hd (ENat.natCast_lt_top r)))
  obtain ⟨q, hq⟩ := liftWalk_induce ho hBX p (by simpa [hp] using hd) hoX hxX
  exact ⟨hoX, hxX, (SimpleGraph.edist_le q).trans (by simpa [hq, hp] using hd)⟩

private theorem induce_induce_of_subset (G : Graph α β) {X Y : Set α} (hYX : Y ⊆ X) :
    (G.induce X).induce Y = G.induce Y := by
  ext e x y; · rfl
  simp only [induce_isLink]
  exact ⟨fun ⟨⟨hl, _, _⟩, hx, hy⟩ ↦ ⟨hl, hx, hy⟩,
    fun ⟨hl, hx, hy⟩ ↦ ⟨⟨hl, hYX hx, hYX hy⟩, hx, hy⟩⟩

/-- For every `o ∈ V(G)` and `r : ℕ`, `G.ballSubgraph o r` is connected. -/
theorem ballSubgraph_connected (G : Graph α β) {o : α} (ho : o ∈ V(G)) (r : ℕ) :
    (G.ballSubgraph o r).Connected := by
  rw [connected_iff_toSimpleGraph_connected]
  have hoB := G.self_mem_vertexSet_ballSubgraph ho r
  have hreach : ∀ u : V(G.ballSubgraph o r),
      (G.ballSubgraph o r).toSimpleGraph.Reachable ⟨o, hoB⟩ u := fun u ↦ by
    obtain ⟨_, _, hd⟩ := mem_closedBallSet_iff.mp u.property
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_of_lt (lt_of_le_of_lt hd (ENat.natCast_lt_top r)))
    obtain ⟨q, -⟩ := liftWalk_induce ho subset_rfl p (by simpa [hp] using hd) hoB u.property
    exact q.reachable
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨⟨o, hoB⟩⟩⟩

/-- **Nested ball identity**: `(G.ballSubgraph o (r + k)).ballSubgraph o r = G.ballSubgraph o r`. -/
@[simp] theorem ballSubgraph_ballSubgraph_add (G : Graph α β) (o : α) (r k : ℕ) :
    (G.ballSubgraph o (r + k)).ballSubgraph o r = G.ballSubgraph o r := by
  change (G.induce (G.closedBallSet o (r + k))).induce
      ((G.induce (G.closedBallSet o (r + k))).closedBallSet o r) = G.induce (G.closedBallSet o r)
  by_cases ho : o ∈ V(G)
  · have hmono := G.closedBallSet_mono o (Nat.le_add_right r k)
    rw [closedBallSet_induce_eq ho hmono (G.closedBallSet_subset_vertexSet o _),
      induce_induce_of_subset G hmono]
  · have h1 : G.closedBallSet o (r + k) = ∅ := by ext x; simp [ho]
    have h2 : G.closedBallSet o r = ∅ := by ext x; simp [ho]
    have h3 : (G.induce (G.closedBallSet o (r + k))).closedBallSet o r = ∅ := by ext x; simp [h1]
    rw [h3, h2, induce_induce_of_subset G (empty_subset _)]

/-- Order-indexed form of the nested ball identity for `r ≤ s`. -/
theorem ballSubgraph_ballSubgraph_of_le (G : Graph α β) (o : α) {r s : ℕ} (hrs : r ≤ s) :
    (G.ballSubgraph o s).ballSubgraph o r = G.ballSubgraph o r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs; exact G.ballSubgraph_ballSubgraph_add o r k

/-- On a connected multigraph, `G.connectedComponentOf o ho` is `G` itself. -/
theorem Connected.connectedComponentOf_eq_self (hconn : G.Connected) {o : α} (ho : o ∈ V(G)) :
    (G.connectedComponentOf o ho).val = G :=
  hconn.ext_of_isClosedSubgraph (G.connectedComponentOf o ho).property.isClosedSubgraph
    (G.connectedComponentOf o ho).property.nonempty

private theorem closedBallSet_subset_comp {o : α} (ho : o ∈ V(G)) (r : ℕ) :
    G.closedBallSet o r ⊆ V((G.connectedComponentOf o ho).val) := fun x hx ↦ by
  obtain ⟨_, hxV, hd⟩ := mem_closedBallSet_iff.mp hx
  exact (mem_vertexSet_connectedComponentOf_iff ho).mpr
    ((toSimpleGraph_reachable_iff (u := ⟨o, ho⟩) (v := ⟨x, hxV⟩)).mp
      (SimpleGraph.reachable_of_edist_ne_top
        (ne_of_lt (lt_of_le_of_lt hd (ENat.natCast_lt_top r)))))

/-- Every connected locally finite multigraph has a countable vertex set. -/
theorem Connected.countable_vertexSet_of_isLocallyFinite (hconn : G.Connected)
    (hloc : G.IsLocallyFinite) : V(G).Countable := by
  obtain ⟨o, ho⟩ := hconn.nonempty
  have hcov : V(G) = ⋃ r : ℕ, G.closedBallSet o r := Subset.antisymm (fun x hx ↦ by
    have hr : G.toSimpleGraph.Reachable ⟨o, ho⟩ ⟨x, hx⟩ :=
      (toSimpleGraph_reachable_iff (u := ⟨o, ho⟩) (v := ⟨x, hx⟩)).mpr (hconn.reachable ho hx)
    exact mem_iUnion.mpr ⟨G.toSimpleGraph.dist ⟨o, ho⟩ ⟨x, hx⟩,
      mem_closedBallSet_iff.mpr ⟨ho, hx, by rw [hr.coe_dist_eq_edist]⟩⟩)
    (iUnion_subset fun r ↦ G.closedBallSet_subset_vertexSet o r)
  exact hcov ▸ Set.countable_iUnion fun r ↦ (hloc.finite_closedBallSet o r).countable

/-- Every connected locally finite multigraph has a countable edge set. -/
theorem Connected.countable_edgeSet_of_isLocallyFinite (hconn : G.Connected)
    (hloc : G.IsLocallyFinite) : E(G).Countable := by
  refine Set.Countable.mono (fun e he ↦ ?_)
    ((hconn.countable_vertexSet_of_isLocallyFinite hloc).biUnion fun x hx ↦ (hloc x hx).countable)
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact mem_iUnion₂.mpr ⟨x, hxy.left_mem, hxy.inc_left⟩

private theorem walk_mem_closedBall_of_step {o : α} (ho : o ∈ V(G)) {k : ℕ}
    (hstep : G.closedBallSet o (k + 1) ⊆ G.closedBallSet o k) :
    ∀ {u v : V(G)}, G.toSimpleGraph.Walk u v →
      u.val ∈ G.closedBallSet o k → v.val ∈ G.closedBallSet o k
  | _, _, .nil, hu => hu
  | _, _, .cons (v := w) hadj q, hu => by
    obtain ⟨_, _, hd⟩ := mem_closedBallSet_iff.mp hu
    have hw : w.val ∈ G.closedBallSet o (k + 1) := mem_closedBallSet_iff.mpr ⟨ho, w.property,
      G.toSimpleGraph.edist_triangle.trans (by
        simpa [Nat.cast_add, Nat.cast_one] using
          add_le_add hd (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le)⟩
    exact walk_mem_closedBall_of_step ho hstep q (hstep hw)

private theorem closedBallSet_lt_encard_of_ssubset {o : α} (ho : o ∈ V(G)) :
    ∀ {k : ℕ}, ¬ V((G.connectedComponentOf o ho).val) ⊆ G.closedBallSet o k →
      (k : ℕ∞) < (G.closedBallSet o k).encard
  | 0, _ => by
    simpa using (Set.one_le_encard_iff_nonempty.mpr ⟨o, G.self_mem_closedBallSet ho 0⟩)
  | k + 1, hnot => by
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (G.closedBallSet o k).encard := Order.add_one_le_of_lt
      (closedBallSet_lt_encard_of_ssubset ho fun h ↦
        hnot (h.trans (G.closedBallSet_mono o k.le_succ)))
    have hnotB : ¬ G.closedBallSet o (k + 1) ⊆ G.closedBallSet o k := fun hstep ↦
      hnot fun u huC ↦ by
        have hrG := (mem_vertexSet_connectedComponentOf_iff ho).mp huC
        have hrS : G.toSimpleGraph.Reachable ⟨o, ho⟩ ⟨u, hrG.right_mem⟩ :=
          (toSimpleGraph_reachable_iff (u := ⟨o, ho⟩) (v := ⟨u, hrG.right_mem⟩)).mpr hrG
        obtain ⟨p⟩ := hrS
        exact G.closedBallSet_mono o k.le_succ
          (walk_mem_closedBall_of_step ho hstep p (G.self_mem_closedBallSet ho k))
    obtain ⟨y, hy1, hy0⟩ := Set.not_subset.mp hnotB
    have hcard : (G.closedBallSet o k).encard + 1 ≤ (G.closedBallSet o (k + 1)).encard := by
      rw [← Set.encard_insert_of_notMem hy0]
      exact Set.encard_le_encard (Set.insert_subset hy1 (G.closedBallSet_mono o k.le_succ))
    refine lt_of_lt_of_le ?_ hcard
    rcases eq_or_ne (G.closedBallSet o k).encard ⊤ with htop | hne
    · simp [htop, ENat.natCast_lt_top]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm] at hle ⊢; exact_mod_cast Nat.lt_succ_of_le (Nat.cast_le.mp hle)

/-- **Component-size versus ball-size characterization**: `k < |C_G(o)|` (in `ℕ∞`) holds if and
only if `k < (G.closedBallSet o k).encard`. -/
theorem lt_encard_connectedComponentOf_iff {o : α} (ho : o ∈ V(G)) (k : ℕ) :
    (k : ℕ∞) < V((G.connectedComponentOf o ho).val).encard ↔
      (k : ℕ∞) < (G.closedBallSet o k).encard := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ lt_of_lt_of_le hlt
    (Set.encard_le_encard (closedBallSet_subset_comp ho k))⟩
  by_cases hsub : V((G.connectedComponentOf o ho).val) ⊆ G.closedBallSet o k
  · rwa [Subset.antisymm hsub (closedBallSet_subset_comp ho k)] at hlt
  · exact closedBallSet_lt_encard_of_ssubset ho hsub

/-- **Finite component-size versus ball-size characterization**: under `G.IsLocallyFinite`, the
connected component `C` of `o ∈ V(G)` is finite of size `≤ k` if and only if
`(G.closedBallSet o k).ncard ≤ k` and `C = G.closedBallSet o k`. -/
theorem IsLocallyFinite.finite_and_ncard_connectedComponentOf_le_iff (hG : G.IsLocallyFinite)
    {o : α} (ho : o ∈ V(G)) (k : ℕ) :
    V((G.connectedComponentOf o ho).val).Finite ∧ V((G.connectedComponentOf o ho).val).ncard ≤ k ↔
      (G.closedBallSet o k).ncard ≤ k ∧
        V((G.connectedComponentOf o ho).val) = G.closedBallSet o k := by
  refine ⟨fun ⟨hCfin, hCle⟩ ↦ ?_,
    fun ⟨hBle, hCeq⟩ ↦ ⟨hCeq ▸ hG.finite_closedBallSet o k, hCeq ▸ hBle⟩⟩
  have hCeq : V((G.connectedComponentOf o ho).val) = G.closedBallSet o k := by
    refine Subset.antisymm ?_ (closedBallSet_subset_comp ho k)
    by_contra hnot
    have hlt := (lt_encard_connectedComponentOf_iff ho k).mpr
      (closedBallSet_lt_encard_of_ssubset ho hnot)
    rw [← hCfin.cast_ncard_eq, Nat.cast_lt] at hlt; omega
  exact ⟨hCeq ▸ hCle, hCeq⟩

end Balls

/-! ### Multiplicity-Preserving Multigraph Isomorphisms and König's Lemma -/

section Isomorphism

variable {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂} {α₃ : Type u₃} {β₃ : Type v₃}

/-- Multiplicity-preserving bijection between vertex sets of two multigraphs. -/
def IsMultigraphIso (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) : Prop :=
  ∃ φ : V(G₁) ≃ V(G₂), ∀ x y : V(G₁),
    G₁.edgeMultiplicity x.val y.val = G₂.edgeMultiplicity (φ x).val (φ y).val

/-- Rooted multiplicity-preserving isomorphism between `(G₁, o₁)` and `(G₂, o₂)`. -/
def IsRootedMultigraphIso (G₁ : Graph α₁ β₁) (o₁ : α₁) (G₂ : Graph α₂ β₂) (o₂ : α₂) : Prop :=
  ∃ (ho₁ : o₁ ∈ V(G₁)) (ho₂ : o₂ ∈ V(G₂)) (φ : V(G₁) ≃ V(G₂)),
    φ ⟨o₁, ho₁⟩ = ⟨o₂, ho₂⟩ ∧
      ∀ x y : V(G₁), G₁.edgeMultiplicity x.val y.val = G₂.edgeMultiplicity (φ x).val (φ y).val

/-- Unfolding characterization of `Graph.IsMultigraphIso`. -/
theorem isMultigraphIso_def (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) :
    IsMultigraphIso G₁ G₂ ↔ ∃ φ : V(G₁) ≃ V(G₂), ∀ x y : V(G₁),
      G₁.edgeMultiplicity x.val y.val = G₂.edgeMultiplicity (φ x).val (φ y).val := Iff.rfl

/-- Unfolding characterization of `Graph.IsRootedMultigraphIso`. -/
theorem isRootedMultigraphIso_def (G₁ : Graph α₁ β₁) (o₁ : α₁) (G₂ : Graph α₂ β₂) (o₂ : α₂) :
    IsRootedMultigraphIso G₁ o₁ G₂ o₂ ↔
      ∃ (ho₁ : o₁ ∈ V(G₁)) (ho₂ : o₂ ∈ V(G₂)) (φ : V(G₁) ≃ V(G₂)),
        φ ⟨o₁, ho₁⟩ = ⟨o₂, ho₂⟩ ∧
          ∀ x y : V(G₁), G₁.edgeMultiplicity x.val y.val =
              G₂.edgeMultiplicity (φ x).val (φ y).val :=
  Iff.rfl

/-- Reflexivity of `Graph.IsMultigraphIso`. -/
@[refl] theorem IsMultigraphIso.refl (G : Graph α₁ β₁) : IsMultigraphIso G G :=
  ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

/-- Symmetry of `Graph.IsMultigraphIso`. -/
@[symm] theorem IsMultigraphIso.symm {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h : IsMultigraphIso G₁ G₂) : IsMultigraphIso G₂ G₁ :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, fun x y ↦ by simpa using (hφ (φ.symm x) (φ.symm y)).symm⟩

/-- Transitivity of `Graph.IsMultigraphIso`. -/
@[trans] theorem IsMultigraphIso.trans {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {G₃ : Graph α₃ β₃}
    (h₁₂ : IsMultigraphIso G₁ G₂) (h₂₃ : IsMultigraphIso G₂ G₃) : IsMultigraphIso G₁ G₃ :=
  let ⟨φ, hφ⟩ := h₁₂; let ⟨ψ, hψ⟩ := h₂₃
  ⟨φ.trans ψ, fun x y ↦ (hφ x y).trans (hψ (φ x) (φ y))⟩

/-- Reflexivity of `Graph.IsRootedMultigraphIso` at `o ∈ V(G)`. -/
theorem IsRootedMultigraphIso.refl (G : Graph α₁ β₁) {o : α₁} (ho : o ∈ V(G)) :
    IsRootedMultigraphIso G o G o := ⟨ho, ho, Equiv.refl _, rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `Graph.IsRootedMultigraphIso`. -/
@[symm] theorem IsRootedMultigraphIso.symm {G₁ : Graph α₁ β₁} {o₁ : α₁} {G₂ : Graph α₂ β₂}
    {o₂ : α₂} (h : IsRootedMultigraphIso G₁ o₁ G₂ o₂) : IsRootedMultigraphIso G₂ o₂ G₁ o₁ :=
  let ⟨ho₁, ho₂, φ, hroot, hφ⟩ := h
  ⟨ho₂, ho₁, φ.symm, φ.symm_apply_eq.mpr hroot.symm,
    fun x y ↦ by simpa using (hφ (φ.symm x) (φ.symm y)).symm⟩

/-- Transitivity of `Graph.IsRootedMultigraphIso`. -/
@[trans] theorem IsRootedMultigraphIso.trans {G₁ : Graph α₁ β₁} {o₁ : α₁} {G₂ : Graph α₂ β₂}
    {o₂ : α₂} {G₃ : Graph α₃ β₃} {o₃ : α₃} (h₁₂ : IsRootedMultigraphIso G₁ o₁ G₂ o₂)
    (h₂₃ : IsRootedMultigraphIso G₂ o₂ G₃ o₃) : IsRootedMultigraphIso G₁ o₁ G₃ o₃ :=
  let ⟨ho₁, _, φ, hroot₁, hφ⟩ := h₁₂; let ⟨_, ho₃, ψ, hroot₂, hψ⟩ := h₂₃
  ⟨ho₁, ho₃, φ.trans ψ, by simp [hroot₁, hroot₂], fun x y ↦ (hφ x y).trans (hψ (φ x) (φ y))⟩

/-- Forgetting the root sends `IsRootedMultigraphIso` to `IsMultigraphIso`. -/
theorem IsRootedMultigraphIso.isMultigraphIso {G₁ : Graph α₁ β₁} {o₁ : α₁} {G₂ : Graph α₂ β₂}
    {o₂ : α₂} (h : IsRootedMultigraphIso G₁ o₁ G₂ o₂) : IsMultigraphIso G₁ G₂ :=
  let ⟨_, _, φ, _, hφ⟩ := h; ⟨φ, hφ⟩

/-- Every edge-labelled isomorphism `Φ : G₁.Iso G₂` induces `IsMultigraphIso G₁ G₂`. -/
theorem Iso.isMultigraphIso {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) :
    IsMultigraphIso G₁ G₂ := by
  refine ⟨Φ.vertexEquiv, fun x y ↦ ?_⟩
  rw [edgeMultiplicity_def, edgeMultiplicity_def]
  let toF : G₁.linkEdgeSet x.val y.val →
      G₂.linkEdgeSet (Φ.vertexEquiv x).val (Φ.vertexEquiv y).val :=
    fun e ↦ let he := (mem_linkEdgeSet_iff G₁ x.val y.val e.val).mp e.property
      ⟨(Φ.edgeEquiv ⟨e.val, he.edge_mem⟩).val,
        (mem_linkEdgeSet_iff G₂ _ _ _).mpr ((Φ.map_isLink_iff ⟨e.val, he.edge_mem⟩ x y).mpr he)⟩
  let invF : G₂.linkEdgeSet (Φ.vertexEquiv x).val (Φ.vertexEquiv y).val →
      G₁.linkEdgeSet x.val y.val :=
    fun e ↦ let he := (mem_linkEdgeSet_iff G₂ _ _ e.val).mp e.property
      ⟨(Φ.edgeEquiv.symm ⟨e.val, he.edge_mem⟩).val, (mem_linkEdgeSet_iff G₁ _ _ _).mpr (by
        have h := Φ.symm.map_isLink_iff ⟨e.val, he.edge_mem⟩ (Φ.vertexEquiv x) (Φ.vertexEquiv y)
        rw [Φ.symm_edgeEquiv, Φ.symm_vertexEquiv_apply_vertexEquiv,
          Φ.symm_vertexEquiv_apply_vertexEquiv] at h
        exact h.mpr he)⟩
  exact Set.ncard_congr' ⟨toF, invF, fun e ↦ by ext; simp [toF, invF],
    fun e ↦ by ext; simp [toF, invF]⟩

/-- Multiplicity isomorphism transfers `IsLocallyFinite` when parallel-edge sets are finite. -/
theorem IsMultigraphIso.isLocallyFinite {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (hiso : IsMultigraphIso G₁ G₂) (h₁ : G₁.IsLocallyFinite)
    (hfin₂ : ∀ x ∈ V(G₂), ∀ y ∈ V(G₂), (G₂.linkEdgeSet x y).Finite) : G₂.IsLocallyFinite := by
  obtain ⟨φ, hφ⟩ := hiso; intro u hu
  let x := φ.symm ⟨u, hu⟩
  have hSfin : ({y : V(G₁) | 0 < G₁.edgeMultiplicity x.val y.val} : Set V(G₁)).Finite := by
    refine ((Set.finite_singleton x).union
        (h₁.finite_neighborSet_toSimpleGraph x)).subset fun y hy ↦ ?_
    by_cases hxy : y = x; · exact Or.inl hxy
    have hy' : 0 < (G₁.linkEdgeSet x.val y.val).ncard := by
      simpa only [Set.mem_ofPred_eq, edgeMultiplicity_def] using hy
    obtain ⟨e, he⟩ := (Set.ncard_pos (h₁.finite_linkEdgeSet x.val y.val)).mp hy'
    exact Or.inr ⟨Ne.symm hxy, e, (mem_linkEdgeSet_iff G₁ x.val y.val e).mp he⟩
  refine (hSfin.biUnion fun y _ ↦ hfin₂ u hu (φ y).val (φ y).property).subset fun e ⟨w, hw⟩ ↦ ?_
  let y := φ.symm ⟨w, hw.right_mem⟩
  have hm : G₁.edgeMultiplicity x.val y.val = G₂.edgeMultiplicity u w := by
      simpa [x, y] using hφ x y
  have hpos : 0 < G₁.edgeMultiplicity x.val y.val := by
    rw [hm, edgeMultiplicity_def]
    exact (Set.ncard_pos (hfin₂ u hu w hw.right_mem)).mpr ⟨e, (mem_linkEdgeSet_iff G₂ u w e).mpr hw⟩
  exact Set.mem_iUnion₂.mpr ⟨y, hpos, (mem_linkEdgeSet_iff G₂ _ _ e).mpr (by simpa [y] using hw)⟩

private noncomputable def endSym2 {α : Type u} {β : Type v} (G : Graph α β) (e : E(G)) :
    Sym2 V(G) :=
  let h := G.exists_isLink_of_mem_edgeSet e.property
  let hx := Classical.choose_spec h
  let hxy := Classical.choose_spec hx
  s(⟨Classical.choose h, hxy.left_mem⟩, ⟨Classical.choose hx, hxy.right_mem⟩)

private theorem endSym2_eq_iff {α : Type u} {β : Type v} (G : Graph α β) (e : E(G))
    (u v : V(G)) : G.endSym2 e = s(u, v) ↔ G.IsLink e.val u.val v.val := by
  let h := G.exists_isLink_of_mem_edgeSet e.property
  let hx := Classical.choose_spec h
  have hxy : G.IsLink e.val (Classical.choose h) (Classical.choose hx) := Classical.choose_spec hx
  change s(⟨Classical.choose h, hxy.left_mem⟩, ⟨Classical.choose hx, hxy.right_mem⟩) = s(u, v) ↔ _
  rw [hxy.isLink_iff_sym2_eq, Sym2.eq_iff, Sym2.eq_iff]; simp [Subtype.ext_iff]

private def endSym2FiberEquiv {α : Type u} {β : Type v} (G : Graph α β) (u v : V(G)) :
    {e : E(G) // G.endSym2 e = s(u, v)} ≃ G.linkEdgeSet u.val v.val where
  toFun e := ⟨e.val.val, (mem_linkEdgeSet_iff G _ _ _).mpr
      ((G.endSym2_eq_iff e.val u v).mp e.property)⟩
  invFun e := let he := (mem_linkEdgeSet_iff G _ _ _).mp e.property
    ⟨⟨e.val, he.edge_mem⟩, (G.endSym2_eq_iff _ u v).mpr he⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private theorem exists_iso_of_edgeMultiplicity {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite) (φ : V(G₁) ≃ V(G₂))
    (hφ : ∀ x y : V(G₁), G₁.edgeMultiplicity x.val y.val =
        G₂.edgeMultiplicity (φ x).val (φ y).val) :
    ∃ Φ : G₁.Iso G₂, Φ.vertexEquiv = φ := by
  have hfib : ∀ p : Sym2 V(G₁), Nonempty ({e : E(G₁) // G₁.endSym2 e = p} ≃
      {e : E(G₂) // G₂.endSym2 e = Sym2.map φ p}) := fun p ↦ by
    induction p using Sym2.ind with | _ u v =>
      have : Finite (G₁.linkEdgeSet u.val v.val) := h₁.finite_linkEdgeSet u.val v.val
      have : Finite (G₂.linkEdgeSet (φ u).val (φ v).val) :=
          h₂.finite_linkEdgeSet (φ u).val (φ v).val
      have hcard : Nat.card (G₁.linkEdgeSet u.val v.val) =
          Nat.card (G₂.linkEdgeSet (φ u).val (φ v).val) := by
        simpa [Nat.card_coe_set_eq, ← edgeMultiplicity_def] using hφ u v
      change Nonempty ({e : E(G₁) // G₁.endSym2 e = s(u, v)} ≃
        {e : E(G₂) // G₂.endSym2 e = s(φ u, φ v)})
      exact ⟨(G₁.endSym2FiberEquiv u v).trans (((Finite.equivFinOfCardEq hcard).trans
        (Finite.equivFin _).symm).trans (G₂.endSym2FiberEquiv (φ u) (φ v)).symm)⟩
  let ψ := fun p ↦ Classical.choice (hfib p)
  let symEquiv : Sym2 V(G₁) ≃ Sym2 V(G₂) :=
    ⟨Sym2.map φ, Sym2.map φ.symm, fun _ ↦ by simp [Sym2.map_map], fun _ ↦ by simp [Sym2.map_map]⟩
  let edgeEq : E(G₁) ≃ E(G₂) := (Equiv.sigmaFiberEquiv G₁.endSym2).symm.trans
    ((Equiv.sigmaCongr symEquiv ψ).trans (Equiv.sigmaFiberEquiv G₂.endSym2))
  refine ⟨⟨φ, edgeEq, fun e u v ↦ ?_⟩, rfl⟩
  have hend : G₂.endSym2 (edgeEq e) = Sym2.map φ (G₁.endSym2 e) :=
    (ψ (G₁.endSym2 e) ⟨e, rfl⟩).property
  rw [← G₂.endSym2_eq_iff, hend, ← G₁.endSym2_eq_iff]
  exact ⟨fun h ↦ Sym2.map.injective φ.injective h, congrArg (Sym2.map φ)⟩

/-- Between locally finite multigraphs, `IsMultigraphIso G₁ G₂` is equivalent to
`Nonempty (G₁.Iso G₂)`. -/
theorem isMultigraphIso_iff_nonempty_iso {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite) :
    IsMultigraphIso G₁ G₂ ↔ Nonempty (G₁.Iso G₂) :=
  ⟨fun ⟨φ, hφ⟩ ↦ let ⟨Φ, _⟩ := exists_iso_of_edgeMultiplicity h₁ h₂ φ hφ; ⟨Φ⟩,
    fun ⟨Φ⟩ ↦ Φ.isMultigraphIso⟩

/-- Multiplicity isomorphism between locally finite multigraphs preserves `Connected`. -/
theorem IsMultigraphIso.connected_iff {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite) (hiso : IsMultigraphIso G₁ G₂) :
    G₁.Connected ↔ G₂.Connected := by
  obtain ⟨Φ⟩ := (isMultigraphIso_iff_nonempty_iso h₁ h₂).mp hiso
  rw [connected_iff_toSimpleGraph_connected, connected_iff_toSimpleGraph_connected]
  exact Φ.toSimpleGraphIso.connected_iff

/-- Rooted multiplicity isomorphism between locally finite multigraphs preserves root degree. -/
theorem IsRootedMultigraphIso.degree_root_eq {G₁ : Graph α₁ β₁} {o₁ : α₁} {G₂ : Graph α₂ β₂}
    {o₂ : α₂} (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    (hiso : IsRootedMultigraphIso G₁ o₁ G₂ o₂) : G₁.degree o₁ = G₂.degree o₂ := by
  obtain ⟨ho₁, _, φ, hroot, hφ⟩ := hiso
  obtain ⟨Φ, hΦ⟩ := exists_iso_of_edgeMultiplicity h₁ h₂ φ hφ
  simpa [hΦ, hroot] using (Φ.degree_eq ⟨o₁, ho₁⟩).symm

private theorem mem_closedBall_iff_of_mult {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite) (φ : V(G₁) ≃ V(G₂))
    (hφ : ∀ x y : V(G₁), G₁.edgeMultiplicity x.val y.val = G₂.edgeMultiplicity (φ x).val (φ y).val)
    (o x : V(G₁)) (r : ℕ) :
    (φ x).val ∈ G₂.closedBallSet (φ o).val r ↔ x.val ∈ G₁.closedBallSet o.val r := by
  obtain ⟨Φ, hΦ⟩ := exists_iso_of_edgeMultiplicity h₁ h₂ φ hφ
  have heq : G₂.toSimpleGraph.edist (φ o) (φ x) = G₁.toSimpleGraph.edist o x := by
    simpa [hΦ] using Φ.toSimpleGraphIso.edist_eq o x
  simp only [mem_closedBallSet_iff]
  exact ⟨fun ⟨_, _, hd⟩ ↦ ⟨o.property, x.property, heq ▸ hd⟩, fun ⟨_, _, hd⟩ ↦ ⟨(φ o).property,
      (φ x).property, heq.symm ▸ hd⟩⟩

private theorem edgeMultiplicity_ballSubgraph {α : Type u} {β : Type v} (G : Graph α β)
    {o x y : α} {r : ℕ} (hx : x ∈ V(G.ballSubgraph o r)) (hy : y ∈ V(G.ballSubgraph o r)) :
    (G.ballSubgraph o r).edgeMultiplicity x y = G.edgeMultiplicity x y := by
  rw [edgeMultiplicity_def, edgeMultiplicity_def]
  congr 1; ext e
  have hx' : x ∈ G.closedBallSet o r := hx
  have hy' : y ∈ G.closedBallSet o r := hy
  simp [mem_linkEdgeSet_iff, ballSubgraph, hx', hy']

/-- Rooted multiplicity isomorphism between locally finite multigraphs restricts to all `r`-ball
subgraphs. -/
theorem IsRootedMultigraphIso.ballSubgraph {G₁ : Graph α₁ β₁} {o₁ : α₁} {G₂ : Graph α₂ β₂}
    {o₂ : α₂} (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    (hiso : IsRootedMultigraphIso G₁ o₁ G₂ o₂) (r : ℕ) :
    IsRootedMultigraphIso (G₁.ballSubgraph o₁ r) o₁ (G₂.ballSubgraph o₂ r) o₂ := by
  obtain ⟨ho₁, ho₂, φ, hroot, hφ⟩ := hiso
  have hmem : ∀ x : V(G₁), (φ x).val ∈ G₂.closedBallSet o₂ r ↔ x.val ∈ G₁.closedBallSet o₁ r :=
    fun x ↦ by have h := mem_closedBall_iff_of_mult h₁ h₂ φ hφ ⟨o₁, ho₁⟩ x r; rwa [hroot] at h
  let ψ : V(G₁.ballSubgraph o₁ r) ≃ V(G₂.ballSubgraph o₂ r) :=
    ⟨fun x ↦ ⟨(φ ⟨x.val, G₁.closedBallSet_subset_vertexSet o₁ r x.property⟩).val,
        (hmem ⟨x.val, G₁.closedBallSet_subset_vertexSet o₁ r x.property⟩).mpr x.property⟩,
      fun y ↦ ⟨(φ.symm ⟨y.val, G₂.closedBallSet_subset_vertexSet o₂ r y.property⟩).val, by
        have hy := hmem (φ.symm ⟨y.val, G₂.closedBallSet_subset_vertexSet o₂ r y.property⟩)
        rw [Equiv.apply_symm_apply] at hy; exact hy.mp y.property⟩,
      fun x ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (φ.symm_apply_apply _)),
      fun y ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (φ.apply_symm_apply _))⟩
  refine ⟨G₁.self_mem_vertexSet_ballSubgraph ho₁ r, G₂.self_mem_vertexSet_ballSubgraph ho₂ r,
    ψ, Subtype.ext (by simpa [ψ] using congrArg Subtype.val hroot), fun x y ↦ ?_⟩
  rw [edgeMultiplicity_ballSubgraph G₁ x.property y.property, edgeMultiplicity_ballSubgraph G₂
      (ψ x).property (ψ y).property]
  exact hφ ⟨x.val, G₁.closedBallSet_subset_vertexSet o₁ r x.property⟩
    ⟨y.val, G₁.closedBallSet_subset_vertexSet o₁ r y.property⟩

@[ext] private structure RootedBallIso (G₁ : Graph α₁ β₁) (o₁ : α₁) (G₂ : Graph α₂ β₂) (o₂ : α₂)
    (r : ℕ) where
  toEquiv : V(G₁.ballSubgraph o₁ r) ≃ V(G₂.ballSubgraph o₂ r)
  map_root : ∀ (hb₁ : o₁ ∈ V(G₁.ballSubgraph o₁ r)) (hb₂ : o₂ ∈ V(G₂.ballSubgraph o₂ r)),
    toEquiv ⟨o₁, hb₁⟩ = ⟨o₂, hb₂⟩
  map_mult : ∀ x y : V(G₁.ballSubgraph o₁ r),
    (G₁.ballSubgraph o₁ r).edgeMultiplicity x.val y.val =
      (G₂.ballSubgraph o₂ r).edgeMultiplicity (toEquiv x).val (toEquiv y).val

private instance instTopRootedBallIso (G₁ : Graph α₁ β₁) (o₁ : α₁) (G₂ : Graph α₂ β₂) (o₂ : α₂)
    (r : ℕ) : TopologicalSpace (RootedBallIso G₁ o₁ G₂ o₂ r) := ⊥

private instance instDiscRootedBallIso (G₁ : Graph α₁ β₁) (o₁ : α₁) (G₂ : Graph α₂ β₂) (o₂ : α₂)
    (r : ℕ) : DiscreteTopology (RootedBallIso G₁ o₁ G₂ o₂ r) := ⟨rfl⟩

private theorem mem_ballSubgraph_mono {α : Type u} {β : Type v} (G : Graph α β) (o : α) {r s : ℕ}
    (hrs : r ≤ s) {x : α} (hx : x ∈ V(G.ballSubgraph o r)) : x ∈ V(G.ballSubgraph o s) :=
  G.closedBallSet_mono o hrs hx

private theorem restrictRootedBallIso_mem {G₁ : Graph α₁ β₁} {o₁ : α₁} {G₂ : Graph α₂ β₂}
    {o₂ : α₂} (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite) (ho₁ : o₁ ∈ V(G₁))
    (ho₂ : o₂ ∈ V(G₂)) {r s : ℕ} (hrs : r ≤ s) (f : RootedBallIso G₁ o₁ G₂ o₂ s)
    (x : V(G₁.ballSubgraph o₁ s)) :
    (f.toEquiv x).val ∈ V(G₂.ballSubgraph o₂ r) ↔ x.val ∈ V(G₁.ballSubgraph o₁ r) := by
  have hb₁s := G₁.self_mem_vertexSet_ballSubgraph ho₁ s
  have hb₂s := G₂.self_mem_vertexSet_ballSubgraph ho₂ s
  have h := mem_closedBall_iff_of_mult (ballSubgraph_isLocallyFinite h₁ o₁ s)
    (ballSubgraph_isLocallyFinite h₂ o₂ s) f.toEquiv f.map_mult ⟨o₁, hb₁s⟩ x r
  have hr_eq : (f.toEquiv ⟨o₁, hb₁s⟩).val = o₂ := congrArg Subtype.val (f.map_root hb₁s hb₂s)
  have hc₁ : (G₁.ballSubgraph o₁ s).closedBallSet o₁ r = G₁.closedBallSet o₁ r :=
    congrArg Graph.vertexSet (G₁.ballSubgraph_ballSubgraph_of_le o₁ hrs)
  have hc₂ : (G₂.ballSubgraph o₂ s).closedBallSet o₂ r = G₂.closedBallSet o₂ r :=
    congrArg Graph.vertexSet (G₂.ballSubgraph_ballSubgraph_of_le o₂ hrs)
  change (f.toEquiv x).val ∈ G₂.closedBallSet o₂ r ↔ x.val ∈ G₁.closedBallSet o₁ r
  rwa [hr_eq, hc₂, hc₁] at h

private noncomputable def restrictRootedBallIso {G₁ : Graph α₁ β₁} {o₁ : α₁} {G₂ : Graph α₂ β₂}
    {o₂ : α₂} (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite) (ho₁ : o₁ ∈ V(G₁))
    (ho₂ : o₂ ∈ V(G₂)) {r s : ℕ} (hrs : r ≤ s)
    (f : RootedBallIso G₁ o₁ G₂ o₂ s) : RootedBallIso G₁ o₁ G₂ o₂ r where
  toEquiv :=
    { toFun := fun x ↦
        ⟨(f.toEquiv ⟨x.val, G₁.mem_ballSubgraph_mono o₁ hrs x.property⟩).val,
          (restrictRootedBallIso_mem h₁ h₂ ho₁ ho₂ hrs f
            ⟨x.val, G₁.mem_ballSubgraph_mono o₁ hrs x.property⟩).mpr x.property⟩
      invFun := fun y ↦
        ⟨(f.toEquiv.symm ⟨y.val, G₂.mem_ballSubgraph_mono o₂ hrs y.property⟩).val, by
          have h := restrictRootedBallIso_mem h₁ h₂ ho₁ ho₂ hrs f
            (f.toEquiv.symm ⟨y.val, G₂.mem_ballSubgraph_mono o₂ hrs y.property⟩)
          rw [Equiv.apply_symm_apply] at h; exact h.mp y.property⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val
          (f.toEquiv.symm_apply_apply ⟨x.val, G₁.mem_ballSubgraph_mono o₁ hrs x.property⟩))
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val
          (f.toEquiv.apply_symm_apply ⟨y.val, G₂.mem_ballSubgraph_mono o₂ hrs y.property⟩)) }
  map_root _ _ := Subtype.ext (by
    dsimp only [Equiv.coe_fn_mk]
    exact congrArg Subtype.val (f.map_root (G₁.self_mem_vertexSet_ballSubgraph ho₁ s)
      (G₂.self_mem_vertexSet_ballSubgraph ho₂ s)))
  map_mult x y := by
    dsimp only [Equiv.coe_fn_mk]
    have hx := G₁.mem_ballSubgraph_mono o₁ hrs x.property
    have hy := G₁.mem_ballSubgraph_mono o₁ hrs y.property
    have hm := f.map_mult ⟨x.val, hx⟩ ⟨y.val, hy⟩
    rw [edgeMultiplicity_ballSubgraph G₁ hx hy,
      edgeMultiplicity_ballSubgraph G₂ (f.toEquiv ⟨x.val, hx⟩).property
          (f.toEquiv ⟨y.val, hy⟩).property] at hm
    rw [edgeMultiplicity_ballSubgraph G₁ x.property y.property, edgeMultiplicity_ballSubgraph G₂
      ((restrictRootedBallIso_mem h₁ h₂ ho₁ ho₂ hrs f ⟨x.val, hx⟩).mpr x.property)
      ((restrictRootedBallIso_mem h₁ h₂ ho₁ ho₂ hrs f ⟨y.val, hy⟩).mpr y.property)]
    exact hm

/-- **König's theorem for rooted locally finite connected multigraphs**: two rooted connected
locally finite multigraphs are rooted-isomorphic if and only if their `r`-ball subgraphs are
rooted-isomorphic for every radius `r : ℕ`. -/
theorem forall_ballSubgraph_isRootedMultigraphIso_iff {G₁ : Graph α₁ β₁} {o₁ : α₁}
    {G₂ : Graph α₂ β₂} {o₂ : α₂} (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hloc₁ : G₁.IsLocallyFinite) (hloc₂ : G₂.IsLocallyFinite)
    (ho₁ : o₁ ∈ V(G₁)) (ho₂ : o₂ ∈ V(G₂)) :
    (∀ r : ℕ, IsRootedMultigraphIso (G₁.ballSubgraph o₁ r) o₁ (G₂.ballSubgraph o₂ r) o₂) ↔
      IsRootedMultigraphIso G₁ o₁ G₂ o₂ := by
  refine ⟨fun hballs ↦ ?_, fun hiso r ↦ hiso.ballSubgraph hloc₁ hloc₂ r⟩
  let _ : ∀ r : ℕ, CompactSpace (RootedBallIso G₁ o₁ G₂ o₂ r) := fun r ↦ by
    have h1 : V(G₁.ballSubgraph o₁ r).Finite := hloc₁.finite_closedBallSet o₁ r
    have h2 : V(G₂.ballSubgraph o₂ r).Finite := hloc₂.finite_closedBallSet o₂ r
    have : Finite V(G₁.ballSubgraph o₁ r) := h1.to_subtype
    have : Finite V(G₂.ballSubgraph o₂ r) := h2.to_subtype
    have hfin := Finite.of_injective (fun f : RootedBallIso G₁ o₁ G₂ o₂ r ↦ f.toEquiv)
      fun _ _ h ↦ RootedBallIso.ext h
    exact @Finite.compactSpace _ _ hfin
  let f₀ : ∀ r : ℕ, RootedBallIso G₁ o₁ G₂ o₂ r := fun r ↦
    Classical.choice (let ⟨_, _, φ, hroot, hφ⟩ := hballs r; ⟨⟨φ, fun _ _ ↦ hroot, hφ⟩⟩)
  let res {r s : ℕ} (hrs : r ≤ s) := restrictRootedBallIso hloc₁ hloc₂ ho₁ ho₂ hrs
  let K : ℕ → Set (∀ r : ℕ, RootedBallIso G₁ o₁ G₂ o₂ r) := fun N ↦
    {ω | ∀ (r : ℕ) (hr : r ≤ N), ω r = res hr (ω N)}
  have hK_anti : ∀ N : ℕ, K (N + 1) ⊆ K N := fun N ω hω r hr ↦ by
    rw [hω r (Nat.le_succ_of_le hr), hω N (Nat.le_succ N)]; ext x; rfl
  have hK_ne : ∀ N : ℕ, (K N).Nonempty := fun N ↦
    ⟨fun r ↦ if hr : r ≤ N then res hr (f₀ N) else f₀ r, fun r hr ↦ by
      simp only [hr, le_refl N, ↓reduceDIte]; ext x; rfl⟩
  have hK_cl : ∀ N : ℕ, IsClosed (K N) := fun N ↦ by
    have hKeq : K N = ⋂ r : Fin (N + 1), {ω | ω r.val = res (Nat.lt_succ_iff.mp r.isLt) (ω N)} := by
      ext ω; simp only [K, Set.mem_ofPred_eq, mem_iInter]
      exact ⟨fun h r ↦ h r.val
          (Nat.lt_succ_iff.mp r.isLt), fun h r hr ↦ h ⟨r, Nat.lt_succ_of_le hr⟩⟩
    exact hKeq ▸ isClosed_iInter fun r ↦ isClosed_eq (continuous_apply r.val)
      ((continuous_bot : Continuous (res (Nat.lt_succ_iff.mp r.isLt))).comp (continuous_apply N))
  obtain ⟨ω, hω⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_anti
    hK_ne (hK_cl 0).isCompact hK_cl
  have hcoh : ∀ {r s : ℕ} (hrs : r ≤ s), ω r = res hrs (ω s) :=
    fun hrs ↦ (mem_iInter.mp hω _) _ hrs
  have hconnS₁ := connected_iff_toSimpleGraph_connected.mp hconn₁
  have hconnS₂ := connected_iff_toSimpleGraph_connected.mp hconn₂
  let r₁ : V(G₁) → ℕ := fun x ↦ G₁.toSimpleGraph.dist ⟨o₁, ho₁⟩ x
  let r₂ : V(G₂) → ℕ := fun y ↦ G₂.toSimpleGraph.dist ⟨o₂, ho₂⟩ y
  have hx_mem : ∀ (x : V(G₁)) (R : ℕ), r₁ x ≤ R → x.val ∈ V(G₁.ballSubgraph o₁ R) := fun x R hR ↦
    mem_closedBallSet_iff.mpr ⟨ho₁, x.property,
      (hconnS₁ ⟨o₁, ho₁⟩ x).coe_dist_eq_edist ▸ Nat.cast_le.mpr hR⟩
  have hy_mem : ∀ (y : V(G₂)) (R : ℕ), r₂ y ≤ R → y.val ∈ V(G₂.ballSubgraph o₂ R) := fun y R hR ↦
    mem_closedBallSet_iff.mpr ⟨ho₂, y.property,
      (hconnS₂ ⟨o₂, ho₂⟩ y).coe_dist_eq_edist ▸ Nat.cast_le.mpr hR⟩
  let toF : V(G₁) → V(G₂) := fun x ↦
    let v := (ω (r₁ x)).toEquiv ⟨x.val, hx_mem x (r₁ x) le_rfl⟩
    ⟨v.val, G₂.closedBallSet_subset_vertexSet o₂ (r₁ x) v.property⟩
  let invF : V(G₂) → V(G₁) := fun y ↦
    let u := (ω (r₂ y)).toEquiv.symm ⟨y.val, hy_mem y (r₂ y) le_rfl⟩
    ⟨u.val, G₁.closedBallSet_subset_vertexSet o₁ (r₂ y) u.property⟩
  have htoF : ∀ (x : V(G₁)) (R : ℕ) (hR : r₁ x ≤ R),
      (toF x).val = ((ω R).toEquiv ⟨x.val, hx_mem x R hR⟩).val := fun x R hR ↦
    congrArg (fun g ↦ (g.toEquiv ⟨x.val, hx_mem x (r₁ x) le_rfl⟩).val) (hcoh hR)
  have hinvF : ∀ (y : V(G₂)) (R : ℕ) (hR : r₂ y ≤ R),
      (invF y).val = ((ω R).toEquiv.symm ⟨y.val, hy_mem y R hR⟩).val := fun y R hR ↦ by
    let u₀ := (ω (r₂ y)).toEquiv.symm ⟨y.val, hy_mem y (r₂ y) le_rfl⟩
    have huR : u₀.val ∈ V(G₁.ballSubgraph o₁ R) := G₁.closedBallSet_mono o₁ hR u₀.property
    have h1 : ((ω (r₂ y)).toEquiv u₀).val = ((ω R).toEquiv ⟨u₀.val, huR⟩).val :=
      congrArg (fun g ↦ (g.toEquiv u₀).val) (hcoh hR)
    have h2 : ((ω (r₂ y)).toEquiv u₀).val = y.val :=
      congrArg Subtype.val ((ω (r₂ y)).toEquiv.apply_symm_apply ⟨y.val, hy_mem y (r₂ y) le_rfl⟩)
    have happ : ⟨u₀.val, huR⟩ = (ω R).toEquiv.symm ⟨y.val, hy_mem y R hR⟩ :=
      (ω R).toEquiv.eq_symm_apply.mpr (Subtype.ext (h1.symm.trans h2))
    exact congrArg Subtype.val happ
  let φ : V(G₁) ≃ V(G₂) :=
    ⟨toF, invF, fun x ↦ by
        let R := max (r₁ x) (r₂ (toF x))
        apply Subtype.ext; rw [hinvF (toF x) R (le_max_right _ _)]
        have h1 : (⟨(toF x).val, hy_mem (toF x) R (le_max_right _ _)⟩ : V(G₂.ballSubgraph o₂ R)) =
            (ω R).toEquiv ⟨x.val, hx_mem x R (le_max_left _ _)⟩ :=
          Subtype.ext (htoF x R (le_max_left _ _))
        rw [h1, Equiv.symm_apply_apply],
      fun y ↦ by
        let R := max (r₁ (invF y)) (r₂ y)
        apply Subtype.ext; rw [htoF (invF y) R (le_max_left _ _)]
        have h1 : (⟨(invF y).val, hx_mem (invF y) R (le_max_left _ _)⟩ : V(G₁.ballSubgraph o₁ R)) =
            (ω R).toEquiv.symm ⟨y.val, hy_mem y R (le_max_right _ _)⟩ :=
          Subtype.ext (hinvF y R (le_max_right _ _))
        rw [h1, Equiv.apply_symm_apply]⟩
  refine ⟨ho₁, ho₂, φ, Subtype.ext ?_, fun x y ↦ ?_⟩
  · exact (htoF ⟨o₁, ho₁⟩ 0 (by simp [r₁])).trans (congrArg Subtype.val
      ((ω 0).map_root (G₁.self_mem_vertexSet_ballSubgraph ho₁ 0)
        (G₂.self_mem_vertexSet_ballSubgraph ho₂ 0)))
  · let R := max (r₁ x) (r₁ y)
    have hxR := hx_mem x R (le_max_left _ _); have hyR := hx_mem y R (le_max_right _ _)
    have hm := (ω R).map_mult ⟨x.val, hxR⟩ ⟨y.val, hyR⟩
    rw [edgeMultiplicity_ballSubgraph G₁ hxR hyR,
      edgeMultiplicity_ballSubgraph G₂ ((ω R).toEquiv ⟨x.val, hxR⟩).property
        ((ω R).toEquiv ⟨y.val, hyR⟩).property] at hm
    exact hm.trans (by
      change _ = G₂.edgeMultiplicity (toF x).val (toF y).val
      rw [htoF x R (le_max_left _ _), htoF y R (le_max_right _ _)])

end Isomorphism

/-! ### Small Canonical Space `RootedMultigraphClass` and Benjamini--Schramm Ultrametric -/

section BenjaminiSchramm

/-- Small canonical representative of a rooted connected locally finite multigraph on `ℕ`. -/
structure RootedMultigraph : Type where
  /-- Underlying multigraph on `ℕ`. -/
  graph : Graph ℕ (Sym2 ℕ × ℕ)
  /-- Distinguished root vertex. -/
  root : ℕ
  /-- Membership of `root` in `V(graph)`. -/
  root_mem : root ∈ V(graph)
  /-- Connectedness of `graph`. -/
  connected : graph.Connected
  /-- Local finiteness of `graph`. -/
  locallyFinite : graph.IsLocallyFinite

/-- Equivalence relation on `RootedMultigraph` given by `IsRootedMultigraphIso`. -/
def RootedMultigraph.setoid : Setoid RootedMultigraph where
  r X Y := IsRootedMultigraphIso X.graph X.root Y.graph Y.root
  iseqv := ⟨fun X ↦ IsRootedMultigraphIso.refl X.graph X.root_mem, fun h ↦ h.symm,
    fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Small canonical space of rooted isomorphism classes of locally finite connected multigraphs. -/
def RootedMultigraphClass : Type := Quotient RootedMultigraph.setoid

private def mkClass (M : RootedMultigraph) : RootedMultigraphClass :=
  Quotient.mk RootedMultigraph.setoid M

private theorem mkClass_eq_iff {M₁ M₂ : RootedMultigraph} :
    mkClass M₁ = mkClass M₂ ↔ IsRootedMultigraphIso M₁.graph M₁.root M₂.graph M₂.root :=
  Quotient.eq

private theorem indClass {P : RootedMultigraphClass → Prop} (h : ∀ M, P (mkClass M))
    (x : RootedMultigraphClass) : P x := Quotient.ind h x

private theorem exists_rootedMultigraph_iso {α : Type u} {β : Type v} (G : Graph α β)
    (hconn : G.Connected) (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) :
    ∃ M : RootedMultigraph, IsRootedMultigraphIso G o M.graph M.root := by
  classical
  have : Countable V(G) := hconn.countable_vertexSet_of_isLocallyFinite hloc
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V(G)
  let V₀ : Set ℕ := Set.range f
  let mult : ℕ → ℕ → ℕ := fun i j ↦
    if hi : i ∈ V₀ then
      if hj : j ∈ V₀ then G.edgeMultiplicity (Classical.choose hi).val
          (Classical.choose hj).val else 0
    else 0
  have hSymm : ∀ i j, mult i j = mult j i := fun i j ↦ by
    by_cases hi : i ∈ V₀ <;> by_cases hj : j ∈ V₀ <;>
      simp [mult, hi, hj, G.edgeMultiplicity_symm]
  let H : Graph ℕ (Sym2 ℕ × ℕ) :=
    { vertexSet := V₀
      edgeSet := {e | ∃ x y, x ∈ V₀ ∧ y ∈ V₀ ∧ e.1 = s(x, y) ∧ e.2 < mult x y}
      IsLink := fun e x y ↦ x ∈ V₀ ∧ y ∈ V₀ ∧ e.1 = s(x, y) ∧ e.2 < mult x y
      isLink_symm := fun _ _ ↦
        ⟨fun x y ⟨hx, hy, he, hk⟩ ↦ ⟨hy, hx, he.trans Sym2.eq_swap, hSymm x y ▸ hk⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
        rcases Sym2.eq_iff.mp (h₁.2.2.1.symm.trans h₂.2.2.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl rfl, Or.inr rfl]
      edge_mem_iff_exists_isLink := fun _ ↦ Iff.rfl
      left_mem_of_isLink := fun _ _ _ h ↦ h.1 }
  have hlink : ∀ {x y : ℕ}, x ∈ V₀ → y ∈ V₀ →
      H.linkEdgeSet x y = (fun k : ℕ ↦ (s(x, y), k)) '' (Finset.range (mult x y) : Set ℕ) := by
    intro x y hx hy; ext ⟨p, k⟩
    simp only [mem_linkEdgeSet_iff, H, hx, hy, true_and, mem_image, Finset.mem_coe,
      Finset.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨hp, hk⟩ ↦ ⟨k, hk, hp.symm, rfl⟩, fun ⟨_, hk, hp, hk'⟩ ↦ ⟨hp.symm, hk' ▸ hk⟩⟩
  let φ : V(G) ≃ V(H) := Equiv.ofInjective f hf
  have hmult : ∀ x y : V(G), G.edgeMultiplicity x.val y.val =
      H.edgeMultiplicity (φ x).val (φ y).val :=
    fun x y ↦ by
      have hx : f x ∈ V₀ := ⟨x, rfl⟩; have hy : f y ∈ V₀ := ⟨y, rfl⟩
      rw [H.edgeMultiplicity_def, show (φ x).val = f x from rfl, show (φ y).val = f y from rfl,
        hlink hx hy, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Set.ncard_coe_finset, Finset.card_range]
      simp only [mult, hx, hy, ↓reduceDIte, hf (Classical.choose_spec hx),
        hf (Classical.choose_spec hy)]
  have hiso : IsRootedMultigraphIso G o H (f ⟨o, ho⟩) := ⟨ho, ⟨⟨o, ho⟩, rfl⟩, φ, rfl, hmult⟩
  have hHloc : H.IsLocallyFinite := hiso.isMultigraphIso.isLocallyFinite hloc fun i hi j hj ↦ by
    rw [hlink hi hj]; exact (Finset.finite_toSet _).image _
  exact ⟨⟨H, f ⟨o, ho⟩, ⟨⟨o, ho⟩, rfl⟩,
    (hiso.isMultigraphIso.connected_iff hloc hHloc).mp hconn, hHloc⟩, hiso⟩

/-- Universe-polymorphic constructor mapping any locally finite multigraph `G : Graph α β` and
root `o ∈ V(G)` to the rooted isomorphism class of its connected component `(C_G(o), o)`. -/
noncomputable def rootedComponentClass {α : Type u} {β : Type v} (G : Graph α β)
    (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) : RootedMultigraphClass :=
  Quotient.mk RootedMultigraph.setoid
    (Classical.choose (by
      exact exists_rootedMultigraph_iso (G.connectedComponentOf o ho).val
        (G.connectedComponentOf o ho).property.connected
        (hloc.mono (G.connectedComponentOf o ho).property.le)
        o (mem_vertexSet_connectedComponentOf_self ho)))

private theorem rootedComponentClass_rep_spec {α : Type u} {β : Type v} (G : Graph α β)
    (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) :
    ∃ M : RootedMultigraph, rootedComponentClass G hloc o ho = mkClass M ∧
      IsRootedMultigraphIso (G.connectedComponentOf o ho).val o M.graph M.root := by
  let hex := exists_rootedMultigraph_iso (G.connectedComponentOf o ho).val
    (G.connectedComponentOf o ho).property.connected (hloc.mono
        (G.connectedComponentOf o ho).property.le)
    o (mem_vertexSet_connectedComponentOf_self ho)
  exact ⟨Classical.choose hex, rfl, Classical.choose_spec hex⟩

/-- **Universal property of `rootedComponentClass`**: equality in `RootedMultigraphClass` holds if
and only if the connected components of the roots are rooted-multiplicity-isomorphic. -/
theorem rootedComponentClass_eq_iff {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} {h₁ : G₁.IsLocallyFinite} {o₁ : α₁} {ho₁ : o₁ ∈ V(G₁)}
    {G₂ : Graph α₂ β₂} {h₂ : G₂.IsLocallyFinite} {o₂ : α₂} {ho₂ : o₂ ∈ V(G₂)} :
    rootedComponentClass G₁ h₁ o₁ ho₁ = rootedComponentClass G₂ h₂ o₂ ho₂ ↔
      IsRootedMultigraphIso (G₁.connectedComponentOf o₁ ho₁).val o₁
        (G₂.connectedComponentOf o₂ ho₂).val o₂ := by
  obtain ⟨M₁, hM₁, hiso₁⟩ := rootedComponentClass_rep_spec G₁ h₁ o₁ ho₁
  obtain ⟨M₂, hM₂, hiso₂⟩ := rootedComponentClass_rep_spec G₂ h₂ o₂ ho₂
  rw [hM₁, hM₂, mkClass_eq_iff]
  exact ⟨fun h ↦ hiso₁.trans (h.trans hiso₂.symm), fun h ↦ hiso₁.symm.trans (h.trans hiso₂)⟩

/-- On connected locally finite multigraphs, `rootedComponentClass` equality is equivalent to
`IsRootedMultigraphIso G₁ o₁ G₂ o₂`. -/
theorem rootedComponentClass_eq_iff_of_connected {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂} {G₁ : Graph α₁ β₁} {h₁ : G₁.IsLocallyFinite} {o₁ : α₁}
    {ho₁ : o₁ ∈ V(G₁)} {G₂ : Graph α₂ β₂} {h₂ : G₂.IsLocallyFinite} {o₂ : α₂}
    {ho₂ : o₂ ∈ V(G₂)} (hc₁ : G₁.Connected) (hc₂ : G₂.Connected) :
    rootedComponentClass G₁ h₁ o₁ ho₁ = rootedComponentClass G₂ h₂ o₂ ho₂ ↔
      IsRootedMultigraphIso G₁ o₁ G₂ o₂ := by
  rw [rootedComponentClass_eq_iff, hc₁.connectedComponentOf_eq_self ho₁,
    hc₂.connectedComponentOf_eq_self ho₂]

private theorem mkClass_eq_rootedComponentClass (M : RootedMultigraph) :
    mkClass M = rootedComponentClass M.graph M.locallyFinite M.root M.root_mem := by
  obtain ⟨N, hN, hiso⟩ := rootedComponentClass_rep_spec M.graph M.locallyFinite M.root M.root_mem
  rw [hN, mkClass_eq_iff]
  rwa [M.connected.connectedComponentOf_eq_self M.root_mem] at hiso

private theorem loopless_iff_edgeMultiplicity_self {α : Type u} {β : Type v} {G : Graph α β}
    (hloc : G.IsLocallyFinite) :
    G.Loopless ↔ ∀ x : V(G), G.edgeMultiplicity x.val x.val = 0 := by
  rw [loopless_iff]
  refine ⟨fun hl x ↦ ?_, fun hm e u hu ↦ ?_⟩
  · have hem : G.linkEdgeSet x.val x.val = ∅ :=
      eq_empty_of_forall_notMem fun e he ↦ hl e x.val ((mem_linkEdgeSet_iff G _ _ e).mp he)
    rw [edgeMultiplicity_def, hem, ncard_empty]
  · have hpos : 0 < G.edgeMultiplicity u u := by
      rw [edgeMultiplicity_def]
      exact (Set.ncard_pos (hloc.finite_linkEdgeSet u u)).mpr
        ⟨e, (mem_linkEdgeSet_iff G u u e).mpr hu⟩
    exact absurd (hm ⟨u, hu.vertex_mem⟩) (ne_of_gt hpos)

namespace RootedMultigraphClass

/-- Every rooted multigraph class admits a canonical `RootedMultigraph` representative. -/
theorem exists_rep (x : RootedMultigraphClass) :
    ∃ M : RootedMultigraph, x = rootedComponentClass M.graph M.locallyFinite M.root M.root_mem := by
  induction x using indClass with | _ M => exact ⟨M, mkClass_eq_rootedComponentClass M⟩

/-- Radius-`r` ball truncation on `RootedMultigraphClass`. -/
noncomputable def ball (r : ℕ) : RootedMultigraphClass → RootedMultigraphClass :=
  Quotient.lift
    (fun M : RootedMultigraph ↦
      rootedComponentClass (M.graph.ballSubgraph M.root r)
        (ballSubgraph_isLocallyFinite M.locallyFinite M.root r)
        M.root (M.graph.self_mem_vertexSet_ballSubgraph M.root_mem r))
    fun M₁ M₂ h ↦ (rootedComponentClass_eq_iff_of_connected
      (M₁.graph.ballSubgraph_connected M₁.root_mem r)
      (M₂.graph.ballSubgraph_connected M₂.root_mem r)).mpr
      (h.ballSubgraph M₁.locallyFinite M₂.locallyFinite r)

private theorem ball_mkClass (M : RootedMultigraph) (r : ℕ) :
    ball r (mkClass M) = rootedComponentClass (M.graph.ballSubgraph M.root r)
      (ballSubgraph_isLocallyFinite M.locallyFinite M.root r) M.root
      (M.graph.self_mem_vertexSet_ballSubgraph M.root_mem r) := rfl

/-- Evaluation of `RootedMultigraphClass.ball` on `rootedComponentClass`. -/
@[simp] theorem ball_rootedComponentClass {α : Type u} {β : Type v} (G : Graph α β)
    (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) (r : ℕ) :
    ball r (rootedComponentClass G hloc o ho) =
      rootedComponentClass (G.ballSubgraph o r) (ballSubgraph_isLocallyFinite hloc o r) o
        (G.self_mem_vertexSet_ballSubgraph ho r) := by
  obtain ⟨M, hM, hiso⟩ := rootedComponentClass_rep_spec G hloc o ho
  rw [hM, ball_mkClass, rootedComponentClass_eq_iff_of_connected
    (M.graph.ballSubgraph_connected M.root_mem r) (G.ballSubgraph_connected ho r)]
  have hb := hiso.symm.ballSubgraph M.locallyFinite
    (hloc.mono (G.connectedComponentOf o ho).property.le) r
  have hC : G.induce V((G.connectedComponentOf o ho).val) = (G.connectedComponentOf o ho).val :=
    le_antisymm ((G.connectedComponentOf o ho).property.isInducedSubgraph.le_of_le_subset
      (G.induce_le (G.connectedComponentOf o ho).property.le.vertexSet_mono) subset_rfl)
      ⟨subset_rfl, fun _ _ _ h ↦
        ⟨h.mono (G.connectedComponentOf o ho).property.le, h.left_mem, h.right_mem⟩⟩
  have hsub := closedBallSet_subset_comp ho r
  have hCB : ((G.connectedComponentOf o ho).val).ballSubgraph o r = G.ballSubgraph o r := by
    change ((G.connectedComponentOf o ho).val).induce _ = G.induce _
    rw [← hC, closedBallSet_induce_eq ho hsub
        (G.connectedComponentOf o ho).property.le.vertexSet_mono,
      induce_induce_of_subset G hsub]
  rwa [hCB] at hb

/-- Iterating ball truncations with `r ≤ s` collapses to `ball r`. -/
@[simp] theorem ball_ball_of_le {r s : ℕ} (hr : r ≤ s) (x : RootedMultigraphClass) :
    ball r (ball s x) = ball r x := by
  induction x using indClass with | _ M =>
    simp only [mkClass_eq_rootedComponentClass M, ball_rootedComponentClass]
    rw [rootedComponentClass_eq_iff_of_connected
        ((M.graph.ballSubgraph M.root s).ballSubgraph_connected
          (M.graph.self_mem_vertexSet_ballSubgraph M.root_mem s) r)
        (M.graph.ballSubgraph_connected M.root_mem r),
      M.graph.ballSubgraph_ballSubgraph_of_le M.root hr]
    exact IsRootedMultigraphIso.refl _ (M.graph.self_mem_vertexSet_ballSubgraph M.root_mem r)

/-- Equality in `RootedMultigraphClass` holds if and only if all `r`-balls agree. -/
theorem eq_iff_forall_ball_eq {x y : RootedMultigraphClass} :
    x = y ↔ ∀ r : ℕ, ball r x = ball r y := by
  induction x using indClass with | _ M₁ =>
    induction y using indClass with | _ M₂ =>
      rw [mkClass_eq_rootedComponentClass M₁, mkClass_eq_rootedComponentClass M₂,
        rootedComponentClass_eq_iff_of_connected M₁.connected M₂.connected]
      simp_rw [ball_rootedComponentClass, rootedComponentClass_eq_iff_of_connected
        (M₁.graph.ballSubgraph_connected M₁.root_mem _)
        (M₂.graph.ballSubgraph_connected M₂.root_mem _)]
      exact (forall_ballSubgraph_isRootedMultigraphIso_iff M₁.connected M₂.connected
        M₁.locallyFinite M₂.locallyFinite M₁.root_mem M₂.root_mem).symm

/-- For every radius `r : ℕ`, the range of `ball r` is countable. -/
theorem countable_range_ball (r : ℕ) : (Set.range (ball r)).Countable := by
  classical
  have hex : ∀ z : Set.range (ball r), ∃ M : RootedMultigraph, ball r (mkClass M) = z.val :=
    fun z ↦ by obtain ⟨x, hx⟩ := z.property; induction x using indClass with | _ M => exact ⟨M, hx⟩
  choose M hM using hex
  have hfinH : ∀ z : Set.range (ball r),
      Finite V((M z).graph.ballSubgraph (M z).root r) := fun z ↦
    (show V((M z).graph.ballSubgraph (M z).root r).Finite from
      (M z).locallyFinite.finite_closedBallSet (M z).root r).to_subtype
  let code : Set.range (ball r) → ℕ × ℕ × Finset (ℕ × ℕ × ℕ) := fun z ↦
    let H := (M z).graph.ballSubgraph (M z).root r
    have := hfinH z
    let e : V(H) ≃ Fin (Nat.card V(H)) := Finite.equivFin V(H)
    ⟨Nat.card V(H),
      (e ⟨(M z).root, (M z).graph.self_mem_vertexSet_ballSubgraph (M z).root_mem r⟩).val,
      (Finset.univ : Finset (Fin (Nat.card V(H)) × Fin (Nat.card V(H)))).image fun p ↦
        (p.1.val, p.2.val, H.edgeMultiplicity (e.symm p.1).val (e.symm p.2).val)⟩
  have hcode_inj : Injective code := fun z₁ z₂ hz ↦ by
    have hn : (code z₁).1 = (code z₂).1 := congrArg Prod.fst hz
    have hroot : (code z₁).2.1 = (code z₂).2.1 := congrArg (fun p ↦ p.2.1) hz
    have hS : (code z₁).2.2 = (code z₂).2.2 := congrArg (fun p ↦ p.2.2) hz
    let H₁ := (M z₁).graph.ballSubgraph (M z₁).root r
    let H₂ := (M z₂).graph.ballSubgraph (M z₂).root r
    have : Finite V(H₁) := hfinH z₁; have : Finite V(H₂) := hfinH z₂
    let e₁ : V(H₁) ≃ Fin (Nat.card V(H₁)) := Finite.equivFin V(H₁)
    let e₂ : V(H₂) ≃ Fin (Nat.card V(H₂)) := Finite.equivFin V(H₂)
    let φ : V(H₁) ≃ V(H₂) := e₁.trans ((finCongr hn).trans e₂.symm)
    have hroot_eq :
        e₂ ⟨(M z₂).root, (M z₂).graph.self_mem_vertexSet_ballSubgraph (M z₂).root_mem r⟩ =
          finCongr hn
            (e₁ ⟨(M z₁).root, (M z₁).graph.self_mem_vertexSet_ballSubgraph (M z₁).root_mem r⟩) :=
      Fin.ext hroot.symm
    have hiso : IsRootedMultigraphIso H₁ (M z₁).root H₂ (M z₂).root := by
      refine ⟨(M z₁).graph.self_mem_vertexSet_ballSubgraph (M z₁).root_mem r,
        (M z₂).graph.self_mem_vertexSet_ballSubgraph (M z₂).root_mem r, φ,
        e₂.symm_apply_eq.mpr hroot_eq.symm, fun x y ↦ ?_⟩
      have hmem₁ : ((e₁ x).val, (e₁ y).val, H₁.edgeMultiplicity x.val y.val) ∈ (code z₁).2.2 :=
        Finset.mem_image.mpr ⟨(e₁ x, e₁ y), Finset.mem_univ _, by
          change ((e₁ x).val, (e₁ y).val, H₁.edgeMultiplicity (e₁.symm (e₁ x)).val (e₁.symm
              (e₁ y)).val) = _
          rw [e₁.symm_apply_apply, e₁.symm_apply_apply]⟩
      rw [hS] at hmem₁
      obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.mem_image.mp hmem₁
      have hxi : i = finCongr hn (e₁ x) := Fin.ext (congrArg Prod.fst hij)
      have hyj : j = finCongr hn (e₁ y) := Fin.ext (congrArg (fun p ↦ p.2.1) hij)
      have hm : H₂.edgeMultiplicity (e₂.symm i).val (e₂.symm j).val =
          H₁.edgeMultiplicity x.val y.val :=
        congrArg (fun p ↦ p.2.2) hij
      simp only [φ, Equiv.trans_apply, ← hxi, ← hyj]; exact hm.symm
    apply Subtype.ext; rw [← hM z₁, ← hM z₂, ball_mkClass, ball_mkClass]
    exact (rootedComponentClass_eq_iff_of_connected
      ((M z₁).graph.ballSubgraph_connected (M z₁).root_mem r)
      ((M z₂).graph.ballSubgraph_connected (M z₂).root_mem r)).mpr hiso
  exact Set.countable_coe_iff.mp hcode_inj.countable

/-- Predicate asserting that a rooted multigraph isomorphism class has no self-loops. -/
def IsLoopless : RootedMultigraphClass → Prop :=
  Quotient.lift (fun M : RootedMultigraph ↦ M.graph.Loopless) fun M₁ M₂ ⟨_, _, φ, _, hφ⟩ ↦
    propext ((loopless_iff_edgeMultiplicity_self M₁.locallyFinite).trans
      ((Iff.intro (fun h y ↦ by simpa using (hφ (φ.symm y) (φ.symm y)).symm.trans (h _))
        (fun h x ↦ (hφ x x).trans (h _))).trans
        (loopless_iff_edgeMultiplicity_self M₂.locallyFinite).symm))

/-- Every loopless ambient multigraph projects to a loopless `RootedMultigraphClass`. -/
theorem isLoopless_rootedComponentClass {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless]
    (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) :
    IsLoopless (rootedComponentClass G hloc o ho) := by
  obtain ⟨M, hM, _, _, φ, _, hφ⟩ := rootedComponentClass_rep_spec G hloc o ho
  rw [hM]; change M.graph.Loopless
  have hC : (G.connectedComponentOf o ho).val.Loopless :=
    Loopless.anti (G.connectedComponentOf o ho).property.le
  have hC0 := (loopless_iff_edgeMultiplicity_self
    (hloc.mono (G.connectedComponentOf o ho).property.le)).mp hC
  exact (loopless_iff_edgeMultiplicity_self M.locallyFinite).mpr fun y ↦ by
    simpa using (hφ (φ.symm y) (φ.symm y)).symm.trans (hC0 _)

/-- Any two loopless rooted multigraph classes have equal `0`-balls. -/
theorem ball_zero_eq_of_loopless {x y : RootedMultigraphClass} (hx : x.IsLoopless)
    (hy : y.IsLoopless) : ball 0 x = ball 0 y := by
  induction x using indClass with | _ M₁ =>
    induction y using indClass with | _ M₂ =>
      change M₁.graph.Loopless at hx; change M₂.graph.Loopless at hy
      rw [ball_mkClass, ball_mkClass, rootedComponentClass_eq_iff_of_connected
        (M₁.graph.ballSubgraph_connected M₁.root_mem 0)
        (M₂.graph.ballSubgraph_connected M₂.root_mem 0)]
      have hu₁ : ∀ u : V(M₁.graph.ballSubgraph M₁.root 0), u.val = M₁.root := fun u ↦ by
        have h : u.val ∈ M₁.graph.closedBallSet M₁.root 0 := u.property
        rwa [M₁.graph.closedBallSet_zero_eq_singleton M₁.root_mem, mem_singleton_iff] at h
      have hu₂ : ∀ v : V(M₂.graph.ballSubgraph M₂.root 0), v.val = M₂.root := fun v ↦ by
        have h : v.val ∈ M₂.graph.closedBallSet M₂.root 0 := v.property
        rwa [M₂.graph.closedBallSet_zero_eq_singleton M₂.root_mem, mem_singleton_iff] at h
      have hb₁ := M₁.graph.self_mem_vertexSet_ballSubgraph M₁.root_mem 0
      have hb₂ := M₂.graph.self_mem_vertexSet_ballSubgraph M₂.root_mem 0
      refine ⟨hb₁, hb₂, ⟨fun _ ↦ ⟨M₂.root, hb₂⟩, fun _ ↦ ⟨M₁.root, hb₁⟩,
          fun u ↦ Subtype.ext (hu₁ u).symm, fun v ↦ Subtype.ext (hu₂ v).symm⟩, rfl, fun u v ↦ ?_⟩
      have hl₁ := (loopless_iff_edgeMultiplicity_self (M₁.locallyFinite.induce _)).mp
        (Loopless.anti (M₁.graph.induce_le (M₁.graph.closedBallSet_subset_vertexSet _ 0))) u
      have hl₂ := (loopless_iff_edgeMultiplicity_self (M₂.locallyFinite.induce _)).mp
        (Loopless.anti (M₂.graph.induce_le (M₂.graph.closedBallSet_subset_vertexSet _ 0)))
        ⟨M₂.root, hb₂⟩
      have huv : u.val = v.val := (hu₁ u).trans (hu₁ v).symm
      change (M₁.graph.ballSubgraph M₁.root 0).edgeMultiplicity u.val v.val =
        (M₂.graph.ballSubgraph M₂.root 0).edgeMultiplicity M₂.root M₂.root
      rw [← huv]
      exact hl₁.trans hl₂.symm

/-- Extended vertex cardinality `|C(o)| ∈ ℕ∞` of a rooted multigraph class. -/
noncomputable def componentENCard : RootedMultigraphClass → ℕ∞ :=
  Quotient.lift (fun M : RootedMultigraph ↦ V(M.graph).encard) fun _ _ ⟨_, _, φ, _, _⟩ ↦
    Set.encard_congr φ

@[simp] theorem componentENCard_rootedComponentClass {α : Type u} {β : Type v} (G : Graph α β)
    (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) :
    componentENCard (rootedComponentClass G hloc o ho) =
      V((G.connectedComponentOf o ho).val).encard := by
  obtain ⟨M, hM, _, _, φ, _, _⟩ := rootedComponentClass_rep_spec G hloc o ho
  rw [hM]; exact (Set.encard_congr φ).symm

/-- Every rooted multigraph class has at least one vertex (`1 ≤ componentENCard x`). -/
theorem one_le_componentENCard (x : RootedMultigraphClass) : 1 ≤ componentENCard x := by
  induction x using indClass with | _ M =>
    exact Set.one_le_encard_iff_nonempty.mpr ⟨M.root, M.root_mem⟩

/-- Component-size versus `k`-ball-size equivalence on `RootedMultigraphClass`. -/
theorem lt_componentENCard_iff_ball (x : RootedMultigraphClass) (k : ℕ) :
    (k : ℕ∞) < componentENCard x ↔ (k : ℕ∞) < componentENCard (ball k x) := by
  induction x using indClass with | _ M =>
    rw [mkClass_eq_rootedComponentClass M, ball_rootedComponentClass,
      componentENCard_rootedComponentClass, componentENCard_rootedComponentClass,
      (M.graph.ballSubgraph_connected M.root_mem k).connectedComponentOf_eq_self _,
      vertexSet_ballSubgraph]
    exact lt_encard_connectedComponentOf_iff M.root_mem k

/-- Reciprocal component cardinality `|C(o)|⁻¹ ∈ [0, 1]` (`0` when `|C(o)| = ⊤`). -/
noncomputable def invComponentCard (x : RootedMultigraphClass) : ℝ :=
  if componentENCard x = ⊤ then 0 else ((componentENCard x).toNat : ℝ)⁻¹

/-- Unfolding characterization of `invComponentCard`. -/
theorem invComponentCard_def (x : RootedMultigraphClass) :
    invComponentCard x =
      if componentENCard x = ⊤ then 0 else ((componentENCard x).toNat : ℝ)⁻¹ := (rfl)

/-- `invComponentCard x` is nonnegative for every `x`. -/
theorem invComponentCard_nonneg (x : RootedMultigraphClass) : 0 ≤ invComponentCard x := by
  rw [invComponentCard_def]; split_ifs <;> positivity

/-- `invComponentCard x ≤ 1` for every `x`. -/
theorem invComponentCard_le_one (x : RootedMultigraphClass) : invComponentCard x ≤ 1 := by
  rw [invComponentCard_def]; split_ifs with htop; · norm_num
  have hle := one_le_componentENCard x
  rw [← ENat.natCast_toNat htop, Nat.one_le_cast] at hle
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hle)

/-! #### Benjamini--Schramm Ultrametric, Second Countability, and Borel Continuity -/

private noncomputable def firstDiff (x y : RootedMultigraphClass) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ball r x ≠ ball r y), (r : ℕ∞)

private noncomputable def bsRadius (a : ℕ∞) : ℝ :=
  if a = ⊤ then 0 else if a = 0 then 2 else 1 / (a.toNat : ℝ)

private theorem bsRadius_coe_succ (n : ℕ) :
    bsRadius ((n + 1 : ℕ) : ℕ∞) = 1 / ((n : ℝ) + 1) := by
  have hne : ((n + 1 : ℕ) : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have htop : ((n + 1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top (n + 1)
  dsimp only [bsRadius]; simp only [htop, hne, ↓reduceIte, ENat.toNat_natCast]
  push_cast; rfl

private theorem bsRadius_antitone : Antitone bsRadius := fun a b hab ↦ by
  by_cases hb : b = ⊤
  · subst hb; dsimp [bsRadius]; split_ifs <;> positivity
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp
      (ne_of_lt (lt_of_le_of_lt hab (lt_top_iff_ne_top.mpr hb)))
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    have hnm : n ≤ m := Nat.cast_le.mp hab
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [show bsRadius ((0 : ℕ) : ℕ∞) = 2 by simp [bsRadius], bsRadius_coe_succ]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        exact (div_le_one_of_le₀ (by linarith) (by linarith)).trans (by norm_num)
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [bsRadius_coe_succ, bsRadius_coe_succ]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnm)

private theorem min_firstDiff_le (x y z : RootedMultigraphClass) :
    min (firstDiff x y) (firstDiff y z) ≤ firstDiff x z :=
  le_iInf₂ fun r hxz ↦ by
    by_cases hxy : ball r x = ball r y
    · exact (min_le_right _ _).trans (iInf₂_le r fun hyz ↦ hxz (hxy.trans hyz))
    · exact (min_le_left _ _).trans (iInf₂_le r hxy)

/-- Benjamini--Schramm metric space structure on `RootedMultigraphClass`. -/
noncomputable instance instMetricSpace : MetricSpace RootedMultigraphClass where
  dist x y :=
    let a := ⨅ (r : ℕ) (_ : ball r x ≠ ball r y), (r : ℕ∞)
    if a = ⊤ then 0 else if a = 0 then 2 else 1 / (a.toNat : ℝ)
  dist_self _ := by simp
  dist_comm _ _ := by simp only [ne_comm]
  dist_triangle x y z := by
    have hnn : ∀ a, 0 ≤ bsRadius a := fun a ↦ by dsimp [bsRadius]; split_ifs <;> positivity
    exact ((bsRadius_antitone (min_firstDiff_le x y z)).trans_eq
      (bsRadius_antitone.map_inf _ _)).trans
      (max_le (le_add_of_nonneg_right (hnn _)) (le_add_of_nonneg_left (hnn _)))
  eq_of_dist_eq_zero {x y} h := by
    change bsRadius (firstDiff x y) = 0 at h
    have htop : firstDiff x y = ⊤ := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hn] at h
      cases n with
      | zero => simp [bsRadius] at h
      | succ n => rw [bsRadius_coe_succ] at h; exact ne_of_gt (by positivity) h
    exact eq_iff_forall_ball_eq.mpr (by simpa [firstDiff] using htop)

/-- Ultrametric property `dist x z ≤ max (dist x y) (dist y z)` on `RootedMultigraphClass`. -/
instance instIsUltrametricDist : IsUltrametricDist RootedMultigraphClass where
  dist_triangle_max x y z := by
    exact (bsRadius_antitone (min_firstDiff_le x y z)).trans_eq (bsRadius_antitone.map_inf _ _)

/-- Closed-ball agreement characterization: `dist x y ≤ 1 / (r + 1) ↔ ball r x = ball r y`. -/
theorem dist_le_one_div_add_one_iff (x y : RootedMultigraphClass) (r : ℕ) :
    dist x y ≤ 1 / ((r : ℝ) + 1) ↔ ball r x = ball r y := by
  change bsRadius (firstDiff x y) ≤ _ ↔ _
  rw [← bsRadius_coe_succ r]
  refine ⟨fun hle ↦ ?_, fun heq ↦ bsRadius_antitone (le_iInf₂ fun m hm ↦ ?_)⟩
  · by_contra hne
    have hfd : firstDiff x y ≤ (r : ℕ∞) := iInf₂_le r hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (ne_of_lt (lt_of_le_of_lt hfd (ENat.natCast_lt_top r)))
    rw [← hm] at hfd hle
    have hmr : m ≤ r := Nat.cast_le.mp hfd
    cases m with
    | zero =>
      rw [show bsRadius ((0 : ℕ) : ℕ∞) = 2 by simp [bsRadius], bsRadius_coe_succ] at hle
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hr1 : (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    | succ k =>
      rw [bsRadius_coe_succ, bsRadius_coe_succ] at hle
      have hlt : (1 : ℝ) / ((r : ℝ) + 1) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_of_le hmr)
      linarith
  · by_contra! hlt
    have hm_le : m ≤ r := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
    exact hm (by rw [← ball_ball_of_le hm_le x, ← ball_ball_of_le hm_le y, heq])

/-- Strict open-ball characterization:
`dist x y < 1 / (r + 1) ↔ ball (r + 1) x = ball (r + 1) y`. -/
theorem dist_lt_one_div_add_one_iff (x y : RootedMultigraphClass) (r : ℕ) :
    dist x y < 1 / ((r : ℝ) + 1) ↔ ball (r + 1) x = ball (r + 1) y := by
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ((dist_le_one_div_add_one_iff x y (r + 1)).mpr heq).trans_lt
    (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith))⟩
  by_contra hne
  exact not_le_of_gt hlt (by
    change _ ≤ bsRadius (firstDiff x y); rw [← bsRadius_coe_succ r]
    exact bsRadius_antitone (iInf₂_le (r + 1) hne))

private theorem ball_eq_of_dist_lt {x y : RootedMultigraphClass} {r : ℕ}
    (h : dist x y < 1 / ((r : ℝ) + 1)) : ball r x = ball r y := by
  rw [← ball_ball_of_le r.le_succ x, ← ball_ball_of_le r.le_succ y,
    (dist_lt_one_div_add_one_iff x y r).mp h]

/-- Explicit Benjamini--Schramm formula `dist x y = 1 / (R* + 1)` whenever `ball 0 x = ball 0 y`
and `x ≠ y`, where `R* = sSup {r : ℕ | ball r x = ball r y}`. -/
theorem dist_eq_one_div_sSup_add_one {x y : RootedMultigraphClass} (h0 : ball 0 x = ball 0 y)
    (hne : x ≠ y) : dist x y = 1 / (↑(sSup {r : ℕ | ball r x = ball r y}) + 1) := by
  let S : Set ℕ := {r : ℕ | ball r x = ball r y}
  obtain ⟨m, hm⟩ := not_forall.mp (eq_iff_forall_ball_eq.not.mp hne)
  have hbdd : BddAbove S := ⟨m, fun r hr ↦ by
    by_contra! hlt; exact hm (by rw [← ball_ball_of_le hlt.le x, ← ball_ball_of_le hlt.le y, hr])⟩
  exact le_antisymm ((dist_le_one_div_add_one_iff x y (sSup S)).mpr (Nat.sSup_mem ⟨0, h0⟩ hbdd))
    (not_lt.mp (mt (dist_lt_one_div_add_one_iff x y (sSup S)).mp
      fun h ↦ Nat.not_succ_le_self _ (le_csSup hbdd h)))

/-- On distinct loopless rooted multigraph classes, `dist x y = 1 / (R* + 1)` holds
unconditionally. -/
theorem dist_eq_one_div_sSup_add_one_of_loopless {x y : RootedMultigraphClass}
    (hx : x.IsLoopless) (hy : y.IsLoopless) (hne : x ≠ y) :
    dist x y = 1 / (↑(sSup {r : ℕ | ball r x = ball r y}) + 1) :=
  dist_eq_one_div_sSup_add_one (ball_zero_eq_of_loopless hx hy) hne

/-- `RootedMultigraphClass` is separable, with countable dense subset `⋃ r : ℕ, range (ball r)`. -/
instance instSeparableSpace : SeparableSpace RootedMultigraphClass := by
  refine ⟨⟨⋃ r : ℕ, Set.range (ball r), Set.countable_iUnion countable_range_ball, ?_⟩⟩
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  exact ⟨ball (r + 1) x, ((dist_lt_one_div_add_one_iff (ball (r + 1) x) x r).mpr
    (ball_ball_of_le le_rfl x)).trans hr, Set.mem_iUnion.mpr ⟨r + 1, x, rfl⟩⟩

/-- `RootedMultigraphClass` has a second-countable topology. -/
instance instSecondCountableTopology : SecondCountableTopology RootedMultigraphClass :=
  UniformSpace.secondCountable_of_separable RootedMultigraphClass

/-- Canonical Borel measurable space on `RootedMultigraphClass`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace RootedMultigraphClass :=
  borel RootedMultigraphClass

/-- `RootedMultigraphClass` is a Borel space with respect to its Benjamini--Schramm metric. -/
instance instBorelSpace : BorelSpace RootedMultigraphClass := ⟨rfl⟩

/-- Every radius-`r` ball projection `ball r` is continuous. -/
theorem continuous_ball (r : ℕ) : Continuous (ball r) :=
  Metric.continuous_iff.mpr fun _ _ hε ↦
    ⟨1 / ((r : ℝ) + 1), by positivity, fun _ hy ↦ by simpa [ball_eq_of_dist_lt hy] using hε⟩

private theorem isOpen_of_ball_pred (k : ℕ) (P : RootedMultigraphClass → Prop) :
    IsOpen {x : RootedMultigraphClass | P (ball k x)} :=
  Metric.isOpen_iff.mpr fun _ hx ↦ ⟨1 / ((k : ℝ) + 1), by positivity,
    fun _ hy ↦ by simpa [Set.mem_ofPred_eq, ball_eq_of_dist_lt hy] using hx⟩

/-- For every `c : ℕ∞`, the strict superlevel set `{x | c < componentENCard x}` is open. -/
theorem isOpen_lt_componentENCard (c : ℕ∞) :
    IsOpen {x : RootedMultigraphClass | c < componentENCard x} := by
  cases c with
  | top => convert isOpen_empty; simp
  | coe k =>
    convert isOpen_of_ball_pred k (fun z ↦ (k : ℕ∞) < componentENCard z) using 1
    ext x; exact lt_componentENCard_iff_ball x k

/-- For every `c : ℕ∞`, the superlevel set `{x | c ≤ componentENCard x}` is closed. -/
theorem isClosed_le_componentENCard (c : ℕ∞) :
    IsClosed {x : RootedMultigraphClass | c ≤ componentENCard x} := by
  have hcl : ∀ k : ℕ, IsClosed {x : RootedMultigraphClass | (k : ℕ∞) < componentENCard x} :=
    fun k ↦ isOpen_compl_iff.mp (by
      convert isOpen_of_ball_pred k (fun z ↦ ¬ (k : ℕ∞) < componentENCard z) using 1
      ext x; simp [← lt_componentENCard_iff_ball])
  cases c with
  | top =>
    have heq : {x : RootedMultigraphClass | ⊤ ≤ componentENCard x} =
        ⋂ k : ℕ, {x : RootedMultigraphClass | (k : ℕ∞) < componentENCard x} := by
      ext x; simp only [top_le_iff, Set.mem_ofPred_eq, mem_iInter]
      exact ⟨fun h k ↦ h ▸ ENat.natCast_lt_top k, fun h ↦ by
        by_contra hne; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        exact lt_irrefl (m : ℕ∞) (hm ▸ h m)⟩
    exact heq ▸ isClosed_iInter hcl
  | coe n =>
    cases n with
    | zero => convert isClosed_univ; simp
    | succ k =>
      convert hcl k using 1; ext x; simp [ENat.add_one_le_iff (ENat.natCast_ne_top k)]

/-- The reciprocal component size `invComponentCard : RootedMultigraphClass → ℝ` is continuous. -/
theorem continuous_invComponentCard : Continuous invComponentCard := by
  have hself : ∀ {x : RootedMultigraphClass} {k : ℕ}, componentENCard x ≤ k → ball k x = x := by
    intro x k hle; induction x using indClass with | _ M =>
      rw [mkClass_eq_rootedComponentClass M] at hle ⊢
      rw [ball_rootedComponentClass, rootedComponentClass_eq_iff_of_connected
        (M.graph.ballSubgraph_connected M.root_mem k) M.connected]
      rw [componentENCard_rootedComponentClass,
        M.connected.connectedComponentOf_eq_self M.root_mem] at hle
      have hfin : V(M.graph).Finite := Set.encard_lt_top_iff.mp
        (lt_of_le_of_lt hle (ENat.natCast_lt_top k))
      have hC := (M.locallyFinite.finite_and_ncard_connectedComponentOf_le_iff M.root_mem k).mp
        ⟨by rwa [M.connected.connectedComponentOf_eq_self M.root_mem],
          by rwa [M.connected.connectedComponentOf_eq_self M.root_mem, ← Nat.cast_le (α := ℕ∞),
            hfin.cast_ncard_eq]⟩
      rw [M.connected.connectedComponentOf_eq_self M.root_mem] at hC
      change IsRootedMultigraphIso (M.graph.induce _) _ _ _
      rw [← hC.2, induce_vertexSet]; exact IsRootedMultigraphIso.refl M.graph M.root_mem
  rw [Metric.continuous_iff]; intro x₀ ε hε
  by_cases htop : componentENCard x₀ = ⊤
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun x hx ↦ ?_⟩
    have hgt : (k : ℕ∞) < componentENCard x := by
      rw [lt_componentENCard_iff_ball, ball_eq_of_dist_lt hx, ← lt_componentENCard_iff_ball, htop]
      exact ENat.natCast_lt_top k
    rw [Real.dist_eq, show invComponentCard x₀ = 0 by simp [invComponentCard_def, htop], sub_zero,
      abs_of_nonneg (invComponentCard_nonneg x), invComponentCard_def x]
    split_ifs with hxtop; · exact hε
    rw [← ENat.natCast_toNat hxtop] at hgt; rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))).trans_lt hk
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun x hx ↦ ?_⟩
    have hbk := ball_eq_of_dist_lt hx
    have hxle : componentENCard x ≤ k := not_lt.mp fun hgt ↦ lt_irrefl (k : ℕ∞) (by
      rwa [lt_componentENCard_iff_ball x k, hbk, ← lt_componentENCard_iff_ball x₀ k, ← hk] at hgt)
    have hxx₀ : x = x₀ := by rw [← hself hxle, hbk, hself hk.symm.le]
    simpa [hxx₀] using hε

end RootedMultigraphClass

/-! ### Non-Vacuity Witnesses in `RootedMultigraphClass` -/

private theorem degree_ballSubgraph_one {α : Type u} {β : Type v} (G : Graph α β) {o : α}
    (ho : o ∈ V(G)) : (G.ballSubgraph o 1).degree o = G.degree o := by
  have hinc : (G.ballSubgraph o 1).incidenceSet o = G.incidenceSet o := by
    ext e; simp only [mem_incidenceSet, Inc, ballSubgraph, induce_isLink]
    refine ⟨fun ⟨w, hw, _, _⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw, G.self_mem_closedBallSet ho 1, ?_⟩⟩
    refine mem_closedBallSet_iff.mpr ⟨ho, hw.right_mem, ?_⟩
    by_cases hwo : w = o; · subst hwo; simp
    have hadj : G.toSimpleGraph.Adj ⟨o, ho⟩ ⟨w, hw.right_mem⟩ :=
      ⟨fun h ↦ hwo (Subtype.mk.inj h).symm, e, hw⟩
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
  have hloop : (G.ballSubgraph o 1).loopSet o = G.loopSet o := by
    ext e; simp [← isLink_self_iff, ballSubgraph, G.self_mem_closedBallSet ho 1]
  rw [degree_def, degree_def, eDegree_def, eDegree_def, hinc, hloop]

/-- Explicit non-vacuity witness exhibiting three pairwise distinct classes in
`RootedMultigraphClass` (isolated vertex, single edge, and parallel double-edge banana) with
Benjamini--Schramm distance `1`. -/
theorem exists_ne_rootedMultigraphClass :
    ∃ x y z : RootedMultigraphClass, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      dist x y = 1 ∧ dist y z = 1 := by
  let G₀ : Graph ℕ ℕ := Graph.noEdge {0} ℕ
  let G₁ : Graph ℕ ℕ := Graph.banana 0 1 {0}
  let G₂ : Graph ℕ ℕ := Graph.banana 0 1 {0, 1}
  have hloc₀ : G₀.IsLocallyFinite := fun _ _ ↦ by simp [G₀]
  have hloc₁ : G₁.IsLocallyFinite :=
    have : Finite E(G₁) := Set.finite_singleton 0; IsLocallyFinite.of_finite_edgeSet G₁
  have hloc₂ : G₂.IsLocallyFinite :=
    have : Finite E(G₂) := (Set.finite_singleton 1).insert 0; IsLocallyFinite.of_finite_edgeSet G₂
  have ho₀ : 0 ∈ V(G₀) := Set.mem_singleton 0
  have ho₁ : 0 ∈ V(G₁) := by simp [G₁]
  have ho₂ : 0 ∈ V(G₂) := by simp [G₂]
  have hne_deg : ∀ {H₁ H₂ : Graph ℕ ℕ} (l₁ : H₁.IsLocallyFinite) (l₂ : H₂.IsLocallyFinite)
      (m₁ : 0 ∈ V(H₁)) (m₂ : 0 ∈ V(H₂)), H₁.degree 0 ≠ H₂.degree 0 →
      RootedMultigraphClass.ball 1 (rootedComponentClass H₁ l₁ 0 m₁) ≠
        RootedMultigraphClass.ball 1 (rootedComponentClass H₂ l₂ 0 m₂) :=
    fun l₁ l₂ m₁ m₂ hd h ↦ by
      rw [RootedMultigraphClass.ball_rootedComponentClass,
        RootedMultigraphClass.ball_rootedComponentClass,
        rootedComponentClass_eq_iff_of_connected (ballSubgraph_connected _ m₁ 1)
          (ballSubgraph_connected _ m₂ 1)] at h
      have hdeg := h.degree_root_eq (ballSubgraph_isLocallyFinite l₁ 0 1)
        (ballSubgraph_isLocallyFinite l₂ 0 1)
      rw [degree_ballSubgraph_one _ m₁, degree_ballSubgraph_one _ m₂] at hdeg
      exact hd hdeg
  have hd₀ : G₀.degree 0 = 0 := degree_noEdge {0} 0
  have hd₁ : G₁.degree 0 = 1 := by
    rw [degree_banana_left (by decide) (Set.finite_singleton 0), ncard_singleton]
  have hd₂ : G₂.degree 0 = 2 := by
    rw [degree_banana_left (by decide) ((Set.finite_singleton 1).insert 0), ncard_pair (by decide)]
  have hxy := hne_deg hloc₀ hloc₁ ho₀ ho₁ (by omega)
  have hyz := hne_deg hloc₁ hloc₂ ho₁ ho₂ (by omega)
  have hxz := hne_deg hloc₀ hloc₂ ho₀ ho₂ (by omega)
  have : G₁.Loopless := ⟨fun _ _ hu ↦ by simp [G₁] at hu⟩
  have : G₂.Loopless := ⟨fun _ _ hu ↦ by simp [G₂] at hu⟩
  have hx0 := RootedMultigraphClass.isLoopless_rootedComponentClass G₀ hloc₀ 0 ho₀
  have hy0 := RootedMultigraphClass.isLoopless_rootedComponentClass G₁ hloc₁ 0 ho₁
  have hz0 := RootedMultigraphClass.isLoopless_rootedComponentClass G₂ hloc₂ 0 ho₂
  have hdist : ∀ (a b : RootedMultigraphClass), a.IsLoopless → b.IsLoopless →
      RootedMultigraphClass.ball 1 a ≠ RootedMultigraphClass.ball 1 b → dist a b = 1 :=
    fun a b ha hb hnb ↦ by
      have hle : dist a b ≤ 1 := by
        have h1 := (RootedMultigraphClass.dist_le_one_div_add_one_iff a b 0).mpr
          (RootedMultigraphClass.ball_zero_eq_of_loopless ha hb)
        norm_num at h1; exact h1
      have hge : 1 ≤ dist a b := not_lt.mp fun hlt ↦ hnb
        ((RootedMultigraphClass.dist_lt_one_div_add_one_iff a b 0).mp (by norm_num; exact hlt))
      exact le_antisymm hle hge
  exact ⟨rootedComponentClass G₀ hloc₀ 0 ho₀, rootedComponentClass G₁ hloc₁ 0 ho₁,
    rootedComponentClass G₂ hloc₂ 0 ho₂,
    fun h ↦ hxy (congrArg (RootedMultigraphClass.ball 1) h),
    fun h ↦ hyz (congrArg (RootedMultigraphClass.ball 1) h),
    fun h ↦ hxz (congrArg (RootedMultigraphClass.ball 1) h),
    hdist _ _ hx0 hy0 hxy, hdist _ _ hy0 hz0 hyz⟩

end BenjaminiSchramm

end Graph
