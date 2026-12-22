module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.TravelGroupoid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Vertex-Incident Spanning Trees and Travel Groupoid Bijections

This module develops vertex-incident spanning trees ($v$-spanning trees $S_G(v)$) on simple graphs
and establishes the Cho--Park--Sano and Matsumoto--Mizusawa bijections:

1. **Vertex-incident spanning trees** (`SimpleGraph.IncidentSpanningTree`,
   `SimpleGraph.incidentSpanningTreeEquivSubtype`, `SimpleGraph.instFintypeIncidentSpanningTree`,
   `SimpleGraph.SpanningTree.incidenceSet_subset_edgeSet_iff`,
   `SimpleGraph.incidentSpanningTreeEquivIncidenceSet`).
2. **Unique first-step operation in trees** (`SimpleGraph.IsTree.firstStep`,
   `SimpleGraph.IsTree.adj_firstStep`, `SimpleGraph.IsTree.firstStep_eq_of_adj`,
   `SimpleGraph.IsTree.dist_firstStep_add_one`, `SimpleGraph.IsTree.firstStep_eq_iff`,
   `SimpleGraph.IsTree.firstStep_eq_iff_dist`): the neighbor $A_T(u, v)$ of $u$ on the unique
   $u$--$v$ path in a tree $T$ ($A_T(u, u) = u$).
3. **Cho--Park--Sano bijection and enumeration** (`SimpleGraph.TravelGroupoidOn.treeGraph`,
   `SimpleGraph.TravelGroupoidOn.incidentSpanningTree`,
   `SimpleGraph.TravelGroupoidOn.ofIncidentSpanningTrees`,
   `SimpleGraph.nonConfusingTravelGroupoidOnEquiv`,
   `SimpleGraph.card_nonConfusingTravelGroupoidOn`).
4. **Matsumoto--Mizusawa bijection** (`SimpleGraph.IsSimpleIncidentTreeSystem`,
   `SimpleGraph.SimpleIncidentTreeSystem`, `SimpleGraph.isSimple_iff_isSimpleIncidentTreeSystem`,
   `SimpleGraph.simpleNonConfusingTravelGroupoidOnEquiv`,
   `SimpleGraph.card_simpleNonConfusingTravelGroupoidOn`).
5. **Nontrivial benchmarks**: exact counts on `⊤` (`Fin 3`) and `cycleGraph 4` (`Fin 4`), showing
   $|S_{C_4}(v)| = 2$, $|\mathcal{N}(C_4)| = 16$, and strict separation of simple systems.

## Main declarations

- `SimpleGraph.IncidentSpanningTree`, `SimpleGraph.incidentSpanningTreeEquivSubtype`,
  `SimpleGraph.incidentSpanningTreeEquivIncidenceSet`, `SimpleGraph.instFintypeIncidentSpanningTree`
- `SimpleGraph.IsTree.firstStep`, `SimpleGraph.IsTree.adj_firstStep`,
  `SimpleGraph.IsTree.firstStep_eq_of_adj`, `SimpleGraph.IsTree.dist_firstStep_add_one`,
  `SimpleGraph.IsTree.firstStep_eq_iff`, `SimpleGraph.IsTree.firstStep_eq_iff_dist`
- `SimpleGraph.TravelGroupoidOn.treeGraph`, `SimpleGraph.TravelGroupoidOn.incidentSpanningTree`,
  `SimpleGraph.TravelGroupoidOn.ofIncidentSpanningTrees`,
  `SimpleGraph.TravelGroupoidOn.isNonConfusing_ofIncidentSpanningTrees`,
  `SimpleGraph.nonConfusingTravelGroupoidOnEquiv`, `SimpleGraph.card_nonConfusingTravelGroupoidOn`
- `SimpleGraph.IsSimpleIncidentTreeSystem`, `SimpleGraph.SimpleIncidentTreeSystem`,
  `SimpleGraph.TravelGroupoidOn.isSimple_ofIncidentSpanningTrees_iff`,
  `SimpleGraph.isSimple_iff_isSimpleIncidentTreeSystem`,
  `SimpleGraph.simpleNonConfusingTravelGroupoidOnEquiv`,
  `SimpleGraph.card_simpleNonConfusingTravelGroupoidOn`
- `SimpleGraph.IncidentSpanningTree.top`, `SimpleGraph.card_incidentSpanningTree_cycleGraph_four`,
  `SimpleGraph.card_nonConfusingTravelGroupoidOn_cycleGraph_four`

## References

* Diogo Kendy Matsumoto, *Travel groupoids on complete multipartite graphs*, arXiv:2412.05510
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Vertex-Incident Spanning Trees ($v$-Spanning Trees $S_G(v)$) -/

section IncidentSpanningTree

variable {V : Type*}

/-- A spanning tree `T` of `G` contains all `G`-edges incident to `v` if and only if
`G.incidenceSet v ⊆ T.toSimpleGraph.edgeSet`. -/
theorem SpanningTree.incidenceSet_subset_edgeSet_iff {G : SimpleGraph V} (T : G.SpanningTree)
    (v : V) : G.incidenceSet v ⊆ T.toSimpleGraph.edgeSet ↔
      ∀ u : V, G.Adj v u → T.toSimpleGraph.Adj v u := by
  refine ⟨fun h u hadj ↦
    T.toSimpleGraph.mem_edgeSet.mp (h (G.mk'_mem_incidenceSet_left_iff.mpr hadj)), ?_⟩
  rintro h ⟨a, b⟩ hab
  rw [mk'_mem_incidenceSet_iff] at hab
  rw [T.toSimpleGraph.mem_edgeSet]
  rcases hab with ⟨hadj, rfl | rfl⟩
  · exact h b hadj
  · exact (h a hadj.symm).symm

/-- A $v$-spanning tree (`v`-incident spanning tree) of `G : SimpleGraph V`: a spanning tree of `G`
that contains every edge of `G` incident with `v`. -/
@[ext]
structure IncidentSpanningTree (G : SimpleGraph V) (v : V) extends G.SpanningTree where
  /-- Every edge of `G` incident to `v` belongs to the spanning tree. -/
  adj_of_adj {u : V} : G.Adj v u → toSimpleGraph.Adj v u

/-- Coercion from a `v`-incident spanning tree to a bundled `G.SpanningTree`. -/
instance instCoeOutIncidentSpanningTreeSpanningTree {G : SimpleGraph V} {v : V} :
    CoeOut (G.IncidentSpanningTree v) G.SpanningTree := ⟨IncidentSpanningTree.toSpanningTree⟩

/-- Coercion from a `v`-incident spanning tree to its underlying `SimpleGraph V`. -/
instance instCoeOutIncidentSpanningTreeSimpleGraph {G : SimpleGraph V} {v : V} :
    CoeOut (G.IncidentSpanningTree v) (SimpleGraph V) := ⟨fun T ↦ T.toSimpleGraph⟩

namespace IncidentSpanningTree

variable {G : SimpleGraph V} {v : V}

/-- In a `v`-incident spanning tree `T`, adjacency from `v` agrees with adjacency in `G`. -/
theorem adj_iff_of_left (T : G.IncidentSpanningTree v) {u : V} :
    T.toSimpleGraph.Adj v u ↔ G.Adj v u :=
  ⟨fun h ↦ T.le h, T.adj_of_adj⟩

/-- In a `v`-incident spanning tree `T`, adjacency to `v` agrees with adjacency in `G`. -/
theorem adj_iff_of_right (T : G.IncidentSpanningTree v) {u : V} :
    T.toSimpleGraph.Adj u v ↔ G.Adj u v :=
  ⟨fun h ↦ T.le h, fun h ↦ (T.adj_of_adj h.symm).symm⟩

/-- Every edge in `G.incidenceSet v` belongs to `T.toSimpleGraph.edgeSet`. -/
theorem incidenceSet_subset_edgeSet (T : G.IncidentSpanningTree v) :
    G.incidenceSet v ⊆ T.toSimpleGraph.edgeSet :=
  (T.toSpanningTree.incidenceSet_subset_edgeSet_iff v).mpr fun _ ↦ T.adj_of_adj

/-- A `v`-incident spanning tree `T` has the exact same `v`-incidence set as `G`. -/
@[simp]
theorem incidenceSet_eq (T : G.IncidentSpanningTree v) :
    T.toSimpleGraph.incidenceSet v = G.incidenceSet v := by
  ext ⟨a, b⟩
  simp only [mk'_mem_incidenceSet_iff]
  refine ⟨fun ⟨h, hab⟩ ↦ ⟨T.le h, hab⟩, fun ⟨h, hab⟩ ↦ ⟨?_, hab⟩⟩
  rcases hab with rfl | rfl
  · exact T.adj_of_adj h
  · exact (T.adj_of_adj h.symm).symm

end IncidentSpanningTree

/-- Equivalence between `G.IncidentSpanningTree v` and `{H ≤ G // H.IsTree ∧ ...}`. -/
def incidentSpanningTreeEquivSubtype (G : SimpleGraph V) (v : V) :
    G.IncidentSpanningTree v ≃
      {H : SimpleGraph V // H ≤ G ∧ H.IsTree ∧ ∀ u : V, G.Adj v u → H.Adj v u} where
  toFun T := ⟨T.toSimpleGraph, T.le, T.isTree, fun _ ↦ T.adj_of_adj⟩
  invFun H := ⟨⟨H.val, H.property.1, H.property.2.1⟩, H.property.2.2 _⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem incidentSpanningTreeEquivSubtype_apply {G : SimpleGraph V} {v : V}
    (T : G.IncidentSpanningTree v) :
    incidentSpanningTreeEquivSubtype G v T =
      ⟨T.toSimpleGraph, T.le, T.isTree, fun _ ↦ T.adj_of_adj⟩ := rfl

@[simp]
theorem incidentSpanningTreeEquivSubtype_symm_apply {G : SimpleGraph V} {v : V}
    (H : {H : SimpleGraph V // H ≤ G ∧ H.IsTree ∧ ∀ u : V, G.Adj v u → H.Adj v u}) :
    (incidentSpanningTreeEquivSubtype G v).symm H =
        ⟨⟨H.val, H.property.1, H.property.2.1⟩, H.property.2.2 _⟩ := rfl

/-- Incidence-set subtype characterization of `G.IncidentSpanningTree v`. -/
def incidentSpanningTreeEquivIncidenceSet (G : SimpleGraph V) (v : V) :
    G.IncidentSpanningTree v ≃
      {T : G.SpanningTree // G.incidenceSet v ⊆ T.toSimpleGraph.edgeSet} where
  toFun T := ⟨T.toSpanningTree, T.incidenceSet_subset_edgeSet⟩
  invFun T := ⟨T.val, fun h ↦ (T.val.incidenceSet_subset_edgeSet_iff v).mp T.property _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a finite vertex type, `G.IncidentSpanningTree v` is finite. -/
instance instFiniteIncidentSpanningTree [Finite V] (G : SimpleGraph V) (v : V) :
    Finite (G.IncidentSpanningTree v) := by
  have : Finite (SimpleGraph V) :=
    Finite.of_injective (fun H : SimpleGraph V ↦ H.edgeSet) edgeSet_injective
  exact Finite.of_equiv _ (incidentSpanningTreeEquivSubtype G v).symm

/-- Noncomputable `Fintype` instance on `G.IncidentSpanningTree v` for finite `V`. -/
noncomputable instance instFintypeIncidentSpanningTree [Fintype V] (G : SimpleGraph V) (v : V) :
    Fintype (G.IncidentSpanningTree v) :=
  Fintype.ofFinite (G.IncidentSpanningTree v)

end IncidentSpanningTree

/-! ### 2. Unique Path Step $A_T(u, v)$ in a Tree -/

section FirstStep

variable {V : Type*} {T : SimpleGraph V}

/-- First-step vertex $A_T(u, v)$ from `u` toward `v` in a tree `T`: equals `u` when `u = v`, and
otherwise equals the second vertex `getVert 1` of the unique `u`-`v` path in `T`. -/
noncomputable def IsTree.firstStep (hT : T.IsTree) (u v : V) : V :=
  (hT.uniquePath u v).getVert 1

/-- Definitional expansion of `SimpleGraph.IsTree.firstStep`. -/
theorem IsTree.firstStep_def (hT : T.IsTree) (u v : V) :
    hT.firstStep u v = (hT.uniquePath u v).getVert 1 := rfl

@[simp, grind =]
theorem IsTree.firstStep_self (hT : T.IsTree) (u : V) : hT.firstStep u u = u := by
  rw [firstStep_def, hT.uniquePath_self, Walk.getVert_nil]

/-- Any simple `u`-`v` path `p` in `T` computes `hT.firstStep u v` as `p.getVert 1`. -/
theorem IsTree.firstStep_eq_getVert_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v}
    (hp : p.IsPath) : hT.firstStep u v = p.getVert 1 := by
  rw [firstStep_def, hT.uniquePath_eq_of_isPath hp]

/-- For distinct vertices `u ≠ v` in a tree `T`, `u` is adjacent to `hT.firstStep u v`. -/
theorem IsTree.adj_firstStep (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    T.Adj u (hT.firstStep u v) :=
  (hT.uniquePath u v).adj_snd (Walk.not_nil_of_ne huv)

/-- For distinct vertices `u ≠ v` in a tree `T`, `hT.firstStep u v ≠ u`. -/
theorem IsTree.firstStep_ne_left (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    hT.firstStep u v ≠ u :=
  (hT.adj_firstStep huv).ne.symm

@[simp]
theorem IsTree.firstStep_eq_left_iff (hT : T.IsTree) {u v : V} :
    hT.firstStep u v = u ↔ u = v :=
  ⟨fun h ↦ by_contra fun huv ↦ hT.firstStep_ne_left huv h, fun h ↦ h ▸ hT.firstStep_self u⟩

/-- If `u` and `v` are adjacent in a tree `T`, then `hT.firstStep u v = v`. -/
theorem IsTree.firstStep_eq_of_adj (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    hT.firstStep u v = v := by
  simpa using hT.firstStep_eq_getVert_of_isPath (Walk.IsPath.of_adj hadj)

/-- Adjacency in a tree `T` characterized via `hT.firstStep`. -/
theorem IsTree.adj_iff_ne_and_firstStep_eq (hT : T.IsTree) {u v : V} :
    T.Adj u v ↔ u ≠ v ∧ hT.firstStep u v = v :=
  ⟨fun hadj ↦ ⟨hadj.ne, hT.firstStep_eq_of_adj hadj⟩, fun ⟨huv, heq⟩ ↦ heq ▸ hT.adj_firstStep huv⟩

/-- Head decomposition of `hT.uniquePath u v` for `u ≠ v`. -/
theorem IsTree.uniquePath_cons_firstStep (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    Walk.cons (hT.adj_firstStep huv) (hT.uniquePath (hT.firstStep u v) v) = hT.uniquePath u v := by
  have hnil : ¬ (hT.uniquePath u v).Nil := Walk.not_nil_of_ne huv
  have htail : (hT.uniquePath u v).tail = hT.uniquePath (hT.firstStep u v) v :=
    hT.uniquePath_eq_of_isPath (hT.uniquePath_isPath u v).tail
  exact (congrArg (Walk.cons (hT.adj_firstStep huv)) htail.symm).trans
    (Walk.cons_tail_eq (hT.uniquePath u v) hnil)

/-- Tail decomposition of `hT.uniquePath u v` for `u ≠ v`. -/
theorem IsTree.uniquePath_concat_firstStep (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    (hT.uniquePath u (hT.firstStep v u)).concat (hT.adj_firstStep huv.symm).symm =
      hT.uniquePath u v := by
  have hrev := congrArg Walk.reverse (hT.uniquePath_cons_firstStep huv.symm)
  rwa [Walk.reverse_cons, hT.uniquePath_reverse, hT.uniquePath_reverse] at hrev

/-- Stepping from `u` to `hT.firstStep u v` (`u ≠ v`) decreases tree distance to `v` by `1`. -/
theorem IsTree.dist_firstStep_add_one (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    T.dist (hT.firstStep u v) v + 1 = T.dist u v := by
  rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_length_eq_dist u v,
    ← hT.uniquePath_cons_firstStep huv, Walk.length_cons]

/-- Unique path characterization of `hT.firstStep u v` for `u ≠ v`. -/
theorem IsTree.firstStep_eq_iff (hT : T.IsTree) {u v w : V} (huv : u ≠ v) :
    hT.firstStep u v = w ↔ T.Adj u w ∧ ∃ p : T.Walk w v, p.IsPath ∧ u ∉ p.support := by
  refine ⟨?_, fun ⟨hadj, p, hp, hu⟩ ↦ ?_⟩
  · rintro rfl
    have hcons : (Walk.cons (hT.adj_firstStep huv)
        (hT.uniquePath (hT.firstStep u v) v)).IsPath := by
      rw [hT.uniquePath_cons_firstStep huv]; exact hT.uniquePath_isPath u v
    exact ⟨hT.adj_firstStep huv, hT.uniquePath (hT.firstStep u v) v,
      (Walk.cons_isPath_iff _ _).mp hcons⟩
  · simpa using hT.firstStep_eq_getVert_of_isPath ((Walk.cons_isPath_iff hadj p).mpr ⟨hp, hu⟩)

/-- Unique metric characterization of `hT.firstStep u v` for `u ≠ v`. -/
theorem IsTree.firstStep_eq_iff_dist (hT : T.IsTree) {u v w : V} (huv : u ≠ v) :
    hT.firstStep u v = w ↔ T.Adj u w ∧ T.dist w v + 1 = T.dist u v := by
  refine ⟨fun h ↦ h ▸ ⟨hT.adj_firstStep huv, hT.dist_firstStep_add_one huv⟩, fun ⟨hadj, hdist⟩ ↦ ?_⟩
  rw [hT.firstStep_eq_iff huv]
  refine ⟨hadj, hT.uniquePath w v, hT.uniquePath_isPath w v, fun hu ↦ ?_⟩
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hu
  omega

end FirstStep

/-! ### 3. Cho--Park--Sano Bijection and Enumeration -/

namespace TravelGroupoidOn

section TreeGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Spanning subgraph `T.treeGraph v` of `G` with edge set `{{x, T x v} : x ≠ v}`. -/
def treeGraph (T : G.TravelGroupoidOn) (v : V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y ↦ x ≠ v ∧ T x v = y)

/-- Definitional expansion of `TravelGroupoidOn.treeGraph`. -/
theorem treeGraph_def (T : G.TravelGroupoidOn) (v : V) :
    T.treeGraph v = SimpleGraph.fromRel (fun x y ↦ x ≠ v ∧ T x v = y) := rfl

@[simp, grind =]
theorem treeGraph_adj (T : G.TravelGroupoidOn) (v : V) {x y : V} :
    (T.treeGraph v).Adj x y ↔ (x ≠ v ∧ T x v = y) ∨ (y ≠ v ∧ T y v = x) := by
  rw [treeGraph_def, fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · exact (T.apply_ne_left hx).symm
  · exact T.apply_ne_left hy

/-- For `u ≠ v`, `u` is adjacent to `T u v` in `T.treeGraph v`. -/
theorem adj_treeGraph_apply (T : G.TravelGroupoidOn) {u v : V} (huv : u ≠ v) :
    (T.treeGraph v).Adj u (T u v) :=
  (T.treeGraph_adj v).mpr (Or.inl ⟨huv, rfl⟩)

/-- Every edge of `T.treeGraph v` is an edge of `G`. -/
theorem treeGraph_le (T : G.TravelGroupoidOn) (v : V) : T.treeGraph v ≤ G := by
  intro x y hadj
  rcases (T.treeGraph_adj v).mp hadj with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · exact T.adj_apply hx
  · exact (T.adj_apply hy).symm

/-- Every `G`-edge incident with `v` belongs to `T.treeGraph v`. -/
theorem treeGraph_adj_of_adj (T : G.TravelGroupoidOn) {v u : V} (hadj : G.Adj v u) :
    (T.treeGraph v).Adj v u :=
  (T.treeGraph_adj v).mpr (Or.inr ⟨hadj.ne.symm, (T.adj_iff hadj.ne.symm).mp hadj.symm⟩)

/-- Bijection `{u : V // u ≠ v} ≃ (T.treeGraph v).edgeSet` sending `u` to `s(u, T u v)`. -/
noncomputable def treeGraphEdgeEquiv (T : G.TravelGroupoidOn) (v : V) :
    {u : V // u ≠ v} ≃ (T.treeGraph v).edgeSet := by
  refine Equiv.ofBijective
    (fun u ↦ ⟨s(u.val, T u.val v), (T.treeGraph v).mem_edgeSet.mpr
        (T.adj_treeGraph_apply u.property)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨h, _⟩ | ⟨rfl, h2⟩
    · exact h
    · exact (hu₂ (T.eq_of_op_op_right h2)).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases ((T.treeGraph v).mem_edgeSet.trans (T.treeGraph_adj v)).mp he with
        ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · exact ⟨⟨x, hx⟩, rfl⟩
      · exact ⟨⟨y, hy⟩, Subtype.ext Sym2.eq_swap⟩

private lemma reachable_treeGraph_iter (T : G.TravelGroupoidOn) (v u : V) :
    ∀ k : ℕ, (T.treeGraph v).Reachable u (T.iter u v k)
  | 0 => Reachable.rfl
  | k + 1 => by
    rw [T.iter_succ]
    by_cases h : T.iter u v k = v
    · have hr := reachable_treeGraph_iter T v u k; rw [h] at hr; simpa [h] using hr
    · exact (reachable_treeGraph_iter T v u k).trans (T.adj_treeGraph_apply h).reachable

/-- For finite `V` and non-confusing `T`, `T.treeGraph v` is connected. -/
theorem connected_treeGraph [Finite V] (T : G.TravelGroupoidOn) (hnc : T.IsNonConfusing) (v : V) :
    (T.treeGraph v).Connected := by
  have : Nonempty V := ⟨v⟩
  have hreach : ∀ u : V, (T.treeGraph v).Reachable u v := fun u ↦ by
    obtain rfl | huv := eq_or_ne u v
    · exact Reachable.rfl
    · obtain ⟨k, _, hk⟩ := (T.isNonConfusing_iff_forall_exists_iter_eq.mp hnc) u v huv
      have hr := reachable_treeGraph_iter T v u k; rwa [hk] at hr
  exact Connected.mk fun x y ↦ (hreach x).trans (hreach y).symm

private lemma natCard_treeGraph_edgeSet_add_one [Finite V] (T : G.TravelGroupoidOn) (v : V) :
    Nat.card (T.treeGraph v).edgeSet + 1 = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_congr (T.treeGraphEdgeEquiv v).symm, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)]

/-- For finite `V` and non-confusing `T`, `T.treeGraph v` is a tree. -/
theorem isTree_treeGraph [Finite V] (T : G.TravelGroupoidOn) (hnc : T.IsNonConfusing) (v : V) :
    (T.treeGraph v).IsTree :=
  isTree_iff_connected_and_card.mpr
    ⟨T.connected_treeGraph hnc v, natCard_treeGraph_edgeSet_add_one T v⟩

/-- In `T.treeGraph v` for finite non-confusing `T`, `firstStep u v` recovers `T u v`. -/
theorem firstStep_treeGraph [Finite V] (T : G.TravelGroupoidOn) (hnc : T.IsNonConfusing)
    (u v : V) : (T.isTree_treeGraph hnc v).firstStep u v = T u v := by
  let hT := T.isTree_treeGraph hnc v
  suffices ∀ (d : ℕ) (x : V), (T.treeGraph v).dist x v = d → hT.firstStep x v = T x v from
    this _ u rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x hd
    obtain rfl | hxv := eq_or_ne x v
    · simp
    · obtain ⟨w, hw⟩ : ∃ w, hT.firstStep x v = w := ⟨_, rfl⟩
      have hadj : (T.treeGraph v).Adj x w := hw ▸ hT.adj_firstStep hxv
      have hdw : (T.treeGraph v).dist w v + 1 = d := hw ▸ hd ▸ hT.dist_firstStep_add_one hxv
      rcases (T.treeGraph_adj v).mp hadj with ⟨_, hTx⟩ | ⟨hwv, hTw⟩
      · exact hw.trans hTx.symm
      · have hfw : hT.firstStep w v = x := by
          rw [ih ((T.treeGraph v).dist w v) (by omega) w rfl, hTw]
        have hdx := hfw ▸ hT.dist_firstStep_add_one hwv; omega

/-- Bundled `v`-incident spanning tree of `G` induced by a finite non-confusing `T`. -/
def incidentSpanningTree [Finite V] (T : G.TravelGroupoidOn) (hnc : T.IsNonConfusing) (v : V) :
    G.IncidentSpanningTree v :=
  ⟨⟨T.treeGraph v, T.treeGraph_le v, T.isTree_treeGraph hnc v⟩, T.treeGraph_adj_of_adj⟩

@[simp]
theorem toSimpleGraph_incidentSpanningTree [Finite V] (T : G.TravelGroupoidOn)
    (hnc : T.IsNonConfusing) (v : V) :
    (T.incidentSpanningTree hnc v).toSimpleGraph = T.treeGraph v := rfl

end TreeGraph

section OfIncidentSpanningTrees

variable {V : Type*} {G : SimpleGraph V}

/-- Inverse Cho--Park--Sano construction: any family `S : ∀ v : V, G.IncidentSpanningTree v`
determines a travel groupoid on `G` with `(ofIncidentSpanningTrees S) u v = (S v).isTree.firstStep
u v` (without finiteness hypotheses). -/
noncomputable def ofIncidentSpanningTrees (S : ∀ v : V, G.IncidentSpanningTree v) :
    G.TravelGroupoidOn where
  op u v := (S v).isTree.firstStep u v
  op_op_self u v := by
    obtain rfl | huv := eq_or_ne u v
    · simp
    · exact (S u).isTree.firstStep_eq_of_adj
        ((S u).adj_of_adj ((S v).le ((S v).isTree.adj_firstStep huv))).symm
  eq_of_op_op_right {u v} h := by
    by_contra huv
    have hd1 := (S v).isTree.dist_firstStep_add_one huv
    by_cases hwv : (S v).isTree.firstStep u v = v
    · rw [hwv, IsTree.firstStep_self] at h; exact huv h.symm
    · have hd2 := (S v).isTree.dist_firstStep_add_one hwv
      rw [h] at hd2; omega
  adj_iff {u v} huv := by
    rw [← (S v).adj_iff_of_right, (S v).isTree.adj_iff_ne_and_firstStep_eq]
    exact and_iff_right huv

@[simp, grind =]
theorem ofIncidentSpanningTrees_apply (S : ∀ v : V, G.IncidentSpanningTree v) (u v : V) :
    ofIncidentSpanningTrees S u v = (S v).isTree.firstStep u v := rfl

private lemma iter_ofIncidentSpanningTrees_dist (S : ∀ v : V, G.IncidentSpanningTree v) (v : V) :
    ∀ (d : ℕ) (u : V), (S v).toSimpleGraph.dist u v = d →
      (ofIncidentSpanningTrees S).iter u v d = v
  | 0, u, hd => by obtain rfl : u = v := (S v).isTree.connected.dist_eq_zero_iff.mp hd; rfl
  | d + 1, u, hd => by
    have huv : u ≠ v := by rintro rfl; simp at hd
    have hstep : (ofIncidentSpanningTrees S).iter u v (d + 1) =
        (ofIncidentSpanningTrees S).iter (ofIncidentSpanningTrees S u v) v d := by
      rw [Nat.add_comm d 1, iter_def, @travelIter_add V (ofIncidentSpanningTrees S).toMul u v 1 d]
      rfl
    rw [hstep]
    apply iter_ofIncidentSpanningTrees_dist S v d
    have hdist := (S v).isTree.dist_firstStep_add_one huv
    rw [ofIncidentSpanningTrees_apply]; omega

/-- For any family `S : ∀ v : V, G.IncidentSpanningTree v`, `ofIncidentSpanningTrees S` is
non-confusing (without finiteness hypotheses). -/
theorem isNonConfusing_ofIncidentSpanningTrees (S : ∀ v : V, G.IncidentSpanningTree v) :
    (ofIncidentSpanningTrees S).IsNonConfusing := by
  rw [(ofIncidentSpanningTrees S).isNonConfusing_def]
  refine @isNonConfusingTravelGroupoid_of_forall_exists_travelIter_eq V
    (ofIncidentSpanningTrees S).toMul (ofIncidentSpanningTrees S).toMul_isTravelGroupoid
    fun u v huv ↦ ⟨(S v).toSimpleGraph.dist u v,
      (S v).isTree.connected.pos_dist_of_ne huv, iter_ofIncidentSpanningTrees_dist S v _ u rfl⟩

/-- Recovering `S v` as `(ofIncidentSpanningTrees S).treeGraph v` (for arbitrary `V`). -/
@[simp]
theorem treeGraph_ofIncidentSpanningTrees (S : ∀ v : V, G.IncidentSpanningTree v) (v : V) :
    (ofIncidentSpanningTrees S).treeGraph v = (S v).toSimpleGraph := by
  let hS := (S v).isTree
  ext x y
  rw [(ofIncidentSpanningTrees S).treeGraph_adj v]
  simp only [ofIncidentSpanningTrees_apply]
  refine ⟨?_, fun hadj ↦ ?_⟩
  · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact hS.adj_firstStep hx
    · exact (hS.adj_firstStep hy).symm
  · rcases hS.dist_eq_dist_add_one_of_adj v hadj with hdx | hdy
    · rw [dist_comm (u := v) (v := x), dist_comm (u := v) (v := y)] at hdx
      have hx : x ≠ v := by rintro rfl; simp at hdx
      exact Or.inl ⟨hx, (hS.firstStep_eq_iff_dist hx).mpr ⟨hadj, hdx.symm⟩⟩
    · rw [dist_comm (u := v) (v := y), dist_comm (u := v) (v := x)] at hdy
      have hy : y ≠ v := by rintro rfl; simp at hdy
      exact Or.inr ⟨hy, (hS.firstStep_eq_iff_dist hy).mpr ⟨hadj.symm, hdy.symm⟩⟩

end OfIncidentSpanningTrees

end TravelGroupoidOn

/-- **Cho--Park--Sano Bijection**: on any finite vertex type `V`, bundled non-confusing travel
groupoids on `G : SimpleGraph V` are in canonical bijection with families of vertex-incident
spanning trees `∀ v : V, G.IncidentSpanningTree v`. -/
noncomputable def nonConfusingTravelGroupoidOnEquiv {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.NonConfusingTravelGroupoidOn ≃ (∀ v : V, G.IncidentSpanningTree v) where
  toFun T v := T.val.incidentSpanningTree T.property v
  invFun S := ⟨TravelGroupoidOn.ofIncidentSpanningTrees S,
    TravelGroupoidOn.isNonConfusing_ofIncidentSpanningTrees S⟩
  left_inv T := Subtype.ext
      (TravelGroupoidOn.ext_apply fun u v ↦ T.val.firstStep_treeGraph T.property u v)
  right_inv S := funext fun v ↦ IncidentSpanningTree.ext
    (TravelGroupoidOn.treeGraph_ofIncidentSpanningTrees S v)

@[simp]
theorem nonConfusingTravelGroupoidOnEquiv_apply {V : Type*} [Finite V] {G : SimpleGraph V}
    (T : G.NonConfusingTravelGroupoidOn) (v : V) :
    nonConfusingTravelGroupoidOnEquiv G T v = T.val.incidentSpanningTree T.property v := rfl

@[simp]
theorem nonConfusingTravelGroupoidOnEquiv_symm_apply {V : Type*} [Finite V] {G : SimpleGraph V}
    (S : ∀ v : V, G.IncidentSpanningTree v) :
    ((nonConfusingTravelGroupoidOnEquiv G).symm S).val =
      TravelGroupoidOn.ofIncidentSpanningTrees S := rfl

/-- **Enumeration of Non-Confusing Travel Groupoids** (Cho--Park--Sano): on a finite graph `G`,
`Fintype.card G.NonConfusingTravelGroupoidOn = ∏ v : V, Fintype.card (G.IncidentSpanningTree v)`. -/
theorem card_nonConfusingTravelGroupoidOn {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card G.NonConfusingTravelGroupoidOn =
      ∏ v : V, Fintype.card (G.IncidentSpanningTree v) := by
  classical
  rw [Fintype.card_congr (nonConfusingTravelGroupoidOnEquiv G), Fintype.card_pi]

/-! ### 4. Matsumoto--Mizusawa Bijection for Simple Non-Confusing Travel Groupoids -/

section MatsumotoMizusawa

/-- Pairwise path-compatibility ($\mathfrak{S}_G$) of `S : ∀ v : V, G.IncidentSpanningTree v`:
for every `u, v : V`, `(S u).toSimpleGraph ⊓ (S v).toSimpleGraph` contains a `u`-`v` path. -/
def IsSimpleIncidentTreeSystem {V : Type*} {G : SimpleGraph V}
    (S : ∀ v : V, G.IncidentSpanningTree v) : Prop :=
  ∀ u v : V, ∃ p : ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).Walk u v, p.IsPath

/-- Definitional expansion of `SimpleGraph.IsSimpleIncidentTreeSystem`. -/
theorem isSimpleIncidentTreeSystem_def {V : Type*} {G : SimpleGraph V}
    (S : ∀ v : V, G.IncidentSpanningTree v) :
    IsSimpleIncidentTreeSystem S =
      ∀ u v : V, ∃ p : ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).Walk u v, p.IsPath := rfl

@[simp, grind =]
theorem isSimpleIncidentTreeSystem_iff {V : Type*} {G : SimpleGraph V}
    {S : ∀ v : V, G.IncidentSpanningTree v} :
    IsSimpleIncidentTreeSystem S ↔
      ∀ u v : V, ∃ p : ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).Walk u v, p.IsPath := Iff.rfl

/-- Reachability reformulation of `IsSimpleIncidentTreeSystem`. -/
theorem isSimpleIncidentTreeSystem_iff_reachable {V : Type*} {G : SimpleGraph V}
    {S : ∀ v : V, G.IncidentSpanningTree v} :
    IsSimpleIncidentTreeSystem S ↔
      ∀ u v : V, ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).Reachable u v :=
  ⟨fun h u v ↦ let ⟨p, _⟩ := h u v; p.reachable, fun h u v ↦ (h u v).exists_isPath⟩

/-- Subtype $\mathfrak{S}_G$ of pairwise path-compatible incident spanning-tree systems on `G`. -/
abbrev SimpleIncidentTreeSystem {V : Type*} (G : SimpleGraph V) : Type _ :=
  { S : ∀ v : V, G.IncidentSpanningTree v // IsSimpleIncidentTreeSystem S }

/-- Over a finite vertex type, `G.SimpleIncidentTreeSystem` is finite. -/
instance instFiniteSimpleIncidentTreeSystem {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.SimpleIncidentTreeSystem := Subtype.finite

/-- Noncomputable `Fintype` instance on `G.SimpleIncidentTreeSystem` for finite `V`. -/
noncomputable instance instFintypeSimpleIncidentTreeSystem {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype G.SimpleIncidentTreeSystem :=
  Fintype.ofFinite G.SimpleIncidentTreeSystem

section Helpers

variable {V : Type*} {G : SimpleGraph V} {S : ∀ v : V, G.IncidentSpanningTree v}

private def PathCompat (S : ∀ v : V, G.IncidentSpanningTree v) (u v : V) : Prop :=
  ∃ p : ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).Walk u v, p.IsPath

private lemma pathCompat_symm {u v : V} (h : PathCompat S u v) : PathCompat S v u := by
  obtain ⟨p, hp⟩ := h
  have hle : (S u).toSimpleGraph ⊓ (S v).toSimpleGraph ≤
      (S v).toSimpleGraph ⊓ (S u).toSimpleGraph := le_inf inf_le_right inf_le_left
  exact ⟨p.reverse.mapLe hle, hp.reverse.mapLe hle⟩

private lemma support_uniquePath_eq_of_pathCompat {u v : V} (h : PathCompat S u v) :
    ((S u).isTree.uniquePath u v).support = ((S v).isTree.uniquePath u v).support := by
  obtain ⟨p, hp⟩ := h
  rw [← (S u).isTree.uniquePath_eq_of_isPath (hp.mapLe inf_le_left),
    ← (S v).isTree.uniquePath_eq_of_isPath (hp.mapLe inf_le_right)]; simp

private lemma edges_uniquePath_eq_of_pathCompat {u v : V} (h : PathCompat S u v) :
    ((S u).isTree.uniquePath u v).edges = ((S v).isTree.uniquePath u v).edges := by
  obtain ⟨p, hp⟩ := h
  rw [← (S u).isTree.uniquePath_eq_of_isPath (hp.mapLe inf_le_left),
    ← (S v).isTree.uniquePath_eq_of_isPath (hp.mapLe inf_le_right)]; simp

private lemma dist_eq_of_pathCompat {u v : V} (h : PathCompat S u v) :
    (S u).toSimpleGraph.dist u v = (S v).toSimpleGraph.dist u v := by
  have hlen := congrArg List.length (support_uniquePath_eq_of_pathCompat h)
  simp only [Walk.length_support, IsTree.uniquePath_length_eq_dist] at hlen; omega

private lemma getVert_one_eq_of_support_eq {H₁ H₂ : SimpleGraph V} {a b : V}
    {q₁ : H₁.Walk a b} {q₂ : H₂.Walk a b} (h : q₁.support = q₂.support) :
    q₁.getVert 1 = q₂.getVert 1 := by
  cases q₁ with
  | nil => cases q₂ <;> simp_all
  | cons _ r₁ =>
    cases q₂ with
    | nil => simp at h
    | cons _ r₂ =>
      simp only [Walk.support_cons, List.cons.injEq] at h; cases r₁ <;> cases r₂ <;> simp_all

private lemma getVert_one_concat_of_ne {H : SimpleGraph V} {a b c : V} (hab : a ≠ b)
    (r : H.Walk a b) (hadj : H.Adj b c) : (r.concat hadj).getVert 1 = r.getVert 1 := by
  cases r with | nil => exact (hab rfl).elim | cons _ _ => simp [Walk.concat]

private lemma pathCompat_iff_edges_uniquePath_subset {u v : V} :
    PathCompat S u v ↔
      ∀ e ∈ ((S v).isTree.uniquePath u v).edges, e ∈ (S u).toSimpleGraph.edgeSet := by
  refine ⟨fun h e he ↦ ?_, fun h ↦ ?_⟩
  · rw [← edges_uniquePath_eq_of_pathCompat h] at he
    exact ((S u).isTree.uniquePath u v).edges_subset_edgeSet he
  · let p := (S v).isTree.uniquePath u v
    have hp_inf : ∀ e ∈ p.edges, e ∈ ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).edgeSet :=
      fun e he ↦ by rw [edgeSet_inf]; exact ⟨h e he, p.edges_subset_edgeSet he⟩
    refine ⟨p.transfer ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph) hp_inf, ?_⟩
    rw [Walk.isPath_def, Walk.support_transfer, ← Walk.isPath_def]
    exact (S v).isTree.uniquePath_isPath u v

private lemma isSimple_ofIncidentSpanningTrees_of_isSimpleSystem
    (hS : IsSimpleIncidentTreeSystem S) :
    (TravelGroupoidOn.ofIncidentSpanningTrees S).IsSimple := by
  rw [(TravelGroupoidOn.ofIncidentSpanningTrees S).isSimple_iff]
  simp only [TravelGroupoidOn.ofIncidentSpanningTrees_apply]
  intro u v hvu
  have hvu_ne : v ≠ u := fun h ↦ hvu (h ▸ (S u).isTree.firstStep_self u)
  have hconcat := (S u).isTree.uniquePath_concat_firstStep hvu_ne.symm
  have hget1 := getVert_one_concat_of_ne hvu.symm
    ((S u).isTree.uniquePath u ((S u).isTree.firstStep v u))
    ((S u).isTree.adj_firstStep hvu_ne).symm
  have h1_uv := getVert_one_eq_of_support_eq (support_uniquePath_eq_of_pathCompat (hS u v))
  have h1_uw := getVert_one_eq_of_support_eq
    (support_uniquePath_eq_of_pathCompat (hS u ((S u).isTree.firstStep v u)))
  exact h1_uw.symm.trans (hget1.symm.trans ((congrArg (·.getVert 1) hconcat).trans h1_uv))

private lemma isSimpleSystem_of_isSimple_ofIncidentSpanningTrees
    (hsimp : (TravelGroupoidOn.ofIncidentSpanningTrees S).IsSimple) :
    IsSimpleIncidentTreeSystem S := by
  have hT3 : ∀ x y : V, (S x).isTree.firstStep y x ≠ x →
      (S ((S x).isTree.firstStep y x)).isTree.firstStep x ((S x).isTree.firstStep y x) =
        (S y).isTree.firstStep x y := by
    simpa [TravelGroupoidOn.ofIncidentSpanningTrees_apply] using
      (TravelGroupoidOn.ofIncidentSpanningTrees S).isSimple_iff.mp hsimp
  suffices ∀ (d : ℕ) (u v : V), (S v).toSimpleGraph.dist u v = d → PathCompat S u v from
    fun u v ↦ this _ u v rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u v hd
    rcases d with _ | _ | m
    · exact (S v).isTree.connected.dist_eq_zero_iff.mp hd ▸ ⟨Walk.nil, Walk.IsPath.nil⟩
    · have hadj_v := ((S v).isTree.uniquePath u v).adj_of_length_eq_one
        (((S v).isTree.uniquePath_length_eq_dist u v).trans hd)
      have hadj : ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).Adj u v := by
        simp [hadj_v, (S u).adj_of_adj ((S v).le hadj_v)]
      exact ⟨Walk.cons hadj Walk.nil, Walk.IsPath.of_adj hadj⟩
    · have huv : u ≠ v := by rintro rfl; simp at hd
      obtain ⟨a, ha⟩ : ∃ a, (S v).isTree.firstStep u v = a := ⟨_, rfl⟩
      have hadj_ua_Sv : (S v).toSimpleGraph.Adj u a := ha ▸ (S v).isTree.adj_firstStep huv
      have hPv_cons : Walk.cons hadj_ua_Sv ((S v).isTree.uniquePath a v) =
          (S v).isTree.uniquePath u v := by
        subst ha; exact (S v).isTree.uniquePath_cons_firstStep huv
      have hda : (S v).toSimpleGraph.dist a v = m + 1 := by
        have h := (S v).isTree.dist_firstStep_add_one huv; rw [ha] at h; omega
      have hav : a ≠ v := by rintro rfl; simp at hda
      have hC_av : PathCompat S a v := ih (m + 1) (by omega) a v hda
      have hu_not_Pa : u ∉ ((S a).isTree.uniquePath a v).support := by
        rw [support_uniquePath_eq_of_pathCompat hC_av]
        exact ((Walk.cons_isPath_iff _ _).mp (hPv_cons.symm ▸ (S v).isTree.uniquePath_isPath u v)).2
      obtain ⟨b, hb⟩ : ∃ b, (S a).isTree.firstStep v a = b := ⟨_, rfl⟩
      have hbv_Sa : (S a).toSimpleGraph.Adj b v := hb ▸ ((S a).isTree.adj_firstStep hav.symm).symm
      have hPa_concat : ((S a).isTree.uniquePath a b).concat hbv_Sa =
          (S a).isTree.uniquePath a v := by
        subst hb; exact (S a).isTree.uniquePath_concat_firstStep hav
      have hbu : b ≠ u := fun hEq ↦ hu_not_Pa
        (hEq ▸ hPa_concat ▸ Walk.support_subset_support_concat _ _ (Walk.end_mem_support _))
      have hd_ba : (S a).toSimpleGraph.dist b a = m := by
        rw [dist_comm (u := b) (v := a)]
        have hlen := congrArg Walk.length hPa_concat
        simp only [Walk.concat_eq_append, Walk.length_append, Walk.length_cons, Walk.length_nil,
          Nat.zero_add, (S a).isTree.uniquePath_length_eq_dist,
          dist_eq_of_pathCompat hC_av, hda] at hlen; omega
      have hb_eq : (S u).isTree.firstStep v u = b := by
        have h := hT3 v u (ha ▸ hav); rw [ha, hb] at h; exact h.symm
      have hbv_Su : (S u).toSimpleGraph.Adj b v := by
        have h := (S u).isTree.adj_firstStep huv.symm; rwa [hb_eq, adj_comm] at h
      have ha_eq : (S b).isTree.firstStep u b = a := by
        have h := hT3 u v (hb_eq ▸ hbu); rwa [hb_eq, ha] at h
      have hadj_ua_Sb : (S b).toSimpleGraph.Adj u a := ha_eq ▸ (S b).isTree.adj_firstStep hbu.symm
      have hC_ab : PathCompat S a b := pathCompat_symm (ih m (by omega) b a hd_ba)
      have hu_not_Rab : u ∉ ((S b).isTree.uniquePath a b).support := by
        rw [← support_uniquePath_eq_of_pathCompat hC_ab]
        exact fun hm ↦ hu_not_Pa (hPa_concat ▸ Walk.support_subset_support_concat _ _ hm)
      have hQb_eq : Walk.cons hadj_ua_Sb ((S b).isTree.uniquePath a b) =
          (S b).isTree.uniquePath u b :=
        (S b).isTree.uniquePath_eq_of_isPath
          ((Walk.cons_isPath_iff hadj_ua_Sb _).mpr ⟨(S b).isTree.uniquePath_isPath a b, hu_not_Rab⟩)
      have hd_ub : (S b).toSimpleGraph.dist u b = m + 1 := by
        rw [← (S b).isTree.uniquePath_length_eq_dist, ← hQb_eq, Walk.length_cons,
          (S b).isTree.uniquePath_length_eq_dist, ← dist_eq_of_pathCompat hC_ab,
          dist_comm (u := a) (v := b), hd_ba]
      have hedges_ub := pathCompat_iff_edges_uniquePath_subset.mp (ih (m + 1) (by omega) u b hd_ub)
      rw [← hQb_eq, Walk.edges_cons] at hedges_ub
      rw [pathCompat_iff_edges_uniquePath_subset, ← hPv_cons, Walk.edges_cons,
        ← edges_uniquePath_eq_of_pathCompat hC_av, ← hPa_concat, Walk.edges_concat]
      intro e he
      simp only [List.mem_cons, List.concat_eq_append, List.mem_append, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | he_ab | rfl
      · exact hedges_ub _ (List.mem_cons_self ..)
      · rw [edges_uniquePath_eq_of_pathCompat hC_ab] at he_ab
        exact hedges_ub _ (List.mem_cons_of_mem _ he_ab)
      · exact (S u).toSimpleGraph.mem_edgeSet.mpr hbv_Su

end Helpers

/-- For any family `S : ∀ v : V, G.IncidentSpanningTree v` (without finiteness hypotheses),
`TravelGroupoidOn.ofIncidentSpanningTrees S` is simple if and only if `IsSimpleIncidentTreeSystem
S`. -/
theorem TravelGroupoidOn.isSimple_ofIncidentSpanningTrees_iff {V : Type*} {G : SimpleGraph V}
    (S : ∀ v : V, G.IncidentSpanningTree v) :
    (TravelGroupoidOn.ofIncidentSpanningTrees S).IsSimple ↔ IsSimpleIncidentTreeSystem S :=
  ⟨isSimpleSystem_of_isSimple_ofIncidentSpanningTrees,
    isSimple_ofIncidentSpanningTrees_of_isSimpleSystem⟩

/-- **Matsumoto--Mizusawa Characterization**: under `nonConfusingTravelGroupoidOnEquiv G` on a
finite graph `G`, `T.1.IsSimple` holds if and only if `IsSimpleIncidentTreeSystem
(nonConfusingTravelGroupoidOnEquiv G T)`. -/
theorem isSimple_iff_isSimpleIncidentTreeSystem {V : Type*} [Finite V] {G : SimpleGraph V}
    (T : G.NonConfusingTravelGroupoidOn) :
    T.val.IsSimple ↔ IsSimpleIncidentTreeSystem (nonConfusingTravelGroupoidOnEquiv G T) := by
  have heq : TravelGroupoidOn.ofIncidentSpanningTrees
      (nonConfusingTravelGroupoidOnEquiv G T) = T.val :=
    congrArg Subtype.val ((nonConfusingTravelGroupoidOnEquiv G).symm_apply_apply T)
  rw [← TravelGroupoidOn.isSimple_ofIncidentSpanningTrees_iff, heq]

/-- The incident spanning-tree family associated to `T` forms a simple tree system if and only if
`T` is simple. -/
theorem isSimpleIncidentTreeSystem_nonConfusingTravelGroupoidOnEquiv_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (T : G.NonConfusingTravelGroupoidOn) :
    IsSimpleIncidentTreeSystem (nonConfusingTravelGroupoidOnEquiv G T) ↔ T.val.IsSimple :=
  (isSimple_iff_isSimpleIncidentTreeSystem T).symm

/-- **Matsumoto--Mizusawa Bijection**: on any finite vertex type `V`, simple non-confusing travel
groupoids on `G : SimpleGraph V` are in canonical bijection with `G.SimpleIncidentTreeSystem`. -/
noncomputable def simpleNonConfusingTravelGroupoidOnEquiv {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.SimpleNonConfusingTravelGroupoidOn ≃ G.SimpleIncidentTreeSystem where
  toFun T := ⟨nonConfusingTravelGroupoidOnEquiv G ⟨T.val, T.property.2⟩,
    (isSimple_iff_isSimpleIncidentTreeSystem ⟨T.val, T.property.2⟩).mp T.property.1⟩
  invFun S := ⟨TravelGroupoidOn.ofIncidentSpanningTrees S.val,
    ⟨(TravelGroupoidOn.isSimple_ofIncidentSpanningTrees_iff S.val).mpr S.property,
      TravelGroupoidOn.isNonConfusing_ofIncidentSpanningTrees S.val⟩⟩
  left_inv T := Subtype.ext (TravelGroupoidOn.ext_apply
    fun u v ↦ T.val.firstStep_treeGraph T.property.2 u v)
  right_inv S := Subtype.ext ((nonConfusingTravelGroupoidOnEquiv G).apply_symm_apply S.val)

@[simp]
theorem simpleNonConfusingTravelGroupoidOnEquiv_apply {V : Type*} [Finite V]
    {G : SimpleGraph V} (T : G.SimpleNonConfusingTravelGroupoidOn) :
    (simpleNonConfusingTravelGroupoidOnEquiv G T).val =
      nonConfusingTravelGroupoidOnEquiv G ⟨T.val, T.property.2⟩ := rfl

@[simp]
theorem simpleNonConfusingTravelGroupoidOnEquiv_symm_apply {V : Type*} [Finite V]
    {G : SimpleGraph V} (S : G.SimpleIncidentTreeSystem) :
    ((simpleNonConfusingTravelGroupoidOnEquiv G).symm S).val =
      TravelGroupoidOn.ofIncidentSpanningTrees S.val := rfl

/-- **Enumeration of Simple Non-Confusing Travel Groupoids**: on a finite graph `G`, the number of
simple non-confusing travel groupoids on `G` equals `Fintype.card G.SimpleIncidentTreeSystem`. -/
theorem card_simpleNonConfusingTravelGroupoidOn {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card G.SimpleNonConfusingTravelGroupoidOn = Fintype.card G.SimpleIncidentTreeSystem :=
  Fintype.card_congr (simpleNonConfusingTravelGroupoidOnEquiv G)

end MatsumotoMizusawa

/-! ### 5. Domain-Authentic Nontrivial Benchmarks (`⊤` on `Fin 3` and `cycleGraph 4`) -/

section Benchmarks

/-- The star graph `starGraph v` packaged as a `v`-incident spanning tree of `⊤ : SimpleGraph V`. -/
def IncidentSpanningTree.top (V : Type*) (v : V) : (⊤ : SimpleGraph V).IncidentSpanningTree v :=
  ⟨⟨starGraph v, le_top, isTree_starGraph v⟩, fun h ↦ starGraph_adj_center_iff.mpr h⟩

@[simp]
theorem IncidentSpanningTree.toSimpleGraph_top (V : Type*) (v : V) :
    (IncidentSpanningTree.top V v).toSimpleGraph = starGraph v := rfl

/-- On the complete graph `⊤ : SimpleGraph V`, `starGraph v` is the unique `v`-incident spanning
tree. -/
instance instUniqueIncidentSpanningTreeTop (V : Type*) (v : V) :
    Unique ((⊤ : SimpleGraph V).IncidentSpanningTree v) where
  default := IncidentSpanningTree.top V v
  uniq T := by
    ext : 1
    have hle : starGraph v ≤ T.toSimpleGraph := starGraph_le_iff.mpr fun _ hne ↦ T.adj_of_adj hne
    exact (isTree_iff_maximal_isAcyclic.mp (isTree_starGraph v)).2.eq_of_ge
      T.isTree.isAcyclic hle

/-- On `⊤ : SimpleGraph (Fin 3)`, every vertex `v` admits a unique `v`-incident spanning tree. -/
theorem card_incidentSpanningTree_top_fin3 (v : Fin 3) :
    Fintype.card ((⊤ : SimpleGraph (Fin 3)).IncidentSpanningTree v) = 1 :=
  Fintype.card_unique

/-- On `⊤ : SimpleGraph (Fin 3)`, there is a unique non-confusing travel groupoid. -/
theorem card_nonConfusingTravelGroupoidOn_top_fin3 :
    Fintype.card (⊤ : SimpleGraph (Fin 3)).NonConfusingTravelGroupoidOn = 1 := by
  rw [card_nonConfusingTravelGroupoidOn]; simp

/-- Simple non-confusing travel groupoid on `cycleGraph 4` (`Fin 4`), routing `(0, 2)` via `1`
and `(1, 3)` via `2`. -/
def cycleFourSimpleTravelGroupoid : (cycleGraph 4).TravelGroupoidOn where
  op u v := if u = v then u else if v = u + 2 then (if u = 0 ∨ u = 2 then 1 else 2) else v
  op_op_self := by decide
  eq_of_op_op_right {u v} := by revert u v; decide
  adj_iff {u v} := by revert u v; decide

/-- `cycleFourSimpleTravelGroupoid` is both simple and non-confusing on `cycleGraph 4`. -/
theorem isSimple_and_isNonConfusing_cycleFourSimpleTravelGroupoid :
    cycleFourSimpleTravelGroupoid.IsSimple ∧ cycleFourSimpleTravelGroupoid.IsNonConfusing := by
  refine ⟨by rw [TravelGroupoidOn.isSimple_iff]; decide, ?_⟩
  rw [TravelGroupoidOn.isNonConfusing_iff_forall_exists_iter_eq]
  refine fun u v huv ↦ ⟨2, by omega, ?_⟩
  change cycleFourSimpleTravelGroupoid (cycleFourSimpleTravelGroupoid u v) v = v
  revert u v huv; decide

/-- Non-simple non-confusing travel groupoid on `cycleGraph 4` (`Fin 4`), routing `(u, u + 2)`
clockwise via `u + 1`. -/
def cycleFourNonSimpleTravelGroupoid : (cycleGraph 4).TravelGroupoidOn where
  op u v := if u = v then u else if v = u + 2 then u + 1 else v
  op_op_self := by decide
  eq_of_op_op_right {u v} := by revert u v; decide
  adj_iff {u v} := by revert u v; decide

/-- `cycleFourNonSimpleTravelGroupoid` is non-confusing on `cycleGraph 4` but not simple, so its
Cho--Park--Sano image violates `IsSimpleIncidentTreeSystem`. -/
theorem isNonConfusing_and_not_isSimple_cycleFourNonSimpleTravelGroupoid :
    cycleFourNonSimpleTravelGroupoid.IsNonConfusing ∧
      ¬ cycleFourNonSimpleTravelGroupoid.IsSimple := by
  refine ⟨?_, by rw [TravelGroupoidOn.isSimple_iff]; decide⟩
  rw [TravelGroupoidOn.isNonConfusing_iff_forall_exists_iter_eq]
  refine fun u v huv ↦ ⟨2, by omega, ?_⟩
  change cycleFourNonSimpleTravelGroupoid (cycleFourNonSimpleTravelGroupoid u v) v = v
  revert u v huv; decide

private lemma cycleFour_adj_del (v a b u : Fin 4) (ha : a ≠ v) (hb : b ≠ v)
    (hu : (cycleGraph 4).Adj v u) : ((cycleGraph 4).deleteEdges {s(a, b)}).Adj v u := by
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  exact ⟨hu, by revert v a b u ha hb hu; decide⟩

private lemma cycleFour_del_ne (v : Fin 4) :
    (cycleGraph 4).deleteEdges {s(v + 1, v + 2)} ≠
      (cycleGraph 4).deleteEdges {s(v + 2, v + 3)} := by
  have hadj : ((cycleGraph 4).deleteEdges {s(v + 2, v + 3)}).Adj (v + 1) (v + 2) := by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨by revert v; decide, by revert v; decide⟩
  intro heq
  rw [← heq, deleteEdges_adj] at hadj
  exact hadj.2 (Set.mem_singleton _)

private lemma cycleFour_edge_eq_of_ne (v x y : Fin 4) (hxy : (cycleGraph 4).Adj x y)
    (hx : x ≠ v) (hy : y ≠ v) : s(x, y) = s(v + 1, v + 2) ∨ s(x, y) = s(v + 2, v + 3) := by
  revert v x y hxy hx hy; decide

private lemma isTree_cycleGraph_four_deleteEdge (u : Fin 4) :
    ((cycleGraph 4).deleteEdges ({s(u, u + 1)} : Set (Sym2 (Fin 4)))).IsTree := by
  classical
  let s : Finset (Sym2 (Fin 4)) := {s(u, u + 1)}
  rw [show ({s(u, u + 1)} : Set (Sym2 (Fin 4))) = (s : Set (Sym2 (Fin 4))) by simp [s],
    isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have h12 : ((cycleGraph 4).deleteEdges (s : Set (Sym2 (Fin 4)))).Adj (u + 1) (u + 2) := by
      simp only [deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton, s]; revert u; decide
    have h23 : ((cycleGraph 4).deleteEdges (s : Set (Sym2 (Fin 4)))).Adj (u + 2) (u + 3) := by
      simp only [deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton, s]; revert u; decide
    have h30 : ((cycleGraph 4).deleteEdges (s : Set (Sym2 (Fin 4)))).Adj (u + 3) u := by
      simp only [deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton, s]; revert u; decide
    have hr : ∀ x : Fin 4,
        ((cycleGraph 4).deleteEdges (s : Set (Sym2 (Fin 4)))).Reachable (u + 1) x := fun x ↦ by
      rcases (by revert u x; decide : x = u + 1 ∨ x = u + 2 ∨ x = u + 3 ∨ x = u) with
        rfl | rfl | rfl | rfl
      · exact Reachable.rfl
      · exact h12.reachable
      · exact h12.reachable.trans h23.reachable
      · exact h12.reachable.trans (h23.reachable.trans h30.reachable)
    exact Connected.mk fun x y ↦ (hr x).symm.trans (hr y)
  · have h4 : (cycleGraph 4).edgeFinset.card = 4 := by decide
    have hmem : s(u, u + 1) ∈ (cycleGraph 4).edgeFinset := by
      rw [mem_edgeFinset, (cycleGraph 4).mem_edgeSet]; revert u; decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
      edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem, h4]
    decide

/-- On `cycleGraph 4`, every vertex `v : Fin 4` has `2` vertex-incident spanning trees. -/
theorem card_incidentSpanningTree_cycleGraph_four (v : Fin 4) :
    Fintype.card ((cycleGraph 4).IncidentSpanningTree v) = 2 := by
  classical
  have he1 : s(v + 1, v + 2) = s(v + 1, (v + 1) + 1) := by revert v; decide
  have he2 : s(v + 2, v + 3) = s(v + 2, (v + 2) + 1) := by revert v; decide
  let T₁ : (cycleGraph 4).IncidentSpanningTree v :=
    ⟨⟨(cycleGraph 4).deleteEdges {s(v + 1, v + 2)}, deleteEdges_le _,
      he1 ▸ isTree_cycleGraph_four_deleteEdge (v + 1)⟩,
      cycleFour_adj_del v (v + 1) (v + 2) _ (by revert v; decide) (by revert v; decide)⟩
  let T₂ : (cycleGraph 4).IncidentSpanningTree v :=
    ⟨⟨(cycleGraph 4).deleteEdges {s(v + 2, v + 3)}, deleteEdges_le _,
      he2 ▸ isTree_cycleGraph_four_deleteEdge (v + 2)⟩,
      cycleFour_adj_del v (v + 2) (v + 3) _ (by revert v; decide) (by revert v; decide)⟩
  have hne : T₁ ≠ T₂ := fun heq ↦ cycleFour_del_ne v (congrArg (·.toSimpleGraph) heq)
  have hsurj : ∀ T : (cycleGraph 4).IncidentSpanningTree v, T = T₁ ∨ T = T₂ := fun T ↦ by
    have hcardT : T.toSimpleGraph.edgeFinset.card = 3 := by
      have hc := T.isTree.card_edgeFinset
      have hv : Fintype.card (Fin 4) = 4 := by decide
      omega
    have hsub : T.toSimpleGraph.edgeFinset ⊆ (cycleGraph 4).edgeFinset := edgeFinset_mono T.le
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
            (by decide : (cycleGraph 4).edgeFinset.card = 4), hcardT] :
        ((cycleGraph 4).edgeFinset \ T.toSimpleGraph.edgeFinset).card = 1)
    have he_mem : e ∈ (cycleGraph 4).edgeFinset \ T.toSimpleGraph.edgeFinset :=
      he_eq ▸ Finset.mem_singleton_self e
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he_mem
    have hT_eq : T.toSimpleGraph = (cycleGraph 4).deleteEdges {e} := by
      rw [show ({e} : Set (Sym2 (Fin 4))) = (({e} : Finset (Sym2 (Fin 4))) : Set _) by simp,
        ← edgeFinset_inj, edgeFinset_deleteEdges, ← he_eq, Finset.sdiff_sdiff_eq_self hsub]
    have he_cases : e = s(v + 1, v + 2) ∨ e = s(v + 2, v + 3) := by
      induction e using Sym2.ind with
      | _ x y =>
        have hCxy : (cycleGraph 4).Adj x y := (cycleGraph 4).mem_edgeSet.mp he_mem.1
        have hnTxy : ¬ T.toSimpleGraph.Adj x y :=
          fun h ↦ he_mem.2 (T.toSimpleGraph.mem_edgeSet.mpr h)
        exact cycleFour_edge_eq_of_ne v x y hCxy
          (by rintro rfl; exact hnTxy (T.adj_of_adj hCxy))
          (by rintro rfl; exact hnTxy (T.adj_of_adj hCxy.symm).symm)
    rcases he_cases with rfl | rfl
    · exact Or.inl (IncidentSpanningTree.ext hT_eq)
    · exact Or.inr (IncidentSpanningTree.ext hT_eq)
  have huniv : (Finset.univ : Finset ((cycleGraph 4).IncidentSpanningTree v)) = {T₁, T₂} := by
    ext T; simp [hsurj T]
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- On `cycleGraph 4`, there are `2^4 = 16` non-confusing travel groupoids. -/
theorem card_nonConfusingTravelGroupoidOn_cycleGraph_four :
    Fintype.card (cycleGraph 4).NonConfusingTravelGroupoidOn = 16 := by
  rw [card_nonConfusingTravelGroupoidOn]; simp [card_incidentSpanningTree_cycleGraph_four]

end Benchmarks

end SimpleGraph
