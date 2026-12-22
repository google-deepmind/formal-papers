module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Claw Trees, Edge Splitting, Leaf Gluing, and Claw-Tree Induction

Finite-tree structure on canonical `SimpleGraph V` with `hT : T.IsTree`, reusing
`PaperLib.Combinatorics.SimpleGraph.RootedTree` and `Mathlib.Combinatorics.SimpleGraph.Star`:
leaves and internal nodes (`SimpleGraph.leaves`, `SimpleGraph.internalNodes`), claw trees and
internal edges (`SimpleGraph.clawGraph`, `SimpleGraph.IsClawTree`, `SimpleGraph.IsInternalEdge`),
leaf attachment and edge splitting (`SimpleGraph.adjoinLeaf`, `SimpleGraph.IsTree.splitSide`,
`SimpleGraph.IsTree.splitTree`), leaf gluing and split-gluing duality (`SimpleGraph.glueTrees`,
`SimpleGraph.glueTreesEdgeEquiv`, `SimpleGraph.IsTree.glueTreesSplitTreeIso`,
`SimpleGraph.IsTree.splitTreeEdgeEquiv`, `SimpleGraph.IsTree.splitTreeInternalNodesEquiv`),
claw-tree induction (`SimpleGraph.IsTree.claw_induction`), and the quartet-tree witness
(`SimpleGraph.quartetTree`).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Leaves, Internal Nodes, and Finite Tree Basics -/

section LeavesAndInternal
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The finset of leaves (vertices of degree `1`) of a finite simple graph `G`. -/
def leaves (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = 1

/-- The finset of internal (non-leaf) vertices of a finite simple graph `G`. -/
def internalNodes (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v ≠ 1

private theorem IsTree.uniquePath_tail_snd_ne (hT : G.IsTree) {a b : V}
    (hp : ¬(hT.uniquePath a b).Nil) : (hT.uniquePath a b).tail.snd ≠ a := fun heq ↦ by
  have hnodup := (hT.uniquePath_isPath a b).support_nodup
  rw [← Walk.cons_tail_eq _ hp, Walk.support_cons, List.nodup_cons] at hnodup
  have hmem : (hT.uniquePath a b).tail.snd ∈ (hT.uniquePath a b).tail.support :=
    (hT.uniquePath a b).tail.getVert_mem_support 1
  rw [heq] at hmem; exact hnodup.1 hmem

variable [Fintype V] [DecidableRel G.Adj]
theorem leaves_def : G.leaves = Finset.univ.filter fun v ↦ G.degree v = 1 := rfl

theorem internalNodes_def : G.internalNodes = Finset.univ.filter fun v ↦ G.degree v ≠ 1 := rfl

@[simp, grind =] theorem mem_leaves_iff {v : V} : v ∈ G.leaves ↔ G.degree v = 1 := by simp [leaves]

@[simp, grind =] theorem mem_internalNodes_iff {v : V} : v ∈ G.internalNodes ↔ G.degree v ≠ 1 := by
  simp [internalNodes]

theorem internalNodes_eq_sdiff [DecidableEq V] : G.internalNodes = Finset.univ \ G.leaves := by
  ext v; simp

theorem mem_leaves_iff_isTerminalVertex {v : V} : v ∈ G.leaves ↔ G.IsTerminalVertex v := by
  rw [mem_leaves_iff, degree_eq_one_iff_existsUnique_adj, isTerminalVertex_def]

theorem card_leaves_add_card_internalNodes :
    G.leaves.card + G.internalNodes.card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_internalNodes_iff.mp h2) (mem_leaves_iff.mp h1)),
    show G.leaves ∪ G.internalNodes = Finset.univ from by ext v; simp [em], Finset.card_univ]

theorem Iso.mem_leaves_iff [Fintype W] [DecidableRel H.Adj] (e : G ≃g H) {v : V} :
    e v ∈ H.leaves ↔ v ∈ G.leaves := by simp [e.degree_eq]

theorem Iso.mem_internalNodes_iff [Fintype W] [DecidableRel H.Adj] (e : G ≃g H) {v : V} :
    e v ∈ H.internalNodes ↔ v ∈ G.internalNodes := by simp [e.degree_eq]

theorem Iso.card_leaves_eq [Fintype W] [DecidableRel H.Adj] (e : G ≃g H) :
    G.leaves.card = H.leaves.card :=
  Finset.card_bij (fun v _ ↦ e v) (fun _ hv ↦ e.mem_leaves_iff.mpr hv)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, e.mem_leaves_iff.mp (by simpa using hw), e.apply_symm_apply w⟩)

theorem Iso.card_internalNodes_eq [Fintype W] [DecidableRel H.Adj] (e : G ≃g H) :
    G.internalNodes.card = H.internalNodes.card := by
  have := card_leaves_add_card_internalNodes (G := G)
  have := card_leaves_add_card_internalNodes (G := H)
  have := Fintype.card_congr e.toEquiv; have := e.card_leaves_eq; omega

/-- Every vertex of a finite tree on at least two vertices has degree at least `1`. -/
theorem IsTree.one_le_degree (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Nat.succ_le_of_lt
    (lt_of_lt_of_le hT.connected.preconnected.minDegree_pos_of_nontrivial (G.minDegree_le_degree v))

theorem IsTree.mem_internalNodes_iff_two_le_degree (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V)
    {v : V} : v ∈ G.internalNodes ↔ 2 ≤ G.degree v := by
  have := hT.one_le_degree hcard v; rw [mem_internalNodes_iff]; omega

/-- Every finite tree on at least two vertices has at least two leaves. -/
theorem IsTree.two_le_card_leaves (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    2 ≤ G.leaves.card := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  refine (Finset.card_pair huv).symm.trans_le (Finset.card_le_card fun w hw ↦ ?_)
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact mem_leaves_iff.mpr hu
  · rw [Finset.mem_singleton.mp hw]; exact mem_leaves_iff.mpr hv

private theorem two_le_degree_of_adj_ne {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y)
    (hxy : x ≠ y) : 2 ≤ G.degree u := by
  classical
  refine (Finset.card_pair hxy).symm.trans_le
    ((Finset.card_le_card fun z hz ↦ ?_).trans_eq (G.card_neighborFinset_eq_degree u))
  rcases Finset.mem_insert.mp hz with hzx | hz
  · rw [hzx]; exact (mem_neighborFinset G u x).mpr hx
  · rw [Finset.mem_singleton.mp hz]; exact (mem_neighborFinset G u y).mpr hy

private theorem IsTree.two_le_degree_of_terminal_adj (hT : G.IsTree) {l u : V}
    (hl : G.IsTerminalVertex l) (hadj : G.Adj l u) (hcard : 3 ≤ Fintype.card V) :
    2 ≤ G.degree u := by
  classical
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({l, u} : Finset V))
    (t := Finset.univ) (by rw [Finset.card_pair hadj.ne, Finset.card_univ]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  set p := hT.uniquePath u w; have hp_ne : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hw.2)
  refine two_le_degree_of_adj_ne hadj.symm (p.adj_snd hp_ne) fun hzl ↦ ?_
  have ht : ¬p.tail.Nil := Walk.not_nil_of_ne (hzl ▸ Ne.symm hw.1); obtain ⟨_, -, hq⟩ := hl
  exact hT.uniquePath_tail_snd_ne hp_ne
    ((hq p.tail.snd (hzl.symm ▸ p.tail.adj_snd ht)).trans (hq u hadj).symm)
end LeavesAndInternal

/-! ### 2. Claw Graphs, Claw Trees, and Internal Edges -/
section ClawTrees
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
/-- The canonical `n`-leaf claw graph (star tree) on `Option (Fin n)` with center `none`. -/
def clawGraph (n : ℕ) : SimpleGraph (Option (Fin n)) := starGraph none

theorem clawGraph_def (n : ℕ) : clawGraph n = starGraph none := rfl

/-- Decidability of adjacency in `clawGraph n`. -/
instance instDecidableRelClawGraphAdj (n : ℕ) : DecidableRel (clawGraph n).Adj :=
  inferInstanceAs (DecidableRel (starGraph (none : Option (Fin n))).Adj)

@[simp, grind =] theorem clawGraph_adj {n : ℕ} {x y : Option (Fin n)} :
    (clawGraph n).Adj x y ↔ x ≠ y ∧ (x = none ∨ y = none) := starGraph_adj

theorem isTree_clawGraph (n : ℕ) : (clawGraph n).IsTree := isTree_starGraph none

@[simp] theorem degree_clawGraph_none (n : ℕ) : (clawGraph n).degree none = n := by
  change (starGraph (none : Option (Fin n))).degree none = n
  rw [degree_starGraph_center, Fintype.card_option, Fintype.card_fin]; omega

@[simp] theorem degree_clawGraph_some (n : ℕ) (i : Fin n) : (clawGraph n).degree (some i) = 1 :=
  degree_starGraph_of_ne_center (Option.some_ne_none i)

theorem isTerminalVertex_clawGraph_some (n : ℕ) (i : Fin n) :
    (clawGraph n).IsTerminalVertex (some i) :=
  mem_leaves_iff_isTerminalVertex.mp (mem_leaves_iff.mpr (degree_clawGraph_some n i))

theorem card_leaves_clawGraph (n : ℕ) : (clawGraph n).leaves.card = if n = 1 then 2 else n := by
  match n with
  | 0 => simp [show (clawGraph 0).leaves = ∅ by ext (_ | i) <;> [simp; exact Fin.elim0 i]]
  | 1 => simp [show (clawGraph 1).leaves = Finset.univ by ext (_ | _) <;> simp]
  | n + 2 => simp [show n + 2 ≠ 1 by omega,
      show (clawGraph (n + 2)).leaves = Finset.univ.image Option.some by ext (_ | _) <;> simp,
      Finset.card_image_of_injective _ (Option.some_injective _)]

theorem card_internalNodes_clawGraph_le_one (n : ℕ) : (clawGraph n).internalNodes.card ≤ 1 := by
  have h1 := card_leaves_add_card_internalNodes (G := clawGraph n)
  rw [card_leaves_clawGraph, Fintype.card_option, Fintype.card_fin] at h1; split_ifs at h1 <;> omega

@[simp] theorem card_edgeFinset_clawGraph (n : ℕ) : (clawGraph n).edgeFinset.card = n := by
  have h := (isTree_clawGraph n).card_edgeFinset
  rw [Fintype.card_option, Fintype.card_fin] at h; omega

/-- A simple graph `T` is a *claw tree* if it is isomorphic to `clawGraph n` for some `n : ℕ`. -/
def IsClawTree (T : SimpleGraph V) : Prop := ∃ n : ℕ, Nonempty (T ≃g clawGraph n)

theorem isClawTree_def : G.IsClawTree ↔ ∃ n : ℕ, Nonempty (G ≃g clawGraph n) := Iff.rfl

theorem isClawTree_clawGraph (n : ℕ) : (clawGraph n).IsClawTree := ⟨n, ⟨Iso.refl⟩⟩

theorem IsClawTree.isTree (h : G.IsClawTree) : G.IsTree :=
  let ⟨n, ⟨e⟩⟩ := h; e.isTree_iff.mpr (isTree_clawGraph n)

theorem Iso.isClawTree_iff (e : G ≃g H) : G.IsClawTree ↔ H.IsClawTree :=
  ⟨fun ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.symm.trans f⟩⟩, fun ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.trans f⟩⟩⟩

theorem isClawTree_iff_exists_eq_starGraph [Finite V] :
    G.IsClawTree ↔ ∃ c : V, G = starGraph c := by
  classical
  refine ⟨fun ⟨n, ⟨e⟩⟩ ↦ ⟨e.symm none, by
    ext x y; rw [starGraph_adj, ← e.map_rel_iff, clawGraph_adj, e.injective.ne_iff]
    exact ⟨fun ⟨hxy, h⟩ ↦ ⟨hxy, h.imp (fun hx ↦ by rw [← hx, e.symm_apply_apply])
        (fun hy ↦ by rw [← hy, e.symm_apply_apply])⟩,
      fun ⟨hxy, h⟩ ↦ ⟨hxy, h.imp (fun hx ↦ by rw [hx, e.apply_symm_apply])
        (fun hy ↦ by rw [hy, e.apply_symm_apply])⟩⟩⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  subst hc; have : Fintype V := Fintype.ofFinite V; let eSub := Fintype.equivFin {v : V // v ≠ c}
  let eVert : V ≃ Option (Fin (Fintype.card {v : V // v ≠ c})) :=
    ⟨fun v ↦ if hv : v = c then none else some (eSub ⟨v, hv⟩),
     fun | none => c | some i => (eSub.symm i).val, fun v ↦ by by_cases hv : v = c <;> simp [hv],
     fun | none => by simp | some i => by simp [(eSub.symm i).property]⟩
  have hn : ∀ z : V, eVert z = none ↔ z = c := fun z ↦ by dsimp [eVert]; split_ifs <;> simp_all
  exact ⟨_, ⟨⟨eVert, fun {x y} ↦ by
    rw [clawGraph_adj, starGraph_adj, eVert.injective.ne_iff, hn, hn]⟩⟩⟩

/-- An *internal edge* of `G` is an edge `G.Adj u v` whose endpoints both have degree `≥ 2`. -/
def IsInternalEdge (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) : Prop :=
  G.Adj u v ∧ 2 ≤ G.degree u ∧ 2 ≤ G.degree v

theorem isInternalEdge_def [Fintype V] [DecidableRel G.Adj] (u v : V) :
    G.IsInternalEdge u v ↔ G.Adj u v ∧ 2 ≤ G.degree u ∧ 2 ≤ G.degree v := Iff.rfl

theorem IsInternalEdge.symm [Fintype V] [DecidableRel G.Adj] {u v : V}
    (h : G.IsInternalEdge u v) : G.IsInternalEdge v u := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem IsTree.isInternalEdge_iff_mem_internalNodes [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) {u v : V} :
    G.IsInternalEdge u v ↔ G.Adj u v ∧ u ∈ G.internalNodes ∧ v ∈ G.internalNodes := by
  refine ⟨fun ⟨hadj, hu, hv⟩ ↦ ⟨hadj, mem_internalNodes_iff.mpr (by omega),
    mem_internalNodes_iff.mpr (by omega)⟩, fun ⟨hadj, hu, hv⟩ ↦ ?_⟩
  have : Nontrivial V := ⟨⟨u, v, hadj.ne⟩⟩
  exact ⟨hadj, (hT.mem_internalNodes_iff_two_le_degree Fintype.one_lt_card).mp hu,
    (hT.mem_internalNodes_iff_two_le_degree Fintype.one_lt_card).mp hv⟩

@[simp] theorem Iso.isInternalEdge_iff [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) {u v : V} :
    H.IsInternalEdge (e u) (e v) ↔ G.IsInternalEdge u v := by
  simp [IsInternalEdge, e.degree_eq, e.map_rel_iff]

/-- A finite tree is a claw tree iff it has at most one internal node. -/
theorem IsTree.isClawTree_iff_card_internalNodes_le_one [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) : G.IsClawTree ↔ G.internalNodes.card ≤ 1 := by
  classical
  refine ⟨fun ⟨n, ⟨e⟩⟩ ↦ e.card_internalNodes_eq ▸ card_internalNodes_clawGraph_le_one n,
    fun hcard_int ↦ isClawTree_iff_exists_eq_starGraph.mpr ?_⟩
  by_cases hV : Fintype.card V ≤ 2
  · obtain ⟨c⟩ := hT.connected.nonempty
    refine ⟨c, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun v hvc ↦ ?_)
      hT.isAcyclic.cliqueFree_three⟩
    let p := hT.uniquePath c v; have hp_ne : ¬p.Nil := Walk.not_nil_of_ne hvc
    have hlen_le : p.length + 1 ≤ Fintype.card V := by
      rw [← Walk.length_support]; exact (hT.uniquePath_isPath c v).support_nodup.length_le_card
    have hlen_eq : p.length = 1 := by have := Walk.not_nil_iff_lt_length.mp hp_ne; omega
    exact (hlen_eq ▸ Walk.getVert_length p) ▸ p.adj_snd hp_ne
  · have h3 : 3 ≤ Fintype.card V := by omega
    have h2 : 2 ≤ Fintype.card V := by omega
    have hint : ∀ {x y : V}, x ∈ G.leaves → G.Adj x y → y ∈ G.internalNodes := fun hx hxy ↦
      (hT.mem_internalNodes_iff_two_le_degree h2).mpr
        (hT.two_le_degree_of_terminal_adj (mem_leaves_iff_isTerminalVertex.mp hx) hxy h3)
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hT.two_le_card_leaves h2))
    obtain ⟨c, hlc, -⟩ := mem_leaves_iff_isTerminalVertex.mp hl
    have huniq : ∀ v ∈ G.internalNodes, v = c := fun v hv ↦
      Finset.card_le_one.mp hcard_int v hv c (hint hl hlc)
    refine ⟨c, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun v hvc ↦ ?_)
      hT.isAcyclic.cliqueFree_three⟩
    have hv_leaf : v ∈ G.leaves := mem_leaves_iff.mpr (by
      by_contra hv1; exact hvc (huniq v (mem_internalNodes_iff.mpr hv1)).symm)
    obtain ⟨z, hvz, -⟩ := mem_leaves_iff_isTerminalVertex.mp hv_leaf
    exact (huniq z (hint hv_leaf hvz) ▸ hvz).symm

/-- A finite tree is a claw tree iff it has no internal edges. -/
theorem IsTree.isClawTree_iff_no_internalEdge [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) : G.IsClawTree ↔ ∀ u v : V, ¬G.IsInternalEdge u v := by
  classical
  refine ⟨fun ⟨n, ⟨e⟩⟩ u v huv ↦ ?_, fun hno ↦ ?_⟩
  · rcases e.isInternalEdge_iff.mpr huv with ⟨hadj, hu, hv⟩
    cases h1 : e u with
    | none => cases h2 : e v with
      | none => exact hadj.ne (h1.trans h2.symm)
      | some _ => rw [h2, degree_clawGraph_some] at hv; omega
    | some _ => rw [h1, degree_clawGraph_some] at hu; omega
  · rw [hT.isClawTree_iff_card_internalNodes_le_one]; by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < G.internalNodes.card)
    have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
    have hdu := (hT.mem_internalNodes_iff_two_le_degree Fintype.one_lt_card).mp hu
    have hdv := (hT.mem_internalNodes_iff_two_le_degree Fintype.one_lt_card).mp hv
    set p := hT.uniquePath u v; have hp_ne : ¬p.Nil := Walk.not_nil_of_ne huv
    refine hno u p.snd ⟨p.adj_snd hp_ne, hdu, ?_⟩
    by_cases hwv : p.snd = v
    · rwa [hwv]
    · exact two_le_degree_of_adj_ne (p.adj_snd hp_ne).symm
        (p.tail.adj_snd (Walk.not_nil_of_ne hwv)) (hT.uniquePath_tail_snd_ne hp_ne).symm
end ClawTrees

/-! ### 3. Leaf Attachment and Splitting a Tree Along an Edge -/

section AttachLeafAndSplit
variable {V : Type*} {T : SimpleGraph V}
/-- Attach a new degree-1 leaf `none` to vertex `u` of `G` on `Option V`. -/
def adjoinLeaf (G : SimpleGraph V) (u : V) : SimpleGraph (Option V) where
  Adj | none, none => False | none, some y => y = u | some x, none => x = u
      | some x, some y => G.Adj x y
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun | none => by simp | some x => G.loopless.irrefl x⟩

theorem adjoinLeaf_def (G : SimpleGraph V) (u : V) (x y : Option V) :
    (G.adjoinLeaf u).Adj x y ↔ match x, y with
      | none, none => False | none, some b => b = u | some a, none => a = u
      | some a, some b => G.Adj a b := Iff.rfl

/-- Decidability of adjacency in `G.adjoinLeaf u`. -/
instance instDecidableRelAttachLeafAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u : V) : DecidableRel (G.adjoinLeaf u).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [adjoinLeaf] <;> infer_instance

theorem attachLeaf_adj_none_none (G : SimpleGraph V) (u : V) :
    ¬(G.adjoinLeaf u).Adj none none := by simp [adjoinLeaf]

@[simp, grind =] theorem attachLeaf_adj_none_some (G : SimpleGraph V) (u y : V) :
    (G.adjoinLeaf u).Adj none (some y) ↔ y = u := Iff.rfl

@[simp, grind =] theorem attachLeaf_adj_some_none (G : SimpleGraph V) (u x : V) :
    (G.adjoinLeaf u).Adj (some x) none ↔ x = u := Iff.rfl

@[simp, grind =] theorem attachLeaf_adj_some_some (G : SimpleGraph V) (u x y : V) :
    (G.adjoinLeaf u).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

theorem isTerminalVertex_attachLeaf_none (G : SimpleGraph V) (u : V) :
    (G.adjoinLeaf u).IsTerminalVertex none :=
  ⟨some u, by simp, fun | none, h => (attachLeaf_adj_none_none G u h).elim
                        | some y, h => by rw [(attachLeaf_adj_none_some G u y).mp h]⟩

/-- Attaching a leaf to any vertex of a tree yields a tree. -/
theorem isTree_attachLeaf (hT : T.IsTree) (u : V) : (T.adjoinLeaf u).IsTree := by
  have hbr_none : (T.adjoinLeaf u).IsBridge s(none, some u) := by
    rw [isBridge_iff]; rintro ⟨p⟩
    have hs := deleteEdges_adj.mp (p.adj_snd (Walk.not_nil_of_ne (Option.some_ne_none u).symm))
    cases h : p.snd with
    | none => exact hs.1.ne h.symm
    | some z => rw [h] at hs; exact hs.2 (by simp [(attachLeaf_adj_none_some T u z).mp hs.1])
  have hreach : ∀ z : Option V, (T.adjoinLeaf u).Reachable (some u) z := fun
    | none => (show (T.adjoinLeaf u).Adj (some u) none by simp).reachable
    | some w => (hT.connected u w).map ⟨Option.some, fun h ↦ h⟩
  refine ⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with _ | x <;> rcases b with _ | y
  · exact (attachLeaf_adj_none_none T u hab).elim
  · rw [(attachLeaf_adj_none_some T u y).mp hab]; exact hbr_none
  · rw [Sym2.eq_swap, (attachLeaf_adj_some_none T u x).mp hab]; exact hbr_none
  · rw [isBridge_iff]; rintro ⟨p⟩
    have hproj : ∀ {c d} (q : ((T.adjoinLeaf u).deleteEdges {s(some x, some y)}).Walk c d),
        (T.deleteEdges {s(x, y)}).Reachable (c.getD u) (d.getD u) := by
      intro c d q; induction q with
      | nil => exact Reachable.rfl
      | @cons c d _ hcd _ ih =>
        refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hcd; cases c <;> cases d
        · exact Reachable.rfl
        · simp [(attachLeaf_adj_none_some T u _).mp hcd.1]
        · simp [(attachLeaf_adj_some_none T u _).mp hcd.1]
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hcd.1, fun h ↦
            hcd.2 (by simpa [Sym2.eq_iff] using h)⟩)
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab) (hproj p)

@[simp] theorem degree_attachLeaf_none (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u : V) : (G.adjoinLeaf u).degree none = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr (isTerminalVertex_attachLeaf_none G u)

/-- The `u`-side vertex set when splitting a tree `T` along `u ~ v` (`hT.sector v u`). -/
def IsTree.splitSide (hT : T.IsTree) (u v : V) : Set V := hT.sector v u

theorem IsTree.splitSide_def (hT : T.IsTree) (u v : V) : hT.splitSide u v = hT.sector v u := rfl

theorem IsTree.self_mem_splitSide (hT : T.IsTree) (u v : V) : u ∈ hT.splitSide u v :=
  hT.self_mem_sector v u

theorem IsTree.notMem_splitSide_of_adj (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    v ∉ hT.splitSide u v := fun hv ↦ hadj.ne (hT.isAncestor_root_iff.mp hv)

theorem IsTree.mem_splitSide_iff_dist_lt (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) {w : V} :
    w ∈ hT.splitSide u v ↔ T.dist w u < T.dist w v := by
  rw [IsTree.splitSide_def, IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq,
    dist_eq_one_iff_adj.mpr hadj.symm, T.dist_comm (u := v), T.dist_comm (u := u)]
  rcases hT.dist_eq_dist_add_one_of_adj w hadj with h1 | h2 <;> omega

theorem IsTree.disjoint_splitSide (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    Disjoint (hT.splitSide u v) (hT.splitSide v u) := by
  rw [Set.disjoint_left]; intro w h1 h2
  rw [hT.mem_splitSide_iff_dist_lt hadj] at h1; rw [hT.mem_splitSide_iff_dist_lt hadj.symm] at h2
  omega

theorem IsTree.compl_splitSide (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (hT.splitSide u v)ᶜ = hT.splitSide v u := by
  ext w; simp only [Set.mem_compl_iff, hT.mem_splitSide_iff_dist_lt hadj,
    hT.mem_splitSide_iff_dist_lt hadj.symm]
  rcases hT.dist_eq_dist_add_one_of_adj w hadj with h1 | h2 <;> omega

theorem IsTree.eq_endpoints_of_adj_of_mem_splitSide (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    {x y : V} (hxy : T.Adj x y) (hx : x ∈ hT.splitSide u v) (hy : y ∈ hT.splitSide v u) :
    x = u ∧ y = v := by
  have hy_not : y ∉ hT.splitSide u v := Set.disjoint_left.mp (hT.disjoint_splitSide hadj).symm hy
  rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hxy with hchild | hpar
  · exact (hy_not (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hx_ne_v : x ≠ v := fun hxv ↦ hT.notMem_splitSide_of_adj hadj (hxv ▸ hx)
    have hxu : x = u := by
      by_contra hxu
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hx_ne_v).mp hx with h | h
      · exact hxu h.symm
      · exact hy_not (hT.isAncestor_treeParent_of_isChild hpar ▸ h)
    subst hxu; exact ⟨rfl, hpar.unique_parent ⟨hadj.symm, hT.isAncestor_root v x⟩⟩

theorem IsTree.mem_splitSide_of_adj_ne (hT : T.IsTree) {u v w : V} (hadj : T.Adj u v)
    (huw : T.Adj u w) (hwv : w ≠ v) : w ∈ hT.splitSide u v := by
  by_contra hnot
  exact hwv (hT.eq_endpoints_of_adj_of_mem_splitSide hadj huw (hT.self_mem_splitSide u v)
    (by rwa [← hT.compl_splitSide hadj])).2

/-- The `u`-side split tree obtained by cutting `T` along `u ~ v` and attaching leaf `none` to `u`.
-/
def IsTree.splitTree (hT : T.IsTree) (u v : V) : SimpleGraph (Option (hT.splitSide u v)) :=
  (T.induce (hT.splitSide u v)).adjoinLeaf ⟨u, hT.self_mem_splitSide u v⟩

theorem IsTree.splitTree_def (hT : T.IsTree) (u v : V) :
    hT.splitTree u v = (T.induce (hT.splitSide u v)).adjoinLeaf ⟨u, hT.self_mem_splitSide u v⟩ :=
  rfl

/-- Decidability of adjacency in `hT.splitTree u v`. -/
instance instDecidableRelSplitTreeAdj (hT : T.IsTree) [DecidableEq V] [DecidableRel T.Adj]
    (u v : V) : DecidableRel (hT.splitTree u v).Adj := inferInstanceAs
  (DecidableRel ((T.induce (hT.splitSide u v)).adjoinLeaf ⟨u, hT.self_mem_splitSide u v⟩).Adj)

@[simp, grind =] theorem IsTree.splitTree_adj_none_some (hT : T.IsTree) (u v : V)
    (x : hT.splitSide u v) : (hT.splitTree u v).Adj none (some x) ↔ x.val = u := by
  simp [IsTree.splitTree, Subtype.ext_iff]

@[simp, grind =] theorem IsTree.splitTree_adj_some_none (hT : T.IsTree) (u v : V)
    (x : hT.splitSide u v) : (hT.splitTree u v).Adj (some x) none ↔ x.val = u := by
  simp [IsTree.splitTree, Subtype.ext_iff]

@[simp, grind =] theorem IsTree.splitTree_adj_some_some (hT : T.IsTree) (u v : V)
    (x y : hT.splitSide u v) : (hT.splitTree u v).Adj (some x) (some y) ↔ T.Adj x.val y.val :=
        Iff.rfl

/-- Splitting a tree along any edge produces a tree on each side. -/
theorem IsTree.isTree_splitTree (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (hT.splitTree u v).IsTree := by
  refine isTree_attachLeaf ⟨(connected_iff _).mpr ⟨?_, ⟨⟨u, hT.self_mem_splitSide u v⟩⟩⟩,
    hT.isAcyclic.induce _⟩ ⟨u, hT.self_mem_splitSide u v⟩
  have hreach : ∀ x : hT.splitSide u v,
      (T.induce (hT.splitSide u v)).Reachable ⟨u, hT.self_mem_splitSide u v⟩ x := fun x ↦
    ⟨(hT.uniquePath u x.val).induce (hT.splitSide u v) fun z hz ↦ by
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support (show z ∈
          (hT.uniquePath v x.val).support
        by rw [← hT.uniquePath_append_of_mem_support x.property]
           exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz))
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
      have h3 : T.dist x.val u < T.dist x.val v := (hT.mem_splitSide_iff_dist_lt hadj).mp x.property
      rw [T.dist_comm (u := x.val), T.dist_comm (u := x.val)] at h3
      rw [hT.mem_splitSide_iff_dist_lt hadj, T.dist_comm (u := z), T.dist_comm (u := z)]; omega⟩
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

theorem IsTree.isTerminalVertex_splitTree_none (hT : T.IsTree) (u v : V) :
    (hT.splitTree u v).IsTerminalVertex none := isTerminalVertex_attachLeaf_none _ _

@[simp] theorem IsTree.degree_splitTree_none (hT : T.IsTree) [DecidableEq V] [DecidableRel T.Adj]
    (u v : V) [Fintype (hT.splitSide u v)] : (hT.splitTree u v).degree none = 1 :=
  degree_attachLeaf_none _ _

/-- Every original vertex on the `u`-side preserves its exact degree in `hT.splitTree u v`. -/
theorem IsTree.degree_splitTree_some (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {u v : V} (hadj : T.Adj u v) [Fintype (hT.splitSide u v)]
    (x : hT.splitSide u v) : (hT.splitTree u v).degree (some x) = T.degree x.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ ↦ match z with | none => v | some y => y.val)
    (fun z hz ↦ ?_) (fun z₁ _ z₂ _ heq ↦ ?_) (fun w hw ↦ ?_)
  · rw [mem_neighborFinset] at hz ⊢; cases z with
    | none => simpa [(hT.splitTree_adj_some_none u v x).mp hz] using hadj | some _ => exact hz
  · rcases z₁ with _ | ⟨a, ha⟩ <;> rcases z₂ with _ | ⟨b, hb⟩
    · rfl
    · have h : v = b := heq; rw [← h] at hb; exact (hT.notMem_splitSide_of_adj hadj hb).elim
    · have h : a = v := heq; rw [h] at ha; exact (hT.notMem_splitSide_of_adj hadj ha).elim
    · exact congrArg Option.some (Subtype.ext heq)
  · rw [mem_neighborFinset] at hw; by_cases hwm : w ∈ hT.splitSide u v
    · exact ⟨some ⟨w, hwm⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩
    · obtain ⟨hxu, hwv⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj hw x.property
        (by rwa [← hT.compl_splitSide hadj])
      exact ⟨none, (mem_neighborFinset _ _ _).mpr ((hT.splitTree_adj_some_none u v x).mpr hxu),
        hwv.symm⟩

theorem IsTree.mem_leaves_splitTree_some_iff (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {u v : V} (hadj : T.Adj u v) [Fintype (hT.splitSide u v)]
    (x : hT.splitSide u v) : some x ∈ (hT.splitTree u v).leaves ↔ x.val ∈ T.leaves := by
  simp [hT.degree_splitTree_some hadj x]

theorem IsTree.mem_internalNodes_splitTree_some_iff (hT : T.IsTree) [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] {u v : V} (hadj : T.Adj u v) [Fintype (hT.splitSide u v)]
    (x : hT.splitSide u v) :
    some x ∈ (hT.splitTree u v).internalNodes ↔ x.val ∈ T.internalNodes := by
  simp [hT.degree_splitTree_some hadj x]

theorem IsTree.two_le_card_splitSide_of_two_le_degree (hT : T.IsTree) [Fintype V]
    [DecidableRel T.Adj] {u v : V} (hadj : T.Adj u v) (hu : 2 ≤ T.degree u)
    [Fintype (hT.splitSide u v)] : 2 ≤ Fintype.card (hT.splitSide u v) := by
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne
    (by rw [T.card_neighborFinset_eq_degree u]; omega : 1 < (T.neighborFinset u).card) v
  rw [mem_neighborFinset] at hw
  have : Nontrivial (hT.splitSide u v) := ⟨⟨⟨u, hT.self_mem_splitSide u v⟩,
    ⟨w, hT.mem_splitSide_of_adj_ne hadj hw hwv⟩, fun h ↦ hw.ne (congrArg Subtype.val h)⟩⟩
  exact Fintype.one_lt_card

theorem IsTree.card_option_splitSide_lt (hT : T.IsTree) [Fintype V] [DecidableRel T.Adj]
    {u v : V} (hadj : T.Adj u v) (hv : 2 ≤ T.degree v) [Fintype (hT.splitSide u v)] :
    Fintype.card (Option (hT.splitSide u v)) < Fintype.card V := by
  classical
  have h1 : Fintype.card (hT.splitSide u v) = Fintype.card {w : V // w ∈ hT.splitSide u v} :=
    Fintype.card_congr (Equiv.refl _)
  have h2 : Fintype.card (hT.splitSide v u) = Fintype.card {w : V // w ∉ hT.splitSide u v} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ by rw [← hT.compl_splitSide hadj]; rfl)
  have := Fintype.card_subtype_le (· ∈ hT.splitSide u v)
  have := Fintype.card_subtype_compl (· ∈ hT.splitSide u v)
  have := hT.two_le_card_splitSide_of_two_le_degree hadj.symm hv; rw [Fintype.card_option]; omega

theorem IsTree.card_edgeFinset_splitTree_lt (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {u v : V} (hadj : T.Adj u v) (hv : 2 ≤ T.degree v)
    [Fintype (hT.splitSide u v)] : (hT.splitTree u v).edgeFinset.card < T.edgeFinset.card := by
  have := (hT.isTree_splitTree hadj).card_edgeFinset; have := hT.card_edgeFinset
  have := hT.card_option_splitSide_lt hadj hv; omega
end AttachLeafAndSplit

/-! ### 4. Gluing Two Trees Along Distinguished Leaves -/

section GlueTrees
variable {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
/-- Glue `T₁` and `T₂` along distinguished vertices `l₁` and `l₂`: remove `l₁` and `l₂` and join
every neighbor of `l₁` in `T₁` to every neighbor of `l₂` in `T₂`. -/
def glueTrees (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (l₁ : V₁) (l₂ : V₂) :
    SimpleGraph ({v : V₁ // v ≠ l₁} ⊕ {v : V₂ // v ≠ l₂}) where
  Adj | .inl x, .inl y => T₁.Adj x.val y.val | .inr x, .inr y => T₂.Adj x.val y.val
      | .inl x, .inr y => T₁.Adj l₁ x.val ∧ T₂.Adj l₂ y.val
      | .inr x, .inl y => T₂.Adj l₂ x.val ∧ T₁.Adj l₁ y.val
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h.symm⟩
  loopless := ⟨fun | .inl a => T₁.loopless.irrefl a.val | .inr b => T₂.loopless.irrefl b.val⟩

theorem glueTrees_def (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (l₁ : V₁) (l₂ : V₂)
    (a b : {v : V₁ // v ≠ l₁} ⊕ {v : V₂ // v ≠ l₂}) :
    (glueTrees T₁ T₂ l₁ l₂).Adj a b ↔ match a, b with
      | .inl x, .inl y => T₁.Adj x.val y.val | .inr x, .inr y => T₂.Adj x.val y.val
      | .inl x, .inr y => T₁.Adj l₁ x.val ∧ T₂.Adj l₂ y.val
      | .inr x, .inl y => T₂.Adj l₂ x.val ∧ T₁.Adj l₁ y.val := Iff.rfl

/-- Decidability of adjacency in `glueTrees T₁ T₂ l₁ l₂`. -/
instance instDecidableRelGlueTreesAdj (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj] (l₁ : V₁) (l₂ : V₂) :
    DecidableRel (glueTrees T₁ T₂ l₁ l₂).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [glueTrees] <;> infer_instance

@[simp, grind =] theorem glueTrees_adj_inl_inl (l₁ : V₁) (l₂ : V₂) (x y : {v : V₁ // v ≠ l₁}) :
    (glueTrees T₁ T₂ l₁ l₂).Adj (.inl x) (.inl y) ↔ T₁.Adj x.val y.val := Iff.rfl

@[simp, grind =] theorem glueTrees_adj_inr_inr (l₁ : V₁) (l₂ : V₂) (x y : {v : V₂ // v ≠ l₂}) :
    (glueTrees T₁ T₂ l₁ l₂).Adj (.inr x) (.inr y) ↔ T₂.Adj x.val y.val := Iff.rfl

@[simp, grind =] theorem glueTrees_adj_inl_inr (l₁ : V₁) (l₂ : V₂) (x : {v : V₁ // v ≠ l₁})
    (y : {v : V₂ // v ≠ l₂}) :
    (glueTrees T₁ T₂ l₁ l₂).Adj (.inl x) (.inr y) ↔ T₁.Adj l₁ x.val ∧ T₂.Adj l₂ y.val := Iff.rfl

@[simp, grind =] theorem glueTrees_adj_inr_inl (l₁ : V₁) (l₂ : V₂) (x : {v : V₂ // v ≠ l₂})
    (y : {v : V₁ // v ≠ l₁}) :
    (glueTrees T₁ T₂ l₁ l₂).Adj (.inr x) (.inl y) ↔ T₂.Adj l₂ x.val ∧ T₁.Adj l₁ y.val := Iff.rfl

/-- Symmetry isomorphism swapping the two sides of `glueTrees`. -/
def glueTreesSymmIso (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (l₁ : V₁) (l₂ : V₂) :
    glueTrees T₁ T₂ l₁ l₂ ≃g glueTrees T₂ T₁ l₂ l₁ where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> simp [and_comm]

private theorem connected_induce_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {l : V}
    (hl : T.IsTerminalVertex l) : (T.induce {v : V | v ≠ l}).Connected := by
  obtain ⟨u, hlu, huniq⟩ := hl; refine (connected_iff _).mpr ⟨?_, ⟨⟨u, hlu.ne'⟩⟩⟩
  have hreach : ∀ x : {v : V // v ≠ l}, (T.induce {v : V | v ≠ l}).Reachable ⟨u, hlu.ne'⟩ x :=
    fun x ↦ ⟨(hT.uniquePath u x.val).induce {v : V | v ≠ l} fun z hz hzl ↦ by
      subst hzl; have hpath := hT.uniquePath_isPath u x.val
      obtain ⟨p₁, p₂, -, -, happ⟩ := hpath.mem_support_iff_exists_append.mp hz
      have h1 := huniq _ (p₁.adj_penultimate (Walk.not_nil_of_ne hlu.ne')).symm
      have h2 := huniq _ (p₂.adj_snd (Walk.not_nil_of_ne x.property.symm))
      have hpm₁ : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
      have hpm₂ : p₂.snd ∈ p₂.support := p₂.getVert_mem_support 1
      rw [h1] at hpm₁; rw [h2] at hpm₂
      exact (happ ▸ hpath).ne_of_mem_support_of_append hlu.ne' hpm₁ hpm₂ rfl⟩
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

private theorem isBridge_glueTrees_inl (hT₁ : T₁.IsTree) {l₁ : V₁} {l₂ : V₂}
    {x y : {v : V₁ // v ≠ l₁}} (hxy : T₁.Adj x.val y.val) :
    (glueTrees T₁ T₂ l₁ l₂).IsBridge s(.inl x, .inl y) := by
  rw [isBridge_iff]; rintro ⟨p⟩
  let r : {v : V₁ // v ≠ l₁} ⊕ {v : V₂ // v ≠ l₂} → V₁ := Sum.elim Subtype.val (fun _ ↦ l₁)
  have hnot : ∀ z : V₁, s(l₁, z) ≠ s(x.val, y.val) := fun z h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left l₁ z) with h1 | h2 <;>
      [exact x.property h1.symm; exact y.property h2.symm]
  have hproj : ∀ {a b} (q : ((glueTrees T₁ T₂ l₁ l₂).deleteEdges {s(.inl x, .inl y)}).Walk a b),
      (T₁.deleteEdges {s(x.val, y.val)}).Reachable (r a) (r b) := by
    intro a b q; induction q with
    | nil => exact Reachable.rfl
    | @cons a b _ hab _ ih =>
      refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hab; cases a <;> cases b
      · exact Adj.reachable (deleteEdges_adj.mpr ⟨hab.1, fun h ↦
          hab.2 (by simpa [r, Sym2.eq_iff, Subtype.ext_iff] using h)⟩)
      · exact Adj.reachable (deleteEdges_adj.mpr ⟨hab.1.1.symm, fun h ↦
          hnot _ (Sym2.eq_swap.trans (Set.mem_singleton_iff.mp h))⟩)
      · exact Adj.reachable (deleteEdges_adj.mpr ⟨hab.1.2, fun h ↦
          hnot _ (Set.mem_singleton_iff.mp h)⟩)
      · exact Reachable.rfl
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₁.isAcyclic hxy) (hproj p)

/-- Gluing two trees along distinguished terminal vertices produces a tree. -/
theorem isTree_glueTrees (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {l₁ : V₁} {l₂ : V₂}
    (hl₁ : T₁.IsTerminalVertex l₁) (hl₂ : T₂.IsTerminalVertex l₂) :
    (glueTrees T₁ T₂ l₁ l₂).IsTree := by
  let G := glueTrees T₁ T₂ l₁ l₂; obtain ⟨u₁, hu₁, hq₁⟩ := hl₁; obtain ⟨u₂, hu₂, hq₂⟩ := hl₂
  have hcross : ∀ {x : {v : V₁ // v ≠ l₁}} {y : {v : V₂ // v ≠ l₂}},
      G.Adj (.inl x) (.inr y) → G.IsBridge s(.inl x, .inr y) := by
    intro x y hab; rw [isBridge_iff]; rintro ⟨p⟩
    have hpres : ∀ {c d} (q : (G.deleteEdges {s(.inl x, .inr y)}).Walk c d),
        c.isLeft ↔ d.isLeft := by
      intro c d q; induction q with
      | nil => exact Iff.rfl
      | @cons c d _ hcd _ ih =>
        refine Iff.trans ?_ ih; rw [deleteEdges_adj] at hcd
        rcases c with c₁ | c₂ <;> rcases d with d₁ | d₂
        · simp
        · exact (hcd.2 (by simp [Subtype.ext ((hq₁ c₁.val hcd.1.1).trans (hq₁ x.val hab.1).symm),
            Subtype.ext ((hq₂ d₂.val hcd.1.2).trans (hq₂ y.val hab.2).symm)])).elim
        · exact (hcd.2 (by simp [Subtype.ext ((hq₂ c₂.val hcd.1.1).trans (hq₂ y.val hab.2).symm),
            Subtype.ext ((hq₁ d₁.val hcd.1.2).trans (hq₁ x.val hab.1).symm), Sym2.eq_swap])).elim
        · simp
    simpa using hpres p
  have hconn : G.Connected := by
    have hc₁ := connected_induce_ne hT₁ ⟨u₁, hu₁, hq₁⟩
    have hc₂ := connected_induce_ne hT₂ ⟨u₂, hu₂, hq₂⟩
    refine (connected_iff _).mpr ⟨?_, ⟨.inl ⟨u₁, hu₁.ne'⟩⟩⟩
    have hbr : G.Adj (.inl ⟨u₁, hu₁.ne'⟩) (.inr ⟨u₂, hu₂.ne'⟩) := ⟨hu₁, hu₂⟩
    have hreach : ∀ z, G.Reachable (.inl ⟨u₁, hu₁.ne'⟩) z := fun
      | .inl x => (hc₁ ⟨u₁, hu₁.ne'⟩ x).map ⟨Sum.inl, fun h ↦ h⟩
      | .inr y => hbr.reachable.trans ((hc₂ ⟨u₂, hu₂.ne'⟩ y).map ⟨Sum.inr, fun h ↦ h⟩)
    exact fun x y ↦ (hreach x).symm.trans (hreach y)
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | x <;> rcases b with y | y
  · exact isBridge_glueTrees_inl hT₁ hab
  · exact hcross hab
  · rw [Sym2.eq_swap]; exact hcross hab.symm
  · have hbr := isBridge_glueTrees_inl (T₂ := T₁) (l₂ := l₁) hT₂ hab
    let hiso := glueTreesSymmIso T₁ T₂ l₁ l₂
    rw [isBridge_iff]; rintro ⟨p⟩; refine isBridge_iff.mp hbr ⟨(p.map ⟨hiso, fun {c d} hcd ↦ by
      rw [deleteEdges_adj] at hcd ⊢
      refine ⟨hiso.map_rel_iff.mpr hcd.1, fun h ↦ hcd.2 (Set.mem_singleton_iff.mpr ?_)⟩
      exact Sym2.map.injective hiso.injective
        (by simpa [hiso, glueTreesSymmIso] using Set.mem_singleton_iff.mp h)⟩).copy rfl rfl⟩

/-- Left-side neighbor bijection under `glueTrees` when `l₂` is terminal. -/
def glueTreesNeighborEquivLeft [DecidableEq V₁] {l₁ : V₁} {l₂ u₂ : V₂}
    (hl₂ : T₂.IsTerminalVertex l₂) (hu₂ : T₂.Adj l₂ u₂) (x : {v : V₁ // v ≠ l₁}) :
    T₁.neighborSet x.val ≃ (glueTrees T₁ T₂ l₁ l₂).neighborSet (.inl x) where
  toFun w := if hwl : w.val = l₁ then
      ⟨.inr ⟨u₂, hu₂.ne'⟩, ⟨by have hw := w.property.symm; rwa [hwl] at hw, hu₂⟩⟩
    else ⟨.inl ⟨w.val, hwl⟩, w.property⟩
  invFun | ⟨.inl y, hy⟩ => ⟨y.val, hy⟩ | ⟨.inr _, hy⟩ => ⟨l₁, hy.1.symm⟩
  left_inv w := by by_cases hwl : w.val = l₁ <;> simp [hwl, Subtype.ext_iff]
  right_inv := fun ⟨z, hz⟩ ↦ by
    obtain ⟨_, -, hq₂⟩ := hl₂; cases z with
    | inl y => simp [y.property]
    | inr y =>
      simp [(Subtype.ext ((hq₂ y.val hz.2).trans (hq₂ u₂ hu₂).symm) : y = ⟨u₂, hu₂.ne'⟩)]

section GlueFinite
variable [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
variable [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
theorem glueTrees_degree_inl {l₁ : V₁} {l₂ : V₂} (hl₂ : T₂.IsTerminalVertex l₂)
    (x : {v : V₁ // v ≠ l₁}) : (glueTrees T₁ T₂ l₁ l₂).degree (.inl x) = T₁.degree x.val := by
  obtain ⟨u₂, hu₂, hq₂⟩ := hl₂; rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact (Fintype.card_congr (glueTreesNeighborEquivLeft ⟨u₂, hu₂, hq₂⟩ hu₂ x)).symm

theorem glueTrees_degree_inr {l₁ : V₁} {l₂ : V₂} (hl₁ : T₁.IsTerminalVertex l₁)
    (y : {v : V₂ // v ≠ l₂}) : (glueTrees T₁ T₂ l₁ l₂).degree (.inr y) = T₂.degree y.val := by
  rw [← (glueTreesSymmIso T₁ T₂ l₁ l₂).degree_eq (.inr y)]; exact glueTrees_degree_inl hl₁ y

theorem mem_leaves_glueTrees_inl_iff {l₁ : V₁} {l₂ : V₂} (hl₂ : T₂.IsTerminalVertex l₂)
    (x : {v : V₁ // v ≠ l₁}) : Sum.inl x ∈ (glueTrees T₁ T₂ l₁ l₂).leaves ↔ x.val ∈ T₁.leaves := by
  simp [glueTrees_degree_inl hl₂ x]

theorem mem_leaves_glueTrees_inr_iff {l₁ : V₁} {l₂ : V₂} (hl₁ : T₁.IsTerminalVertex l₁)
    (y : {v : V₂ // v ≠ l₂}) : Sum.inr y ∈ (glueTrees T₁ T₂ l₁ l₂).leaves ↔ y.val ∈ T₂.leaves := by
  simp [glueTrees_degree_inr hl₁ y]

theorem mem_internalNodes_glueTrees_inl_iff {l₁ : V₁} {l₂ : V₂}
    (hl₂ : T₂.IsTerminalVertex l₂) (x : {v : V₁ // v ≠ l₁}) :
    Sum.inl x ∈ (glueTrees T₁ T₂ l₁ l₂).internalNodes ↔ x.val ∈ T₁.internalNodes := by
  simp [glueTrees_degree_inl hl₂ x]

theorem mem_internalNodes_glueTrees_inr_iff {l₁ : V₁} {l₂ : V₂}
    (hl₁ : T₁.IsTerminalVertex l₁) (y : {v : V₂ // v ≠ l₂}) :
    Sum.inr y ∈ (glueTrees T₁ T₂ l₁ l₂).internalNodes ↔ y.val ∈ T₂.internalNodes := by
  simp [glueTrees_degree_inr hl₁ y]

theorem card_internalNodes_glueTrees {l₁ : V₁} {l₂ : V₂} (hl₁ : T₁.IsTerminalVertex l₁)
    (hl₂ : T₂.IsTerminalVertex l₂) :
    (glueTrees T₁ T₂ l₁ l₂).internalNodes.card = T₁.internalNodes.card + T₂.internalNodes.card := by
  have h1 : l₁ ∉ T₁.internalNodes := fun h ↦ (mem_internalNodes_iff.mp h)
    (mem_leaves_iff.mp (mem_leaves_iff_isTerminalVertex.mpr hl₁))
  have h2 : l₂ ∉ T₂.internalNodes := fun h ↦ (mem_internalNodes_iff.mp h)
    (mem_leaves_iff.mp (mem_leaves_iff_isTerminalVertex.mpr hl₂))
  have h := Fintype.card_congr (α := {z // z ∈ (glueTrees T₁ T₂ l₁ l₂).internalNodes})
    (β := {x // x ∈ T₁.internalNodes} ⊕ {y // y ∈ T₂.internalNodes})
    ⟨fun | ⟨.inl x, hx⟩ => .inl ⟨x.val, (mem_internalNodes_glueTrees_inl_iff hl₂ x).mp hx⟩
         | ⟨.inr y, hy⟩ => .inr ⟨y.val, (mem_internalNodes_glueTrees_inr_iff hl₁ y).mp hy⟩,
     fun | .inl ⟨x, hx⟩ => ⟨.inl ⟨x, fun e ↦ h1 (e ▸ hx)⟩,
             (mem_internalNodes_glueTrees_inl_iff hl₂ _).mpr hx⟩
         | .inr ⟨y, hy⟩ => ⟨.inr ⟨y, fun e ↦ h2 (e ▸ hy)⟩,
             (mem_internalNodes_glueTrees_inr_iff hl₁ _).mpr hy⟩,
     fun ⟨z, _⟩ ↦ by cases z <;> rfl, fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl⟩
  rwa [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h

theorem card_leaves_glueTrees_add_two {l₁ : V₁} {l₂ : V₂} (hl₁ : T₁.IsTerminalVertex l₁)
    (hl₂ : T₂.IsTerminalVertex l₂) :
    (glueTrees T₁ T₂ l₁ l₂).leaves.card + 2 = T₁.leaves.card + T₂.leaves.card := by
  have := card_leaves_add_card_internalNodes (G := T₁)
  have := card_leaves_add_card_internalNodes (G := T₂)
  have := card_leaves_add_card_internalNodes (G := glueTrees T₁ T₂ l₁ l₂)
  have := card_internalNodes_glueTrees hl₁ hl₂
  have hv : Fintype.card ({v : V₁ // v ≠ l₁} ⊕ {v : V₂ // v ≠ l₂}) + 2 =
      Fintype.card V₁ + Fintype.card V₂ := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_subtype_eq]
    have : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨l₁⟩
    have : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨l₂⟩; omega
  omega
end GlueFinite

/-- Canonical edge map `T₁.edgeSet → (glueTrees T₁ T₂ l₁ l₂).edgeSet` sending `s(l₁, u₁)` to the
bridge edge `s(inl u₁, inr u₂)`. -/
def glueTreesMapLeft [DecidableEq V₁] {l₁ : V₁} {l₂ u₂ : V₂} (hu₂ : T₂.Adj l₂ u₂)
    (e : T₁.edgeSet) : (glueTrees T₁ T₂ l₁ l₂).edgeSet :=
  ⟨Sym2.map (fun v ↦ if hv : v = l₁ then .inr ⟨u₂, hu₂.ne'⟩ else .inl ⟨v, hv⟩) e.val, by
    rcases e with ⟨⟨a, b⟩, hab⟩
    change (glueTrees T₁ T₂ l₁ l₂).Adj (if ha : a = l₁ then .inr ⟨u₂, hu₂.ne'⟩ else .inl ⟨a, ha⟩)
      (if hb : b = l₁ then .inr ⟨u₂, hu₂.ne'⟩ else .inl ⟨b, hb⟩)
    by_cases ha : a = l₁ <;> by_cases hb : b = l₁ <;> simp only [ha, hb, ↓reduceDIte]
    · exact (hab.ne (ha.trans hb.symm)).elim
    · exact ⟨hu₂, ha ▸ hab⟩
    · exact ⟨hb ▸ hab.symm, hu₂⟩
    · exact hab⟩

theorem glueTreesMapLeft_def [DecidableEq V₁] {l₁ : V₁} {l₂ u₂ : V₂} (hu₂ : T₂.Adj l₂ u₂)
    (e : T₁.edgeSet) : (glueTreesMapLeft (T₁ := T₁) (T₂ := T₂) (l₁ := l₁) hu₂ e).val =
      Sym2.map (fun v ↦ if hv : v = l₁ then .inr ⟨u₂, hu₂.ne'⟩ else .inl ⟨v, hv⟩) e.val := rfl

/-- Canonical edge map `T₂.edgeSet → (glueTrees T₁ T₂ l₁ l₂).edgeSet` sending `s(l₂, u₂)` to the
bridge edge `s(inl u₁, inr u₂)`. -/
def glueTreesMapRight [DecidableEq V₂] {l₁ u₁ : V₁} {l₂ : V₂} (hu₁ : T₁.Adj l₁ u₁)
    (e : T₂.edgeSet) : (glueTrees T₁ T₂ l₁ l₂).edgeSet :=
  (glueTreesSymmIso T₁ T₂ l₁ l₂).symm.mapEdgeSet
    (glueTreesMapLeft (T₁ := T₂) (T₂ := T₁) (l₁ := l₂) hu₁ e)

theorem glueTreesMapRight_def [DecidableEq V₂] {l₁ u₁ : V₁} {l₂ : V₂} (hu₁ : T₁.Adj l₁ u₁)
    (e : T₂.edgeSet) : glueTreesMapRight (T₁ := T₁) (T₂ := T₂) (l₂ := l₂) hu₁ e =
      (glueTreesSymmIso T₁ T₂ l₁ l₂).symm.mapEdgeSet
        (glueTreesMapLeft (T₁ := T₂) (T₂ := T₁) (l₁ := l₂) hu₁ e) := rfl

theorem glueTreesMapLeft_injective [DecidableEq V₁] {l₁ : V₁} {l₂ u₂ : V₂} (hu₂ : T₂.Adj l₂ u₂) :
    Function.Injective (glueTreesMapLeft (T₁ := T₁) (T₂ := T₂) (l₁ := l₁) hu₂) := by
  refine fun _ _ h ↦ Subtype.ext (Sym2.map.injective (fun a b h' ↦ ?_) (congrArg Subtype.val h))
  by_cases ha : a = l₁ <;> by_cases hb : b = l₁ <;> simp only [ha, hb, ↓reduceDIte] at h'
  · exact ha.trans hb.symm
  · cases h'
  · cases h'
  · exact congrArg Subtype.val (Sum.inl.inj h')

theorem glueTreesMapRight_injective [DecidableEq V₂] {l₁ u₁ : V₁} {l₂ : V₂} (hu₁ : T₁.Adj l₁ u₁) :
    Function.Injective (glueTreesMapRight (T₁ := T₁) (T₂ := T₂) (l₂ := l₂) hu₁) :=
  (glueTreesSymmIso T₁ T₂ l₁ l₂).symm.mapEdgeSet.injective.comp (glueTreesMapLeft_injective hu₁)

@[simp] theorem glueTreesMapLeft_leafEdge [DecidableEq V₁] {l₁ u₁ : V₁} {l₂ u₂ : V₂}
    (hu₁ : T₁.Adj l₁ u₁) (hu₂ : T₂.Adj l₂ u₂) :
    (glueTreesMapLeft (T₁ := T₁) (T₂ := T₂) (l₁ := l₁) hu₂ ⟨s(l₁, u₁), hu₁⟩).val =
      s(.inl ⟨u₁, hu₁.ne'⟩, .inr ⟨u₂, hu₂.ne'⟩) := by simp [glueTreesMapLeft, hu₁.ne', Sym2.eq_swap]

@[simp] theorem glueTreesMapRight_leafEdge [DecidableEq V₂] {l₁ u₁ : V₁} {l₂ u₂ : V₂}
    (hu₁ : T₁.Adj l₁ u₁) (hu₂ : T₂.Adj l₂ u₂) :
    (glueTreesMapRight (T₁ := T₁) (T₂ := T₂) (l₂ := l₂) hu₁ ⟨s(l₂, u₂), hu₂⟩).val =
      s(.inl ⟨u₁, hu₁.ne'⟩, .inr ⟨u₂, hu₂.ne'⟩) := by
  simp [glueTreesMapRight, glueTreesSymmIso, Iso.mapEdgeSet, glueTreesMapLeft, hu₂.ne']

/-- Incidence bijection at every vertex `x ≠ l₁` of `T₁`. -/
noncomputable def glueTreesIncidenceEquivLeft {l₁ : V₁} {l₂ u₂ : V₂}
    (hl₂ : T₂.IsTerminalVertex l₂) (hu₂ : T₂.Adj l₂ u₂) (x : {v : V₁ // v ≠ l₁}) :
    T₁.incidenceSet x.val ≃ (glueTrees T₁ T₂ l₁ l₂).incidenceSet (.inl x) := by
  classical
  exact ((T₁.incidenceSetEquivNeighborSet x.val).trans (glueTreesNeighborEquivLeft hl₂ hu₂ x)).trans
    ((glueTrees T₁ T₂ l₁ l₂).incidenceSetEquivNeighborSet (.inl x)).symm

/-- Incidence bijection at every vertex `y ≠ l₂` of `T₂`. -/
noncomputable def glueTreesIncidenceEquivRight {l₁ u₁ : V₁} {l₂ : V₂}
    (hl₁ : T₁.IsTerminalVertex l₁) (hu₁ : T₁.Adj l₁ u₁) (y : {v : V₂ // v ≠ l₂}) :
    T₂.incidenceSet y.val ≃ (glueTrees T₁ T₂ l₁ l₂).incidenceSet (.inr y) := by
  classical
  let e := glueTreesSymmIso T₁ T₂ l₁ l₂
  exact ((T₂.incidenceSetEquivNeighborSet y.val).trans
    ((glueTreesNeighborEquivLeft (T₁ := T₂) (T₂ := T₁) hl₁ hu₁ y).trans
      ⟨fun z ↦ ⟨e.symm z.val, e.symm.map_rel_iff.mpr z.property⟩,
       fun z ↦ ⟨e z.val, e.map_rel_iff.mpr z.property⟩, fun z ↦ Subtype.ext
           (e.apply_symm_apply z.val),
       fun z ↦ Subtype.ext (e.symm_apply_apply z.val)⟩)).trans
    ((glueTrees T₁ T₂ l₁ l₂).incidenceSetEquivNeighborSet (.inr y)).symm

theorem isLeft_mem_glueTreesMapLeft [DecidableEq V₁] {l₁ u₁ : V₁} {l₂ u₂ : V₂}
    (hl₁ : T₁.IsTerminalVertex l₁) (hu₁ : T₁.Adj l₁ u₁) (hu₂ : T₂.Adj l₂ u₂)
    {e : T₁.edgeSet} (hne : e.val ≠ s(l₁, u₁)) {z : {v : V₁ // v ≠ l₁} ⊕ {v : V₂ // v ≠ l₂}}
    (hz : z ∈ (glueTreesMapLeft (T₁ := T₁) (T₂ := T₂) (l₁ := l₁) hu₂ e).val) : z.isLeft := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
  dsimp only at hne; rw [mem_edgeSet] at he; obtain ⟨_, -, hq⟩ := hl₁
  have ha : a ≠ l₁ := fun h ↦ hne (by rw [h, (hq b (h ▸ he)).trans (hq u₁ hu₁).symm])
  have hb : b ≠ l₁ := fun h ↦ hne (by
    rw [h, Sym2.eq_swap, (hq a (h ▸ he.symm)).trans (hq u₁ hu₁).symm])
  rw [glueTreesMapLeft_def] at hz; rcases Sym2.mem_map.mp hz with ⟨w, hw, rfl⟩
  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp [ha, hb]

/-- Explicit edge bijection decomposing `(glueTrees T₁ T₂ l₁ l₂).edgeSet` into the bridge edge
(`none`), non-leaf edges of `T₁` (`some (.inl _)`), and non-leaf edges of `T₂` (`some (.inr _)`). -/
noncomputable def glueTreesEdgeEquiv {l₁ u₁ : V₁} {l₂ u₂ : V₂}
    (hl₁ : T₁.IsTerminalVertex l₁) (hl₂ : T₂.IsTerminalVertex l₂)
    (hu₁ : T₁.Adj l₁ u₁) (hu₂ : T₂.Adj l₂ u₂) :
    Option ({e : T₁.edgeSet // e.val ≠ s(l₁, u₁)} ⊕ {e : T₂.edgeSet // e.val ≠ s(l₂, u₂)}) ≃
      (glueTrees T₁ T₂ l₁ l₂).edgeSet := by
  classical
  let f : Option ({e : T₁.edgeSet // e.val ≠ s(l₁, u₁)} ⊕ {e : T₂.edgeSet // e.val ≠ s(l₂, u₂)}) →
      (glueTrees T₁ T₂ l₁ l₂).edgeSet
    | none => ⟨s(.inl ⟨u₁, hu₁.ne'⟩, .inr ⟨u₂, hu₂.ne'⟩), ⟨hu₁, hu₂⟩⟩
    | some (.inl e) => glueTreesMapLeft (T₁ := T₁) (T₂ := T₂) (l₁ := l₁) hu₂ e.val
    | some (.inr e) => glueTreesMapRight (T₁ := T₁) (T₂ := T₂) (l₂ := l₂) hu₁ e.val
  have hR : ∀ (e : {e : T₂.edgeSet // e.val ≠ s(l₂, u₂)}) z,
      z ∈ (f (some (.inr e))).val → z.isRight := fun e z hz ↦ by
    rcases Sym2.mem_map.mp (hz : z ∈ Sym2.map (glueTreesSymmIso T₁ T₂ l₁ l₂).symm _) with
      ⟨w, hw, rfl⟩
    have := isLeft_mem_glueTreesMapLeft hl₂ hu₂ hu₁ e.property hw; cases w <;> simp_all
        [glueTreesSymmIso]
  have hNL : ∀ e, f none ≠ f (some (.inl e)) := fun e h ↦ by
    have hm : Sum.inr ⟨u₂, hu₂.ne'⟩ ∈ (f (some (.inl e))).val := by
      rw [← congrArg Subtype.val h]; simp [f]
    simpa using isLeft_mem_glueTreesMapLeft hl₁ hu₁ hu₂ e.property hm
  have hNR : ∀ e, f none ≠ f (some (.inr e)) := fun e h ↦ by
    have hm : Sum.inl ⟨u₁, hu₁.ne'⟩ ∈ (f (some (.inr e))).val := by
      rw [← congrArg Subtype.val h]; simp [f]
    simpa using hR e _ hm
  have hLR : ∀ e₁ e₂, f (some (.inl e₁)) ≠ f (some (.inr e₂)) := by
    rintro ⟨⟨e₁, he₁⟩, hne₁⟩ e₂ h; induction e₁ using Sym2.ind with | _ a b =>
    have hz : (if ha : a = l₁ then .inr ⟨u₂, hu₂.ne'⟩ else .inl ⟨a, ha⟩) ∈
        (f (some (.inl ⟨⟨s(a, b), he₁⟩, hne₁⟩))).val := by
      dsimp [f]; rw [glueTreesMapLeft_def]; exact Sym2.mem_map.mpr ⟨a, by simp, rfl⟩
    exact Sum.not_isRight.mpr (isLeft_mem_glueTreesMapLeft hl₁ hu₁ hu₂ hne₁ hz)
      (hR e₂ _ (congrArg Subtype.val h ▸ hz))
  refine Equiv.ofBijective f ⟨fun o₁ o₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases o₁ with _ | (e₁ | e₁) <;> rcases o₂ with _ | (e₂ | e₂)
    · rfl
    · exact (hNL e₂ h).elim
    · exact (hNR e₂ h).elim
    · exact (hNL e₁ h.symm).elim
    · exact congrArg (Option.some ∘ Sum.inl) (Subtype.ext (glueTreesMapLeft_injective hu₂ h))
    · exact (hLR e₁ e₂ h).elim
    · exact (hNR e₁ h.symm).elim
    · exact (hLR e₂ e₁ h.symm).elim
    · exact congrArg (Option.some ∘ Sum.inr) (Subtype.ext (glueTreesMapRight_injective hu₁ h))
  · induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he; obtain ⟨_, -, hq₁⟩ := hl₁; obtain ⟨_, -, hq₂⟩ := hl₂
    rcases a with x | x <;> rcases b with y | y
    · have hne : s(x.val, y.val) ≠ s(l₁, u₁) := fun h ↦ by
        rcases Sym2.mem_iff.mp (h.symm ▸ Sym2.mem_mk_left l₁ u₁) with h1 | h2 <;>
          [exact x.property h1.symm; exact y.property h2.symm]
      exact ⟨some (.inl ⟨⟨s(x.val, y.val), he⟩, hne⟩),
        Subtype.ext (by simp [f, glueTreesMapLeft, x.property, y.property])⟩
    · exact ⟨none, Subtype.ext (by
        simp [f, (Subtype.ext ((hq₁ x.val he.1).trans (hq₁ u₁ hu₁).symm) : x = ⟨u₁, hu₁.ne'⟩),
          (Subtype.ext ((hq₂ y.val he.2).trans (hq₂ u₂ hu₂).symm) : y = ⟨u₂, hu₂.ne'⟩)])⟩
    · exact ⟨none, Subtype.ext (by
        simp [f, (Subtype.ext ((hq₂ x.val he.1).trans (hq₂ u₂ hu₂).symm) : x = ⟨u₂, hu₂.ne'⟩),
          (Subtype.ext ((hq₁ y.val he.2).trans (hq₁ u₁ hu₁).symm) : y = ⟨u₁, hu₁.ne'⟩),
          Sym2.eq_swap])⟩
    · have hne : s(x.val, y.val) ≠ s(l₂, u₂) := fun h ↦ by
        rcases Sym2.mem_iff.mp (h.symm ▸ Sym2.mem_mk_left l₂ u₂) with h1 | h2 <;>
          [exact x.property h1.symm; exact y.property h2.symm]
      exact ⟨some (.inr ⟨⟨s(x.val, y.val), he⟩, hne⟩), Subtype.ext
        (by simp [f, glueTreesMapRight, glueTreesSymmIso, Iso.mapEdgeSet, glueTreesMapLeft,
          x.property, y.property])⟩

@[simp] theorem glueTreesEdgeEquiv_none {l₁ u₁ : V₁} {l₂ u₂ : V₂} (hl₁ : T₁.IsTerminalVertex l₁)
    (hl₂ : T₂.IsTerminalVertex l₂) (hu₁ : T₁.Adj l₁ u₁) (hu₂ : T₂.Adj l₂ u₂) :
    (glueTreesEdgeEquiv hl₁ hl₂ hu₁ hu₂ none).val = s(.inl ⟨u₁, hu₁.ne'⟩, .inr ⟨u₂, hu₂.ne'⟩) := by
  unfold glueTreesEdgeEquiv; rfl

/-- **Split-gluing isomorphism**: splitting `T` along `u ~ v` into `hT.splitTree u v` and
`hT.splitTree v u` and gluing them back along `none` recovers `T`. -/
noncomputable def IsTree.glueTreesSplitTreeIso {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    glueTrees (hT.splitTree u v) (hT.splitTree v u) none none ≃g T := by
  classical
  let eVert : ({x : Option (hT.splitSide u v) // x ≠ none} ⊕
      {y : Option (hT.splitSide v u) // y ≠ none}) ≃ V :=
    ⟨fun | .inl x => (x.val.get (Option.isSome_iff_ne_none.mpr x.property)).val
         | .inr y => (y.val.get (Option.isSome_iff_ne_none.mpr y.property)).val,
     fun w ↦ if hw : w ∈ hT.splitSide u v then .inl ⟨some ⟨w, hw⟩, Option.some_ne_none _⟩
       else .inr ⟨some ⟨w, by rwa [← hT.compl_splitSide hadj]⟩, Option.some_ne_none _⟩,
     fun | .inl ⟨none, hx⟩ => (hx rfl).elim | .inl ⟨some a, _⟩ => by simp [a.property]
         | .inr ⟨none, hy⟩ => (hy rfl).elim
         | .inr ⟨some b, _⟩ => by simp [Set.disjoint_left.mp
             (hT.disjoint_splitSide hadj).symm b.property],
     fun w ↦ by by_cases hw : w ∈ hT.splitSide u v <;> simp [hw]⟩
  refine ⟨eVert, fun {a b} ↦ ?_⟩
  rcases a with ⟨_ | x₀, hx⟩ | ⟨_ | x₀, hx⟩ <;> rcases b with ⟨_ | y₀, hy⟩ | ⟨_ | y₀, hy⟩
  all_goals try exact (hx rfl).elim
  all_goals try exact (hy rfl).elim
  · simp [eVert]
  · simp only [eVert, Equiv.coe_fn_mk, Option.get_some, glueTrees_adj_inl_inr,
      IsTree.splitTree_adj_none_some]
    exact ⟨fun h ↦ hT.eq_endpoints_of_adj_of_mem_splitSide hadj h x₀.property y₀.property,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; exact hadj⟩
  · simp only [eVert, Equiv.coe_fn_mk, Option.get_some, glueTrees_adj_inr_inl,
      IsTree.splitTree_adj_none_some]
    exact ⟨fun h ↦ hT.eq_endpoints_of_adj_of_mem_splitSide hadj.symm h x₀.property y₀.property,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; exact hadj.symm⟩
  · simp [eVert]

@[simp] theorem IsTree.glueTreesSplitTreeIso_apply_inl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) (x : hT.splitSide u v) :
    hT.glueTreesSplitTreeIso hadj (.inl ⟨some x, Option.some_ne_none x⟩) = x.val := by
  simp [IsTree.glueTreesSplitTreeIso]

@[simp] theorem IsTree.glueTreesSplitTreeIso_apply_inr {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) (y : hT.splitSide v u) :
    hT.glueTreesSplitTreeIso hadj (.inr ⟨some y, Option.some_ne_none y⟩) = y.val := by
  simp [IsTree.glueTreesSplitTreeIso]

theorem IsTree.glueTreesSplitTreeIso_map_bridgeEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    Sym2.map (hT.glueTreesSplitTreeIso hadj)
      s(.inl ⟨some ⟨u, hT.self_mem_splitSide u v⟩, Option.some_ne_none _⟩,
        .inr ⟨some ⟨v, hT.self_mem_splitSide v u⟩, Option.some_ne_none _⟩) = s(u, v) := by simp

/-- Explicit edge bijection decomposing `T.edgeSet` into `s(u, v)` (`none`) and the non-leaf edges
of `hT.splitTree u v` and `hT.splitTree v u`. -/
noncomputable def IsTree.splitTreeEdgeEquiv {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    Option ({e : (hT.splitTree u v).edgeSet // e.val ≠ s(none, some ⟨u, hT.self_mem_splitSide u
        v⟩)} ⊕
      {e : (hT.splitTree v u).edgeSet // e.val ≠ s(none, some ⟨v, hT.self_mem_splitSide v u⟩)}) ≃
      T.edgeSet :=
  (glueTreesEdgeEquiv (hT.isTerminalVertex_splitTree_none u v)
    (hT.isTerminalVertex_splitTree_none v u)
    ((hT.splitTree_adj_none_some u v ⟨u, hT.self_mem_splitSide u v⟩).mpr rfl)
    ((hT.splitTree_adj_none_some v u ⟨v, hT.self_mem_splitSide v u⟩).mpr rfl)).trans
    (hT.glueTreesSplitTreeIso hadj).mapEdgeSet

@[simp] theorem IsTree.splitTreeEdgeEquiv_none {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : (hT.splitTreeEdgeEquiv hadj none).val = s(u, v) := by
  simp [IsTree.splitTreeEdgeEquiv, Iso.mapEdgeSet]

/-- Canonical partition of `T.internalNodes` across `hT.splitTree u v` and `hT.splitTree v u`. -/
noncomputable def IsTree.splitTreeInternalNodesEquiv {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) [Fintype V] [DecidableEq V] [DecidableRel T.Adj] {u v : V} (hadj : T.Adj u v)
    [Fintype (hT.splitSide u v)] [Fintype (hT.splitSide v u)] :
    {x : Option (hT.splitSide u v) // x ∈ (hT.splitTree u v).internalNodes} ⊕
      {y : Option (hT.splitSide v u) // y ∈ (hT.splitTree v u).internalNodes} ≃
      {w : V // w ∈ T.internalNodes} := by
  classical
  exact ⟨fun | .inl ⟨none, h⟩ => by simp at h
             | .inl ⟨some x, hx⟩ => ⟨x.val, (hT.mem_internalNodes_splitTree_some_iff hadj x).mp hx⟩
             | .inr ⟨none, h⟩ => by simp at h
             | .inr ⟨some y, hy⟩ =>
                 ⟨y.val, (hT.mem_internalNodes_splitTree_some_iff hadj.symm y).mp hy⟩,
    fun ⟨w, hw⟩ ↦ if hwm : w ∈ hT.splitSide u v then
        .inl ⟨some ⟨w, hwm⟩, (hT.mem_internalNodes_splitTree_some_iff hadj ⟨w, hwm⟩).mpr hw⟩
      else .inr ⟨some ⟨w, by rwa [← hT.compl_splitSide hadj]⟩,
        (hT.mem_internalNodes_splitTree_some_iff hadj.symm _).mpr hw⟩,
    fun | .inl ⟨none, h⟩ => by simp at h | .inl ⟨some a, _⟩ => by simp [a.property]
        | .inr ⟨none, h⟩ => by simp at h
        | .inr ⟨some b, _⟩ => by simp [Set.disjoint_left.mp
            (hT.disjoint_splitSide hadj).symm b.property],
    fun ⟨w, _⟩ ↦ by by_cases hwm : w ∈ hT.splitSide u v <;> simp [hwm]⟩
end GlueTrees

/-! ### 5. Claw-Tree Induction Principle and Quartet-Tree Witness -/
section ClawInductionAndWitness
/-- **Claw-tree induction principle**: any isomorphism-invariant property `P` of finite trees (in
any universe `u`) that holds for all claw trees and is preserved under leaf gluing `glueTrees`
(of trees on at least three vertices) holds for every finite tree `T`. -/
theorem IsTree.claw_induction.{u} {P : ∀ {V : Type u}, SimpleGraph V → Prop}
    (h_iso : ∀ {V W : Type u} {T : SimpleGraph V} {T' : SimpleGraph W}, (T ≃g T') → P T → P T')
    (h_claw : ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsClawTree → P T)
    (h_glue : ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
      {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {l₁ : V₁} {l₂ : V₂},
      T₁.IsTree → T₂.IsTree → T₁.IsTerminalVertex l₁ → T₂.IsTerminalVertex l₂ →
      3 ≤ Fintype.card V₁ → 3 ≤ Fintype.card V₂ → P T₁ → P T₂ → P (glueTrees T₁ T₂ l₁ l₂))
    {V : Type u} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) : P T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] {G : SimpleGraph W},
      Fintype.card W = n → G.IsTree → P G from hmain (Fintype.card V) rfl hT
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro W _ G hcard hG; by_cases hcl : G.IsClawTree
  · exact h_claw hcl
  · have hex : ∃ u v : W, G.IsInternalEdge u v := by
      by_contra hno; push Not at hno; exact hcl (hG.isClawTree_iff_no_internalEdge.mpr hno)
    obtain ⟨u, v, huv, hdu, hdv⟩ := hex
    have h3L : 3 ≤ Fintype.card (Option (hG.splitSide u v)) := by
      rw [Fintype.card_option]; have := hG.two_le_card_splitSide_of_two_le_degree huv hdu; omega
    have h3R : 3 ≤ Fintype.card (Option (hG.splitSide v u)) := by
      rw [Fintype.card_option]
      have := hG.two_le_card_splitSide_of_two_le_degree huv.symm hdv; omega
    exact h_iso (hG.glueTreesSplitTreeIso huv)
      (h_glue (hG.isTree_splitTree huv) (hG.isTree_splitTree huv.symm)
        (hG.isTerminalVertex_splitTree_none u v) (hG.isTerminalVertex_splitTree_none v u) h3L h3R
        (ih _ (hcard ▸ hG.card_option_splitSide_lt huv hdv) rfl (hG.isTree_splitTree huv))
        (ih _ (hcard ▸ hG.card_option_splitSide_lt huv.symm hdu) rfl
          (hG.isTree_splitTree huv.symm)))

/-- Specialization of `IsTree.claw_induction` to `Type` with base case on `clawGraph n`. -/
theorem IsTree.claw_induction_clawGraph {P : ∀ {V : Type}, SimpleGraph V → Prop}
    (h_iso : ∀ {V W : Type} {T : SimpleGraph V} {T' : SimpleGraph W}, (T ≃g T') → P T → P T')
    (h_claw : ∀ n : ℕ, P (clawGraph n))
    (h_glue : ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
      {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {l₁ : V₁} {l₂ : V₂},
      T₁.IsTree → T₂.IsTree → T₁.IsTerminalVertex l₁ → T₂.IsTerminalVertex l₂ →
      3 ≤ Fintype.card V₁ → 3 ≤ Fintype.card V₂ → P T₁ → P T₂ → P (glueTrees T₁ T₂ l₁ l₂))
    {V : Type} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) : P T :=
  hT.claw_induction h_iso (fun ⟨n, ⟨e⟩⟩ ↦ h_iso e.symm (h_claw n)) h_glue

/-- The 6-vertex 4-leaf caterpillar (quartet tree) on `Fin 6`: two degree-3 internal nodes `0`
and `1` joined by an internal edge, with leaves `2, 3` at `0` and leaves `4, 5` at `1`. -/
def quartetTree : SimpleGraph (Fin 6) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5))
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

theorem quartetTree_def (u v : Fin 6) : quartetTree.Adj u v ↔
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) := Iff.rfl

/-- Decidability of adjacency in `quartetTree`. -/
instance instDecidableRelQuartetTreeAdj : DecidableRel quartetTree.Adj := fun u v ↦ by
  dsimp [quartetTree]; infer_instance

/-- Gluing isomorphism `glueTrees (clawGraph 3) (clawGraph 3) (some 0) (some 0) ≃g quartetTree`. -/
def glueTreesClawThreeIsoQuartetTree :
    glueTrees (clawGraph 3) (clawGraph 3) (some 0) (some 0) ≃g quartetTree :=
  ⟨⟨fun | .inl ⟨none, _⟩ => 0 | .inl ⟨some ⟨0, _⟩, h⟩ => (h rfl).elim
        | .inl ⟨some ⟨1, _⟩, _⟩ => 2 | .inl ⟨some ⟨2, _⟩, _⟩ => 3
        | .inr ⟨none, _⟩ => 1 | .inr ⟨some ⟨0, _⟩, h⟩ => (h rfl).elim
        | .inr ⟨some ⟨1, _⟩, _⟩ => 4 | .inr ⟨some ⟨2, _⟩, _⟩ => 5,
    fun | ⟨0, _⟩ => .inl ⟨none, by decide⟩ | ⟨1, _⟩ => .inr ⟨none, by decide⟩
        | ⟨2, _⟩ => .inl ⟨some 1, by decide⟩ | ⟨3, _⟩ => .inl ⟨some 2, by decide⟩
        | ⟨4, _⟩ => .inr ⟨some 1, by decide⟩ | ⟨5, _⟩ => .inr ⟨some 2, by decide⟩,
    by decide, by decide⟩, by decide⟩

theorem glueTrees_clawGraph_three_iso_quartetTree :
    Nonempty (glueTrees (clawGraph 3) (clawGraph 3) (some 0) (some 0) ≃g quartetTree) :=
  ⟨glueTreesClawThreeIsoQuartetTree⟩

theorem isTree_quartetTree : quartetTree.IsTree :=
  glueTreesClawThreeIsoQuartetTree.isTree_iff.mp
    (isTree_glueTrees (isTree_clawGraph 3) (isTree_clawGraph 3)
      (isTerminalVertex_clawGraph_some 3 0) (isTerminalVertex_clawGraph_some 3 0))

theorem isInternalEdge_quartetTree : quartetTree.IsInternalEdge 0 1 :=
  ⟨by decide, by decide, by decide⟩

theorem not_isClawTree_quartetTree : ¬quartetTree.IsClawTree := by
  rw [isTree_quartetTree.isClawTree_iff_card_internalNodes_le_one]
  have : quartetTree.internalNodes.card = 2 := (by decide); omega

private theorem mem_splitSide_quartetTree_zero_one (w : Fin 6) :
    w ∈ isTree_quartetTree.splitSide 0 1 ↔ w ∈ ({0, 2, 3} : Finset (Fin 6)) := by
  have hadj := isInternalEdge_quartetTree.1
  have hdisj := Set.disjoint_left.mp (isTree_quartetTree.disjoint_splitSide hadj)
  fin_cases w <;> first
    | exact ⟨fun _ ↦ by decide, fun _ ↦ isTree_quartetTree.self_mem_splitSide 0 1⟩
    | exact ⟨fun h ↦ (isTree_quartetTree.notMem_splitSide_of_adj hadj h).elim, fun h ↦ by simp at h⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ isTree_quartetTree.mem_splitSide_of_adj_ne hadj
        (by decide) (by decide)⟩
    | exact ⟨fun h ↦ (hdisj h (isTree_quartetTree.mem_splitSide_of_adj_ne hadj.symm
        (by decide) (by decide))).elim, fun h ↦ by simp at h⟩

private theorem splitTree_quartetTree_iso_clawGraph_three {u v : Fin 6}
    (hadj : quartetTree.Adj u v) (s : Finset (Fin 6))
    (hside : ∀ w : Fin 6, w ∈ isTree_quartetTree.splitSide u v ↔ w ∈ s) (hs : s.card = 3)
    (hint : ∀ w ∈ s, w ∈ quartetTree.internalNodes → w = u) :
    Nonempty (isTree_quartetTree.splitTree u v ≃g clawGraph 3) := by
  classical
  have hcard : Fintype.card (Option (isTree_quartetTree.splitSide u v)) = 4 := by
    rw [Fintype.card_option, Fintype.card_subtype, show (Finset.univ.filter fun w : Fin 6 ↦
      w ∈ isTree_quartetTree.splitSide u v) = s from by ext w; simp [hside], hs]
  have hle : (isTree_quartetTree.splitTree u v).internalNodes.card ≤ 1 :=
    (Finset.card_le_card (t := {some ⟨u, isTree_quartetTree.self_mem_splitSide u v⟩})
      fun | none, hx => by simp at hx
          | some w, hx => Finset.mem_singleton.mpr (congrArg Option.some (Subtype.ext
              (hint w.val ((hside w.val).mp w.property)
                ((isTree_quartetTree.mem_internalNodes_splitTree_some_iff hadj w).mp hx))))).trans
      (by simp)
  obtain ⟨n, ⟨e⟩⟩ :=
    (isTree_quartetTree.isTree_splitTree hadj).isClawTree_iff_card_internalNodes_le_one.mpr hle
  have hc := Fintype.card_congr e.toEquiv
  rw [hcard, Fintype.card_option, Fintype.card_fin] at hc; obtain rfl : n = 3 := by omega
  exact ⟨e⟩

theorem splitTree_quartetTree_left_iso_clawGraph_three :
    Nonempty (isTree_quartetTree.splitTree 0 1 ≃g clawGraph 3) :=
  splitTree_quartetTree_iso_clawGraph_three isInternalEdge_quartetTree.1 {0, 2, 3}
    mem_splitSide_quartetTree_zero_one (by decide) (by decide)

theorem splitTree_quartetTree_right_iso_clawGraph_three :
    Nonempty (isTree_quartetTree.splitTree 1 0 ≃g clawGraph 3) :=
  splitTree_quartetTree_iso_clawGraph_three isInternalEdge_quartetTree.1.symm {1, 4, 5}
    (fun w ↦ by
      rw [← isTree_quartetTree.compl_splitSide isInternalEdge_quartetTree.1, Set.mem_compl_iff,
        mem_splitSide_quartetTree_zero_one]; fin_cases w <;> decide) (by decide) (by decide)
end ClawInductionAndWitness
end SimpleGraph
