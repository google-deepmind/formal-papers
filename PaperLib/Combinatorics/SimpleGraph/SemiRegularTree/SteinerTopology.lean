/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.Basic
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Unrooted Full Steiner Topologies and Terminal Wiener Index Leaf-Cut Formulas

This module develops unrooted `{1, 3}`-trees (`PaperLib.SimpleGraph.IsFullSteinerTopology`), their
equivalence with root-joined binary trees `PaperLib.SimpleGraph.BinaryTree.unrootJoin`, the Wiener
and terminal Wiener indices (`PaperLib.SimpleGraph.wienerIndex`,
`PaperLib.SimpleGraph.terminalWienerIndex`), and the leaf edge-cut decomposition of the terminal
Wiener index, proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsFullSteinerTopology`: finite trees with all vertex degrees in `{1, 3}`.
* `PaperLib.SimpleGraph.leafSet`, `PaperLib.SimpleGraph.leafFinset`: leaf set and leaf `Finset` of a
  finite simple graph.
* `PaperLib.SimpleGraph.wienerIndex`, `PaperLib.SimpleGraph.terminalWienerIndex`: Wiener and
  terminal Wiener indices of finite simple graphs.
* `PaperLib.SimpleGraph.leafBranchCount`, `PaperLib.SimpleGraph.edgeLeafCutProd`: bridge leaf-branch
  counts and edge leaf-cut products.

## Main results

* `PaperLib.SimpleGraph.isTree_unrootJoin`, `PaperLib.SimpleGraph.degree_unrootJoin`,
  `PaperLib.SimpleGraph.isFullSteinerTopology_unrootJoin`,
  `PaperLib.SimpleGraph.isFullSteinerTopology_toUnrootedGraph`,
  `PaperLib.SimpleGraph.card_leafFinset_unrootJoin`,
  `PaperLib.SimpleGraph.leafFinset_card_toUnrootedGraph`.
* `PaperLib.SimpleGraph.BinaryTree.TreeIso.toRootedIso`,
  `PaperLib.SimpleGraph.TreeIso.unrootJoinIso`,
  `PaperLib.SimpleGraph.exists_iso_unrootJoin_of_adj`.
* `PaperLib.SimpleGraph.two_mul_wienerIndex_eq_sum`,
  `PaperLib.SimpleGraph.two_mul_terminalWienerIndex_eq_sum`,
  `PaperLib.SimpleGraph.leafBranchCount_eq_ncard`,
  `PaperLib.SimpleGraph.terminalWienerIndex_eq_sum_leaf_edge_cuts`.

## References

* [I. Gutman, B. Furtula, and M. Petrović, *Terminal Wiener index*][GutmanFurtulaPetrovic2009]
  (2009), Journal of Mathematical Chemistry 46(2), 522–531, doi:10.1007/s10910-008-9476-2.
* [P. J. Humphries and T. Wu, *On the neighborhoods of trees*][HumphriesWu2013] (2013),
  IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3), 721–728,
  doi:10.1109/TCBB.2013.35.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (source licensed under CC BY
  4.0).

## Tags

full Steiner topology, phylogenetic tree, terminal Wiener index, edge-cut formula
-/

public section

namespace PaperLib

namespace SimpleGraph

/-! ### 3. Full Steiner Topologies (`{1, 3}`-Trees) and Properties of `unrootJoin` -/

/-- A finite simple graph `G` is a *full Steiner topology* if `G` is a tree and every vertex has
degree `1` (a leaf/terminal) or `3` (a Steiner internal vertex). -/
@[expose]
def IsFullSteinerTopology {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : Prop :=
  G.IsTree ∧ ∀ v : V, (by classical exact G.degree v) = 1 ∨ (by classical exact G.degree v) = 3

/-- Characterization of `IsFullSteinerTopology`. -/
theorem isFullSteinerTopology_iff {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    IsFullSteinerTopology G ↔
      G.IsTree ∧
        ∀ v : V, (by classical exact G.degree v) = 1 ∨ (by classical exact G.degree v) = 3 := by
  rfl

/-- Graph isomorphisms preserve `IsFullSteinerTopology`. -/
theorem isFullSteinerTopology_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H)
    (hG : IsFullSteinerTopology G) : IsFullSteinerTopology H := by
  classical
  refine ⟨e.isTree_iff.mp hG.1, fun w ↦ ?_⟩
  have hdeg : H.degree w = G.degree (e.symm w) := (e.symm.degree_eq w).symm
  rw [hdeg]
  exact hG.2 (e.symm w)

/-- Every `BinaryTree.unrootJoin l r` is a tree. -/
theorem isTree_unrootJoin (l r : BinaryTree) : (BinaryTree.unrootJoin l r).IsTree := by
  classical
  have hl := l.isTree_toRootedGraph
  have hr := r.isTree_toRootedGraph
  refine (_root_.SimpleGraph.isTree_iff_connected_and_card).mpr ⟨?_, ?_⟩
  · have hinl : ∀ x₁ x₂ : l.Vertices, l.toRootedGraph.Reachable x₁ x₂ →
        (BinaryTree.unrootJoin l r).Reachable (.inl x₁) (.inl x₂) := by
      intro x₁ x₂ h
      obtain ⟨wk⟩ := h
      induction wk with
      | nil => exact _root_.SimpleGraph.Reachable.refl _
      | @cons a b _ hab _ ih =>
        have hadj : (BinaryTree.unrootJoin l r).Adj (.inl a) (.inl b) :=
          (BinaryTree.unrootJoin_adj_inl_inl l r a b).mpr hab
        exact hadj.reachable.trans ih
    have hinr : ∀ y₁ y₂ : r.Vertices, r.toRootedGraph.Reachable y₁ y₂ →
        (BinaryTree.unrootJoin l r).Reachable (.inr y₁) (.inr y₂) := by
      intro y₁ y₂ h
      obtain ⟨wk⟩ := h
      induction wk with
      | nil => exact _root_.SimpleGraph.Reachable.refl _
      | @cons a b _ hab _ ih =>
        have hadj : (BinaryTree.unrootJoin l r).Adj (.inr a) (.inr b) :=
          (BinaryTree.unrootJoin_adj_inr_inr l r a b).mpr hab
        exact hadj.reachable.trans ih
    have hbridge : (BinaryTree.unrootJoin l r).Adj (.inl l.rootVertex) (.inr r.rootVertex) :=
      (BinaryTree.unrootJoin_adj_inl_inr l r l.rootVertex r.rootVertex).mpr ⟨rfl, rfl⟩
    have hall : ∀ v : l.Vertices ⊕ r.Vertices,
        (BinaryTree.unrootJoin l r).Reachable (.inl l.rootVertex) v := by
      rintro (x | y)
      · exact hinl l.rootVertex x (hl.connected l.rootVertex x)
      · exact hbridge.reachable.trans (hinr r.rootVertex y (hr.connected r.rootVertex y))
    exact { preconnected := fun a b ↦ (hall a).symm.trans (hall b),
            nonempty := ⟨.inl l.rootVertex⟩ }
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_of_finset' (BinaryTree.unrootJoin l r).edgeFinset
        (fun e ↦ by simp [_root_.SimpleGraph.mem_edgeFinset])]
    let EL : Finset (Sym2 (l.Vertices ⊕ r.Vertices)) :=
      l.toRootedGraph.edgeFinset.image (Sym2.map Sum.inl)
    let ER : Finset (Sym2 (l.Vertices ⊕ r.Vertices)) :=
      r.toRootedGraph.edgeFinset.image (Sym2.map Sum.inr)
    let e0 : Sym2 (l.Vertices ⊕ r.Vertices) := s(.inl l.rootVertex, .inr r.rootVertex)
    have hE_eq : (BinaryTree.unrootJoin l r).edgeFinset = insert e0 (EL ∪ ER) := by
      ext e
      rw [_root_.SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        rw [_root_.SimpleGraph.mem_edgeSet]
        cases a with
        | inl x₁ =>
          cases b with
          | inl x₂ =>
            simp only [BinaryTree.unrootJoin_adj_inl_inl, Finset.mem_insert, Finset.mem_union,
              e0, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · intro h; exact Or.inr (Or.inl ⟨s(x₁, x₂), h, rfl⟩)
            · rintro (h | ⟨e', he', heq⟩ | ⟨e', _, heq⟩)
              · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩ <;> exact nomatch h2
              · induction e' using Sym2.ind with | _ u v =>
                rw [_root_.SimpleGraph.mem_edgeSet] at he'
                rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · cases h1; cases h2; exact he'
                · cases h1; cases h2; exact he'.symm
              · induction e' using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact nomatch h
          | inr y₂ =>
            simp only [BinaryTree.unrootJoin_adj_inl_inr, Finset.mem_insert, Finset.mem_union,
              e0, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · rintro ⟨rfl, rfl⟩; exact Or.inl rfl
            · rintro (h | ⟨e', _, heq⟩ | ⟨e', _, heq⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h, _⟩
                · exact ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
                · exact nomatch h
              · induction e' using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
              · induction e' using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
        | inr y₁ =>
          cases b with
          | inl x₂ =>
            simp only [BinaryTree.unrootJoin_adj_inr_inl, Finset.mem_insert, Finset.mem_union,
              e0, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · rintro ⟨rfl, rfl⟩; exact Or.inl Sym2.eq_swap
            · rintro (h | ⟨e', _, heq⟩ | ⟨e', _, heq⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h1, h2⟩
                · exact nomatch h
                · exact ⟨Sum.inl.inj h2, Sum.inr.inj h1⟩
              · induction e' using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
              · induction e' using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
          | inr y₂ =>
            simp only [BinaryTree.unrootJoin_adj_inr_inr, Finset.mem_insert, Finset.mem_union,
              e0, EL, ER, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
            constructor
            · intro h; exact Or.inr (Or.inr ⟨s(y₁, y₂), h, rfl⟩)
            · rintro (h | ⟨e', _, heq⟩ | ⟨e', he', heq⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact nomatch h1
              · induction e' using Sym2.ind with | _ u v =>
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact nomatch h
              · induction e' using Sym2.ind with | _ u v =>
                rw [_root_.SimpleGraph.mem_edgeSet] at he'
                rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · cases h1; cases h2; exact he'
                · cases h1; cases h2; exact he'.symm
    have hdisj : Disjoint EL ER := by
      refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact nomatch h
    have he0_not : e0 ∉ EL ∪ ER := by
      simp only [Finset.mem_union, EL, ER, Finset.mem_image, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨e', _, heq⟩
        induction e' using Sym2.ind with | _ u v =>
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact nomatch h
      · rintro ⟨e', _, heq⟩
        induction e' using Sym2.ind with | _ u v =>
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch h
    rw [hE_eq, Finset.card_insert_of_notMem he0_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inr_injective),
      Fintype.card_sum]
    have h1 := hl.card_edgeFinset
    have h2 := hr.card_edgeFinset
    omega

/-- Exact vertex degrees in `BinaryTree.unrootJoin l r`: `1` at leaf positions (`isLeafVertex`) and
`3` at internal `.node` positions. -/
theorem degree_unrootJoin (l r : BinaryTree) (v : l.Vertices ⊕ r.Vertices) :
    (by classical exact (BinaryTree.unrootJoin l r).degree v) =
      match v with
      | .inl x => if BinaryTree.isLeafVertex x then 1 else 3
      | .inr y => if BinaryTree.isLeafVertex y then 1 else 3 := by
  classical
  cases v with
  | inl x =>
    by_cases hxr : x = l.rootVertex
    · subst hxr
      have hN : (BinaryTree.unrootJoin l r).neighborFinset (.inl l.rootVertex) =
          insert (.inr r.rootVertex)
            (l.toRootedGraph.neighborFinset l.rootVertex |>.image Sum.inl) := by
        ext z
        cases z <;> simp [_root_.SimpleGraph.mem_neighborFinset]
      have hdeg_l := l.degree_toRootedGraph l.rootVertex
      simp only [↓reduceIte] at hdeg_l
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hN,
        Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inl_injective,
        _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_l]
      cases l <;> rfl
    · have hN : (BinaryTree.unrootJoin l r).neighborFinset (.inl x) =
          (l.toRootedGraph.neighborFinset x |>.image Sum.inl) := by
        ext z
        cases z <;> simp [_root_.SimpleGraph.mem_neighborFinset, hxr]
      have hdeg_l := l.degree_toRootedGraph x
      simp only [hxr, ↓reduceIte] at hdeg_l
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hN,
        Finset.card_image_of_injective _ Sum.inl_injective,
        _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_l]
  | inr y =>
    by_cases hyr : y = r.rootVertex
    · subst hyr
      have hN : (BinaryTree.unrootJoin l r).neighborFinset (.inr r.rootVertex) =
          insert (.inl l.rootVertex)
            (r.toRootedGraph.neighborFinset r.rootVertex |>.image Sum.inr) := by
        ext z
        cases z <;> simp [_root_.SimpleGraph.mem_neighborFinset]
      have hdeg_r := r.degree_toRootedGraph r.rootVertex
      simp only [↓reduceIte] at hdeg_r
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hN,
        Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inr_injective,
        _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_r]
      cases r <;> rfl
    · have hN : (BinaryTree.unrootJoin l r).neighborFinset (.inr y) =
          (r.toRootedGraph.neighborFinset y |>.image Sum.inr) := by
        ext z
        cases z <;> simp [_root_.SimpleGraph.mem_neighborFinset, hyr]
      have hdeg_r := r.degree_toRootedGraph y
      simp only [hyr, ↓reduceIte] at hdeg_r
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hN,
        Finset.card_image_of_injective _ Sum.inr_injective,
        _root_.SimpleGraph.card_neighborFinset_eq_degree, hdeg_r]

/-- Every `BinaryTree.unrootJoin l r` is a full Steiner topology (`{1, 3}`-tree). -/
theorem isFullSteinerTopology_unrootJoin (l r : BinaryTree) :
    IsFullSteinerTopology (BinaryTree.unrootJoin l r) := by
  refine ⟨isTree_unrootJoin l r, fun v ↦ ?_⟩
  rw [degree_unrootJoin l r v]
  cases v with
  | inl x => cases BinaryTree.isLeafVertex x <;> simp
  | inr y => cases BinaryTree.isLeafVertex y <;> simp

/-- For every `t = .node l r` (and in particular every good binary tree of height `k + 1` with
`2^k < d ≤ 2^{k+1}`), `t.toUnrootedGraph` is a full Steiner topology. -/
theorem isFullSteinerTopology_toUnrootedGraph {t : BinaryTree} (ht : t ≠ .leaf) :
    IsFullSteinerTopology t.toUnrootedGraph := by
  cases t with
  | leaf => exact (ht rfl).elim
  | node l r => exact isFullSteinerTopology_unrootJoin l r

/-- Set of degree-`1` leaf vertices of a finite simple graph `G`. -/
def leafSet {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : Set V :=
  {v : V | (by classical exact G.degree v) = 1}

/-- Finite set of degree-`1` leaf vertices of a finite simple graph `G`. -/
noncomputable def leafFinset {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v : V ↦ G.degree v = 1

@[simp]
theorem mem_leafFinset {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (v : V) :
    v ∈ leafFinset G ↔ v ∈ leafSet G := by
  classical simp [leafFinset, leafSet]

@[simp, norm_cast]
theorem coe_leafFinset {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    (leafFinset G : Set V) = leafSet G := by
  ext v; simp

/-- In any finite graph `G`, `v ∈ leafFinset G` if and only if `G.degree v = 1`. -/
theorem mem_leafFinset_iff_degree_eq_one {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (v : V) :
    v ∈ leafFinset G ↔ (by classical exact G.degree v) = 1 := by
  classical simp [leafFinset]

/-- Graph isomorphisms preserve membership in `leafSet`. -/
theorem Iso.mem_leafSet_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (v : V) :
    e v ∈ leafSet H ↔ v ∈ leafSet G := by
  classical
  rw [← mem_leafFinset, ← mem_leafFinset, mem_leafFinset_iff_degree_eq_one,
    mem_leafFinset_iff_degree_eq_one, e.degree_eq v]

/-- Graph isomorphisms map `leafFinset G` to `leafFinset H`. -/
theorem Iso.leafFinset_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) :
    leafFinset H = (leafFinset G).map e.toEquiv.toEmbedding := by
  ext w
  simp only [Finset.mem_map, mem_leafFinset, Equiv.toEmbedding_apply]
  exact ⟨fun hw ↦ ⟨e.symm w, (Iso.mem_leafSet_iff e.symm w).mpr hw, e.apply_symm_apply w⟩,
    fun ⟨z, hz, hzw⟩ ↦ hzw ▸ (Iso.mem_leafSet_iff e z).mpr hz⟩

/-- Leaf count `(leafFinset (BinaryTree.unrootJoin l r)).card` equals
`l.leafCount + r.leafCount`. -/
theorem card_leafFinset_unrootJoin (l r : BinaryTree) :
    (leafFinset (BinaryTree.unrootJoin l r)).card = l.leafCount + r.leafCount := by
  classical
  let FL := Finset.univ.filter (fun x : l.Vertices ↦ BinaryTree.isLeafVertex x = true)
  let FR := Finset.univ.filter (fun y : r.Vertices ↦ BinaryTree.isLeafVertex y = true)
  have heq : leafFinset (BinaryTree.unrootJoin l r) =
      (FL.image Sum.inl) ∪ (FR.image Sum.inr) := by
    ext v
    rw [mem_leafFinset_iff_degree_eq_one, degree_unrootJoin l r v]
    cases v with
    | inl x =>
      cases h : BinaryTree.isLeafVertex x <;> simp [FL, FR, h]
    | inr y =>
      cases h : BinaryTree.isLeafVertex y <;> simp [FL, FR, h]
  have hdisj : Disjoint (FL.image (Sum.inl : l.Vertices → l.Vertices ⊕ r.Vertices))
      (FR.image Sum.inr) := by
    refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, _, h⟩ := Finset.mem_image.mp h2
    exact nomatch h
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    l.card_filter_isLeafVertex, r.card_filter_isLeafVertex]

/-- For any `t = .node l r`, `(leafFinset t.toUnrootedGraph).card = t.leafCount`. -/
theorem leafFinset_card_toUnrootedGraph {t : BinaryTree} (ht : t ≠ .leaf) :
    (leafFinset t.toUnrootedGraph).card = t.leafCount := by
  cases t with
  | leaf => exact (ht rfl).elim
  | node l r => exact card_leafFinset_unrootJoin l r

private lemma exists_rootedIso_of_treeIso {t₁ t₂ : BinaryTree} (h : BinaryTree.TreeIso t₁ t₂) :
    ∃ e : t₁.toRootedGraph ≃g t₂.toRootedGraph, e t₁.rootVertex = t₂.rootVertex := by
  induction h with
  | leaf => exact ⟨_root_.SimpleGraph.Iso.refl, rfl⟩
  | @node_same l₁ r₁ l₂ r₂ _ _ ihl ihr =>
    obtain ⟨el, hel⟩ := ihl
    obtain ⟨er, her⟩ := ihr
    refine ⟨{ toEquiv := Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr el.toEquiv er.toEquiv)
              map_rel_iff' := ?_ }, rfl⟩
    intro a b
    rcases a with u₁ | (x₁ | y₁) <;> rcases b with u₂ | (x₂ | y₂)
    · simp
    · simp [← hel, el.injective.eq_iff]
    · simp [← her, er.injective.eq_iff]
    · simp [← hel, el.injective.eq_iff]
    · simpa using el.map_rel_iff
    · simp
    · simp [← her, er.injective.eq_iff]
    · simp
    · simpa using er.map_rel_iff
  | @node_swap l₁ r₁ l₂ r₂ _ _ ihl ihr =>
    obtain ⟨el, hel⟩ := ihl
    obtain ⟨er, her⟩ := ihr
    refine ⟨{ toEquiv := Equiv.sumCongr (Equiv.refl Unit)
                ((Equiv.sumCongr el.toEquiv er.toEquiv).trans
                  (Equiv.sumComm r₂.Vertices l₂.Vertices))
              map_rel_iff' := ?_ }, rfl⟩
    intro a b
    rcases a with u₁ | (x₁ | y₁) <;> rcases b with u₂ | (x₂ | y₂)
    · simp
    · simp [← hel, el.injective.eq_iff]
    · simp [← her, er.injective.eq_iff]
    · simp [← hel, el.injective.eq_iff]
    · simpa using el.map_rel_iff
    · simp
    · simp [← her, er.injective.eq_iff]
    · simp
    · simpa using er.map_rel_iff

/-- Any `BinaryTree.TreeIso t₁ t₂` induces a root-preserving graph isomorphism
`t₁.toRootedGraph ≃g t₂.toRootedGraph`. -/
noncomputable def BinaryTree.TreeIso.toRootedIso {t₁ t₂ : BinaryTree}
    (h : BinaryTree.TreeIso t₁ t₂) :
    {e : t₁.toRootedGraph ≃g t₂.toRootedGraph // e t₁.rootVertex = t₂.rootVertex} :=
  ⟨(exists_rootedIso_of_treeIso h).choose, (exists_rootedIso_of_treeIso h).choose_spec⟩

private lemma nonempty_unrootJoin_iso_of_treeIso {l₁ r₁ l₂ r₂ : BinaryTree}
    (h : BinaryTree.TreeIso (.node l₁ r₁) (.node l₂ r₂)) :
    Nonempty (BinaryTree.unrootJoin l₁ r₁ ≃g BinaryTree.unrootJoin l₂ r₂) := by
  cases h with
  | node_same hl hr =>
    let ⟨el, hel⟩ := hl.toRootedIso
    let ⟨er, her⟩ := hr.toRootedIso
    exact ⟨{ toEquiv := Equiv.sumCongr el.toEquiv er.toEquiv
             map_rel_iff' := by
               intro a b
               cases a <;> cases b
               · simpa using el.map_rel_iff
               · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
                   BinaryTree.unrootJoin_adj_inl_inr]
                 rw [← hel, ← her]
                 exact ⟨fun ⟨h1, h2⟩ ↦ ⟨el.injective h1, er.injective h2⟩,
                   fun ⟨h1, h2⟩ ↦ ⟨congrArg el h1, congrArg er h2⟩⟩
               · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
                   BinaryTree.unrootJoin_adj_inr_inl]
                 rw [← hel, ← her]
                 exact ⟨fun ⟨h1, h2⟩ ↦ ⟨el.injective h1, er.injective h2⟩,
                   fun ⟨h1, h2⟩ ↦ ⟨congrArg el h1, congrArg er h2⟩⟩
               · simpa using er.map_rel_iff }⟩
  | node_swap hl hr =>
    let ⟨el, hel⟩ := hl.toRootedIso
    let ⟨er, her⟩ := hr.toRootedIso
    exact ⟨{ toEquiv := (Equiv.sumCongr el.toEquiv er.toEquiv).trans
               (Equiv.sumComm r₂.Vertices l₂.Vertices)
             map_rel_iff' := by
               intro a b
               cases a <;> cases b
               · simpa using el.map_rel_iff
               · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply,
                   Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr,
                   BinaryTree.unrootJoin_adj_inr_inl, BinaryTree.unrootJoin_adj_inl_inr]
                 rw [← hel, ← her, and_comm]
                 exact ⟨fun ⟨h1, h2⟩ ↦ ⟨el.injective h1, er.injective h2⟩,
                   fun ⟨h1, h2⟩ ↦ ⟨congrArg el h1, congrArg er h2⟩⟩
               · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply,
                   Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr,
                   BinaryTree.unrootJoin_adj_inl_inr, BinaryTree.unrootJoin_adj_inr_inl]
                 rw [← hel, ← her, and_comm]
                 exact ⟨fun ⟨h1, h2⟩ ↦ ⟨el.injective h1, er.injective h2⟩,
                   fun ⟨h1, h2⟩ ↦ ⟨congrArg el h1, congrArg er h2⟩⟩
               · simpa using er.map_rel_iff }⟩

/-- Any `TreeIso (.node l₁ r₁) (.node l₂ r₂)` induces a graph isomorphism
`unrootJoin l₁ r₁ ≃g unrootJoin l₂ r₂`. -/
noncomputable def TreeIso.unrootJoinIso {l₁ r₁ l₂ r₂ : BinaryTree}
    (h : BinaryTree.TreeIso (.node l₁ r₁) (.node l₂ r₂)) :
    BinaryTree.unrootJoin l₁ r₁ ≃g BinaryTree.unrootJoin l₂ r₂ :=
  Classical.choice (nonempty_unrootJoin_iso_of_treeIso h)

/-- Rooted branch extraction: for any full Steiner topology `G` and any directed edge `p ~ x`,
the induced branch `G.induce (G.bridgeReachSet x p)` rooted at `x` is isomorphic to
`(T.toRootedGraph, T.rootVertex)` for some `T : BinaryTree`. -/
private lemma exists_rootedIso_of_bridgeReachSet {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hG : IsFullSteinerTopology G) :
    ∀ n : ℕ, ∀ x p : V, G.Adj x p → (G.bridgeReachSet x p).ncard ≤ n →
      ∃ (T : BinaryTree) (e : G.induce (G.bridgeReachSet x p) ≃g T.toRootedGraph),
        e ⟨x, G.self_mem_bridgeReachSet x p⟩ = T.rootVertex := by
  classical
  intro n
  induction n with
  | zero =>
    intro x p _ h0
    have hpos : 0 < (G.bridgeReachSet x p).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, G.self_mem_bridgeReachSet x p⟩
    omega
  | succ n ih =>
    intro x p hxp hcard
    let B : Set V := G.bridgeReachSet x p
    rcases hG.2 x with hdeg1 | hdeg3
    · have hN_eq : G.neighborSet x = {p} := by
        ext z
        rw [_root_.SimpleGraph.mem_neighborSet, ← G.mem_neighborFinset x z,
          Set.mem_singleton_iff]
        have hc1 : (G.neighborFinset x).card = 1 := by
          rwa [_root_.SimpleGraph.card_neighborFinset_eq_degree]
        exact ⟨fun hz ↦ Finset.card_le_one_iff.mp hc1.le hz ((G.mem_neighborFinset _ _).mpr hxp),
          fun hz ↦ hz ▸ (G.mem_neighborFinset _ _).mpr hxp⟩
      have hB_eq : B = {x} := by
        have hd := hG.1.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxp
        simpa [B, hN_eq] using hd
      refine ⟨.leaf,
        { toEquiv :=
            { toFun := fun _ ↦ ()
              invFun := fun _ ↦ ⟨x, G.self_mem_bridgeReachSet x p⟩
              left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp (hB_eq ▸ hz)).symm
              right_inv := fun u ↦ by cases u; rfl }
          map_rel_iff' := by
            rintro ⟨a, ha⟩ ⟨b, hb⟩
            have ha' : a = x := Set.mem_singleton_iff.mp (hB_eq ▸ ha)
            have hb' : b = x := Set.mem_singleton_iff.mp (hB_eq ▸ hb)
            subst ha' hb'
            simp }, rfl⟩
    · have hc3 : (G.neighborFinset x).card = 3 := by
        rwa [_root_.SimpleGraph.card_neighborFinset_eq_degree]
      have her_card : ((G.neighborFinset x).erase p).card = 2 := by
        have := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr hxp)
        omega
      obtain ⟨c₁, c₂, hc₁₂, her_eq⟩ := Finset.card_eq_two.mp her_card
      have hc₁_er : c₁ ∈ (G.neighborFinset x).erase p :=
        her_eq ▸ Finset.mem_insert_self c₁ {c₂}
      have hc₂_er : c₂ ∈ (G.neighborFinset x).erase p :=
        her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
      have hxc₁ : G.Adj x c₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hc₁_er).2
      have hxc₂ : G.Adj x c₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hc₂_er).2
      have hN_sdiff : G.neighborSet x \ {p} = {c₁, c₂} := by
        ext z
        rw [Set.mem_sdiff, _root_.SimpleGraph.mem_neighborSet, ← G.mem_neighborFinset x z,
          Set.mem_singleton_iff, and_comm, ← Finset.mem_erase, her_eq]
        simp
      let B₁ : Set V := G.bridgeReachSet c₁ x
      let B₂ : Set V := G.bridgeReachSet c₂ x
      have hB_decomp : B = insert x (B₁ ∪ B₂) := by
        have h := hG.1.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxp
        rw [hN_sdiff, Set.biUnion_insert, Set.biUnion_singleton] at h
        exact h
      have hdisj₁₂ : Disjoint B₁ B₂ :=
        hG.1.pairwise_disjoint_bridgeReachSet_neighborSet x
          (i := ⟨c₁, hxc₁⟩) (j := ⟨c₂, hxc₂⟩) (fun h ↦ hc₁₂ (congrArg Subtype.val h))
      have hx_not₁ : x ∉ B₁ :=
        Set.disjoint_left.mp (hG.1.isBridge_of_adj hxc₁).disjoint_bridgeReachSet
          (G.self_mem_bridgeReachSet x c₁)
      have hx_not₂ : x ∉ B₂ :=
        Set.disjoint_left.mp (hG.1.isBridge_of_adj hxc₂).disjoint_bridgeReachSet
          (G.self_mem_bridgeReachSet x c₂)
      have hB_card : B.ncard = 1 + B₁.ncard + B₂.ncard := by
        rw [hB_decomp, Set.ncard_insert_of_notMem (fun h ↦ Or.elim h hx_not₁ hx_not₂)
            (Set.toFinite _),
          Set.ncard_union_eq hdisj₁₂ (Set.toFinite _) (Set.toFinite _)]
        omega
      dsimp only [B, B₁, B₂] at hB_card
      obtain ⟨T₁, e₁, he₁_root⟩ := ih c₁ x hxc₁.symm (by omega)
      obtain ⟨T₂, e₂, he₂_root⟩ := ih c₂ x hxc₂.symm (by omega)
      have hsub₁ : B₁ ⊆ B := fun z hz ↦ hB_decomp ▸ Or.inr (Or.inl hz)
      have hsub₂ : B₂ ⊆ B := fun z hz ↦ hB_decomp ▸ Or.inr (Or.inr hz)
      let φ : ↥B ≃ (BinaryTree.node T₁ T₂).Vertices :=
        { toFun := fun ⟨z, hz⟩ ↦
            if hzx : z = x then .inl ()
            else if hz1 : z ∈ B₁ then .inr (.inl (e₁ ⟨z, hz1⟩))
            else .inr (.inr (e₂ ⟨z, by
              rcases hB_decomp ▸ hz with rfl | h1 | h2
              · exact (hzx rfl).elim
              · exact (hz1 h1).elim
              · exact h2⟩))
          invFun := fun w ↦ match w with
            | .inl _ => ⟨x, G.self_mem_bridgeReachSet x p⟩
            | .inr (.inl u₁) => ⟨(e₁.symm u₁).val, hsub₁ (e₁.symm u₁).property⟩
            | .inr (.inr u₂) => ⟨(e₂.symm u₂).val, hsub₂ (e₂.symm u₂).property⟩
          left_inv := fun ⟨z, hz⟩ ↦ by
            dsimp
            split_ifs with hzx hz1
            · exact Subtype.ext hzx.symm
            · simp
            · simp
          right_inv := fun w ↦ by
            rcases w with u | (u₁ | u₂)
            · cases u; simp
            · have h1 : (e₁.symm u₁).val ∈ B₁ := (e₁.symm u₁).property
              have hnx : (e₁.symm u₁).val ≠ x := fun h ↦ hx_not₁ (h ▸ h1)
              simp [hnx, h1]
            · have h2 : (e₂.symm u₂).val ∈ B₂ := (e₂.symm u₂).property
              have hnx : (e₂.symm u₂).val ≠ x := fun h ↦ hx_not₂ (h ▸ h2)
              have hn1 : (e₂.symm u₂).val ∉ B₁ := Set.disjoint_right.mp hdisj₁₂ h2
              simp [hnx, hn1] }
      -- Check no edges directly between B₁ and B₂ in G, and only c₁ / c₂ connect to x
      have hno_cross : ∀ u ∈ B₁, ∀ v ∈ B₂, ¬ G.Adj u v := by
        intro u hu v hv huv
        have hne_xc₁ : s(u, v) ≠ s(c₁, x) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hx_not₂ hv
          · exact hx_not₁ hu
        have hdel : (G.deleteEdges {s(c₁, x)}).Adj u v := by
          rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨huv, hne_xc₁⟩
        exact Set.disjoint_left.mp hdisj₁₂ (hu.trans hdel.reachable) hv
      have hx_B₁_iff : ∀ u : ↥B₁, G.Adj x u.val ↔ u.val = c₁ := by
        intro ⟨u, hu⟩
        refine ⟨fun hxu ↦ ?_, fun h ↦ h ▸ hxc₁⟩
        have hmem_N : u ∈ G.neighborSet x \ {p} :=
          ⟨hxu, fun hup ↦
            Set.disjoint_left.mp (hG.1.isBridge_of_adj hxp).disjoint_bridgeReachSet
              (hsub₁ (hup ▸ hu)) (G.self_mem_bridgeReachSet p x)⟩
        rw [hN_sdiff] at hmem_N
        rcases hmem_N with rfl | rfl
        · rfl
        · exact (Set.disjoint_left.mp hdisj₁₂ hu (G.self_mem_bridgeReachSet u x)).elim
      have hx_B₂_iff : ∀ v : ↥B₂, G.Adj x v.val ↔ v.val = c₂ := by
        intro ⟨v, hv⟩
        refine ⟨fun hxv ↦ ?_, fun h ↦ h ▸ hxc₂⟩
        have hmem_N : v ∈ G.neighborSet x \ {p} :=
          ⟨hxv, fun hvp ↦
            Set.disjoint_left.mp (hG.1.isBridge_of_adj hxp).disjoint_bridgeReachSet
              (hsub₂ (hvp ▸ hv)) (G.self_mem_bridgeReachSet p x)⟩
        rw [hN_sdiff] at hmem_N
        rcases hmem_N with rfl | rfl
        · exact (Set.disjoint_left.mp hdisj₁₂ (G.self_mem_bridgeReachSet v x) hv).elim
        · rfl
      let e_inv : (BinaryTree.node T₁ T₂).toRootedGraph ≃g G.induce B :=
        { toEquiv := φ.symm
          map_rel_iff' := by
            intro a b
            rcases a with u_a | (u₁ | u₂) <;> rcases b with u_b | (v₁ | v₂)
            · simp [φ]
            · cases u_a
              simp only [BinaryTree.toRootedGraph_node_adj_inl_inr_inl]
              change G.Adj x (e₁.symm v₁).val ↔ v₁ = T₁.rootVertex
              rw [hx_B₁_iff (e₁.symm v₁), ← he₁_root]
              refine ⟨fun h ↦ ?_,
                fun h ↦ congrArg (fun u ↦ (e₁.symm u).val) h |>.trans (by simp)⟩
              have hsub_eq : e₁.symm v₁ = ⟨c₁, G.self_mem_bridgeReachSet c₁ x⟩ := Subtype.ext h
              simpa using congrArg e₁ hsub_eq
            · cases u_a
              simp only [BinaryTree.toRootedGraph_node_adj_inl_inr_inr]
              change G.Adj x (e₂.symm v₂).val ↔ v₂ = T₂.rootVertex
              rw [hx_B₂_iff (e₂.symm v₂), ← he₂_root]
              refine ⟨fun h ↦ ?_,
                fun h ↦ congrArg (fun u ↦ (e₂.symm u).val) h |>.trans (by simp)⟩
              have hsub_eq : e₂.symm v₂ = ⟨c₂, G.self_mem_bridgeReachSet c₂ x⟩ := Subtype.ext h
              simpa using congrArg e₂ hsub_eq
            · cases u_b
              simp only [BinaryTree.toRootedGraph_node_adj_inr_inl_inl]
              change G.Adj (e₁.symm u₁).val x ↔ u₁ = T₁.rootVertex
              rw [G.adj_comm, hx_B₁_iff (e₁.symm u₁), ← he₁_root]
              refine ⟨fun h ↦ ?_,
                fun h ↦ congrArg (fun u ↦ (e₁.symm u).val) h |>.trans (by simp)⟩
              have hsub_eq : e₁.symm u₁ = ⟨c₁, G.self_mem_bridgeReachSet c₁ x⟩ := Subtype.ext h
              simpa using congrArg e₁ hsub_eq
            · simpa [φ] using e₁.symm.map_rel_iff
            · simp [φ, hno_cross _ (e₁.symm u₁).property _ (e₂.symm v₂).property]
            · cases u_b
              simp only [BinaryTree.toRootedGraph_node_adj_inr_inr_inl]
              change G.Adj (e₂.symm u₂).val x ↔ u₂ = T₂.rootVertex
              rw [G.adj_comm, hx_B₂_iff (e₂.symm u₂), ← he₂_root]
              refine ⟨fun h ↦ ?_,
                fun h ↦ congrArg (fun u ↦ (e₂.symm u).val) h |>.trans (by simp)⟩
              have hsub_eq : e₂.symm u₂ = ⟨c₂, G.self_mem_bridgeReachSet c₂ x⟩ := Subtype.ext h
              simpa using congrArg e₂ hsub_eq
            · simp only [φ, Equiv.coe_fn_symm_mk, _root_.SimpleGraph.induce_adj,
                BinaryTree.toRootedGraph_node_adj_inr_inr_inr_inl, iff_false]
              exact fun h ↦ hno_cross _ (e₁.symm v₁).property _ (e₂.symm u₂).property h.symm
            · simpa [φ] using e₂.symm.map_rel_iff }
      refine ⟨.node T₁ T₂, e_inv.symm, ?_⟩
      change φ ⟨x, G.self_mem_bridgeReachSet x p⟩ = .inl ()
      simp [φ]

/-- Splitting any finite `{1, 3}`-tree `G` across any edge `x ~ y` yields an explicit graph
isomorphism `G ≃g BinaryTree.unrootJoin T_L T_R` mapping `G.bridgeReachSet x y` onto `Sum.inl` and
`G.bridgeReachSet y x` onto `Sum.inr`. -/
theorem exists_iso_unrootJoin_of_adj {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hG : IsFullSteinerTopology G) {x y : V} (hxy : G.Adj x y) :
    ∃ (T_L T_R : BinaryTree) (e : G ≃g BinaryTree.unrootJoin T_L T_R),
      e x = .inl T_L.rootVertex ∧ e y = .inr T_R.rootVertex ∧
      (∀ z : V, z ∈ G.bridgeReachSet x y ↔ ∃ u : T_L.Vertices, e z = .inl u) ∧
      (∀ z : V, z ∈ G.bridgeReachSet y x ↔ ∃ w : T_R.Vertices, e z = .inr w) := by
  classical
  let B_L : Set V := G.bridgeReachSet x y
  let B_R : Set V := G.bridgeReachSet y x
  have hbr := hG.1.isBridge_of_adj hxy
  have hdisj : Disjoint B_L B_R := hbr.disjoint_bridgeReachSet
  have hunion : ∀ z : V, z ∈ B_L ∨ z ∈ B_R := fun z ↦ by
    by_cases hz : z ∈ B_L
    · exact Or.inl hz
    · exact Or.inr ((hG.1.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr z).mpr hz)
  obtain ⟨T_L, e_L, he_L_root⟩ :=
    exists_rootedIso_of_bridgeReachSet hG B_L.ncard x y hxy le_rfl
  obtain ⟨T_R, e_R, he_R_root⟩ :=
    exists_rootedIso_of_bridgeReachSet hG B_R.ncard y x hxy.symm le_rfl
  let φ : V ≃ T_L.Vertices ⊕ T_R.Vertices :=
    { toFun := fun z ↦
        if hz : z ∈ B_L then .inl (e_L ⟨z, hz⟩)
        else .inr (e_R ⟨z, (hunion z).resolve_left hz⟩)
      invFun := fun w ↦ match w with
        | .inl u => (e_L.symm u).val
        | .inr v => (e_R.symm v).val
      left_inv := fun z ↦ by
        dsimp
        split_ifs with hz <;> simp
      right_inv := fun w ↦ by
        cases w with
        | inl u =>
          have h1 : (e_L.symm u).val ∈ B_L := (e_L.symm u).property
          simp [h1]
        | inr v =>
          have h2 : (e_R.symm v).val ∈ B_R := (e_R.symm v).property
          have hn1 : (e_R.symm v).val ∉ B_L := Set.disjoint_right.mp hdisj h2
          simp [hn1] }
  have hcross_iff : ∀ (u : ↥B_L) (v : ↥B_R), G.Adj u.val v.val ↔ u.val = x ∧ v.val = y := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    constructor
    · intro huv
      by_contra hne
      have hne_sym : s(u, v) ≠ s(x, y) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne ⟨h1, h2⟩
        · rw [h1] at hu
          exact Set.disjoint_left.mp hdisj hu (G.self_mem_bridgeReachSet y x)
      have hdel : (G.deleteEdges {s(x, y)}).Adj u v := by
        rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨huv, hne_sym⟩
      exact Set.disjoint_left.mp hdisj (hu.trans hdel.reachable) hv
    · rintro ⟨hu_eq, hv_eq⟩
      dsimp at hu_eq hv_eq ⊢
      rw [hu_eq, hv_eq]
      exact hxy
  let e_inv : BinaryTree.unrootJoin T_L T_R ≃g G :=
    { toEquiv := φ.symm
      map_rel_iff' := by
        intro a b
        cases a with
        | inl u₁ =>
          cases b with
          | inl u₂ => simpa [φ] using e_L.symm.map_rel_iff
          | inr v₂ =>
            simp only [BinaryTree.unrootJoin_adj_inl_inr]
            change G.Adj (e_L.symm u₁).val (e_R.symm v₂).val ↔
              u₁ = T_L.rootVertex ∧ v₂ = T_R.rootVertex
            rw [hcross_iff (e_L.symm u₁) (e_R.symm v₂), ← he_L_root, ← he_R_root]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩,
              fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun u ↦ (e_L.symm u).val) h1 |>.trans (by simp),
                congrArg (fun v ↦ (e_R.symm v).val) h2 |>.trans (by simp)⟩⟩
            · have hsub1 : e_L.symm u₁ = ⟨x, G.self_mem_bridgeReachSet x y⟩ := Subtype.ext h1
              simpa using congrArg e_L hsub1
            · have hsub2 : e_R.symm v₂ = ⟨y, G.self_mem_bridgeReachSet y x⟩ := Subtype.ext h2
              simpa using congrArg e_R hsub2
        | inr v₁ =>
          cases b with
          | inl u₂ =>
            simp only [BinaryTree.unrootJoin_adj_inr_inl]
            change G.Adj (e_R.symm v₁).val (e_L.symm u₂).val ↔
              u₂ = T_L.rootVertex ∧ v₁ = T_R.rootVertex
            rw [G.adj_comm, hcross_iff (e_L.symm u₂) (e_R.symm v₁), ← he_L_root, ← he_R_root]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩,
              fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun u ↦ (e_L.symm u).val) h1 |>.trans (by simp),
                congrArg (fun v ↦ (e_R.symm v).val) h2 |>.trans (by simp)⟩⟩
            · have hsub1 : e_L.symm u₂ = ⟨x, G.self_mem_bridgeReachSet x y⟩ := Subtype.ext h1
              simpa using congrArg e_L hsub1
            · have hsub2 : e_R.symm v₁ = ⟨y, G.self_mem_bridgeReachSet y x⟩ := Subtype.ext h2
              simpa using congrArg e_R hsub2
          | inr v₂ => simpa [φ] using e_R.symm.map_rel_iff }
  let e : G ≃g BinaryTree.unrootJoin T_L T_R := e_inv.symm
  have hx_in : x ∈ B_L := G.self_mem_bridgeReachSet x y
  have hy_not : y ∉ B_L := Set.disjoint_right.mp hdisj (G.self_mem_bridgeReachSet y x)
  refine ⟨T_L, T_R, e, ?_, ?_, ?_, ?_⟩
  · change φ x = .inl T_L.rootVertex
    simp [φ, hx_in, he_L_root]
  · change φ y = .inr T_R.rootVertex
    simp [φ, hy_not, he_R_root]
  · intro z
    change z ∈ B_L ↔ ∃ u, φ z = .inl u
    by_cases hz : z ∈ B_L <;> simp [φ, hz]
  · intro z
    change z ∈ B_R ↔ ∃ w, φ z = .inr w
    by_cases hz : z ∈ B_L
    · have hnot : z ∉ B_R := Set.disjoint_left.mp hdisj hz
      simp [φ, hz, hnot]
    · have hin : z ∈ B_R := (hunion z).resolve_left hz
      simp [φ, hz, hin]

/-! ### 4. Wiener Index, Terminal Wiener Index, and Leaf Edge-Cut Formula -/

private lemma even_double_sum_dist {V : Type*} (G : _root_.SimpleGraph V) (S : Finset V) :
    2 ∣ ∑ u ∈ S, ∑ v ∈ S, G.dist u v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, G.dist_self, zero_add]
    have hrest : ∑ u ∈ s, ∑ v ∈ insert a s, G.dist u v =
        (∑ u ∈ s, G.dist a u) + ∑ u ∈ s, ∑ v ∈ s, G.dist u v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_insert ha, _root_.SimpleGraph.dist_comm]
    rw [hrest, ← add_assoc, ← Nat.two_mul]
    exact dvd_add (dvd_mul_right 2 _) ih

/-- The Wiener index `W(G)` of a finite simple graph `G`: half the ordered double sum of
shortest-path distances over all vertex pairs. -/
noncomputable def wienerIndex {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : ℕ :=
  (∑ u : V, ∑ v : V, G.dist u v) / 2

/-- Twice `wienerIndex G` equals the ordered double distance sum over all vertex pairs. -/
theorem two_mul_wienerIndex_eq_sum {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    2 * wienerIndex G = ∑ u : V, ∑ v : V, G.dist u v :=
  Nat.mul_div_cancel' (even_double_sum_dist G Finset.univ)

/-- The terminal Wiener index `Γ(G)` of a finite simple graph `G`: half the ordered double sum of
shortest-path distances over all pairs of degree-`1` leaf vertices. -/
noncomputable def terminalWienerIndex {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : ℕ := by
  classical exact (∑ u ∈ leafFinset G, ∑ v ∈ leafFinset G, G.dist u v) / 2

/-- Twice `terminalWienerIndex G` equals the ordered double distance sum over `leafFinset G`. -/
theorem two_mul_terminalWienerIndex_eq_sum {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    2 * terminalWienerIndex G =
      (by classical exact ∑ u ∈ leafFinset G, ∑ v ∈ leafFinset G, G.dist u v) := by
  classical
  exact Nat.mul_div_cancel' (even_double_sum_dist G (leafFinset G))

/-- Number of leaves of `G` lying in the bridge reachability branch `G.bridgeReachSet u v`. -/
noncomputable def leafBranchCount {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (u v : V) : ℕ :=
  (leafSet G ∩ G.bridgeReachSet u v).ncard

/-- `Set.ncard` characterization of `leafBranchCount`. -/
theorem leafBranchCount_eq_ncard {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (u v : V) :
    leafBranchCount G u v = (leafSet G ∩ G.bridgeReachSet u v).ncard := by
  rfl

/-- Symmetric edge-cut leaf product `|ℓ(C_u)| * |ℓ(C_v)|` on `Sym2 V`. -/
noncomputable def edgeLeafCutProd {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ leafBranchCount G u v * leafBranchCount G v u,
    fun _ _ ↦ Nat.mul_comm _ _⟩ e

@[simp]
theorem edgeLeafCutProd_mk {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (u v : V) :
    edgeLeafCutProd G s(u, v) = leafBranchCount G u v * leafBranchCount G v u := by
  rfl

/-- In any tree `G`, the distance `G.dist x y` between two vertices equals the number of edges
`e = s(u, v) ∈ G.edgeFinset` separating `x` and `y` across `G.bridgeReachSet`. -/
private lemma dist_eq_card_separating_edges {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hG : G.IsTree) (x y : V) :
    G.dist x y = (by
      classical exact (G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦
          (x ∈ G.bridgeReachSet u v ∧ y ∈ G.bridgeReachSet v u) ∨
          (x ∈ G.bridgeReachSet v u ∧ y ∈ G.bridgeReachSet u v),
          fun _ _ ↦ propext or_comm⟩ e).card) := by
  classical
  let sepPred (z w : V) (e : Sym2 V) : Prop :=
    Sym2.lift ⟨fun u v ↦
      (z ∈ G.bridgeReachSet u v ∧ w ∈ G.bridgeReachSet v u) ∨
      (z ∈ G.bridgeReachSet v u ∧ w ∈ G.bridgeReachSet u v),
      fun _ _ ↦ propext or_comm⟩ e
  rw [← hG.uniquePath_length_eq_dist x y]
  have hpath : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
      p.length = (G.edgeFinset.filter (sepPred a b)).card := by
    intro a b p hp_path
    induction p with
    | nil =>
      rename_i a₀
      have hempty : G.edgeFinset.filter (sepPred a₀ a₀) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he hsep
        rw [_root_.SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ u v =>
        rw [_root_.SimpleGraph.mem_edgeSet] at he
        have hbr := hG.isBridge_of_adj he
        rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet h1 h2
        · exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet h2 h1
      rw [hempty, Finset.card_empty]; rfl
    | @cons a b c hab q ih =>
      have hq_path : q.IsPath := hp_path.of_cons
      have ha_not_q : a ∉ q.support :=
        ((_root_.SimpleGraph.Walk.cons_isPath_iff hab q).mp hp_path).2
      have hq_no_ab : s(a, b) ∉ q.edges := fun hmem ↦
        ha_not_q (_root_.SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmem)
      have hc_in_ba : c ∈ G.bridgeReachSet b a :=
        ⟨q.toDeleteEdges {s(b, a)} fun e he hsingle ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_swap] at hsingle
          exact hq_no_ab (hsingle ▸ he)⟩
      have ha_in_ab : a ∈ G.bridgeReachSet a b := G.self_mem_bridgeReachSet a b
      have hsame_side : ∀ {u v : V}, G.Adj u v → s(u, v) ≠ s(a, b) →
          (a ∈ G.bridgeReachSet u v ↔ b ∈ G.bridgeReachSet u v) ∧
          (a ∈ G.bridgeReachSet v u ↔ b ∈ G.bridgeReachSet v u) := by
        intro u v _ hne
        have hdel_uv : (G.deleteEdges {s(u, v)}).Adj a b := by
          rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hab, hne.symm⟩
        have hdel_vu : (G.deleteEdges {s(v, u)}).Adj a b := by
          rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
            Sym2.eq_swap (a := v) (b := u)]
          exact ⟨hab, hne.symm⟩
        exact ⟨⟨fun ha ↦ ha.trans hdel_uv.reachable, fun hb ↦ hb.trans hdel_uv.symm.reachable⟩,
          ⟨fun ha ↦ ha.trans hdel_vu.reachable, fun hb ↦ hb.trans hdel_vu.symm.reachable⟩⟩
      have hfilter_eq : G.edgeFinset.filter (sepPred a c) =
          insert s(a, b) (G.edgeFinset.filter (sepPred b c)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases he_ab : e = s(a, b)
        · subst he_ab
          have hab_mem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hab
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hab_mem, Or.inl ⟨ha_in_ab, hc_in_ba⟩⟩⟩
        · simp only [he_ab, false_or]
          refine and_congr_right fun he_G ↦ ?_
          rw [_root_.SimpleGraph.mem_edgeFinset] at he_G
          induction e using Sym2.ind with | _ u v =>
          rw [_root_.SimpleGraph.mem_edgeSet] at he_G
          obtain ⟨h1, h2⟩ := hsame_side he_G he_ab
          dsimp [sepPred]
          rw [h1, h2]
      have hab_not_bc : s(a, b) ∉ G.edgeFinset.filter (sepPred b c) := by
        simp only [Finset.mem_filter, not_and]
        intro _ hsep
        have hb_in_ba : b ∈ G.bridgeReachSet b a := G.self_mem_bridgeReachSet b a
        have hbr := hG.isBridge_of_adj hab
        rcases hsep with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet h1 hb_in_ba
        · exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet h2 hc_in_ba
      rw [_root_.SimpleGraph.Walk.length_cons, ih hq_path, hfilter_eq,
        Finset.card_insert_of_notMem hab_not_bc]
  exact hpath (hG.uniquePath x y) (hG.uniquePath_isPath x y)

/-- **Terminal Wiener Index Leaf Edge-Cut Formula**: on any finite tree `G`, the terminal Wiener
index equals the sum over all edges `e = s(u, v)` of the product of leaf counts in the two bridge
components `(C_u, C_v)`. -/
theorem terminalWienerIndex_eq_sum_leaf_edge_cuts {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hG : G.IsTree) :
    terminalWienerIndex G =
      (by classical exact ∑ e ∈ G.edgeFinset, edgeLeafCutProd G e) := by
  classical
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_terminalWienerIndex_eq_sum G]
  let sepPred (x y : V) (e : Sym2 V) : Prop :=
    Sym2.lift ⟨fun u v ↦
      (x ∈ G.bridgeReachSet u v ∧ y ∈ G.bridgeReachSet v u) ∨
      (x ∈ G.bridgeReachSet v u ∧ y ∈ G.bridgeReachSet u v),
      fun _ _ ↦ propext or_comm⟩ e
  have hswap : ∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G, G.dist x y =
      ∑ e ∈ G.edgeFinset,
        ∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G, if sepPred x y e then 1 else 0 := by
    calc ∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G, G.dist x y
        = ∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G,
            ∑ e ∈ G.edgeFinset, if sepPred x y e then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [dist_eq_card_separating_edges hG x y, Finset.card_filter]
      _ = ∑ x ∈ leafFinset G, ∑ e ∈ G.edgeFinset,
            ∑ y ∈ leafFinset G, if sepPred x y e then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, ∑ x ∈ leafFinset G,
            ∑ y ∈ leafFinset G, if sepPred x y e then 1 else 0 := Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [_root_.SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    rw [_root_.SimpleGraph.mem_edgeSet] at he
    have hbr := hG.isBridge_of_adj he
    have hdisj := hbr.disjoint_bridgeReachSet
    let LU : Finset V := (leafFinset G).filter (· ∈ G.bridgeReachSet u v)
    let LV : Finset V := (leafFinset G).filter (· ∈ G.bridgeReachSet v u)
    have hLU_card : LU.card = leafBranchCount G u v := by
      have : (LU : Set V) = leafSet G ∩ G.bridgeReachSet u v := by
        ext z; simp [LU]
      rw [leafBranchCount, ← this, Set.ncard_coe_finset]
    have hLV_card : LV.card = leafBranchCount G v u := by
      have : (LV : Set V) = leafSet G ∩ G.bridgeReachSet v u := by
        ext z; simp [LV]
      rw [leafBranchCount, ← this, Set.ncard_coe_finset]
    have hmem_LU : ∀ z ∈ leafFinset G, z ∈ LU ↔ z ∈ G.bridgeReachSet u v :=
      fun z hz ↦ by simp [LU, hz]
    have hmem_LV : ∀ z ∈ leafFinset G, z ∈ LV ↔ z ∈ G.bridgeReachSet v u :=
      fun z hz ↦ by simp [LV, hz]
    have hsplit_xy : ∀ x ∈ leafFinset G, ∀ y ∈ leafFinset G,
        (if sepPred x y s(u, v) then 1 else 0) =
          (if x ∈ LU ∧ y ∈ LV then 1 else 0) + (if x ∈ LV ∧ y ∈ LU then 1 else 0) := by
      intro x hx y hy
      have hsep_iff : sepPred x y s(u, v) ↔
          (x ∈ G.bridgeReachSet u v ∧ y ∈ G.bridgeReachSet v u) ∨
          (x ∈ G.bridgeReachSet v u ∧ y ∈ G.bridgeReachSet u v) := Iff.rfl
      simp only [hsep_iff, hmem_LU x hx, hmem_LV y hy, hmem_LV x hx, hmem_LU y hy]
      have hmut : ¬ ((x ∈ G.bridgeReachSet u v ∧ y ∈ G.bridgeReachSet v u) ∧
          (x ∈ G.bridgeReachSet v u ∧ y ∈ G.bridgeReachSet u v)) := fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦
        Set.disjoint_left.mp hdisj h1 h2
      by_cases h1 : x ∈ G.bridgeReachSet u v ∧ y ∈ G.bridgeReachSet v u
      · have h2 : ¬ (x ∈ G.bridgeReachSet v u ∧ y ∈ G.bridgeReachSet u v) := fun h ↦ hmut ⟨h1, h⟩
        simp only [eq_true h1, eq_false h2, true_or, ↓reduceIte]
      · by_cases h2 : x ∈ G.bridgeReachSet v u ∧ y ∈ G.bridgeReachSet u v
        · simp only [eq_false h1, eq_true h2, false_or, ↓reduceIte, zero_add]
        · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte]
    calc ∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G, (if sepPred x y s(u, v) then 1 else 0)
        = ∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G,
            ((if x ∈ LU ∧ y ∈ LV then 1 else 0) + (if x ∈ LV ∧ y ∈ LU then 1 else 0)) :=
          Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hsplit_xy x hx y hy
      _ = (∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G, if x ∈ LU ∧ y ∈ LV then 1 else 0) +
            (∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G, if x ∈ LV ∧ y ∈ LU then 1 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = LU.card * LV.card + LV.card * LU.card := by
          have hprod : ∀ A B : Finset V, A ⊆ leafFinset G → B ⊆ leafFinset G →
              (∑ x ∈ leafFinset G, ∑ y ∈ leafFinset G, if x ∈ A ∧ y ∈ B then 1 else 0) =
                A.card * B.card := by
            intro A B hA hB
            have : ∀ x ∈ leafFinset G,
                (∑ y ∈ leafFinset G, if x ∈ A ∧ y ∈ B then 1 else 0) =
                  if x ∈ A then B.card else 0 := by
              intro x _
              by_cases hxA : x ∈ A
              · simp [hxA, Finset.inter_eq_right.mpr hB]
              · simp [hxA]
            rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
              add_zero, smul_eq_mul, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]
          rw [hprod LU LV (Finset.filter_subset _ _) (Finset.filter_subset _ _),
            hprod LV LU (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
      _ = 2 * edgeLeafCutProd G s(u, v) := by
          rw [edgeLeafCutProd_mk, hLU_card, hLV_card, Nat.mul_comm (leafBranchCount G v u),
            ← Nat.two_mul]

/-! ### 5. Private Non-Vacuity Witness -/

private theorem nonvacuity_good_binary_five :
    ∃ t : BinaryTree, t.IsGoodBinary 3 ∧ t.leafCount = 5 ∧
      IsFullSteinerTopology t.toUnrootedGraph := by
  refine ⟨BinaryTree.goodBinaryOfLeaves 2 5,
    BinaryTree.isGoodBinary_goodBinaryOfLeaves (by decide) (by decide),
    BinaryTree.leafCount_goodBinaryOfLeaves (by decide) (by decide), ?_⟩
  apply isFullSteinerTopology_toUnrootedGraph
  intro h
  have := congrArg BinaryTree.leafCount h
  rw [BinaryTree.leafCount_goodBinaryOfLeaves (by decide) (by decide)] at this
  exact absurd this (by decide)

end SimpleGraph

end PaperLib
