/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Trémaux Spanning Trees and Erdős–Gyárfás–Kohayakawa Star Partitions

This module develops two closely linked structural tools for finite connected simple graphs:

1. **Trémaux (depth-first search) spanning trees (`SimpleGraph.IsTremauxTree`,
   `SimpleGraph.Connected.exists_isTremauxTree`)**: spanning trees `T ≤ G` rooted at a vertex `u`
   in which every edge of `G` joins an ancestor–descendant pair of `(T, u)`, equivalently having no
   cross-edges between distinct subtrees. Every finite connected simple graph admits a Trémaux
   spanning tree rooted at any chosen vertex.
2. **Induced stars and Erdős–Gyárfás–Kohayakawa rooted star partitions
   (`SimpleGraph.IsInducedStar`, `SimpleGraph.Connected.exists_star_partition_rooted`)**: induced
   star vertex subsets of cardinality at least `2` (built directly on `SimpleGraph.IsStar`), their
   center-adjacency characterization, and the theorem that every finite connected graph can be
   partitioned into pairwise-disjoint induced stars together with at most the singleton `{u}` of a
   prescribed root `u`.
3. **Edge-count lower bounds (`SimpleGraph.card_sub_one_le_two_mul_sum_star_card_sub_one`,
   `SimpleGraph.card_le_two_mul_sum_star_card_sub_one_of_not_singleton_or_large`)**: exact vertex
   counting bounds relating `Fintype.card V` to the total edge count `∑ P ∈ F, (P.card - 1)` of a
   rooted star partition.
4. **Concrete nontrivial witnesses**: positive and negative witnesses on `Fin 3` and `Fin 4`
   separating Trémaux trees from arbitrary spanning trees (using the same `pathGraph 3` of `⊤` at
   two different roots) and separating induced stars from triangles, longer paths, and singletons.

## Main declarations

- `SimpleGraph.IsTremauxTree`, `SimpleGraph.isTremauxTree_def`, `SimpleGraph.isTremauxTree_iff`,
  `SimpleGraph.IsTremauxTree.le`, `SimpleGraph.IsTremauxTree.isTree`,
  `SimpleGraph.IsTremauxTree.ancestor_or_ancestor`,
  `SimpleGraph.IsTremauxTree.not_adj_of_isChild_ne`,
  `SimpleGraph.Connected.exists_isTremauxTree`
- `SimpleGraph.IsInducedStar`, `SimpleGraph.isInducedStar_def`, `SimpleGraph.isInducedStar_iff`,
  `SimpleGraph.IsInducedStar.isStar_induce`, `SimpleGraph.IsInducedStar.two_le_card`,
  `SimpleGraph.isInducedStar_iff_exists_center`, `SimpleGraph.isInducedStar_pair_iff`,
  `SimpleGraph.Connected.exists_star_partition_rooted`
- `SimpleGraph.card_sub_one_le_two_mul_sum_star_card_sub_one`,
  `SimpleGraph.card_le_two_mul_sum_star_card_sub_one_of_not_singleton_or_large`
- `SimpleGraph.isTremauxTree_top_fin3_pathGraph`,
  `SimpleGraph.not_isTremauxTree_top_fin3_pathGraph_one`,
  `SimpleGraph.isInducedStar_pathGraph_fin3_univ`,
  `SimpleGraph.not_isInducedStar_top_fin3_univ`,
  `SimpleGraph.not_isInducedStar_pathGraph_fin4_univ`,
  `SimpleGraph.not_isInducedStar_singleton_fin3`

## References

* Mathias Weller, Norbert Zeh, *When Many Trees Go to War: On Sets of Phylogenetic Trees With
  Almost No Common Structure*, arXiv:2508.21749 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Trémaux Spanning Trees -/

section TremauxTree

universe u

variable {V : Type u}

/-- A spanning tree `T ≤ G` rooted at `u` is a *Trémaux tree* (depth-first search tree) of `G` if
every edge of `G` joins an ancestor–descendant pair in `(T, u)`. -/
def IsTremauxTree (G : SimpleGraph V) (u : V) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ ∃ hT : T.IsTree, ∀ ⦃x y : V⦄, G.Adj x y → hT.IsAncestor u x y ∨ hT.IsAncestor u y x

/-- Definitional expansion of `SimpleGraph.IsTremauxTree`. -/
lemma isTremauxTree_def (G : SimpleGraph V) (u : V) (T : SimpleGraph V) :
    G.IsTremauxTree u T =
      (T ≤ G ∧ ∃ hT : T.IsTree,
        ∀ ⦃x y : V⦄, G.Adj x y → hT.IsAncestor u x y ∨ hT.IsAncestor u y x) := rfl

/-- Characterization of `SimpleGraph.IsTremauxTree`. -/
@[simp, grind =]
lemma isTremauxTree_iff (G : SimpleGraph V) (u : V) (T : SimpleGraph V) :
    G.IsTremauxTree u T ↔
      T ≤ G ∧ ∃ hT : T.IsTree,
        ∀ ⦃x y : V⦄, G.Adj x y → hT.IsAncestor u x y ∨ hT.IsAncestor u y x := Iff.rfl

/-- A Trémaux tree of `G` is a spanning subgraph of `G`. -/
theorem IsTremauxTree.le {G T : SimpleGraph V} {u : V} (h : G.IsTremauxTree u T) : T ≤ G :=
  h.1

/-- A Trémaux tree of `G` is a tree. -/
theorem IsTremauxTree.isTree {G T : SimpleGraph V} {u : V} (h : G.IsTremauxTree u T) : T.IsTree :=
  h.2.1

/-- Every edge of `G` joins an ancestor and a descendant in a Trémaux tree `(T, u)`. -/
theorem IsTremauxTree.ancestor_or_ancestor {G T : SimpleGraph V} {u : V}
    (h : G.IsTremauxTree u T) ⦃x y : V⦄ (hxy : G.Adj x y) :
    h.isTree.IsAncestor u x y ∨ h.isTree.IsAncestor u y x :=
  h.2.2 hxy

/-- Distinct children of the same parent in a Trémaux tree `(T, u)` are non-adjacent in `G`. -/
theorem IsTremauxTree.not_adj_of_isChild_ne {G T : SimpleGraph V} {u p v₁ v₂ : V}
    (h : G.IsTremauxTree u T) (h₁ : h.isTree.IsChild u p v₁) (h₂ : h.isTree.IsChild u p v₂)
    (hne : v₁ ≠ v₂) : ¬G.Adj v₁ v₂ := by
  intro hadj
  have hlen1 := h₁.vertexLength_eq
  have hlen2 := h₂.vertexLength_eq
  rcases h.ancestor_or_ancestor hadj with h12 | h21
  · have hlt := h.isTree.vertexLength_lt_of_isAncestor_ne h12 hne
    omega
  · have hlt := h.isTree.vertexLength_lt_of_isAncestor_ne h21 hne.symm
    omega

private lemma reachable_induce_ne_of_not_mem_support {G : SimpleGraph V} {u x y : V}
    (q : G.Walk x y) (hq : u ∉ q.support) :
    (G.induce {v : V | v ≠ u}).Reachable
      ⟨x, fun h ↦ hq (h ▸ q.start_mem_support)⟩
      ⟨y, fun h ↦ hq (h ▸ q.end_mem_support)⟩ := by
  induction q with
  | nil => exact Reachable.rfl
  | @cons a b c hab q' ih =>
    have ha : a ≠ u := fun h ↦ hq (by simp [h])
    have hq' : u ∉ q'.support := fun h ↦ hq (by simp [h])
    have hb : b ≠ u := fun h ↦ hq' (h ▸ q'.start_mem_support)
    have hstep : (G.induce {v : V | v ≠ u}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hstep.reachable.trans (ih hq')

private lemma exists_adj_reachable_induce_ne {G : SimpleGraph V} {u x y : V}
    (q : G.Walk x y) (hu : u ∈ q.support) (hy : y ≠ u) :
    ∃ (w : V) (hw : w ≠ u), G.Adj u w ∧
      (G.induce {v : V | v ≠ u}).Reachable ⟨w, hw⟩ ⟨y, hy⟩ := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact (hy hu.symm).elim
  | @cons a b c hab q' ih =>
    by_cases hq' : u ∈ q'.support
    · exact ih hq' hy
    · have hau : a = u := by
        simp only [Walk.support_cons, List.mem_cons] at hu
        exact (hu.resolve_right hq').symm
      have hb : b ≠ u := fun h ↦ hq' (h ▸ q'.start_mem_support)
      exact ⟨b, hb, hau ▸ hab, reachable_induce_ne_of_not_mem_support q' hq'⟩

private lemma connected_induce_compSet {G : SimpleGraph V} {u : V}
    (C : (G.induce {v : V | v ≠ u}).ConnectedComponent) :
    (G.induce {v : V | ∃ hv : v ≠ u,
      (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C}).Connected := by
  let H : SimpleGraph {v : V // v ≠ u} := G.induce {v : V | v ≠ u}
  let compSet : Set V := {v : V | ∃ hv : v ≠ u, H.connectedComponentMk ⟨v, hv⟩ = C}
  obtain ⟨⟨x₀, hx₀⟩, hx₀C⟩ := C.nonempty_supp
  refine @Connected.mk _ (G.induce compSet) (fun a b ↦ ?_) ⟨⟨x₀, hx₀, hx₀C⟩⟩
  obtain ⟨ha_ne, haC⟩ := a.property
  obtain ⟨hb_ne, hbC⟩ := b.property
  obtain ⟨p⟩ := ConnectedComponent.exact (haC.trans hbC.symm)
  suffices ∀ {p₁ p₂ : {v : V // v ≠ u}} (w : H.Walk p₁ p₂)
      (h1 : H.connectedComponentMk p₁ = C) (h2 : H.connectedComponentMk p₂ = C),
      (G.induce compSet).Reachable ⟨p₁.val, p₁.property, h1⟩ ⟨p₂.val, p₂.property, h2⟩ from this p
          haC hbC
  intro p₁ p₂ w
  induction w with
  | nil =>
    intro h1 h2
    exact Reachable.rfl
  | @cons p₁ p₂ p₃ hadj w' ihw =>
    intro h1 h3
    have h2 : H.connectedComponentMk p₂ = C :=
      (ConnectedComponent.sound hadj.reachable).symm.trans h1
    have hstep : (G.induce compSet).Adj ⟨p₁.val, p₁.property, h1⟩ ⟨p₂.val, p₂.property, h2⟩ := hadj
    exact hstep.reachable.trans (ihw h2 h3)

private def graftedTremauxGraph {V : Type u} {G : SimpleGraph V} (u : V)
    (wC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      {v : V // ∃ hv : v ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C})
    (TC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      SimpleGraph {v : V // ∃ hv : v ≠ u,
        (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C}) :
    SimpleGraph V where
  Adj x y :=
    (x = u ∧ ∃ C, y = (wC C).val) ∨
    (y = u ∧ ∃ C, x = (wC C).val) ∨
    ∃ (C : (G.induce {v : V | v ≠ u}).ConnectedComponent)
      (hx : ∃ hv : x ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨x, hv⟩ = C)
      (hy : ∃ hv : y ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨y, hv⟩ = C),
      (TC C).Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm := ⟨by
    rintro x y (h | h | ⟨C, hx, hy, hadj⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨C, hy, hx, hadj.symm⟩)⟩
  loopless := ⟨by
    rintro x (⟨rfl, C, hEq⟩ | ⟨rfl, C, hEq⟩ | ⟨C, hx, _, hadj⟩)
    · exact (wC C).property.1 hEq.symm
    · exact (wC C).property.1 hEq.symm
    · exact (TC C).loopless.irrefl ⟨x, hx⟩ hadj⟩

private lemma graftedTremauxGraph_isTree {V : Type u} {G : SimpleGraph V} (u : V)
    (wC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      {v : V // ∃ hv : v ≠ u, (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C})
    (TC : ∀ C : (G.induce {v : V | v ≠ u}).ConnectedComponent,
      SimpleGraph {v : V // ∃ hv : v ≠ u,
        (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C})
    (hTremC : ∀ C, (G.induce {v : V | ∃ hv : v ≠ u,
      (G.induce {v : V | v ≠ u}).connectedComponentMk ⟨v, hv⟩ = C}).IsTremauxTree (wC C) (TC C)) :
    (graftedTremauxGraph u wC TC).IsTree := by
  classical
  let H : SimpleGraph {v : V // v ≠ u} := G.induce {v : V | v ≠ u}
  let compSet (C : H.ConnectedComponent) : Set V :=
    {v : V | ∃ hv : v ≠ u, H.connectedComponentMk ⟨v, hv⟩ = C}
  let T : SimpleGraph V := graftedTremauxGraph u wC TC
  let homC (C : H.ConnectedComponent) : TC C →g T :=
    ⟨Subtype.val, fun {a b} hab ↦ Or.inr (Or.inr ⟨C, a.property, b.property, hab⟩)⟩
  have hT_conn : T.Connected := by
    have hreach_u : ∀ v : V, T.Reachable u v := fun v ↦ by
      by_cases hv : v = u
      · exact hv ▸ Reachable.rfl
      · let C : H.ConnectedComponent := H.connectedComponentMk ⟨v, hv⟩
        have hadj : T.Adj u (wC C).val := Or.inl ⟨rfl, C, rfl⟩
        exact hadj.reachable.trans
          (((hTremC C).isTree.connected (wC C) ⟨v, hv, rfl⟩).map (homC C))
    exact @Connected.mk _ T (fun a b ↦ (hreach_u a).symm.trans (hreach_u b)) ⟨u⟩
  let height : V → ℕ := fun v ↦
    if hv : v = u then 0
    else (TC (H.connectedComponentMk ⟨v, hv⟩)).dist (wC (H.connectedComponentMk ⟨v, hv⟩))
      ⟨v, hv, rfl⟩ + 1
  have hheight_mem : ∀ (C : H.ConnectedComponent) (a : ↥(compSet C)),
      height a.val = (TC C).dist (wC C) a + 1 := by
    rintro C ⟨v, hv, rfl⟩
    simp only [height, hv, ↓reduceDIte]
  refine ⟨hT_conn, isAcyclic_of_forall_adj_le_eq height fun v x y hvx hvy hle_x hle_y ↦ ?_⟩
  by_cases hv : v = u
  · rw [hv] at hvx hle_x
    simp only [height, ↓reduceDIte, hvx.ne.symm] at hle_x
    omega
  · let C : H.ConnectedComponent := H.connectedComponentMk ⟨v, hv⟩
    have hvC : v ∈ compSet C := ⟨hv, rfl⟩
    have hcomp_eq : ∀ {C' : H.ConnectedComponent}, v ∈ compSet C' → C' = C := fun ⟨_, hC'⟩ ↦
      hC'.symm
    have hstep : ∀ {z : V}, T.Adj v z → height z ≤ height v →
        (⟨v, hvC⟩ = wC C ∧ z = u) ∨
        ∃ hzC : z ∈ compSet C, (hTremC C).isTree.IsChild (wC C) ⟨z, hzC⟩ ⟨v, hvC⟩ := by
      intro z hvz hle_z
      rcases hvz with ⟨hv', _, _⟩ | ⟨rfl, C', hEq⟩ | ⟨C', hvC', hzC', hadj⟩
      · exact (hv hv').elim
      · have hCC' : C' = C := hcomp_eq (hEq ▸ (wC C').property)
        subst hCC'
        exact Or.inl ⟨Subtype.ext hEq, rfl⟩
      · have hCC' : C' = C := hcomp_eq hvC'
        subst hCC'
        have hdist_le : (TC C).dist (wC C) ⟨z, hzC'⟩ ≤ (TC C).dist (wC C) ⟨v, hvC⟩ := by
          have hz_h : height z = (TC C).dist (wC C) ⟨z, hzC'⟩ + 1 := hheight_mem C ⟨z, hzC'⟩
          have hv_h : height v = (TC C).dist (wC C) ⟨v, hvC⟩ + 1 := hheight_mem C ⟨v, hvC⟩
          omega
        rcases ((hTremC C).isTree.adj_iff_isChild_or_isChild (o := wC C)).mp hadj with
          hchild | hpar
        · have hlen := hchild.vertexLength_eq
          rw [vertexLength_def, vertexLength_def] at hlen
          omega
        · exact Or.inr ⟨hzC', hpar⟩
    rcases hstep hvx hle_x with ⟨hvw, rfl⟩ | ⟨hxC, hpar_x⟩ <;>
      rcases hstep hvy hle_y with ⟨_, rfl⟩ | ⟨hyC, hpar_y⟩
    · rfl
    · exact (hpar_y.ne_root hvw).elim
    · exact (hpar_x.ne_root (by assumption)).elim
    · exact congrArg Subtype.val (hpar_x.unique_parent hpar_y)

private theorem exists_isTremauxTree_of_card :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.Connected → ∀ u : V, ∃ T : SimpleGraph V, G.IsTremauxTree u T := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard hG u
    classical
    let H : SimpleGraph {v : V // v ≠ u} := G.induce {v : V | v ≠ u}
    let compSet (C : H.ConnectedComponent) : Set V :=
      {v : V | ∃ hv : v ≠ u, H.connectedComponentMk ⟨v, hv⟩ = C}
    let GC (C : H.ConnectedComponent) : SimpleGraph ↥(compSet C) := G.induce (compSet C)
    have hGC_conn : ∀ C : H.ConnectedComponent, (GC C).Connected :=
      fun C ↦ connected_induce_compSet C
    have hattach_ex : ∀ C : H.ConnectedComponent, ∃ w : ↥(compSet C), G.Adj u w.val := fun C ↦ by
      obtain ⟨⟨x, hx_ne, hxC⟩⟩ := (hGC_conn C).nonempty
      obtain ⟨q⟩ := hG u x
      obtain ⟨w, hw_ne, huw, hreach⟩ :=
        exists_adj_reachable_induce_ne q q.start_mem_support hx_ne
      exact ⟨⟨w, hw_ne, (ConnectedComponent.sound hreach).trans hxC⟩, huw⟩
    let wC (C : H.ConnectedComponent) : ↥(compSet C) := (hattach_ex C).choose
    have hwC_adj : ∀ C : H.ConnectedComponent, G.Adj u (wC C).val :=
      fun C ↦ (hattach_ex C).choose_spec
    have hTC_ex : ∀ C : H.ConnectedComponent,
        ∃ TC : SimpleGraph ↥(compSet C), (GC C).IsTremauxTree (wC C) TC := fun C ↦ by
      have hlt : Fintype.card ↥(compSet C) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (p := fun v : V ↦ v ∈ compSet C) (x := u)
          fun ⟨hu_ne, _⟩ ↦ hu_ne rfl
      exact ih (Fintype.card ↥(compSet C)) hlt rfl (hGC_conn C) (wC C)
    let TC (C : H.ConnectedComponent) : SimpleGraph ↥(compSet C) := (hTC_ex C).choose
    have hTremC : ∀ C : H.ConnectedComponent, (GC C).IsTremauxTree (wC C) (TC C) :=
      fun C ↦ (hTC_ex C).choose_spec
    let T : SimpleGraph V := graftedTremauxGraph u wC TC
    have hT_le : T ≤ G := by
      rintro x y (⟨rfl, C, rfl⟩ | ⟨rfl, C, rfl⟩ | ⟨C, hx, hy, hadj⟩)
      · exact hwC_adj C
      · exact (hwC_adj C).symm
      · exact (hTremC C).le hadj
    have hT_tree : T.IsTree := graftedTremauxGraph_isTree u wC TC hTremC
    let homC (C : H.ConnectedComponent) : TC C →g T :=
      ⟨Subtype.val, fun {a b} hab ↦ Or.inr (Or.inr ⟨C, a.property, b.property, hab⟩)⟩
    have hanc_lift : ∀ (C : H.ConnectedComponent) (a b : ↥(compSet C)),
        (hTremC C).isTree.IsAncestor (wC C) a b → hT_tree.IsAncestor u a.val b.val := by
      intro C a b hab
      let p : (TC C).Walk (wC C) b := (hTremC C).isTree.uniquePath (wC C) b
      let p' : T.Walk (wC C).val b.val := p.map (homC C)
      have hp'_path : p'.IsPath :=
        ((hTremC C).isTree.uniquePath_isPath (wC C) b).map Subtype.val_injective
      have hu_not_mem : u ∉ p'.support := fun hu_mem ↦ by
        rw [Walk.support_map] at hu_mem
        obtain ⟨z, _, hz⟩ := List.mem_map.mp hu_mem
        exact z.property.1 hz
      have hadj_u : T.Adj u (wC C).val := Or.inl ⟨rfl, C, rfl⟩
      let q : T.Walk u b.val := Walk.cons hadj_u p'
      have hq_eq : q = hT_tree.uniquePath u b.val :=
        hT_tree.uniquePath_eq_of_isPath (Walk.IsPath.cons hp'_path hu_not_mem)
      rw [IsTree.isAncestor_def, ← hq_eq, Walk.support_cons]
      refine List.mem_cons_of_mem u ?_
      rw [Walk.support_map]
      exact List.mem_map_of_mem hab
    refine ⟨T, hT_le, hT_tree, fun x y hxy ↦ ?_⟩
    by_cases hx : x = u
    · rw [hx]; exact Or.inl (hT_tree.isAncestor_root u y)
    · by_cases hy : y = u
      · rw [hy]; exact Or.inr (hT_tree.isAncestor_root u x)
      · let C : H.ConnectedComponent := H.connectedComponentMk ⟨x, hx⟩
        have hadjH : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
        have hyC : H.connectedComponentMk ⟨y, hy⟩ = C :=
          (ConnectedComponent.sound hadjH.reachable).symm
        rcases (hTremC C).ancestor_or_ancestor (show (GC C).Adj ⟨x, hx, rfl⟩ ⟨y, hy, hyC⟩ from hxy)
          with h1 | h2
        · exact Or.inl (hanc_lift C ⟨x, hx, rfl⟩ ⟨y, hy, hyC⟩ h1)
        · exact Or.inr (hanc_lift C ⟨y, hy, hyC⟩ ⟨x, hx, rfl⟩ h2)

/-- Every finite connected simple graph admits a Trémaux spanning tree rooted at any chosen
vertex `u`. -/
theorem Connected.exists_isTremauxTree [Finite V] {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    ∃ T : SimpleGraph V, G.IsTremauxTree u T := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_isTremauxTree_of_card (Fintype.card V) rfl hG u

end TremauxTree

/-! ### 2. Induced Stars and Rooted Star Partitions -/

section StarPartition

variable {V : Type*}

/-- A finite vertex subset `P` of `G` forms an *induced star* if the induced subgraph `G[P]` is a
star graph and `P` has at least `2` vertices (equivalently, at least one edge). -/
def IsInducedStar (G : SimpleGraph V) (P : Finset V) : Prop :=
  (G.induce (P : Set V)).IsStar ∧ 2 ≤ P.card

/-- Definitional expansion of `SimpleGraph.IsInducedStar`. -/
lemma isInducedStar_def (G : SimpleGraph V) (P : Finset V) :
    G.IsInducedStar P = ((G.induce (P : Set V)).IsStar ∧ 2 ≤ P.card) := rfl

/-- Characterization of `SimpleGraph.IsInducedStar`. -/
@[simp, grind =]
lemma isInducedStar_iff (G : SimpleGraph V) (P : Finset V) :
    G.IsInducedStar P ↔ (G.induce (P : Set V)).IsStar ∧ 2 ≤ P.card := Iff.rfl

/-- The subgraph induced by an induced star is a star graph. -/
theorem IsInducedStar.isStar_induce {G : SimpleGraph V} {P : Finset V} (h : G.IsInducedStar P) :
    (G.induce (P : Set V)).IsStar := h.1

/-- Every induced star has at least `2` vertices. -/
theorem IsInducedStar.two_le_card {G : SimpleGraph V} {P : Finset V} (h : G.IsInducedStar P) :
    2 ≤ P.card := h.2

/-- A finite vertex subset `P` is an induced star of `G` iff `2 ≤ P.card` and there exists a
center vertex `c ∈ P` whose incident edges within `P` are precisely the edges of `G` inside `P`. -/
theorem isInducedStar_iff_exists_center {G : SimpleGraph V} {P : Finset V} :
    G.IsInducedStar P ↔
      2 ≤ P.card ∧
        ∃ c ∈ P, ∀ x ∈ P, ∀ y ∈ P, G.Adj x y ↔ x ≠ y ∧ (x = c ∨ y = c) := by
  rw [isInducedStar_iff, isStar_iff_exists_center_adj_iff, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    refine ⟨c, hc, fun x hx y hy ↦ ?_⟩
    simpa [Subtype.mk.injEq] using h ⟨x, hx⟩ ⟨y, hy⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨⟨c, hc⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    simpa [Subtype.mk.injEq] using h x hx y hy

/-- A two-element vertex subset `{u, v}` (`u ≠ v`) is an induced star of `G` iff `u` and `v` are
adjacent in `G`. -/
theorem isInducedStar_pair_iff [DecidableEq V] {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    G.IsInducedStar {u, v} ↔ G.Adj u v := by
  rw [isInducedStar_iff_exists_center]
  constructor
  · rintro ⟨_, c, hc, h⟩
    have hc' : c = u ∨ c = v := by simpa using hc
    refine (h u (by simp) v (by simp)).mpr ⟨hne, ?_⟩
    rcases hc' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hadj
    refine ⟨by simp [Finset.card_pair hne], u, by simp, fun x hx y hy ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · simp [hadj, hne]
    · simp [hadj.symm, hne.symm]
    · simp [hne.symm]

private theorem exists_star_partition_of_ancestor_closed
    {G T : SimpleGraph V} {u : V} (hTrem : G.IsTremauxTree u T) :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n → u ∈ S →
      (∀ x ∈ S, ∀ a : V, hTrem.isTree.IsAncestor u a x → a ∈ S) →
      ∃ F : Finset (Finset V),
        (F : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ P ∈ F, P ⊆ S) ∧
        (∀ v ∈ S, ∃ P ∈ F, v ∈ P) ∧
        (∀ P ∈ F, G.IsInducedStar P ∨ P = {u}) := by
  classical
  intro n
  let hT := hTrem.isTree
  induction n with
  | zero =>
    intro S hcard hu _
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  | succ n ih =>
    intro S hcard hu hclosed
    by_cases hsing : ∀ v ∈ S, v = u
    · have hSu : S = {u} := by
        ext v; exact ⟨fun hv ↦ Finset.mem_singleton.mpr (hsing v hv),
          fun hv ↦ (Finset.mem_singleton.mp hv) ▸ hu⟩
      exact ⟨{{u}}, by simp, fun P hP ↦ by rw [Finset.mem_singleton.mp hP, hSu],
        fun v hv ↦ ⟨{u}, by simp, by simp [hsing v hv]⟩,
        fun P hP ↦ Or.inr (Finset.mem_singleton.mp hP)⟩
    · push Not at hsing
      obtain ⟨v₀, hv₀S, hv₀_ne⟩ := hsing
      let I : Finset V := S.filter (fun p ↦ ∃ v ∈ S, hT.IsChild u p v)
      have hI_nonempty : I.Nonempty :=
        ⟨hT.treeParent u v₀, Finset.mem_filter.mpr
          ⟨hclosed v₀ hv₀S (hT.treeParent u v₀) (hT.treeParent_isAncestor hv₀_ne),
            v₀, hv₀S, hT.isChild_treeParent hv₀_ne⟩⟩
      obtain ⟨p, hpI, hp_max⟩ := I.exists_max_image (fun x ↦ T.vertexLength u x) hI_nonempty
      have hpS : p ∈ S := (Finset.mem_filter.mp hpI).1
      obtain ⟨v₁, hv₁S, hpv₁⟩ := (Finset.mem_filter.mp hpI).2
      let C : Finset V := S.filter (fun v ↦ hT.IsChild u p v)
      let P : Finset V := insert p C
      have hp_not_C : p ∉ C := fun h ↦ (Finset.mem_filter.mp h).2.ne rfl
      have hC_nonempty : C.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨hv₁S, hpv₁⟩⟩
      have hP_sub : P ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · exact hpS
        · exact (Finset.mem_filter.mp hxC).1
      have hP_star : G.IsInducedStar P := by
        rw [isInducedStar_iff_exists_center]
        refine ⟨?_, p, Finset.mem_insert_self p C, fun x hx y hy ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem hp_not_C]
          have : 1 ≤ C.card := Finset.card_pos.mpr hC_nonempty
          omega
        · rcases Finset.mem_insert.mp hx with rfl | hxC <;>
            rcases Finset.mem_insert.mp hy with rfl | hyC
          · simp
          · have hcy := (Finset.mem_filter.mp hyC).2
            simp [hTrem.le hcy.adj, hcy.ne]
          · have hcx := (Finset.mem_filter.mp hxC).2
            simp [hTrem.le hcx.adj.symm, hcx.ne.symm]
          · have hcx := (Finset.mem_filter.mp hxC).2
            have hcy := (Finset.mem_filter.mp hyC).2
            constructor
            · intro hxy
              exact (hTrem.not_adj_of_isChild_ne hcx hcy hxy.ne hxy).elim
            · rintro ⟨_, rfl | rfl⟩
              · exact (hp_not_C hxC).elim
              · exact (hp_not_C hyC).elim
      have hC_no_child : ∀ c ∈ C, ∀ w ∈ S, ¬hT.IsChild u c w := by
        intro c hc w hw hcw
        have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
        have hpc : hT.IsChild u p c := (Finset.mem_filter.mp hc).2
        have hcI : c ∈ I := Finset.mem_filter.mpr ⟨hcS, w, hw, hcw⟩
        have hle := hp_max c hcI
        have hlen := hpc.vertexLength_eq
        omega
      have hC_no_strict_desc : ∀ c ∈ C, ∀ x ∈ S, hT.IsAncestor u c x → x = c := by
        intro c hc x hx hcx
        by_contra hne
        obtain ⟨d, ⟨hcd, hdx⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := u) (u := c) (v := x)).mp ⟨hcx, hne⟩
        have hdS : d ∈ S := hclosed x hx d hdx
        exact hC_no_child c hc d hdS hcd
      have hp_desc_mem_P : ∀ x ∈ S, hT.IsAncestor u p x → x ∈ P := by
        intro x hx hpx
        by_cases hxp : x = p
        · exact hxp ▸ Finset.mem_insert_self p C
        · obtain ⟨c, ⟨hpc, hcx⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := u) (u := p) (v := x)).mp ⟨hpx, hxp⟩
          have hcC : c ∈ C := Finset.mem_filter.mpr ⟨hclosed x hx c hcx, hpc⟩
          have hxc : x = c := hC_no_strict_desc c hcC x hx hcx
          exact hxc ▸ Finset.mem_insert_of_mem hcC
      by_cases hpu : p = u
      · have hSP : S = P := by
          refine Finset.Subset.antisymm (fun x hx ↦ hp_desc_mem_P x hx ?_) hP_sub
          rw [hpu]
          exact hT.isAncestor_root u x
        refine ⟨{P}, by simp, ?_, ?_, ?_⟩
        · intro Q hQ
          simp only [Finset.mem_singleton] at hQ
          rw [hQ, hSP]
        · intro v hv
          exact ⟨P, Finset.mem_singleton_self P, hSP ▸ hv⟩
        · intro Q hQ
          simp only [Finset.mem_singleton] at hQ
          exact Or.inl (hQ ▸ hP_star)
      · let S' : Finset V := S \ P
        have hu_not_P : u ∉ P := by
          intro huP
          rcases Finset.mem_insert.mp huP with hup | huC
          · exact hpu hup.symm
          · exact (Finset.mem_filter.mp huC).2.ne_root rfl
        have huS' : u ∈ S' := Finset.mem_sdiff.mpr ⟨hu, hu_not_P⟩
        have hS'_closed : ∀ x ∈ S', ∀ a : V, hT.IsAncestor u a x → a ∈ S' := by
          intro x hxS' a hax
          have hxS : x ∈ S := (Finset.mem_sdiff.mp hxS').1
          have hx_not_P : x ∉ P := (Finset.mem_sdiff.mp hxS').2
          refine Finset.mem_sdiff.mpr ⟨hclosed x hxS a hax, fun haP ↦ hx_not_P ?_⟩
          rcases Finset.mem_insert.mp haP with rfl | haC
          · exact hp_desc_mem_P x hxS hax
          · have hxa : x = a := hC_no_strict_desc a haC x hxS hax
            exact hxa ▸ Finset.mem_insert_of_mem haC
        have hS'_card : S'.card ≤ n := by
          have hlt : S'.card < S.card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
            intro heq
            have hpS' : p ∈ S' := heq ▸ hpS
            exact (Finset.mem_sdiff.mp hpS').2 (Finset.mem_insert_self p C)
          omega
        obtain ⟨F', hdisj', hsub', hcov', hparts'⟩ := ih S' hS'_card huS' hS'_closed
        refine ⟨insert P F', ?_, ?_, ?_, ?_⟩
        · rw [Finset.coe_insert]
          refine hdisj'.insert fun Q hQ _ ↦ ?_
          exact Finset.disjoint_left.mpr fun x hxP hxQ ↦
            (Finset.mem_sdiff.mp (hsub' Q hQ hxQ)).2 hxP
        · intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact hP_sub
          · exact (hsub' Q hQ').trans Finset.sdiff_subset
        · intro v hv
          by_cases hvP : v ∈ P
          · exact ⟨P, Finset.mem_insert_self P F', hvP⟩
          · obtain ⟨Q, hQ', hvQ⟩ := hcov' v (Finset.mem_sdiff.mpr ⟨hv, hvP⟩)
            exact ⟨Q, Finset.mem_insert_of_mem hQ', hvQ⟩
        · intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact Or.inl hP_star
          · exact hparts' Q hQ'

/-- **Erdős–Gyárfás–Kohayakawa Rooted Star Partition**: every finite connected simple graph `G`
with a distinguished root `u` admits a pairwise-disjoint vertex partition into induced stars of
order at least `2`, together with at most the singleton `{u}`. -/
theorem Connected.exists_star_partition_rooted [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    ∃ F : Finset (Finset V),
      (F : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ v : V, ∃ P ∈ F, v ∈ P) ∧
      ∀ P ∈ F, G.IsInducedStar P ∨ P = {u} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hTrem⟩ := hG.exists_isTremauxTree u
  obtain ⟨F, hdisj, _, hcov, hparts⟩ :=
    exists_star_partition_of_ancestor_closed hTrem (Fintype.card V) Finset.univ le_rfl
      (Finset.mem_univ u) (fun _ _ _ _ ↦ Finset.mem_univ _)
  exact ⟨F, hdisj, fun v ↦ hcov v (Finset.mem_univ v), hparts⟩

end StarPartition

/-! ### 3. Edge-Count Lower Bounds -/

section EdgeCountBounds

variable {V : Type*}

private lemma sum_card_eq_card_of_partition [Fintype V] {F : Finset (Finset V)}
    (hdisj : (F : Set (Finset V)).PairwiseDisjoint id)
    (hcov : ∀ v : V, ∃ P ∈ F, v ∈ P) :
    ∑ P ∈ F, P.card = Fintype.card V := by
  classical
  have huniv : F.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hcov v
  rw [← Finset.card_univ, ← huniv, Finset.card_biUnion hdisj]
  rfl

/-- For any vertex partition `F` of a finite graph `G` into induced stars and at most one
singleton `{u}`, the total star edge count `∑ P ∈ F, (P.card - 1)` satisfies
`Fintype.card V - 1 ≤ 2 * ∑ P ∈ F, (P.card - 1)`. -/
theorem card_sub_one_le_two_mul_sum_star_card_sub_one [Fintype V] {G : SimpleGraph V} {u : V}
    {F : Finset (Finset V)}
    (hdisj : (F : Set (Finset V)).PairwiseDisjoint id)
    (hcov : ∀ v : V, ∃ P ∈ F, v ∈ P)
    (hparts : ∀ P ∈ F, G.IsInducedStar P ∨ P = {u}) :
    Fintype.card V - 1 ≤ 2 * ∑ P ∈ F, (P.card - 1) := by
  classical
  have hsum_card : ∑ P ∈ F, P.card = Fintype.card V :=
    sum_card_eq_card_of_partition hdisj hcov
  have hstar_le : ∀ P ∈ F, P ≠ {u} → P.card ≤ 2 * (P.card - 1) := by
    intro P hP hne
    have hcard : 2 ≤ P.card := ((hparts P hP).resolve_right hne).two_le_card
    omega
  by_cases hu : {u} ∈ F
  · have hcard_split :
        ∑ P ∈ F, P.card = 1 + ∑ P ∈ F.erase {u}, P.card := by
      rw [← Finset.add_sum_erase F (fun P ↦ P.card) hu, Finset.card_singleton]
    have hedge_split :
        ∑ P ∈ F, (P.card - 1) = ∑ P ∈ F.erase {u}, (P.card - 1) := by
      rw [← Finset.add_sum_erase F (fun P ↦ P.card - 1) hu, Finset.card_singleton]
      simp
    have hle : ∑ P ∈ F.erase {u}, P.card ≤ ∑ P ∈ F.erase {u}, 2 * (P.card - 1) :=
      Finset.sum_le_sum fun P hP ↦
        hstar_le P (Finset.mem_of_mem_erase hP) (Finset.ne_of_mem_erase hP)
    rw [← Finset.mul_sum] at hle
    rw [hedge_split]
    omega
  · have hle : ∑ P ∈ F, P.card ≤ ∑ P ∈ F, 2 * (P.card - 1) :=
      Finset.sum_le_sum fun P hP ↦ hstar_le P hP (fun hEq ↦ hu (hEq ▸ hP))
    rw [← Finset.mul_sum] at hle
    omega

/-- If a rooted star partition `F` of a finite graph `G` either omits the singleton `{u}` or
contains a star of cardinality at least `3`, then
`Fintype.card V ≤ 2 * ∑ P ∈ F, (P.card - 1)`. -/
theorem card_le_two_mul_sum_star_card_sub_one_of_not_singleton_or_large [Fintype V]
    {G : SimpleGraph V} {u : V} {F : Finset (Finset V)}
    (hdisj : (F : Set (Finset V)).PairwiseDisjoint id)
    (hcov : ∀ v : V, ∃ P ∈ F, v ∈ P)
    (hparts : ∀ P ∈ F, G.IsInducedStar P ∨ P = {u})
    (hcond : {u} ∉ F ∨ ∃ P ∈ F, 3 ≤ P.card) :
    Fintype.card V ≤ 2 * ∑ P ∈ F, (P.card - 1) := by
  classical
  have hsum_card : ∑ P ∈ F, P.card = Fintype.card V :=
    sum_card_eq_card_of_partition hdisj hcov
  have hstar_le : ∀ P ∈ F, P ≠ {u} → P.card ≤ 2 * (P.card - 1) := by
    intro P hP hne
    have hcard : 2 ≤ P.card := ((hparts P hP).resolve_right hne).two_le_card
    omega
  by_cases hu : {u} ∈ F
  · obtain ⟨Q, hQF, hQ3⟩ := hcond.resolve_left (not_not.mpr hu)
    have hQ_ne : Q ≠ {u} := by
      intro hEq
      rw [hEq, Finset.card_singleton] at hQ3
      omega
    have hQ_mem : Q ∈ F.erase {u} := Finset.mem_erase.mpr ⟨hQ_ne, hQF⟩
    have hcard_split :
        ∑ P ∈ F, P.card =
          1 + Q.card + ∑ P ∈ (F.erase {u}).erase Q, P.card := by
      rw [← Finset.add_sum_erase F (fun P ↦ P.card) hu, Finset.card_singleton,
        ← Finset.add_sum_erase (F.erase {u}) (fun P ↦ P.card) hQ_mem, add_assoc]
    have hedge_split :
        ∑ P ∈ F, (P.card - 1) =
          (Q.card - 1) + ∑ P ∈ (F.erase {u}).erase Q, (P.card - 1) := by
      rw [← Finset.add_sum_erase F (fun P ↦ P.card - 1) hu, Finset.card_singleton,
        ← Finset.add_sum_erase (F.erase {u}) (fun P ↦ P.card - 1) hQ_mem]
      simp
    have hrest :
        ∑ P ∈ (F.erase {u}).erase Q, P.card ≤
          ∑ P ∈ (F.erase {u}).erase Q, 2 * (P.card - 1) :=
      Finset.sum_le_sum fun P hP ↦
        hstar_le P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hP))
    rw [← Finset.mul_sum] at hrest
    rw [hedge_split, mul_add]
    omega
  · have hle : ∑ P ∈ F, P.card ≤ ∑ P ∈ F, 2 * (P.card - 1) :=
      Finset.sum_le_sum fun P hP ↦ hstar_le P hP (fun hEq ↦ hu (hEq ▸ hP))
    rw [← Finset.mul_sum] at hle
    omega

end EdgeCountBounds

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive Trémaux-tree witness: `pathGraph 3` rooted at `0` is a Trémaux spanning tree of the
complete graph `⊤` on `Fin 3`. -/
theorem isTremauxTree_top_fin3_pathGraph :
    (⊤ : SimpleGraph (Fin 3)).IsTremauxTree 0 (pathGraph 3) := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  refine ⟨le_top, hT, ?_⟩
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hanc12 : hT.IsAncestor 0 1 2 := by
    let p : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      simp [p]
    rw [IsTree.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp]
    simp [p]
  intro x y _
  fin_cases x <;> fin_cases y
  · exact Or.inl (hT.isAncestor_refl 0 0)
  · exact Or.inl (hT.isAncestor_root 0 1)
  · exact Or.inl (hT.isAncestor_root 0 2)
  · exact Or.inr (hT.isAncestor_root 0 1)
  · exact Or.inl (hT.isAncestor_refl 0 1)
  · exact Or.inl hanc12
  · exact Or.inr (hT.isAncestor_root 0 2)
  · exact Or.inr hanc12
  · exact Or.inl (hT.isAncestor_refl 0 2)

/-- Negative Trémaux-tree witness: the same spanning tree `pathGraph 3` of `⊤` on `Fin 3`, when
rooted at its center `1`, is not a Trémaux tree because its distinct children `0` and `2` are
adjacent in `⊤`. -/
theorem not_isTremauxTree_top_fin3_pathGraph_one :
    ¬(⊤ : SimpleGraph (Fin 3)).IsTremauxTree 1 (pathGraph 3) := by
  intro h
  have h10 : (pathGraph 3).Adj 1 0 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hc0 : h.isTree.IsChild 1 1 0 := ⟨h10, h.isTree.isAncestor_root 1 0⟩
  have hc2 : h.isTree.IsChild 1 1 2 := ⟨h12, h.isTree.isAncestor_root 1 2⟩
  exact h.not_adj_of_isChild_ne hc0 hc2 (by decide) (by simp)

/-- Positive induced-star witness: `Finset.univ` is an induced star of `pathGraph 3` (centered at
`1`, with `3` vertices). -/
theorem isInducedStar_pathGraph_fin3_univ :
    (pathGraph 3).IsInducedStar Finset.univ := by
  rw [isInducedStar_iff_exists_center]
  refine ⟨by decide, 1, Finset.mem_univ 1, fun x _ y _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> simp [pathGraph_adj]

/-- Negative induced-star witness: the triangle `⊤` on `Fin 3` is not an induced star. -/
theorem not_isInducedStar_top_fin3_univ :
    ¬(⊤ : SimpleGraph (Fin 3)).IsInducedStar Finset.univ := by
  rw [isInducedStar_iff_exists_center]
  rintro ⟨_, c, _, hc⟩
  fin_cases c
  · have := (hc 1 (Finset.mem_univ _) 2 (Finset.mem_univ _)).mp (by simp)
    simp at this
  · have := (hc 0 (Finset.mem_univ _) 2 (Finset.mem_univ _)).mp (by simp)
    simp at this
  · have := (hc 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)).mp (by simp)
    simp at this

/-- Negative induced-star witness: the `4`-vertex path `pathGraph 4` is not an induced star. -/
theorem not_isInducedStar_pathGraph_fin4_univ :
    ¬(pathGraph 4).IsInducedStar Finset.univ := by
  rw [isInducedStar_iff_exists_center]
  rintro ⟨_, c, _, hc⟩
  fin_cases c
  · have := (hc 1 (Finset.mem_univ _) 2 (Finset.mem_univ _)).mp (by simp [pathGraph_adj])
    simp at this
  · have := (hc 2 (Finset.mem_univ _) 3 (Finset.mem_univ _)).mp (by simp [pathGraph_adj])
    simp at this
  · have := (hc 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)).mp (by simp [pathGraph_adj])
    simp at this
  · have := (hc 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)).mp (by simp [pathGraph_adj])
    simp at this

/-- Negative induced-star witness: a singleton vertex subset fails the cardinality requirement
`2 ≤ P.card` of `SimpleGraph.IsInducedStar`. -/
theorem not_isInducedStar_singleton_fin3 :
    ¬(pathGraph 3).IsInducedStar {0} := by
  intro h
  have := h.two_le_card
  simp at this

end Witnesses

end SimpleGraph
