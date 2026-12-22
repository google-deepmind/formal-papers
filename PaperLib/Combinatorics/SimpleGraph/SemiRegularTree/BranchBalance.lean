/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.SteinerTopology

/-!
# Subtree Branch Decomposition and Centroid-Balance Characterization of Good Binary Trees

This module establishes the explicit bridge-branch decomposition of `BinaryTree.unrootJoin` at every
internal vertex and proves that any rooted binary tree satisfying the centroid-balance predicate
`BinaryTree.IsCentroidBalanced` with `2^k < leafCount ≤ 2^{k+1}` is a good binary tree of height
`k + 1`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.BinaryTree.subTreeAt`,
  `PaperLib.SimpleGraph.BinaryTree.subtreeVertices`: subtree and descendant vertex set at any vertex
  of `t.Vertices`.
* `PaperLib.SimpleGraph.BinaryTree.unrootJoinComm`: symmetry isomorphism
  `unrootJoin L R ≃g unrootJoin R L`.
* `PaperLib.SimpleGraph.BinaryTree.InternalNodeOf`,
  `PaperLib.SimpleGraph.BinaryTree.IsCentroidBalanced`: internal-node membership and inductive
  centroid-balance predicate for rooted binary trees.

## Main results

* `PaperLib.SimpleGraph.BinaryTree.internal_neighbors_unrootJoin_inl`: exact bridge components and
  leaf branch counts at every internal vertex of `unrootJoin L R`.
* `PaperLib.SimpleGraph.BinaryTree.isGoodBinary_of_isCentroidBalanced`: every centroid-balanced
  binary tree `T` with `2^k < T.leafCount ≤ 2^{k+1}` satisfies `T.IsGoodBinary (k + 1)`.

## References

* [P. J. Humphries and T. Wu, *On the neighborhoods of trees*][HumphriesWu2013] (2013),
  IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3), 721–728,
  doi:10.1109/TCBB.2013.35.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (source licensed under CC BY
  4.0).

## Tags

binary tree, good binary tree, centroid decomposition, Steiner topology
-/

public section

namespace PaperLib

namespace SimpleGraph

namespace BinaryTree

/-! ### 1. Subtree Extraction and Descendant Sets -/

/-- Subtree rooted at vertex `x : t.Vertices`. -/
@[expose]
def subTreeAt : ∀ {t : BinaryTree}, t.Vertices → BinaryTree
  | .leaf, () => .leaf
  | .node l r, .inl () => .node l r
  | .node _ _, .inr (.inl x) => subTreeAt x
  | .node _ _, .inr (.inr y) => subTreeAt y

/-- Descendant vertex set inside `t.Vertices` rooted at `x : t.Vertices`. -/
@[expose]
def subtreeVertices : ∀ {t : BinaryTree}, t.Vertices → Set t.Vertices
  | .leaf, () => Set.univ
  | .node _ _, .inl () => Set.univ
  | .node _ _, .inr (.inl x) => (fun z ↦ .inr (.inl z)) '' subtreeVertices x
  | .node _ _, .inr (.inr y) => (fun z ↦ .inr (.inr z)) '' subtreeVertices y

theorem self_mem_subtreeVertices : ∀ {t : BinaryTree} (x : t.Vertices),
    x ∈ subtreeVertices x
  | .leaf, () => trivial
  | .node _ _, .inl () => trivial
  | .node _ _, .inr (.inl x) => ⟨x, self_mem_subtreeVertices x, rfl⟩
  | .node _ _, .inr (.inr y) => ⟨y, self_mem_subtreeVertices y, rfl⟩

@[simp]
theorem subtreeVertices_rootVertex (t : BinaryTree) :
    subtreeVertices t.rootVertex = Set.univ := by
  cases t <;> rfl

@[simp]
theorem subTreeAt_rootVertex (t : BinaryTree) :
    subTreeAt t.rootVertex = t := by
  cases t <;> rfl

theorem isLeafVertex_false_iff_exists_node : ∀ {t : BinaryTree} (x : t.Vertices),
    isLeafVertex x = false ↔ ∃ A B : BinaryTree, subTreeAt x = .node A B
  | .leaf, () => by simp [subTreeAt]
  | .node l r, .inl () => ⟨fun _ ↦ ⟨l, r, rfl⟩, fun _ ↦ rfl⟩
  | .node _ _, .inr (.inl x) => isLeafVertex_false_iff_exists_node x
  | .node _ _, .inr (.inr y) => isLeafVertex_false_iff_exists_node y

theorem subTreeAt_leafCount_le : ∀ {t : BinaryTree} {z₁ z₂ : t.Vertices},
    z₂ ∈ subtreeVertices z₁ → (subTreeAt z₂).leafCount ≤ (subTreeAt z₁).leafCount
  | .leaf, (), (), _ => le_rfl
  | .node a b, .inl (), .inl (), _ => le_rfl
  | .node a b, .inl (), .inr (.inl p₂), _ =>
    (subTreeAt_leafCount_le (z₁ := a.rootVertex) (z₂ := p₂)
      (by rw [subtreeVertices_rootVertex]; trivial)).trans
      (by rw [subTreeAt_rootVertex]; exact Nat.le_add_right a.leafCount b.leafCount)
  | .node a b, .inl (), .inr (.inr p₂), _ =>
    (subTreeAt_leafCount_le (z₁ := b.rootVertex) (z₂ := p₂)
      (by rw [subtreeVertices_rootVertex]; trivial)).trans
      (by rw [subTreeAt_rootVertex]; exact Nat.le_add_left b.leafCount a.leafCount)
  | .node _ _, .inr (.inl _), .inl (), hm => by obtain ⟨_, _, h⟩ := hm; exact nomatch h
  | .node a _, .inr (.inl p₁), .inr (.inl p₂), hm => by
    obtain ⟨w', hw', hw_eq⟩ := hm
    cases Sum.inl.inj (Sum.inr.inj hw_eq)
    exact subTreeAt_leafCount_le (t := a) hw'
  | .node _ _, .inr (.inl _), .inr (.inr _), hm => by
    obtain ⟨_, _, h⟩ := hm; exact nomatch (Sum.inr.inj h)
  | .node _ _, .inr (.inr _), .inl (), hm => by obtain ⟨_, _, h⟩ := hm; exact nomatch h
  | .node _ _, .inr (.inr _), .inr (.inl _), hm => by
    obtain ⟨_, _, h⟩ := hm; exact nomatch (Sum.inr.inj h)
  | .node _ b, .inr (.inr p₁), .inr (.inr p₂), hm => by
    obtain ⟨w', hw', hw_eq⟩ := hm
    cases Sum.inr.inj (Sum.inr.inj hw_eq)
    exact subTreeAt_leafCount_le (t := b) hw'

private lemma ncard_leaves_subtreeVertices : ∀ {t : BinaryTree} (x : t.Vertices),
    ({z ∈ subtreeVertices x | isLeafVertex z = true}).ncard = (subTreeAt x).leafCount
  | .leaf, () => by
    simp [subtreeVertices, subTreeAt]
  | .node l r, .inl () => by
    classical
    have heq : ({z : (node l r).Vertices | z ∈ Set.univ ∧ isLeafVertex z = true}) =
        ↑(Finset.univ.filter (fun z : (node l r).Vertices ↦ isLeafVertex z = true)) := by
      ext z; simp
    rw [subtreeVertices, subTreeAt, heq, Set.ncard_coe_finset, card_filter_isLeafVertex]
  | .node l r, .inr (.inl x) => by
    have himg : ({z : (node l r).Vertices |
        z ∈ (fun w ↦ (.inr (.inl w) : (node l r).Vertices)) '' subtreeVertices x ∧
          isLeafVertex z = true}) =
        (fun w : l.Vertices ↦ (.inr (.inl w) : (node l r).Vertices)) ''
          {w ∈ subtreeVertices x | isLeafVertex w = true} := by
      ext z
      rcases z with ⟨⟩ | (w | w) <;> simp
    rw [subtreeVertices, subTreeAt, himg,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
      ncard_leaves_subtreeVertices x]
  | .node l r, .inr (.inr y) => by
    have himg : ({z : (node l r).Vertices |
        z ∈ (fun w ↦ (.inr (.inr w) : (node l r).Vertices)) '' subtreeVertices y ∧
          isLeafVertex z = true}) =
        (fun w : r.Vertices ↦ (.inr (.inr w) : (node l r).Vertices)) ''
          {w ∈ subtreeVertices y | isLeafVertex w = true} := by
      ext z
      rcases z with ⟨⟩ | (w | w) <;> simp
    rw [subtreeVertices, subTreeAt, himg,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
      ncard_leaves_subtreeVertices y]

private lemma eq_rootVertex_of_rootVertex_mem : ∀ {t : BinaryTree} (v₀ : t.Vertices),
    t.rootVertex ∈ subtreeVertices v₀ → v₀ = t.rootVertex
  | .leaf, (), _ => rfl
  | .node _ _, .inl (), _ => rfl
  | .node _ _, .inr (.inl _), hm => by obtain ⟨_, _, h⟩ := hm; exact nomatch h
  | .node _ _, .inr (.inr _), hm => by obtain ⟨_, _, h⟩ := hm; exact nomatch h

/-! ### 2. Bridge Decomposition of `BinaryTree.unrootJoin` -/

/-- Structural decomposition at any internal vertex `x : L.Vertices` in `unrootJoin L R`:
its three neighbors in `unrootJoin L R` correspond to its left child (branch `Sum.inl '' S_A`,
leaf count `A.leafCount`), right child (branch `Sum.inl '' S_B`, leaf count `B.leafCount`), and
parent (branch `(Sum.inl '' subtreeVertices x)ᶜ`, leaf count
`L.leafCount + R.leafCount - (A.leafCount + B.leafCount)`). -/
theorem internal_neighbors_unrootJoin_inl (L R : BinaryTree) (x : L.Vertices)
    {A B : BinaryTree} (hx : subTreeAt x = .node A B) :
    ∃ (cL cR : L.Vertices) (p : L.Vertices ⊕ R.Vertices),
      subTreeAt cL = A ∧ subTreeAt cR = B ∧
      subtreeVertices x = insert x (subtreeVertices cL ∪ subtreeVertices cR) ∧
      Disjoint (subtreeVertices cL) (subtreeVertices cR) ∧
      x ∉ subtreeVertices cL ∧ x ∉ subtreeVertices cR ∧
      (unrootJoin L R).neighborSet (.inl x) = {.inl cL, .inl cR, p} ∧
      (unrootJoin L R).bridgeReachSet (.inl cL) (.inl x) = Sum.inl '' subtreeVertices cL ∧
      (unrootJoin L R).bridgeReachSet (.inl cR) (.inl x) = Sum.inl '' subtreeVertices cR ∧
      (unrootJoin L R).bridgeReachSet p (.inl x) = (Sum.inl '' subtreeVertices x)ᶜ ∧
      leafBranchCount (unrootJoin L R) (.inl cL) (.inl x) = A.leafCount ∧
      leafBranchCount (unrootJoin L R) (.inl cR) (.inl x) = B.leafCount ∧
      leafBranchCount (unrootJoin L R) p (.inl x) =
        L.leafCount + R.leafCount - (A.leafCount + B.leafCount) := by
  classical
  have hL_local : ∀ (T : BinaryTree) (u : T.Vertices), subTreeAt u = .node A B →
      ∃ (cL cR : T.Vertices),
        subTreeAt cL = A ∧ subTreeAt cR = B ∧
        T.toRootedGraph.Adj u cL ∧ T.toRootedGraph.Adj u cR ∧ cL ≠ cR ∧
        subtreeVertices u = insert u (subtreeVertices cL ∪ subtreeVertices cR) ∧
        Disjoint (subtreeVertices cL) (subtreeVertices cR) ∧
        u ∉ subtreeVertices cL ∧ u ∉ subtreeVertices cR ∧
        (∀ a ∈ subtreeVertices u, ∀ b ∉ subtreeVertices u,
          T.toRootedGraph.Adj a b → a = u) ∧
        (∀ a ∈ subtreeVertices cL, ∀ b ∉ subtreeVertices cL,
          T.toRootedGraph.Adj a b → a = cL ∧ b = u) ∧
        (∀ a ∈ subtreeVertices cR, ∀ b ∉ subtreeVertices cR,
          T.toRootedGraph.Adj a b → a = cR ∧ b = u) ∧
        (if u = T.rootVertex then T.toRootedGraph.neighborSet u = {cL, cR}
         else ∃ par : T.Vertices, par ∉ subtreeVertices u ∧
           T.toRootedGraph.neighborSet u = {cL, cR, par}) := by
    intro T
    induction T with
    | leaf => intro ⟨⟩ h; exact nomatch h
    | node l r ihl ihr =>
      rintro (⟨⟩ | (u | u)) hu
      · obtain ⟨hA, hB⟩ := BinaryTree.node.inj hu
        refine ⟨.inr (.inl l.rootVertex), .inr (.inr r.rootVertex),
          (subTreeAt_rootVertex l).trans hA, (subTreeAt_rootVertex r).trans hB,
          (toRootedGraph_node_adj_inl_inr_inl l r () l.rootVertex).mpr rfl,
          (toRootedGraph_node_adj_inl_inr_inr l r () r.rootVertex).mpr rfl,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact nomatch (Sum.inr.inj h)
        · ext z; rcases z with ⟨⟩ | (z₁ | z₂) <;> simp [subtreeVertices]
        · refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
          exact nomatch (Sum.inr.inj h)
        · rintro ⟨_, _, h⟩; exact nomatch h
        · rintro ⟨_, _, h⟩; exact nomatch h
        · intro _ _ _ hb; exact (hb trivial).elim
        · intro a ha b hb hab
          obtain ⟨w, _, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · exact ⟨congrArg (fun z : l.Vertices ↦ (Sum.inr (Sum.inl z) : (node l r).Vertices))
              ((toRootedGraph_node_adj_inr_inl_inl l r w ()).mp hab), rfl⟩
          · exact (hb ⟨b₁, by simp, rfl⟩).elim
          · exact False.elim ((toRootedGraph_node_adj_inr_inl_inr_inr l r w b₂).mp hab)
        · intro a ha b hb hab
          obtain ⟨w, _, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · exact ⟨congrArg (fun z : r.Vertices ↦ (Sum.inr (Sum.inr z) : (node l r).Vertices))
              ((toRootedGraph_node_adj_inr_inr_inl l r w ()).mp hab), rfl⟩
          · exact False.elim ((toRootedGraph_node_adj_inr_inr_inr_inl l r w b₁).mp hab)
          · exact (hb ⟨b₂, by simp, rfl⟩).elim
        · simp only [rootVertex_node, ↓reduceIte]
          ext z; rcases z with ⟨⟩ | (z₁ | z₂) <;>
            simp [_root_.SimpleGraph.mem_neighborSet]
      · obtain ⟨cL, cR, hcLA, hcRB, hadjL, hadjR, hneLR, hsub_eq, hdisj, hu_notL, hu_notR,
          hbdry_u, hbdry_L, hbdry_R, hpar_if⟩ := ihl u hu
        let fL : l.Vertices → (node l r).Vertices := fun z ↦ .inr (.inl z)
        have hfL_inj : Function.Injective fL := fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
        refine ⟨fL cL, fL cR, hcLA, hcRB,
          (toRootedGraph_node_adj_inr_inl_inr_inl l r u cL).mpr hadjL,
          (toRootedGraph_node_adj_inr_inl_inr_inl l r u cR).mpr hadjR,
          fun h ↦ hneLR (hfL_inj h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [subtreeVertices, fL]
          rw [hsub_eq, Set.image_insert_eq, Set.image_union]
        · refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
          obtain ⟨w₁, hw₁, rfl⟩ := h1; obtain ⟨w₂, hw₂, h⟩ := h2
          exact Set.disjoint_left.mp hdisj hw₁ (hfL_inj h ▸ hw₂)
        · rintro ⟨w, hw, h⟩; exact hu_notL (hfL_inj h ▸ hw)
        · rintro ⟨w, hw, h⟩; exact hu_notR (hfL_inj h ▸ hw)
        · intro a ha b hb hab
          obtain ⟨w, hw, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · have hroot : w = l.rootVertex := (toRootedGraph_node_adj_inr_inl_inl l r w ()).mp hab
            subst hroot
            exact congrArg fL (eq_rootVertex_of_rootVertex_mem u hw).symm
          · have hb₁_not : b₁ ∉ subtreeVertices u := fun h ↦ hb ⟨b₁, h, rfl⟩
            exact congrArg fL (hbdry_u w hw b₁ hb₁_not
              ((toRootedGraph_node_adj_inr_inl_inr_inl l r w b₁).mp hab))
          · exact False.elim ((toRootedGraph_node_adj_inr_inl_inr_inr l r w b₂).mp hab)
        · intro a ha b hb hab
          obtain ⟨w, hw, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · have hcL_root := eq_rootVertex_of_rootVertex_mem cL
              (((toRootedGraph_node_adj_inr_inl_inl l r w ()).mp hab) ▸ hw)
            have hu_in_all : u ∈ (Set.univ : Set l.Vertices) := trivial
            rw [← subtreeVertices_rootVertex l, ← hcL_root] at hu_in_all
            exact (hu_notL hu_in_all).elim
          · have hb₁_not : b₁ ∉ subtreeVertices cL := fun h ↦ hb ⟨b₁, h, rfl⟩
            obtain ⟨h1, h2⟩ := hbdry_L w hw b₁ hb₁_not
              ((toRootedGraph_node_adj_inr_inl_inr_inl l r w b₁).mp hab)
            exact ⟨congrArg fL h1, congrArg fL h2⟩
          · exact False.elim ((toRootedGraph_node_adj_inr_inl_inr_inr l r w b₂).mp hab)
        · intro a ha b hb hab
          obtain ⟨w, hw, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · have hcR_root := eq_rootVertex_of_rootVertex_mem cR
              (((toRootedGraph_node_adj_inr_inl_inl l r w ()).mp hab) ▸ hw)
            have hu_in_all : u ∈ (Set.univ : Set l.Vertices) := trivial
            rw [← subtreeVertices_rootVertex l, ← hcR_root] at hu_in_all
            exact (hu_notR hu_in_all).elim
          · have hb₁_not : b₁ ∉ subtreeVertices cR := fun h ↦ hb ⟨b₁, h, rfl⟩
            obtain ⟨h1, h2⟩ := hbdry_R w hw b₁ hb₁_not
              ((toRootedGraph_node_adj_inr_inl_inr_inl l r w b₁).mp hab)
            exact ⟨congrArg fL h1, congrArg fL h2⟩
          · exact False.elim ((toRootedGraph_node_adj_inr_inl_inr_inr l r w b₂).mp hab)
        · have hne_nr : (.inr (.inl u) : (node l r).Vertices) ≠ (node l r).rootVertex :=
            fun h ↦ nomatch h
          simp only [fL, hne_nr, ↓reduceIte]
          by_cases hur : u = l.rootVertex
          · simp only [hur, ↓reduceIte] at hpar_if
            refine ⟨.inl (), ?_, ?_⟩
            · rintro ⟨_, _, h⟩; exact nomatch h
            ext z
            rcases z with ⟨⟩ | (z₁ | z₂)
            · simp [_root_.SimpleGraph.mem_neighborSet, hur]
            · change (node l r).toRootedGraph.Adj (fL u) (fL z₁) ↔ _
              rw [toRootedGraph_node_adj_inr_inl_inr_inl, ← _root_.SimpleGraph.mem_neighborSet,
                hur, hpar_if]
              simp [fL, hfL_inj.eq_iff]
            · simp [_root_.SimpleGraph.mem_neighborSet]
          · simp only [hur, ↓reduceIte] at hpar_if
            obtain ⟨par, hpar_not, hpar_eq⟩ := hpar_if
            refine ⟨fL par, fun ⟨w, hw, h⟩ ↦ hpar_not (hfL_inj h ▸ hw), ?_⟩
            ext z
            rcases z with ⟨⟩ | (z₁ | z₂)
            · simp [_root_.SimpleGraph.mem_neighborSet, fL, hur]
            · change (node l r).toRootedGraph.Adj (fL u) (fL z₁) ↔ _
              rw [toRootedGraph_node_adj_inr_inl_inr_inl, ← _root_.SimpleGraph.mem_neighborSet,
                hpar_eq]
              simp [fL, hfL_inj.eq_iff]
            · simp [_root_.SimpleGraph.mem_neighborSet, fL]
      · obtain ⟨cL, cR, hcLA, hcRB, hadjL, hadjR, hneLR, hsub_eq, hdisj, hu_notL, hu_notR,
          hbdry_u, hbdry_L, hbdry_R, hpar_if⟩ := ihr u hu
        let fR : r.Vertices → (node l r).Vertices := fun z ↦ .inr (.inr z)
        have hfR_inj : Function.Injective fR := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
        refine ⟨fR cL, fR cR, hcLA, hcRB,
          (toRootedGraph_node_adj_inr_inr_inr_inr l r u cL).mpr hadjL,
          (toRootedGraph_node_adj_inr_inr_inr_inr l r u cR).mpr hadjR,
          fun h ↦ hneLR (hfR_inj h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [subtreeVertices, fR]
          rw [hsub_eq, Set.image_insert_eq, Set.image_union]
        · refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
          obtain ⟨w₁, hw₁, rfl⟩ := h1; obtain ⟨w₂, hw₂, h⟩ := h2
          exact Set.disjoint_left.mp hdisj hw₁ (hfR_inj h ▸ hw₂)
        · rintro ⟨w, hw, h⟩; exact hu_notL (hfR_inj h ▸ hw)
        · rintro ⟨w, hw, h⟩; exact hu_notR (hfR_inj h ▸ hw)
        · intro a ha b hb hab
          obtain ⟨w, hw, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · have hroot : w = r.rootVertex := (toRootedGraph_node_adj_inr_inr_inl l r w ()).mp hab
            subst hroot
            exact congrArg fR (eq_rootVertex_of_rootVertex_mem u hw).symm
          · exact False.elim ((toRootedGraph_node_adj_inr_inr_inr_inl l r w b₁).mp hab)
          · have hb₂_not : b₂ ∉ subtreeVertices u := fun h ↦ hb ⟨b₂, h, rfl⟩
            exact congrArg fR (hbdry_u w hw b₂ hb₂_not
              ((toRootedGraph_node_adj_inr_inr_inr_inr l r w b₂).mp hab))
        · intro a ha b hb hab
          obtain ⟨w, hw, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · have hcL_root := eq_rootVertex_of_rootVertex_mem cL
              (((toRootedGraph_node_adj_inr_inr_inl l r w ()).mp hab) ▸ hw)
            have hu_in_all : u ∈ (Set.univ : Set r.Vertices) := trivial
            rw [← subtreeVertices_rootVertex r, ← hcL_root] at hu_in_all
            exact (hu_notL hu_in_all).elim
          · exact False.elim ((toRootedGraph_node_adj_inr_inr_inr_inl l r w b₁).mp hab)
          · have hb₂_not : b₂ ∉ subtreeVertices cL := fun h ↦ hb ⟨b₂, h, rfl⟩
            obtain ⟨h1, h2⟩ := hbdry_L w hw b₂ hb₂_not
              ((toRootedGraph_node_adj_inr_inr_inr_inr l r w b₂).mp hab)
            exact ⟨congrArg fR h1, congrArg fR h2⟩
        · intro a ha b hb hab
          obtain ⟨w, hw, rfl⟩ := ha
          rcases b with ⟨⟩ | (b₁ | b₂)
          · have hcR_root := eq_rootVertex_of_rootVertex_mem cR
              (((toRootedGraph_node_adj_inr_inr_inl l r w ()).mp hab) ▸ hw)
            have hu_in_all : u ∈ (Set.univ : Set r.Vertices) := trivial
            rw [← subtreeVertices_rootVertex r, ← hcR_root] at hu_in_all
            exact (hu_notR hu_in_all).elim
          · exact False.elim ((toRootedGraph_node_adj_inr_inr_inr_inl l r w b₁).mp hab)
          · have hb₂_not : b₂ ∉ subtreeVertices cR := fun h ↦ hb ⟨b₂, h, rfl⟩
            obtain ⟨h1, h2⟩ := hbdry_R w hw b₂ hb₂_not
              ((toRootedGraph_node_adj_inr_inr_inr_inr l r w b₂).mp hab)
            exact ⟨congrArg fR h1, congrArg fR h2⟩
        · have hne_nr : (.inr (.inr u) : (node l r).Vertices) ≠ (node l r).rootVertex :=
            fun h ↦ nomatch h
          simp only [fR, hne_nr, ↓reduceIte]
          by_cases hur : u = r.rootVertex
          · simp only [hur, ↓reduceIte] at hpar_if
            refine ⟨.inl (), ?_, ?_⟩
            · rintro ⟨_, _, h⟩; exact nomatch h
            ext z
            rcases z with ⟨⟩ | (z₁ | z₂)
            · simp [_root_.SimpleGraph.mem_neighborSet, hur]
            · simp [_root_.SimpleGraph.mem_neighborSet]
            · change (node l r).toRootedGraph.Adj (fR u) (fR z₂) ↔ _
              rw [toRootedGraph_node_adj_inr_inr_inr_inr, ← _root_.SimpleGraph.mem_neighborSet,
                hur, hpar_if]
              simp [fR, hfR_inj.eq_iff]
          · simp only [hur, ↓reduceIte] at hpar_if
            obtain ⟨par, hpar_not, hpar_eq⟩ := hpar_if
            refine ⟨fR par, fun ⟨w, hw, h⟩ ↦ hpar_not (hfR_inj h ▸ hw), ?_⟩
            ext z
            rcases z with ⟨⟩ | (z₁ | z₂)
            · simp [_root_.SimpleGraph.mem_neighborSet, fR, hur]
            · simp [_root_.SimpleGraph.mem_neighborSet, fR]
            · change (node l r).toRootedGraph.Adj (fR u) (fR z₂) ↔ _
              rw [toRootedGraph_node_adj_inr_inr_inr_inr, ← _root_.SimpleGraph.mem_neighborSet,
                hpar_eq]
              simp [fR, hfR_inj.eq_iff]
  obtain ⟨cL, cR, hcLA, hcRB, hadjL, hadjR, hneLR, hsub_eq, hdisjLR, hx_notL, hx_notR,
    hbdry_x, hbdry_L, hbdry_R, hpar_if⟩ := hL_local L x hx
  have htree_G := isTree_unrootJoin L R
  have hS_conn_of_bdry : ∀ (c u : L.Vertices ⊕ R.Vertices) (S : Set (L.Vertices ⊕ R.Vertices)),
      (unrootJoin L R).Adj u c → c ∈ S → u ∉ S →
      (∀ a ∈ S, ∀ b ∉ S, (unrootJoin L R).Adj a b → a = c ∧ b = u) →
      (unrootJoin L R).bridgeReachSet c u = S := by
    intro c u S huc hcS huS hS_bdry
    ext z
    constructor
    · rintro ⟨wk⟩
      have hstay : ∀ y₁ y₂ : L.Vertices ⊕ R.Vertices,
          ((unrootJoin L R).deleteEdges {s(c, u)}).Walk y₁ y₂ → y₁ ∈ S → y₂ ∈ S := by
        intro y₁ y₂ w hy₁
        induction w with
        | nil => exact hy₁
        | @cons a b _ hab _ ih =>
          obtain ⟨hab_G, hne_cu⟩ := _root_.SimpleGraph.deleteEdges_adj.mp hab
          by_cases hbS : b ∈ S
          · exact ih hbS
          · obtain ⟨rfl, rfl⟩ := hS_bdry a hy₁ b hbS hab_G
            exact (hne_cu rfl).elim
      exact hstay c z wk hcS
    · intro hzS
      obtain ⟨p, hp_path, _⟩ :=
        (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp htree_G).2 c z
      have hp_in_S : ∀ y ∈ p.support, y ∈ S := by
        by_contra! hex_out
        have hexit_enter : ∀ (x₀ y₀ : L.Vertices ⊕ R.Vertices)
            (w : (unrootJoin L R).Walk x₀ y₀),
            w.IsPath → y₀ ∈ S →
            (x₀ ∈ S → ∀ q ∈ w.support, q ∈ S) ∧
            (x₀ ∉ S → c ∈ w.support ∧ (x₀ ≠ u → u ∈ w.support)) := by
          intro x₀ y₀ w hw hy₀
          induction w with
          | nil =>
            refine ⟨fun hx₀ q hq ↦ (List.mem_singleton.mp hq) ▸ hx₀, fun hx₀ ↦ (hx₀ hy₀).elim⟩
          | @cons x₁ x₂ _ hx₁₂ w_rest ih_w =>
            have hw_rest : w_rest.IsPath := hw.of_cons
            have hx₁_not_rest : x₁ ∉ w_rest.support :=
              ((_root_.SimpleGraph.Walk.cons_isPath_iff hx₁₂ w_rest).mp hw).2
            obtain ⟨ih_in, ih_out⟩ := ih_w hw_rest hy₀
            refine ⟨fun hx₁S ↦ ?_, fun hx₁_out ↦ ?_⟩
            · by_cases hx₂S : x₂ ∈ S
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hqr
                · exact hx₁S
                · exact ih_in hx₂S q hqr
              · obtain ⟨rfl, rfl⟩ := hS_bdry x₁ hx₁S x₂ hx₂S hx₁₂
                obtain ⟨hc_in_rest, _⟩ := ih_out hx₂S
                exact (hx₁_not_rest hc_in_rest).elim
            · by_cases hx₂S : x₂ ∈ S
              · obtain ⟨rfl, rfl⟩ := hS_bdry x₂ hx₂S x₁ hx₁_out hx₁₂.symm
                exact ⟨List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support w_rest),
                  fun hne ↦ (hne rfl).elim⟩
              · obtain ⟨hc_r, hu_r⟩ := ih_out hx₂S
                refine ⟨List.mem_cons_of_mem _ hc_r, fun hne_u ↦ List.mem_cons_of_mem _ ?_⟩
                by_cases hx₂u : x₂ = u
                · exact hx₂u ▸ _root_.SimpleGraph.Walk.start_mem_support w_rest
                · exact hu_r hx₂u
        obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := hex_out
        exact hz₀_not ((hexit_enter c z p hp_path hzS).1 hcS z₀ hz₀_mem)
      exact ⟨p.toDeleteEdges {s(c, u)} fun e he hsingle ↦ by
        rw [Set.mem_singleton_iff] at hsingle
        subst hsingle
        have hu_sup : u ∈ p.support := by
          have := _root_.SimpleGraph.Walk.snd_mem_support_of_mem_edges p he
          simpa using this
        exact huS (hp_in_S u hu_sup)⟩
  have hroot_not_cL : L.rootVertex ∉ subtreeVertices cL := fun hr ↦
    hx_notL (by rw [eq_rootVertex_of_rootVertex_mem cL hr, subtreeVertices_rootVertex]; trivial)
  have hroot_not_cR : L.rootVertex ∉ subtreeVertices cR := fun hr ↦
    hx_notR (by rw [eq_rootVertex_of_rootVertex_mem cR hr, subtreeVertices_rootVertex]; trivial)
  have hbr_cL : (unrootJoin L R).bridgeReachSet (.inl cL) (.inl x) =
      Sum.inl '' subtreeVertices cL := by
    refine hS_conn_of_bdry (.inl cL) (.inl x) (Sum.inl '' subtreeVertices cL)
      ((unrootJoin_adj_inl_inl L R x cL).mpr hadjL)
      ⟨cL, self_mem_subtreeVertices cL, rfl⟩
      (fun ⟨w, hw, h⟩ ↦ hx_notL (Sum.inl.inj h ▸ hw)) ?_
    rintro _ ⟨w, hw, rfl⟩ (b_l | b_r) hb hab
    · obtain ⟨rfl, rfl⟩ := hbdry_L w hw b_l (fun h ↦ hb ⟨b_l, h, rfl⟩)
        ((unrootJoin_adj_inl_inl L R w b_l).mp hab)
      exact ⟨rfl, rfl⟩
    · exact (hroot_not_cL (((unrootJoin_adj_inl_inr L R w b_r).mp hab).1 ▸ hw)).elim
  have hbr_cR : (unrootJoin L R).bridgeReachSet (.inl cR) (.inl x) =
      Sum.inl '' subtreeVertices cR := by
    refine hS_conn_of_bdry (.inl cR) (.inl x) (Sum.inl '' subtreeVertices cR)
      ((unrootJoin_adj_inl_inl L R x cR).mpr hadjR)
      ⟨cR, self_mem_subtreeVertices cR, rfl⟩
      (fun ⟨w, hw, h⟩ ↦ hx_notR (Sum.inl.inj h ▸ hw)) ?_
    rintro _ ⟨w, hw, rfl⟩ (b_l | b_r) hb hab
    · obtain ⟨rfl, rfl⟩ := hbdry_R w hw b_l (fun h ↦ hb ⟨b_l, h, rfl⟩)
        ((unrootJoin_adj_inl_inl L R w b_l).mp hab)
      exact ⟨rfl, rfl⟩
    · exact (hroot_not_cR (((unrootJoin_adj_inl_inr L R w b_r).mp hab).1 ▸ hw)).elim
  have hleaf_inl_img : ∀ (v₀ : L.Vertices),
      (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices v₀)).ncard =
        (subTreeAt v₀).leafCount := by
    intro v₀
    have heq : leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices v₀) =
        (Sum.inl : L.Vertices → L.Vertices ⊕ R.Vertices) ''
          {z ∈ subtreeVertices v₀ | isLeafVertex z = true} := by
      ext w
      cases w with
      | inl z =>
        rw [Set.mem_inter_iff, ← mem_leafFinset,
          mem_leafFinset_iff_degree_eq_one, degree_unrootJoin]
        cases h : isLeafVertex z <;> simp [h]
      | inr z => simp
    rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective, ncard_leaves_subtreeVertices v₀]
  have hcnt_cL : leafBranchCount (unrootJoin L R) (.inl cL) (.inl x) = A.leafCount := by
    rw [leafBranchCount_eq_ncard, hbr_cL, hleaf_inl_img cL, hcLA]
  have hcnt_cR : leafBranchCount (unrootJoin L R) (.inl cR) (.inl x) = B.leafCount := by
    rw [leafBranchCount_eq_ncard, hbr_cR, hleaf_inl_img cR, hcRB]
  let p : L.Vertices ⊕ R.Vertices :=
    if hxr : x = L.rootVertex then .inr R.rootVertex
    else .inl (Classical.choose (by simp only [hxr, ↓reduceIte] at hpar_if; exact hpar_if))
  have hp_props : (unrootJoin L R).Adj (.inl x) p ∧
      p ∉ Sum.inl '' subtreeVertices x ∧
      (unrootJoin L R).neighborSet (.inl x) = {.inl cL, .inl cR, p} ∧
      ∀ a ∈ (Sum.inl '' subtreeVertices x)ᶜ, ∀ b ∉ (Sum.inl '' subtreeVertices x)ᶜ,
        (unrootJoin L R).Adj a b → a = p ∧ b = .inl x := by
    by_cases hxr : x = L.rootVertex
    · simp only [p, hxr, ↓reduceDIte]
      simp only [hxr, ↓reduceIte] at hpar_if
      refine ⟨(unrootJoin_adj_inl_inr L R L.rootVertex R.rootVertex).mpr ⟨rfl, rfl⟩,
        ?_, ?_, ?_⟩
      · rintro ⟨_, _, h⟩; exact nomatch h
      · ext z
        cases z with
        | inl z₁ =>
          rw [_root_.SimpleGraph.mem_neighborSet, unrootJoin_adj_inl_inl,
            ← _root_.SimpleGraph.mem_neighborSet, hpar_if]; simp
        | inr z₂ =>
          simp [_root_.SimpleGraph.mem_neighborSet]
      · intro a ha b hb hab
        rw [Set.notMem_compl_iff] at hb
        obtain ⟨w, hw, rfl⟩ := hb
        cases a with
        | inl a₁ =>
          rw [subtreeVertices_rootVertex] at ha
          exact (ha ⟨a₁, trivial, rfl⟩).elim
        | inr a₂ =>
          have hab' := (unrootJoin_adj_inr_inl L R a₂ w).mp hab
          exact ⟨congrArg Sum.inr hab'.2, congrArg Sum.inl hab'.1⟩
    · have hpar_ex : ∃ par : L.Vertices, par ∉ subtreeVertices x ∧
          L.toRootedGraph.neighborSet x = {cL, cR, par} := by
        simpa [hxr] using hpar_if
      let par := Classical.choose hpar_ex
      have hp_eq : p = .inl par := by
        simp only [p, hxr, ↓reduceDIte]; rfl
      rw [hp_eq]
      obtain ⟨hpar_not, hpar_eq⟩ := Classical.choose_spec hpar_ex
      change par ∉ subtreeVertices x at hpar_not
      change L.toRootedGraph.neighborSet x = {cL, cR, par} at hpar_eq
      have hxp_adj : L.toRootedGraph.Adj x par := by
        change par ∈ L.toRootedGraph.neighborSet x
        rw [hpar_eq]; simp
      refine ⟨(unrootJoin_adj_inl_inl L R x par).mpr hxp_adj, ?_, ?_, ?_⟩
      · rintro ⟨w, hw, h⟩; exact hpar_not (Sum.inl.inj h ▸ hw)
      · ext z
        cases z with
        | inl z₁ =>
          rw [_root_.SimpleGraph.mem_neighborSet, unrootJoin_adj_inl_inl,
            ← _root_.SimpleGraph.mem_neighborSet, hpar_eq]; simp [par]
        | inr z₂ =>
          simp [_root_.SimpleGraph.mem_neighborSet, hxr]
      · intro a ha b hb hab
        rw [Set.notMem_compl_iff] at hb
        obtain ⟨w, hw, rfl⟩ := hb
        cases a with
        | inl a₁ =>
          have ha₁_not : a₁ ∉ subtreeVertices x := fun h ↦ ha ⟨a₁, h, rfl⟩
          have hab' := (unrootJoin_adj_inl_inl L R a₁ w).mp hab
          have hw_eq : w = x := hbdry_x w hw a₁ ha₁_not hab'.symm
          rw [hw_eq] at hab' ⊢
          have ha₁_mem : a₁ ∈ L.toRootedGraph.neighborSet x := hab'.symm
          rw [hpar_eq] at ha₁_mem
          change a₁ = cL ∨ a₁ = cR ∨ a₁ = par at ha₁_mem
          rcases ha₁_mem with rfl | rfl | rfl
          · exact (ha₁_not (hsub_eq ▸ Or.inr (Or.inl (self_mem_subtreeVertices a₁)))).elim
          · exact (ha₁_not (hsub_eq ▸ Or.inr (Or.inr (self_mem_subtreeVertices a₁)))).elim
          · exact ⟨rfl, rfl⟩
        | inr a₂ =>
          have hab' := (unrootJoin_adj_inr_inl L R a₂ w).mp hab
          exact (hxr (eq_rootVertex_of_rootVertex_mem x (hab'.1 ▸ hw))).elim
  obtain ⟨hxp_adj, hp_not_sub, hN_eq_3, hbdry_p⟩ := hp_props
  have hbr_p : (unrootJoin L R).bridgeReachSet p (.inl x) = (Sum.inl '' subtreeVertices x)ᶜ :=
    hS_conn_of_bdry p (.inl x) (Sum.inl '' subtreeVertices x)ᶜ hxp_adj hp_not_sub
      (Set.notMem_compl_iff.mpr ⟨x, self_mem_subtreeVertices x, rfl⟩) hbdry_p
  have hcnt_p : leafBranchCount (unrootJoin L R) p (.inl x) =
      L.leafCount + R.leafCount - (A.leafCount + B.leafCount) := by
    have htot_leaves : (leafSet (unrootJoin L R)).ncard = L.leafCount + R.leafCount := by
      rw [← coe_leafFinset (unrootJoin L R), Set.ncard_coe_finset,
        card_leafFinset_unrootJoin]
    have hin_leaves :
        (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices x)).ncard =
          A.leafCount + B.leafCount := by
      rw [hleaf_inl_img x, hx, leafCount_node]
    have hpart_LS : leafSet (unrootJoin L R) =
        (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices x)) ∪
        (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices x)ᶜ) := by
      ext z; simp
    have hdisj_LS : Disjoint (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices x))
        (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices x)ᶜ) :=
      Disjoint.inter_left' _ (Disjoint.inter_right' _ disjoint_compl_right)
    have hsum_ncard : (leafSet (unrootJoin L R)).ncard =
        (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices x)).ncard +
        (leafSet (unrootJoin L R) ∩ (Sum.inl '' subtreeVertices x)ᶜ).ncard := by
      conv_lhs => rw [hpart_LS]
      exact Set.ncard_union_eq hdisj_LS (Set.toFinite _) (Set.toFinite _)
    rw [leafBranchCount_eq_ncard, hbr_p]
    omega
  exact ⟨cL, cR, p, hcLA, hcRB, hsub_eq, hdisjLR, hx_notL, hx_notR, hN_eq_3,
    hbr_cL, hbr_cR, hbr_p, hcnt_cL, hcnt_cR, hcnt_p⟩

/-- Symmetry isomorphism `unrootJoin L R ≃g unrootJoin R L`. -/
def unrootJoinComm (L R : BinaryTree) : unrootJoin L R ≃g unrootJoin R L where
  toEquiv := Equiv.sumComm L.Vertices R.Vertices
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [and_comm]

@[simp]
theorem unrootJoinComm_apply_inl (L R : BinaryTree) (x : L.Vertices) :
    unrootJoinComm L R (.inl x) = .inr x := by rfl

@[simp]
theorem unrootJoinComm_apply_inr (L R : BinaryTree) (y : R.Vertices) :
    unrootJoinComm L R (.inr y) = .inl y := by rfl

@[simp]
theorem unrootJoinComm_symm_apply_inl (L R : BinaryTree) (y : R.Vertices) :
    (unrootJoinComm L R).symm (.inl y) = .inr y := by rfl

@[simp]
theorem unrootJoinComm_symm_apply_inr (L R : BinaryTree) (x : L.Vertices) :
    (unrootJoinComm L R).symm (.inr x) = .inl x := by rfl

/-! ### 3. Internal Nodes and Centroid-Balance Characterization -/

/-- Predicate asserting that `.node A B` occurs as an internal node of `T`. -/
@[expose]
def InternalNodeOf : BinaryTree → BinaryTree → BinaryTree → Prop
  | .leaf, _, _ => False
  | .node l r, A, B =>
      (A = l ∧ B = r) ∨ InternalNodeOf l A B ∨ InternalNodeOf r A B

theorem internalNodeOf_subTreeAt_of_mem : ∀ {T : BinaryTree} {z₁ z₂ : T.Vertices}
    {A B : BinaryTree},
    z₂ ∈ subtreeVertices z₁ → subTreeAt z₂ = .node A B →
    InternalNodeOf (subTreeAt z₁) A B
  | .leaf, (), (), _, _, _, h => nomatch h
  | .node _ _, .inl (), .inl (), _, _, _, h => by
    cases h; exact Or.inl ⟨rfl, rfl⟩
  | .node a _, .inl (), .inr (.inl u), _, _, _, h =>
    Or.inr (Or.inl (by
      simpa [subTreeAt_rootVertex] using
        internalNodeOf_subTreeAt_of_mem (T := a) (z₁ := a.rootVertex) (z₂ := u)
          (by rw [subtreeVertices_rootVertex]; trivial) h))
  | .node _ b, .inl (), .inr (.inr v), _, _, _, h =>
    Or.inr (Or.inr (by
      simpa [subTreeAt_rootVertex] using
        internalNodeOf_subTreeAt_of_mem (T := b) (z₁ := b.rootVertex) (z₂ := v)
          (by rw [subtreeVertices_rootVertex]; trivial) h))
  | .node _ _, .inr (.inl _), .inl (), _, _, hm, _ => by
    obtain ⟨_, _, h⟩ := hm; exact nomatch h
  | .node a _, .inr (.inl p₁), .inr (.inl p₂), _, _, hm, h => by
    obtain ⟨w', hw', hw_eq⟩ := hm
    cases Sum.inl.inj (Sum.inr.inj hw_eq)
    exact internalNodeOf_subTreeAt_of_mem (T := a) hw' h
  | .node _ _, .inr (.inl _), .inr (.inr _), _, _, hm, _ => by
    obtain ⟨_, _, h⟩ := hm; exact nomatch (Sum.inr.inj h)
  | .node _ _, .inr (.inr _), .inl (), _, _, hm, _ => by
    obtain ⟨_, _, h⟩ := hm; exact nomatch h
  | .node _ _, .inr (.inr _), .inr (.inl _), _, _, hm, _ => by
    obtain ⟨_, _, h⟩ := hm; exact nomatch (Sum.inr.inj h)
  | .node _ b, .inr (.inr p₁), .inr (.inr p₂), _, _, hm, h => by
    obtain ⟨w', hw', hw_eq⟩ := hm
    cases Sum.inr.inj (Sum.inr.inj hw_eq)
    exact internalNodeOf_subTreeAt_of_mem (T := b) hw' h

theorem exists_mem_subtreeVertices_of_internalNodeOf : ∀ {T : BinaryTree} (z₁ : T.Vertices)
    {A B : BinaryTree},
    InternalNodeOf (subTreeAt z₁) A B →
    ∃ z₂ ∈ subtreeVertices z₁, subTreeAt z₂ = .node A B
  | .leaf, (), _, _, h => False.elim h
  | .node l r, .inl (), _, _, Or.inl ⟨rfl, rfl⟩ => ⟨.inl (), trivial, rfl⟩
  | .node l r, .inl (), _, _, Or.inr (Or.inl h) => by
    obtain ⟨u, _, hu⟩ := exists_mem_subtreeVertices_of_internalNodeOf l.rootVertex
      (by simpa [subTreeAt_rootVertex] using h)
    exact ⟨.inr (.inl u), trivial, hu⟩
  | .node l r, .inl (), _, _, Or.inr (Or.inr h) => by
    obtain ⟨v, _, hv⟩ := exists_mem_subtreeVertices_of_internalNodeOf r.rootVertex
      (by simpa [subTreeAt_rootVertex] using h)
    exact ⟨.inr (.inr v), trivial, hv⟩
  | .node _ _, .inr (.inl x), _, _, h => by
    obtain ⟨u, hu_mem, hu⟩ := exists_mem_subtreeVertices_of_internalNodeOf x h
    exact ⟨.inr (.inl u), ⟨u, hu_mem, rfl⟩, hu⟩
  | .node _ _, .inr (.inr y), _, _, h => by
    obtain ⟨v, hv_mem, hv⟩ := exists_mem_subtreeVertices_of_internalNodeOf y h
    exact ⟨.inr (.inr v), ⟨v, hv_mem, rfl⟩, hv⟩

/-- Inductive balance predicate satisfied by any subtree of a centroid-rooted semi-regular
`{1, 3}`-tree. -/
@[expose]
def IsCentroidBalanced : BinaryTree → Prop
  | .leaf => True
  | .node l r =>
      IsCentroidBalanced l ∧ IsCentroidBalanced r ∧
      (∀ C D : BinaryTree, InternalNodeOf r C D → max C.leafCount D.leafCount ≤ l.leafCount) ∧
      (∀ A B : BinaryTree, InternalNodeOf l A B → max A.leafCount B.leafCount ≤ r.leafCount) ∧
      (∀ A B C D : BinaryTree, InternalNodeOf l A B → InternalNodeOf r C D →
        max A.leafCount B.leafCount ≤ min C.leafCount D.leafCount ∨
        max C.leafCount D.leafCount ≤ min A.leafCount B.leafCount)

/-- Two incomparable non-full good binary trees of the same height `m` always contain an
incomparable pair of internal nodes violating semi-regularity. -/
private lemma not_incomparable_nonfull_good_same_height :
    ∀ (m : ℕ) (X Y : BinaryTree),
      X.IsGoodBinary m → Y.IsGoodBinary m →
      X.leafCount < 2 ^ m → Y.leafCount < 2 ^ m →
      (∀ A B C D : BinaryTree, InternalNodeOf X A B → InternalNodeOf Y C D →
        max A.leafCount B.leafCount ≤ min C.leafCount D.leafCount ∨
        max C.leafCount D.leafCount ≤ min A.leafCount B.leafCount) →
      False
  | 0, .leaf, _, _, _, hX, _, _ => by simp at hX
  | 0, .node _ _, _, hX, _, _, _, _ => False.elim hX
  | 1, .leaf, _, hX, _, _, _, _ => False.elim hX
  | 1, .node l r, _, ⟨hl, hr⟩, _, hX, _, _ => by
    rw [isFullBinary_iff_eq_fullBinary.mp hl, isFullBinary_iff_eq_fullBinary.mp hr] at hX
    simp at hX
  | _ + 2, .leaf, _, hX, _, _, _, _ => False.elim hX
  | _ + 2, .node _ _, .leaf, _, hY, _, _, _ => False.elim hY
  | k + 2, .node l₁ r₁, .node l₂ r₂, hX, hY, hltX, hltY, hcomp => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    have hroot_bounds : ∀ (l r : BinaryTree), (node l r).IsGoodBinary (k + 2) →
        (node l r).leafCount < 2 ^ (k + 2) →
        2 ^ k ≤ min l.leafCount r.leafCount ∧ min l.leafCount r.leafCount < 2 ^ (k + 1) ∧
        2 ^ k < max l.leafCount r.leafCount ∧ max l.leafCount r.leafCount ≤ 2 ^ (k + 1) := by
      intro l r hg hlt
      rcases hg with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
      · obtain ⟨h1, h2⟩ := hl.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary]
          at hlt ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hl.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        rw [isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hr.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary]
          at hlt ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hr.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        rw [isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary]
        exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨hX_min_ge, hX_min_lt, hX_max_gt, hX_max_le⟩ := hroot_bounds l₁ r₁ hX hltX
    obtain ⟨hY_min_ge, hY_min_lt, hY_max_gt, hY_max_le⟩ := hroot_bounds l₂ r₂ hY hltY
    have hroot_sr := hcomp l₁ r₁ l₂ r₂ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hex_low : ∀ (l r : BinaryTree), (node l r).IsGoodBinary (k + 2) →
        (node l r).leafCount < 2 ^ (k + 1) + 2 ^ k →
        ∃ g : BinaryTree, g.IsGoodBinary (k + 1) ∧ g.leafCount < 2 ^ (k + 1) ∧
          max l.leafCount r.leafCount = g.leafCount ∧
          min l.leafCount r.leafCount = 2 ^ k ∧
          ∀ A B, InternalNodeOf g A B → InternalNodeOf (node l r) A B := by
      intro l r hg hlt3
      rcases hg with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
      · obtain ⟨h1, _⟩ := hl.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary] at hlt3
        omega
      · obtain ⟨h1, _⟩ := hl.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary]
          at hlt3 ⊢
        exact ⟨l, hl, by omega, by omega, by omega, fun A B h ↦ Or.inr (Or.inl h)⟩
      · obtain ⟨h1, _⟩ := hr.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary] at hlt3
        omega
      · obtain ⟨h1, _⟩ := hr.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary]
          at hlt3 ⊢
        exact ⟨r, hr, by omega, by omega, by omega, fun A B h ↦ Or.inr (Or.inr h)⟩
    have hex_high : ∀ (l r : BinaryTree), (node l r).IsGoodBinary (k + 2) →
        2 ^ (k + 1) + 2 ^ k < (node l r).leafCount →
        (node l r).leafCount < 2 ^ (k + 2) →
        ∃ g : BinaryTree, g.IsGoodBinary (k + 1) ∧ g.leafCount < 2 ^ (k + 1) ∧
          min l.leafCount r.leafCount = g.leafCount ∧
          max l.leafCount r.leafCount = 2 ^ (k + 1) ∧
          ∀ A B, InternalNodeOf g A B → InternalNodeOf (node l r) A B := by
      intro l r hg hgt3 hlt4
      rcases hg with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
      · obtain ⟨_, h2⟩ := hl.leafCount_bounds hk1
        simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary]
          at hgt3 hlt4 ⊢
        exact ⟨l, hl, by omega, by omega, by omega, fun A B h ↦ Or.inr (Or.inl h)⟩
      · obtain ⟨_, h2⟩ := hl.leafCount_bounds hk1
        rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary] at hgt3
        omega
      · obtain ⟨_, h2⟩ := hr.leafCount_bounds hk1
        simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary]
          at hgt3 hlt4 ⊢
        exact ⟨r, hr, by omega, by omega, by omega, fun A B h ↦ Or.inr (Or.inr h)⟩
      · obtain ⟨_, h2⟩ := hr.leafCount_bounds hk1
        rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary] at hgt3
        omega
    have heq_3 : ∀ (l r : BinaryTree), (node l r).IsGoodBinary (k + 2) →
        (node l r).leafCount = 2 ^ (k + 1) + 2 ^ k →
        min l.leafCount r.leafCount = 2 ^ k ∧ max l.leafCount r.leafCount = 2 ^ (k + 1) := by
      intro l r hg heq3
      rcases hg with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
      · obtain ⟨h1, _⟩ := hl.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary] at heq3
        omega
      · simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hr, leafCount_fullBinary]
          at heq3 ⊢
        omega
      · obtain ⟨h1, _⟩ := hr.leafCount_bounds hk1
        have hsub1 : k + 1 - 1 = k := rfl; rw [hsub1] at h1
        rw [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary] at heq3
        omega
      · simp only [leafCount_node, isFullBinary_iff_eq_fullBinary.mp hl, leafCount_fullBinary]
          at heq3 ⊢
        omega
    rcases lt_trichotomy (node l₁ r₁).leafCount (2 ^ (k + 1) + 2 ^ k) with hX_lt | hX_eq | hX_gt
    · obtain ⟨gX, hgX, hgX_lt, hX_max, hX_min, hX_sub⟩ := hex_low l₁ r₁ hX hX_lt
      rcases lt_trichotomy (node l₂ r₂).leafCount (2 ^ (k + 1) + 2 ^ k) with hY_lt | hY_eq | hY_gt
      · obtain ⟨_, _, _, _, hY_min, _⟩ := hex_low l₂ r₂ hY hY_lt
        omega
      · obtain ⟨hY_min, hY_max⟩ := heq_3 l₂ r₂ hY hY_eq
        omega
      · obtain ⟨gY, hgY, hgY_lt, _, _, hY_sub⟩ := hex_high l₂ r₂ hY hY_gt hltY
        exact not_incomparable_nonfull_good_same_height (k + 1) gX gY hgX hgY hgX_lt hgY_lt
          fun A B C D h1 h2 ↦ hcomp A B C D (hX_sub A B h1) (hY_sub C D h2)
    · obtain ⟨hX_min, hX_max⟩ := heq_3 l₁ r₁ hX hX_eq
      omega
    · obtain ⟨gX, hgX, hgX_lt, _, hX_max, hX_sub⟩ := hex_high l₁ r₁ hX hX_gt hltX
      rcases lt_trichotomy (node l₂ r₂).leafCount (2 ^ (k + 1) + 2 ^ k) with hY_lt | hY_eq | hY_gt
      · obtain ⟨gY, hgY, hgY_lt, _, _, hY_sub⟩ := hex_low l₂ r₂ hY hY_lt
        exact not_incomparable_nonfull_good_same_height (k + 1) gX gY hgX hgY hgX_lt hgY_lt
          fun A B C D h1 h2 ↦ hcomp A B C D (hX_sub A B h1) (hY_sub C D h2)
      · obtain ⟨hY_min, hY_max⟩ := heq_3 l₂ r₂ hY hY_eq
        omega
      · obtain ⟨_, _, _, _, hY_max, _⟩ := hex_high l₂ r₂ hY hY_gt hltY
        omega

private lemma isGoodBinary_of_isCentroidBalanced_aux :
    ∀ (n : ℕ) (T : BinaryTree), T.leafCount ≤ n →
      IsCentroidBalanced T →
      ∀ k : ℕ, 2 ^ k < T.leafCount → T.leafCount ≤ 2 ^ (k + 1) →
      T.IsGoodBinary (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro T h0
    have := T.leafCount_pos
    omega
  | succ n ih =>
    intro T hle_n hbal k hk_gt hk_le
    cases T with
    | leaf =>
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      simp only [leafCount_leaf] at hk_gt
      omega
    | node l r =>
      obtain ⟨hbal_l, hbal_r, hbound_r, hbound_l, hcomp⟩ := hbal
      cases k with
      | zero =>
        have hl_pos := l.leafCount_pos
        have hr_pos := r.leafCount_pos
        simp only [leafCount_node] at hk_gt hk_le
        have hl1 : l.leafCount = 1 := by omega
        have hr1 : r.leafCount = 1 := by omega
        rw [leafCount_eq_one_iff.mp hl1, leafCount_eq_one_iff.mp hr1]
        exact ⟨trivial, trivial⟩
      | succ k' =>
        have hsub_good : ∀ S : BinaryTree, S.leafCount ≤ n → IsCentroidBalanced S →
            S = .leaf ∨ ∃ m : ℕ, 2 ^ m < S.leafCount ∧ S.leafCount ≤ 2 ^ (m + 1) ∧
              S.IsGoodBinary (m + 1) := by
          intro S hSn hbalS
          by_cases hS1 : S.leafCount = 1
          · exact Or.inl (leafCount_eq_one_iff.mp hS1)
          · have hS2 : 2 ≤ S.leafCount := by have := S.leafCount_pos; omega
            let m := Nat.log 2 (S.leafCount - 1)
            have hm_le : 2 ^ m ≤ S.leafCount - 1 :=
              Nat.pow_log_le_self 2 (by omega)
            have hm_lt : S.leafCount - 1 < 2 ^ (m + 1) :=
              Nat.lt_pow_succ_log_self (by decide) (S.leafCount - 1)
            exact Or.inr ⟨m, by omega, by omega, ih S hSn hbalS m (by omega) (by omega)⟩
        have hl_pos := l.leafCount_pos
        have hr_pos := r.leafCount_pos
        simp only [leafCount_node] at hle_n hk_gt hk_le
        have hpow1 : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_two]
        have hpow2 : 2 ^ (k' + 2) = 2 ^ (k' + 1) + 2 ^ (k' + 1) := by
          rw [Nat.pow_succ, Nat.mul_two]
        have hmain_symm : ∀ (A B : BinaryTree),
            A.leafCount ≤ B.leafCount →
            A.leafCount + B.leafCount ≤ n + 1 →
            2 ^ (k' + 1) < A.leafCount + B.leafCount →
            A.leafCount + B.leafCount ≤ 2 ^ (k' + 2) →
            IsCentroidBalanced A → IsCentroidBalanced B →
            (∀ C D : BinaryTree, InternalNodeOf B C D → max C.leafCount D.leafCount ≤ A.leafCount) →
            (∀ C D E F : BinaryTree, InternalNodeOf A C D → InternalNodeOf B E F →
              max C.leafCount D.leafCount ≤ min E.leafCount F.leafCount ∨
              max E.leafCount F.leafCount ≤ min C.leafCount D.leafCount) →
            B.IsGoodBinary (k' + 1) ∧ (A.IsFullBinary (k' + 1) ∨ A.IsFullBinary k') ∨
            A.IsGoodBinary (k' + 1) ∧ (B.IsFullBinary (k' + 1) ∨ B.IsFullBinary k') := by
          intro A B hAB hsum_n hsum_gt hsum_le hbA hbB hA_ge_B hcompAB
          have hA_pos := A.leafCount_pos
          have hB_gt_k : 2 ^ k' < B.leafCount := by omega
          have hB_ge2 : 2 ≤ B.leafCount := by
            have : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide); omega
          obtain hB_leaf | ⟨mB, hmB_gt, hmB_le, hB_good⟩ := hsub_good B (by omega) hbB
          · subst hB_leaf; simp at hB_ge2
          rcases lt_trichotomy mB k' with hmB_lt | hmB_eq | hmB_gt_k
          · have : 2 ^ (mB + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · rw [hmB_eq] at hmB_gt hmB_le hB_good
            by_cases hB_full : B.leafCount = 2 ^ (k' + 1)
            · have hB_eq : B = fullBinary (k' + 1) :=
                hB_good.eq_fullBinary_of_leafCount_eq hB_full
              have hB_fb : B.IsFullBinary (k' + 1) := isFullBinary_iff_eq_fullBinary.mpr hB_eq
              have hA_ge_pow : 2 ^ k' ≤ A.leafCount := by
                have hBin : InternalNodeOf B (fullBinary k') (fullBinary k') := by
                  rw [hB_eq]; exact Or.inl ⟨rfl, rfl⟩
                simpa using hA_ge_B (fullBinary k') (fullBinary k') hBin
              by_cases hA_eq_pow : A.leafCount = 2 ^ k'
              · obtain hA_leaf | ⟨mA, hmA_gt, hmA_le, hA_good⟩ := hsub_good A (by omega) hbA
                · subst hA_leaf
                  have hk0 : k' = 0 := by
                    simp only [leafCount_leaf] at hA_eq_pow
                    exact (Nat.pow_eq_one.mp hA_eq_pow.symm).resolve_left (by decide)
                  subst hk0
                  exact Or.inl ⟨hB_good, Or.inr trivial⟩
                · have hmA_eq : mA + 1 = k' := by
                    by_contra hne_m
                    rcases lt_trichotomy (mA + 1) k' with hlt_m | heq_m | hgt_m
                    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_m; omega
                    · exact hne_m heq_m
                    · have : 2 ^ k' ≤ 2 ^ mA := Nat.pow_le_pow_right (by decide) (by omega)
                      omega
                  have hA_fb : A.IsFullBinary k' := by
                    rw [← hmA_eq] at hA_eq_pow ⊢
                    exact isFullBinary_iff_eq_fullBinary.mpr
                      (hA_good.eq_fullBinary_of_leafCount_eq hA_eq_pow)
                  exact Or.inl ⟨hB_good, Or.inr hA_fb⟩
              · have hA_gt_k : 2 ^ k' < A.leafCount := by omega
                have hA_le_k1 : A.leafCount ≤ 2 ^ (k' + 1) := by omega
                have hA_good := ih A (by omega) hbA k' hA_gt_k hA_le_k1
                exact Or.inr ⟨hA_good, Or.inl hB_fb⟩
            · have hB_lt_k1 : B.leafCount < 2 ^ (k' + 1) := by omega
              rcases lt_trichotomy A.leafCount (2 ^ k') with hA_lt | hA_eq | hA_gt
              · cases k' with
                | zero => omega
                | succ j =>
                  have hpow_j1 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ, Nat.mul_two]
                  have hpow_j2 : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by
                    rw [Nat.pow_succ, Nat.mul_two]
                  cases B with
                  | leaf => simp at hB_ge2
                  | node bL bR =>
                    rcases hB_good with ⟨hbL, hbR | hbR⟩ | ⟨hbR, hbL | hbL⟩
                    · have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩)
                      rw [isFullBinary_iff_eq_fullBinary.mp hbR, leafCount_fullBinary] at this
                      omega
                    · have hbL_le_A : bL.leafCount ≤ A.leafCount := by
                        have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩); omega
                      have hbL_lt : bL.leafCount < 2 ^ (j + 1) := by omega
                      obtain ⟨hbL_gt, _⟩ :=
                        hbL.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le j))
                      have hsub_j : j + 1 - 1 = j := rfl; rw [hsub_j] at hbL_gt
                      have hA_good_j : A.IsGoodBinary (j + 1) :=
                        ih A (by omega) hbA j (by omega) (by omega)
                      exact False.elim (not_incomparable_nonfull_good_same_height (j + 1)
                        A bL hA_good_j hbL hA_lt hbL_lt fun C D E F h1 h2 ↦
                          hcompAB C D E F h1 (Or.inr (Or.inl h2)))
                    · have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩)
                      rw [isFullBinary_iff_eq_fullBinary.mp hbL, leafCount_fullBinary] at this
                      omega
                    · have hbR_le_A : bR.leafCount ≤ A.leafCount := by
                        have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩); omega
                      have hbR_lt : bR.leafCount < 2 ^ (j + 1) := by omega
                      obtain ⟨hbR_gt, _⟩ :=
                        hbR.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le j))
                      have hsub_j : j + 1 - 1 = j := rfl; rw [hsub_j] at hbR_gt
                      have hA_good_j : A.IsGoodBinary (j + 1) :=
                        ih A (by omega) hbA j (by omega) (by omega)
                      exact False.elim (not_incomparable_nonfull_good_same_height (j + 1)
                        A bR hA_good_j hbR hA_lt hbR_lt fun C D E F h1 h2 ↦
                          hcompAB C D E F h1 (Or.inr (Or.inr h2)))
              · obtain hA_leaf | ⟨mA, hmA_gt, hmA_le, hA_good⟩ := hsub_good A (by omega) hbA
                · subst hA_leaf
                  have hk0 : k' = 0 := by
                    simp only [leafCount_leaf] at hA_eq
                    exact (Nat.pow_eq_one.mp hA_eq.symm).resolve_left (by decide)
                  subst hk0
                  exact Or.inl ⟨hB_good, Or.inr trivial⟩
                · have hmA_eq : mA + 1 = k' := by
                    by_contra hne_m
                    rcases lt_trichotomy (mA + 1) k' with hlt_m | heq_m | hgt_m
                    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_m; omega
                    · exact hne_m heq_m
                    · have : 2 ^ k' ≤ 2 ^ mA := Nat.pow_le_pow_right (by decide) (by omega)
                      omega
                  have hA_fb : A.IsFullBinary k' := by
                    rw [← hmA_eq] at hA_eq ⊢
                    exact isFullBinary_iff_eq_fullBinary.mpr
                      (hA_good.eq_fullBinary_of_leafCount_eq hA_eq)
                  exact Or.inl ⟨hB_good, Or.inr hA_fb⟩
              · have hA_lt_k1 : A.leafCount < 2 ^ (k' + 1) := by omega
                have hA_good := ih A (by omega) hbA k' hA_gt hA_lt_k1.le
                exact False.elim (not_incomparable_nonfull_good_same_height (k' + 1)
                  A B hA_good hB_good hA_lt_k1 hB_lt_k1 hcompAB)
          · have hmB_eq : mB = k' + 1 := by
              by_contra hne_m
              have : 2 ^ (k' + 2) ≤ 2 ^ mB := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            rw [hmB_eq] at hmB_gt hmB_le hB_good
            have hA_lt_k1 : A.leafCount < 2 ^ (k' + 1) := by omega
            cases B with
            | leaf => simp at hB_ge2
            | node bL bR =>
              rcases hB_good with ⟨hbL, hbR | hbR⟩ | ⟨hbR, hbL | hbL⟩
              · have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩)
                rw [isFullBinary_iff_eq_fullBinary.mp hbR, leafCount_fullBinary] at this
                omega
              · have hbL_le_A : bL.leafCount ≤ A.leafCount := by
                  have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩); omega
                have hbL_lt : bL.leafCount < 2 ^ (k' + 1) := by omega
                obtain ⟨hbL_gt, _⟩ := hbL.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le k'))
                have hsub_k : k' + 1 - 1 = k' := rfl; rw [hsub_k] at hbL_gt
                have hA_good := ih A (by omega) hbA k' (by omega) hA_lt_k1.le
                exact False.elim (not_incomparable_nonfull_good_same_height (k' + 1)
                  A bL hA_good hbL hA_lt_k1 hbL_lt fun C D E F h1 h2 ↦
                    hcompAB C D E F h1 (Or.inr (Or.inl h2)))
              · have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩)
                rw [isFullBinary_iff_eq_fullBinary.mp hbL, leafCount_fullBinary] at this
                omega
              · have hbR_le_A : bR.leafCount ≤ A.leafCount := by
                  have := hA_ge_B bL bR (Or.inl ⟨rfl, rfl⟩); omega
                have hbR_lt : bR.leafCount < 2 ^ (k' + 1) := by omega
                obtain ⟨hbR_gt, _⟩ := hbR.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le k'))
                have hsub_k : k' + 1 - 1 = k' := rfl; rw [hsub_k] at hbR_gt
                have hA_good := ih A (by omega) hbA k' (by omega) hA_lt_k1.le
                exact False.elim (not_incomparable_nonfull_good_same_height (k' + 1)
                  A bR hA_good hbR hA_lt_k1 hbR_lt fun C D E F h1 h2 ↦
                    hcompAB C D E F h1 (Or.inr (Or.inr h2)))
        by_cases hlr : l.leafCount ≤ r.leafCount
        · rcases hmain_symm l r hlr hle_n hk_gt hk_le hbal_l hbal_r hbound_r hcomp with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
        · push Not at hlr
          rcases hmain_symm r l hlr.le (by omega) (by omega) (by omega) hbal_r hbal_l hbound_l
            (fun C D E F h1 h2 ↦ (hcomp E F C D h2 h1).symm) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2

/-- Every `IsCentroidBalanced` binary tree `T` with `2^k < T.leafCount ≤ 2^{k+1}` is a good binary
tree of height `k + 1`. -/
theorem isGoodBinary_of_isCentroidBalanced {T : BinaryTree} (hbal : IsCentroidBalanced T)
    {k : ℕ} (hk_gt : 2 ^ k < T.leafCount) (hk_le : T.leafCount ≤ 2 ^ (k + 1)) :
    T.IsGoodBinary (k + 1) :=
  isGoodBinary_of_isCentroidBalanced_aux T.leafCount T le_rfl hbal k hk_gt hk_le

private theorem nonvacuity_centroid_balanced_three :
    ∃ T : BinaryTree, IsCentroidBalanced T ∧ T.leafCount = 3 ∧ T.IsGoodBinary 2 := by
  let T : BinaryTree := .node .leaf (.node .leaf .leaf)
  have hbal : IsCentroidBalanced T := by
    refine ⟨trivial, ⟨trivial, trivial, fun _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h,
      fun _ _ _ _ h ↦ False.elim h⟩, ?_, fun _ _ h ↦ False.elim h,
      fun _ _ _ _ h ↦ False.elim h⟩
    intro C D h
    rcases h with ⟨rfl, rfl⟩ | h1 | h2
    · decide
    · exact False.elim h1
    · exact False.elim h2
  exact ⟨T, hbal, rfl, isGoodBinary_of_isCentroidBalanced hbal (by decide) (by decide)⟩

end BinaryTree

end SimpleGraph

end PaperLib
