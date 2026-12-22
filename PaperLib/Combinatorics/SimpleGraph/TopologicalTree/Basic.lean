module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree
public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Topological Trees, Rooted Leaves, Canonical Suppression, and Outdegree-1 Contraction

This module develops rooted leaves, topological (series-reduced / homeomorphically irreducible)
rooted trees, unary-node suppression and tree invariants on Edmonds' canonical tree shapes
`SimpleGraph.CanonTree`, and outdegree-`1` vertex suppression on finite rooted trees under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Rooted leaves**: `PaperLib.SimpleGraph.IsTree.rootedLeaves`,
   `PaperLib.SimpleGraph.IsTree.IsRootedLeaf`, `PaperLib.SimpleGraph.IsTree.rootedLeafFinset`,
   `SimpleGraph.RootedTreeIso` preservation, nonemptiness on finite trees,
   `PaperLib.SimpleGraph.IsTree.rootedLeaves_eq_singleton_root_iff`, and bridges to
   `SimpleGraph.IsLeaf` and `G.degree v = 1` when `2 ≤ Nat.card V`.
2. **Topological trees and rooted stars**: `PaperLib.SimpleGraph.IsTopologicalTree`, isomorphism
   invariance, full `m`-ary specialization for `m ≠ 1`, star-graph characterization for
   `Nat.card V ≠ 2`, and positive/negative witnesses (`pathGraph 1`,
   `starGraph (none : Option (Fin 3))`, `pathGraph 3`).
3. **`CanonTree` suppression and leaf count**: `PaperLib.SimpleGraph.CanonTree.IsTopological`,
   `PaperLib.SimpleGraph.CanonTree.suppress`, `PaperLib.SimpleGraph.CanonTree.leafCount`, and exact
   `SimpleGraph.canonLabel` bridges for leaf counts and topologicality on finite rooted trees.
4. **Outdegree-`1` suppression on finite rooted trees**: `PaperLib.SimpleGraph.IsTree.keptVerts`,
   `PaperLib.SimpleGraph.IsTree.collapseMap`, `PaperLib.SimpleGraph.IsTree.suppressedRoot`,
   `PaperLib.SimpleGraph.suppressedTree`, its tree and topological-tree proofs via
   `SimpleGraph.isAcyclic_of_forall_adj_le_eq`, commutation with
   `PaperLib.SimpleGraph.CanonTree.suppress`, rooted-leaf bijection via `Subtype.val`, identity
   isomorphism on topological trees, and `SimpleGraph.RootedTreeIso` invariance.

## Main definitions

- `PaperLib.SimpleGraph.IsTree.rootedLeaves`, `PaperLib.SimpleGraph.IsTree.IsRootedLeaf`,
  `PaperLib.SimpleGraph.RootedTreeIso.rootedLeavesEquiv`,
  `PaperLib.SimpleGraph.IsTree.rootedLeafFinset`
- `PaperLib.SimpleGraph.IsTopologicalTree`
- `PaperLib.SimpleGraph.CanonTree.IsTopological`, `PaperLib.SimpleGraph.CanonTree.suppress`,
  `PaperLib.SimpleGraph.CanonTree.leafCount`
- `PaperLib.SimpleGraph.IsTree.keptVerts`, `PaperLib.SimpleGraph.IsTree.collapseMap`,
  `PaperLib.SimpleGraph.IsTree.suppressedRoot`, `PaperLib.SimpleGraph.suppressedTree`,
  `PaperLib.SimpleGraph.suppressedTreeChildrenEquiv`,
  `PaperLib.SimpleGraph.suppressedTreeRootedLeavesEquiv`,
  `PaperLib.SimpleGraph.IsTopologicalTree.suppressedTreeRootedTreeIso`

## Main results

- `PaperLib.SimpleGraph.RootedTreeIso.isRootedLeaf_iff`,
  `PaperLib.SimpleGraph.RootedTreeIso.image_rootedLeaves`,
  `PaperLib.SimpleGraph.IsTree.nonempty_rootedLeaves`,
  `PaperLib.SimpleGraph.IsTree.rootedLeaves_eq_singleton_root_iff`,
  `PaperLib.SimpleGraph.IsTree.isRootedLeaf_iff_isLeaf_and_ne_root`
- `PaperLib.SimpleGraph.RootedTreeIso.isTopologicalTree_iff`,
  `PaperLib.SimpleGraph.IsRootedFullKaryTree.isTopologicalTree`,
  `PaperLib.SimpleGraph.isTopologicalTree_starGraph_iff`,
  `PaperLib.SimpleGraph.IsTree.isTopologicalTree_starGraph`
- `PaperLib.SimpleGraph.CanonTree.isCanon_suppress`,
  `PaperLib.SimpleGraph.CanonTree.isTopological_suppress`,
  `PaperLib.SimpleGraph.CanonTree.suppress_eq_self_of_isTopological`,
  `PaperLib.SimpleGraph.CanonTree.leafCount_pos`,
  `PaperLib.SimpleGraph.CanonTree.leafCount_suppress`,
  `PaperLib.SimpleGraph.canonLabel_leafCount_eq_ncard_rootedLeaves`,
  `PaperLib.SimpleGraph.isTopologicalTree_iff_isTopological_canonLabel`
- `PaperLib.SimpleGraph.isTree_suppressedTree`,
  `PaperLib.SimpleGraph.isTopologicalTree_suppressedTree`,
  `PaperLib.SimpleGraph.canonLabel_suppressedTree`,
  `PaperLib.SimpleGraph.IsTopologicalTree.nonempty_rootedTreeIso_suppressedTree`,
  `PaperLib.SimpleGraph.nonempty_rootedTreeIso_suppressedTree`

## References

- R. Otter, *The Number of Trees*, The Annals of Mathematics, 1948, `doi:10.2307/1969046`.
- F. Harary and G. Prins, *The number of homeomorphically irreducible trees, and other species*,
  Acta Mathematica, 1959, `doi:10.1007/bf02559543`.
- T. R. S. Walsh, *Counting labelled three-connected and homeomorphically irreducible
  two-connected graphs*, Journal of Combinatorial Theory, Series B, 1982,
  `doi:10.1016/0095-8956(82)90072-7`.
- M. O. Albertson, D. M. Berman, J. P. Hutchinson, and C. Thomassen, *Graphs with homeomorphically
  irreducible spanning trees*, Journal of Graph Theory, 1990, `doi:10.1002/jgt.3190140212`.
- R. P. Stanley and S. Fomin, *Enumerative Combinatorics, Volume 2*, Cambridge University Press,
  1999, `doi:10.1017/cbo9780511609589`.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2017,
  `doi:10.1007/978-3-662-53622-3`.
* Audace A. V. Dossou-Olory, Ignatius Boadi, *On isomorphism classes of leaf-induced subtrees in
  topological trees*, arXiv:2206.14287 (2022) (source licensed under CC BY 4.0).

## Tags

simple graph, rooted tree, topological tree, series-reduced tree, homeomorphically irreducible tree
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Rooted Leaves and Bridges to Undirected Leaves -/

section RootedLeaves

variable {V V₁ V₂ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- The set of *rooted leaves* (vertices with no children) of a tree `G` relative to root `r`.
In a `1`-vertex tree, the root `r` has no children and belongs to `IsTree.rootedLeaves hG r` even
though its undirected degree is `0`. -/
@[expose] def IsTree.rootedLeaves (hG : G.IsTree) (r : V) : Set V :=
  {v : V | hG.children r v = ∅}

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.rootedLeaves`. -/
theorem IsTree.rootedLeaves_def (hG : G.IsTree) (r : V) :
    IsTree.rootedLeaves hG r = {v : V | hG.children r v = ∅} := rfl

/-- A vertex `v` of a rooted tree `(G, r)` is a *rooted leaf* if `hG.children r v = ∅`. -/
@[expose] def IsTree.IsRootedLeaf (hG : G.IsTree) (r v : V) : Prop :=
  hG.children r v = ∅

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.IsRootedLeaf`. -/
theorem IsTree.isRootedLeaf_def (hG : G.IsTree) (r v : V) :
    IsTree.IsRootedLeaf hG r v = (hG.children r v = ∅) := rfl

@[grind =]
theorem IsTree.isRootedLeaf_iff {hG : G.IsTree} {r v : V} :
    IsTree.IsRootedLeaf hG r v ↔ hG.children r v = ∅ := Iff.rfl

@[simp, grind =]
theorem IsTree.mem_rootedLeaves_iff {hG : G.IsTree} {r v : V} :
    v ∈ IsTree.rootedLeaves hG r ↔ IsTree.IsRootedLeaf hG r v := Iff.rfl

/-- A vertex `v` is a rooted leaf of `(G, r)` iff no vertex is a child of `v`. -/
theorem IsTree.isRootedLeaf_iff_forall_not_isChild {hG : G.IsTree} {r v : V} :
    IsTree.IsRootedLeaf hG r v ↔ ∀ w : V, ¬ hG.IsChild r v w :=
  Set.eq_empty_iff_forall_notMem

/-- A vertex `v` is a rooted leaf of `(G, r)` iff its sector `hG.sector r v` equals `{v}`. -/
theorem IsTree.isRootedLeaf_iff_sector_eq_singleton {hG : G.IsTree} {r v : V} :
    IsTree.IsRootedLeaf hG r v ↔ hG.sector r v = {v} := by
  refine ⟨fun hv ↦ by
    rw [hG.sector_eq_insert_biUnion_children r v, IsTree.isRootedLeaf_iff.mp hv]; simp,
    fun hsec ↦ ?_⟩
  rw [IsTree.isRootedLeaf_iff_forall_not_isChild]
  intro w hw
  have hw_mem : w ∈ hG.sector r v := hw.isAncestor
  rw [hsec, Set.mem_singleton_iff] at hw_mem
  exact hw.ne hw_mem.symm

/-- Rooted tree isomorphisms preserve and reflect the tree property. -/
theorem RootedTreeIso.isTree_iff {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso G₁ r₁ G₂ r₂) :
    G₁.IsTree ↔ G₂.IsTree :=
  φ.val.isTree_iff

/-- Rooted tree isomorphisms preserve and reflect the child relation. -/
theorem RootedTreeIso.isChild_iff {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso G₁ r₁ G₂ r₂)
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {u v : V₁} :
    hG₂.IsChild r₂ (φ u) (φ v) ↔ hG₁.IsChild r₁ u v := by
  have hsub : hG₂ = φ.val.isTree_iff.mp hG₁ := Subsingleton.elim _ _
  subst hsub
  simpa [φ.map_root] using φ.val.isChild_iff hG₁ (r := r₁) (u := u) (v := v)

/-- Under a rooted tree isomorphism `φ`, the child set of `φ u` is `φ '' hG₁.children r₁ u`. -/
theorem RootedTreeIso.children_image {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso G₁ r₁ G₂ r₂)
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (u : V₁) :
    hG₂.children r₂ (φ u) = φ '' hG₁.children r₁ u := by
  have hsub : hG₂ = φ.val.isTree_iff.mp hG₁ := Subsingleton.elim _ _
  subst hsub
  simpa [φ.map_root] using φ.val.children_image hG₁ r₁ u

/-- Rooted tree isomorphisms preserve child-set `ncard`. -/
theorem RootedTreeIso.ncard_children_eq {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso G₁ r₁ G₂ r₂)
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (u : V₁) :
    (hG₂.children r₂ (φ u)).ncard = (hG₁.children r₁ u).ncard := by
  have hinj : Function.Injective φ := φ.val.injective
  rw [RootedTreeIso.children_image φ hG₁ hG₂ u, Set.ncard_image_of_injective _ hinj]

/-- Rooted tree isomorphisms preserve and reflect rooted leaves. -/
theorem RootedTreeIso.isRootedLeaf_iff {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso G₁ r₁ G₂ r₂)
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {v : V₁} :
    IsTree.IsRootedLeaf hG₂ r₂ (φ v) ↔ IsTree.IsRootedLeaf hG₁ r₁ v := by
  rw [IsTree.isRootedLeaf_iff, IsTree.isRootedLeaf_iff,
    RootedTreeIso.children_image φ hG₁ hG₂ v, Set.image_eq_empty]

/-- Rooted tree isomorphisms map `rootedLeaves` onto `rootedLeaves`. -/
theorem RootedTreeIso.image_rootedLeaves {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso G₁ r₁ G₂ r₂)
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) :
    φ '' IsTree.rootedLeaves hG₁ r₁ = IsTree.rootedLeaves hG₂ r₂ := by
  ext w
  refine ⟨by rintro ⟨v, hv, rfl⟩; exact (RootedTreeIso.isRootedLeaf_iff φ hG₁ hG₂).mpr hv,
    fun hw ↦ ?_⟩
  exact ⟨φ.symm w,
    (RootedTreeIso.isRootedLeaf_iff φ hG₁ hG₂).mp (by simpa [φ.apply_symm_apply] using hw),
    φ.apply_symm_apply w⟩

/-- Bundled bijection between `rootedLeaves` induced by a `RootedTreeIso`. -/
@[expose] def RootedTreeIso.rootedLeavesEquiv {r₁ : V₁} {r₂ : V₂} (φ : RootedTreeIso G₁ r₁ G₂ r₂)
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) :
    IsTree.rootedLeaves hG₁ r₁ ≃ IsTree.rootedLeaves hG₂ r₂ where
  toFun v := ⟨φ v.val, (RootedTreeIso.isRootedLeaf_iff φ hG₁ hG₂).mpr v.property⟩
  invFun w := ⟨φ.symm w.val, (RootedTreeIso.isRootedLeaf_iff φ.symm hG₂ hG₁).mpr w.property⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.val)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.val)

@[simp]
theorem RootedTreeIso.rootedLeavesEquiv_apply_val {r₁ : V₁} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree)
    (v : IsTree.rootedLeaves hG₁ r₁) :
    (RootedTreeIso.rootedLeavesEquiv φ hG₁ hG₂ v).val = φ v.val := rfl

@[simp]
theorem RootedTreeIso.rootedLeavesEquiv_symm_apply_val {r₁ : V₁} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree)
    (w : IsTree.rootedLeaves hG₂ r₂) :
    ((RootedTreeIso.rootedLeavesEquiv φ hG₁ hG₂).symm w).val = φ.symm w.val := rfl

/-- The root `r` of a tree `G` is a rooted leaf of `(G, r)` if and only if `V` is a
subsingleton. -/
theorem IsTree.isRootedLeaf_root_iff (hG : G.IsTree) (r : V) :
    IsTree.IsRootedLeaf hG r r ↔ Subsingleton V := by
  refine ⟨fun hr ↦ ?_, fun hsub ↦ ?_⟩
  · have heq : ∀ a : V, a = r := fun a ↦ by
      by_contra hne
      obtain ⟨c, ⟨hc, -⟩, -⟩ := hG.existsUnique_child_mem_subtreeVerts hne
      have hchild : c ∈ hG.children r r := (hG.isChild_root_iff_mem_neighborSet).mpr hc
      rw [hr] at hchild
      exact hchild
    exact ⟨fun a b ↦ (heq a).trans (heq b).symm⟩
  · rw [IsTree.isRootedLeaf_iff_forall_not_isChild]
    exact fun w hw ↦ hw.ne (Subsingleton.elim r w)

/-- The set of rooted leaves of `(G, r)` equals `{r}` if and only if `V` is a subsingleton. -/
theorem IsTree.rootedLeaves_eq_singleton_root_iff (hG : G.IsTree) (r : V) :
    IsTree.rootedLeaves hG r = {r} ↔ Subsingleton V := by
  refine ⟨fun h ↦ (IsTree.isRootedLeaf_root_iff hG r).mp
    (show r ∈ IsTree.rootedLeaves hG r by rw [h]; exact Set.mem_singleton r), fun hsub ↦ ?_⟩
  ext v
  simp only [IsTree.mem_rootedLeaves_iff, Set.mem_singleton_iff]
  exact ⟨fun _ ↦ Subsingleton.elim v r, fun hvr ↦ by
    rw [hvr]; exact (IsTree.isRootedLeaf_root_iff hG r).mpr hsub⟩

/-- `IsTree.rootedLeaves hG r = {r}` holds if and only if `Nat.card V = 1`. -/
theorem IsTree.rootedLeaves_eq_singleton_root_iff_natCard_eq_one (hG : G.IsTree) (r : V) :
    IsTree.rootedLeaves hG r = {r} ↔ Nat.card V = 1 := by
  have : Nonempty V := ⟨r⟩
  rw [IsTree.rootedLeaves_eq_singleton_root_iff, Nat.card_eq_one_iff_unique]
  exact ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- For `v ≠ r`, `G.neighborSet v = insert (hG.treeParent r v) (hG.children r v)`. -/
theorem IsTree.neighborSet_eq_insert_treeParent_children (hG : G.IsTree) {r v : V} (hv : v ≠ r) :
    G.neighborSet v = insert (hG.treeParent r v) (hG.children r v) := by
  ext u
  simp only [mem_neighborSet, Set.mem_insert_iff, IsTree.mem_children_iff,
    hG.adj_iff_isChild_or_isChild (o := r)]
  exact ⟨fun h ↦ h.elim Or.inr (fun hup ↦ Or.inl (hG.isAncestor_treeParent_of_isChild hup).symm),
    fun h ↦ h.elim (fun hp ↦ Or.inr (hp ▸ hG.isChild_treeParent hv)) Or.inl⟩

private lemma treeParent_notMem_children {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r v : V} (hv : v ≠ r) : hG.treeParent r v ∉ hG.children r v := fun hmem ↦ by
  have h1 := (hG.isChild_treeParent hv).vertexLength_eq
  have h2 := hmem.vertexLength_eq
  omega

/-- For any non-root vertex `v ≠ r`, `IsTree.IsRootedLeaf hG r v ↔ G.IsLeaf v`. -/
theorem IsTree.isRootedLeaf_iff_isLeaf_of_ne_root (hG : G.IsTree) {r v : V} (hv : v ≠ r) :
    IsTree.IsRootedLeaf hG r v ↔ G.IsLeaf v := by
  rw [isLeaf_iff_exists_neighborSet_eq_singleton,
    IsTree.neighborSet_eq_insert_treeParent_children hG hv]
  refine ⟨fun hempty ↦ ⟨hG.treeParent r v, by simp [IsTree.isRootedLeaf_iff.mp hempty]⟩, ?_⟩
  rintro ⟨w, hw⟩
  rw [IsTree.isRootedLeaf_iff_forall_not_isChild]
  intro c hc
  have hp_mem : hG.treeParent r v ∈ ({w} : Set V) := hw ▸ Set.mem_insert _ _
  have hc_mem : c ∈ ({w} : Set V) := hw ▸ Set.mem_insert_of_mem _ hc
  rw [Set.mem_singleton_iff] at hp_mem hc_mem
  exact treeParent_notMem_children hG hv (hc_mem.trans hp_mem.symm ▸ hc)

/-- For `v ≠ r` with finitely many neighbors, `IsTree.IsRootedLeaf hG r v ↔ G.degree v = 1`. -/
theorem IsTree.isRootedLeaf_iff_degree_eq_one_of_ne_root (hG : G.IsTree) {r v : V}
    [Fintype (G.neighborSet v)] (hv : v ≠ r) :
    IsTree.IsRootedLeaf hG r v ↔ G.degree v = 1 :=
  (IsTree.isRootedLeaf_iff_isLeaf_of_ne_root hG hv).trans isLeaf_iff_degree_eq_one

private lemma nontrivial_of_two_le_natCard {W : Type*} (hcard : 2 ≤ Nat.card W) : Nontrivial W := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have _ := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hcard
  have hle := Fintype.card_le_one_iff_subsingleton.mpr hnot
  omega

/-- When `2 ≤ Nat.card V`, the root `r` is never a rooted leaf of `(G, r)`. -/
theorem IsTree.not_isRootedLeaf_root_of_two_le_card (hG : G.IsTree) (r : V)
    (hcard : 2 ≤ Nat.card V) : ¬ IsTree.IsRootedLeaf hG r r := by
  rw [IsTree.isRootedLeaf_root_iff]
  have : Nontrivial V := nontrivial_of_two_le_natCard hcard
  exact not_subsingleton V

/-- When `2 ≤ Nat.card V`, every rooted leaf `v` of `(G, r)` is an undirected leaf `G.IsLeaf v`. -/
theorem IsTree.IsRootedLeaf.isLeaf {hG : G.IsTree} {r v : V} (hv : IsTree.IsRootedLeaf hG r v)
    (hcard : 2 ≤ Nat.card V) : G.IsLeaf v :=
  (IsTree.isRootedLeaf_iff_isLeaf_of_ne_root hG
    (fun hvr ↦ IsTree.not_isRootedLeaf_root_of_two_le_card hG r hcard
      (by subst hvr; exact hv))).mp hv

/-- When `2 ≤ Nat.card V`, every rooted leaf `v` with finitely many neighbors has `G.degree v = 1`.
-/
theorem IsTree.IsRootedLeaf.degree_eq_one {hG : G.IsTree} {r v : V} [Fintype (G.neighborSet v)]
    (hv : IsTree.IsRootedLeaf hG r v) (hcard : 2 ≤ Nat.card V) : G.degree v = 1 :=
  isLeaf_iff_degree_eq_one.mp (hv.isLeaf hcard)

/-- When `2 ≤ Nat.card V`, `IsTree.IsRootedLeaf hG r v ↔ G.IsLeaf v ∧ v ≠ r`. -/
theorem IsTree.isRootedLeaf_iff_isLeaf_and_ne_root (hG : G.IsTree) {r v : V}
    (hcard : 2 ≤ Nat.card V) :
    IsTree.IsRootedLeaf hG r v ↔ G.IsLeaf v ∧ v ≠ r := by
  by_cases hv : v = r
  · subst hv; simp [IsTree.not_isRootedLeaf_root_of_two_le_card hG v hcard]
  · simp [hv, IsTree.isRootedLeaf_iff_isLeaf_of_ne_root hG hv]

/-- When `2 ≤ Nat.card V` and `v` has finitely many neighbors,
`IsTree.IsRootedLeaf hG r v ↔ G.degree v = 1 ∧ v ≠ r`. -/
theorem IsTree.isRootedLeaf_iff_degree_eq_one_and_ne_root (hG : G.IsTree) {r v : V}
    [Fintype (G.neighborSet v)] (hcard : 2 ≤ Nat.card V) :
    IsTree.IsRootedLeaf hG r v ↔ G.degree v = 1 ∧ v ≠ r := by
  rw [IsTree.isRootedLeaf_iff_isLeaf_and_ne_root hG hcard, isLeaf_iff_degree_eq_one]

/-- When `2 ≤ Nat.card V`, `IsTree.rootedLeaves hG r = G.leafSet \ {r}`. -/
theorem IsTree.rootedLeaves_eq_leafSet_diff_singleton (hG : G.IsTree) (r : V)
    (hcard : 2 ≤ Nat.card V) :
    IsTree.rootedLeaves hG r = G.leafSet \ {r} := by
  ext v; simp [IsTree.isRootedLeaf_iff_isLeaf_and_ne_root hG hcard]

end RootedLeaves

section FiniteRootedLeaves

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- The `Finset` of rooted leaves of a finite tree `G` relative to root `r`. -/
@[expose] noncomputable def IsTree.rootedLeafFinset (hG : G.IsTree) (r : V) : Finset V :=
  (Set.toFinite (IsTree.rootedLeaves hG r)).toFinset

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.rootedLeafFinset`. -/
theorem IsTree.rootedLeafFinset_def (hG : G.IsTree) (r : V) :
    IsTree.rootedLeafFinset hG r = (Set.toFinite (IsTree.rootedLeaves hG r)).toFinset := rfl

@[simp, grind =]
theorem IsTree.mem_rootedLeafFinset_iff {hG : G.IsTree} {r v : V} :
    v ∈ IsTree.rootedLeafFinset hG r ↔ IsTree.IsRootedLeaf hG r v :=
  Set.Finite.mem_toFinset _

@[simp, norm_cast]
theorem IsTree.coe_rootedLeafFinset (hG : G.IsTree) (r : V) :
    (IsTree.rootedLeafFinset hG r : Set V) = IsTree.rootedLeaves hG r :=
  Set.Finite.coe_toFinset _

/-- `(IsTree.rootedLeafFinset hG r).card = (IsTree.rootedLeaves hG r).ncard`. -/
theorem IsTree.card_rootedLeafFinset (hG : G.IsTree) (r : V) :
    (IsTree.rootedLeafFinset hG r).card = (IsTree.rootedLeaves hG r).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite (IsTree.rootedLeaves hG r))).symm

/-- Every sector `hG.sector r u` in a finite rooted tree `(G, r)` contains a rooted leaf. -/
theorem IsTree.exists_rootedLeaf_in_sector (hG : G.IsTree) (r u : V) :
    ∃ ℓ ∈ IsTree.rootedLeaves hG r, ℓ ∈ hG.sector r u := by
  classical
  let s : Finset V := (Set.toFinite (hG.sector r u)).toFinset
  obtain ⟨ℓ, hℓ_mem, hℓ_max⟩ := s.exists_max_image (G.vertexLength r)
    ⟨u, (Set.Finite.mem_toFinset _).mpr (hG.self_mem_sector r u)⟩
  have hℓ_sec : ℓ ∈ hG.sector r u := (Set.Finite.mem_toFinset _).mp hℓ_mem
  refine ⟨ℓ, IsTree.isRootedLeaf_iff_forall_not_isChild.mpr fun c hc ↦ ?_, hℓ_sec⟩
  have hle := hℓ_max c ((Set.Finite.mem_toFinset _).mpr (hG.isAncestor_trans hℓ_sec hc.isAncestor))
  have hstep := hc.vertexLength_eq
  omega

/-- Every finite rooted tree `(G, r)` has at least one rooted leaf. -/
theorem IsTree.nonempty_rootedLeaves (hG : G.IsTree) (r : V) :
    (IsTree.rootedLeaves hG r).Nonempty :=
  let ⟨ℓ, hℓ, _⟩ := IsTree.exists_rootedLeaf_in_sector hG r r; ⟨ℓ, hℓ⟩

end FiniteRootedLeaves

/-! ### 2. Topological Trees, Rooted Stars, and Concrete Witnesses -/

section TopologicalTrees

variable {V V₁ V₂ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- A simple graph `G` rooted at `r` is a *topological tree* (series-reduced rooted tree) if `G` is
a tree and every vertex `v` has finitely many children relative to `r` with
`(hG.children r v).ncard ≠ 1`. -/
@[expose] def IsTopologicalTree (G : SimpleGraph V) (r : V) : Prop :=
  ∃ hG : G.IsTree, ∀ v : V, (hG.children r v).Finite ∧ (hG.children r v).ncard ≠ 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTopologicalTree`. -/
theorem isTopologicalTree_def (G : SimpleGraph V) (r : V) :
    IsTopologicalTree G r =
      (∃ hG : G.IsTree, ∀ v : V, (hG.children r v).Finite ∧ (hG.children r v).ncard ≠ 1) := rfl

/-- Equivalence unfolding `PaperLib.SimpleGraph.IsTopologicalTree`. -/
@[grind =]
theorem isTopologicalTree_iff {r : V} :
    IsTopologicalTree G r ↔
      ∃ hG : G.IsTree, ∀ v : V, (hG.children r v).Finite ∧ (hG.children r v).ncard ≠ 1 := Iff.rfl

/-- Every topological tree is a tree. -/
theorem IsTopologicalTree.isTree {r : V} (h : IsTopologicalTree G r) : G.IsTree := h.1

/-- In a topological tree `(G, r)`, every vertex has finitely many children. -/
theorem IsTopologicalTree.finite_children {r : V} (h : IsTopologicalTree G r) (v : V) :
    (h.isTree.children r v).Finite := (h.2 v).1

/-- In a topological tree `(G, r)`, no vertex has outdegree `1`. -/
theorem IsTopologicalTree.ncard_children_ne_one {r : V} (h : IsTopologicalTree G r)
    {hG : G.IsTree} (v : V) : (hG.children r v).ncard ≠ 1 := by
  have hsub : hG = h.isTree := Subsingleton.elim _ _; subst hsub; exact (h.2 v).2

private theorem isTopologicalTree_of_rootedTreeIso {r₁ : V₁} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) (h : IsTopologicalTree G₁ r₁) :
    IsTopologicalTree G₂ r₂ := by
  obtain ⟨hG₁, hchild⟩ := h
  have hG₂ : G₂.IsTree := (RootedTreeIso.isTree_iff φ).mp hG₁
  refine ⟨hG₂, fun w ↦ ?_⟩
  obtain ⟨u, hu⟩ := φ.val.surjective w
  have hφu : φ u = w := hu
  subst hφu
  have hinj : Function.Injective φ := φ.val.injective
  rw [RootedTreeIso.children_image φ hG₁ hG₂ u]
  exact ⟨(hchild u).1.image φ, by rw [Set.ncard_image_of_injective _ hinj]; exact (hchild u).2⟩

/-- Rooted tree isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsTopologicalTree`. -/
theorem RootedTreeIso.isTopologicalTree_iff {r₁ : V₁} {r₂ : V₂}
    (φ : RootedTreeIso G₁ r₁ G₂ r₂) :
    IsTopologicalTree G₁ r₁ ↔ IsTopologicalTree G₂ r₂ :=
  ⟨isTopologicalTree_of_rootedTreeIso φ, isTopologicalTree_of_rootedTreeIso φ.symm⟩

/-- Every rooted full `m`-ary tree with `m ≠ 1` is a topological tree. -/
theorem IsRootedFullKaryTree.isTopologicalTree {r : V} {m : ℕ}
    (h : G.IsRootedFullKaryTree r m) (hm : m ≠ 1) : IsTopologicalTree G r := by
  obtain ⟨hG, hfull⟩ := isRootedFullKaryTree_iff.mp h
  refine ⟨hG, fun v ↦ ?_⟩
  rcases hfull v with hempty | ⟨hfin, hcard⟩
  · rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
  · exact ⟨hfin, hcard ▸ hm⟩

/-- In a nontrivial topological tree (`2 ≤ Nat.card V`), rooted leaves coincide with undirected
leaves (`IsTree.rootedLeaves hG r = G.leafSet`). -/
theorem IsTopologicalTree.rootedLeaves_eq_leafSet {r : V} (h : IsTopologicalTree G r)
    {hG : G.IsTree} (hcard : 2 ≤ Nat.card V) :
    IsTree.rootedLeaves hG r = G.leafSet := by
  rw [IsTree.rootedLeaves_eq_leafSet_diff_singleton hG r hcard]
  have hr_not_leaf : ¬ G.IsLeaf r := by
    rw [isLeaf_iff_ncard_neighborSet_eq_one,
      show G.neighborSet r = hG.children r r from Set.ext fun _ ↦
        (hG.isChild_root_iff_mem_neighborSet).symm]
    exact h.ncard_children_ne_one r
  ext v
  simp only [Set.mem_sdiff, mem_leafSet_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro hv rfl
  exact hr_not_leaf hv

/-- In `starGraph r` rooted at `r`, the child set of the center `r` is `{r}ᶜ`. -/
theorem children_starGraph_center (r : V) :
    (isTree_starGraph r).children r r = {r}ᶜ := by
  ext v
  rw [IsTree.mem_children_iff, (isTree_starGraph r).isChild_root_iff_mem_neighborSet,
    mem_neighborSet, starGraph_adj_center_iff, Set.mem_compl_iff, Set.mem_singleton_iff, ne_comm]

/-- In `starGraph r` rooted at `r`, every non-center vertex `v ≠ r` has no children. -/
theorem children_starGraph_of_ne {r v : V} (hv : v ≠ r) :
    (isTree_starGraph r).children r v = ∅ := by
  ext w
  simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
  intro hchild
  rcases (starGraph_adj.mp hchild.adj).2 with rfl | rfl
  · exact hv rfl
  · exact hchild.ne_root rfl

end TopologicalTrees

section FiniteTopologicalTrees

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- On a finite tree `(G, r)`, `IsTopologicalTree G r` holds iff no vertex has outdegree `1`. -/
theorem IsTree.isTopologicalTree_iff_forall_ncard_children_ne_one (hG : G.IsTree) {r : V} :
    IsTopologicalTree G r ↔ ∀ v : V, (hG.children r v).ncard ≠ 1 :=
  ⟨fun h v ↦ h.ncard_children_ne_one v, fun h ↦ ⟨hG, fun v ↦ ⟨Set.toFinite _, h v⟩⟩⟩

/-- `(starGraph r, r)` on a finite vertex type is a topological tree iff `Nat.card V ≠ 2`. -/
theorem isTopologicalTree_starGraph_iff (r : V) :
    IsTopologicalTree (starGraph r) r ↔ Nat.card V ≠ 2 := by
  classical
  have _ := Fintype.ofFinite V
  rw [IsTree.isTopologicalTree_iff_forall_ncard_children_ne_one (isTree_starGraph r)]
  have hcompl : ({r}ᶜ : Set V).ncard = Nat.card V - 1 := by
    have hadd := Set.ncard_add_ncard_compl ({r} : Set V)
    rw [Set.ncard_singleton] at hadd; omega
  have hpos : 1 ≤ Nat.card V := by have : Nonempty V := ⟨r⟩; exact Nat.card_pos
  refine ⟨fun h ↦ ?_, fun hcard v ↦ ?_⟩
  · have hr := h r; rw [children_starGraph_center, hcompl] at hr; omega
  · by_cases hv : v = r
    · subst hv; rw [children_starGraph_center, hcompl]; omega
    · rw [children_starGraph_of_ne hv]; simp

/-- On a finite vertex type with `Nat.card V ≠ 2`, `(starGraph r, r)` is a topological tree. -/
theorem IsTree.isTopologicalTree_starGraph (r : V) (hcard : Nat.card V ≠ 2) :
    IsTopologicalTree (starGraph r) r :=
  (isTopologicalTree_starGraph_iff r).mpr hcard

end FiniteTopologicalTrees

section TopologicalTreeWitnesses

/-- Boundary witness: `pathGraph 1` rooted at `0` is a topological tree. -/
theorem isTopologicalTree_pathGraph_one :
    IsTopologicalTree (pathGraph 1) (0 : Fin 1) := by
  have hT : (pathGraph 1).IsTree := IsTree.of_subsingleton
  refine (IsTree.isTopologicalTree_iff_forall_ncard_children_ne_one hT).mpr fun v ↦ ?_
  have hempty : hT.children 0 v = ∅ :=
    Set.eq_empty_of_forall_notMem fun w hc ↦ hc.ne (Subsingleton.elim v w)
  simp [hempty]

/-- Positive `[Nontrivial]` witness: `starGraph (none : Option (Fin 3))` rooted at `none` is a
topological tree. -/
theorem isTopologicalTree_starGraph_option_fin_three :
    IsTopologicalTree (starGraph (none : Option (Fin 3))) none :=
  IsTree.isTopologicalTree_starGraph none (by simp [Nat.card_eq_fintype_card])

/-- Negative `[Nontrivial]` witness: `pathGraph 3` rooted at `0` is not a topological tree. -/
theorem not_isTopologicalTree_pathGraph_three :
    ¬ IsTopologicalTree (pathGraph 3) (0 : Fin 3) := by
  intro h
  have hchild_eq : h.isTree.children 0 0 = {(1 : Fin 3)} := by
    ext x
    rw [IsTree.mem_children_iff, h.isTree.isChild_root_iff_mem_neighborSet, mem_neighborSet]
    fin_cases x <;> decide
  exact h.ncard_children_ne_one 0 (by rw [hchild_eq, Set.ncard_singleton])

end TopologicalTreeWitnesses

/-! ### 3. `CanonTree` Suppression and Tree Invariants -/

section CanonTreeSuppression

private lemma mem_size_lt_node {cs : List CanonTree} {c : CanonTree} (hc : c ∈ cs) :
    c.size < (CanonTree.node cs).size := by
  rw [CanonTree.size_node]
  have hle := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) c.size (List.mem_map_of_mem hc)
  omega

private lemma CanonTree.recOnChildren {P : CanonTree → Prop}
    (h : ∀ cs : List CanonTree, (∀ c ∈ cs, P c) → P (.node cs)) (t : CanonTree) : P t := by
  suffices ∀ n (t : CanonTree), t.size ≤ n → P t from this t.size t le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨cs⟩ hle
    exact h cs fun c hc ↦ ih c.size (lt_of_lt_of_le (mem_size_lt_node hc) hle) c le_rfl

/-- Topological-tree predicate on `CanonTree`: every node has `children.length ≠ 1`. -/
@[expose] def CanonTree.IsTopological : CanonTree → Prop
  | .node cs => cs.length ≠ 1 ∧ listTopological cs
where
  /-- Recursive topological-tree predicate on lists of `CanonTree` children. -/
  listTopological : List CanonTree → Prop
    | [] => True
    | c :: cs => CanonTree.IsTopological c ∧ listTopological cs

private lemma CanonTree.listTopological_iff_forall (cs : List CanonTree) :
    CanonTree.IsTopological.listTopological cs ↔ ∀ c ∈ cs, CanonTree.IsTopological c := by
  induction cs with
  | nil => simp [CanonTree.IsTopological.listTopological]
  | cons c cs ih => simp [CanonTree.IsTopological.listTopological, ih]

@[grind =]
theorem CanonTree.isTopological_node {cs : List CanonTree} :
    CanonTree.IsTopological (CanonTree.node cs) ↔
      cs.length ≠ 1 ∧ ∀ c ∈ cs, CanonTree.IsTopological c := by
  rw [CanonTree.IsTopological, CanonTree.listTopological_iff_forall]

/-- Unary-branch suppression on `CanonTree`: maps `node [] ↦ node []`, `node [c] ↦ c.suppress`,
and `node cs ↦ node ((cs.map suppress).mergeSort (· ≤ ·))` when `cs` has at least `2` children. -/
@[expose] def CanonTree.suppress : CanonTree → CanonTree
  | .node [] => .node []
  | .node [c] => CanonTree.suppress c
  | .node (c₁ :: c₂ :: cs) =>
    .node ((CanonTree.suppress c₁ :: CanonTree.suppress c₂ :: suppressList cs).mergeSort (· ≤ ·))
where
  /-- Elementwise suppression across a list of `CanonTree` children. -/
  suppressList : List CanonTree → List CanonTree
    | [] => []
    | t :: ts => CanonTree.suppress t :: suppressList ts

private lemma CanonTree.suppressList_eq_map (cs : List CanonTree) :
    CanonTree.suppress.suppressList cs = cs.map CanonTree.suppress := by
  induction cs with
  | nil => rfl
  | cons t ts ih => simp [CanonTree.suppress.suppressList, ih]

@[simp, grind =]
theorem CanonTree.suppress_node_nil :
    CanonTree.suppress (CanonTree.node []) = CanonTree.node [] := rfl

@[simp, grind =]
theorem CanonTree.suppress_node_singleton (c : CanonTree) :
    CanonTree.suppress (CanonTree.node [c]) = CanonTree.suppress c := rfl

@[simp, grind =]
theorem CanonTree.suppress_node_cons_cons (c₁ c₂ : CanonTree) (cs : List CanonTree) :
    CanonTree.suppress (CanonTree.node (c₁ :: c₂ :: cs)) =
      CanonTree.node (((c₁ :: c₂ :: cs).map CanonTree.suppress).mergeSort (· ≤ ·)) := by
  simp [CanonTree.suppress, CanonTree.suppressList_eq_map]

/-- For `cs.length ≠ 1`, `CanonTree.suppress (CanonTree.node cs)` maps `suppress` and sorts `cs`.
-/
theorem CanonTree.suppress_node_of_length_ne_one {cs : List CanonTree} (h : cs.length ≠ 1) :
    CanonTree.suppress (CanonTree.node cs) =
      CanonTree.node ((cs.map CanonTree.suppress).mergeSort (· ≤ ·)) := by
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
  · simp
  · exact (h rfl).elim
  · exact CanonTree.suppress_node_cons_cons c₁ c₂ cs

/-- Definitional pattern characterization of `PaperLib.SimpleGraph.CanonTree.suppress`. -/
theorem CanonTree.suppress_def (cs : List CanonTree) :
    CanonTree.suppress (CanonTree.node cs) =
      match cs with
      | [] => CanonTree.node []
      | [c] => CanonTree.suppress c
      | _ => CanonTree.node ((cs.map CanonTree.suppress).mergeSort (· ≤ ·)) := by
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩ <;> simp

/-- Number of leaves (`CanonTree.node []` subtrees) in a `CanonTree`. -/
@[expose] def CanonTree.leafCount : CanonTree → ℕ
  | .node [] => 1
  | .node (c :: cs) => CanonTree.leafCount c + listLeafCount cs
where
  /-- Sum of `leafCount` across a list of `CanonTree` children. -/
  listLeafCount : List CanonTree → ℕ
    | [] => 0
    | t :: ts => CanonTree.leafCount t + listLeafCount ts

private lemma CanonTree.listLeafCount_eq_sum (cs : List CanonTree) :
    CanonTree.leafCount.listLeafCount cs = (cs.map CanonTree.leafCount).sum := by
  induction cs with
  | nil => rfl
  | cons t ts ih => simp [CanonTree.leafCount.listLeafCount, ih]

@[simp, grind =]
theorem CanonTree.leafCount_node_nil : CanonTree.leafCount (CanonTree.node []) = 1 := rfl

@[simp, grind =]
theorem CanonTree.leafCount_node_cons (c : CanonTree) (cs : List CanonTree) :
    CanonTree.leafCount (CanonTree.node (c :: cs)) =
      ((c :: cs).map CanonTree.leafCount).sum := by
  simp [CanonTree.leafCount, CanonTree.listLeafCount_eq_sum]

/-- For `cs ≠ []`, `CanonTree.leafCount (CanonTree.node cs) = (cs.map CanonTree.leafCount).sum`.
-/
theorem CanonTree.leafCount_node_of_ne_nil {cs : List CanonTree} (h : cs ≠ []) :
    CanonTree.leafCount (CanonTree.node cs) = (cs.map CanonTree.leafCount).sum := by
  cases cs with
  | nil => exact (h rfl).elim
  | cons c cs => exact CanonTree.leafCount_node_cons c cs

/-- Definitional characterization of `PaperLib.SimpleGraph.CanonTree.leafCount`. -/
theorem CanonTree.leafCount_def (cs : List CanonTree) :
    CanonTree.leafCount (CanonTree.node cs) =
      if cs = [] then 1 else (cs.map CanonTree.leafCount).sum := by
  cases cs <;> simp

/-- Suppressing unary branches on any `CanonTree` yields a canonical `CanonTree` (`IsCanon`). -/
theorem CanonTree.isCanon_suppress (t : CanonTree) : (CanonTree.suppress t).IsCanon := by
  refine CanonTree.recOnChildren (P := fun t ↦ (CanonTree.suppress t).IsCanon) (fun cs ih ↦ ?_) t
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
  · simp
  · simpa using ih c₁ (by simp)
  · rw [CanonTree.suppress_node_cons_cons, CanonTree.isCanon_node]
    refine ⟨List.pairwise_mergeSort' (· ≤ ·) _, fun x hx ↦ ?_⟩
    rw [List.mem_mergeSort, List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact ih c hc

/-- Suppressing unary branches on any `CanonTree` yields a topological `CanonTree`. -/
theorem CanonTree.isTopological_suppress (t : CanonTree) :
    CanonTree.IsTopological (CanonTree.suppress t) := by
  refine CanonTree.recOnChildren (P := fun t ↦ CanonTree.IsTopological (CanonTree.suppress t))
    (fun cs ih ↦ ?_) t
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
  · simp [CanonTree.isTopological_node]
  · simpa using ih c₁ (by simp)
  · rw [CanonTree.suppress_node_cons_cons, CanonTree.isTopological_node]
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rw [List.mem_mergeSort, List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact ih c hc

/-- A canonical (`IsCanon`) and topological (`IsTopological`) `CanonTree` is fixed by `suppress`. -/
theorem CanonTree.suppress_eq_self_of_isTopological {t : CanonTree}
    (hc : t.IsCanon) (ht : CanonTree.IsTopological t) : CanonTree.suppress t = t := by
  revert hc ht
  refine CanonTree.recOnChildren
    (P := fun t ↦ t.IsCanon → CanonTree.IsTopological t → CanonTree.suppress t = t)
    (fun cs ih hcanon htop ↦ ?_) t
  rw [CanonTree.isCanon_node] at hcanon
  rw [CanonTree.isTopological_node] at htop
  rw [CanonTree.suppress_node_of_length_ne_one htop.1]
  have hmap : cs.map CanonTree.suppress = cs := by
    simpa using List.map_congr_left (g := id) fun c hc_mem ↦
      ih c hc_mem (hcanon.2 c hc_mem) (htop.2 c hc_mem)
  rw [hmap]
  exact congrArg CanonTree.node <|
    (List.mergeSort_perm cs (· ≤ ·)).eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) cs) hcanon.1

/-- `CanonTree.suppress` is idempotent. -/
@[simp]
theorem CanonTree.suppress_idem (t : CanonTree) :
    CanonTree.suppress (CanonTree.suppress t) = CanonTree.suppress t :=
  CanonTree.suppress_eq_self_of_isTopological
    (CanonTree.isCanon_suppress t) (CanonTree.isTopological_suppress t)

/-- Every `CanonTree` has positive `leafCount`. -/
theorem CanonTree.leafCount_pos (t : CanonTree) : 0 < CanonTree.leafCount t := by
  refine CanonTree.recOnChildren (P := fun t ↦ 0 < CanonTree.leafCount t) (fun cs ih ↦ ?_) t
  rcases cs with _ | ⟨c, cs⟩
  · simp
  · rw [CanonTree.leafCount_node_cons]; simp only [List.map_cons, List.sum_cons]
    have hc := ih c (by simp); omega

/-- Suppressing unary branches preserves `CanonTree.leafCount`. -/
@[simp, grind =]
theorem CanonTree.leafCount_suppress (t : CanonTree) :
    CanonTree.leafCount (CanonTree.suppress t) = CanonTree.leafCount t := by
  refine CanonTree.recOnChildren
    (P := fun t ↦ CanonTree.leafCount (CanonTree.suppress t) = CanonTree.leafCount t)
    (fun cs ih ↦ ?_) t
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
  · rfl
  · simpa using ih c₁ (by simp)
  · set l := c₁ :: c₂ :: cs
    have hne_sort : ((l.map CanonTree.suppress).mergeSort (· ≤ ·)) ≠ [] := by
      intro h; have := congrArg List.length h; simp [l] at this
    rw [CanonTree.suppress_node_cons_cons, CanonTree.leafCount_node_of_ne_nil hne_sort,
      CanonTree.leafCount_node_of_ne_nil (by simp [l])]
    rw [((List.mergeSort_perm (l.map CanonTree.suppress) (· ≤ ·)).map CanonTree.leafCount).sum_eq,
      List.map_map]
    exact congrArg List.sum (List.map_congr_left fun c hc_mem ↦ ih c hc_mem)

private lemma ncard_sector_lt_of_isChild {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {r v c : V} (hvc : hG.IsChild r v c) :
    (hG.sector r c).ncard < (hG.sector r v).ncard :=
  Set.ncard_lt_ncard
    ⟨fun _ hw ↦ hG.isAncestor_trans hvc.isAncestor hw,
      fun hsub ↦ hG.notMem_sector_of_isChild hvc (hsub (hG.self_mem_sector r v))⟩
    (Set.toFinite _)

private lemma IsTree.recOnSector {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) {P : V → Prop} (h : ∀ v : V, (∀ c ∈ hG.children r v, P c) → P v) (v : V) : P v := by
  suffices ∀ n (v : V), (hG.sector r v).ncard ≤ n → P v from this _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact fun v hle ↦ h v fun c hc ↦
      ih _ (lt_of_lt_of_le (ncard_sector_lt_of_isChild hG hc) hle) c le_rfl

/-- `CanonTree.leafCount (canonLabel G hG r v)` counts the rooted leaves of `(G, r)` in
`hG.sector r v`. -/
theorem canonLabel_leafCount_eq_ncard_sector_inter_rootedLeaves {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) (r v : V) :
    CanonTree.leafCount (canonLabel G hG r v) =
      (hG.sector r v ∩ IsTree.rootedLeaves hG r).ncard := by
  classical
  have _ := Fintype.ofFinite V
  refine IsTree.recOnSector hG r (P := fun v ↦
    CanonTree.leafCount (canonLabel G hG r v) = (hG.sector r v ∩ IsTree.rootedLeaves hG r).ncard)
    (fun v ih ↦ ?_) v
  rw [canonLabel_eq_node_sort G hG r v]
  set s := (hG.children r v).toFinset
  set cs := Multiset.sort (s.val.map (canonLabel G hG r)) (· ≤ ·)
  by_cases hempty : hG.children r v = ∅
  · have hs : s = ∅ := by ext x; simp [s, hempty]
    have hcs : cs = [] := by simp [cs, hs]
    have hsec : hG.sector r v = {v} := IsTree.isRootedLeaf_iff_sector_eq_singleton.mp hempty
    have hinter : hG.sector r v ∩ IsTree.rootedLeaves hG r = {v} := by
      rw [hsec]
      exact Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hempty)
    rw [hcs, CanonTree.leafCount_node_nil, hinter, Set.ncard_singleton]
  · obtain ⟨c₀, hc₀⟩ := Set.ne_empty_iff_nonempty.mp hempty
    have hcs_ne : cs ≠ [] := by
      intro hnil
      have hmem : canonLabel G hG r c₀ ∈ cs := by
        rw [← Multiset.mem_coe, Multiset.sort_eq]
        exact Multiset.mem_map_of_mem _ (Set.mem_toFinset.mpr hc₀)
      rw [hnil] at hmem; cases hmem
    rw [CanonTree.leafCount_node_of_ne_nil hcs_ne]
    have hsum : (cs.map CanonTree.leafCount).sum =
        ∑ c ∈ s, CanonTree.leafCount (canonLabel G hG r c) := by
      change Multiset.sum (Multiset.map CanonTree.leafCount (cs : Multiset CanonTree)) = _
      rw [Multiset.sort_eq, Multiset.map_map]; rfl
    rw [hsum, Finset.sum_congr rfl fun c hc ↦ ih c (Set.mem_toFinset.mp hc)]
    let f : V → Finset V := fun c ↦ (hG.sector r c ∩ IsTree.rootedLeaves hG r).toFinset
    simp_rw [show ∀ c, (hG.sector r c ∩ IsTree.rootedLeaves hG r).ncard = (f c).card from
      fun _ ↦ Set.ncard_eq_toFinset_card' _]
    have hdisj : (s : Set V).PairwiseDisjoint f := by
      intro c₁ hc₁ c₂ hc₂ hne_c
      rw [Function.onFun, Finset.disjoint_left]
      rw [Finset.mem_coe, Set.mem_toFinset] at hc₁ hc₂
      intro w hw₁ hw₂
      have hw₁' : w ∈ hG.sector r c₁ ∩ IsTree.rootedLeaves hG r := Set.mem_toFinset.mp hw₁
      have hw₂' : w ∈ hG.sector r c₂ ∩ IsTree.rootedLeaves hG r := Set.mem_toFinset.mp hw₂
      exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc₁ hc₂ hne_c) hw₁'.1 hw₂'.1
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext w
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_inter_iff, s, f]
    rw [hG.sector_eq_insert_biUnion_children r v]
    simp only [Set.mem_insert_iff, Set.mem_iUnion, IsTree.mem_children_iff,
      IsTree.mem_rootedLeaves_iff]
    exact ⟨fun ⟨c, hc, hwc, hwl⟩ ↦ ⟨Or.inr ⟨c, hc, hwc⟩, hwl⟩,
      fun ⟨h, hwl⟩ ↦ h.elim (fun hvw ↦ (hempty (hvw ▸ hwl)).elim) fun ⟨c, hc, hwc⟩ ↦
        ⟨c, hc, hwc, hwl⟩⟩

/-- For any finite rooted tree `(G, r)`, `CanonTree.leafCount (canonLabel G hG r r)` equals
`(IsTree.rootedLeaves hG r).ncard`. -/
theorem canonLabel_leafCount_eq_ncard_rootedLeaves {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) (r : V) :
    CanonTree.leafCount (canonLabel G hG r r) = (IsTree.rootedLeaves hG r).ncard := by
  rw [canonLabel_leafCount_eq_ncard_sector_inter_rootedLeaves G hG r r, hG.sector_root r,
    Set.univ_inter]

/-- `CanonTree.IsTopological (canonLabel G hG r v)` holds iff every vertex in `hG.sector r v` has
outdegree `≠ 1`. -/
theorem isTopological_canonLabel_iff_forall_sector {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) (r v : V) :
    CanonTree.IsTopological (canonLabel G hG r v) ↔
      ∀ w ∈ hG.sector r v, (hG.children r w).ncard ≠ 1 := by
  classical
  have _ := Fintype.ofFinite V
  refine IsTree.recOnSector hG r
    (P := fun v ↦ CanonTree.IsTopological (canonLabel G hG r v) ↔
      ∀ w ∈ hG.sector r v, (hG.children r w).ncard ≠ 1) (fun v ih ↦ ?_) v
  rw [canonLabel_eq_node_sort G hG r v, CanonTree.isTopological_node]
  set s := (hG.children r v).toFinset
  have hlen : (Multiset.sort (s.val.map (canonLabel G hG r)) (· ≤ ·)).length =
      (hG.children r v).ncard := by
    rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def,
      Set.ncard_eq_toFinset_card' (hG.children r v)]
  have hmem_sort : ∀ t : CanonTree,
      t ∈ Multiset.sort (s.val.map (canonLabel G hG r)) (· ≤ ·) ↔
        ∃ c ∈ hG.children r v, canonLabel G hG r c = t := fun t ↦ by
    rw [← Multiset.mem_coe, Multiset.sort_eq, Multiset.mem_map]; simp [s]
  rw [hlen]
  refine ⟨fun ⟨hv_card, hcs⟩ w hw ↦ ?_, fun hall ↦ ⟨hall v (hG.self_mem_sector r v), fun t ht ↦ ?_⟩⟩
  · rw [hG.sector_eq_insert_biUnion_children r v] at hw
    rcases hw with rfl | hw'
    · exact hv_card
    · simp only [Set.mem_iUnion] at hw'
      obtain ⟨c, hc, hwc⟩ := hw'
      exact (ih c hc).mp (hcs _ ((hmem_sort _).mpr ⟨c, hc, rfl⟩)) w hwc
  · obtain ⟨c, hc, rfl⟩ := (hmem_sort t).mp ht
    exact (ih c hc).mpr fun w hwc ↦ hall w (hG.isAncestor_trans hc.isAncestor hwc)

/-- A finite rooted tree `(G, r)` is a topological tree iff
`CanonTree.IsTopological (canonLabel G hG r r)`. -/
theorem isTopologicalTree_iff_isTopological_canonLabel {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) (r : V) :
    IsTopologicalTree G r ↔ CanonTree.IsTopological (canonLabel G hG r r) := by
  rw [IsTree.isTopologicalTree_iff_forall_ncard_children_ne_one hG,
    isTopological_canonLabel_iff_forall_sector G hG r r, hG.sector_root r]
  simp

end CanonTreeSuppression

/-! ### 4. Outdegree-`1` Vertex Suppression on Finite Rooted Trees -/

section KeptVerts

variable {V : Type*} {G : SimpleGraph V}

/-- The set of *kept vertices* of `(G, r)` under outdegree-`1` suppression:
`{v | (hG.children r v).ncard ≠ 1}`. -/
@[expose] def IsTree.keptVerts (hG : G.IsTree) (r : V) : Set V :=
  {v : V | (hG.children r v).ncard ≠ 1}

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.keptVerts`. -/
theorem IsTree.keptVerts_def (hG : G.IsTree) (r : V) :
    IsTree.keptVerts hG r = {v : V | (hG.children r v).ncard ≠ 1} := rfl

@[simp, grind =]
theorem IsTree.mem_keptVerts_iff {hG : G.IsTree} {r v : V} :
    v ∈ IsTree.keptVerts hG r ↔ (hG.children r v).ncard ≠ 1 := Iff.rfl

/-- Every rooted leaf of `(G, r)` belongs to `IsTree.keptVerts hG r`. -/
theorem IsTree.rootedLeaves_subset_keptVerts (hG : G.IsTree) (r : V) :
    IsTree.rootedLeaves hG r ⊆ IsTree.keptVerts hG r := fun _ hv ↦ by
  rw [IsTree.mem_keptVerts_iff, hv]; simp

end KeptVerts

section SuppressedTree

/-- On a finite vertex type, `IsTree.keptVerts hG r` is nonempty. -/
theorem IsTree.nonempty_keptVerts {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : (IsTree.keptVerts hG r).Nonempty :=
  (IsTree.nonempty_rootedLeaves hG r).mono (IsTree.rootedLeaves_subset_keptVerts hG r)

instance instNonemptyKeptVerts {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : Nonempty (IsTree.keptVerts hG r) :=
  (IsTree.nonempty_keptVerts hG r).to_subtype

/-- In a finite rooted tree `(G, r)`, `IsTree.collapseMap hG r v` walks down from `v` along unique
children while `(hG.children r ·).ncard = 1`, returning the first descendant in
`IsTree.keptVerts hG r`. -/
noncomputable def IsTree.collapseMap {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r v : V) : IsTree.keptVerts hG r :=
  if hv : (hG.children r v).ncard ≠ 1 then
    ⟨v, IsTree.mem_keptVerts_iff.mpr hv⟩
  else
    IsTree.collapseMap hG r (Classical.choose (Set.ncard_eq_one.mp (not_ne_iff.mp hv)))
termination_by (hG.sector r v).ncard
decreasing_by
  have hc_spec := Classical.choose_spec (Set.ncard_eq_one.mp (not_ne_iff.mp hv))
  have hc : hG.IsChild r v (Classical.choose (Set.ncard_eq_one.mp (not_ne_iff.mp hv))) :=
    Set.singleton_subset_iff.mp hc_spec.symm.subset
  exact ncard_sector_lt_of_isChild hG hc

/-- Unfolding equation for `PaperLib.SimpleGraph.IsTree.collapseMap`. -/
theorem IsTree.collapseMap_def {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r v : V) :
    IsTree.collapseMap hG r v =
      if hv : (hG.children r v).ncard ≠ 1 then
        ⟨v, IsTree.mem_keptVerts_iff.mpr hv⟩
      else
        IsTree.collapseMap hG r (Classical.choose (Set.ncard_eq_one.mp (not_ne_iff.mp hv))) := by
  rw [IsTree.collapseMap]

/-- `IsTree.collapseMap hG r` fixes every vertex already belonging to `IsTree.keptVerts hG r`. -/
theorem IsTree.collapseMap_of_mem_keptVerts {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {r v : V} (hv : v ∈ IsTree.keptVerts hG r) :
    IsTree.collapseMap hG r v = ⟨v, hv⟩ := by
  have hv' : (hG.children r v).ncard ≠ 1 := IsTree.mem_keptVerts_iff.mp hv
  rw [IsTree.collapseMap_def, dite_eq_left_of_eq_true (eq_true hv')]

@[simp, grind =]
theorem IsTree.collapseMap_coe {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (u : IsTree.keptVerts hG r) :
    IsTree.collapseMap hG r u.val = u :=
  IsTree.collapseMap_of_mem_keptVerts hG u.property

/-- If `v` has a unique child `c`, `IsTree.collapseMap hG r v` steps to
`IsTree.collapseMap hG r c`. -/
theorem IsTree.collapseMap_of_children_eq_singleton {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {r v c : V} (hc : hG.children r v = {c}) :
    IsTree.collapseMap hG r v = IsTree.collapseMap hG r c := by
  have hcard : (hG.children r v).ncard = 1 := by rw [hc, Set.ncard_singleton]
  have hnot : ¬ (hG.children r v).ncard ≠ 1 := not_not.mpr hcard
  rw [IsTree.collapseMap_def]
  simp only [hnot, ↓reduceDIte]
  have hchoose := Classical.choose_spec (Set.ncard_eq_one.mp (not_ne_iff.mp hnot))
  rw [Set.singleton_eq_singleton_iff.mp (hchoose.symm.trans hc)]

/-- Every vertex `v` is an ancestor of `(IsTree.collapseMap hG r v).1` in `(G, r)`. -/
theorem IsTree.isAncestor_collapseMap {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r v : V) :
    hG.IsAncestor r v (IsTree.collapseMap hG r v).val := by
  refine IsTree.recOnSector hG r (P := fun v ↦ hG.IsAncestor r v (IsTree.collapseMap hG r v).val)
    (fun v ih ↦ ?_) v
  by_cases hv : v ∈ IsTree.keptVerts hG r
  · rw [IsTree.collapseMap_of_mem_keptVerts hG hv]; exact hG.isAncestor_refl r v
  · obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp (not_ne_iff.mp hv)
    have hchild : c ∈ hG.children r v := Set.singleton_subset_iff.mp hc.symm.subset
    rw [IsTree.collapseMap_of_children_eq_singleton hG hc]
    exact hG.isAncestor_trans hchild.isAncestor (ih c hchild)

/-- Collapsing never decreases root distance:
`G.dist r v ≤ G.dist r (IsTree.collapseMap hG r v).1`. -/
theorem IsTree.dist_le_dist_collapseMap {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r v : V) :
    G.dist r v ≤ G.dist r (IsTree.collapseMap hG r v).val :=
  hG.vertexLength_le_of_isAncestor (IsTree.isAncestor_collapseMap hG r v)

/-- For any child `c` of `u`, `G.dist r u < G.dist r (IsTree.collapseMap hG r c).1`. -/
theorem IsTree.dist_lt_dist_collapseMap_of_isChild {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {r u c : V} (hc : hG.IsChild r u c) :
    G.dist r u < G.dist r (IsTree.collapseMap hG r c).val := by
  have hstep := hc.vertexLength_eq
  rw [vertexLength_def, vertexLength_def] at hstep
  have hle := IsTree.dist_le_dist_collapseMap hG r c
  omega

/-- Universal property of `collapseMap`: a kept vertex `x` descends from
`(IsTree.collapseMap hG r v).1` iff it descends from `v`. -/
theorem IsTree.isAncestor_collapseMap_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r v : V) (x : IsTree.keptVerts hG r) :
    hG.IsAncestor r (IsTree.collapseMap hG r v).val x.val ↔ hG.IsAncestor r v x.val := by
  refine ⟨hG.isAncestor_trans (IsTree.isAncestor_collapseMap hG r v), ?_⟩
  refine IsTree.recOnSector hG r
    (P := fun v ↦ hG.IsAncestor r v x.val → hG.IsAncestor r (IsTree.collapseMap hG r v).val x.val)
    (fun v ih hvx ↦ ?_) v
  by_cases hv : v ∈ IsTree.keptVerts hG r
  · rwa [IsTree.collapseMap_of_mem_keptVerts hG hv]
  · obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp (not_ne_iff.mp hv)
    have hchild : c ∈ hG.children r v := Set.singleton_subset_iff.mp hc.symm.subset
    have hne : x.val ≠ v := fun h ↦ hv (h ▸ x.property)
    obtain ⟨c', ⟨hvc', hxc'⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := x.val)).mp ⟨hvx, hne⟩
    have hc'eq : c' = c := Set.mem_singleton_iff.mp (hc ▸ show c' ∈ hG.children r v from hvc')
    rw [hc'eq] at hxc'
    rw [IsTree.collapseMap_of_children_eq_singleton hG hc]
    exact ih c hchild hxc'

/-- The root vertex in `V` of `suppressedTree G hG r`, obtained by collapsing from `r`. -/
@[expose] noncomputable def IsTree.suppressedRoot {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : V :=
  (IsTree.collapseMap hG r r).val

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.suppressedRoot`. -/
theorem IsTree.suppressedRoot_def {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    IsTree.suppressedRoot hG r = (IsTree.collapseMap hG r r).val := rfl

/-- The suppressed root `IsTree.suppressedRoot hG r` belongs to `IsTree.keptVerts hG r`. -/
theorem IsTree.suppressedRoot_mem_keptVerts {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    IsTree.suppressedRoot hG r ∈ IsTree.keptVerts hG r :=
  (IsTree.collapseMap hG r r).property

/-- Every kept vertex `x : IsTree.keptVerts hG r` has `IsTree.suppressedRoot hG r` as an ancestor
in `(G, r)`. -/
theorem IsTree.isAncestor_suppressedRoot {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (x : IsTree.keptVerts hG r) :
    hG.IsAncestor r (IsTree.suppressedRoot hG r) x.val :=
  (IsTree.isAncestor_collapseMap_iff hG r r x).mpr (hG.isAncestor_root r x.val)

/-- The *outdegree-`1`-suppressed tree* of a finite rooted tree `(G, r)` on `IsTree.keptVerts hG r`,
where `u` and `v` are adjacent iff a child of `u.1` collapses to `v` or vice versa. -/
@[expose] def suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree) (r : V) :
    SimpleGraph (IsTree.keptVerts hG r) where
  Adj u v :=
    (∃ c ∈ hG.children r u.val, IsTree.collapseMap hG r c = v) ∨
      (∃ c ∈ hG.children r v.val, IsTree.collapseMap hG r c = u)
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := by
    rcases h with ⟨c, hc, heq⟩ | ⟨c, hc, heq⟩ <;>
    · have hlt := IsTree.dist_lt_dist_collapseMap_of_isChild hG hc
      rw [heq] at hlt; exact lt_irrefl _ hlt

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.suppressedTree`. -/
theorem suppressedTree_def {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree) (r : V) :
    (suppressedTree G hG r).Adj = fun u v ↦
      (∃ c ∈ hG.children r u.val, IsTree.collapseMap hG r c = v) ∨
        (∃ c ∈ hG.children r v.val, IsTree.collapseMap hG r c = u) := rfl

@[grind =]
theorem suppressedTree_adj {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsTree} {r : V}
    {u v : IsTree.keptVerts hG r} :
    (suppressedTree G hG r).Adj u v ↔
      (∃ c ∈ hG.children r u.val, IsTree.collapseMap hG r c = v) ∨
        (∃ c ∈ hG.children r v.val, IsTree.collapseMap hG r c = u) := Iff.rfl

private lemma isAncestor_total_of_common_descendant {W : Type*} {H : SimpleGraph W}
    (hH : H.IsTree) {r u₁ u₂ w : W}
    (h₁ : hH.IsAncestor r u₁ w) (h₂ : hH.IsAncestor r u₂ w) :
    hH.IsAncestor r u₁ u₂ ∨ hH.IsAncestor r u₂ u₁ := by
  have hd₁ := hH.isAncestor_iff_dist_add_dist_eq.mp h₁
  have hd₂ := hH.isAncestor_iff_dist_add_dist_eq.mp h₂
  rw [IsTree.isAncestor_def, ← hH.uniquePath_append_of_mem_support h₂,
    Walk.mem_support_append_iff] at h₁
  rcases h₁ with h₁ | h₁
  · exact Or.inl h₁
  · have hmid := hH.dist_add_dist_eq_of_mem_uniquePath_support h₁
    exact Or.inr (hH.isAncestor_iff_dist_add_dist_eq.mpr (by omega))

private lemma kept_parent_eq_of_isAncestor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {r : V} {a b x : IsTree.keptVerts hG r} {ca cb : V}
    (hca : hG.IsChild r a.val ca) (hcola : IsTree.collapseMap hG r ca = x)
    (hcb : hG.IsChild r b.val cb) (hcolb : IsTree.collapseMap hG r cb = x)
    (hab : hG.IsAncestor r a.val b.val) : a = b := by
  by_contra hne
  obtain ⟨c', ⟨hac', hbc'⟩, -⟩ :=
    (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := a.val) (v := b.val)).mp
      ⟨hab, fun h ↦ hne (Subtype.ext h.symm)⟩
  have hbx : hG.IsAncestor r b.val x.val :=
    hcolb ▸ hG.isAncestor_trans hcb.isAncestor (IsTree.isAncestor_collapseMap hG r cb)
  have hxc' : x.val ∈ hG.sector r c' := hG.isAncestor_trans hbc' hbx
  have hxca : x.val ∈ hG.sector r ca := hcola ▸ IsTree.isAncestor_collapseMap hG r ca
  have hc'_eq : c' = ca := by
    by_contra hne_c
    exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hac' hca hne_c) hxc' hxca
  rw [hc'_eq] at hbc'
  have hcol_b : hG.IsAncestor r x.val b.val :=
    hcola ▸ (IsTree.isAncestor_collapseMap_iff hG r ca b).mpr hbc'
  have hbx_eq : b.val = x.val := hG.isAncestor_antisymm hbx hcol_b
  have hlt := IsTree.dist_lt_dist_collapseMap_of_isChild hG hcb
  rw [hcolb, hbx_eq] at hlt
  exact lt_irrefl _ hlt

private lemma kept_parent_unique {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {r : V} {u₁ u₂ x : IsTree.keptVerts hG r} {c₁ c₂ : V}
    (hc₁ : hG.IsChild r u₁.val c₁) (hcol₁ : IsTree.collapseMap hG r c₁ = x)
    (hc₂ : hG.IsChild r u₂.val c₂) (hcol₂ : IsTree.collapseMap hG r c₂ = x) : u₁ = u₂ := by
  have hu₁x : hG.IsAncestor r u₁.val x.val :=
    hcol₁ ▸ hG.isAncestor_trans hc₁.isAncestor (IsTree.isAncestor_collapseMap hG r c₁)
  have hu₂x : hG.IsAncestor r u₂.val x.val :=
    hcol₂ ▸ hG.isAncestor_trans hc₂.isAncestor (IsTree.isAncestor_collapseMap hG r c₂)
  rcases isAncestor_total_of_common_descendant hG hu₁x hu₂x with h12 | h21
  · exact kept_parent_eq_of_isAncestor hG hc₁ hcol₁ hc₂ hcol₂ h12
  · exact (kept_parent_eq_of_isAncestor hG hc₂ hcol₂ hc₁ hcol₁ h21).symm

private lemma exists_kept_parent_of_ne_suppressedRoot {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {r : V} {x : IsTree.keptVerts hG r}
    (hx : x ≠ ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩) :
    ∃ u : IsTree.keptVerts hG r, ∃ c ∈ hG.children r u.val, IsTree.collapseMap hG r c = x := by
  classical
  have _ := Fintype.ofFinite V
  set rS : IsTree.keptVerts hG r :=
    ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
  let A : Finset (IsTree.keptVerts hG r) :=
    Finset.univ.filter fun u : IsTree.keptVerts hG r ↦ hG.IsAncestor r u.val x.val ∧ u ≠ x
  obtain ⟨u, hu_mem, hu_max⟩ := A.exists_max_image (fun u : IsTree.keptVerts hG r ↦ G.dist r u.val)
    ⟨rS, Finset.mem_filter.mpr
      ⟨Finset.mem_univ rS, IsTree.isAncestor_suppressedRoot hG r x, hx.symm⟩⟩
  obtain ⟨-, hux, hune⟩ := Finset.mem_filter.mp hu_mem
  obtain ⟨c, ⟨huc, hxc⟩, -⟩ :=
    (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := u.val) (v := x.val)).mp
      ⟨hux, fun h ↦ hune (Subtype.ext h.symm)⟩
  refine ⟨u, c, huc, ?_⟩
  let w : IsTree.keptVerts hG r := IsTree.collapseMap hG r c
  have hwx : hG.IsAncestor r w.val x.val := (IsTree.isAncestor_collapseMap_iff hG r c x).mpr hxc
  have hlt : G.dist r u.val < G.dist r w.val := IsTree.dist_lt_dist_collapseMap_of_isChild hG huc
  by_contra hw_ne
  have hle := hu_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hw_ne⟩)
  omega

/-- `suppressedTree G hG r` is acyclic, proved via `SimpleGraph.isAcyclic_of_forall_adj_le_eq`
with height `u ↦ G.dist r u.1`. -/
theorem isAcyclic_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) : (suppressedTree G hG r).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (fun u : IsTree.keptVerts hG r ↦ G.dist r u.val) ?_
  intro v u w hvu hvw hu hw
  have hpar_of : ∀ {z : IsTree.keptVerts hG r}, (suppressedTree G hG r).Adj v z →
      G.dist r z.val ≤ G.dist r v.val →
      ∃ cz ∈ hG.children r z.val, IsTree.collapseMap hG r cz = v := by
    intro z hvz hz
    rcases suppressedTree_adj.mp hvz with ⟨c, hc, rfl⟩ | hpar
    · exact absurd (IsTree.dist_lt_dist_collapseMap_of_isChild hG hc) (not_lt.mpr hz)
    · exact hpar
  obtain ⟨cu, hcu, hcolu⟩ := hpar_of hvu hu
  obtain ⟨cw, hcw, hcolw⟩ := hpar_of hvw hw
  exact kept_parent_unique hG hcu hcolu hcw hcolw

private lemma exists_path_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) (v : IsTree.keptVerts hG r) :
    ∃ p : (suppressedTree G hG r).Walk
        ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ v,
      p.IsPath ∧ ∀ w ∈ p.support, G.dist r w.val ≤ G.dist r v.val := by
  set rS : IsTree.keptVerts hG r :=
    ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
  suffices ∀ n (v : IsTree.keptVerts hG r), G.dist r v.val ≤ n →
      ∃ p : (suppressedTree G hG r).Walk rS v,
        p.IsPath ∧ ∀ w ∈ p.support, G.dist r w.val ≤ G.dist r v.val from this _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hle
    by_cases hv : v = rS
    · subst hv
      exact ⟨.nil, Walk.IsPath.nil, fun w hw ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact le_rfl⟩
    · obtain ⟨u, c, hc, hcol⟩ := exists_kept_parent_of_ne_suppressedRoot hG hv
      have hlt : G.dist r u.val < G.dist r v.val :=
        hcol ▸ IsTree.dist_lt_dist_collapseMap_of_isChild hG hc
      obtain ⟨p, hp, hsupp⟩ := ih (G.dist r u.val) (lt_of_lt_of_le hlt hle) u le_rfl
      have hadj : (suppressedTree G hG r).Adj u v := suppressedTree_adj.mpr (Or.inl ⟨c, hc, hcol⟩)
      have hnotmem : v ∉ p.support := fun hm ↦ by have := hsupp v hm; omega
      refine ⟨p.concat hadj, hp.concat hnotmem hadj, fun w hw ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      exact hw.elim (fun hw' ↦ (hsupp w hw').trans (le_of_lt hlt)) (fun h ↦ h ▸ le_rfl)

/-- `suppressedTree G hG r` is connected. -/
theorem connected_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) : (suppressedTree G hG r).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨pu, -, -⟩ := exists_path_suppressedTree G hG r u
  obtain ⟨pv, -, -⟩ := exists_path_suppressedTree G hG r v
  exact ⟨pu.reverse.append pv⟩

/-- Outdegree-`1` suppression of any finite rooted tree `(G, r)` is a tree. -/
theorem isTree_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree) (r : V) :
    (suppressedTree G hG r).IsTree :=
  ⟨connected_suppressedTree G hG r, isAcyclic_suppressedTree G hG r⟩

/-- In `suppressedTree G hG r`, `v` is a child of `u` iff some child `c ∈ hG.children r u.1`
satisfies `IsTree.collapseMap hG r c = v`. -/
theorem isChild_suppressedTree_iff {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (u v : IsTree.keptVerts hG r) :
    (isTree_suppressedTree G hG r).IsChild
        ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ u v ↔
      ∃ c ∈ hG.children r u.val, IsTree.collapseMap hG r c = v := by
  set hS := isTree_suppressedTree G hG r
  set rS : IsTree.keptVerts hG r :=
    ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
  have hforward : ∀ {a b : IsTree.keptVerts hG r},
      (∃ c ∈ hG.children r a.val, IsTree.collapseMap hG r c = b) → hS.IsChild rS a b := by
    rintro a b ⟨c, hc, hcol⟩
    obtain ⟨p, hp, hle⟩ := exists_path_suppressedTree G hG r a
    have hlt : G.dist r a.val < G.dist r b.val :=
      hcol ▸ IsTree.dist_lt_dist_collapseMap_of_isChild hG hc
    have hadj : (suppressedTree G hG r).Adj a b := suppressedTree_adj.mpr (Or.inl ⟨c, hc, hcol⟩)
    have hnotmem : b ∉ p.support := fun hm ↦ by have := hle b hm; omega
    have huniq : p.concat hadj = hS.uniquePath rS b :=
      hS.uniquePath_eq_of_isPath (hp.concat hnotmem hadj)
    refine ⟨hadj, ?_⟩
    rw [IsTree.isAncestor_def, ← huniq, Walk.support_concat, List.mem_append]
    exact Or.inl p.end_mem_support
  refine ⟨fun hchild ↦ ?_, hforward⟩
  rcases suppressedTree_adj.mp hchild.adj with hok | hrev
  · exact hok
  · have hback : hS.IsChild rS v u := hforward hrev
    have h1 := hchild.vertexLength_eq
    have h2 := hback.vertexLength_eq
    omega

/-- Canonical bijection between `hG.children r u.1` and the child set of `u` in
`suppressedTree G hG r`, sending `c ↦ IsTree.collapseMap hG r c`. -/
@[expose] noncomputable def suppressedTreeChildrenEquiv {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) (u : IsTree.keptVerts hG r) :
    hG.children r u.val ≃
      (isTree_suppressedTree G hG r).children
        ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ u :=
  Equiv.ofBijective
    (fun c ↦ ⟨IsTree.collapseMap hG r c.val,
      (isChild_suppressedTree_iff G hG r u
          (IsTree.collapseMap hG r c.val)).mpr ⟨c.val, c.property, rfl⟩⟩)
    ⟨fun c₁ c₂ heq ↦ by
      have hcol : IsTree.collapseMap hG r c₁.val = IsTree.collapseMap hG r c₂.val :=
        congrArg Subtype.val heq
      by_contra hne
      exact Set.disjoint_left.mp
        (hG.disjoint_sector_of_isChild_ne c₁.property c₂.property fun h ↦ hne (Subtype.ext h))
        (IsTree.isAncestor_collapseMap hG r c₁.val)
        (hcol ▸ IsTree.isAncestor_collapseMap hG r c₂.val),
    fun v ↦ let ⟨c, hc, hcol⟩ := (isChild_suppressedTree_iff G hG r u v.val).mp v.property
      ⟨⟨c, hc⟩, Subtype.ext hcol⟩⟩

@[simp]
theorem suppressedTreeChildrenEquiv_apply_val {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) (u : IsTree.keptVerts hG r) (c : hG.children r u.val) :
    (suppressedTreeChildrenEquiv G hG r u c).val = IsTree.collapseMap hG r c.val := rfl

/-- Every kept vertex `u` has the same outdegree in `suppressedTree G hG r` as `u.1` has in
`(G, r)`. -/
@[simp]
theorem ncard_children_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (u : IsTree.keptVerts hG r) :
    ((isTree_suppressedTree G hG r).children
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ u).ncard =
    (hG.children r u.val).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (suppressedTreeChildrenEquiv G hG r u)).symm

/-- Outdegree-`1` suppression of any finite rooted tree `(G, r)` is a topological tree rooted at
`⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩`. -/
theorem isTopologicalTree_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) :
    IsTopologicalTree (suppressedTree G hG r)
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ := by
  rw [IsTree.isTopologicalTree_iff_forall_ncard_children_ne_one (isTree_suppressedTree G hG r)]
  intro u; rw [ncard_children_suppressedTree]; exact u.property

/-- For every vertex `v : V`, the canonical label of `IsTree.collapseMap hG r v` in
`suppressedTree G hG r` equals `CanonTree.suppress (canonLabel G hG r v)`. -/
theorem canonLabel_collapseMap_eq_suppress {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r v : V) :
    canonLabel (suppressedTree G hG r) (isTree_suppressedTree G hG r)
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
      (IsTree.collapseMap hG r v) =
      CanonTree.suppress (canonLabel G hG r v) := by
  classical
  have _ := Fintype.ofFinite V
  set hS := isTree_suppressedTree G hG r
  set rS : IsTree.keptVerts hG r :=
    ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
  refine IsTree.recOnSector hG r
    (P := fun v ↦ canonLabel (suppressedTree G hG r) hS rS (IsTree.collapseMap hG r v) =
      CanonTree.suppress (canonLabel G hG r v))
    (fun v ih ↦ ?_) v
  by_cases hv : v ∈ IsTree.keptVerts hG r
  · let u : IsTree.keptVerts hG r := ⟨v, hv⟩
    rw [IsTree.collapseMap_of_mem_keptVerts hG hv,
      canonLabel_eq_node_sort (suppressedTree G hG r) hS rS u, canonLabel_eq_node_sort G hG r v]
    set sG := (hG.children r v).toFinset
    set csG := Multiset.sort (sG.val.map (canonLabel G hG r)) (· ≤ ·)
    have hlen : csG.length ≠ 1 := by
      rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def,
        ← Set.ncard_eq_toFinset_card' (hG.children r v)]
      exact hv
    rw [CanonTree.suppress_node_of_length_ne_one hlen]
    congr 1
    refine (List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
      (List.pairwise_mergeSort' (· ≤ ·) _)) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq,
      Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)]
    change (hS.children rS u).toFinset.val.map (canonLabel (suppressedTree G hG r) hS rS) =
      Multiset.map CanonTree.suppress (csG : Multiset CanonTree)
    rw [Multiset.sort_eq, Multiset.map_map]
    ext t; simp only [Multiset.count_map]
    change ((hS.children rS u).toFinset.filter
        (fun w ↦ t = canonLabel (suppressedTree G hG r) hS rS w)).card =
      (sG.filter (fun c ↦ t = CanonTree.suppress (canonLabel G hG r c))).card
    symm
    refine Finset.card_bij (fun c _ ↦ IsTree.collapseMap hG r c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Set.mem_toFinset, sG] at hc ⊢
      exact ⟨(isChild_suppressedTree_iff G hG r u (IsTree.collapseMap hG r c)).mpr ⟨c, hc.1, rfl⟩,
        hc.2.trans (ih c hc.1).symm⟩
    · intro c₁ hc₁ c₂ hc₂ hcol
      simp only [Finset.mem_filter, Set.mem_toFinset, sG] at hc₁ hc₂
      exact congrArg Subtype.val <| (suppressedTreeChildrenEquiv G hG r u).injective
        (a₁ := ⟨c₁, hc₁.1⟩) (a₂ := ⟨c₂, hc₂.1⟩) (Subtype.ext hcol)
    · intro w hw
      simp only [Finset.mem_filter, Set.mem_toFinset] at hw
      obtain ⟨c, hc, rfl⟩ := (isChild_suppressedTree_iff G hG r u w).mp hw.1
      exact ⟨c, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hc, hw.2.trans (ih c hc)⟩, rfl⟩
  · obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp (not_ne_iff.mp hv)
    have hchild : c ∈ hG.children r v := Set.singleton_subset_iff.mp hc.symm.subset
    rw [IsTree.collapseMap_of_children_eq_singleton hG hc, canonLabel_eq_node_sort G hG r v]
    have htoFinset : (hG.children r v).toFinset = {c} := by ext x; simp [hc]
    have hsort :
        Multiset.sort (((hG.children r v).toFinset).val.map (canonLabel G hG r)) (· ≤ ·) =
          [canonLabel G hG r c] := by rw [htoFinset]; simp
    rw [hsort, CanonTree.suppress_node_singleton]
    exact ih c hchild

/-- **Canonical-label commutation for `suppressedTree`**: the root canonical label of
`suppressedTree G hG r` equals `CanonTree.suppress (canonLabel G hG r r)`. -/
@[simp]
theorem canonLabel_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) :
    canonLabel (suppressedTree G hG r) (isTree_suppressedTree G hG r)
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ =
      CanonTree.suppress (canonLabel G hG r r) :=
  canonLabel_collapseMap_eq_suppress G hG r r

/-- A kept vertex `u` is a rooted leaf of `suppressedTree G hG r` iff `u.1` is a rooted leaf of
`(G, r)`. -/
@[simp, grind =]
theorem isRootedLeaf_suppressedTree_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {hG : G.IsTree} {r : V} {u : IsTree.keptVerts hG r} :
    IsTree.IsRootedLeaf (isTree_suppressedTree G hG r)
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ u ↔
      IsTree.IsRootedLeaf hG r u.val := by
  rw [IsTree.isRootedLeaf_iff, IsTree.isRootedLeaf_iff,
    ← Set.ncard_eq_zero (hs := Set.toFinite _), ← Set.ncard_eq_zero (hs := Set.toFinite _),
    ncard_children_suppressedTree]

/-- `Subtype.val` maps the rooted leaves of `suppressedTree G hG r` onto
`IsTree.rootedLeaves hG r`. -/
@[simp]
theorem image_val_rootedLeaves_suppressedTree {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) :
    Subtype.val ''
      IsTree.rootedLeaves (isTree_suppressedTree G hG r)
        ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ =
      IsTree.rootedLeaves hG r := by
  ext v
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact isRootedLeaf_suppressedTree_iff.mp hu, fun hv ↦
    ⟨⟨v, IsTree.rootedLeaves_subset_keptVerts hG r hv⟩,
      isRootedLeaf_suppressedTree_iff.mpr hv, rfl⟩⟩

/-- Canonical bijection via `Subtype.val` from the rooted leaves of `suppressedTree G hG r` onto
`IsTree.rootedLeaves hG r`. -/
@[expose] def suppressedTreeRootedLeavesEquiv {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) :
    IsTree.rootedLeaves (isTree_suppressedTree G hG r)
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩ ≃
      IsTree.rootedLeaves hG r where
  toFun u := ⟨u.val.val, isRootedLeaf_suppressedTree_iff.mp u.property⟩
  invFun v := ⟨⟨v.val, IsTree.rootedLeaves_subset_keptVerts hG r v.property⟩,
    isRootedLeaf_suppressedTree_iff.mpr v.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp]
theorem suppressedTreeRootedLeavesEquiv_apply_val {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V)
    (u : IsTree.rootedLeaves (isTree_suppressedTree G hG r)
      ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩) :
    (suppressedTreeRootedLeavesEquiv G hG r u).val = u.val.val := rfl

@[simp]
theorem suppressedTreeRootedLeavesEquiv_symm_apply_val {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) (v : IsTree.rootedLeaves hG r) :
    ((suppressedTreeRootedLeavesEquiv G hG r).symm v).val.val = v.val := rfl

/-- Explicit rooted tree isomorphism from `suppressedTree G hG r` onto `(G, r)` via `Subtype.val`
when `(G, r)` is already a topological tree. -/
@[expose] noncomputable def IsTopologicalTree.suppressedTreeRootedTreeIso {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : V} (htop : IsTopologicalTree G r) (hG : G.IsTree) :
    RootedTreeIso
      (suppressedTree G hG r) ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
      G r := by
  have hmem : ∀ v : V, v ∈ IsTree.keptVerts hG r := fun v ↦ htop.ncard_children_ne_one v
  let e : IsTree.keptVerts hG r ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hmem v⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨⟨e, ?_⟩, ?_⟩
  · intro u v
    change G.Adj u.val v.val ↔ (suppressedTree G hG r).Adj u v
    rw [hG.adj_iff_isChild_or_isChild (o := r), suppressedTree_adj]
    have hcol : ∀ c : V, IsTree.collapseMap hG r c = ⟨c, hmem c⟩ :=
      fun c ↦ IsTree.collapseMap_of_mem_keptVerts hG (hmem c)
    refine ⟨fun h ↦ h.elim (fun huv ↦ Or.inl ⟨v.val, huv, (hcol v.val).trans (Subtype.ext rfl)⟩)
      (fun hvu ↦ Or.inr ⟨u.val, hvu, (hcol u.val).trans (Subtype.ext rfl)⟩), ?_⟩
    rintro (⟨c, hc, heq⟩ | ⟨c, hc, heq⟩)
    · exact Or.inl (congrArg Subtype.val ((hcol c).symm.trans heq) ▸ hc)
    · exact Or.inr (congrArg Subtype.val ((hcol c).symm.trans heq) ▸ hc)
  · change (IsTree.collapseMap hG r r).val = r
    rw [IsTree.collapseMap_of_mem_keptVerts hG (hmem r)]

@[simp]
theorem IsTopologicalTree.suppressedTreeRootedTreeIso_apply {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : V} (htop : IsTopologicalTree G r) (hG : G.IsTree)
    (u : IsTree.keptVerts hG r) :
    htop.suppressedTreeRootedTreeIso hG u = u.val := rfl

/-- If `(G, r)` is a finite topological tree, `suppressedTree G hG r` is rooted-isomorphic to
`(G, r)`. -/
theorem IsTopologicalTree.nonempty_rootedTreeIso_suppressedTree {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : V} (htop : IsTopologicalTree G r) (hG : G.IsTree) :
    Nonempty (RootedTreeIso
      (suppressedTree G hG r) ⟨IsTree.suppressedRoot hG r, IsTree.suppressedRoot_mem_keptVerts hG r⟩
      G r) :=
  ⟨htop.suppressedTreeRootedTreeIso hG⟩

/-- `RootedTreeIso` invariance of `suppressedTree`: rooted-isomorphic finite trees have
rooted-isomorphic outdegree-`1` suppressions. -/
theorem nonempty_rootedTreeIso_suppressedTree
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} (hG₁ : G₁.IsTree) {r₁ : V₁}
    {G₂ : SimpleGraph V₂} (hG₂ : G₂.IsTree) {r₂ : V₂}
    (hiso : Nonempty (RootedTreeIso G₁ r₁ G₂ r₂)) :
    Nonempty (RootedTreeIso
      (suppressedTree G₁ hG₁ r₁)
      ⟨IsTree.suppressedRoot hG₁ r₁, IsTree.suppressedRoot_mem_keptVerts hG₁ r₁⟩
      (suppressedTree G₂ hG₂ r₂)
      ⟨IsTree.suppressedRoot hG₂ r₂, IsTree.suppressedRoot_mem_keptVerts hG₂ r₂⟩) := by
  have hcanon : canonLabel G₁ hG₁ r₁ r₁ = canonLabel G₂ hG₂ r₂ r₂ :=
    (canonLabel_eq_iff_nonempty_rootedTreeIso hG₁ hG₂).mpr hiso
  refine (canonLabel_eq_iff_nonempty_rootedTreeIso
    (isTree_suppressedTree G₁ hG₁ r₁) (isTree_suppressedTree G₂ hG₂ r₂)).mp ?_
  rw [canonLabel_suppressedTree, canonLabel_suppressedTree, hcanon]

end SuppressedTree

end PaperLib.SimpleGraph
