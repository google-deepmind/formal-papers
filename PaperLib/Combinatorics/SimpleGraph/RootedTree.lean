module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Order.SuccPred.Int

/-!
# Rooted Trees, Sectors, Double-Counting Equivalences, and Locally Finite Balls

This module develops rooted-tree combinatorics on an arbitrary simple graph `G : SimpleGraph V`
equipped with `hG : G.IsTree` and a chosen root `o : V`:

1. **Unique geodesic path and vertex length (`SimpleGraph.IsTree.uniquePath`,
   `SimpleGraph.vertexLength`)**: the unique simple path between any two vertices of a tree, its
   reversal and splitting along intermediate vertices, equality of path length with `G.dist`, and
   the root-distance length `G.vertexLength o v = G.dist o v`.
2. **Ancestors, descendants, and sectors (`SimpleGraph.IsTree.IsAncestor`,
   `SimpleGraph.IsTree.IsDescendant`, `SimpleGraph.IsTree.sector`)**: partial-order properties of
   the geodesic ancestor relation, the distance-additivity characterization
   `G.dist o u + G.dist u v = G.dist o v`, and basic sector API.
3. **Parent, children, and sector partitions (`SimpleGraph.IsTree.IsChild`,
   `SimpleGraph.IsTree.treeParent`, `SimpleGraph.IsTree.children`,
   `SimpleGraph.IsTree.childrenFinset`, `SimpleGraph.IsTree.sigmaChildrenSectorEquiv`)**: unique
   parents for non-root vertices, adjacency dichotomy
   `G.Adj u v ↔ IsChild o u v ∨ IsChild o v u`, pairwise disjointness of child sectors, and the
   sigma-type equivalence partitioning `hG.sector o u \ {u}` over `hG.children o u`.
4. **Finite ancestor sets, double-counting bijection, locally finite balls, and countability
   (`SimpleGraph.IsTree.ancestorFinset`, `SimpleGraph.IsTree.sigmaSectorEquivSigmaAncestor`,
   `SimpleGraph.IsTree.ballFinset`, `SimpleGraph.IsTree.countable_of_locallyFinite`)**: exact
   ancestor finset cardinality `G.vertexLength o v + 1`, the canonical double-counting equivalence
   between sector pairs and ancestor pairs, finiteness of closed root balls in locally finite
   trees, and countability of locally finite trees.
5. **Terminal vertices and concrete witnesses (`SimpleGraph.IsTerminalVertex`,
   `SimpleGraph.HasNoTerminalVertices`, `SimpleGraph.isTree_hasse_int`,
   `SimpleGraph.dist_hasse_int`, `SimpleGraph.hasNoTerminalVertices_hasse_int`)**: exact
   rooted-child characterization and infinitude of nontrivial trees without terminal
   (unique-neighbor) vertices, realized positively on the bi-infinite integer line
   `SimpleGraph.hasse ℤ` (locally finite with exact distance `|(a - b)|`), and refuted negatively
   on the finite nontrivial path `pathGraph 2` and the one-ended ray `SimpleGraph.hasse ℕ` (whose
   root `0` is terminal).

## Main declarations

- `SimpleGraph.IsTree.uniquePath`, `SimpleGraph.IsTree.uniquePath_isPath`,
  `SimpleGraph.IsTree.uniquePath_eq_of_isPath`, `SimpleGraph.IsTree.uniquePath_length_eq_dist`,
  `SimpleGraph.IsTree.uniquePath_append_of_mem_support`,
  `SimpleGraph.IsTree.dist_add_dist_eq_of_mem_uniquePath_support`, `SimpleGraph.vertexLength`
- `SimpleGraph.IsTree.IsAncestor`, `SimpleGraph.IsTree.IsDescendant`,
  `SimpleGraph.IsTree.sector`, `SimpleGraph.IsTree.isAncestor_iff_dist_add_dist_eq`
- `SimpleGraph.IsTree.IsChild`, `SimpleGraph.IsTree.isChild_iff_adj_and_dist_eq`,
  `SimpleGraph.IsTree.existsUnique_parent`, `SimpleGraph.IsTree.treeParent`,
  `SimpleGraph.IsTree.children`, `SimpleGraph.IsTree.childrenFinset`,
  `SimpleGraph.IsTree.adj_iff_isChild_or_isChild`,
  `SimpleGraph.IsTree.sector_eq_insert_biUnion_children`,
  `SimpleGraph.IsTree.disjoint_sector_of_isChild_ne`,
  `SimpleGraph.IsTree.mem_sector_ne_iff_existsUnique_child`,
  `SimpleGraph.IsTree.sigmaChildrenSectorEquiv`
- `SimpleGraph.IsTree.ancestorFinset`, `SimpleGraph.IsTree.card_ancestorFinset`,
  `SimpleGraph.IsTree.sigmaSectorEquivSigmaAncestor`,
  `SimpleGraph.IsTree.finite_vertexLength_le`, `SimpleGraph.IsTree.ballFinset`,
  `SimpleGraph.IsTree.countable_of_locallyFinite`
- `SimpleGraph.IsTerminalVertex`, `SimpleGraph.HasNoTerminalVertices`,
  `SimpleGraph.IsTree.hasNoTerminalVertices_iff_children`,
  `SimpleGraph.IsTree.children_nonempty_of_hasNoTerminalVertices`,
  `SimpleGraph.IsTree.infinite_of_hasNoTerminalVertices`, `SimpleGraph.hasse_int_adj_iff`,
  `SimpleGraph.isTree_hasse_int`, `SimpleGraph.instLocallyFiniteHasseInt`,
  `SimpleGraph.dist_hasse_int`, `SimpleGraph.hasNoTerminalVertices_hasse_int`,
  `SimpleGraph.not_hasNoTerminalVertices_pathGraph_two`,
  `SimpleGraph.not_hasNoTerminalVertices_hasse_nat`,
  `SimpleGraph.hasNoTerminalVertices_pathGraph_one`

## References

* Mingmei Huang, Xiaoyan Zhang, Xianfeng Zhao, *Toeplitz operators on $\mathcal L^p$-spaces of a
  tree*, arXiv:2301.08370 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Unique Geodesic Paths and Vertex Length -/

section UniquePath

variable {V : Type*} {G : SimpleGraph V}

/-- The unique simple path between `u` and `v` in a tree `G`. -/
noncomputable def IsTree.uniquePath (hG : G.IsTree) (u v : V) : G.Walk u v :=
  Classical.choose (hG.existsUnique_path u v)

/-- The chosen geodesic `hG.uniquePath u v` is a path. -/
theorem IsTree.uniquePath_isPath (hG : G.IsTree) (u v : V) : (hG.uniquePath u v).IsPath :=
  (Classical.choose_spec (hG.existsUnique_path u v)).1

/-- Any path between `u` and `v` in a tree coincides with `hG.uniquePath u v`. -/
theorem IsTree.uniquePath_eq_of_isPath (hG : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p = hG.uniquePath u v :=
  (Classical.choose_spec (hG.existsUnique_path u v)).2 p hp

@[simp]
theorem IsTree.uniquePath_self (hG : G.IsTree) (u : V) : hG.uniquePath u u = .nil :=
  (hG.uniquePath_eq_of_isPath Walk.IsPath.nil).symm

/-- Reversing the unique path from `u` to `v` gives the unique path from `v` to `u`. -/
theorem IsTree.uniquePath_reverse (hG : G.IsTree) (u v : V) :
    (hG.uniquePath u v).reverse = hG.uniquePath v u :=
  hG.uniquePath_eq_of_isPath (hG.uniquePath_isPath u v).reverse

/-- In a tree, the unique path between `u` and `v` realizes the graph distance `G.dist u v`. -/
theorem IsTree.uniquePath_length_eq_dist (hG : G.IsTree) (u v : V) :
    (hG.uniquePath u v).length = G.dist u v := by
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist u v
  rw [← hlen, hG.uniquePath_eq_of_isPath hp]

/-- Splitting the unique path `u ↝ w` at any vertex `v` on its support recovers the concatenation
of the unique paths `u ↝ v` and `v ↝ w`. -/
theorem IsTree.uniquePath_append_of_mem_support (hG : G.IsTree) {u v w : V}
    (hv : v ∈ (hG.uniquePath u w).support) :
    (hG.uniquePath u v).append (hG.uniquePath v w) = hG.uniquePath u w := by
  classical
  have htake : (hG.uniquePath u w).takeUntil v hv = hG.uniquePath u v :=
    hG.uniquePath_eq_of_isPath ((hG.uniquePath_isPath u w).takeUntil hv)
  have hdrop : (hG.uniquePath u w).dropUntil v hv = hG.uniquePath v w :=
    hG.uniquePath_eq_of_isPath ((hG.uniquePath_isPath u w).dropUntil hv)
  rw [← htake, ← hdrop, Walk.take_spec]

/-- If `v` lies on the unique path between `u` and `w` in a tree, then distances add along `v`. -/
theorem IsTree.dist_add_dist_eq_of_mem_uniquePath_support (hG : G.IsTree) {u v w : V}
    (hv : v ∈ (hG.uniquePath u w).support) :
    G.dist u v + G.dist v w = G.dist u w := by
  rw [← hG.uniquePath_length_eq_dist u v, ← hG.uniquePath_length_eq_dist v w,
    ← hG.uniquePath_length_eq_dist u w, ← Walk.length_append,
    hG.uniquePath_append_of_mem_support hv]

/-- The vertex length (depth) of `v` relative to a root `o`, defined as the graph distance
`G.dist o v`. -/
noncomputable def vertexLength (G : SimpleGraph V) (o v : V) : ℕ :=
  G.dist o v

theorem vertexLength_def (G : SimpleGraph V) (o v : V) : G.vertexLength o v = G.dist o v := rfl

@[simp, grind =]
theorem vertexLength_self (G : SimpleGraph V) (o : V) : G.vertexLength o o = 0 :=
  G.dist_self

theorem IsTree.vertexLength_eq_zero_iff (hG : G.IsTree) {o v : V} :
    G.vertexLength o v = 0 ↔ v = o := by
  rw [vertexLength_def, hG.connected.dist_eq_zero_iff, eq_comm]

theorem IsTree.vertexLength_pos_of_ne (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    0 < G.vertexLength o v :=
  hG.connected.pos_dist_of_ne hv.symm

end UniquePath

/-! ### Ancestors, Descendants, and Sectors -/

section Ancestors

variable {V : Type*} {G : SimpleGraph V}

/-- In a rooted tree `(G, o)`, vertex `u` is an ancestor of `v` if `u` lies on the unique path
from the root `o` to `v`. -/
def IsTree.IsAncestor (hG : G.IsTree) (o u v : V) : Prop :=
  u ∈ (hG.uniquePath o v).support

/-- In a rooted tree `(G, o)`, vertex `v` is a descendant of `u` if `u` is an ancestor of `v`. -/
def IsTree.IsDescendant (hG : G.IsTree) (o v u : V) : Prop :=
  hG.IsAncestor o u v

/-- The sector (rooted subtree) below `u` in `(G, o)`: the set of all descendants of `u`. -/
def IsTree.sector (hG : G.IsTree) (o u : V) : Set V :=
  {v : V | hG.IsAncestor o u v}

theorem IsTree.isAncestor_def (hG : G.IsTree) (o u v : V) :
    hG.IsAncestor o u v ↔ u ∈ (hG.uniquePath o v).support := Iff.rfl

theorem IsTree.isDescendant_def (hG : G.IsTree) (o v u : V) :
    hG.IsDescendant o v u ↔ hG.IsAncestor o u v := Iff.rfl

theorem IsTree.sector_def (hG : G.IsTree) (o u : V) :
    hG.sector o u = {v : V | hG.IsAncestor o u v} := rfl

@[simp, grind =]
theorem IsTree.mem_sector_iff (hG : G.IsTree) {o u v : V} :
    v ∈ hG.sector o u ↔ hG.IsAncestor o u v := Iff.rfl

@[simp]
theorem IsTree.isAncestor_refl (hG : G.IsTree) (o v : V) : hG.IsAncestor o v v :=
  (hG.uniquePath o v).end_mem_support

@[simp]
theorem IsTree.isAncestor_root (hG : G.IsTree) (o v : V) : hG.IsAncestor o o v :=
  (hG.uniquePath o v).start_mem_support

theorem IsTree.self_mem_sector (hG : G.IsTree) (o u : V) : u ∈ hG.sector o u :=
  hG.isAncestor_refl o u

@[simp]
theorem IsTree.sector_root (hG : G.IsTree) (o : V) : hG.sector o o = Set.univ := by
  ext v
  simp

theorem IsTree.isAncestor_root_iff (hG : G.IsTree) {o u : V} :
    hG.IsAncestor o u o ↔ u = o := by
  simp [IsTree.isAncestor_def]

/-- Geodesic characterization of the ancestor relation: `u` is an ancestor of `v` in `(G, o)` iff
`G.dist o u + G.dist u v = G.dist o v`. -/
theorem IsTree.isAncestor_iff_dist_add_dist_eq (hG : G.IsTree) {o u v : V} :
    hG.IsAncestor o u v ↔ G.dist o u + G.dist u v = G.dist o v := by
  constructor
  · exact hG.dist_add_dist_eq_of_mem_uniquePath_support
  · intro hdist
    let w : G.Walk o v := (hG.uniquePath o u).append (hG.uniquePath u v)
    have hlen : w.length = G.dist o v := by
      rw [Walk.length_append, hG.uniquePath_length_eq_dist, hG.uniquePath_length_eq_dist, hdist]
    have hpath : w.IsPath := w.isPath_of_length_eq_dist hlen
    have heq : w = hG.uniquePath o v := hG.uniquePath_eq_of_isPath hpath
    rw [IsTree.isAncestor_def, ← heq]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hG.uniquePath o u).end_mem_support)

theorem IsTree.vertexLength_le_of_isAncestor (hG : G.IsTree) {o u v : V}
    (h : hG.IsAncestor o u v) : G.vertexLength o u ≤ G.vertexLength o v := by
  have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp h
  rw [vertexLength_def, vertexLength_def]
  omega

theorem IsTree.vertexLength_lt_of_isAncestor_ne (hG : G.IsTree) {o u v : V}
    (h : hG.IsAncestor o u v) (hne : u ≠ v) : G.vertexLength o u < G.vertexLength o v := by
  have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp h
  have hpos : 0 < G.dist u v := hG.connected.pos_dist_of_ne hne
  rw [vertexLength_def, vertexLength_def]
  omega

/-- The ancestor relation in a rooted tree is antisymmetric. -/
theorem IsTree.isAncestor_antisymm (hG : G.IsTree) {o u v : V}
    (huv : hG.IsAncestor o u v) (hvu : hG.IsAncestor o v u) : u = v := by
  by_contra hne
  have hlt1 := hG.vertexLength_lt_of_isAncestor_ne huv hne
  have hlt2 := hG.vertexLength_lt_of_isAncestor_ne hvu (Ne.symm hne)
  omega

/-- The ancestor relation in a rooted tree is transitive. -/
theorem IsTree.isAncestor_trans (hG : G.IsTree) {o u v w : V}
    (huv : hG.IsAncestor o u v) (hvw : hG.IsAncestor o v w) : hG.IsAncestor o u w := by
  rw [IsTree.isAncestor_def, ← hG.uniquePath_append_of_mem_support hvw]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl huv)

end Ancestors

/-! ### Parent, Children, and Sector Partitions -/

section ParentChildren

variable {V : Type*} {G : SimpleGraph V}

/-- In a rooted tree `(G, o)`, vertex `v` is a child of `w` if `w` and `v` are adjacent and
`w` is an ancestor of `v`. -/
def IsTree.IsChild (hG : G.IsTree) (o w v : V) : Prop :=
  G.Adj w v ∧ hG.IsAncestor o w v

theorem IsTree.isChild_def (hG : G.IsTree) (o w v : V) :
    hG.IsChild o w v ↔ G.Adj w v ∧ hG.IsAncestor o w v := Iff.rfl

theorem IsTree.IsChild.adj {hG : G.IsTree} {o w v : V} (h : hG.IsChild o w v) : G.Adj w v := h.1

theorem IsTree.IsChild.ne {hG : G.IsTree} {o w v : V} (h : hG.IsChild o w v) : w ≠ v := h.1.ne

theorem IsTree.IsChild.isAncestor {hG : G.IsTree} {o w v : V} (h : hG.IsChild o w v) :
    hG.IsAncestor o w v := h.2

/-- Metric characterization of the child relation: `v` is a child of `w` iff `w ~ v` and
`G.dist o v = G.dist o w + 1`. -/
theorem IsTree.isChild_iff_adj_and_dist_eq (hG : G.IsTree) {o w v : V} :
    hG.IsChild o w v ↔ G.Adj w v ∧ G.dist o v = G.dist o w + 1 := by
  rw [IsTree.isChild_def, hG.isAncestor_iff_dist_add_dist_eq]
  constructor
  · rintro ⟨hadj, hdist⟩
    refine ⟨hadj, ?_⟩
    rw [dist_eq_one_iff_adj.mpr hadj] at hdist
    exact hdist.symm
  · rintro ⟨hadj, hdist⟩
    refine ⟨hadj, ?_⟩
    rw [dist_eq_one_iff_adj.mpr hadj, hdist]

theorem IsTree.IsChild.vertexLength_eq {hG : G.IsTree} {o w v : V} (h : hG.IsChild o w v) :
    G.vertexLength o v = G.vertexLength o w + 1 :=
  (hG.isChild_iff_adj_and_dist_eq.mp h).2

theorem IsTree.IsChild.ne_root {hG : G.IsTree} {o w v : V} (h : hG.IsChild o w v) : v ≠ o := by
  intro hv
  have hlen := h.vertexLength_eq
  rw [hv, vertexLength_self] at hlen
  omega

/-- In a tree, adjacent vertices have root distances differing by exactly `1`, so one is a child
of the other. -/
theorem IsTree.adj_iff_isChild_or_isChild (hG : G.IsTree) {o u v : V} :
    G.Adj u v ↔ hG.IsChild o u v ∨ hG.IsChild o v u := by
  constructor
  · intro hadj
    rcases hadj.diff_dist_adj (u := o) with heq | hplus | hminus
    · exfalso
      have hne : u ≠ v := hadj.ne
      by_cases huv : u ∈ (hG.uniquePath o v).support
      · have hlt := hG.vertexLength_lt_of_isAncestor_ne huv hne
        rw [vertexLength_def, vertexLength_def] at hlt
        omega
      · have hvu : v ∉ (hG.uniquePath o u).support := by
          intro hv
          have hlt := hG.vertexLength_lt_of_isAncestor_ne hv hne.symm
          rw [vertexLength_def, vertexLength_def] at hlt
          omega
        have hv_mem :=
          hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
            (hG.uniquePath_isPath o u) (hG.uniquePath_isPath o v) hadj huv
        exact hvu hv_mem
    · exact Or.inl (hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hplus⟩)
    · refine Or.inr (hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj.symm, ?_⟩)
      have hpos : 0 < G.dist o u := by
        by_contra hzero
        have huo : u = o := by
          have : G.dist o u = 0 := by omega
          exact (hG.connected.dist_eq_zero_iff.mp this).symm
        rw [huo, dist_self] at hminus
        have hvo : v = o := (hG.connected.dist_eq_zero_iff.mp hminus).symm
        exact hadj.ne (huo.trans hvo.symm)
      omega
  · rintro (h | h)
    · exact h.adj
    · exact h.adj.symm

/-- Every vertex in a rooted tree has at most one parent. -/
theorem IsTree.IsChild.unique_parent {hG : G.IsTree} {o w₁ w₂ v : V}
    (h₁ : hG.IsChild o w₁ v) (h₂ : hG.IsChild o w₂ v) : w₁ = w₂ := by
  have hp : (hG.uniquePath o v).IsPath := hG.uniquePath_isPath o v
  have h1 : hG.uniquePath o v = (hG.uniquePath o w₁).concat h₁.adj :=
    hG.isAcyclic.path_concat (hG.uniquePath_isPath o w₁) hp h₁.adj h₁.isAncestor
  have h2 : hG.uniquePath o v = (hG.uniquePath o w₂).concat h₂.adj :=
    hG.isAcyclic.path_concat (hG.uniquePath_isPath o w₂) hp h₂.adj h₂.isAncestor
  have hrev := congrArg (fun p : G.Walk o v ↦ p.reverse.snd) (h1.symm.trans h2)
  simpa [Walk.reverse_concat] using hrev

/-- Every non-root vertex in a rooted tree has a unique parent. -/
theorem IsTree.existsUnique_parent (hG : G.IsTree) (o : V) {v : V} (hv : v ≠ o) :
    ∃! w, hG.IsChild o w v := by
  let p : G.Walk v o := hG.uniquePath v o
  have hp_not_nil : ¬p.Nil := Walk.not_nil_of_ne hv
  let w : V := p.snd
  have hadj : G.Adj w v := (p.adj_snd hp_not_nil).symm
  have hw_mem : w ∈ (hG.uniquePath o v).support := by
    rw [← hG.uniquePath_reverse v o, Walk.support_reverse, List.mem_reverse]
    exact p.getVert_mem_support 1
  have hchild : hG.IsChild o w v := ⟨hadj, hw_mem⟩
  exact ⟨w, hchild, fun w' hw' ↦ hw'.unique_parent hchild⟩

/-- The parent of `v` in the rooted tree `(G, o)`, sending the root `o` to itself. -/
noncomputable def IsTree.treeParent (hG : G.IsTree) (o v : V) : V := by
  classical
  exact if hv : v = o then o else Classical.choose (hG.existsUnique_parent o hv)

@[simp]
theorem IsTree.treeParent_root (hG : G.IsTree) (o : V) : hG.treeParent o o = o := by
  classical
  simp [IsTree.treeParent]

theorem IsTree.isChild_treeParent (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    hG.IsChild o (hG.treeParent o v) v := by
  classical
  simp only [IsTree.treeParent, hv, ↓reduceDIte]
  exact (Classical.choose_spec (hG.existsUnique_parent o hv)).1

theorem IsTree.treeParent_eq_iff (hG : G.IsTree) {o v w : V} (hv : v ≠ o) :
    hG.treeParent o v = w ↔ hG.IsChild o w v := by
  constructor
  · rintro rfl
    exact hG.isChild_treeParent hv
  · intro hw
    exact (hG.isChild_treeParent hv).unique_parent hw

theorem IsTree.isAncestor_treeParent_of_isChild (hG : G.IsTree) {o w v : V}
    (h : hG.IsChild o w v) : hG.treeParent o v = w :=
  (hG.treeParent_eq_iff h.ne_root).mpr h

theorem IsTree.adj_treeParent (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    G.Adj (hG.treeParent o v) v :=
  (hG.isChild_treeParent hv).adj

theorem IsTree.vertexLength_treeParent_add_one (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    G.vertexLength o (hG.treeParent o v) + 1 = G.vertexLength o v :=
  (hG.isChild_treeParent hv).vertexLength_eq.symm

theorem IsTree.treeParent_isAncestor (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    hG.IsAncestor o (hG.treeParent o v) v :=
  (hG.isChild_treeParent hv).isAncestor

/-- For any non-root vertex `v`, the ancestors of `v` are precisely `v` itself together with the
ancestors of its parent `hG.treeParent o v`. -/
theorem IsTree.isAncestor_iff_eq_or_isAncestor_treeParent (hG : G.IsTree) {o u v : V}
    (hv : v ≠ o) :
    hG.IsAncestor o u v ↔ u = v ∨ hG.IsAncestor o u (hG.treeParent o v) := by
  have hchild := hG.isChild_treeParent hv
  have hconcat :
      hG.uniquePath o v = (hG.uniquePath o (hG.treeParent o v)).concat hchild.adj :=
    hG.isAcyclic.path_concat (hG.uniquePath_isPath o (hG.treeParent o v))
      (hG.uniquePath_isPath o v) hchild.adj hchild.isAncestor
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, hconcat, Walk.support_concat,
    List.mem_append, List.mem_singleton, or_comm]

/-- The set of children of `w` in the rooted tree `(G, o)`. -/
def IsTree.children (hG : G.IsTree) (o w : V) : Set V :=
  {v : V | hG.IsChild o w v}

@[simp, grind =]
theorem IsTree.mem_children_iff (hG : G.IsTree) {o w v : V} :
    v ∈ hG.children o w ↔ hG.IsChild o w v := Iff.rfl

theorem IsTree.children_subset_neighborSet (hG : G.IsTree) (o w : V) :
    hG.children o w ⊆ G.neighborSet w := fun _ hv ↦ hv.1

theorem IsTree.finite_children (hG : G.IsTree) [G.LocallyFinite] (o w : V) :
    (hG.children o w).Finite :=
  (Set.toFinite (G.neighborSet w)).subset (hG.children_subset_neighborSet o w)

/-- The finite set of children of `w` in a locally finite rooted tree `(G, o)`. -/
noncomputable def IsTree.childrenFinset (hG : G.IsTree) [G.LocallyFinite] (o w : V) : Finset V :=
  (hG.finite_children o w).toFinset

@[simp, grind =]
theorem IsTree.mem_childrenFinset_iff (hG : G.IsTree) [G.LocallyFinite] {o w v : V} :
    v ∈ hG.childrenFinset o w ↔ hG.IsChild o w v :=
  Set.Finite.mem_toFinset _

@[simp, norm_cast]
theorem IsTree.coe_childrenFinset (hG : G.IsTree) [G.LocallyFinite] (o w : V) :
    (hG.childrenFinset o w : Set V) = hG.children o w :=
  Set.Finite.coe_toFinset _

theorem IsTree.childrenFinset_eq_filter (hG : G.IsTree) [G.LocallyFinite] (o w : V)
    [DecidablePred (hG.IsChild o w)] :
    hG.childrenFinset o w = (G.neighborFinset w).filter (hG.IsChild o w) := by
  ext v
  simp only [IsTree.mem_childrenFinset_iff, Finset.mem_filter, mem_neighborFinset]
  exact ⟨fun h ↦ ⟨h.adj, h⟩, fun h ↦ h.2⟩

/-- A parent never lies in the sector of one of its children. -/
theorem IsTree.notMem_sector_of_isChild (hG : G.IsTree) {o u v : V} (h : hG.IsChild o u v) :
    u ∉ hG.sector o v := by
  intro hu
  exact h.ne (hG.isAncestor_antisymm h.isAncestor hu)

/-- Distinct children of `u` have disjoint sectors. -/
theorem IsTree.disjoint_sector_of_isChild_ne (hG : G.IsTree) {o u v₁ v₂ : V}
    (h₁ : hG.IsChild o u v₁) (h₂ : hG.IsChild o u v₂) (hne : v₁ ≠ v₂) :
    Disjoint (hG.sector o v₁) (hG.sector o v₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  have h1 : (hG.uniquePath o v₁).append (hG.uniquePath v₁ w) = hG.uniquePath o w :=
    hG.uniquePath_append_of_mem_support hw₁
  have h2 : (hG.uniquePath o v₂).append (hG.uniquePath v₂ w) = hG.uniquePath o w :=
    hG.uniquePath_append_of_mem_support hw₂
  have hlen1 : (hG.uniquePath o v₁).length = G.dist o u + 1 :=
    (hG.uniquePath_length_eq_dist o v₁).trans h₁.vertexLength_eq
  have hlen2 : (hG.uniquePath o v₂).length = G.dist o u + 1 :=
    (hG.uniquePath_length_eq_dist o v₂).trans h₂.vertexLength_eq
  have hv₁_eq : (hG.uniquePath o w).getVert (G.dist o u + 1) = v₁ := by
    rw [← h1, Walk.getVert_append]
    simp [hlen1]
  have hv₂_eq : (hG.uniquePath o w).getVert (G.dist o u + 1) = v₂ := by
    rw [← h2, Walk.getVert_append]
    simp [hlen2]
  exact hne (hv₁_eq.symm.trans hv₂_eq)

/-- Every strict descendant of `u` belongs to the sector of a unique child of `u`. -/
theorem IsTree.mem_sector_ne_iff_existsUnique_child (hG : G.IsTree) {o u v : V} :
    v ∈ hG.sector o u ∧ v ≠ u ↔ ∃! c, hG.IsChild o u c ∧ v ∈ hG.sector o c := by
  classical
  constructor
  · rintro ⟨hv, hne⟩
    let q : G.Walk u v := hG.uniquePath u v
    have hq_not_nil : ¬q.Nil := Walk.not_nil_of_ne hne.symm
    let c : V := q.snd
    have hadj : G.Adj u c := q.adj_snd hq_not_nil
    have hc_q : c ∈ q.support := q.getVert_mem_support 1
    have hc_supp : c ∈ (hG.uniquePath o v).support := by
      rw [← hG.uniquePath_append_of_mem_support hv]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hc_q)
    have huc : hG.IsChild o u c := by
      rw [hG.isChild_def]
      refine ⟨hadj, ?_⟩
      have hdist_uv : G.dist o u + G.dist u v = G.dist o v :=
        hG.isAncestor_iff_dist_add_dist_eq.mp hv
      have hdist_cv : G.dist o c + G.dist c v = G.dist o v :=
        hG.isAncestor_iff_dist_add_dist_eq.mp hc_supp
      have hdist_ucv : G.dist u c + G.dist c v = G.dist u v :=
        hG.dist_add_dist_eq_of_mem_uniquePath_support hc_q
      have huc1 : G.dist u c = 1 := dist_eq_one_iff_adj.mpr hadj
      rw [hG.isAncestor_iff_dist_add_dist_eq, huc1]
      omega
    refine ⟨c, ⟨huc, hc_supp⟩, fun c' ⟨huc', hc'⟩ ↦ ?_⟩
    by_contra hcc'
    exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne huc' huc hcc') hc' hc_supp
  · rintro ⟨c, ⟨huc, hvc⟩, -⟩
    refine ⟨hG.isAncestor_trans huc.isAncestor hvc, ?_⟩
    rintro rfl
    exact hG.notMem_sector_of_isChild huc hvc

/-- The sector below `u` decomposes as `{u}` together with the union of the sectors of the
children of `u`. -/
theorem IsTree.sector_eq_insert_biUnion_children (hG : G.IsTree) (o u : V) :
    hG.sector o u = insert u (⋃ v ∈ hG.children o u, hG.sector o v) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_iUnion, IsTree.mem_children_iff, IsTree.mem_sector_iff]
  by_cases hxu : x = u
  · subst hxu
    simp
  · simp only [hxu, false_or]
    constructor
    · intro hx
      obtain ⟨c, ⟨huc, hxc⟩, -⟩ :=
        (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := x)).mp ⟨hx, hxu⟩
      exact ⟨c, huc, hxc⟩
    · rintro ⟨c, huc, hxc⟩
      exact hG.isAncestor_trans huc.isAncestor hxc

/-- Canonical bijection decomposing the strict descendants of `u` into the disjoint union of the
sectors of its children. -/
noncomputable def IsTree.sigmaChildrenSectorEquiv (hG : G.IsTree) (o u : V) :
    (Σ c : hG.children o u, hG.sector o c.val) ≃ {v : V // v ∈ hG.sector o u ∧ v ≠ u} where
  toFun p :=
    ⟨p.2.val,
      hG.isAncestor_trans p.1.property.isAncestor p.2.property,
      fun h ↦ hG.notMem_sector_of_isChild p.1.property (by simpa [h] using p.2.property)⟩
  invFun v :=
    let h := (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := v.val)).mp v.property
    ⟨⟨Classical.choose h, (Classical.choose_spec h).1.1⟩,
      ⟨v.val, (Classical.choose_spec h).1.2⟩⟩
  left_inv p := by
    rcases p with ⟨⟨c, hc⟩, ⟨x, hx⟩⟩
    have hx_mem : x ∈ hG.sector o u ∧ x ≠ u :=
      ⟨hG.isAncestor_trans hc.isAncestor hx,
        fun h ↦ hG.notMem_sector_of_isChild hc (by simpa [h] using hx)⟩
    have hv := (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := x)).mp hx_mem
    have hceq : Classical.choose hv = c := ((Classical.choose_spec hv).2 c ⟨hc, hx⟩).symm
    refine Sigma.ext (Subtype.ext hceq) ?_
    exact (Subtype.heq_iff_coe_eq fun y ↦ by dsimp only; rw [hceq]).mpr rfl
  right_inv v := Subtype.ext rfl

@[simp]
theorem IsTree.sigmaChildrenSectorEquiv_apply_val (hG : G.IsTree) (o u : V)
    (p : Σ c : hG.children o u, hG.sector o c.val) :
    (hG.sigmaChildrenSectorEquiv o u p).val = p.2.val := rfl

@[simp]
theorem IsTree.sigmaChildrenSectorEquiv_symm_snd_val (hG : G.IsTree) (o u : V)
    (v : {v : V // v ∈ hG.sector o u ∧ v ≠ u}) :
    ((hG.sigmaChildrenSectorEquiv o u).symm v).2.val = v.val := rfl

theorem IsTree.sigmaChildrenSectorEquiv_symm_fst_val_eq (hG : G.IsTree) (o u : V)
    (v : {v : V // v ∈ hG.sector o u ∧ v ≠ u}) {c : V}
    (hc : hG.IsChild o u c) (hvc : v.val ∈ hG.sector o c) :
    ((hG.sigmaChildrenSectorEquiv o u).symm v).1.val = c := by
  have hv := (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := v.val)).mp v.property
  exact ((Classical.choose_spec hv).2 c ⟨hc, hvc⟩).symm

end ParentChildren

/-! ### Finite Ancestor Sets, Double Counting, Locally Finite Balls, and Countability -/

section CountingAndBalls

variable {V : Type*} {G : SimpleGraph V}

/-- The finite set of ancestors of `v` in the rooted tree `(G, o)`. -/
noncomputable def IsTree.ancestorFinset (hG : G.IsTree) [DecidableEq V] (o v : V) : Finset V :=
  (hG.uniquePath o v).support.toFinset

@[simp, grind =]
theorem IsTree.mem_ancestorFinset_iff (hG : G.IsTree) [DecidableEq V] {o u v : V} :
    u ∈ hG.ancestorFinset o v ↔ hG.IsAncestor o u v := by
  simp [IsTree.ancestorFinset, IsTree.isAncestor_def]

/-- The number of ancestors of `v` equals `G.vertexLength o v + 1`. -/
theorem IsTree.card_ancestorFinset (hG : G.IsTree) [DecidableEq V] (o v : V) :
    (hG.ancestorFinset o v).card = G.vertexLength o v + 1 := by
  rw [IsTree.ancestorFinset, List.toFinset_card_of_nodup (hG.uniquePath_isPath o v).support_nodup,
    Walk.length_support, hG.uniquePath_length_eq_dist, vertexLength_def]

@[simp]
theorem IsTree.ancestorFinset_root (hG : G.IsTree) [DecidableEq V] (o : V) :
    hG.ancestorFinset o o = {o} := by
  ext u
  simp [IsTree.isAncestor_root_iff]

/-- Canonical double-counting bijection between pairs `(v, u)` with `u ∈ sector o v` and pairs
`(u, v)` with `v` an ancestor of `u`. -/
def IsTree.sigmaSectorEquivSigmaAncestor (hG : G.IsTree) (o : V) :
    (Σ v : V, hG.sector o v) ≃ (Σ u : V, {v : V // hG.IsAncestor o v u}) where
  toFun p := ⟨p.2.val, ⟨p.1, p.2.property⟩⟩
  invFun q := ⟨q.2.val, ⟨q.1, q.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem IsTree.sigmaSectorEquivSigmaAncestor_apply (hG : G.IsTree) (o : V)
    (p : Σ v : V, hG.sector o v) :
    hG.sigmaSectorEquivSigmaAncestor o p = ⟨p.2.val, ⟨p.1, p.2.property⟩⟩ := rfl

@[simp]
theorem IsTree.sigmaSectorEquivSigmaAncestor_symm_apply (hG : G.IsTree) (o : V)
    (q : Σ u : V, {v : V // hG.IsAncestor o v u}) :
    (hG.sigmaSectorEquivSigmaAncestor o).symm q = ⟨q.2.val, ⟨q.1, q.2.property⟩⟩ := rfl

/-- Closed root balls in a locally finite tree are finite. -/
theorem IsTree.finite_vertexLength_le (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ) :
    {v : V | G.vertexLength o v ≤ n}.Finite := by
  induction n with
  | zero =>
    have hset : {v : V | G.vertexLength o v ≤ 0} = {o} := by
      ext v
      simp [hG.vertexLength_eq_zero_iff]
    rw [hset]
    exact Set.finite_singleton o
  | succ n ih =>
    have hsub : {v : V | G.vertexLength o v ≤ n + 1} ⊆
        {v : V | G.vertexLength o v ≤ n} ∪
          ⋃ w ∈ {v : V | G.vertexLength o v ≤ n}, G.neighborSet w := by
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv
      by_cases hle : G.vertexLength o v ≤ n
      · exact Set.mem_union_left _ hle
      · have hne : v ≠ o := by
          rintro rfl
          rw [vertexLength_self] at hle
          omega
        refine Set.mem_union_right _ ?_
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_neighborSet]
        refine ⟨hG.treeParent o v, ?_, hG.adj_treeParent hne⟩
        have hlen := hG.vertexLength_treeParent_add_one hne
        omega
    exact (ih.union (ih.biUnion fun w _ ↦ Set.toFinite (G.neighborSet w))).subset hsub

/-- The finite closed root ball of radius `n` in a locally finite tree. -/
noncomputable def IsTree.ballFinset (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ) :
    Finset V :=
  (hG.finite_vertexLength_le o n).toFinset

@[simp, grind =]
theorem IsTree.mem_ballFinset_iff (hG : G.IsTree) [G.LocallyFinite] {o v : V} {n : ℕ} :
    v ∈ hG.ballFinset o n ↔ G.vertexLength o v ≤ n :=
  Set.Finite.mem_toFinset _

@[simp, norm_cast]
theorem IsTree.coe_ballFinset (hG : G.IsTree) [G.LocallyFinite] (o : V) (n : ℕ) :
    (hG.ballFinset o n : Set V) = {v : V | G.vertexLength o v ≤ n} :=
  Set.Finite.coe_toFinset _

/-- Every locally finite tree has a countable vertex set. -/
theorem IsTree.countable_of_locallyFinite (hG : G.IsTree) [G.LocallyFinite] : Countable V := by
  obtain ⟨o⟩ := hG.connected.nonempty
  have huniv : (Set.univ : Set V) = ⋃ n : ℕ, {v : V | G.vertexLength o v ≤ n} := by
    ext v
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨G.vertexLength o v, le_rfl⟩
  have hcount : (Set.univ : Set V).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun n ↦ (hG.finite_vertexLength_le o n).countable
  exact Set.countable_univ_iff.mp hcount

end CountingAndBalls

/-! ### Terminal Vertices and Concrete Witnesses -/

section TerminalAndWitnesses

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex `v` of a simple graph `G` is a *terminal vertex* (leaf) if it has a unique neighbor
in `G`. -/
def IsTerminalVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃! u : V, G.Adj v u

theorem isTerminalVertex_def (G : SimpleGraph V) (v : V) :
    G.IsTerminalVertex v ↔ ∃! u : V, G.Adj v u := Iff.rfl

/-- A simple graph `G` has *no terminal vertices* if no vertex has a unique neighbor. -/
def HasNoTerminalVertices (G : SimpleGraph V) : Prop :=
  ∀ v : V, ¬G.IsTerminalVertex v

theorem hasNoTerminalVertices_def (G : SimpleGraph V) :
    G.HasNoTerminalVertices ↔ ∀ v : V, ¬G.IsTerminalVertex v := Iff.rfl

/-- On any nontrivial rooted tree `(G, o)`, having no terminal (unique-neighbor) vertices is
equivalent to the root having at least two children and every non-root vertex having at least one
child. -/
theorem IsTree.hasNoTerminalVertices_iff_children [Nontrivial V] (hG : G.IsTree) (o : V) :
    G.HasNoTerminalVertices ↔
      (hG.children o o).Nontrivial ∧ ∀ w : V, w ≠ o → (hG.children o w).Nonempty := by
  constructor
  · intro hnt
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv⟩ := exists_ne o
      have hne_nil : ¬(hG.uniquePath o v).Nil := Walk.not_nil_of_ne hv.symm
      let c₁ : V := (hG.uniquePath o v).snd
      have hadj₁ : G.Adj o c₁ := (hG.uniquePath o v).adj_snd hne_nil
      have hc₁ : hG.IsChild o o c₁ := ⟨hadj₁, hG.isAncestor_root o c₁⟩
      have hnot_uniq : ¬∃! u : V, G.Adj o u := hnt o
      have hex₂ : ∃ c₂ : V, G.Adj o c₂ ∧ c₂ ≠ c₁ := by
        by_contra hno
        push Not at hno
        exact hnot_uniq ⟨c₁, hadj₁, hno⟩
      obtain ⟨c₂, hadj₂, hne₂⟩ := hex₂
      exact ⟨c₁, hc₁, c₂, ⟨hadj₂, hG.isAncestor_root o c₂⟩, hne₂.symm⟩
    · intro w hw
      have hpar : hG.IsChild o (hG.treeParent o w) w := hG.isChild_treeParent hw
      have hnot_uniq : ¬∃! u : V, G.Adj w u := hnt w
      have hex : ∃ u : V, G.Adj w u ∧ u ≠ hG.treeParent o w := by
        by_contra hno
        push Not at hno
        exact hnot_uniq ⟨hG.treeParent o w, hpar.adj.symm, hno⟩
      obtain ⟨u, hadj, hne⟩ := hex
      rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hchild | hup
      · exact ⟨u, hchild⟩
      · exact (hne (hup.unique_parent hpar)).elim
  · rintro ⟨⟨c₁, hc₁, c₂, hc₂, hne⟩, hnonroot⟩ v ⟨u, hadj, huniq⟩
    by_cases hv : v = o
    · subst hv
      have h1 : c₁ = u := huniq c₁ hc₁.adj
      have h2 : c₂ = u := huniq c₂ hc₂.adj
      exact hne (h1.trans h2.symm)
    · obtain ⟨c, hc⟩ := hnonroot v hv
      have hpar : hG.IsChild o (hG.treeParent o v) v := hG.isChild_treeParent hv
      have h1 : c = u := huniq c hc.adj
      have h2 : hG.treeParent o v = u := huniq (hG.treeParent o v) hpar.adj.symm
      have hlen1 := hc.vertexLength_eq
      have hlen2 := hpar.vertexLength_eq
      rw [h1, ← h2] at hlen1
      omega

/-- In a nontrivial tree with no terminal vertices, every vertex has at least one child relative to
any root `o`. -/
theorem IsTree.children_nonempty_of_hasNoTerminalVertices [Nontrivial V] (hG : G.IsTree) (o : V)
    (h : G.HasNoTerminalVertices) (w : V) : (hG.children o w).Nonempty := by
  obtain ⟨hroot, hnonroot⟩ := (hG.hasNoTerminalVertices_iff_children o).mp h
  by_cases hw : w = o
  · subst hw
    exact hroot.nonempty
  · exact hnonroot w hw

/-- Every nontrivial tree with no terminal vertices has infinitely many vertices. -/
theorem IsTree.infinite_of_hasNoTerminalVertices [Nontrivial V] (hG : G.IsTree)
    (h : G.HasNoTerminalVertices) : Infinite V := by
  obtain ⟨o⟩ := hG.connected.nonempty
  have hchild : ∀ w : V, (hG.children o w).Nonempty :=
    hG.children_nonempty_of_hasNoTerminalVertices o h
  let step : V → V := fun w ↦ Classical.choose (hchild w)
  have hstep : ∀ w, hG.IsChild o w (step w) := fun w ↦ Classical.choose_spec (hchild w)
  let seq : ℕ → V := fun n ↦ step^[n] o
  have hlen : ∀ n, G.vertexLength o (seq n) = n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n o
      rw [hsucc, (hstep (seq n)).vertexLength_eq, ih]
  refine Infinite.of_injective seq fun m n hmn ↦ ?_
  have := congrArg (G.vertexLength o) hmn
  rwa [hlen m, hlen n] at this

/-- Adjacency in the Hasse diagram `SimpleGraph.hasse ℤ`: two integers are adjacent iff they
differ by `1`. -/
theorem hasse_int_adj_iff {a b : ℤ} : (hasse ℤ).Adj a b ↔ a + 1 = b ∨ b + 1 = a := by
  simp [hasse_adj, Order.covBy_iff_add_one_eq]

/-- The bi-infinite integer line `SimpleGraph.hasse ℤ` is a tree. -/
theorem isTree_hasse_int : (hasse ℤ).IsTree :=
  ⟨⟨preconnected_hasse_of_succOrder ℤ⟩, isAcyclic_hasse_of_linearOrder ℤ⟩

/-- The bi-infinite integer line `SimpleGraph.hasse ℤ` is locally finite. -/
noncomputable instance instLocallyFiniteHasseInt : (hasse ℤ).LocallyFinite := fun a ↦ by
  have hset : (hasse ℤ).neighborSet a = {a + 1, a - 1} := by
    ext b
    simp only [mem_neighborSet, hasse_int_adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hset]
  exact Set.Finite.fintype (Set.toFinite _)

/-- Exact graph distance on `SimpleGraph.hasse ℤ`: `(hasse ℤ).dist a b = (a - b).natAbs`. -/
theorem dist_hasse_int (a b : ℤ) : (hasse ℤ).dist a b = (a - b).natAbs := by
  have hwalk_le : ∀ (u v : ℤ) (p : (hasse ℤ).Walk u v), (u - v).natAbs ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons x y z hxy tail ih =>
      have hstep : x + 1 = y ∨ y + 1 = x := hasse_int_adj_iff.mp hxy
      rw [Walk.length_cons]
      omega
  have hlower : (a - b).natAbs ≤ (hasse ℤ).dist a b := by
    obtain ⟨p, hp⟩ := isTree_hasse_int.connected.exists_walk_length_eq_dist a b
    rw [← hp]
    exact hwalk_le a b p
  have hwalk_up : ∀ (u : ℤ) (n : ℕ), ∃ p : (hasse ℤ).Walk u (u + n), p.length = n := by
    intro u n
    induction n generalizing u with
    | zero => exact ⟨.copy .nil rfl (by omega), by simp⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih (u + 1)
      have hadj : (hasse ℤ).Adj u (u + 1) := hasse_int_adj_iff.mpr (Or.inl rfl)
      exact ⟨(Walk.cons hadj p).copy rfl (by omega), by simp [hp]⟩
  have hupper : (hasse ℤ).dist a b ≤ (a - b).natAbs := by
    rcases le_total a b with hab | hba
    · obtain ⟨p, hp⟩ := hwalk_up a (b - a).toNat
      have heq : a + ((b - a).toNat : ℤ) = b := by omega
      have hdist : (hasse ℤ).dist a b ≤ (b - a).toNat := by
        simpa [hp] using dist_le (p.copy rfl heq)
      have hnat : (b - a).toNat = (a - b).natAbs := by omega
      rwa [hnat] at hdist
    · obtain ⟨p, hp⟩ := hwalk_up b (a - b).toNat
      have heq : b + ((a - b).toNat : ℤ) = a := by omega
      have hdist : (hasse ℤ).dist b a ≤ (a - b).toNat := by
        simpa [hp] using dist_le (p.copy rfl heq)
      rw [dist_comm] at hdist
      have hnat : (a - b).toNat = (a - b).natAbs := by omega
      rwa [hnat] at hdist
  exact le_antisymm hupper hlower

/-- Positive witness: the bi-infinite integer line `SimpleGraph.hasse ℤ` has no terminal vertices
(every integer `a` has the two distinct neighbors `a + 1` and `a - 1`). -/
theorem hasNoTerminalVertices_hasse_int : (hasse ℤ).HasNoTerminalVertices := by
  intro a ⟨u, _, huniq⟩
  have h1 : a + 1 = u := huniq (a + 1) (hasse_int_adj_iff.mpr (Or.inl rfl))
  have h2 : a - 1 = u := huniq (a - 1) (hasse_int_adj_iff.mpr (Or.inr (by omega)))
  omega

/-- Negative witness: the 2-vertex nontrivial path tree `pathGraph 2` has a terminal vertex (`0`
has unique neighbor `1`). -/
theorem not_hasNoTerminalVertices_pathGraph_two : ¬(pathGraph 2).HasNoTerminalVertices := by
  intro h
  exact h 0 ⟨1, by simp [pathGraph_adj], fun u hu ↦ by fin_cases u <;> simp_all [pathGraph_adj]⟩

/-- Negative witness: the infinite one-ended ray `SimpleGraph.hasse ℕ` has terminal vertex `0`
(whose unique neighbor is `1`). -/
theorem not_hasNoTerminalVertices_hasse_nat : ¬(hasse ℕ).HasNoTerminalVertices := by
  intro h
  refine h 0 ⟨1, ?_, ?_⟩
  · simp [hasse_adj, Order.covBy_iff_add_one_eq]
  · intro u hu
    simp only [hasse_adj, Order.covBy_iff_add_one_eq] at hu
    omega

/-- Sharpness witness for `[Nontrivial V]` in `IsTree.infinite_of_hasNoTerminalVertices`: the
1-vertex tree `pathGraph 1` has no vertex with a unique neighbor (its sole vertex has `0`
neighbors), yet is finite. -/
theorem hasNoTerminalVertices_pathGraph_one : (pathGraph 1).HasNoTerminalVertices := by
  intro v ⟨u, hadj, _⟩
  exact hadj.ne (Subsingleton.elim v u)

end TerminalAndWitnesses

end SimpleGraph
