module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Rooted Tree Height, Non-Leaf Minimum Vertex Covers, and Diameter Midpoints

This module develops finite rooted-tree height, non-leaf minimum vertex covers, the bipartite
upper bound on tree vertex cover numbers, and diameter-midpoint root selection on `SimpleGraph V`:

1. **Rooted tree height (`SimpleGraph.IsTree.treeHeightAt`, `SimpleGraph.IsTree.treeHeight`)**:
   the maximum distance from a vertex `u` to vertices in its rooted sector `hT.sector o u` on a
   finite tree, with attainment, monotonicity across children, zero-height characterizations in
   terms of empty child sets and degree-one leaves, and comparison with the overall root height
   `hT.treeHeight o`.
2. **Non-leaf minimum vertex covers and bipartite bound
   (`SimpleGraph.IsTree.exists_minVertexCover_no_leaves`,
   `SimpleGraph.IsTree.vertexCoverNum_le_card_div_two`)**: every finite tree rooted at a non-leaf
   vertex `z` admits a minimum vertex cover `U` containing no leaves and characterized recursively
   by `v ∈ U ↔ ∃ c, hT.IsChild z v c ∧ c ∉ U`; moreover `T.vertexCoverNum ≤ Fintype.card V / 2`.
3. **Diameter-midpoint root theorem (`SimpleGraph.IsTree.exists_root_treeHeight_eq_diam_midpoint`,
   `SimpleGraph.IsTree.exists_root_treeHeight_eq_diam_midpoint_ncard`)**: every finite tree of
   diameter `T.diam ≥ 3` has a diametral path `p` whose midpoint `z = p.getVert (T.diam / 2)` is a
   non-leaf satisfying `hT.treeHeight z = (T.diam + 1) / 2` and intersecting every vertex cover in
   at least `(T.diam + 1) / 2` vertices.
4. **Concrete `[Nontrivial]` and sharpness witnesses**: positive tree heights, tight non-leaf
   minimum vertex covers, and diameter-midpoint witnesses on `pathGraph 3` and `pathGraph 4`,
   together with sharpness of the non-leaf root condition on `pathGraph 2`.

## Main declarations

- `SimpleGraph.IsTree.treeHeightAt`, `SimpleGraph.IsTree.treeHeight`,
  `SimpleGraph.IsTree.treeHeightAt_def`, `SimpleGraph.IsTree.treeHeight_def`,
  `SimpleGraph.IsTree.dist_le_treeHeightAt`,
  `SimpleGraph.IsTree.exists_mem_sector_dist_eq_treeHeightAt`,
  `SimpleGraph.IsTree.treeHeightAt_le_of_forall_dist_le`,
  `SimpleGraph.IsTree.treeHeightAt_of_subsingleton`,
  `SimpleGraph.IsTree.treeHeightAt_add_one_le_of_isChild`,
  `SimpleGraph.IsTree.exists_isChild_treeHeightAt_eq`,
  `SimpleGraph.IsTree.treeHeightAt_eq_zero_iff_children_eq_empty`,
  `SimpleGraph.IsTree.one_le_treeHeightAt_iff_children_nonempty`,
  `SimpleGraph.IsTree.neighborSet_root_eq_children`,
  `SimpleGraph.IsTree.neighborSet_eq_insert_children`,
  `SimpleGraph.IsTree.treeParent_notMem_children`,
  `SimpleGraph.IsTree.treeHeightAt_eq_zero_iff_ncard_neighborSet_eq_one`,
  `SimpleGraph.IsTree.dist_add_treeHeightAt_le_treeHeight`,
  `SimpleGraph.IsTree.treeHeightAt_le_treeHeight`,
  `SimpleGraph.IsTree.dist_le_treeHeight`, `SimpleGraph.IsTree.treeHeight_eq_zero_iff_subsingleton`,
  `SimpleGraph.IsTree.treeHeight_le_diam`
- `SimpleGraph.IsTree.exists_minVertexCover_no_leaves`,
  `SimpleGraph.IsTree.vertexCoverNum_le_card_div_two`
- `SimpleGraph.IsVertexCover.div_two_le_card_filter_support`,
  `SimpleGraph.IsVertexCover.div_two_le_ncard_inter_support`,
  `SimpleGraph.IsTree.exists_root_treeHeight_eq_diam_midpoint_ncard`,
  `SimpleGraph.IsTree.exists_root_treeHeight_eq_diam_midpoint`
- `SimpleGraph.pathGraph_three_treeHeight_one`,
  `SimpleGraph.pathGraph_three_nonLeaf_minVertexCover`,
  `SimpleGraph.pathGraph_three_vertexCoverNum_eq_one`,
  `SimpleGraph.pathGraph_four_diam_midpoint_witness`,
  `SimpleGraph.not_exists_nonLeaf_child_cover_pathGraph_two_zero`

## References

* David Fabian, Patrick Morris, Tibor Szabó, *Slow graph bootstrap percolation II: Accelerating
  properties*, arXiv:2311.18786 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Rooted Tree Height -/

section TreeHeight

variable {V : Type*} {T : SimpleGraph V}

/-- The rooted subtree height of `u` relative to root `o` in a tree `T`, defined as
`sSup { T.dist u v | v ∈ hT.sector o u }`. When `V` is finite, since `u ∈ hT.sector o u`, the
supremum is attained and never takes a junk value. -/
noncomputable def IsTree.treeHeightAt (hT : T.IsTree) (o u : V) : ℕ :=
  sSup { T.dist u v | v ∈ hT.sector o u }

/-- The rooted height of a tree `T` at root `o`, defined as `hT.treeHeightAt o o`. -/
noncomputable abbrev IsTree.treeHeight (hT : T.IsTree) (o : V) : ℕ :=
  hT.treeHeightAt o o

/-- Definitional unfolding of `SimpleGraph.IsTree.treeHeightAt`. -/
theorem IsTree.treeHeightAt_def (hT : T.IsTree) (o u : V) :
    hT.treeHeightAt o u = sSup { T.dist u v | v ∈ hT.sector o u } := rfl

/-- Definitional unfolding of `SimpleGraph.IsTree.treeHeight`. -/
theorem IsTree.treeHeight_def (hT : T.IsTree) (o : V) :
    hT.treeHeight o = hT.treeHeightAt o o := rfl

private lemma IsTree.dist_eq_add_one_of_isChild_mem_sector (hT : T.IsTree) {o u c v : V}
    (hc : hT.IsChild o u c) (hv : v ∈ hT.sector o c) :
    T.dist u v = T.dist c v + 1 := by
  have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
  have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hv
  have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans hc.isAncestor hv)
  omega

/-- The neighbors of the root `o` in `(T, o)` are precisely its children. -/
theorem IsTree.neighborSet_root_eq_children (hT : T.IsTree) (o : V) :
    T.neighborSet o = hT.children o o := by
  ext v
  simp [IsTree.mem_children_iff, IsTree.isChild_def]

/-- The neighbors of a non-root vertex `u ≠ o` in `(T, o)` consist of its unique parent
`hT.treeParent o u` together with its children `hT.children o u`. -/
theorem IsTree.neighborSet_eq_insert_children (hT : T.IsTree) {o u : V} (hu : u ≠ o) :
    T.neighborSet u = insert (hT.treeParent o u) (hT.children o u) := by
  ext v
  rw [mem_neighborSet, Set.mem_insert_iff, IsTree.mem_children_iff,
    hT.adj_iff_isChild_or_isChild (o := o), or_comm, eq_comm, hT.treeParent_eq_iff hu]

/-- The parent of a non-root vertex `u ≠ o` is never a child of `u`. -/
theorem IsTree.treeParent_notMem_children (hT : T.IsTree) {o u : V} (hu : u ≠ o) :
    hT.treeParent o u ∉ hT.children o u := by
  intro hchild
  have hpar := hT.isChild_treeParent hu
  have hlen1 := hpar.vertexLength_eq
  have hlen2 := hchild.vertexLength_eq
  omega

/-- If every vertex in `hT.sector o u` lies at distance at most `k` from `u`, then
`hT.treeHeightAt o u ≤ k`. -/
theorem IsTree.treeHeightAt_le_of_forall_dist_le (hT : T.IsTree) {o u : V} {k : ℕ}
    (hk : ∀ v ∈ hT.sector o u, T.dist u v ≤ k) : hT.treeHeightAt o u ≤ k := by
  refine csSup_le ⟨T.dist u u, u, hT.self_mem_sector o u, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hk v hv

@[simp]
theorem IsTree.treeHeightAt_of_subsingleton [Subsingleton V] (hT : T.IsTree) (o u : V) :
    hT.treeHeightAt o u = 0 :=
  Nat.eq_zero_of_le_zero (hT.treeHeightAt_le_of_forall_dist_le fun v _ ↦ by
    rw [Subsingleton.elim v u, dist_self])

variable [Finite V]

/-- Every vertex in `hT.sector o u` has distance at most `hT.treeHeightAt o u` from `u`. -/
theorem IsTree.dist_le_treeHeightAt (hT : T.IsTree) {o u v : V} (hv : v ∈ hT.sector o u) :
    T.dist u v ≤ hT.treeHeightAt o u :=
  le_csSup ((Set.toFinite (hT.sector o u)).image (T.dist u)).bddAbove ⟨v, hv, rfl⟩

/-- The rooted height `hT.treeHeightAt o u` is attained by some vertex in `hT.sector o u`. -/
theorem IsTree.exists_mem_sector_dist_eq_treeHeightAt (hT : T.IsTree) (o u : V) :
    ∃ v ∈ hT.sector o u, T.dist u v = hT.treeHeightAt o u := by
  have hne : { T.dist u v | v ∈ hT.sector o u }.Nonempty :=
    ⟨T.dist u u, u, hT.self_mem_sector o u, rfl⟩
  have hmem : hT.treeHeightAt o u ∈ { T.dist u v | v ∈ hT.sector o u } :=
    Nat.sSup_mem hne ((Set.toFinite (hT.sector o u)).image (T.dist u)).bddAbove
  rcases hmem with ⟨v, hv, hdv⟩
  exact ⟨v, hv, hdv⟩

/-- Every child `c` of `u` in `(T, o)` satisfies `hT.treeHeightAt o c + 1 ≤ hT.treeHeightAt o u`.
-/
theorem IsTree.treeHeightAt_add_one_le_of_isChild (hT : T.IsTree) {o u c : V}
    (hc : hT.IsChild o u c) : hT.treeHeightAt o c + 1 ≤ hT.treeHeightAt o u := by
  obtain ⟨v, hv, hdv⟩ := hT.exists_mem_sector_dist_eq_treeHeightAt o c
  have hvu : v ∈ hT.sector o u := hT.isAncestor_trans hc.isAncestor hv
  have hdist := hT.dist_eq_add_one_of_isChild_mem_sector hc hv
  rw [← hdv, ← hdist]
  exact hT.dist_le_treeHeightAt hvu

/-- Any vertex `u` with positive rooted height `1 ≤ hT.treeHeightAt o u` has a child `c`
realizing `hT.treeHeightAt o u = hT.treeHeightAt o c + 1`. -/
theorem IsTree.exists_isChild_treeHeightAt_eq (hT : T.IsTree) {o u : V}
    (hpos : 1 ≤ hT.treeHeightAt o u) :
    ∃ c : V, hT.IsChild o u c ∧ hT.treeHeightAt o u = hT.treeHeightAt o c + 1 := by
  obtain ⟨v, hv, hdv⟩ := hT.exists_mem_sector_dist_eq_treeHeightAt o u
  have hne : v ≠ u := by
    rintro rfl
    simp at hdv
    omega
  obtain ⟨c, ⟨huc, hvc⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := v)).mp ⟨hv, hne⟩
  have hdist := hT.dist_eq_add_one_of_isChild_mem_sector huc hvc
  have hle1 : hT.treeHeightAt o u ≤ hT.treeHeightAt o c + 1 := by
    rw [← hdv, hdist]
    exact Nat.add_le_add_right (hT.dist_le_treeHeightAt hvc) 1
  have hle2 : hT.treeHeightAt o c + 1 ≤ hT.treeHeightAt o u :=
    hT.treeHeightAt_add_one_le_of_isChild huc
  exact ⟨c, huc, le_antisymm hle1 hle2⟩

/-- A vertex has rooted height `0` if and only if it has no children. -/
theorem IsTree.treeHeightAt_eq_zero_iff_children_eq_empty (hT : T.IsTree) (o u : V) :
    hT.treeHeightAt o u = 0 ↔ hT.children o u = ∅ := by
  constructor
  · intro h0
    ext c
    simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro hc
    have hle := hT.treeHeightAt_add_one_le_of_isChild hc
    omega
  · intro hempty
    refine Nat.eq_zero_of_le_zero (hT.treeHeightAt_le_of_forall_dist_le fun v hv ↦ ?_)
    have hsec : hT.sector o u = {u} := by
      rw [hT.sector_eq_insert_biUnion_children, hempty]
      simp
    rw [hsec, Set.mem_singleton_iff] at hv
    subst hv
    simp

/-- A vertex has positive rooted height if and only if its child set is nonempty. -/
theorem IsTree.one_le_treeHeightAt_iff_children_nonempty (hT : T.IsTree) (o u : V) :
    1 ≤ hT.treeHeightAt o u ↔ (hT.children o u).Nonempty := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, hT.treeHeightAt_eq_zero_iff_children_eq_empty,
    ← Set.ne_empty_iff_nonempty]

/-- A non-root vertex `u ≠ o` has rooted height `0` if and only if it is a leaf
(`(T.neighborSet u).ncard = 1`). -/
theorem IsTree.treeHeightAt_eq_zero_iff_ncard_neighborSet_eq_one (hT : T.IsTree) {o u : V}
    (hu : u ≠ o) : hT.treeHeightAt o u = 0 ↔ (T.neighborSet u).ncard = 1 := by
  rw [hT.treeHeightAt_eq_zero_iff_children_eq_empty, hT.neighborSet_eq_insert_children hu,
    Set.ncard_insert_of_notMem (hT.treeParent_notMem_children hu) (Set.toFinite _),
    Nat.add_eq_right, Set.ncard_eq_zero (Set.toFinite _)]

/-- Distance from root `o` to `u` plus `hT.treeHeightAt o u` is at most `hT.treeHeight o`. -/
theorem IsTree.dist_add_treeHeightAt_le_treeHeight (hT : T.IsTree) (o u : V) :
    T.dist o u + hT.treeHeightAt o u ≤ hT.treeHeight o := by
  obtain ⟨v, hv, hdv⟩ := hT.exists_mem_sector_dist_eq_treeHeightAt o u
  have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hv
  rw [← hdv, hadd]
  exact hT.dist_le_treeHeightAt (hT.isAncestor_root o v)

/-- Subtree height at any vertex is bounded above by the rooted height of the whole tree. -/
theorem IsTree.treeHeightAt_le_treeHeight (hT : T.IsTree) (o u : V) :
    hT.treeHeightAt o u ≤ hT.treeHeight o :=
  le_trans le_add_self (hT.dist_add_treeHeightAt_le_treeHeight o u)

/-- Every vertex lies at distance at most `hT.treeHeight o` from the root `o`. -/
theorem IsTree.dist_le_treeHeight (hT : T.IsTree) (o v : V) :
    T.dist o v ≤ hT.treeHeight o :=
  hT.dist_le_treeHeightAt (hT.isAncestor_root o v)

/-- A finite tree has rooted height `0` if and only if its vertex type is a subsingleton. -/
theorem IsTree.treeHeight_eq_zero_iff_subsingleton (hT : T.IsTree) (o : V) :
    hT.treeHeight o = 0 ↔ Subsingleton V := by
  constructor
  · intro h0
    refine subsingleton_iff.mpr fun a b ↦ ?_
    have ha : T.dist o a = 0 := by
      have := hT.dist_le_treeHeight o a
      omega
    have hb : T.dist o b = 0 := by
      have := hT.dist_le_treeHeight o b
      omega
    have hao : a = o := (hT.connected.dist_eq_zero_iff.mp ha).symm
    have hbo : b = o := (hT.connected.dist_eq_zero_iff.mp hb).symm
    exact hao.trans hbo.symm
  · intro _
    exact hT.treeHeightAt_of_subsingleton o o

/-- The rooted height of a finite tree is at most its diameter. -/
theorem IsTree.treeHeight_le_diam (hT : T.IsTree) (o : V) : hT.treeHeight o ≤ T.diam := by
  have : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  exact hT.treeHeightAt_le_of_forall_dist_le fun v _ ↦ dist_le_diam hed

end TreeHeight

/-! ### 2. Non-Leaf Minimum Vertex Covers and Bipartite Bound -/

section VertexCover

variable {V : Type*} {T : SimpleGraph V}

private lemma isVertexCover_swap_parent [DecidableEq V] (hT : T.IsTree) {z v : V}
    {U : Finset V} (hU : T.IsVertexCover (U : Set V))
    (hchild : ∀ c : V, hT.IsChild z v c → c ∈ U) :
    T.IsVertexCover (((if v = z then U.erase v
      else insert (hT.treeParent z v) (U.erase v) : Finset V) : Set V)) := by
  let U' : Finset V := if v = z then U.erase v else insert (hT.treeParent z v) (U.erase v)
  have hmem_of_erase : ∀ x : V, x ∈ U.erase v → x ∈ U' := fun x hx ↦ by
    by_cases hv : v = z
    · simpa [U', hv] using hx
    · simp [U', hv, hx]
  have hother : ∀ x y : V, T.Adj x y → x = v → y ∈ U' := by
    intro x y hadj hxv
    rw [hxv] at hadj
    have hne : y ≠ v := hadj.ne'
    by_cases hv : v = z
    · have hcy : hT.IsChild z v y := ⟨hadj, hv ▸ hT.isAncestor_root z y⟩
      exact hmem_of_erase y (Finset.mem_erase.mpr ⟨hne, hchild y hcy⟩)
    · rcases (hT.adj_iff_isChild_or_isChild (o := z)).mp hadj with hcy | hpy
      · exact hmem_of_erase y (Finset.mem_erase.mpr ⟨hne, hchild y hcy⟩)
      · have hpar : y = hT.treeParent z v := ((hT.treeParent_eq_iff hv).mpr hpy).symm
        simp [U', hv, hpar]
  intro a b hab
  by_cases ha : a = v
  · exact Or.inr (hother a b hab ha)
  · by_cases hb : b = v
    · exact Or.inl (hother b a hab.symm hb)
    · rcases hU hab with haU | hbU
      · exact Or.inl (hmem_of_erase a (Finset.mem_erase.mpr ⟨ha, haU⟩))
      · exact Or.inr (hmem_of_erase b (Finset.mem_erase.mpr ⟨hb, hbU⟩))

/-- Every finite tree rooted at a non-leaf vertex `z` admits a minimum vertex cover `U`
containing no leaves (`(T.neighborSet u).ncard ≠ 1` for all `u ∈ U`), such that a vertex
belongs to `U` if and only if it has a child outside `U`. -/
theorem IsTree.exists_minVertexCover_no_leaves [Finite V] (hT : T.IsTree) {z : V}
    (hz : (T.neighborSet z).ncard ≠ 1) :
    ∃ U : Finset V,
      T.IsVertexCover (U : Set V) ∧
      (U.card : ℕ∞) = T.vertexCoverNum ∧
      (∀ u ∈ U, (T.neighborSet u).ncard ≠ 1) ∧
      ∀ v : V, v ∈ U ↔ ∃ c : V, hT.IsChild z v c ∧ c ∉ U := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨S, hScard, hScov⟩ := T.vertexCoverNum_exists
  let Sfin : Finset V := S.toFinset
  have hSfin_coe : (Sfin : Set V) = S := Set.coe_toFinset S
  have hSfin_card : (Sfin.card : ℕ∞) = T.vertexCoverNum := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hSfin_coe, hScard]
  let MinCovers : Finset (Finset V) := Finset.univ.filter fun U : Finset V ↦
    T.IsVertexCover (U : Set V) ∧ (U.card : ℕ∞) = T.vertexCoverNum
  have hne : MinCovers.Nonempty := ⟨Sfin, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rwa [hSfin_coe], hSfin_card⟩⟩
  obtain ⟨U, hU_mem, hU_min⟩ :=
    Finset.exists_min_image MinCovers (fun U : Finset V ↦ ∑ u ∈ U, T.dist z u) hne
  obtain ⟨hU_cov, hU_card⟩ := (Finset.mem_filter.mp hU_mem).2
  have hcard_contrad : ∀ W : Finset V, T.IsVertexCover (W : Set V) → W.card < U.card → False := by
    intro W hW_cov hW_lt
    have hlt_enat : (W.card : ℕ∞) < (U.card : ℕ∞) := Nat.cast_lt.mpr hW_lt
    have hle : T.vertexCoverNum ≤ (W.card : ℕ∞) := by
      simpa [Set.encard_coe_eq_coe_finsetCard] using hW_cov.vertexCoverNum_le
    rw [hU_card] at hlt_enat
    exact (lt_of_le_of_lt hle hlt_enat).false
  have hiff : ∀ v : V, v ∈ U ↔ ∃ c : V, hT.IsChild z v c ∧ c ∉ U := by
    intro v
    refine ⟨fun hvU ↦ ?_, fun ⟨c, hvc, hcU⟩ ↦ (hU_cov hvc.adj).resolve_right hcU⟩
    by_contra hno
    push Not at hno
    let U' : Finset V := if v = z then U.erase v else insert (hT.treeParent z v) (U.erase v)
    have hU'_cov : T.IsVertexCover (U' : Set V) := isVertexCover_swap_parent hT hU_cov hno
    by_cases hv : v = z
    · exact hcard_contrad U' hU'_cov (by simpa [U', hv] using Finset.card_erase_lt_of_mem hvU)
    · by_cases hw : hT.treeParent z v ∈ U
      · have hsub : U' = U.erase v := by
          simp [U', hv, Finset.insert_eq_of_mem
            (Finset.mem_erase.mpr ⟨(hT.adj_treeParent hv).ne, hw⟩)]
        exact hcard_contrad U' hU'_cov (hsub ▸ Finset.card_erase_lt_of_mem hvU)
      · have hnot_mem : hT.treeParent z v ∉ U.erase v := fun h ↦ hw (Finset.mem_of_mem_erase h)
        have hcard' : U'.card = U.card := by
          simp [U', hv, Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_add_one hvU]
        have hU'_mem : U' ∈ MinCovers :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_cov, by rw [hcard', hU_card]⟩
        have hsum_U' : ∑ u ∈ U', T.dist z u =
            T.dist z (hT.treeParent z v) + ∑ u ∈ U.erase v, T.dist z u := by
          simp [U', hv, Finset.sum_insert hnot_mem]
        have hsum_U : ∑ u ∈ U, T.dist z u = T.dist z v + ∑ u ∈ U.erase v, T.dist z u :=
          (Finset.add_sum_erase U (fun u ↦ T.dist z u) hvU).symm
        have hdist_par : T.dist z v = T.dist z (hT.treeParent z v) + 1 :=
          (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hv)).2
        have hle_min := hU_min U' hU'_mem
        omega
  refine ⟨U, hU_cov, hU_card, fun u huU ↦ ?_, hiff⟩
  obtain ⟨c, huc, -⟩ := (hiff u).mp huU
  by_cases hu : u = z
  · rwa [hu]
  · have hpos : 1 ≤ hT.treeHeightAt z u :=
      (hT.one_le_treeHeightAt_iff_children_nonempty z u).mpr ⟨c, huc⟩
    rw [ne_eq, ← hT.treeHeightAt_eq_zero_iff_ncard_neighborSet_eq_one hu]
    omega

/-- The vertex cover number of any finite tree is at most `Fintype.card V / 2`. -/
theorem IsTree.vertexCoverNum_le_card_div_two [Fintype V] (hT : T.IsTree) :
    T.vertexCoverNum ≤ (Fintype.card V / 2 : ℕ) := by
  classical
  let c : T.Coloring (Fin 2) := hT.coloringTwo
  let classFinset : Fin 2 → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  have hcov_class : ∀ i : Fin 2, T.IsVertexCover (classFinset i : Set V) := by
    intro i u v hadj
    have hne : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid hadj)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      classFinset]
    have hu := (c u).isLt; have hv := (c v).isLt; have hi := i.isLt
    omega
  have hdisj : Disjoint (classFinset 0) (classFinset 1) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero,
      Fin.val_one, classFinset] at hv0 hv1
    omega
  have hunion : classFinset 0 ∪ classFinset 1 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, iff_true, classFinset]
    have hv := (c v).isLt; omega
  have hsum : (classFinset 0).card + (classFinset 1).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hbound : ∀ i : Fin 2, (classFinset i).card ≤ Fintype.card V / 2 →
      T.vertexCoverNum ≤ ((Fintype.card V / 2 : ℕ) : ℕ∞) := fun i hle ↦
    calc T.vertexCoverNum
        ≤ (classFinset i : Set V).encard := (hcov_class i).vertexCoverNum_le
      _ = ((classFinset i).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard (classFinset i)
      _ ≤ ((Fintype.card V / 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
  rcases le_total (classFinset 0).card (classFinset 1).card with hle | hle
  · exact hbound 0 (by omega)
  · exact hbound 1 (by omega)

end VertexCover

/-! ### 3. Diameter-Midpoint Root Theorem -/

section DiamMidpoint

variable {V : Type*} {T : SimpleGraph V}

private lemma dist_getVert_eq_sub_of_length_eq_dist (hconn : T.Connected) {a b : V}
    {p : T.Walk a b} (hlen : p.length = T.dist a b) {k : ℕ} (hk : k ≤ p.length) :
    T.dist a (p.getVert k) = k ∧ T.dist (p.getVert k) b = p.length - k := by
  have hle1 : T.dist a (p.getVert k) ≤ k := by
    have htake := dist_le (p.take k)
    rwa [Walk.take_length, min_eq_left hk] at htake
  have hle2 : T.dist (p.getVert k) b ≤ p.length - k := by
    have hdrop := dist_le (p.drop k)
    rwa [Walk.drop_length] at hdrop
  have htri := hconn.dist_triangle (u := a) (v := p.getVert k) (w := b)
  omega

/-- Any vertex cover `U` of `T` meets the support of any simple path `p` in at least
`(p.length + 1) / 2` vertices. -/
theorem IsVertexCover.div_two_le_card_filter_support [DecidableEq V] {a b : V} {p : T.Walk a b}
    (hp : p.IsPath) {U : Finset V} (hU : T.IsVertexCover (U : Set V)) :
    (p.length + 1) / 2 ≤ #{v ∈ U | v ∈ p.support} := by
  let m : ℕ := (p.length + 1) / 2
  have hm : ∀ j : Fin m, 2 * j.val + 1 ≤ p.length := fun j ↦ by
    have hj : j.val < (p.length + 1) / 2 := j.isLt; omega
  let idx : Fin m → ℕ := fun j ↦ if p.getVert (2 * j.val) ∈ U then 2 * j.val else 2 * j.val + 1
  have hidx_le : ∀ j : Fin m, idx j ≤ p.length := fun j ↦ by
    have hj := hm j; dsimp [idx]; split_ifs <;> omega
  let f : Fin m → V := fun j ↦ p.getVert (idx j)
  have hf_mem : ∀ j ∈ (Finset.univ : Finset (Fin m)), f j ∈ U.filter (· ∈ p.support) := by
    intro j _
    have hj := hm j
    refine Finset.mem_filter.mpr ⟨?_, p.getVert_mem_support (idx j)⟩
    dsimp [f, idx]
    split_ifs with h0
    · exact h0
    · exact (hU (p.adj_getVert_succ (by omega : 2 * j.val < p.length))).resolve_left h0
  have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin m)) := by
    intro j₁ _ j₂ _ hfeq
    have heq_idx := hp.getVert_injOn (hidx_le j₁) (hidx_le j₂) hfeq
    have hdiv : ∀ j : Fin m, idx j / 2 = j.val := fun j ↦ by dsimp [idx]; split_ifs <;> omega
    exact Fin.ext (by rw [← hdiv j₁, ← hdiv j₂, heq_idx])
  calc (p.length + 1) / 2 = (Finset.univ : Finset (Fin m)).card := by simp [m]
    _ ≤ #{v ∈ U | v ∈ p.support} := Finset.card_le_card_of_injOn f hf_mem hf_inj

/-- Any vertex cover `U` of `T` meets the support of any simple path `p` in at least
`(p.length + 1) / 2` vertices (`Set.ncard` form without `[DecidableEq V]`). -/
theorem IsVertexCover.div_two_le_ncard_inter_support {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    {U : Finset V} (hU : T.IsVertexCover (U : Set V)) :
    (p.length + 1) / 2 ≤ ((U : Set V) ∩ {v : V | v ∈ p.support}).ncard := by
  classical
  have h := hU.div_two_le_card_filter_support hp
  have hcoe : ((U.filter (· ∈ p.support) : Finset V) : Set V) =
      (U : Set V) ∩ {v : V | v ∈ p.support} := by
    ext v
    simp
  rwa [← hcoe, Set.ncard_coe_finset]

/-- **Diameter-midpoint root theorem (`Set.ncard` form without `[DecidableEq V]`)**: in any finite
tree `T` of diameter `T.diam ≥ 3`, there exists a diametral path `p : T.Walk a b` whose midpoint
`z = p.getVert (T.diam / 2)` is a non-leaf vertex of height `(T.diam + 1) / 2` such that every
vertex cover meets `p.support` in at least `(T.diam + 1) / 2` vertices. -/
theorem IsTree.exists_root_treeHeight_eq_diam_midpoint_ncard [Finite V] (hT : T.IsTree)
    (hdiam : 3 ≤ T.diam) :
    ∃ (a b z : V) (p : T.Walk a b),
      p.IsPath ∧
      p.length = T.diam ∧
      z = p.getVert (T.diam / 2) ∧
      (T.neighborSet z).ncard ≠ 1 ∧
      hT.treeHeight z = (T.diam + 1) / 2 ∧
      ∀ U : Finset V, T.IsVertexCover (U : Set V) →
        (T.diam + 1) / 2 ≤ ((U : Set V) ∩ {v : V | v ∈ p.support}).ncard := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  let p : T.Walk a b := hT.uniquePath a b
  have hp : p.IsPath := hT.uniquePath_isPath a b
  have hplen : p.length = T.diam := (hT.uniquePath_length_eq_dist a b).trans hab
  let k : ℕ := T.diam / 2
  have hk_lt : k + 1 ≤ p.length := by omega
  let z : V := p.getVert k
  have hdeg : (T.neighborSet z).ncard ≠ 1 := by
    let x₁ : V := p.getVert (k - 1)
    let x₂ : V := p.getVert (k + 1)
    have hx₁ : T.Adj z x₁ := by
      have hadj := p.adj_getVert_succ (by omega : k - 1 < p.length)
      rw [show k - 1 + 1 = k by omega] at hadj
      exact hadj.symm
    have hx₂ : T.Adj z x₂ := p.adj_getVert_succ (by omega : k < p.length)
    have hne₁₂ : x₁ ≠ x₂ := fun h ↦ by
      have heq := hp.getVert_injOn (by omega : k - 1 ≤ p.length) (by omega : k + 1 ≤ p.length) h
      omega
    have hsub : ({x₁, x₂} : Set V) ⊆ T.neighborSet z := by
      rintro w (rfl | rfl) <;> assumption
    have hcard_le := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hne₁₂] at hcard_le
    omega
  have hdist_az : T.dist a z = k ∧ T.dist z b = p.length - k :=
    dist_getVert_eq_sub_of_length_eq_dist hT.connected
      (hT.uniquePath_length_eq_dist a b) (Nat.le_of_succ_le hk_lt)
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hheight : hT.treeHeight z = (T.diam + 1) / 2 := by
    refine le_antisymm ?_ (by have := hT.dist_le_treeHeight z b; omega)
    refine hT.treeHeightAt_le_of_forall_dist_le fun v _ ↦ ?_
    let w : T.Walk a b := (hT.uniquePath a v).append (hT.uniquePath v b)
    have hwb : w.bypass = p := hT.uniquePath_eq_of_isPath w.bypass_isPath
    have hz_w : z ∈ w.support := w.support_bypass_subset_support (hwb ▸ p.getVert_mem_support k)
    rcases (Walk.mem_support_append_iff _ _).mp hz_w with hz_av | hz_vb
    · have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_av
      have hle := dist_le_diam hed (u := a) (v := v)
      omega
    · have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_vb
      have hle := dist_le_diam hed (u := v) (v := b)
      have hcomm : T.dist v z = T.dist z v := dist_comm
      omega
  refine ⟨a, b, z, p, hp, hplen, rfl, hdeg, hheight, fun U hU ↦ ?_⟩
  rw [← hplen]
  exact hU.div_two_le_ncard_inter_support hp

/-- **Diameter-midpoint root theorem**: in any finite tree `T` of diameter `T.diam ≥ 3`, there
exists a diametral path `p : T.Walk a b` whose midpoint `z = p.getVert (T.diam / 2)` is a non-leaf
vertex of height `(T.diam + 1) / 2` such that every vertex cover meets `p.support` in at least
`(T.diam + 1) / 2` vertices. -/
theorem IsTree.exists_root_treeHeight_eq_diam_midpoint [Finite V] [DecidableEq V] (hT : T.IsTree)
    (hdiam : 3 ≤ T.diam) :
    ∃ (a b z : V) (p : T.Walk a b),
      p.IsPath ∧
      p.length = T.diam ∧
      z = p.getVert (T.diam / 2) ∧
      (T.neighborSet z).ncard ≠ 1 ∧
      hT.treeHeight z = (T.diam + 1) / 2 ∧
      ∀ U : Finset V, T.IsVertexCover (U : Set V) →
        (T.diam + 1) / 2 ≤ #{v ∈ U | v ∈ p.support} := by
  obtain ⟨a, b, z, p, hp, hplen, hz, hdeg, hht, hcov⟩ :=
    hT.exists_root_treeHeight_eq_diam_midpoint_ncard hdiam
  refine ⟨a, b, z, p, hp, hplen, hz, hdeg, hht, fun U hU ↦ ?_⟩
  have hle := hcov U hU
  have hcoe : ((U.filter (· ∈ p.support) : Finset V) : Set V) =
      (U : Set V) ∩ {v : V | v ∈ p.support} := by
    ext v
    simp
  rwa [← hcoe, Set.ncard_coe_finset] at hle

end DiamMidpoint

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

private lemma natAbs_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hstep := pathGraph_adj.mp hadj
    rw [Walk.length_cons]
    omega

private lemma exists_walk_length_eq_sub_pathGraph {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val → ∃ w : (pathGraph n).Walk u v, w.length = d := by
  intro d
  induction d with
  | zero =>
    intro u v huv
    have heq : u = v := Fin.ext (by omega)
    subst heq
    exact ⟨Walk.nil, rfl⟩
  | succ d ih =>
    intro u v huv
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj u u' := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨w', hw'⟩ := ih u' v (by dsimp [u']; omega)
    exact ⟨Walk.cons hadj w', by simp [hw']⟩

private lemma dist_pathGraph_eq {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  refine le_antisymm ?_ ?_
  · rcases le_total u.val v.val with hle | hle
    · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (v.val - u.val) u v (by omega)
      have hle' := dist_le w
      rw [hw] at hle'
      omega
    · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (u.val - v.val) v u (by omega)
      have hle' := dist_le w
      rw [hw, dist_comm] at hle'
      omega
  · by_cases hconn : (pathGraph n).Reachable u v
    · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
      rw [← hw]
      exact natAbs_le_walk_length_pathGraph w
    · have : n ≠ 0 := Fin.pos u |>.ne'
      exact (hconn ((connected_pathGraph.mpr this) u v)).elim

private lemma diam_pathGraph_eq {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).diam = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htree : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hed : (pathGraph n).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp htree.connected
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := (pathGraph n).exists_dist_eq_diam
    rw [← huv, dist_pathGraph_eq]
    omega
  · have hle := dist_le_diam hed (u := (⟨0, hn⟩ : Fin n)) (v := (⟨n - 1, by omega⟩ : Fin n))
    simp only [dist_pathGraph_eq] at hle
    omega

private lemma pathGraph_neighborSet_ncard_eq_two {n : ℕ} (k : Fin n) (hk0 : 0 < k.val)
    (hk1 : k.val + 1 < n) : ((pathGraph n).neighborSet k).ncard = 2 := by
  let a : Fin n := ⟨k.val - 1, by omega⟩
  let b : Fin n := ⟨k.val + 1, hk1⟩
  have hset : (pathGraph n).neighborSet k = {a, b} := by
    ext v
    simp only [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.ext_iff]
    dsimp [a, b]
    omega
  rw [hset, Set.ncard_pair (by simp [Fin.ext_iff, a, b])]

private lemma isChild_pathGraph_iff {n : ℕ} (hn : n ≠ 0) (o v c : Fin n) :
    (isTree_pathGraph.mpr hn).IsChild o v c ↔
      (v.val + 1 = c.val ∨ c.val + 1 = v.val) ∧
        Int.natAbs ((o.val : ℤ) - (c.val : ℤ)) =
          Int.natAbs ((o.val : ℤ) - (v.val : ℤ)) + 1 := by
  rw [(isTree_pathGraph.mpr hn).isChild_iff_adj_and_dist_eq, pathGraph_adj,
    dist_pathGraph_eq, dist_pathGraph_eq]

/-- Concrete positive rooted height witness: on the nontrivial tree `pathGraph 3`, rooting at
the middle vertex `1` gives `treeHeight 1 = 1 > 0`. -/
theorem pathGraph_three_treeHeight_one :
    (isTree_pathGraph_add_one 2).treeHeight (1 : Fin 3) = 1 := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  refine le_antisymm ?_ ?_
  · refine htree.treeHeightAt_le_of_forall_dist_le fun v _ ↦ ?_
    rw [dist_pathGraph_eq]; fin_cases v <;> decide
  · have h := htree.dist_le_treeHeight (1 : Fin 3) 0
    rw [dist_pathGraph_eq] at h
    exact h

/-- Concrete non-leaf minimum vertex cover witness on `pathGraph 3`: `{1}` is a minimum vertex
cover containing no leaves and satisfying the recursive child characterization at root `1`. -/
theorem pathGraph_three_nonLeaf_minVertexCover :
    let htree := isTree_pathGraph_add_one 2
    let U : Finset (Fin 3) := {1}
    (pathGraph 3).IsVertexCover (U : Set (Fin 3)) ∧
    (U.card : ℕ∞) = (pathGraph 3).vertexCoverNum ∧
    (∀ u ∈ U, ((pathGraph 3).neighborSet u).ncard ≠ 1) ∧
    ∀ v : Fin 3, v ∈ U ↔ ∃ c : Fin 3, htree.IsChild 1 v c ∧ c ∉ U := by
  intro htree U
  have hcov : (pathGraph 3).IsVertexCover (U : Set (Fin 3)) := by
    intro a b hab; rw [pathGraph_adj] at hab; fin_cases a <;> fin_cases b <;> simp_all [U]
  have hcard : (U.card : ℕ∞) = (pathGraph 3).vertexCoverNum := by
    refine le_antisymm ?_ (by simpa [Set.encard_coe_eq_coe_finsetCard] using hcov.vertexCoverNum_le)
    obtain ⟨S, hScard, hScov⟩ := (pathGraph 3).vertexCoverNum_exists
    obtain ⟨x, hx⟩ : ∃ x : Fin 3, x ∈ S := by
      rcases hScov (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1) with h0 | h1
      exacts [⟨0, h0⟩, ⟨1, h1⟩]
    rw [← hScard]
    calc ((U.card : ℕ) : ℕ∞) = ({x} : Set (Fin 3)).encard := by simp [U]
      _ ≤ S.encard := Set.encard_le_encard (Set.singleton_subset_iff.mpr hx)
  have hdeg1 := pathGraph_neighborSet_ncard_eq_two (1 : Fin 3) (by decide) (by decide)
  refine ⟨hcov, hcard, fun u hu ↦ by rw [Finset.mem_singleton.mp hu, hdeg1]; omega, fun v ↦ ?_⟩
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hv]
    exact ⟨0, (isChild_pathGraph_iff (by decide) 1 1 0).mpr (by decide), by decide⟩
  · rintro ⟨c, hvc, -⟩
    have hvc' := (isChild_pathGraph_iff (by decide) 1 v c).mp hvc
    fin_cases v <;> fin_cases c <;> simp_all [U]

/-- Concrete witness of `IsTree.vertexCoverNum_le_card_div_two` on `pathGraph 3`:
`(pathGraph 3).vertexCoverNum = 1 = Fintype.card (Fin 3) / 2`. -/
theorem pathGraph_three_vertexCoverNum_eq_one :
    (pathGraph 3).vertexCoverNum = 1 ∧
      (pathGraph 3).vertexCoverNum ≤ (Fintype.card (Fin 3) / 2 : ℕ) := by
  have h1 : (pathGraph 3).vertexCoverNum = 1 := by
    simpa using pathGraph_three_nonLeaf_minVertexCover.2.1.symm
  exact ⟨h1, by rw [h1]; decide⟩

/-- Concrete diameter-midpoint and tight vertex-cover witness on `pathGraph 4`: `diam = 3 ≥ 3`,
midpoint `1` is non-leaf with `treeHeight 1 = 2 = (diam + 1) / 2`, and `{1, 2}` is a non-leaf
minimum vertex cover realizing `vertexCoverNum = 2 = Fintype.card (Fin 4) / 2`. -/
theorem pathGraph_four_diam_midpoint_witness :
    let htree := isTree_pathGraph_add_one 3
    let U : Finset (Fin 4) := {1, 2}
    (pathGraph 4).diam = 3 ∧
    ((pathGraph 4).neighborSet 1).ncard ≠ 1 ∧
    htree.treeHeight 1 = ((pathGraph 4).diam + 1) / 2 ∧
    (pathGraph 4).IsVertexCover (U : Set (Fin 4)) ∧
    (U.card : ℕ∞) = (pathGraph 4).vertexCoverNum ∧
    (pathGraph 4).vertexCoverNum ≤ (Fintype.card (Fin 4) / 2 : ℕ) ∧
    (∀ u ∈ U, ((pathGraph 4).neighborSet u).ncard ≠ 1) ∧
    (∀ v : Fin 4, v ∈ U ↔ ∃ c : Fin 4, htree.IsChild 1 v c ∧ c ∉ U) ∧
    2 ≤ #{v ∈ U | v ∈ (htree.uniquePath 0 3).support} := by
  intro htree U
  have hdiam : (pathGraph 4).diam = 3 := diam_pathGraph_eq (by decide)
  have hht : htree.treeHeight 1 = 2 := by
    refine le_antisymm ?_
      (by have h := htree.dist_le_treeHeight (1 : Fin 4) 3; rw [dist_pathGraph_eq] at h; exact h)
    refine htree.treeHeightAt_le_of_forall_dist_le fun v _ ↦ ?_
    rw [dist_pathGraph_eq]; fin_cases v <;> decide
  have hdeg1 := pathGraph_neighborSet_ncard_eq_two (1 : Fin 4) (by decide) (by decide)
  have hdeg2 := pathGraph_neighborSet_ncard_eq_two (2 : Fin 4) (by decide) (by decide)
  have hcov : (pathGraph 4).IsVertexCover (U : Set (Fin 4)) := by
    intro a b hab; rw [pathGraph_adj] at hab; fin_cases a <;> fin_cases b <;> simp_all [U]
  have hcard : (U.card : ℕ∞) = (pathGraph 4).vertexCoverNum := by
    refine le_antisymm ?_ (by simpa [Set.encard_coe_eq_coe_finsetCard] using hcov.vertexCoverNum_le)
    obtain ⟨S, hScard, hScov⟩ := (pathGraph 4).vertexCoverNum_exists
    have h01 : (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S := hScov (by simp [pathGraph_adj])
    have h23 : (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S := hScov (by simp [pathGraph_adj])
    have hpair : 2 ≤ S.encard := by
      rcases h01 with h0 | h1 <;> rcases h23 with h2 | h3
      · exact Order.add_one_le_of_lt (Set.one_lt_encard_iff.mpr ⟨0, 2, h0, h2, by decide⟩)
      · exact Order.add_one_le_of_lt (Set.one_lt_encard_iff.mpr ⟨0, 3, h0, h3, by decide⟩)
      · exact Order.add_one_le_of_lt (Set.one_lt_encard_iff.mpr ⟨1, 2, h1, h2, by decide⟩)
      · exact Order.add_one_le_of_lt (Set.one_lt_encard_iff.mpr ⟨1, 3, h1, h3, by decide⟩)
    rw [hScard] at hpair
    simpa [U] using hpair
  have hsub : U ⊆ U.filter (· ∈ (htree.uniquePath 0 3).support) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hv, ?_⟩
    rw [← htree.isAncestor_def, htree.isAncestor_iff_dist_add_dist_eq]
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · simp [dist_pathGraph_eq]
    · rw [Finset.mem_singleton.mp hv2]; simp [dist_pathGraph_eq]
  refine ⟨hdiam, by rw [hdeg1]; decide, by rw [hht, hdiam], hcov, hcard,
    htree.vertexCoverNum_le_card_div_two, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu2
    · rw [hdeg1]; decide
    · rw [Finset.mem_singleton.mp hu2, hdeg2]; decide
  · intro v
    constructor
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact ⟨0, (isChild_pathGraph_iff (by decide) 1 1 0).mpr (by decide), by decide⟩
      · rw [Finset.mem_singleton.mp hv2]
        exact ⟨3, (isChild_pathGraph_iff (by decide) 1 2 3).mpr (by decide), by decide⟩
    · rintro ⟨c, hvc, -⟩
      have hvc' := (isChild_pathGraph_iff (by decide) 1 v c).mp hvc
      fin_cases v <;> fin_cases c <;> simp_all [U]
  · calc 2 = U.card := by decide
      _ ≤ #{v ∈ U | v ∈ (htree.uniquePath 0 3).support} := Finset.card_le_card hsub

/-- Sharpness witness for `hz : (T.neighborSet z).ncard ≠ 1` in
`IsTree.exists_minVertexCover_no_leaves`: on the nontrivial tree `pathGraph 2` rooted at leaf `0`
(`((pathGraph 2).neighborSet 0).ncard = 1`), no set `U` is simultaneously leaf-free and
characterized by having a child outside `U`. -/
theorem not_exists_nonLeaf_child_cover_pathGraph_two_zero :
    let htree := isTree_pathGraph_add_one 1
    ((pathGraph 2).neighborSet (0 : Fin 2)).ncard = 1 ∧
    ¬ ∃ U : Finset (Fin 2),
      (∀ u ∈ U, ((pathGraph 2).neighborSet u).ncard ≠ 1) ∧
      ∀ v : Fin 2, v ∈ U ↔ ∃ c : Fin 2, htree.IsChild 0 v c ∧ c ∉ U := by
  intro htree
  have hdeg : ∀ v : Fin 2, ((pathGraph 2).neighborSet v).ncard = 1 := by
    intro v
    have hset : (pathGraph 2).neighborSet v = ({1 - v} : Set (Fin 2)) := by
      ext w; simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff]
      fin_cases v <;> fin_cases w <;> decide
    rw [hset, Set.ncard_singleton]
  refine ⟨hdeg 0, ?_⟩
  rintro ⟨U, hno_leaf, hiff⟩
  have hchild01 : htree.IsChild 0 0 1 :=
    (isChild_pathGraph_iff (by decide) 0 0 1).mpr (by decide)
  exact hno_leaf 0 ((hiff 0).mpr ⟨1, hchild01, fun h ↦ hno_leaf 1 h (hdeg 1)⟩) (hdeg 0)

end Witnesses

end SimpleGraph
