module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Unrooted Binary Trees, Topological Kraft Identities, and Pauplin's Tree-Length Formula

This module develops unrooted binary (trivalent internal) trees on `SimpleGraph V`, their
topological dyadic Kraft identities on rooted sectors and leaf pairs, and Pauplin's balanced
minimum evolution (BME) tree-length formula:

1. **Unrooted binary trees and degree-leaf counting**: trees in which every vertex has
   open-neighborhood cardinality `1` or `3`, satisfying `|V| + 2 = 2 * |G.leafFinset|`,
   `|E| + 3 = 2 * |G.leafFinset|`, and `2 ≤ |G.leafFinset|` on finite vertex types.
2. **Binary-sector and leaf-pair Kraft identities**: dyadic leaf weights `2 ^ (-dist u l)` sum to
   `1` on any binary rooted sector, `1 / 2` from any fixed leaf to all other leaves of a finite
   unrooted binary tree, and `|G.leafFinset| / 2` over all ordered distinct leaf pairs
   (Parker and Ram 1999; Pauplin 2000).
3. **Balanced minimum evolution estimator and Pauplin's formula**: `G.bmeTreeLength D` is linear
   in `D`, transforms under affine shifts `a + b * D i j` on unrooted binary trees, and recovers
   `∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e` on geodesic path weights (Pauplin 2000).
4. **Benchmarks**: positive witnesses on `pathGraph 2` and `doubleStar 2 2`, and a negative
   sharpness benchmark on `starGraph (none : Option (Fin 4))` with single-leaf Kraft sum `3 / 4`.

All declarations in this module hold under standard Lean axioms.

## Main declarations

- `SimpleGraph.IsUnrootedBinaryTree`, `SimpleGraph.isUnrootedBinaryTree_iff_degree`,
  `SimpleGraph.Iso.isUnrootedBinaryTree_iff`,
  `SimpleGraph.IsUnrootedBinaryTree.card_verts_add_two_eq_two_mul_card_leafFinset`,
  `SimpleGraph.IsUnrootedBinaryTree.card_edgeFinset_add_three_eq_two_mul_card_leafFinset`,
  `SimpleGraph.IsUnrootedBinaryTree.two_le_card_leafFinset`
- `SimpleGraph.IsTree.sum_two_zpow_neg_dist_sector_leaves`,
  `SimpleGraph.IsUnrootedBinaryTree.sum_two_zpow_neg_dist_sector_of_adj`,
  `SimpleGraph.IsUnrootedBinaryTree.sum_two_zpow_neg_dist_erase_eq_half`,
  `SimpleGraph.IsUnrootedBinaryTree.sum_two_zpow_neg_dist_offDiag_eq_half_card`
- `SimpleGraph.bmeTreeLength`, `SimpleGraph.bmeTreeLength_const_of_isUnrootedBinaryTree`,
  `SimpleGraph.bmeTreeLength_affine_of_isUnrootedBinaryTree`,
  `SimpleGraph.IsTree.mem_uniquePath_edges_iff`,
  `SimpleGraph.IsUnrootedBinaryTree.bmeTreeLength_uniquePath_weight`
- `SimpleGraph.isUnrootedBinaryTree_pathGraph_two`,
  `SimpleGraph.isUnrootedBinaryTree_doubleStar_two_two`,
  `SimpleGraph.card_leafFinset_doubleStar_two_two`,
  `SimpleGraph.not_isUnrootedBinaryTree_starGraph_fin_four`,
  `SimpleGraph.sum_two_zpow_neg_dist_erase_starGraph_fin_four`

## References

* Matthew J. Penn, Neil Scheidwasser, Mark P. Khurana, Christl A. Donnelly, David A. Duchêne, et
  al., *Generalised Bayesian distance-based phylogenetics for the genomics era*,
  arXiv:2502.04067 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Unrooted Binary Trees and Vertex-Edge-Leaf Counting -/

section UnrootedBinaryTree

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An **unrooted binary tree** (or trivalent tree) is a tree in which every vertex has
open-neighborhood cardinality `1` (a leaf) or `3` (an internal branch vertex). -/
def IsUnrootedBinaryTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∀ v : V, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3

theorem isUnrootedBinaryTree_def (G : SimpleGraph V) :
    G.IsUnrootedBinaryTree =
      (G.IsTree ∧ ∀ v : V, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3) := by
  unfold IsUnrootedBinaryTree; rfl

@[simp, grind =]
theorem isUnrootedBinaryTree_iff :
    G.IsUnrootedBinaryTree ↔
      G.IsTree ∧ ∀ v : V, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3 := by
  unfold IsUnrootedBinaryTree; rfl

/-- Every unrooted binary tree is a tree. -/
theorem IsUnrootedBinaryTree.isTree (hG : G.IsUnrootedBinaryTree) : G.IsTree := hG.1

/-- Every vertex of an unrooted binary tree has `1` or `3` neighbors. -/
theorem IsUnrootedBinaryTree.ncard_neighborSet_eq (hG : G.IsUnrootedBinaryTree) (v : V) :
    (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3 := hG.2 v

/-- Every vertex of an unrooted binary tree is either a leaf or has `3` neighbors. -/
theorem IsUnrootedBinaryTree.isLeaf_or_ncard_neighborSet_eq_three
    (hG : G.IsUnrootedBinaryTree) (v : V) :
    G.IsLeaf v ∨ (G.neighborSet v).ncard = 3 := by
  rw [isLeaf_iff_ncard_neighborSet_eq_one]; exact hG.ncard_neighborSet_eq v

/-- Every non-leaf vertex of an unrooted binary tree has `3` neighbors. -/
theorem IsUnrootedBinaryTree.ncard_neighborSet_eq_three_of_not_isLeaf
    (hG : G.IsUnrootedBinaryTree) {v : V} (hv : ¬ G.IsLeaf v) :
    (G.neighborSet v).ncard = 3 :=
  (hG.isLeaf_or_ncard_neighborSet_eq_three v).resolve_left hv

/-- The vertex type of any unrooted binary tree is nontrivial. -/
theorem IsUnrootedBinaryTree.nontrivial (hG : G.IsUnrootedBinaryTree) : Nontrivial V := by
  obtain ⟨v⟩ := hG.isTree.connected.nonempty
  have hne : (G.neighborSet v).Nonempty := by
    rcases hG.ncard_neighborSet_eq v with h1 | h3 <;>
      exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨w, hvw⟩ := hne
  exact ⟨⟨v, w, G.ne_of_adj hvw⟩⟩

/-- Any finite unrooted binary tree has at least `2` vertices. -/
theorem IsUnrootedBinaryTree.two_le_card [Fintype V] (hG : G.IsUnrootedBinaryTree) :
    2 ≤ Fintype.card V := by
  have := hG.nontrivial; exact Fintype.one_lt_card

/-- On a finite graph with decidable adjacency, `G.IsUnrootedBinaryTree` holds iff `G` is a tree
and every vertex has degree `1` or `3`. -/
theorem isUnrootedBinaryTree_iff_degree [Fintype V] [DecidableRel G.Adj] :
    G.IsUnrootedBinaryTree ↔ G.IsTree ∧ ∀ v : V, G.degree v = 1 ∨ G.degree v = 3 := by
  simp [isUnrootedBinaryTree_iff, ncard_neighborSet]

private lemma iso_ncard_neighborSet (e : G ≃g H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := Set.ext fun w ↦
    ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_adj_iff.mpr hu,
     fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma iso_isTree_of_iso (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  have : Nonempty W := ⟨e hG.connected.nonempty.some⟩
  refine ⟨Connected.mk fun x y ↦ ?_, hG.isAcyclic.comap e.symm.toHom e.symm.injective⟩
  obtain ⟨p⟩ := hG.connected.preconnected (e.symm x) (e.symm y)
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

/-- Graph isomorphisms preserve unrooted binary trees. -/
theorem Iso.isUnrootedBinaryTree_iff (e : G ≃g H) :
    G.IsUnrootedBinaryTree ↔ H.IsUnrootedBinaryTree := by
  refine ⟨fun ⟨ht, hdeg⟩ ↦ ⟨iso_isTree_of_iso e ht, fun w ↦ ?_⟩,
    fun ⟨ht, hdeg⟩ ↦ ⟨iso_isTree_of_iso e.symm ht, fun v ↦ ?_⟩⟩
  · have h := hdeg (e.symm w)
    rwa [iso_ncard_neighborSet e (e.symm w), e.apply_symm_apply] at h
  · rw [iso_ncard_neighborSet e v]; exact hdeg (e v)

/-- In any finite unrooted binary tree, `|V| + 2 = 2 * |G.leafFinset|`. -/
theorem IsUnrootedBinaryTree.card_verts_add_two_eq_two_mul_card_leafFinset [Fintype V]
    (hG : G.IsUnrootedBinaryTree) :
    Fintype.card V + 2 = 2 * G.leafFinset.card := by
  classical
  have hleaf_deg : ∀ v ∈ G.leafFinset, G.degree v = 1 := fun v hv ↦
    isLeaf_iff_degree_eq_one.mp (mem_leafFinset.mp hv)
  have hint_deg : ∀ v ∈ Finset.univ \ G.leafFinset, G.degree v = 3 := fun v hv ↦ by
    have hnl : ¬ G.IsLeaf v := by simpa [mem_leafFinset] using (Finset.mem_sdiff.mp hv).2
    rw [← ncard_neighborSet]; exact hG.ncard_neighborSet_eq_three_of_not_isLeaf hnl
  have hsum_split :
      ∑ v ∈ Finset.univ \ G.leafFinset, G.degree v + ∑ v ∈ G.leafFinset, G.degree v =
        ∑ v : V, G.degree v := Finset.sum_sdiff (Finset.subset_univ G.leafFinset)
  rw [Finset.sum_congr rfl hint_deg, Finset.sum_congr rfl hleaf_deg, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ G.leafFinset), Finset.card_univ,
    G.sum_degrees_eq_twice_card_edges] at hsum_split
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := hG.isTree.card_edgeFinset
  have hle : G.leafFinset.card ≤ Fintype.card V := Finset.card_le_univ G.leafFinset
  omega

/-- In any finite unrooted binary tree, `|E| + 3 = 2 * |G.leafFinset|`. -/
theorem IsUnrootedBinaryTree.card_edgeFinset_add_three_eq_two_mul_card_leafFinset [Fintype V]
    [Fintype G.edgeSet] (hG : G.IsUnrootedBinaryTree) :
    G.edgeFinset.card + 3 = 2 * G.leafFinset.card := by
  have hverts := hG.card_verts_add_two_eq_two_mul_card_leafFinset
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := hG.isTree.card_edgeFinset
  omega

/-- Every finite unrooted binary tree has at least `2` leaves. -/
theorem IsUnrootedBinaryTree.two_le_card_leafFinset [Fintype V] (hG : G.IsUnrootedBinaryTree) :
    2 ≤ G.leafFinset.card := by
  have := hG.card_verts_add_two_eq_two_mul_card_leafFinset
  have := hG.two_le_card
  omega

end UnrootedBinaryTree

/-! ### 2. Binary-Sector and Unrooted-Binary Kraft Identities -/

section KraftIdentities

variable {V : Type*} {G : SimpleGraph V}

private lemma dist_eq_dist_add_one_of_isChild_of_mem_sector (hG : G.IsTree) {o u c l : V}
    (hc : hG.IsChild o u c) (hl : l ∈ hG.sector o c) :
    G.dist u l = G.dist c l + 1 := by
  have h1 : G.dist o c = G.dist o u + 1 := (hG.isChild_iff_adj_and_dist_eq.mp hc).2
  have h2 : G.dist o c + G.dist c l = G.dist o l := hG.isAncestor_iff_dist_add_dist_eq.mp hl
  have h3 : G.dist o u + G.dist u l = G.dist o l :=
    hG.isAncestor_iff_dist_add_dist_eq.mp (hG.isAncestor_trans hc.isAncestor hl)
  omega

private lemma neighborSet_eq_insert_treeParent_children (hG : G.IsTree) {o w : V} (hw : w ≠ o) :
    G.neighborSet w = insert (hG.treeParent o w) (hG.children o w) ∧
      hG.treeParent o w ∉ hG.children o w := by
  have hp : hG.IsChild o (hG.treeParent o w) w := hG.isChild_treeParent hw
  refine ⟨Set.ext fun z ↦ ?_, fun hmem ↦
    hp.ne (hG.isAncestor_antisymm hp.isAncestor ((hG.mem_children_iff).mp hmem).isAncestor)⟩
  simp only [mem_neighborSet, Set.mem_insert_iff, hG.mem_children_iff]
  rw [hG.adj_iff_isChild_or_isChild]
  exact ⟨fun h ↦ h.elim Or.inr fun hzw ↦ Or.inl (hzw.unique_parent hp),
    fun h ↦ h.elim (fun hzp ↦ Or.inr (hzp ▸ hp)) Or.inl⟩

/-- **Binary rooted sector Kraft identity**: in a finite tree `G`, if every vertex `w` in the
rooted sector `hG.sector o u` is either a leaf with no children or a non-leaf with `2` children,
then the dyadic leaf weights `2 ^ (-dist u l)` over leaves `l` in `hG.sector o u` sum to `1`. -/
theorem IsTree.sum_two_zpow_neg_dist_sector_leaves [Fintype V] (hG : G.IsTree) (o u : V)
    [DecidablePred (· ∈ hG.sector o u)]
    (hbin : ∀ w ∈ hG.sector o u,
      (G.IsLeaf w ∧ hG.children o w = ∅) ∨ (¬ G.IsLeaf w ∧ (hG.children o w).ncard = 2)) :
    ∑ l ∈ G.leafFinset.filter (· ∈ hG.sector o u), (2 : ℝ) ^ (-(G.dist u l : ℤ)) = 1 := by
  classical
  have hflt :
      @Finset.filter V (· ∈ hG.sector o u) ‹_› G.leafFinset =
        @Finset.filter V (· ∈ hG.sector o u) (Classical.decPred _) G.leafFinset := by ext x; simp
  rw [hflt]
  suffices ∀ (k : ℕ) (u : V),
      (Finset.univ.filter (· ∈ hG.sector o u)).card = k →
      (∀ w ∈ hG.sector o u,
        (G.IsLeaf w ∧ hG.children o w = ∅) ∨ (¬ G.IsLeaf w ∧ (hG.children o w).ncard = 2)) →
      ∑ l ∈ G.leafFinset.filter (· ∈ hG.sector o u), (2 : ℝ) ^ (-(G.dist u l : ℤ)) = 1 from
    this _ u rfl hbin
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hk hbin_u
    rcases hbin_u u (hG.self_mem_sector o u) with ⟨hleaf, hemp⟩ | ⟨hnleaf, htwo⟩
    · have hsec : hG.sector o u = {u} := by
        simpa [hemp] using hG.sector_eq_insert_biUnion_children o u
      have hfilt : G.leafFinset.filter (· ∈ hG.sector o u) = {u} := by
        ext x
        simp only [Finset.mem_filter, mem_leafFinset, hsec, Set.mem_singleton_iff,
          Finset.mem_singleton, and_iff_right_iff_imp]
        rintro rfl; exact hleaf
      rw [hfilt, Finset.sum_singleton, dist_self]; norm_num
    · obtain ⟨c₁, c₂, hc_ne, hchildren⟩ := Set.ncard_eq_two.mp htwo
      have hc₁ : hG.IsChild o u c₁ :=
        (hG.mem_children_iff).mp (by rw [hchildren]; exact Set.mem_insert c₁ {c₂})
      have hc₂ : hG.IsChild o u c₂ :=
        (hG.mem_children_iff).mp (by rw [hchildren]; exact Set.mem_insert_of_mem c₁ rfl)
      have hchild_step : ∀ {c : V} (hc : hG.IsChild o u c),
          ∑ l ∈ G.leafFinset.filter (· ∈ hG.sector o c),
            (2 : ℝ) ^ (-(G.dist u l : ℤ)) = 1 / 2 := by
        intro c hc
        have hsub : hG.sector o c ⊆ hG.sector o u := fun w hw ↦
          hG.isAncestor_trans hc.isAncestor hw
        have hlt : (Finset.univ.filter (· ∈ hG.sector o c)).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hall ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hsub hw
          · exact hG.notMem_sector_of_isChild hc (by simpa using hall (by simp))
        have ihc := ih _ hlt c rfl (fun w hw ↦ hbin_u w (hsub hw))
        have hfactor :
            ∑ l ∈ G.leafFinset.filter (· ∈ hG.sector o c), (2 : ℝ) ^ (-(G.dist u l : ℤ)) =
              (1 / 2 : ℝ) *
                ∑ l ∈ G.leafFinset.filter (· ∈ hG.sector o c), (2 : ℝ) ^ (-(G.dist c l : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hdist :=
            dist_eq_dist_add_one_of_isChild_of_mem_sector hG hc (Finset.mem_filter.mp hl).2
          rw [hdist, Nat.cast_add, Nat.cast_one,
            show -((G.dist c l : ℤ) + 1) = -1 + -(G.dist c l : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        rw [hfactor, ihc, mul_one]
      have hsec : hG.sector o u = insert u (hG.sector o c₁ ∪ hG.sector o c₂) := by
        have h := hG.sector_eq_insert_biUnion_children o u
        rwa [hchildren, Set.biUnion_insert, Set.biUnion_singleton] at h
      have hfilt_union :
          G.leafFinset.filter (· ∈ hG.sector o u) =
            G.leafFinset.filter (· ∈ hG.sector o c₁) ∪
              G.leafFinset.filter (· ∈ hG.sector o c₂) := Finset.ext fun l ↦ by
        simp only [Finset.mem_filter, Finset.mem_union, mem_leafFinset]
        refine ⟨fun ⟨hl, hlu⟩ ↦ ?_, fun h ↦ h.elim
          (fun ⟨hl, hl₁⟩ ↦ ⟨hl, hG.isAncestor_trans hc₁.isAncestor hl₁⟩)
          (fun ⟨hl, hl₂⟩ ↦ ⟨hl, hG.isAncestor_trans hc₂.isAncestor hl₂⟩)⟩
        rw [hsec] at hlu
        rcases Set.mem_insert_iff.mp hlu with rfl | (hl₁ | hl₂)
        · exact absurd hl hnleaf
        · exact Or.inl ⟨hl, hl₁⟩
        · exact Or.inr ⟨hl, hl₂⟩
      have hdisj : Disjoint (G.leafFinset.filter (· ∈ hG.sector o c₁))
          (G.leafFinset.filter (· ∈ hG.sector o c₂)) :=
        Finset.disjoint_left.mpr fun _ hl₁ hl₂ ↦
          Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc₁ hc₂ hc_ne)
            (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2
      rw [hfilt_union, Finset.sum_union hdisj, hchild_step hc₁, hchild_step hc₂]; norm_num

/-- Along any directed edge `o ~ u` of a finite unrooted binary tree, the dyadic leaf weights
`2 ^ (-dist u l)` over leaves `l` in the rooted sector `hG.isTree.sector o u` sum to `1`. -/
theorem IsUnrootedBinaryTree.sum_two_zpow_neg_dist_sector_of_adj [Fintype V]
    (hG : G.IsUnrootedBinaryTree) {o u : V} (hou : G.Adj o u)
    [DecidablePred (· ∈ hG.isTree.sector o u)] :
    ∑ l ∈ G.leafFinset.filter (· ∈ hG.isTree.sector o u), (2 : ℝ) ^ (-(G.dist u l : ℤ)) = 1 := by
  refine hG.isTree.sum_two_zpow_neg_dist_sector_leaves o u fun w hw ↦ ?_
  have hw_ne_o : w ≠ o := fun hwo ↦
    hG.isTree.notMem_sector_of_isChild ⟨hou, hG.isTree.isAncestor_root o u⟩ (hwo ▸ hw)
  obtain ⟨hins, hnotmem⟩ := neighborSet_eq_insert_treeParent_children hG.isTree hw_ne_o
  have hfin_ch : (hG.isTree.children o w).Finite := Set.toFinite _
  have hncard : (G.neighborSet w).ncard = (hG.isTree.children o w).ncard + 1 := by
    rw [hins, Set.ncard_insert_of_notMem hnotmem hfin_ch]
  by_cases hlw : G.IsLeaf w
  · have hw1 : (G.neighborSet w).ncard = 1 := isLeaf_iff_ncard_neighborSet_eq_one.mp hlw
    exact Or.inl ⟨hlw, (Set.ncard_eq_zero hfin_ch).mp (by omega)⟩
  · have hw3 : (G.neighborSet w).ncard = 3 := hG.ncard_neighborSet_eq_three_of_not_isLeaf hlw
    exact Or.inr ⟨hlw, by omega⟩

/-- **Single-leaf Kraft identity** on a finite unrooted binary tree: for any leaf `i`,
`∑ j ∈ G.leafFinset.erase i, 2 ^ (-dist i j) = 1 / 2`. -/
theorem IsUnrootedBinaryTree.sum_two_zpow_neg_dist_erase_eq_half [Fintype V] [DecidableEq V]
    (hG : G.IsUnrootedBinaryTree) {i : V} (hi : i ∈ G.leafFinset) :
    ∑ j ∈ G.leafFinset.erase i, (2 : ℝ) ^ (-(G.dist i j : ℤ)) = 1 / 2 := by
  classical
  obtain ⟨u, hni⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp (mem_leafFinset.mp hi)
  have hiu : G.Adj i u := show u ∈ G.neighborSet i by rw [hni]; exact Set.mem_singleton u
  have hsec_compl : hG.isTree.sector i u = ({i}ᶜ : Set V) := by
    have hbu := hG.isTree.biUnion_bridgeReachSet_neighborSet i
    rwa [hni, Set.biUnion_singleton, hG.isTree.bridgeReachSet_eq_sector hiu] at hbu
  have herase :
      @Finset.erase V ‹DecidableEq V› G.leafFinset i =
        G.leafFinset.filter (· ∈ hG.isTree.sector i u) := by ext j; simp [hsec_compl, and_comm]
  rw [herase]
  have hsum :
      ∑ j ∈ G.leafFinset.filter (· ∈ hG.isTree.sector i u), (2 : ℝ) ^ (-(G.dist i j : ℤ)) =
        (1 / 2 : ℝ) *
          ∑ j ∈ G.leafFinset.filter (· ∈ hG.isTree.sector i u),
            (2 : ℝ) ^ (-(G.dist u j : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 := hG.isTree.isAncestor_iff_dist_add_dist_eq.mp (Finset.mem_filter.mp hj).2
    have h2 : G.dist i u = 1 := dist_eq_one_iff_adj.mpr hiu
    have hdist : G.dist i j = G.dist u j + 1 := by omega
    rw [hdist, Nat.cast_add, Nat.cast_one,
      show -((G.dist u j : ℤ) + 1) = -1 + -(G.dist u j : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [hsum, hG.sum_two_zpow_neg_dist_sector_of_adj hiu, mul_one]

/-- **Ordered-pair Kraft identity** on a finite unrooted binary tree:
`∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, 2 ^ (-dist i j) = |G.leafFinset| / 2`. -/
theorem IsUnrootedBinaryTree.sum_two_zpow_neg_dist_offDiag_eq_half_card [Fintype V]
    [DecidableEq V] (hG : G.IsUnrootedBinaryTree) :
    ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, (2 : ℝ) ^ (-(G.dist i j : ℤ)) =
      (G.leafFinset.card : ℝ) / 2 := by
  rw [Finset.sum_congr rfl fun _ hi ↦ hG.sum_two_zpow_neg_dist_erase_eq_half hi,
    Finset.sum_const, nsmul_eq_mul]
  ring

end KraftIdentities

/-! ### 3. Balanced Minimum Evolution Estimator and Pauplin's Tree-Length Formula -/

section PauplinFormula

variable {V : Type*}

/-- **Balanced minimum evolution (BME) tree-length estimator** (Pauplin 2000): for a finite graph
`G` and pairwise dissimilarity function `D : V → V → ℝ`, the dyadically weighted off-diagonal leaf
sum `∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, 2 ^ (-dist i j) * D i j`. -/
noncomputable def bmeTreeLength [Fintype V] (G : SimpleGraph V) (D : V → V → ℝ) : ℝ := by
  classical
  exact ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, (2 : ℝ) ^ (-(G.dist i j : ℤ)) * D i j

theorem bmeTreeLength_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D : V → V → ℝ) :
    G.bmeTreeLength D =
      ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, (2 : ℝ) ^ (-(G.dist i j : ℤ)) * D i j := by
  unfold bmeTreeLength
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have herase :
      @Finset.erase V (Classical.decEq V) G.leafFinset i =
        @Finset.erase V ‹DecidableEq V› G.leafFinset i := by ext j; simp
  rw [herase]

/-- `bmeTreeLength` depends only on the values of `D` at distinct leaf pairs. -/
theorem bmeTreeLength_congr [Fintype V] {G : SimpleGraph V} {D₁ D₂ : V → V → ℝ}
    (h : ∀ i ∈ G.leafFinset, ∀ j ∈ G.leafFinset, i ≠ j → D₁ i j = D₂ i j) :
    G.bmeTreeLength D₁ = G.bmeTreeLength D₂ := by
  classical
  rw [bmeTreeLength_def, bmeTreeLength_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hji, hj_mem⟩ := Finset.mem_erase.mp hj
  rw [h i hi j hj_mem hji.symm]

@[simp, grind =]
theorem bmeTreeLength_zero [Fintype V] (G : SimpleGraph V) : G.bmeTreeLength 0 = 0 := by
  classical simp [bmeTreeLength_def]

/-- `bmeTreeLength` is additive in the dissimilarity matrix `D`. -/
theorem bmeTreeLength_add [Fintype V] (G : SimpleGraph V) (D₁ D₂ : V → V → ℝ) :
    G.bmeTreeLength (D₁ + D₂) = G.bmeTreeLength D₁ + G.bmeTreeLength D₂ := by
  classical simp only [bmeTreeLength_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `bmeTreeLength` is homogeneous under real scalar multiplication. -/
theorem bmeTreeLength_smul [Fintype V] (G : SimpleGraph V) (c : ℝ) (D : V → V → ℝ) :
    G.bmeTreeLength (c • D) = c * G.bmeTreeLength D := by
  classical
  rw [bmeTreeLength_def, bmeTreeLength_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- On a finite unrooted binary tree, `bmeTreeLength` on a constant kernel `a` equals
`(|G.leafFinset| / 2) * a`. -/
theorem bmeTreeLength_const_of_isUnrootedBinaryTree [Fintype V] {G : SimpleGraph V}
    (hG : G.IsUnrootedBinaryTree) (a : ℝ) :
    G.bmeTreeLength (fun _ _ ↦ a) = (G.leafFinset.card : ℝ) / 2 * a := by
  classical
  rw [bmeTreeLength_def]
  have hfactor :
      (∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, (2 : ℝ) ^ (-(G.dist i j : ℤ)) * a) =
        (∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, (2 : ℝ) ^ (-(G.dist i j : ℤ))) * a := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hfactor, hG.sum_two_zpow_neg_dist_offDiag_eq_half_card]

/-- On a finite unrooted binary tree, an affine shift `a + b * D i j` transforms `bmeTreeLength`
into `b * G.bmeTreeLength D + (|G.leafFinset| / 2) * a`. -/
theorem bmeTreeLength_affine_of_isUnrootedBinaryTree [Fintype V] {G : SimpleGraph V}
    (hG : G.IsUnrootedBinaryTree) (a b : ℝ) (D : V → V → ℝ) :
    G.bmeTreeLength (fun i j ↦ a + b * D i j) =
      b * G.bmeTreeLength D + (G.leafFinset.card : ℝ) / 2 * a := by
  change G.bmeTreeLength ((fun _ _ ↦ a) + b • D) = _
  rw [bmeTreeLength_add, bmeTreeLength_smul, bmeTreeLength_const_of_isUnrootedBinaryTree hG a,
    add_comm]

private lemma walk_weight_eq_sum_edges_map {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {x y : V} (p : G.Walk x y) :
    p.weight w = (p.edges.map (Sym2.lift ⟨w, hw⟩)).sum := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma path_weight_eq_sum_edgeFinset_ite {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq V] {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    p.weight w =
      ∑ e ∈ G.edgeFinset, if e ∈ p.edges then Sym2.lift ⟨w, hw⟩ e else 0 := by
  rw [walk_weight_eq_sum_edges_map hw p, ← List.sum_toFinset _ hp.isTrail.edges_nodup,
    ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun e ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, mem_edgeFinset, List.mem_toFinset]
  exact (and_iff_right_of_imp fun he ↦ p.edges_subset_edgeSet he).symm

/-- In a tree `G`, an edge `s(u, v)` (`G.Adj u v`) lies on the unique geodesic `hG.uniquePath i j`
if and only if `i` and `j` belong to opposite rooted sectors across `s(u, v)`. -/
theorem IsTree.mem_uniquePath_edges_iff {G : SimpleGraph V} (hG : G.IsTree) {u v : V}
    (huv : G.Adj u v) (i j : V) :
    s(u, v) ∈ (hG.uniquePath i j).edges ↔
      (i ∈ hG.sector v u ∧ j ∈ hG.sector u v) ∨ (i ∈ hG.sector u v ∧ j ∈ hG.sector v u) := by
  have hbr : G.IsBridge s(u, v) := hG.isBridge_of_adj huv
  have hbr' : G.IsBridge s(v, u) := Sym2.eq_swap ▸ hbr
  rw [← hG.bridgeReachSet_eq_sector huv, ← hG.bridgeReachSet_eq_sector huv.symm]
  constructor
  · intro he
    rcases hG.connected.preconnected.mem_bridgeReachSet_or_swap u v i with hi | hi <;>
      rcases hG.connected.preconnected.mem_bridgeReachSet_or_swap u v j with hj | hj
    · exact absurd he (hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet
        (hG.uniquePath_isPath i j) hi hj)
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hi, hj⟩
    · rw [Sym2.eq_swap] at he
      exact absurd he (hbr'.notMem_edges_of_isPath_of_mem_bridgeReachSet
        (hG.uniquePath_isPath i j) hi hj)
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · by_contra hnot
      exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
        (Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hi hnot (Walk.end_mem_support _))
        hj
    · rw [Sym2.eq_swap]; by_contra hnot
      exact Set.disjoint_left.mp hbr'.disjoint_bridgeReachSet
        (Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hi hnot (Walk.end_mem_support _))
        hj

/-- **Pauplin's tree-length theorem** (Pauplin 2000): on any finite unrooted binary tree `G` with
symmetric edge weights `w`, the balanced minimum evolution estimator evaluated on the unique-path
pairwise weights `(hG.isTree.uniquePath i j).weight w` equals the total edge weight
`∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e`. -/
theorem IsUnrootedBinaryTree.bmeTreeLength_uniquePath_weight [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsUnrootedBinaryTree) (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    G.bmeTreeLength (fun i j ↦ (hG.isTree.uniquePath i j).weight w) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
  classical
  let hT := hG.isTree
  let liftW : Sym2 V → ℝ := Sym2.lift ⟨w, hw⟩
  let f (e : Sym2 V) (i j : V) : ℝ :=
    if e ∈ (hT.uniquePath i j).edges then (2 : ℝ) ^ (-(G.dist i j : ℤ)) else 0
  rw [bmeTreeLength_def]
  have hexpand :
      (∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i,
          (2 : ℝ) ^ (-(G.dist i j : ℤ)) * (hT.uniquePath i j).weight w) =
        ∑ e ∈ G.edgeFinset,
          (∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, f e i j) * liftW e := by
    trans ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, ∑ e ∈ G.edgeFinset, f e i j * liftW e
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [path_weight_eq_sum_edgeFinset_ite hw (hT.uniquePath_isPath i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_; dsimp only [f]; split_ifs <;> ring
    · trans ∑ i ∈ G.leafFinset, ∑ e ∈ G.edgeFinset, ∑ j ∈ G.leafFinset.erase i, f e i j * liftW e
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hexpand]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  suffices hcoeff : (∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i, f e i j) = 1 by
    rw [hcoeff, one_mul]
  refine Sym2.ind (fun u v he_mem ↦ ?_) e he
  have huv : G.Adj u v := mem_edgeFinset.mp he_mem
  have hbr : G.IsBridge s(u, v) := hT.isBridge_of_adj huv
  have hno_diag : ∀ i ∈ G.leafFinset,
      (∑ j ∈ G.leafFinset.erase i, f s(u, v) i j) = ∑ j ∈ G.leafFinset, f s(u, v) i j := by
    intro i hi
    have hdiag : f s(u, v) i i = 0 := by simp [f]
    conv_rhs => rw [← Finset.insert_erase hi]
    rw [Finset.sum_insert (Finset.notMem_erase i G.leafFinset), hdiag, zero_add]
  rw [Finset.sum_congr rfl hno_diag]
  let L₁ : Finset V := G.leafFinset.filter (· ∈ hT.sector v u)
  let L₂ : Finset V := G.leafFinset.filter (· ∈ hT.sector u v)
  have hdisj : Disjoint L₁ L₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
      ((hT.bridgeReachSet_eq_sector huv.symm).symm ▸ (Finset.mem_filter.mp hx₁).2)
      ((hT.bridgeReachSet_eq_sector huv).symm ▸ (Finset.mem_filter.mp hx₂).2)
  have hunion : L₁ ∪ L₂ = G.leafFinset := Finset.ext fun x ↦ by
    simp only [L₁, L₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u v x with hxu | hxv
    · exact Or.inl ⟨hx, hT.bridgeReachSet_eq_sector huv.symm ▸ hxu⟩
    · exact Or.inr ⟨hx, hT.bridgeReachSet_eq_sector huv ▸ hxv⟩
  have hcross : ∀ {a b : V} (hab : G.Adj a b),
      (∑ i ∈ G.leafFinset.filter (· ∈ hT.sector b a),
        ∑ j ∈ G.leafFinset.filter (· ∈ hT.sector a b), f s(a, b) i j) = 1 / 2 := by
    intro a b hab
    have hbr_ab : G.IsBridge s(a, b) := hT.isBridge_of_adj hab
    have hterm : ∀ i ∈ G.leafFinset.filter (· ∈ hT.sector b a),
        (∑ j ∈ G.leafFinset.filter (· ∈ hT.sector a b), f s(a, b) i j) =
          ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(G.dist a i : ℤ))) *
            ∑ j ∈ G.leafFinset.filter (· ∈ hT.sector a b), (2 : ℝ) ^ (-(G.dist b j : ℤ)) := by
      intro i hi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hi_sec : i ∈ hT.sector b a := (Finset.mem_filter.mp hi).2
      have hj_sec : j ∈ hT.sector a b := (Finset.mem_filter.mp hj).2
      have hmem : s(a, b) ∈ (hT.uniquePath i j).edges :=
        (hT.mem_uniquePath_edges_iff hab i j).mpr (Or.inl ⟨hi_sec, hj_sec⟩)
      have hdist : G.dist i j = G.dist a i + 1 + G.dist b j := by
        have h := hbr_ab.dist_eq_add_one_add_of_adj hab
          ((hT.bridgeReachSet_eq_sector hab.symm).symm ▸ hi_sec)
          ((hT.bridgeReachSet_eq_sector hab).symm ▸ hj_sec)
        have hia : G.dist i a = G.dist a i := SimpleGraph.dist_comm
        rwa [hia] at h
      dsimp only [f]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hdist, Nat.cast_add, Nat.cast_add,
        Nat.cast_one,
        show -((G.dist a i : ℤ) + 1 + (G.dist b j : ℤ)) =
          -1 + -(G.dist a i : ℤ) + -(G.dist b j : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [Finset.sum_congr rfl hterm, hG.sum_two_zpow_neg_dist_sector_of_adj hab]
    simp only [mul_one, ← Finset.mul_sum]
    rw [hG.sum_two_zpow_neg_dist_sector_of_adj hab.symm, mul_one]
  have hsame : ∀ {a b : V} (hab : G.Adj a b),
      (∑ i ∈ G.leafFinset.filter (· ∈ hT.sector b a),
        ∑ j ∈ G.leafFinset.filter (· ∈ hT.sector b a), f s(a, b) i j) = 0 := by
    intro a b hab
    have hbr_ab : G.IsBridge s(a, b) := hT.isBridge_of_adj hab
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h ?_
    exact hbr_ab.notMem_edges_of_isPath_of_mem_bridgeReachSet (hT.uniquePath_isPath i j)
      ((hT.bridgeReachSet_eq_sector hab.symm).symm ▸ (Finset.mem_filter.mp hi).2)
      ((hT.bridgeReachSet_eq_sector hab.symm).symm ▸ (Finset.mem_filter.mp hj).2)
  have hsame₂ : (∑ i ∈ L₂, ∑ j ∈ L₂, f s(u, v) i j) = 0 := by
    dsimp only [L₂]; rw [Sym2.eq_swap]; exact hsame huv.symm
  have hcross₂₁ : (∑ i ∈ L₂, ∑ j ∈ L₁, f s(u, v) i j) = 1 / 2 := by
    dsimp only [L₁, L₂]; rw [Sym2.eq_swap]; exact hcross huv.symm
  rw [← hunion]
  simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  rw [hsame huv, hcross huv, hcross₂₁, hsame₂]; norm_num

end PauplinFormula

/-! ### 4. Positive and Negative Phylogenetic Tree Benchmarks -/

section Benchmarks

/-- The `2`-vertex path graph `pathGraph 2` is an unrooted binary tree on `2` leaves. -/
theorem isUnrootedBinaryTree_pathGraph_two : (pathGraph 2).IsUnrootedBinaryTree := by
  refine ⟨isCompleteCaterpillar_pathGraph_two.isCaterpillar.isTree, fun v ↦ Or.inl ?_⟩
  rw [← isLeaf_iff_ncard_neighborSet_eq_one]
  fin_cases v
  · exact ⟨1, by simp [pathGraph_adj], fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  · exact ⟨0, by simp [pathGraph_adj], fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩

/-- The symmetric double star `doubleStar 2 2` (the canonical quartet tree on `6` vertices and
`4` leaves) is an unrooted binary tree. -/
theorem isUnrootedBinaryTree_doubleStar_two_two : (doubleStar 2 2).IsUnrootedBinaryTree := by
  rw [isUnrootedBinaryTree_iff_degree]
  refine ⟨isTree_doubleStar 2 2, fun v ↦ ?_⟩
  rcases v with (_ | i) | (_ | j)
  · exact Or.inr (degree_doubleStar_inl_none 2 2)
  · exact Or.inl (degree_doubleStar_inl_some 2 2 i)
  · exact Or.inr (degree_doubleStar_inr_none 2 2)
  · exact Or.inl (degree_doubleStar_inr_some 2 2 j)

/-- The quartet tree `doubleStar 2 2` has exactly `4` leaves. -/
theorem card_leafFinset_doubleStar_two_two : (doubleStar 2 2).leafFinset.card = 4 := by
  rw [card_leafFinset_eq_ncard_leafSet, ncard_leafSet_doubleStar (by omega) (by omega)]

/-- The `4`-leaf star graph `starGraph (none : Option (Fin 4))` is a tree that is **not** an
unrooted binary tree, because its central vertex `none` has `4` neighbors. -/
theorem not_isUnrootedBinaryTree_starGraph_fin_four :
    ¬ (starGraph (none : Option (Fin 4))).IsUnrootedBinaryTree := by
  intro h
  have hset :
      (starGraph (none : Option (Fin 4))).neighborSet none =
        Option.some '' (Set.univ : Set (Fin 4)) := by ext x; cases x <;> simp
  have hncard : ((starGraph (none : Option (Fin 4))).neighborSet none).ncard = 4 := by
    rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases h.ncard_neighborSet_eq none with h1 | h3 <;> omega

/-- On the `4`-leaf star graph `starGraph (none : Option (Fin 4))`, the single-leaf Kraft sum at
`some 0` equals `3 / 4` rather than `1 / 2`, demonstrating sharpness of the internal degree-`3`
hypothesis in `IsUnrootedBinaryTree.sum_two_zpow_neg_dist_erase_eq_half`. -/
theorem sum_two_zpow_neg_dist_erase_starGraph_fin_four :
    ∑ j ∈ (starGraph (none : Option (Fin 4))).leafFinset.erase (some 0),
        (2 : ℝ) ^ (-((starGraph (none : Option (Fin 4))).dist (some 0) j : ℤ)) = 3 / 4 := by
  let G : SimpleGraph (Option (Fin 4)) := starGraph none
  have hleaf_iff : ∀ x : Option (Fin 4), G.IsLeaf x ↔ x ≠ none := fun x ↦ by
    cases x with
    | none =>
      simp only [ne_eq, not_true_eq_false, iff_false]
      rintro ⟨w, _, huniq⟩
      have h0 : G.Adj none (some 0) := by simp [G]
      have h1 : G.Adj none (some 1) := by simp [G]
      exact absurd (Option.some.inj ((huniq _ h0).trans (huniq _ h1).symm)) (by decide)
    | some k =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      exact ⟨none, by simp [G], fun w hw ↦ by cases w <;> simp_all [G]⟩
  have herase :
      G.leafFinset.erase (some 0) = ({some 1, some 2, some 3} : Finset (Option (Fin 4))) := by
    ext x
    simp only [Finset.mem_erase, mem_leafFinset, hleaf_iff]
    cases x with
    | none => simp
    | some k => fin_cases k <;> decide
  have hdist_two : ∀ k : Fin 4, k ≠ 0 → G.dist (some 0) (some k) = 2 := fun k hk ↦ by
    have hadj0 : G.Adj (some 0) none := by simp [G]
    have hadjk : G.Adj none (some k) := by simp [G]
    have hle : G.dist (some 0) (some k) ≤ 2 :=
      dist_le (Walk.cons hadj0 (Walk.cons hadjk Walk.nil))
    obtain ⟨p, hp⟩ := (hadj0.reachable.trans hadjk.reachable).exists_walk_length_eq_dist
    have hlen : 2 ≤ p.length := by
      cases p with
      | nil => exact absurd rfl (fun h ↦ hk (Option.some.inj h).symm)
      | @cons _ b _ h1 q =>
        cases q with
        | nil => simp [G] at h1
        | cons _ _ => simp
    omega
  change ∑ j ∈ G.leafFinset.erase (some 0), (2 : ℝ) ^ (-(G.dist (some 0) j : ℤ)) = 3 / 4
  rw [herase]
  simp [hdist_two 1 (by decide), hdist_two 2 (by decide), hdist_two 3 (by decide)]
  norm_num

end Benchmarks

end SimpleGraph
