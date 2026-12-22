module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# Bounded-Degree Tree Partitions and Small Dense Subgraphs

This module develops finite rooted-tree decomposition tools and derives a general small dense
subgraph theorem for bounded-degree finite simple graphs:

1. **Finite rooted-tree helpers (`SimpleGraph.IsTree.exists_degree_le_one`,
   `SimpleGraph.IsTree.card_childrenFinset_le`, `SimpleGraph.IsTree.isTree_induce_sector`,
   `SimpleGraph.IsTree.isTree_induce_compl_sector`)**: every finite tree has a vertex of degree at
   most `1`; rooting a tree of maximum degree at most `d ≥ 2` at such a vertex bounds every vertex's
   child count by `d - 1`; and both any rooted sector and the complement of any proper rooted sector
   induce trees.
2. **Bounded-degree tree partition
   (`SimpleGraph.IsTree.exists_finpartition_connected_card_between`)**: every finite tree on at
   least `ℓ ≥ 1` vertices with maximum degree at most `d ≥ 2` admits a `Finpartition` of
   `Finset.univ` into connected induced subgraphs of order between `ℓ` and `d * ℓ`.
3. **Small dense subgraph theorem
   (`SimpleGraph.exists_finset_card_le_and_lt_card_edgeFinset_induce`,
   `SimpleGraph.exists_finset_card_le_and_lt_card_edgeFinset_induce_real`)**: if a finite graph `F`
   on at most `N` vertices with maximum degree at most `d ≥ 2` satisfies
   `#F.edgeFinset - Fintype.card V > N ^ 2 / ℓ ^ 2` for an integer `ℓ ≥ 2` (formulated both in
   exact subtraction-free `ℕ` form and over `ℝ`), then there exists a vertex subset `S` with
   `#S ≤ 2 * d * ℓ` whose induced subgraph has strictly more edges than vertices.
4. **Concrete nontrivial witnesses (`SimpleGraph.exists_finpartition_pathGraph_six`,
   `SimpleGraph.exists_small_dense_completeGraph_four`)**: non-vacuity witnesses realizing the tree
   partition theorem on `pathGraph 6` (`d = 2, ℓ = 2`) and the small dense subgraph theorem on
   `completeGraph (Fin 4)` (`d = 3, ℓ = 3, N = 4`).

## Main declarations

- `SimpleGraph.IsTree.exists_degree_le_one`
- `SimpleGraph.IsTree.card_childrenFinset_le`
- `SimpleGraph.IsTree.isTree_induce_sector`
- `SimpleGraph.IsTree.isTree_induce_compl_sector`
- `SimpleGraph.IsTree.exists_finpartition_connected_card_between`
- `SimpleGraph.exists_finset_card_le_and_lt_card_edgeFinset_induce`
- `SimpleGraph.exists_finset_card_le_and_lt_card_edgeFinset_induce_real`
- `SimpleGraph.exists_finpartition_pathGraph_six`
- `SimpleGraph.exists_small_dense_completeGraph_four`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Finite Rooted-Tree Helpers -/

section RootedTreeHelpers

variable {V : Type*} {T : SimpleGraph V}

/-- Every finite tree has a vertex of degree at most `1`. -/
theorem IsTree.exists_degree_le_one [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ o : V, T.degree o ≤ 1 := by
  have hne : Nonempty V := hT.connected.nonempty
  by_contra h
  push Not at h
  have hsum_le : ∑ _v : V, 2 ≤ ∑ v : V, T.degree v :=
    Finset.sum_le_sum fun v _ ↦ h v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, T.sum_degrees_eq_twice_card_edges] at hsum_le
  have hcard := hT.card_edgeFinset
  omega

/-- In a locally finite tree rooted at a vertex `o` of degree at most `1`, if every vertex has
degree at most `d ≥ 2`, then every vertex has at most `d - 1` children. -/
theorem IsTree.card_childrenFinset_le [T.LocallyFinite] (hT : T.IsTree) {o : V}
    (ho : T.degree o ≤ 1) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, T.degree v ≤ d) (u : V) :
    #(hT.childrenFinset o u) ≤ d - 1 := by
  classical
  have hsub : hT.childrenFinset o u ⊆ T.neighborFinset u := by
    intro v hv
    rw [mem_neighborFinset]
    exact ((hT.mem_childrenFinset_iff).mp hv).adj
  by_cases hu : u = o
  · have hle : #(hT.childrenFinset o u) ≤ T.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    rw [hu] at hle ⊢
    omega
  · have hpar_child : hT.IsChild o (hT.treeParent o u) u := hT.isChild_treeParent hu
    have hpar_mem : hT.treeParent o u ∈ T.neighborFinset u :=
      (mem_neighborFinset T u _).mpr hpar_child.adj.symm
    have hpar_not_child : hT.treeParent o u ∉ hT.childrenFinset o u := by
      intro hmem
      have hchild : hT.IsChild o u (hT.treeParent o u) := (hT.mem_childrenFinset_iff).mp hmem
      have hlen1 := hpar_child.vertexLength_eq
      have hlen2 := hchild.vertexLength_eq
      omega
    have hins : insert (hT.treeParent o u) (hT.childrenFinset o u) ⊆ T.neighborFinset u :=
      Finset.insert_subset hpar_mem hsub
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hpar_not_child, card_neighborFinset_eq_degree] at hcard
    have hdu := hdeg u
    omega

/-- The subgraph of a rooted tree induced by any sector `hT.sector o u` is again a tree. -/
theorem IsTree.isTree_induce_sector (hT : T.IsTree) (o u : V) :
    (T.induce (hT.sector o u)).IsTree where
  connected := by
    have : Nonempty (hT.sector o u) := ⟨⟨u, hT.self_mem_sector o u⟩⟩
    refine ⟨?_⟩
    have hreach_from_u : ∀ v : hT.sector o u,
        (T.induce (hT.sector o u)).Reachable ⟨u, hT.self_mem_sector o u⟩ v := by
      rintro ⟨v, hv⟩
      have hsupp : ∀ w ∈ (hT.uniquePath u v).support, w ∈ hT.sector o u := by
        intro w hw
        have huv : T.dist o u + T.dist u v = T.dist o v :=
          hT.isAncestor_iff_dist_add_dist_eq.mp hv
        have huwv : T.dist u w + T.dist w v = T.dist u v :=
          hT.dist_add_dist_eq_of_mem_uniquePath_support hw
        have htri1 : T.dist o w ≤ T.dist o u + T.dist u w := hT.connected.dist_triangle
        have htri2 : T.dist o v ≤ T.dist o w + T.dist w v := hT.connected.dist_triangle
        exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      exact ⟨(hT.uniquePath u v).induce (hT.sector o u) hsupp⟩
    intro v w
    exact (hreach_from_u v).symm.trans (hreach_from_u w)
  isAcyclic := hT.isAcyclic.induce (hT.sector o u)

/-- The subgraph of a rooted tree induced by the complement of any proper sector `hT.sector o u`
(`u ≠ o`) is again a tree. -/
theorem IsTree.isTree_induce_compl_sector (hT : T.IsTree) {o u : V} (hu : u ≠ o) :
    (T.induce (hT.sector o u)ᶜ).IsTree where
  connected := by
    have ho : o ∈ (hT.sector o u)ᶜ := by
      simp only [Set.mem_compl_iff, IsTree.mem_sector_iff, hT.isAncestor_root_iff]
      exact hu
    have : Nonempty ((hT.sector o u)ᶜ : Set V) := ⟨⟨o, ho⟩⟩
    refine ⟨?_⟩
    have hreach_from_o : ∀ v : ((hT.sector o u)ᶜ : Set V),
        (T.induce (hT.sector o u)ᶜ).Reachable ⟨o, ho⟩ v := by
      rintro ⟨v, hv⟩
      have hsupp : ∀ w ∈ (hT.uniquePath o v).support, w ∈ (hT.sector o u)ᶜ := by
        intro w hw hw_sec
        have hwv : hT.IsAncestor o w v := (hT.isAncestor_def o w v).mpr hw
        exact hv (hT.isAncestor_trans hw_sec hwv)
      exact ⟨(hT.uniquePath o v).induce (hT.sector o u)ᶜ hsupp⟩
    intro v w
    exact (hreach_from_o v).symm.trans (hreach_from_o w)
  isAcyclic := hT.isAcyclic.induce (hT.sector o u)ᶜ

end RootedTreeHelpers

/-! ### Bounded-Degree Tree Partition -/

section TreePartition

private lemma degree_induce_le {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (s : Set V) [Fintype s] (v : s) :
    (G.induce s).degree v ≤ G.degree v.val := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h

private lemma connected_induce_map_val {V : Type*} {G : SimpleGraph V}
    {s : Set V} {B : Finset s} (hB : ((G.induce s).induce (B : Set s)).Connected) :
    (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Connected := by
  let e : (B : Set s) ≃ ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x.val.val, by simp⟩
      invFun := fun y ↦
        have hy : ∃ x ∈ B, x.val = y.val := by simpa using y.property
        ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact (Classical.choose_spec (show ∃ z ∈ B, z.val =
            x.val.val by exact ⟨x.val, x.property, rfl⟩)).2
      right_inv := fun y ↦
        Subtype.ext (Classical.choose_spec (show ∃ x ∈ B, x.val =
            y.val by simpa using y.property)).2 }
  have iso : (G.induce s).induce (B : Set s) ≃g
      G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mp hB

private lemma connected_induce_univ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
  let e : V ≃ ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, by simp⟩
      invFun := fun v ↦ v.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have iso : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mp hG

private lemma exists_proper_sector_card_bounds
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ)
    (hbig : d * ℓ < Fintype.card V) (hdeg : ∀ v, T.degree v ≤ d) :
    ∃ (o u : V) (S : Finset V), u ≠ o ∧ (S : Set V) = hT.sector o u ∧
      ℓ ≤ #S ∧ #S + ℓ ≤ d * ℓ := by
  classical
  have hn : ℓ ≤ Fintype.card V :=
    le_trans (Nat.le_mul_of_pos_left ℓ (by omega)) hbig.le
  obtain ⟨o, ho⟩ := hT.exists_degree_le_one
  let secFin : V → Finset V := fun x ↦ (hT.sector o x).toFinset
  have hsec_o : secFin o = Finset.univ := by
    ext v
    simp [secFin]
  let Sge : Finset V := Finset.univ.filter fun x ↦ ℓ ≤ #(secFin x)
  have ho_mem : o ∈ Sge := by
    simp [Sge, hsec_o, hn]
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image Sge (T.vertexLength o) ⟨o, ho_mem⟩
  have hu_ge : ℓ ≤ #(secFin u) := (Finset.mem_filter.mp hu_mem).2
  have hchild_lt : ∀ c ∈ hT.childrenFinset o u, #(secFin c) ≤ ℓ - 1 := by
    intro c hc
    have hchild : hT.IsChild o u c := (hT.mem_childrenFinset_iff).mp hc
    have hc_not_mem : c ∉ Sge := by
      intro hc_mem
      have hle := hu_max c hc_mem
      have hlen := hchild.vertexLength_eq
      omega
    have hlt : #(secFin c) < ℓ := by
      by_contra hge
      push Not at hge
      exact hc_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hge⟩)
    omega
  have hsec_u_eq : secFin u = insert u ((hT.childrenFinset o u).biUnion secFin) := by
    ext x
    simp only [secFin, Set.mem_toFinset, Finset.mem_insert, Finset.mem_biUnion,
      IsTree.mem_childrenFinset_iff]
    rw [hT.sector_eq_insert_biUnion_children o u]
    simp
  have hu_not_biUnion : u ∉ (hT.childrenFinset o u).biUnion secFin := by
    simp only [Finset.mem_biUnion, IsTree.mem_childrenFinset_iff, not_exists, not_and]
    intro c hc hu_in
    exact hT.notMem_sector_of_isChild hc (by simpa [secFin] using hu_in)
  have hdisj : ((hT.childrenFinset o u : Set V)).PairwiseDisjoint secFin := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 : hT.IsChild o u c₁ := (hT.mem_childrenFinset_iff).mp hc₁
    have h2 : hT.IsChild o u c₂ := (hT.mem_childrenFinset_iff).mp hc₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h1 h2 hne)
      (by simpa [secFin] using hx₁) (by simpa [secFin] using hx₂)
  have hcard_u : #(secFin u) ≤ 1 + (d - 1) * (ℓ - 1) := by
    rw [hsec_u_eq, Finset.card_insert_of_notMem hu_not_biUnion, Finset.card_biUnion hdisj]
    have hsum_le : ∑ c ∈ hT.childrenFinset o u, #(secFin c) ≤
        ∑ _c ∈ hT.childrenFinset o u, (ℓ - 1) :=
      Finset.sum_le_sum hchild_lt
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    have hch_le : #(hT.childrenFinset o u) ≤ d - 1 :=
      hT.card_childrenFinset_le ho hd hdeg u
    have hmul : #(hT.childrenFinset o u) * (ℓ - 1) ≤ (d - 1) * (ℓ - 1) :=
      Nat.mul_le_mul_right (ℓ - 1) hch_le
    omega
  have harith : 1 + (d - 1) * (ℓ - 1) + ℓ ≤ d * ℓ := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le hℓ
    have h1 : 2 + d' - 1 = d' + 1 := by omega
    have h2 : 1 + ℓ' - 1 = ℓ' := by omega
    rw [h1, h2]
    have h3 : (2 + d') * (1 + ℓ') = 1 + (d' + 1) * ℓ' + (1 + ℓ') + d' := by ring
    omega
  have hsum_le : #(secFin u) + ℓ ≤ d * ℓ := by omega
  have hu_ne_o : u ≠ o := by
    rintro rfl
    rw [hsec_o, Finset.card_univ] at hsum_le
    omega
  exact ⟨o, u, secFin u, hu_ne_o, Set.coe_toFinset _, hu_ge, hsum_le⟩

private lemma exists_finpartition_insert_compl {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} (hS : S.Nonempty)
    (P' : Finpartition (Finset.univ : Finset ((S : Set V)ᶜ : Set V))) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      P.parts =
        insert S (P'.parts.image fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let lift : Finset ((S : Set V)ᶜ : Set V) → Finset V :=
    fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩
  let parts : Finset (Finset V) := insert S (P'.parts.image lift)
  have hparts_sub : ∀ p ∈ parts, p ⊆ Finset.univ := fun _ _ ↦ Finset.subset_univ _
  have hparts_not_empty : ∅ ∉ parts := by
    simp only [parts, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨hS.ne_empty.symm, fun B' hB' hmap ↦ ?_⟩
    obtain ⟨x, hx⟩ := P'.nonempty_of_mem_parts hB'
    exact Finset.notMem_empty x.val (hmap ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  have hlift_notMem : ∀ B' : Finset ((S : Set V)ᶜ : Set V), ∀ x ∈ lift B', x ∉ S := by
    intro B' x hx hxS
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property hxS
  have hparts_uniq : ∀ v ∈ (Finset.univ : Finset V), ∃! t ∈ parts, v ∈ t := by
    intro v _
    by_cases hv : v ∈ S
    · refine ⟨S, ⟨Finset.mem_insert_self _ _, hv⟩, ?_⟩
      rintro t ⟨ht, hvt⟩
      rcases Finset.mem_insert.mp ht with rfl | ht_img
      · rfl
      · obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp ht_img
        exact (hlift_notMem B' v hvt hv).elim
    · have hvR : v ∈ (S : Set V)ᶜ := hv
      obtain ⟨B', ⟨hB'_mem, hvB'⟩, hB'_uniq⟩ := P'.existsUnique_mem (Finset.mem_univ ⟨v, hvR⟩)
      refine ⟨lift B', ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hB'_mem),
        Finset.mem_map.mpr ⟨⟨v, hvR⟩, hvB', rfl⟩⟩, ?_⟩
      rintro t ⟨ht, hvt⟩
      rcases Finset.mem_insert.mp ht with rfl | ht_img
      · exact (hv hvt).elim
      · obtain ⟨B'', hB''_mem, rfl⟩ := Finset.mem_image.mp ht_img
        obtain ⟨y, hyB'', hyv⟩ := Finset.mem_map.mp hvt
        have hy_eq : y = ⟨v, hvR⟩ := Subtype.ext hyv
        rw [hy_eq] at hyB''
        rw [hB'_uniq B'' ⟨hB''_mem, hyB''⟩]
  exact ⟨Finpartition.ofExistsUnique parts hparts_sub hparts_uniq hparts_not_empty, rfl⟩

/-- Every finite tree on at least `ℓ ≥ 1` vertices with maximum degree at most `d ≥ 2` admits a
`Finpartition` of `Finset.univ` into connected induced subgraphs of order between `ℓ` and
`d * ℓ`. -/
theorem IsTree.exists_finpartition_connected_card_between
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ)
    (hn : ℓ ≤ Fintype.card V) (hdeg : ∀ v, T.degree v ≤ d) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      ∀ B ∈ P.parts, (T.induce (B : Set V)).Connected ∧ ℓ ≤ #B ∧ #B ≤ d * ℓ := by
  induction hn_eq : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    subst hn_eq
    by_cases hsmall : Fintype.card V ≤ d * ℓ
    · have huniv_ne : (Finset.univ : Finset V) ≠ ⊥ := by
        rw [Finset.bot_eq_empty, Finset.ne_empty_iff_nonempty, Finset.univ_nonempty_iff]
        exact hT.connected.nonempty
      refine ⟨Finpartition.indiscrete huniv_ne, fun B hB ↦ ?_⟩
      rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hB
      subst hB
      exact ⟨connected_induce_univ hT.connected, by simpa using hn, by simpa using hsmall⟩
    · push Not at hsmall
      classical
      obtain ⟨o, u, S, hu_ne_o, hS_coe, hu_ge, hsum_le⟩ :=
        exists_proper_sector_card_bounds hT hd hℓ hsmall hdeg
      have hS_ne : S.Nonempty := ⟨u, Finset.mem_coe.mp (hS_coe.symm ▸ hT.self_mem_sector o u)⟩
      let R : Set V := (S : Set V)ᶜ
      have hR_eq : R = (hT.sector o u)ᶜ := by simp [R, hS_coe]
      have hcard_R : Fintype.card R = Fintype.card V - #S := by
        have hcompl : Sᶜ = R.toFinset := by
          ext v
          simp [R]
        rw [← Set.toFinset_card, ← hcompl, Finset.card_compl]
      have hR_lt : Fintype.card R < Fintype.card V := by omega
      have hR_ge : ℓ ≤ Fintype.card R := by omega
      have hT_R : (T.induce R).IsTree := by
        rw [hR_eq]
        exact hT.isTree_induce_compl_sector hu_ne_o
      have hdeg_R : ∀ v : R, (T.induce R).degree v ≤ d := fun v ↦
        (degree_induce_le R v).trans (hdeg v.val)
      obtain ⟨P', hP'⟩ := ih (Fintype.card R) hR_lt hT_R hR_ge hdeg_R rfl
      obtain ⟨P, hP_parts⟩ := exists_finpartition_insert_compl hS_ne P'
      refine ⟨P, fun B hB ↦ ?_⟩
      rw [hP_parts] at hB
      rcases Finset.mem_insert.mp hB with rfl | hB_img
      · refine ⟨?_, hu_ge, by omega⟩
        rw [hS_coe]
        exact (hT.isTree_induce_sector o u).connected
      · obtain ⟨B', hB'_mem, rfl⟩ := Finset.mem_image.mp hB_img
        obtain ⟨hB'_conn, hB'_ge, hB'_le⟩ := hP' B' hB'_mem
        exact ⟨connected_induce_map_val hB'_conn, by simpa using hB'_ge, by simpa using hB'_le⟩

end TreePartition

/-! ### Small Dense Subgraph Theorem -/

section SmallDenseSubgraph

variable {V : Type*} {F : SimpleGraph V}

private lemma two_mul_card_edgeFinset_induce [DecidableRel F.Adj] (S : Finset V) :
    2 * #(F.induce (S : Set V)).edgeFinset = #(F.interedges S S) := by
  classical
  rw [(F.induce (S : Set V)).two_mul_card_edgeFinset]
  refine Finset.card_bij (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact (F.mk_mem_interedges_iff).mpr ⟨p.1.property, p.2.property, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro q hq
    obtain ⟨hq1, hq2, hadj⟩ := (F.mem_interedges_iff).mp hq
    refine ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), ?_, Prod.eta q⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩

private lemma card_edgeFinset_induce_union_of_disjoint [DecidableEq V] [DecidableRel F.Adj]
    {A B : Finset V} (hAB : Disjoint A B) :
    #(F.induce ((A ∪ B : Finset V) : Set V)).edgeFinset =
      #(F.induce (A : Set V)).edgeFinset + #(F.induce (B : Set V)).edgeFinset +
        #(F.interedges A B) := by
  have h1 : F.interedges (A ∪ B) (A ∪ B) =
      (F.interedges A A ∪ F.interedges A B) ∪ (F.interedges B A ∪ F.interedges B B) := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.mk_mem_interedges_iff, Finset.mem_union]
    tauto
  have h_AA_AB : Disjoint (F.interedges A A) (F.interedges A B) :=
    F.interedges_disjoint_right A hAB
  have h_BA_BB : Disjoint (F.interedges B A) (F.interedges B B) :=
    F.interedges_disjoint_right B hAB
  have h_left_right :
      Disjoint (F.interedges A A ∪ F.interedges A B) (F.interedges B A ∪ F.interedges B B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxA : x.1 ∈ A := by
      rcases Finset.mem_union.mp hx1 with h | h <;> exact ((F.mem_interedges_iff).mp h).1
    have hxB : x.1 ∈ B := by
      rcases Finset.mem_union.mp hx2 with h | h <;> exact ((F.mem_interedges_iff).mp h).1
    exact Finset.disjoint_left.mp hAB hxA hxB
  have hcard : #(F.interedges (A ∪ B) (A ∪ B)) =
      #(F.interedges A A) + #(F.interedges A B) + (#(F.interedges B A) + #(F.interedges B B)) := by
    rw [h1, Finset.card_union_of_disjoint h_left_right,
      Finset.card_union_of_disjoint h_AA_AB, Finset.card_union_of_disjoint h_BA_BB]
  have hcomm : #(F.interedges B A) = #(F.interedges A B) := by
    have := F.symm
    exact Rel.card_interedges_comm B A
  have hU := two_mul_card_edgeFinset_induce (F := F) (A ∪ B)
  have hA := two_mul_card_edgeFinset_induce (F := F) A
  have hB := two_mul_card_edgeFinset_induce (F := F) B
  omega

private lemma two_mul_card_edgeFinset_eq_finpartition [Fintype V] [DecidableEq V]
    [DecidableRel F.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    2 * #F.edgeFinset =
      (∑ A ∈ P.parts, 2 * #(F.induce (A : Set V)).edgeFinset) +
        ∑ A ∈ P.parts, ∑ B ∈ P.parts.erase A, #(F.interedges A B) := by
  have huniv : 2 * #F.edgeFinset = #(F.interedges Finset.univ Finset.univ) := by
    rw [F.two_mul_card_edgeFinset]
    congr 1
  rw [huniv]
  have hpart : #(F.interedges Finset.univ Finset.univ) =
      ∑ A ∈ P.parts, ∑ B ∈ P.parts, #(F.interedges A B) := by
    rw [← Finset.sum_product']
    exact Rel.card_interedges_finpartition F.Adj P P
  rw [hpart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [two_mul_card_edgeFinset_induce, Finset.add_sum_erase _ (fun B ↦ #(F.interedges A B)) hA]

private lemma card_le_card_edgeFinset_add_one_of_connected [DecidableRel F.Adj]
    {A : Finset V} (hA : (F.induce (A : Set V)).Connected) :
    #A ≤ #(F.induce (A : Set V)).edgeFinset + 1 := by
  classical
  have h := hA.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at h
  exact h

private lemma lift_finpartition_subtype {V : Type*} [DecidableEq V] {C : Finset V}
    (P : Finpartition (Finset.univ : Finset (C : Set V))) :
    ∃ Q : Finpartition C, Q.parts =
      P.parts.image (fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let lift : Finset (C : Set V) → Finset V :=
    fun B' ↦ B'.map ⟨Subtype.val, Subtype.val_injective⟩
  let parts : Finset (Finset V) := P.parts.image lift
  have hsub : ∀ p ∈ parts, p ⊆ C := by
    intro p hp x hx
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have hnot_empty : ∅ ∉ parts := by
    intro h
    obtain ⟨B', hB', hmap⟩ := Finset.mem_image.mp h
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB'
    have : x.val ∈ (∅ : Finset V) := by
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    exact Finset.notMem_empty x.val this
  have huniq : ∀ x ∈ C, ∃! t ∈ parts, x ∈ t := by
    intro x hx
    obtain ⟨B', ⟨hB'_mem, hxB'⟩, hB'_uniq⟩ := P.existsUnique_mem (Finset.mem_univ ⟨x, hx⟩)
    refine ⟨lift B', ⟨Finset.mem_image_of_mem lift hB'_mem,
      Finset.mem_map.mpr ⟨⟨x, hx⟩, hxB', rfl⟩⟩, ?_⟩
    rintro t ⟨ht, hxt⟩
    obtain ⟨B'', hB''_mem, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hyB'', hyx⟩ := Finset.mem_map.mp hxt
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [hy_eq] at hyB''
    rw [hB'_uniq B'' ⟨hB''_mem, hyB''⟩]
  exact ⟨Finpartition.ofExistsUnique parts hsub huniq hnot_empty, rfl⟩

private lemma exists_component_refined_finpartition [Fintype V] [DecidableEq V]
    [DecidableRel F.Adj] {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) (hdeg : ∀ v, F.degree v ≤ d) :
    ∃ P : Finpartition (Finset.univ : Finset V), ∀ A ∈ P.parts,
      (#A < ℓ ∧ ∀ u ∈ A, ∀ v : V, F.Adj u v → v ∈ A) ∨
      ((F.induce (A : Set V)).Connected ∧ ℓ ≤ #A ∧ #A ≤ d * ℓ) := by
  classical
  let compSetoid : Setoid V := Setoid.ker F.connectedComponentMk
  let P₀ : Finpartition (Finset.univ : Finset V) :=
    Finpartition.ofSetSetoid compSetoid Finset.univ
  have hP₀_comp : ∀ C ∈ P₀.parts, ∃ c : F.ConnectedComponent, (C : Set V) = c.supp := by
    intro C hC
    rw [Finpartition.ofSetSetoid_parts, Finset.mem_image] at hC
    obtain ⟨a, -, rfl⟩ := hC
    refine ⟨F.connectedComponentMk a, ?_⟩
    ext v
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      ConnectedComponent.mem_supp_iff]
    exact eq_comm
  have hP₀_closed : ∀ C ∈ P₀.parts, ∀ u ∈ C, ∀ v : V, F.Adj u v → v ∈ C := by
    intro C hC u hu v hadj
    obtain ⟨c, hc⟩ := hP₀_comp C hC
    have hv' : v ∈ c.supp := c.mem_supp_of_adj_mem_supp (hc ▸ hu) hadj
    exact Finset.mem_coe.mp (hc.symm ▸ hv')
  have hQ_exists : ∀ C ∈ P₀.parts, ∃ Q : Finpartition C,
      (#C < ℓ → Q.parts = {C}) ∧
      (ℓ ≤ #C → ∀ A ∈ Q.parts, (F.induce (A : Set V)).Connected ∧ ℓ ≤ #A ∧ #A ≤ d * ℓ) := by
    intro C hC
    by_cases hlt : #C < ℓ
    · exact ⟨Finpartition.indiscrete (P₀.ne_bot hC), fun _ ↦ rfl, fun hge ↦ by omega⟩
    · push Not at hlt
      obtain ⟨c, hc⟩ := hP₀_comp C hC
      have hC_conn : (F.induce (C : Set V)).Connected := hc ▸ c.connected_toSimpleGraph
      obtain ⟨T, hT_le, hT_tree⟩ := hC_conn.exists_isTree_le
      have hT_deg : ∀ v : (C : Set V), T.degree v ≤ d := fun v ↦
        ((SimpleGraph.degree_le_of_le hT_le).trans (degree_induce_le (C : Set V) v)).trans
          (hdeg v.val)
      have hcard_C : ℓ ≤ Fintype.card (C : Set V) := by simpa [Fintype.card_coe] using hlt
      obtain ⟨P_C, hP_C⟩ := hT_tree.exists_finpartition_connected_card_between
        hd hℓ hcard_C hT_deg
      obtain ⟨Q, hQ_parts⟩ := lift_finpartition_subtype P_C
      refine ⟨Q, fun hlt' ↦ by omega, fun _ A hA ↦ ?_⟩
      rw [hQ_parts, Finset.mem_image] at hA
      obtain ⟨B', hB'_mem, rfl⟩ := hA
      obtain ⟨hB'_conn, hB'_ge, hB'_le⟩ := hP_C B' hB'_mem
      have hB'_conn_F : ((F.induce (C : Set V)).induce (B' : Set (C : Set V))).Connected :=
        hB'_conn.mono (fun _ _ h ↦ hT_le h)
      exact ⟨connected_induce_map_val hB'_conn_F, by simpa using hB'_ge, by simpa using hB'_le⟩
  let Q : ∀ C ∈ P₀.parts, Finpartition C := fun C hC ↦ Classical.choose (hQ_exists C hC)
  refine ⟨P₀.bind Q, fun A hA ↦ ?_⟩
  obtain ⟨C, hC, hAQ⟩ := Finpartition.mem_bind.mp hA
  by_cases hlt : #C < ℓ
  · rw [(Classical.choose_spec (hQ_exists C hC)).1 hlt, Finset.mem_singleton] at hAQ
    exact hAQ ▸ Or.inl ⟨hlt, hP₀_closed C hC⟩
  · push Not at hlt
    exact Or.inr ((Classical.choose_spec (hQ_exists C hC)).2 hlt A hAQ)

private lemma sum_interedges_finpartition_le [Fintype V] [DecidableEq V] [DecidableRel F.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (large : Finset (Finset V))
    (hsub : large ⊆ P.parts)
    (hzero : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → A ∉ large → #(F.interedges A B) = 0)
    (hle : ∀ A ∈ large, ∀ B ∈ large, A ≠ B → #(F.interedges A B) ≤ 2) :
    ∑ A ∈ P.parts, ∑ B ∈ P.parts.erase A, #(F.interedges A B) ≤ 2 * (#large) ^ 2 := by
  have houter :
      ∑ A ∈ P.parts, ∑ B ∈ P.parts.erase A, #(F.interedges A B) =
        ∑ A ∈ large, ∑ B ∈ P.parts.erase A, #(F.interedges A B) := by
    symm
    refine Finset.sum_subset hsub fun A hA hAnl ↦ ?_
    exact Finset.sum_eq_zero fun B hB ↦
      hzero A hA B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm hAnl
  rw [houter]
  calc ∑ A ∈ large, ∑ B ∈ P.parts.erase A, #(F.interedges A B)
      ≤ ∑ _A ∈ large, 2 * #large := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hAP : A ∈ P.parts := hsub hA
        have hinner :
            ∑ B ∈ P.parts.erase A, #(F.interedges A B) =
              ∑ B ∈ large.erase A, #(F.interedges A B) := by
          symm
          refine Finset.sum_subset (Finset.erase_subset_erase A hsub) fun B hB hBnl ↦ ?_
          have hBP : B ∈ P.parts := Finset.mem_of_mem_erase hB
          have hne : B ≠ A := Finset.ne_of_mem_erase hB
          have hBnl' : B ∉ large := fun h ↦ hBnl (Finset.mem_erase.mpr ⟨hne, h⟩)
          have hcomm : #(F.interedges A B) = #(F.interedges B A) := by
            have := F.symm
            exact Rel.card_interedges_comm A B
          rw [hcomm]
          exact hzero B hBP A hAP hne hBnl'
        rw [hinner]
        calc ∑ B ∈ large.erase A, #(F.interedges A B)
            ≤ ∑ _B ∈ large.erase A, 2 := Finset.sum_le_sum fun B hB ↦
              hle A hA B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm
          _ = #(large.erase A) * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ #large * 2 := Nat.mul_le_mul_right 2 Finset.card_erase_le
          _ = 2 * #large := Nat.mul_comm _ _
    _ = #large * (2 * #large) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (#large) ^ 2 := by ring

/-- **Small dense subgraph theorem (exact `ℕ` form)**: if a finite simple graph `F` on at most `N`
vertices with maximum degree at most `d ≥ 2` satisfies
`Fintype.card V * ℓ ^ 2 + N ^ 2 < #F.edgeFinset * ℓ ^ 2` for an integer `ℓ ≥ 2`, then there exists
a vertex subset `S` with `#S ≤ 2 * d * ℓ` and `#S < #(F.induce (S : Set V)).edgeFinset`. -/
theorem exists_finset_card_le_and_lt_card_edgeFinset_induce
    [Fintype V] [DecidableRel F.Adj]
    {d ℓ N : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ) (hN : Fintype.card V ≤ N)
    (hdeg : ∀ v, F.degree v ≤ d)
    (hedges : Fintype.card V * ℓ ^ 2 + N ^ 2 < #F.edgeFinset * ℓ ^ 2) :
    ∃ S : Finset V, #S ≤ 2 * d * ℓ ∧ #S < #(F.induce (S : Set V)).edgeFinset := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨P, hP_dichotomy⟩ :=
    exists_component_refined_finpartition (F := F) (ℓ := ℓ) hd (by omega) hdeg
  let large : Finset (Finset V) := P.parts.filter fun A ↦ ℓ ≤ #A
  have hpart_le_two : ∀ A ∈ P.parts, #A ≤ 2 * d * ℓ := by
    intro A hA
    rcases hP_dichotomy A hA with ⟨hlt, _⟩ | ⟨_, _, hle⟩
    · have h1 : 1 * ℓ ≤ 2 * d * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      omega
    · have h1 : d * ℓ ≤ 2 * (d * ℓ) := Nat.le_mul_of_pos_left (d * ℓ) (by omega)
      have h2 : 2 * (d * ℓ) = 2 * d * ℓ := (Nat.mul_assoc 2 d ℓ).symm
      omega
  have hlarge_props : ∀ A ∈ large, (F.induce (A : Set V)).Connected ∧ ℓ ≤ #A ∧ #A ≤ d * ℓ := by
    intro A hA
    obtain ⟨hAP, hAge⟩ := Finset.mem_filter.mp hA
    rcases hP_dichotomy A hAP with ⟨hlt, _⟩ | hprops
    · omega
    · exact hprops
  have hinter_zero : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
      A ∉ large → #(F.interedges A B) = 0 := by
    intro A hA B hB hne hAnl
    have hAlt : #A < ℓ := by
      by_contra hge
      push Not at hge
      exact hAnl (Finset.mem_filter.mpr ⟨hA, hge⟩)
    have hAclosed : ∀ u ∈ A, ∀ v : V, F.Adj u v → v ∈ A := by
      rcases hP_dichotomy A hA with ⟨_, hcl⟩ | ⟨_, hge, _⟩
      · exact hcl
      · omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hab
    obtain ⟨haA, hbB, hadj⟩ := (F.mk_mem_interedges_iff).mp hab
    exact Finset.disjoint_left.mp (P.disjoint hA hB hne) (hAclosed a haA b hadj) hbB
  have hinter_le_two : ∀ A ∈ large, ∀ B ∈ large, A ≠ B → #(F.interedges A B) ≤ 2 := by
    intro A hA B hB hne
    by_contra hgt
    push Not at hgt
    have hdisj : Disjoint A B :=
      P.disjoint (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne
    obtain ⟨hA_conn, _, hA_le⟩ := hlarge_props A hA
    obtain ⟨hB_conn, _, hB_le⟩ := hlarge_props B hB
    have hcard_U : #(A ∪ B) ≤ 2 * d * ℓ := by
      rw [Finset.card_union_of_disjoint hdisj]
      have htwo : 2 * d * ℓ = d * ℓ + d * ℓ := by ring
      omega
    have hU_edges := card_edgeFinset_induce_union_of_disjoint (F := F) hdisj
    have hA_edges := card_le_card_edgeFinset_add_one_of_connected hA_conn
    have hB_edges := card_le_card_edgeFinset_add_one_of_connected hB_conn
    have hU_le := hno (A ∪ B) hcard_U
    rw [Finset.card_union_of_disjoint hdisj] at hU_le
    omega
  have hdiag : ∑ A ∈ P.parts, 2 * #(F.induce (A : Set V)).edgeFinset ≤ 2 * Fintype.card V := by
    calc ∑ A ∈ P.parts, 2 * #(F.induce (A : Set V)).edgeFinset
        ≤ ∑ A ∈ P.parts, 2 * #A :=
          Finset.sum_le_sum fun A hA ↦ Nat.mul_le_mul_left 2 (hno A (hpart_le_two A hA))
      _ = 2 * ∑ A ∈ P.parts, #A := (Finset.mul_sum _ _ _).symm
      _ = 2 * Fintype.card V := by rw [P.sum_card_parts, Finset.card_univ]
  have hoffdiag := sum_interedges_finpartition_le (F := F) P large
    (Finset.filter_subset _ _) hinter_zero hinter_le_two
  have hedge_bound : #F.edgeFinset ≤ Fintype.card V + (#large) ^ 2 := by
    have hsplit := two_mul_card_edgeFinset_eq_finpartition (F := F) P
    omega
  have hlarge_mul : #large * ℓ ≤ N := by
    calc #large * ℓ = ∑ _A ∈ large, ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ large, #A := Finset.sum_le_sum fun A hA ↦ (hlarge_props A hA).2.1
      _ ≤ ∑ A ∈ P.parts, #A := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = Fintype.card V := by rw [P.sum_card_parts, Finset.card_univ]
      _ ≤ N := hN
  have hsq : (#large) ^ 2 * ℓ ^ 2 ≤ N ^ 2 := by
    calc (#large) ^ 2 * ℓ ^ 2 = (#large * ℓ) ^ 2 := by ring
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hlarge_mul 2
  have hfinal : #F.edgeFinset * ℓ ^ 2 ≤ Fintype.card V * ℓ ^ 2 + N ^ 2 := by
    calc #F.edgeFinset * ℓ ^ 2
        ≤ (Fintype.card V + (#large) ^ 2) * ℓ ^ 2 := Nat.mul_le_mul_right (ℓ ^ 2) hedge_bound
      _ = Fintype.card V * ℓ ^ 2 + (#large) ^ 2 * ℓ ^ 2 := Nat.add_mul _ _ _
      _ ≤ Fintype.card V * ℓ ^ 2 + N ^ 2 := Nat.add_le_add_left hsq _
  omega

/-- **Small dense subgraph theorem (real-surplus form)**: if a finite simple graph `F` on at most
`N` vertices with maximum degree at most `d ≥ 2` satisfies
`(N : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 < (#F.edgeFinset : ℝ) - (Fintype.card V : ℝ)` for an integer `ℓ ≥ 2`,
then there exists a vertex subset `S` with `#S ≤ 2 * d * ℓ` and
`#S < #(F.induce (S : Set V)).edgeFinset`. -/
theorem exists_finset_card_le_and_lt_card_edgeFinset_induce_real
    [Fintype V] [DecidableRel F.Adj]
    {d ℓ N : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ) (hN : Fintype.card V ≤ N)
    (hdeg : ∀ v, F.degree v ≤ d)
    (hedges : (N : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 < (#F.edgeFinset : ℝ) - (Fintype.card V : ℝ)) :
    ∃ S : Finset V, #S ≤ 2 * d * ℓ ∧ #S < #(F.induce (S : Set V)).edgeFinset := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    positivity
  have hmul : (N : ℝ) ^ 2 < ((#F.edgeFinset : ℝ) - (Fintype.card V : ℝ)) * (ℓ : ℝ) ^ 2 :=
    (div_lt_iff₀ hℓ_pos).mp hedges
  have hnat : Fintype.card V * ℓ ^ 2 + N ^ 2 < #F.edgeFinset * ℓ ^ 2 := by
    have hreal :
        ((Fintype.card V * ℓ ^ 2 + N ^ 2 : ℕ) : ℝ) < ((#F.edgeFinset * ℓ ^ 2 : ℕ) : ℝ) := by
      push_cast
      rw [sub_mul] at hmul
      exact add_lt_of_lt_sub_left hmul
    exact_mod_cast hreal
  exact exists_finset_card_le_and_lt_card_edgeFinset_induce hd hℓ hN hdeg hnat

end SmallDenseSubgraph

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- Non-vacuity witness for `SimpleGraph.IsTree.exists_finpartition_connected_card_between` on the
nontrivial 6-vertex path graph `pathGraph 6` with `d = 2` and `ℓ = 2`. -/
theorem exists_finpartition_pathGraph_six :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 6)),
      ∀ B ∈ P.parts, ((pathGraph 6).induce (B : Set (Fin 6))).Connected ∧ 2 ≤ #B ∧ #B ≤ 4 := by
  have hT : (pathGraph 6).IsTree := isTree_pathGraph_add_one 5
  have hdeg : ∀ v : Fin 6, (pathGraph 6).degree v ≤ 2 := by
    intro v
    fin_cases v <;> decide
  have hcard : 2 ≤ Fintype.card (Fin 6) := by decide
  simpa using hT.exists_finpartition_connected_card_between (d := 2) (ℓ := 2) le_rfl (by omega)
    hcard hdeg

/-- Non-vacuity witness for `SimpleGraph.exists_finset_card_le_and_lt_card_edgeFinset_induce` on
the nontrivial complete graph `completeGraph (Fin 4)` with `d = 3`, `ℓ = 3`, and `N = 4`. -/
theorem exists_small_dense_completeGraph_four :
    ∃ S : Finset (Fin 4),
      #S ≤ 2 * 3 * 3 ∧ #S < #((completeGraph (Fin 4)).induce (S : Set (Fin 4))).edgeFinset := by
  have hdeg : ∀ v : Fin 4, (completeGraph (Fin 4)).degree v ≤ 3 := by
    intro v
    fin_cases v <;> decide
  have hedges : Fintype.card (Fin 4) * 3 ^ 2 + 4 ^ 2 <
      #(completeGraph (Fin 4)).edgeFinset * 3 ^ 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  exact exists_finset_card_le_and_lt_card_edgeFinset_induce (F := completeGraph (Fin 4))
    (d := 3) (ℓ := 3) (N := 4) (by omega) (by omega) (by decide) hdeg hedges

end Witnesses

end SimpleGraph
