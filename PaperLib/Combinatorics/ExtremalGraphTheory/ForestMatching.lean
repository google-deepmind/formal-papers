module

public import PaperLib.Combinatorics.ExtremalGraphTheory.PathStarMatching

import PaperLib.Combinatorics.ExtremalGraphTheory.SeparatedPartition
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Forest Turán Bounds, Tree Decompositions, and Erdős–Gallai Matching Extremals

Greedy forest embedding and Turán bounds, bounded-degree connected tree-component
decompositions, and the Erdős–Gallai matching extremal theorem (with large-order uniqueness)
via the Gallai–Edmonds structure theorem.

## Main declarations

- `SimpleGraph.IsAcyclic.isContained_of_minDegree_le`,
  `SimpleGraph.IsAcyclic.card_edgeFinset_le_of_free`, `SimpleGraph.extremalNumber_le_of_isAcyclic`
- `SimpleGraph.IsTree.exists_connected_induce_isTree_compl`,
  `SimpleGraph.exists_pairwise_disjoint_connected_induce_of_degree_le`
- `SimpleGraph.isContained_matchingGraph_iff_hasMatchingOfSize`,
  `SimpleGraph.free_matchingGraph_iff_not_hasMatchingOfSize`,
  `SimpleGraph.card_edgeFinset_join_top_bot`, `SimpleGraph.not_hasMatchingOfSize_join_top_bot`,
  `SimpleGraph.not_hasMatchingOfSize_sum_top_bot`,
  `SimpleGraph.card_edgeFinset_le_of_not_hasMatchingOfSize`,
  `SimpleGraph.extremalNumber_matchingGraph_eq`,
  `SimpleGraph.card_edgeFinset_le_of_not_hasMatchingOfSize_large`,
  `SimpleGraph.card_edgeFinset_eq_iff_of_not_hasMatchingOfSize_large`,
  `SimpleGraph.isExtremal_not_hasMatchingOfSize_iff_large`,
  `SimpleGraph.extremalNumber_matchingGraph_large`,
  `SimpleGraph.exists_isExtremal_not_hasMatchingOfSize_large`
- `SimpleGraph.forestMatching_witness_fin4`, `SimpleGraph.forestMatching_witness_fin5`,
  `SimpleGraph.forestMatching_witness_fin7`

## References

* John Byrne, Dheer Noal Desai, Michael Tait, *A general theorem in spectral extremal graph
  theory*, arXiv:2401.07266 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Greedy Forest Embedding and Forest Turán Bound -/

section ForestTuran

/-- **Greedy forest embedding under minimum degree**: if `F : SimpleGraph W` is finite and
acyclic on `t = Fintype.card W` vertices, and `G : SimpleGraph V` is a nonempty finite simple graph
with `∀ v : V, Fintype.card W - 1 ≤ G.degree v`, then `F ⊑ G`. -/
theorem IsAcyclic.isContained_of_minDegree_le {W V : Type*} [Fintype W] [Fintype V]
    [Nonempty V] {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hF : F.IsAcyclic) (hdeg : ∀ v : V, Fintype.card W - 1 ≤ G.degree v) : F ⊑ G := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card W = k := ⟨_, rfl⟩
  induction k generalizing W F with
  | zero => have : IsEmpty W := Fintype.card_eq_zero_iff.mp hk; exact IsContained.of_isEmpty
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact ⟨⟨⟨fun _ ↦ v₀, fun {x y} hxy ↦ (F.ne_of_adj hxy (Subsingleton.elim x y)).elim⟩,
        fun x y _ ↦ Subsingleton.elim x y⟩⟩
    · have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨w₀, hw₀⟩ := hF.exists_degree_le_one
      let W' : Set W := ({w₀}ᶜ : Set W); let F' : SimpleGraph W' := F.induce W'
      have hcardW' : Fintype.card W' = m := by
        have h1 := Fintype.card_subtype_compl (fun x : W ↦ x ∈ ({w₀} : Set W))
        have h2 : Fintype.card ({w₀} : Set W) = 1 := Fintype.card_unique
        change Fintype.card {x : W // ¬ x ∈ ({w₀} : Set W)} = m; rw [h1, h2, hk]; omega
      obtain ⟨f'⟩ := ih (hF.induce W')
        (fun v ↦ (by omega : Fintype.card W' - 1 ≤ Fintype.card W - 1).trans (hdeg v)) hcardW'
      let U : Finset V := Finset.univ.image f'
      have hUcard : U.card = m := by
        rw [← hcardW', ← Finset.card_univ (α := W')]
        exact Finset.card_image_of_injective Finset.univ f'.injective
      have hy_exists : ∃ y : V, y ∉ U ∧ ∀ (p : W) (hwp : F.Adj w₀ p),
          G.Adj (f' ⟨p, Set.mem_compl_singleton_iff.mpr hwp.ne.symm⟩) y := by
        by_cases hw₀_zero : F.degree w₀ = 0
        · obtain ⟨v₀⟩ := ‹Nonempty V›
          have hle := Finset.card_le_card (Finset.subset_univ (insert v₀ (G.neighborFinset v₀)))
          rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
            G.card_neighborFinset_eq_degree, Finset.card_univ] at hle
          have hv₀ := hdeg v₀
          obtain ⟨y, _, hyU⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (by rw [Finset.card_univ]; omega : U.card < (Finset.univ : Finset V).card)
          refine ⟨y, hyU, fun p hwp ↦ ?_⟩
          have hpos : 0 < F.degree w₀ := by
            rw [← F.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨p, (mem_neighborFinset F w₀ p).mpr hwp⟩
          omega
        · obtain ⟨p, hwp, hpuniq⟩ :=
            degree_eq_one_iff_existsUnique_adj.mp (by omega : F.degree w₀ = 1)
          let vp : V := f' ⟨p, Set.mem_compl_singleton_iff.mpr hwp.ne.symm⟩
          have hinter_le : (G.neighborFinset vp ∩ U).card ≤ m - 1 := by
            have h1 := Finset.card_le_card (fun z hz ↦ by
              rw [mem_inter, mem_neighborFinset] at hz
              exact mem_erase.mpr ⟨hz.1.ne.symm, hz.2⟩ : G.neighborFinset vp ∩ U ⊆ U.erase vp)
            rwa [Finset.card_erase_of_mem (mem_image_of_mem _ (mem_univ _)), hUcard] at h1
          have hnb_ge : m ≤ (G.neighborFinset vp).card := by
            rw [G.card_neighborFinset_eq_degree]; have := hdeg vp; omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp
            (by have := Finset.card_inter_add_card_sdiff (G.neighborFinset vp) U; omega :
              0 < (G.neighborFinset vp \ U).card)
          rw [mem_sdiff, mem_neighborFinset] at hy
          refine ⟨y, hy.2, fun q hwq ↦ ?_⟩; obtain rfl := hpuniq q hwq; exact hy.1
      obtain ⟨y, hyU, hyadj⟩ := hy_exists
      let ffun : W → V := fun x ↦
        if hx : x = w₀ then y else f' ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩
      have hfinj : Function.Injective ffun := fun x₁ x₂ heq ↦ by
        dsimp only [ffun] at heq; by_cases h1 : x₁ = w₀ <;> by_cases h2 : x₂ = w₀
        · exact h1.trans h2.symm
        · simp only [h1, ↓reduceDIte, h2] at heq
          exact (hyU (mem_image.mpr ⟨⟨x₂, Set.mem_compl_singleton_iff.mpr h2⟩,
            mem_univ _, heq.symm⟩)).elim
        · simp only [h1, ↓reduceDIte, h2] at heq
          exact (hyU (mem_image.mpr ⟨⟨x₁, Set.mem_compl_singleton_iff.mpr h1⟩,
            mem_univ _, heq⟩)).elim
        · simp only [h1, ↓reduceDIte, h2] at heq; exact congrArg Subtype.val (f'.injective heq)
      refine ⟨⟨⟨ffun, fun {x₁ x₂} h12 ↦ ?_⟩, hfinj⟩⟩; dsimp only [ffun]
      by_cases h1 : x₁ = w₀
      · subst h1; simp only [↓reduceDIte, h12.ne.symm]; exact (hyadj x₂ h12).symm
      · by_cases h2 : x₂ = w₀
        · subst h2; simp only [h1, ↓reduceDIte]; exact hyadj x₁ h12.symm
        · simp only [h1, ↓reduceDIte, h2]
          exact f'.toHom.map_rel (show F'.Adj ⟨x₁, Set.mem_compl_singleton_iff.mpr h1⟩
            ⟨x₂, Set.mem_compl_singleton_iff.mpr h2⟩ from h12)

/-- **Greedy forest Turán bound**: for any finite acyclic graph `F : SimpleGraph W` with
`2 ≤ Fintype.card W`, every `F`-free finite simple graph `G : SimpleGraph V` has at most
`(Fintype.card W - 2) * Fintype.card V` edges. -/
theorem IsAcyclic.card_edgeFinset_le_of_free {W V : Type*} [Fintype W] [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hF : F.IsAcyclic) (hW : 2 ≤ Fintype.card W) (hfree : F.Free G) :
    G.edgeFinset.card ≤ (Fintype.card W - 2) * Fintype.card V := by
  by_contra hlt; push Not at hlt
  obtain ⟨S, hSne, hmin⟩ := exists_induce_minDegree_ge_of_card_edgeFinset_gt hlt
  have hSne' : Nonempty S := S.nonempty_coe_sort.mpr hSne
  exact hfree ((hF.isContained_of_minDegree_le fun v ↦ by
    have h1 := hmin.trans ((G.induce (S : Set V)).minDegree_le_degree v); omega).trans
    ⟨Copy.induce G (S : Set V)⟩)

/-- Upper bound on the Turán extremal number of any finite acyclic graph `F` on at least `2`
vertices: `extremalNumber n F ≤ (Fintype.card W - 2) * n`. -/
theorem extremalNumber_le_of_isAcyclic {W : Type*} [Fintype W] (n : ℕ)
    {F : SimpleGraph W} (hF : F.IsAcyclic) (hW : 2 ≤ Fintype.card W) :
    extremalNumber n F ≤ (Fintype.card W - 2) * n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  exact fun G _ hfree ↦ by simpa [Fintype.card_fin] using hF.card_edgeFinset_le_of_free hW hfree

end ForestTuran

/-! ### 2. Bounded-Degree Connected Tree-Component Decomposition -/

section TreeComponentDecomp

private lemma mem_support_target_of_walk_mem_bridgeReachSet {V : Type*} {T : SimpleGraph V}
    {x y : V} : ∀ {a b : V} (q : T.Walk a b),
      a ∈ T.bridgeReachSet x y → b ∉ T.bridgeReachSet x y → y ∈ q.support
  | _, _, .nil, ha, hb => (hb ha).elim
  | _, _, .cons (v := m) hadj q, ha, hb => by
    by_cases hmid : m ∈ T.bridgeReachSet x y
    · exact List.mem_cons_of_mem _ (mem_support_target_of_walk_mem_bridgeReachSet q hmid hb)
    · obtain ⟨-, rfl⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj ha hmid hadj
      exact List.mem_cons_of_mem _ q.start_mem_support

private lemma sector_eq_bridgeReachSet_of_isChild {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {o p c : V} (hc : hT.IsChild o p c) :
    hT.sector o c = T.bridgeReachSet c p := by
  classical
  have ho_p : o ∈ T.bridgeReachSet p c := by
    rw [mem_bridgeReachSet]
    refine (reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath o p, fun he ↦ ?_⟩).symm
    exact hc.ne (hT.isAncestor_antisymm hc.isAncestor (Walk.snd_mem_support_of_mem_edges _ he))
  have hbr : T.IsBridge s(p, c) := hT.isBridge_of_adj hc.adj
  ext x; rw [IsTree.mem_sector_iff]; constructor
  · intro hcx; by_contra hx_not
    have hbr' : T.IsBridge s(c, p) := by rwa [Sym2.eq_swap]
    have hx_p : x ∈ T.bridgeReachSet p c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr' x).mpr hx_not
    have hconcat : hT.uniquePath o x =
        ((hT.uniquePath o p).concat hc.adj).append (hT.uniquePath c x) := by
      rw [← hT.isAcyclic.path_concat (hT.uniquePath_isPath o p) (hT.uniquePath_isPath o c)
        hc.adj hc.isAncestor, hT.uniquePath_append_of_mem_support hcx]
    apply hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet (hT.uniquePath_isPath o x) ho_p hx_p
    rw [hconcat, Walk.edges_append, List.mem_append]; exact Or.inl (by simp)
  · intro hx_c
    exact mem_support_target_of_walk_mem_bridgeReachSet (hT.uniquePath o x) ho_p
      (Set.disjoint_right.mp hbr.disjoint_bridgeReachSet hx_c)

/-- **Bounded-degree subtree peeling**: in a finite tree `T` with maximum degree at most `d ≥ 1`
and `s * d < Fintype.card V` (`1 ≤ s`), there exists `S : Finset V` with `s ≤ S.card ≤ s * d`
such that `T.induce (S : Set V)` is connected and `T.induce (S : Set V)ᶜ` is a tree. -/
theorem IsTree.exists_connected_induce_isTree_compl {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {d s : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v : V, T.degree v ≤ d) (hs : 1 ≤ s) (hlt : s * d < Fintype.card V) :
    ∃ S : Finset V, s ≤ S.card ∧ S.card ≤ s * d ∧
      (T.induce (S : Set V)).Connected ∧ (T.induce (S : Set V)ᶜ).IsTree := by
  classical
  obtain ⟨o⟩ := hT.connected.nonempty
  let sec : V → Finset V := fun u ↦ (hT.sector o u).toFinset
  have hsec_eq : ∀ u : V, sec u = insert u ((hT.childrenFinset o u).biUnion sec) := fun u ↦ by
    ext x; simp only [sec, Set.mem_toFinset, mem_insert, mem_biUnion, IsTree.mem_childrenFinset_iff]
    rw [hT.sector_eq_insert_biUnion_children o u]; simp [IsTree.mem_children_iff]
  have hsec_card : ∀ u : V, (sec u).card = 1 + ∑ c ∈ hT.childrenFinset o u, (sec c).card := by
    intro u
    have hu_not : u ∉ (hT.childrenFinset o u).biUnion sec := by
      simp only [mem_biUnion, IsTree.mem_childrenFinset_iff, sec, Set.mem_toFinset]
      rintro ⟨c, hc, huc⟩; exact hT.notMem_sector_of_isChild hc huc
    have hdisj : (hT.childrenFinset o u : Set V).PairwiseDisjoint sec := fun c₁ hc₁ c₂ hc₂ hne ↦ by
      rw [Function.onFun, ← Finset.disjoint_coe]
      simp only [Finset.mem_coe, IsTree.mem_childrenFinset_iff] at hc₁ hc₂
      simpa [sec] using hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne
    rw [hsec_eq u, Finset.card_insert_of_notMem hu_not, Finset.card_biUnion hdisj, add_comm]
  have hsec_o : (sec o).card = Fintype.card V := by
    have : sec o = Finset.univ := by ext x; simp [sec]
    rw [this, Finset.card_univ]
  obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun u ↦ s ≤ (sec u).card) (fun w ↦ (sec w).card)
    ⟨o, mem_filter.mpr ⟨mem_univ o, (Nat.le_mul_of_pos_right s hd).trans (by omega)⟩⟩
  have hu_ge : s ≤ (sec u).card := (mem_filter.mp hu_mem).2
  have hc_lt : ∀ c ∈ hT.childrenFinset o u, (sec c).card ≤ s - 1 := fun c hc ↦ by
    have hle := Finset.single_le_sum (f := fun x ↦ (sec x).card) (fun _ _ ↦ Nat.zero_le _) hc
    have hlt_u : (sec c).card < (sec u).card := by rw [hsec_card u]; omega
    by_contra hge; have := hu_min c (mem_filter.mpr ⟨mem_univ c, by omega⟩); omega
  have hu_ne_o : u ≠ o := fun huo ↦ by
    rw [huo] at hc_lt
    have hch_le : (hT.childrenFinset o o).card ≤ d :=
      (Finset.card_le_card fun c hc ↦ (mem_neighborFinset _ _ _).mpr
        (hT.children_subset_neighborSet o o ((IsTree.mem_childrenFinset_iff hT).mp hc))).trans
        (by rw [T.card_neighborFinset_eq_degree]; exact hdeg o)
    have hsum_le : ∑ c ∈ hT.childrenFinset o o, (sec c).card ≤ d * (s - 1) :=
      (Finset.sum_le_sum hc_lt).trans (by simpa using Nat.mul_le_mul_right (s - 1) hch_le)
    have hle_sd : 1 + d * (s - 1) ≤ s * d := by zify [hd, hs]; nlinarith
    have := hsec_card o; omega
  let p : V := hT.treeParent o u; have hc : hT.IsChild o p u := hT.isChild_treeParent hu_ne_o
  have hch_le : (hT.childrenFinset o u).card ≤ d - 1 := by
    have hp_not_ch : p ∉ hT.childrenFinset o u := fun hmem ↦ by
      have h1 := ((IsTree.mem_childrenFinset_iff hT).mp hmem).vertexLength_eq
      have h2 := hT.vertexLength_treeParent_add_one hu_ne_o
      change T.vertexLength o p + 1 = T.vertexLength o u at h2; omega
    have h1 := Finset.card_le_card (fun c hc_mem ↦ mem_erase.mpr ⟨fun hcp ↦ hp_not_ch
      (hcp ▸ hc_mem), (mem_neighborFinset _ _ _).mpr (hT.children_subset_neighborSet o u
      ((IsTree.mem_childrenFinset_iff hT).mp hc_mem))⟩ : hT.childrenFinset o u ⊆
        (T.neighborFinset u).erase p)
    rw [Finset.card_erase_of_mem ((mem_neighborFinset T u p).mpr hc.adj.symm),
      T.card_neighborFinset_eq_degree] at h1; exact h1.trans (Nat.sub_le_sub_right (hdeg u) 1)
  have hu_le : (sec u).card ≤ s * d := by
    have hsum_le : ∑ c ∈ hT.childrenFinset o u, (sec c).card ≤ (d - 1) * (s - 1) :=
      (Finset.sum_le_sum hc_lt).trans (by simpa using Nat.mul_le_mul_right (s - 1) hch_le)
    have h1 : (d - 1) * (s - 1) + 1 ≤ d * s := by zify [hd, hs]; nlinarith
    have := hsec_card u; rw [mul_comm s d]; omega
  have hset_eq : (sec u : Set V) = T.bridgeReachSet u p := by
    have : (sec u : Set V) = hT.sector o u := by simp [sec]
    rw [this, sector_eq_bridgeReachSet_of_isChild hT hc]
  have hcompl_eq : (sec u : Set V)ᶜ = T.bridgeReachSet p u := by
    rw [hset_eq]
    exact hT.connected.preconnected.compl_bridgeReachSet (hT.isBridge_of_adj hc.adj.symm)
  exact ⟨sec u, hu_ge, hu_le, hset_eq ▸ T.connected_induce_bridgeReachSet u p,
    hcompl_eq ▸ hT.isTree_induce_bridgeReachSet p u⟩

private lemma connected_induce_map_subtype {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {S : Finset U} (hconn : ((G.induce (U : Set V)).induce (S : Set U)).Connected) :
    (G.induce ((S.map (Function.Embedding.subtype _) : Finset V) : Set V)).Connected := by
  have hmem : ∀ {y : V}, y ∈ ((S.map (Function.Embedding.subtype _) : Finset V) : Set V) →
      ∃ hy : y ∈ U, ⟨y, hy⟩ ∈ S := fun hy ↦ by simpa [Finset.mem_coe, Finset.mem_map] using hy
  exact Iso.connected_iff
    { toFun := fun x ↦ ⟨x.val.val, by simp⟩
      invFun := fun y ↦ ⟨⟨y.val, (hmem y.property).1⟩, (hmem y.property).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } |>.mp hconn

private lemma exists_pairwise_disjoint_connected_induce_of_isTree (q : ℕ) :
    ∀ {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → ∀ {d s : ℕ}, 1 ≤ d → (∀ v : V, T.degree v ≤ d) → 1 ≤ s →
        q * (s * d) ≤ Fintype.card V →
        ∃ S : Fin q → Finset V, Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
          ∀ i : Fin q,
            s ≤ (S i).card ∧ (S i).card ≤ s * d ∧ (T.induce (S i : Set V)).Connected := by
  induction q with
  | zero => intro V _ T _ _ d s _ _ _ _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ q' ih =>
    intro V _ T _ hT d s hd hdeg hs hq; classical
    by_cases hfull : q' = 0 ∧ Fintype.card V = s * d
    · rcases hfull with ⟨rfl, hcard⟩
      refine ⟨fun _ ↦ Finset.univ, fun i j hij ↦ (hij (Fin.ext (by omega))).elim, fun _ ↦ ⟨?_,
        by rw [Finset.card_univ, hcard],
        by rw [Finset.coe_univ]; exact T.induceUnivIso.symm.connected_iff.mp hT.connected⟩⟩
      rw [Finset.card_univ, hcard]; exact Nat.le_mul_of_pos_right s hd
    · have hlt : s * d < Fintype.card V := by
        by_cases hq0 : q' = 0
        · subst hq0; omega
        · have := Nat.mul_le_mul_right (s * d) (show 2 ≤ q' + 1 by omega)
          have hsd_pos : 0 < s * d := Nat.mul_pos hs hd; omega
      obtain ⟨S₀, hS₀_ge, hS₀_le, hS₀_conn, hT'_tree⟩ :=
        hT.exists_connected_induce_isTree_compl hd hdeg hs hlt
      let U : Finset V := S₀ᶜ; let T' : SimpleGraph U := T.induce (U : Set V)
      have hT'_iso : T' ≃g T.induce (S₀ : Set V)ᶜ :=
        { toFun := fun v ↦ ⟨v.val, Finset.mem_compl.mp v.property⟩
          invFun := fun v ↦ ⟨v.val, Finset.mem_compl.mpr v.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      have hU_card : q' * (s * d) ≤ Fintype.card U := by
        have h1 : S₀.card + U.card = Fintype.card V := Finset.card_add_card_compl S₀
        rw [Fintype.card_coe]; have hq' : (q' + 1) * (s * d) = q' * (s * d) + s * d := by ring
        omega
      obtain ⟨S', hS'_disj, hS'_prop⟩ := ih (hT'_iso.isTree_iff.mpr hT'_tree) hd
        (fun v ↦ ((Embedding.induce (U : Set V)).toCopy.degree_le v).trans (hdeg v.val)) hs hU_card
      let lift : Fin q' → Finset V := fun j ↦ (S' j).map (Function.Embedding.subtype _)
      let S : Fin (q' + 1) → Finset V := Fin.cases S₀ lift
      have hdisj_lift : ∀ j x, x ∈ S₀ → x ∈ lift j → False := fun j x hx₀ hxl ↦ by
        simp only [lift, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right] at hxl; exact (Finset.mem_compl.mp hxl.1) hx₀
      refine ⟨S, fun i j hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_, fun i ↦ ?_⟩
      · cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact hij rfl | succ j => exact hdisj_lift j x hxi hxj
        | succ i => cases j using Fin.cases with
          | zero => exact hdisj_lift i x hxj hxi
          | succ j =>
            simp only [S, Fin.cases_succ, lift, Finset.mem_map, Function.Embedding.coe_subtype,
              Subtype.exists, exists_and_right, exists_eq_right] at hxi hxj
            obtain ⟨_, hxi'⟩ := hxi; obtain ⟨_, hxj'⟩ := hxj
            exact Finset.disjoint_left.mp (hS'_disj (fun h ↦ hij (congrArg Fin.succ h))) hxi' hxj'
      · cases i using Fin.cases with
        | zero => exact ⟨hS₀_ge, hS₀_le, hS₀_conn⟩
        | succ j => exact ⟨by simpa [S, lift] using (hS'_prop j).1,
            by simpa [S, lift] using (hS'_prop j).2.1,
            connected_induce_map_subtype (hS'_prop j).2.2⟩

/-- **Bounded-degree connected component decomposition**: on any connected finite simple graph `G`
with `∀ v : V, G.degree v ≤ d` (`1 ≤ d`), if `q * (s * d) ≤ Fintype.card V` (`1 ≤ s`), then
there exist `q` pairwise disjoint finsets `S : Fin q → Finset V` such that every `S i` satisfies
`s ≤ (S i).card ≤ s * d` and induces a connected subgraph `(G.induce (S i : Set V)).Connected`. -/
theorem exists_pairwise_disjoint_connected_induce_of_degree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {d s q : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ d) (hs : 1 ≤ s)
    (hq : q * (s * d) ≤ Fintype.card V) :
    ∃ S : Fin q → Finset V, Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      ∀ i : Fin q, s ≤ (S i).card ∧ (S i).card ≤ s * d ∧ (G.induce (S i : Set V)).Connected := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  obtain ⟨S, hdisj, hS⟩ := exists_pairwise_disjoint_connected_induce_of_isTree q hT hd
    (fun v ↦ ((Copy.ofLE T G hTG).degree_le v).trans (hdeg v)) hs hq
  exact ⟨S, hdisj, fun i ↦ ⟨(hS i).1, (hS i).2.1, (hS i).2.2.mono fun _ _ hadj ↦ hTG hadj⟩⟩

end TreeComponentDecomp

/-! ### 3. Erdős–Gallai Matching Extremal Theorem via Gallai–Edmonds -/

section ErdosGallaiMatching

private lemma card_edgeFinset_bot_eq {W : Type*} (h : Fintype (⊥ : SimpleGraph W).edgeSet) :
    (@edgeFinset _ (⊥ : SimpleGraph W) h).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun e he ↦ by induction e using Sym2.ind; rw [mem_edgeFinset] at he; exact he

/-- A simple graph `G` contains a copy of `m` vertex-disjoint edges
`sigmaGraph (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin 2)))` if and only if `G` has a matching of
size `m`. -/
theorem isContained_matchingGraph_iff_hasMatchingOfSize {V : Type*} {G : SimpleGraph V} (m : ℕ) :
    sigmaGraph (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin 2))) ⊑ G ↔ G.HasMatchingOfSize m := by
  classical
  constructor
  · rintro ⟨f⟩; let e : Fin m → Sym2 V := fun i ↦ s(f ⟨i, 0⟩, f ⟨i, 1⟩)
    have he_inj : Function.Injective e := fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Sigma.fst (f.injective h1)
    refine ⟨Finset.univ.image e, ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact f.toHom.map_rel
        ((sigmaGraph_adj_mk_mk (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin 2))) 0 1).mpr (by decide))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₁)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₂)
      have hij : i ≠ j := fun h ↦ hne (congrArg e h)
      rw [Set.disjoint_left]; intro w hw₁ hw₂
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
        exact hij (congrArg Sigma.fst (f.injective h))
    · rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
  · rw [hasMatchingOfSize_iff]; rintro ⟨M, hM, hcard⟩
    let eqv : Fin m ≃ M := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    have hex : ∀ i : Fin m, ∃ a b : V, (eqv i).val = s(a, b) ∧ G.Adj a b := fun i ↦ by
      obtain ⟨x, hx⟩ := eqv i; induction x using Sym2.ind with | _ a b => exact ⟨a, b, rfl, hM.1 hx⟩
    choose u v huv_eq huv_adj using hex
    let ffun : (Σ _ : Fin m, Fin 2) → V := fun x ↦ if x.2 = 0 then u x.1 else v x.1
    have hfinj : Function.Injective ffun := by
      rintro ⟨i, a⟩ ⟨j, b⟩ heq; by_cases hij : i = j
      · subst hij; have hne_uv : u i ≠ v i := (huv_adj i).ne
        fin_cases a <;> fin_cases b <;> simp only [ffun] at heq
        · rfl
        · exact (hne_uv heq).elim
        · exact (hne_uv heq.symm).elim
        · rfl
      · have hdisj :=
          hM.2 (eqv i).property (eqv j).property (fun h ↦ hij (eqv.injective (Subtype.ext h)))
        have ha : ffun ⟨i, a⟩ ∈ ((eqv i).val : Set V) := by
          rw [huv_eq i]; fin_cases a <;> simp [ffun]
        have hb : ffun ⟨j, b⟩ ∈ ((eqv j).val : Set V) := by
          rw [huv_eq j]; fin_cases b <;> simp [ffun]
        exact absurd (heq ▸ hb) (Set.disjoint_left.mp hdisj ha)
    refine ⟨⟨⟨ffun, ?_⟩, hfinj⟩⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hEq, hadj⟩; dsimp only at hEq hadj; subst hEq
    fin_cases a <;> fin_cases b
    · exact False.elim ((⊤ : SimpleGraph (Fin 2)).irrefl hadj)
    · simpa [ffun] using huv_adj i
    · simpa [ffun] using (huv_adj i).symm
    · exact False.elim ((⊤ : SimpleGraph (Fin 2)).irrefl hadj)

/-- A graph `G` is `(k + 1) K₂`-free if and only if it has no matching of size `k + 1`. -/
theorem free_matchingGraph_iff_not_hasMatchingOfSize {V : Type*} {G : SimpleGraph V} (k : ℕ) :
    (sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))).Free G ↔
      ¬ G.HasMatchingOfSize (k + 1) :=
  (isContained_matchingGraph_iff_hasMatchingOfSize (k + 1)).not

/-- Exact edge count of `(⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))`. -/
theorem card_edgeFinset_join_top_bot (k m : ℕ) :
    ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))).edgeFinset.card =
      k * m + k.choose 2 := by
  rw [card_edgeFinset_join, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_bot_eq, Fintype.card_fin, Fintype.card_fin]; ring

/-- The join `(⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))` admits no matching of
size `k + 1`. -/
theorem not_hasMatchingOfSize_join_top_bot (k m : ℕ) :
    ¬ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin m))).HasMatchingOfSize (k + 1) := by
  classical
  rw [hasMatchingOfSize_iff]; rintro ⟨M, hM, hcard⟩
  have hhas : ∀ e ∈ M, ∃ x : Fin k, Sum.inl x ∈ e := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    have hadj := hM.1 he; rcases u with a | a <;> rcases v with b | b
    · exact ⟨a, Sym2.mem_mk_left _ _⟩
    · exact ⟨a, Sym2.mem_mk_left _ _⟩
    · exact ⟨b, Sym2.mem_mk_right _ _⟩
    · simp at hadj
  let pick : M → Fin k := fun e ↦ Classical.choose (hhas e.val e.property)
  have hpick_mem : ∀ e : M, Sum.inl (pick e) ∈ (e.val : Sym2 (Fin k ⊕ Fin m)) :=
    fun e ↦ Classical.choose_spec (hhas e.val e.property)
  have hle := Fintype.card_le_of_injective pick fun e₁ e₂ heq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hM.2 e₁.property e₂.property (fun h ↦ hne (Subtype.ext h)))
      (hpick_mem e₁) (heq ▸ hpick_mem e₂)
  simp only [Fintype.card_coe, Fintype.card_fin, hcard] at hle; omega

/-- The disjoint union `(⊤ : SimpleGraph (Fin (2 * k + 1))) ⊕g (⊥ : SimpleGraph (Fin m))` admits
no matching of size `k + 1`. -/
theorem not_hasMatchingOfSize_sum_top_bot (k m : ℕ) :
    ¬ ((⊤ : SimpleGraph (Fin (2 * k + 1))) ⊕g (⊥ : SimpleGraph (Fin m))).HasMatchingOfSize
      (k + 1) := by
  classical
  rw [hasMatchingOfSize_iff]; rintro ⟨M, hM, hcard⟩
  have hsub : edgeMatchingVerts M ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
    obtain ⟨e, heM, hxe⟩ := mem_edgeMatchingVerts_iff.mp hx
    induction e using Sym2.ind with | _ u v =>
    have hadj := hM.1 heM; rcases u with a | a <;> rcases v with b | b
    · rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    all_goals simp at hadj
  have hcard1 : (edgeMatchingVerts M).card = 2 * (k + 1) := by rw [hM.card_edgeMatchingVerts, hcard]
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin] at hcard2; omega

private lemma not_hasMatchingOfSize_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} (h : ¬ H.HasMatchingOfSize m) : ¬ G.HasMatchingOfSize m := by
  intro hhas; cases m with
  | zero => exact h ⟨∅, ⟨fun _ hm ↦ False.elim (by simp at hm),
      fun _ hm ↦ False.elim (by simp at hm)⟩, Finset.card_empty⟩
  | succ k => exact h ((isContained_matchingGraph_iff_hasMatchingOfSize (k + 1)).mp
      ((isContained_congr_right e).mp
        ((isContained_matchingGraph_iff_hasMatchingOfSize (k + 1)).mpr hhas)))

private def geEnvelope (k n a : ℕ) : ℕ :=
  a.choose 2 + a * (n - a) + (2 * (k - a) + 1).choose 2

private lemma two_mul_choose_two_int (m : ℕ) :
    (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  cases m with | zero => simp | succ m => zify [show 1 ≤ m + 1 by omega] at h ⊢; exact h

private lemma geEnvelope_identity {k n a : ℕ} (hak : a ≤ k) (hkn : k ≤ n) :
    2 * k * geEnvelope k n a + 3 * a * k * (k - a) =
      (k - a) * (2 * geEnvelope k n 0) + a * (2 * geEnvelope k n k) := by
  have han : a ≤ n := hak.trans hkn
  have h0 : geEnvelope k n 0 = (2 * k + 1).choose 2 := by simp [geEnvelope]
  have hk : geEnvelope k n k = k * (n - k) + k.choose 2 := by simp [geEnvelope, add_comm]
  rw [h0, hk]
  have hc1 := two_mul_choose_two_int a; have hc2 := two_mul_choose_two_int (2 * (k - a) + 1)
  have hc3 := two_mul_choose_two_int (2 * k + 1); have hc4 := two_mul_choose_two_int k
  push_cast at hc3 hc4; zify [hak, hkn, han] at hc2 ⊢
  dsimp only [geEnvelope]; push_cast [hak, hkn, han]
  linear_combination (k : ℤ) * hc1 + (k : ℤ) * hc2 - ((k : ℤ) - a) * hc3 - (a : ℤ) * hc4

private lemma geEnvelope_diff {k n : ℕ} (hkn : k ≤ n) :
    (2 : ℤ) * (geEnvelope k n k : ℤ) - (2 : ℤ) * (geEnvelope k n 0 : ℤ) =
      (k : ℤ) * ((2 : ℤ) * n - 5 * k - 3) := by
  have h0 : geEnvelope k n 0 = (2 * k + 1).choose 2 := by simp [geEnvelope]
  have hk : geEnvelope k n k = k * (n - k) + k.choose 2 := by simp [geEnvelope, add_comm]
  rw [h0, hk]; have hc3 := two_mul_choose_two_int (2 * k + 1); have hc4 := two_mul_choose_two_int k
  push_cast [hkn] at hc3 hc4 ⊢; linarith

private lemma geEnvelope_le_max {k n a : ℕ} (hak : a ≤ k) (hkn : k ≤ n) :
    geEnvelope k n a ≤ max ((2 * k + 1).choose 2) (k * (n - k) + k.choose 2) := by
  by_cases hk0 : k = 0
  · subst hk0; have ha0 : a = 0 := by omega
    subst ha0; simp [geEnvelope]
  · have hid := geEnvelope_identity hak hkn
    have h0 : geEnvelope k n 0 = (2 * k + 1).choose 2 := by simp [geEnvelope]
    have hk : geEnvelope k n k = k * (n - k) + k.choose 2 := by simp [geEnvelope, add_comm]
    set M := max ((2 * k + 1).choose 2) (k * (n - k) + k.choose 2)
    have h1 : 2 * geEnvelope k n 0 ≤ 2 * M := by rw [h0]; gcongr; exact le_max_left _ _
    have h2 : 2 * geEnvelope k n k ≤ 2 * M := by rw [hk]; gcongr; exact le_max_right _ _
    have hbound := Nat.add_le_add (Nat.mul_le_mul_left (k - a) h1) (Nat.mul_le_mul_left a h2)
    have hsum : (k - a) * (2 * M) + a * (2 * M) = 2 * k * M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hak]; ring
    exact Nat.le_of_mul_le_mul_left (by omega : 2 * k * geEnvelope k n a ≤ 2 * k * M) (by omega)

private lemma geEnvelope_lt_of_lt {k n a : ℕ} (h1k : 1 ≤ k) (hkn : k ≤ n)
    (hlarge : 5 * k + 3 < 2 * n) (hak : a < k) :
    geEnvelope k n a < k * (n - k) + k.choose 2 := by
  have hdiff := geEnvelope_diff hkn
  have h0_lt : geEnvelope k n 0 < geEnvelope k n k := by
    have := mul_pos (by exact_mod_cast h1k : (0 : ℤ) < k) (by omega : (0 : ℤ) < 2 * n - 5 * k - 3)
    omega
  have hk_eq : geEnvelope k n k = k * (n - k) + k.choose 2 := by simp [geEnvelope, add_comm]
  rw [← hk_eq]; by_cases ha0 : a = 0
  · subst ha0; exact h0_lt
  · have hid := geEnvelope_identity hak.le hkn
    have h3 : 0 < 3 * a * k * (k - a) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero ha0)) h1k) (by omega)
    have hbound : (k - a) * (2 * geEnvelope k n 0) + a * (2 * geEnvelope k n k) ≤
        (k - a) * (2 * geEnvelope k n k) + a * (2 * geEnvelope k n k) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (k - a) (Nat.mul_le_mul_left 2 h0_lt.le)) _
    have hsum : (k - a) * (2 * geEnvelope k n k) + a * (2 * geEnvelope k n k) =
        2 * k * geEnvelope k n k := by rw [← Nat.add_mul, Nat.sub_add_cancel hak.le]; ring
    exact Nat.lt_of_mul_lt_mul_left (by omega : 2 * k * geEnvelope k n a < 2 * k * geEnvelope k n k)

private lemma choose_two_lt_of_lt_of_two_le {a b : ℕ} (hab : a < b) (hb : 2 ≤ b) :
    a.choose 2 < b.choose 2 := by
  have h1 : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
  have h2 : 2 * b.choose 2 = b * (b - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd
  have hmul1 : a * (a - 1) ≤ (b - 1) * (b - 1 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hmul2 : (b - 1) * (b - 1 - 1) < b * (b - 1) := by
    cases b with | zero => omega | succ b' =>
      cases b' with | zero => omega | succ b'' => simp only [Nat.add_sub_cancel]; nlinarith
  omega

private lemma choose_two_mono {a b : ℕ} (hab : a ≤ b) : a.choose 2 ≤ b.choose 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases hb : 2 ≤ b
    · exact (choose_two_lt_of_lt_of_two_le hlt hb).le
    · have ha0 : a = 0 := by omega
      have hb1 : b = 1 := by omega
      subst ha0; subst hb1; simp

private lemma gallaiEdmonds_counts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hno : ¬ G.HasMatchingOfSize (k + 1)) :
    let D := G.gallaiEdmondsD Finset.univ; let A := G.gallaiEdmondsA Finset.univ
    let Comps := G.gallaiEdmondsComps Finset.univ; let C := Finset.univ \ (D ∪ A)
    let r := ∑ K ∈ Comps, (K.card / 2)
    G.maxMatchingSize ≤ k ∧ Fintype.card V = D.card + A.card + C.card ∧
    D.card = Comps.card + 2 * r ∧ C.card = 2 * (C.card / 2) ∧
    G.maxMatchingSize = A.card + C.card / 2 + r := by
  intro D A Comps C r
  have hs_le : G.maxMatchingSize ≤ k := by
    contrapose! hno; exact hasMatchingOfSize_iff_le_maxMatchingSize.mpr hno
  obtain ⟨hodd, hform⟩ := G.gallai_edmonds_structure Finset.univ
  obtain ⟨_, _, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  have hcardV : Fintype.card V = D.card + A.card + C.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D ∪ A))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisjDA] at h1
    dsimp only [D, A, C] at h1 ⊢; omega
  have hcardD_split : D.card = Comps.card + 2 * r := by
    have hD : D.card = ∑ K ∈ Comps, K.card := by
      dsimp only [D, Comps]; change (G.gallaiEdmondsD Finset.univ).card =
        ∑ K ∈ G.gallaiEdmondsComps Finset.univ, id K.card
      rw [← hCun, Finset.card_biUnion hCdisj]; rfl
    rw [hD, Finset.mul_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K hK ↦ by obtain ⟨m, hm⟩ := hodd K hK; omega
  have hmatched : 2 * G.maxMatchingSize = C.card + 2 * A.card + 2 * r := by
    rw [G.two_mul_maxMatchingSize_eq_maxMatchedOn, Finset.card_univ] at *
    dsimp only [D, A, Comps, C, r] at hcardV hcardD_split hform ⊢; omega
  exact ⟨hs_le, hcardV, hcardD_split, by omega, by omega⟩

private lemma gallaiEdmonds_edge_bound_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hn : 2 * k + 1 ≤ Fintype.card V) (hno : ¬ G.HasMatchingOfSize (k + 1)) :
    let A := G.gallaiEdmondsA Finset.univ
    A.card ≤ k ∧ G.edgeFinset.card ≤ geEnvelope k (Fintype.card V) A.card ∧
      (G.edgeFinset.card = geEnvelope k (Fintype.card V) A.card →
        Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ A) = ∅) := by
  classical
  let D := G.gallaiEdmondsD Finset.univ; let A := G.gallaiEdmondsA Finset.univ
  let Comps := G.gallaiEdmondsComps Finset.univ; let C := Finset.univ \ (D ∪ A)
  let r := ∑ K ∈ Comps, (K.card / 2)
  obtain ⟨hs_le, hcardV, hcardD_split, hCeven, hs_eq⟩ := gallaiEdmonds_counts hno
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  have ha_le : A.card ≤ k := by dsimp only [A, D, Comps, C, r] at hs_eq ⊢; omega
  have hComps_pos : 1 ≤ Comps.card := by
    dsimp only [D, A, Comps, C, r] at hcardV hcardD_split hs_eq ⊢; omega
  have hno_cross_C : ∀ u ∈ C, ∀ K ∈ Comps, ∀ v ∈ K, ¬ G.Adj u v := fun u hu K hK v hv hadj ↦
    let hu_da := Finset.mem_sdiff.mp hu
    hu_da.2 (Finset.mem_union_right D (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ u,
      fun h ↦ hu_da.2 (Finset.mem_union_left A h), v, (hCbasic K hK).2.1 hv, hadj.symm⟩))
  have hdisj_KC : ∀ K ∈ Comps, Disjoint K C := fun K hK ↦ Finset.disjoint_left.mpr
    fun x hxK hxC ↦ (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left A ((hCbasic K hK).2.1 hxK))
  let ι := {K : Finset V // K ∈ Comps} ⊕ { _u : Unit // C.Nonempty }
  let P : ι → Finset V := Sum.elim Subtype.val (fun _ ↦ C)
  have hP_sep : G.IsSeparatedComplementPartition A P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨K, hK⟩ | ⟨_, _⟩)
      · exact Finset.disjoint_left.mpr fun x hxA hxK ↦
          Finset.disjoint_left.mp hdisjDA ((hCbasic K hK).2.1 hxK) hxA
      · exact Finset.disjoint_left.mpr fun x hxA hxC ↦
          (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_right D hxA)
    · rintro (⟨K₁, hK₁⟩ | ⟨⟨⟩, _⟩) (⟨K₂, hK₂⟩ | ⟨⟨⟩, _⟩) hne
      · exact hCdisj hK₁ hK₂ (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h)))
      · exact hdisj_KC K₁ hK₁
      · exact (hdisj_KC K₂ hK₂).symm
      · exact (hne rfl).elim
    · ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · by_cases hxD : x ∈ D
        · right; dsimp only [D, Comps] at hxD ⊢; rw [← hCun] at hxD
          obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxD; exact ⟨Sum.inl ⟨K, hK⟩, hxK⟩
        · have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxD, hxA]⟩
          exact Or.inr ⟨Sum.inr ⟨(), ⟨x, hxC⟩⟩, hxC⟩
    · rintro (⟨K₁, hK₁⟩ | ⟨⟨⟩, _⟩) (⟨K₂, hK₂⟩ | ⟨⟨⟩, _⟩) hne u hu v hv hadj
      · exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ (fun h ↦ hne
          (congrArg Sum.inl (Subtype.ext h)))) (hCclosed K₁ hK₁ u hu v
          ((hCbasic K₂ hK₂).2.1 hv) hadj) hv
      · exact hno_cross_C v hv K₁ hK₁ u hu hadj.symm
      · exact hno_cross_C u hu K₂ hK₂ v hv hadj
      · exact (hne rfl).elim
  let t : ℕ := Fintype.card ι
  have ht_eq : t = Comps.card + if C.Nonempty then 1 else 0 := by
    simp only [t, ι, Fintype.card_sum, Fintype.card_coe]; congr 1
    by_cases hC : C.Nonempty <;> simp [hC]
  have ht1 : 1 ≤ t := by rw [ht_eq]; exact hComps_pos.trans (Nat.le_add_right _ _)
  have : NeZero t := ⟨by omega⟩
  let eι : Fin t ≃ ι := (Fintype.equivFin ι).symm
  have hle_ejc := (hP_sep.comp_equiv eι).card_edgeFinset_le_extremalJoinClique (p := 1) fun i ↦ by
    rcases he : eι i with ⟨K, hK⟩ | ⟨_, hC⟩
    · change 1 ≤ (P (eι i)).card; rw [he]; exact Finset.one_le_card.mpr (hCbasic K hK).1
    · change 1 ≤ (P (eι i)).card; rw [he]; exact Finset.one_le_card.mpr hC
  rw [card_edgeFinset_extremalJoinClique] at hle_ejc
  simp only [one_mul, mul_one, show Nat.choose 1 2 = 0 by decide, mul_zero, add_zero] at hle_ejc
  have ht_le : t - 1 ≤ Fintype.card V - A.card := by
    dsimp only [D, A, Comps, C, r] at hcardV hcardD_split ht_eq ⊢
    split_ifs at ht_eq with hC
    · have := Finset.card_pos.mpr hC; omega
    · omega
  rw [Nat.sub_add_cancel ht_le] at hle_ejc; dsimp only [A, D, Comps, C, r] at *
  by_cases hCne :
      (Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ G.gallaiEdmondsA Finset.univ)).Nonempty
  · simp only [hCne, ↓reduceIte] at ht_eq
    have hC2 : 2 ≤ (Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪
        G.gallaiEdmondsA Finset.univ)).card := by have := Finset.card_pos.mpr hCne; omega
    rw [show Fintype.card V - (G.gallaiEdmondsA Finset.univ).card - (t - 1) =
        2 * (G.maxMatchingSize - (G.gallaiEdmondsA Finset.univ).card) by omega] at hle_ejc
    have hch_lt := choose_two_lt_of_lt_of_two_le (by omega :
      2 * (G.maxMatchingSize - (G.gallaiEdmondsA Finset.univ).card) <
        2 * (k - (G.gallaiEdmondsA Finset.univ).card) + 1) (by omega)
    have hstrict : G.edgeFinset.card <
        geEnvelope k (Fintype.card V) (G.gallaiEdmondsA Finset.univ).card := by
      dsimp only [geEnvelope]; omega
    exact ⟨ha_le, hstrict.le, fun heq ↦ (hstrict.ne heq).elim⟩
  · simp only [hCne, ↓reduceIte, add_zero] at ht_eq
    have hCemp : Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪ G.gallaiEdmondsA Finset.univ) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hCne
    have hC0 : (Finset.univ \ (G.gallaiEdmondsD Finset.univ ∪
        G.gallaiEdmondsA Finset.univ)).card = 0 := Finset.card_eq_zero.mpr hCemp
    rw [show Fintype.card V - (G.gallaiEdmondsA Finset.univ).card - (t - 1) =
        2 * (G.maxMatchingSize - (G.gallaiEdmondsA Finset.univ).card) + 1 by omega] at hle_ejc
    have hch_le := choose_two_mono (by omega :
      2 * (G.maxMatchingSize - (G.gallaiEdmondsA Finset.univ).card) + 1 ≤
        2 * (k - (G.gallaiEdmondsA Finset.univ).card) + 1)
    exact ⟨ha_le, by dsimp only [geEnvelope]; omega, fun _ ↦ hCemp⟩

/-- **Erdős–Gallai matching theorem**: for every `k : ℕ`, if a finite simple graph `G` on
`n = Fintype.card V ≥ 2 * k + 1` vertices has no matching of size `k + 1`, then
`G.edgeFinset.card ≤ max ((2 * k + 1).choose 2) (k * (n - k) + k.choose 2)`. -/
theorem card_edgeFinset_le_of_not_hasMatchingOfSize {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hn : 2 * k + 1 ≤ Fintype.card V) (hno : ¬ G.HasMatchingOfSize (k + 1)) :
    G.edgeFinset.card ≤ max ((2 * k + 1).choose 2) (k * (Fintype.card V - k) + k.choose 2) := by
  classical
  have haux := gallaiEdmonds_edge_bound_aux hn hno
  exact haux.2.1.trans (geEnvelope_le_max haux.1 (by omega))

private lemma card_le_extremalNumber_of_matchingFree_iso {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k n : ℕ} (hcard : Fintype.card W = n)
    (hno : ¬ H.HasMatchingOfSize (k + 1)) :
    H.edgeFinset.card ≤
      extremalNumber n (sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))) := by
  classical
  let e : W ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hiso : H ≃g H.map e.toEmbedding := Iso.map e H
  have hfree : (sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))).Free
      (H.map e.toEmbedding) := (free_matchingGraph_iff_not_hasMatchingOfSize k).mpr
    (not_hasMatchingOfSize_of_iso hiso.symm hno)
  have hle := card_edgeFinset_le_extremalNumber hfree
  rwa [Fintype.card_fin, ← hiso.card_edgeFinset_eq] at hle

/-- Exact Turán extremal number of `(k + 1) K₂` for `2 * k + 1 ≤ n`:
`extremalNumber n (sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))) =`
`max ((2 * k + 1).choose 2) (k * (n - k) + k.choose 2)`. -/
theorem extremalNumber_matchingGraph_eq {k n : ℕ} (hn : 2 * k + 1 ≤ n) :
    extremalNumber n (sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))) =
      max ((2 * k + 1).choose 2) (k * (n - k) + k.choose 2) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    exact fun G _ hfree ↦ by
      rw [free_matchingGraph_iff_not_hasMatchingOfSize] at hfree
      simpa [Fintype.card_fin] using
        card_edgeFinset_le_of_not_hasMatchingOfSize (by rw [Fintype.card_fin]; exact hn) hfree
  · have hle := card_le_extremalNumber_of_matchingFree_iso (n := n)
      ((⊤ : SimpleGraph (Fin (2 * k + 1))) ⊕g (⊥ : SimpleGraph (Fin (n - (2 * k + 1)))))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (not_hasMatchingOfSize_sum_top_bot k _)
    rwa [card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two,
      card_edgeFinset_bot_eq, Fintype.card_fin, add_zero] at hle
  · have hle := card_le_extremalNumber_of_matchingFree_iso (n := n)
      ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (not_hasMatchingOfSize_join_top_bot k (n - k))
    rwa [card_edgeFinset_join_top_bot] at hle

/-- **Large-order Erdős–Gallai matching upper bound**: for `5 * k + 3 < 2 * Fintype.card V`,
every graph `G` with no matching of size `k + 1` has at most
`k * (Fintype.card V - k) + k.choose 2` edges. -/
theorem card_edgeFinset_le_of_not_hasMatchingOfSize_large {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hn : 5 * k + 3 < 2 * Fintype.card V) (hno : ¬ G.HasMatchingOfSize (k + 1)) :
    G.edgeFinset.card ≤ k * (Fintype.card V - k) + k.choose 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : G.edgeFinset.card = 0 := by
      by_contra hpos; obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
      refine hno ⟨{e}, ⟨fun x hx ↦ ?_, fun x₁ h1 x₂ h2 hne ↦ ?_⟩, Finset.card_singleton e⟩
      · obtain rfl : x = e := by simpa using hx
        exact G.mem_edgeFinset.mp he
      · simp only [Finset.mem_coe, Finset.mem_singleton] at h1 h2
        exact (hne (h1.trans h2.symm)).elim
    simp [hzero]
  · have hle := card_edgeFinset_le_of_not_hasMatchingOfSize
      (by omega : 2 * k + 1 ≤ Fintype.card V) hno
    have hlt := geEnvelope_lt_of_lt (by omega : 1 ≤ k) (by omega) hn (by omega : 0 < k)
    have h0 : geEnvelope k (Fintype.card V) 0 = (2 * k + 1).choose 2 := by simp [geEnvelope]
    rw [h0] at hlt; omega

private lemma iso_join_top_bot_of_isIndepSet_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {k : ℕ}
    (hA : A.card = k) (hkn : k ≤ Fintype.card V) (hind : G.IsIndepSet ((Aᶜ : Finset V) : Set V))
    (hedge : G.edgeFinset.card = k * (Fintype.card V - k) + k.choose 2) :
    Nonempty
      (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))) := by
  let eqv : V ≃ Fin k ⊕ Fin (Fintype.card V - k) :=
    ({ toFun := fun x ↦ if hx : x ∈ A then .inl ⟨x, hx⟩ else .inr ⟨x, Finset.mem_compl.mpr hx⟩
       invFun := fun | .inl ⟨x, _⟩ => x | .inr ⟨x, _⟩ => x
       left_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
       right_inv := fun
         | .inl ⟨x, hx⟩ => by simp [hx] | .inr ⟨x, hx⟩ => by simp [Finset.mem_compl.mp hx] } :
      V ≃ {x : V // x ∈ A} ⊕ {x : V // x ∈ Aᶜ}).trans (Equiv.sumCongr
      (A.equivFin.trans (Fin.castOrderIso hA).toEquiv)
      ((Aᶜ : Finset V).equivFin.trans (Fin.castOrderIso (by
        have := Finset.card_add_card_compl A; omega)).toEquiv))
  let H : SimpleGraph (Fin k ⊕ Fin (Fintype.card V - k)) :=
    (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))
  have hle : G ≤ H.comap eqv := fun u v huv ↦ by
    change H.Adj (eqv u) (eqv v); by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · simp only [eqv, Equiv.trans_apply, Equiv.coe_fn_mk, huA, hvA, ↓reduceDIte,
        Equiv.sumCongr_apply, Sum.map_inl, H, join_adj_inl, top_adj, ne_eq]
      exact fun h ↦ huv.ne (congrArg Subtype.val ((A.equivFin.trans
        (Fin.castOrderIso hA).toEquiv).injective h))
    · simp only [eqv, Equiv.trans_apply, Equiv.coe_fn_mk, huA, hvA, ↓reduceDIte,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, H, join_adj_inl_inr]
    · simp only [eqv, Equiv.trans_apply, Equiv.coe_fn_mk, huA, hvA, ↓reduceDIte,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, H, join_adj_inr_inl]
    · exact (hind (Finset.mem_compl.mpr huA) (Finset.mem_compl.mpr hvA) huv.ne huv).elim
  have hcard_H : (H.comap eqv).edgeFinset.card = G.edgeFinset.card := by
    rw [Iso.card_edgeFinset_eq ({ toEquiv := eqv, map_rel_iff' := Iff.rfl } : H.comap eqv ≃g H),
      card_edgeFinset_join_top_bot, hedge]
  have hEq := edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (edgeFinset_mono hle) hcard_H.le)
  exact ⟨{ toEquiv := eqv, map_rel_iff' := by rw [hEq]; exact fun {_ _} ↦ Iff.rfl }⟩

private noncomputable def joinTopBotModel (V : Type*) [Fintype V] (k : ℕ)
    (hkn : k ≤ Fintype.card V) :
    { G₀ : SimpleGraph V // Nonempty
      (G₀ ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))) } :=
  let eqv : V ≃ Fin k ⊕ Fin (Fintype.card V - k) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  ⟨((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))).comap eqv,
    ⟨{ toEquiv := eqv, map_rel_iff' := Iff.rfl }⟩⟩

/-- **Large-order Erdős–Gallai rigidity characterization**: for `5 * k + 3 < 2 * Fintype.card V`,
a graph `G` with no matching of size `k + 1` achieves `k * (Fintype.card V - k) + k.choose 2`
edges if and only if it is isomorphic to
`(⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))`. -/
theorem card_edgeFinset_eq_iff_of_not_hasMatchingOfSize_large {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hn : 5 * k + 3 < 2 * Fintype.card V) (hno : ¬ G.HasMatchingOfSize (k + 1)) :
    G.edgeFinset.card = k * (Fintype.card V - k) + k.choose 2 ↔
      Nonempty
        (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))) := by
  classical
  refine ⟨fun hedge ↦ ?_, fun ⟨e⟩ ↦ by rw [e.card_edgeFinset_eq, card_edgeFinset_join_top_bot]⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hG_bot : G = ⊥ := by
      rw [← edgeFinset_inj, edgeFinset_bot]; exact Finset.card_eq_zero.mp (by simpa using hedge)
    let eqv : V ≃ Fin 0 ⊕ Fin (Fintype.card V - 0) := Fintype.equivOfCardEq
      (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.sub_zero, zero_add])
    refine ⟨{ toEquiv := eqv, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    have hbot_join : ∀ x y : Fin 0 ⊕ Fin (Fintype.card V - 0),
        ((⊤ : SimpleGraph (Fin 0)).join (⊥ : SimpleGraph (Fin (Fintype.card V - 0)))).Adj
          x y ↔ False := fun x y ↦ by
      rcases x with a | a <;> rcases y with b | b <;>
        first | exact Fin.elim0 a | exact Fin.elim0 b | simp
    rw [hbot_join, hG_bot]; simp
  · let D := G.gallaiEdmondsD Finset.univ; let A := G.gallaiEdmondsA Finset.univ
    let Comps := G.gallaiEdmondsComps Finset.univ; let C := Finset.univ \ (D ∪ A)
    have haux := gallaiEdmonds_edge_bound_aux (by omega : 2 * k + 1 ≤ Fintype.card V) hno
    have hA_card : A.card = k := by
      by_contra hne
      have := geEnvelope_lt_of_lt (by omega : 1 ≤ k) (by omega) hn (lt_of_le_of_ne haux.1 hne)
      have := haux.2.1; omega
    have hCempty : C = ∅ := haux.2.2 (by
      change G.edgeFinset.card = geEnvelope k (Fintype.card V) A.card
      rw [hedge, hA_card]; simp [geEnvelope, add_comm])
    obtain ⟨_, _, _, _, hs_eq⟩ := gallaiEdmonds_counts hno
    obtain ⟨_, hCclosed, _, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
    have hdisjDA := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
    have hC0 : C.card = 0 := Finset.card_eq_zero.mpr hCempty
    have hsum_zero : ∑ K ∈ Comps, (K.card / 2) = 0 := by
      dsimp only [D, A, Comps, C] at hs_eq hC0 hA_card ⊢; omega
    have hD_eq : D = Aᶜ := by
      ext x; simp only [Finset.mem_compl]
      refine ⟨fun hxD hxA ↦ Finset.disjoint_left.mp hdisjDA hxD hxA, fun hxA ↦ by_contra fun hxD ↦
        Finset.notMem_empty x (hCempty ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, by simp [hxD, hxA]⟩)⟩
    have hAc_indep : G.IsIndepSet ((Aᶜ : Finset V) : Set V) := fun u hu v hv hne huv ↦ by
      have huD : u ∈ D := hD_eq ▸ hu; have hvD : v ∈ D := hD_eq ▸ hv
      dsimp only [D, Comps] at huD hvD ⊢; rw [← hCun] at huD
      obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp huD
      have hK1 : K.card = 1 := by
        have hdiv0 := (Finset.sum_eq_zero_iff.mp hsum_zero) K hK
        obtain ⟨m, hm⟩ := (G.gallai_edmonds_structure Finset.univ).1 K hK; omega
      exact hne (Finset.card_le_one.mp hK1.le u huK v (hCclosed K hK u huK v hvD huv))
    exact iso_join_top_bot_of_isIndepSet_compl hA_card (by omega) hAc_indep hedge

/-- **Large-order Erdős–Gallai extremality characterization**: for `5 * k + 3 < 2 * Fintype.card V`,
a graph `G` on `V` is extremal for `¬ H.HasMatchingOfSize (k + 1)` if and only if `G` is
isomorphic to `(⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))`. -/
theorem isExtremal_not_hasMatchingOfSize_iff_large {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hn : 5 * k + 3 < 2 * Fintype.card V) :
    G.IsExtremal (fun H : SimpleGraph V ↦ ¬ H.HasMatchingOfSize (k + 1)) ↔ Nonempty
      (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (Fintype.card V - k)))) := by
  classical
  obtain ⟨G₀, ⟨hiso₀⟩⟩ := joinTopBotModel V k (by omega)
  constructor
  · intro hExt
    have hge := hExt.2 (not_hasMatchingOfSize_of_iso hiso₀ (not_hasMatchingOfSize_join_top_bot k _))
    have hle := card_edgeFinset_le_of_not_hasMatchingOfSize_large hn hExt.1
    rw [hiso₀.card_edgeFinset_eq, card_edgeFinset_join_top_bot] at hge
    exact (card_edgeFinset_eq_iff_of_not_hasMatchingOfSize_large hn hExt.1).mp (by omega)
  · exact fun ⟨e⟩ ↦ ⟨not_hasMatchingOfSize_of_iso e (not_hasMatchingOfSize_join_top_bot k _),
      fun G' _ hno' ↦ by
        rw [e.card_edgeFinset_eq, card_edgeFinset_join_top_bot]
        exact card_edgeFinset_le_of_not_hasMatchingOfSize_large hn hno'⟩

/-- Exact large-order Turán extremal number of `(k + 1) K₂`: for `5 * k + 3 < 2 * n`,
`extremalNumber n (sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))) =`
`k * (n - k) + k.choose 2`. -/
theorem extremalNumber_matchingGraph_large {k n : ℕ} (hn : 5 * k + 3 < 2 * n) :
    extremalNumber n (sigmaGraph (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))) =
      k * (n - k) + k.choose 2 := by
  by_cases hk0 : k = 0
  · subst hk0; rw [show 0 * (n - 0) + Nat.choose 0 2 = 0 by simp]
    refine le_antisymm ?_ (Nat.zero_le _); rw [← Fintype.card_fin n, extremalNumber_le_iff]
    exact fun G _ hfree ↦ by
      rw [free_matchingGraph_iff_not_hasMatchingOfSize] at hfree; simpa [Fintype.card_fin] using
        card_edgeFinset_le_of_not_hasMatchingOfSize_large (by rw [Fintype.card_fin]; exact hn) hfree
  · rw [extremalNumber_matchingGraph_eq (by omega : 2 * k + 1 ≤ n)]
    have hlt := geEnvelope_lt_of_lt (by omega : 1 ≤ k) (by omega) hn (by omega : 0 < k)
    have h0 : geEnvelope k n 0 = (2 * k + 1).choose 2 := by simp [geEnvelope]
    rw [h0] at hlt; exact max_eq_right hlt.le

/-- **Existence and uniqueness of large-order Erdős–Gallai matching extremals**: for
`5 * k + 3 < 2 * n` and `Fintype.card V = n`, there exists an extremal graph on `V` avoiding
`(k + 1)`-matchings with `k * (n - k) + k.choose 2` edges, and every graph `G` on `V` without a
`(k + 1)`-matching satisfies `G.edgeFinset.card ≤ k * (n - k) + k.choose 2`, with equality if and
only if `Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))`. -/
theorem exists_isExtremal_not_hasMatchingOfSize_large {V : Type*} [Fintype V]
    {k n : ℕ} (hcard : Fintype.card V = n) (hn : 5 * k + 3 < 2 * n) :
    (∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      G.IsExtremal (fun H : SimpleGraph V ↦ ¬ H.HasMatchingOfSize (k + 1)) ∧
      G.edgeFinset.card = k * (n - k) + k.choose 2) ∧
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬ G.HasMatchingOfSize (k + 1) →
      G.edgeFinset.card ≤ k * (n - k) + k.choose 2 ∧
      (G.edgeFinset.card = k * (n - k) + k.choose 2 ↔
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) := by
  subst hcard
  classical
  obtain ⟨G₀, ⟨hiso₀⟩⟩ := joinTopBotModel V k (by omega)
  exact ⟨⟨G₀, inferInstance, (isExtremal_not_hasMatchingOfSize_iff_large hn).mpr ⟨hiso₀⟩,
      by rw [hiso₀.card_edgeFinset_eq, card_edgeFinset_join_top_bot]⟩,
    fun G _ hno ↦ ⟨card_edgeFinset_le_of_not_hasMatchingOfSize_large hn hno,
      card_edgeFinset_eq_iff_of_not_hasMatchingOfSize_large hn hno⟩⟩

end ErdosGallaiMatching
section Witnesses

/-- Concrete `[Nontrivial]` witnesses on `4` vertices: `pathGraph 4 ⊑ K₄`, `C₄` is `K_{1,3}`-free,
`pathGraph 4` splits into `2` disjoint connected subsets of sizes in `[1, 2]`, and at
`k = 1, n = 4` (`5 * k + 3 = 2 * n`) both `K₃ ⊕g K₁` and `K₁.join ⊥₃` attain `3` edges without a
`2`-matching yet are non-isomorphic. -/
theorem forestMatching_witness_fin4 :
    (pathGraph 4 ⊑ (⊤ : SimpleGraph (Fin 4))) ∧ (starGraph (0 : Fin 4)).Free (cycleGraph 4) ∧
    (∃ S : Fin 2 → Finset (Fin 4), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      ∀ i : Fin 2, 1 ≤ (S i).card ∧ (S i).card ≤ 2 ∧
        ((pathGraph 4).induce (S i : Set (Fin 4))).Connected) ∧
    (let G₁ : SimpleGraph (Fin 3 ⊕ Fin 1) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
     let G₂ : SimpleGraph (Fin 1 ⊕ Fin 3) :=
       (⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 3))
     ¬ G₁.HasMatchingOfSize 2 ∧ ¬ G₂.HasMatchingOfSize 2 ∧
     G₁.edgeFinset.card = 3 ∧ G₂.edgeFinset.card = 3 ∧ IsEmpty (G₁ ≃g G₂)) := by
  refine ⟨(isAcyclic_pathGraph 4).isContained_of_minDegree_le (fun v ↦ by simp [Fintype.card_fin]),
    ?_, exists_pairwise_disjoint_connected_induce_of_degree_le (connected_pathGraph_add_one 3)
      (d := 2) (s := 1) (q := 2) (by omega) (fun v ↦ by fin_cases v <;> decide)
      (by omega) (by simp), ?_⟩
  · intro ⟨f⟩; have := f.degree_le (0 : Fin 4)
    have : (starGraph (0 : Fin 4)).degree (0 : Fin 4) = 3 := by
      rw [degree_starGraph_center, Fintype.card_fin]
    have : (cycleGraph 4).degree (f 0) = 2 := by
      rw [← card_neighborFinset_eq_degree]; generalize f 0 = x; fin_cases x <;> decide
    omega
  · dsimp only
    refine ⟨not_hasMatchingOfSize_sum_top_bot 1 1, not_hasMatchingOfSize_join_top_bot 1 3,
      by rw [card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_bot_eq,
        Fintype.card_fin]; decide, by rw [card_edgeFinset_join_top_bot]; decide, ⟨fun e ↦ ?_⟩⟩
    have h0 : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).degree (.inr 0) = 0 := by
      rw [degree_sum_inr]; simp
    have hpos : 1 ≤ ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 3))).degree
        (e (.inr 0)) := by rcases he : e (.inr 0) with a | b <;>
      [rw [degree_join_inl, Fintype.card_fin]; rw [degree_join_inr, Fintype.card_fin]] <;> omega
    have := (e.degree_eq (.inr 0)).symm; omega

/-- Concrete `[Nontrivial]` witness on `Fin 5` (`k = 1, n = 5`, `5 * 1 + 3 < 2 * 5`):
`extremalNumber 5 ((1 + 1) K₂) = 4`, `(⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 4))`
is extremal for `¬ HasMatchingOfSize 2` with `4` edges, while `(⊤ : SimpleGraph (Fin 3)) ⊕g ⊥₂`
has only `3 < 4` edges. -/
theorem forestMatching_witness_fin5 :
    extremalNumber 5 (sigmaGraph (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))) = 4 ∧
    ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 4))).IsExtremal
      (fun H ↦ ¬ H.HasMatchingOfSize 2) ∧
    ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 4))).edgeFinset.card = 4 ∧
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))).edgeFinset.card = 3 :=
  ⟨by rw [extremalNumber_matchingGraph_large (k := 1) (n := 5) (by omega)]; decide,
    (isExtremal_not_hasMatchingOfSize_iff_large (k := 1)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)).mpr ⟨Iso.refl⟩,
    by rw [card_edgeFinset_join_top_bot]; decide,
    by rw [card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_bot_eq,
      Fintype.card_fin]; decide⟩

/-- Concrete `[Nontrivial]` witness on `Fin 7` (`k = 2, n = 7`, `5 * 2 + 3 < 2 * 7`):
`extremalNumber 7 ((2 + 1) K₂) = 11`, uniquely realized by
`(⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 5))`, and `pathGraph 7` (`degree ≤ 2`)
decomposes into `3` pairwise disjoint connected subsets of sizes in `[1, 2]`. -/
theorem forestMatching_witness_fin7 :
    extremalNumber 7 (sigmaGraph (fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 2)))) = 11 ∧
    ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 5))).IsExtremal
      (fun H ↦ ¬ H.HasMatchingOfSize 3) ∧
    ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 5))).edgeFinset.card = 11 ∧
    (∃ S : Fin 3 → Finset (Fin 7), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      ∀ i : Fin 3, 1 ≤ (S i).card ∧ (S i).card ≤ 2 ∧
        ((pathGraph 7).induce (S i : Set (Fin 7))).Connected) :=
  ⟨by rw [extremalNumber_matchingGraph_large (k := 2) (n := 7) (by omega)]; decide,
    (isExtremal_not_hasMatchingOfSize_iff_large (k := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)).mpr ⟨Iso.refl⟩,
    by rw [card_edgeFinset_join_top_bot]; decide,
    exists_pairwise_disjoint_connected_induce_of_degree_le (connected_pathGraph_add_one 6)
      (d := 2) (s := 1) (q := 3) (by omega) (fun v ↦ by fin_cases v <;> decide)
      (by omega) (by simp)⟩

end Witnesses
end SimpleGraph
