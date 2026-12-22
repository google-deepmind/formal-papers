module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Parity T-Joins, Tree Geodesic Avoidance, and Spanning-Tree Path Extensions

Reusable tree-structural and path-connectivity infrastructure for finite and general simple
graphs:

1. **Parity `T`-joins (`SimpleGraph.IsTree.existsUnique_parity_edgeSet`,
   `SimpleGraph.Connected.exists_parity_edgeSet`)**: in any finite tree `T`, every vertex subset
   `V₀` of even cardinality determines a unique edge subset `E₀ ⊆ T.edgeSet` whose incident edge
   count at each vertex `v` is odd if and only if `v ∈ V₀`, constructed explicitly from rooted
   tree sectors; consequently every finite connected simple graph admits a parity `T`-join inside
   a spanning tree.
2. **Spanning-tree extension of a simple path
   (`SimpleGraph.Connected.exists_isTree_le_of_isPath`)**: in any connected simple graph `G`,
   every simple path `p` embeds into a spanning tree `T ≤ G`.
3. **Four-point tree geodesic avoidance (`SimpleGraph.IsTree.uniquePath_four_point_concat`,
   `SimpleGraph.IsTree.mem_uniquePath_of_four_point`,
   `SimpleGraph.IsTree.notMem_uniquePath_or_notMem_uniquePath`)**: structural concatenation and
   contrapositive avoidance for four vertices on geodesics of a tree.
4. **Minimum-distance internally disjoint paths
   (`SimpleGraph.Connected.exists_shortest_path_between_sets_avoiding`)**: any two nonempty vertex
   sets in a connected simple graph are joined by a shortest path whose internal vertices avoid
   both sets.
5. **Concrete `[Nontrivial]` witnesses**: positive parity-join witness on `pathGraph 3`, sharpness
   witness on `pathGraph 2` for the even-cardinality hypothesis, and a four-point tree geodesic
   witness on `pathGraph 4`.

## Main declarations

- `SimpleGraph.IsTree.existsUnique_parity_edgeSet`
- `SimpleGraph.Connected.exists_parity_edgeSet`
- `SimpleGraph.Connected.exists_isTree_le_of_isPath`
- `SimpleGraph.IsTree.uniquePath_four_point_concat`
- `SimpleGraph.IsTree.mem_uniquePath_of_four_point`
- `SimpleGraph.IsTree.notMem_uniquePath_or_notMem_uniquePath`
- `SimpleGraph.Connected.exists_shortest_path_between_sets_avoiding`
- `SimpleGraph.exists_parity_edgeSet_pathGraph_three`
- `SimpleGraph.not_exists_parity_edgeSet_pathGraph_two_singleton`
- `SimpleGraph.mem_uniquePath_pathGraph_four_witness`

## References

* Ralph Keusch, *A solution to the 1-2-3 conjecture*, arXiv:2303.02611 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Parity T-Joins in Trees and Connected Graphs -/

section ParityTJoin

variable {V : Type*}

private lemma symmDiff_ncard_even_iff {α : Type*} [Finite α] {A B : Set α} :
    Even (symmDiff A B).ncard ↔ (Odd A.ncard ↔ Odd B.ncard) := by
  classical
  let sA : Finset α := (Set.toFinite A).toFinset
  let sB : Finset α := (Set.toFinite B).toFinset
  have hA : A.ncard = sA.card := by rw [← Set.ncard_coe_finset sA, Set.Finite.coe_toFinset]
  have hB : B.ncard = sB.card := by rw [← Set.ncard_coe_finset sB, Set.Finite.coe_toFinset]
  have hSD : (symmDiff A B).ncard = (symmDiff sA sB).card := by
    have hset : symmDiff A B = ((symmDiff sA sB : Finset α) : Set α) := by
      ext x; simp [symmDiff_def, sA, sB]
    rw [hset, Set.ncard_coe_finset]
  have hdisj : Disjoint (sA \ sB) (sB \ sA) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have h1 : (sA \ sB).card + (sA ∩ sB).card = sA.card := Finset.card_sdiff_add_card_inter sA sB
  have h2 : (sB \ sA).card + (sA ∩ sB).card = sB.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter sB sA
  have hcard : (symmDiff sA sB).card + 2 * (sA ∩ sB).card = sA.card + sB.card := by
    rw [symmDiff_def, Finset.card_union_of_disjoint hdisj]
    omega
  rw [hSD, hA, hB, Nat.even_iff, Nat.odd_iff, Nat.odd_iff]
  omega

private lemma degree_eq_ncard_edgeSet_mem [Finite V] {F : SimpleGraph V} (v : V) :
    let _ : Fintype (F.neighborSet v) := Fintype.ofFinite _
    F.degree v = {e ∈ F.edgeSet | v ∈ e}.ncard := by
  classical
  let _ : Fintype (F.neighborSet v) := Fintype.ofFinite _
  let sE : Finset (Sym2 V) := (Set.toFinite {e ∈ F.edgeSet | v ∈ e}).toFinset
  have hnc : {e ∈ F.edgeSet | v ∈ e}.ncard = sE.card := by
    rw [← Set.ncard_coe_finset sE, Set.Finite.coe_toFinset]
  rw [hnc]
  refine Finset.card_bij (fun w _ ↦ s(v, w)) (fun w hw ↦ ?_) (fun w₁ _ w₂ hw₂ h ↦ ?_)
    (fun e he ↦ ?_)
  · exact (Set.Finite.mem_toFinset _).mpr
      ⟨F.mem_edgeSet.mpr ((mem_neighborFinset F v w).mp hw), Sym2.mem_mk_left v w⟩
  · have hne : v ≠ w₂ := F.ne_of_adj ((mem_neighborFinset F v w₂).mp hw₂)
    rw [Sym2.eq_iff] at h
    exact (h.resolve_right fun h' ↦ hne h'.1).2
  · rw [Set.Finite.mem_toFinset] at he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
    exact ⟨w, (mem_neighborFinset F v w).mpr (F.mem_edgeSet.mp (hw ▸ he.1)), hw.symm⟩

private lemma parity_edgeSet_unique [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {E₁ E₂ : Set (Sym2 V)} (hE₁ : E₁ ⊆ T.edgeSet) (hE₂ : E₂ ⊆ T.edgeSet) {S : Set V}
    (h1 : ∀ v : V, Odd {e ∈ E₁ | v ∈ e}.ncard ↔ v ∈ S)
    (h2 : ∀ v : V, Odd {e ∈ E₂ | v ∈ e}.ncard ↔ v ∈ S) : E₁ = E₂ := by
  classical
  let D : Set (Sym2 V) := symmDiff E₁ E₂
  have hD_sub : D ⊆ T.edgeSet := fun e he ↦ by
    rcases he with ⟨he1, _⟩ | ⟨he2, _⟩
    · exact hE₁ he1
    · exact hE₂ he2
  have hD_even : ∀ v : V, Even {e ∈ D | v ∈ e}.ncard := fun v ↦ by
    have hset : {e ∈ D | v ∈ e} = symmDiff {e ∈ E₁ | v ∈ e} {e ∈ E₂ | v ∈ e} := by
      ext e; simp only [D, symmDiff_def, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]; tauto
    rw [hset, symmDiff_ncard_even_iff]
    exact (h1 v).trans (h2 v).symm
  let F : SimpleGraph V := SimpleGraph.fromEdgeSet D
  have hF_edge : F.edgeSet = D := edgeSet_fromEdgeSet_of_subset hD_sub
  have hF_acyc : F.IsAcyclic := hT.isAcyclic.anti fun a b hab ↦
    hD_sub (by rw [← mem_edgeSet, hF_edge] at hab; exact hab)
  by_contra hne
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (Set.ext fun e ↦ by
      have he : e ∉ D := hemp ▸ Set.notMem_empty e
      simp only [D, symmDiff_def, Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at he
      exact ⟨fun h ↦ he.1 h, fun h ↦ he.2 h⟩)
  obtain ⟨e₀, he₀⟩ := hD_ne
  induction e₀ using Sym2.ind with
  | _ x y =>
    have hxy : F.Adj x y := by rw [← mem_edgeSet, hF_edge]; exact he₀
    let H : SimpleGraph F.support := F.induce F.support
    let _ : Nonempty F.support := ⟨⟨x, y, hxy⟩⟩
    let _ : Fintype F.support := Fintype.ofFinite F.support
    obtain ⟨⟨v, hv⟩, hv_deg⟩ := (hF_acyc.induce F.support).exists_degree_le_one
    let _ : Fintype (F.neighborSet v) := Fintype.ofFinite _
    have hH_deg : H.degree ⟨v, hv⟩ = F.degree v := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
      · rw [mem_neighborFinset, induce_adj] at hw
        exact (mem_neighborFinset F v w.val).mpr hw
      · rw [mem_neighborFinset] at hw
        exact ⟨⟨w, v, hw.symm⟩, (mem_neighborFinset H ⟨v, hv⟩ ⟨w, v, hw.symm⟩).mpr hw, rfl⟩
    have hF_deg_even : Even (F.degree v) := by
      simpa [degree_eq_ncard_edgeSet_mem v, hF_edge] using hD_even v
    have hF_deg_pos : 1 ≤ F.degree v := by
      obtain ⟨w, hw⟩ := hv
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset F v w).mpr hw⟩
    rw [hH_deg] at hv_deg
    obtain ⟨k, hk⟩ := hF_deg_even
    omega

/-- **Parity `T`-join**: in a finite tree `T`, every vertex subset `V₀` of even cardinality
determines a unique edge subset `E₀ ⊆ T.edgeSet` whose incident edge count at each vertex `v`
is odd if and only if `v ∈ V₀`. -/
theorem IsTree.existsUnique_parity_edgeSet [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {V₀ : Set V} (hV₀ : Even V₀.ncard) :
    ∃! E₀ : Set (Sym2 V), E₀ ⊆ T.edgeSet ∧ ∀ v : V, Odd {e ∈ E₀ | v ∈ e}.ncard ↔ v ∈ V₀ := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let sec (u : V) : Finset V := (Set.toFinite (hT.sector r u ∩ V₀)).toFinset
  let ch (u : V) : Finset V := (Set.toFinite (hT.children r u)).toFinset
  let E₀ : Set (Sym2 V) :=
    {e | ∃ v : V, v ≠ r ∧ e = s(v, hT.treeParent r v) ∧ Odd (sec v).card}
  have hE₀_sub : E₀ ⊆ T.edgeSet := fun e ⟨v, hv, heq, _⟩ ↦
    heq ▸ T.mem_edgeSet.mpr (hT.adj_treeParent hv).symm
  have hsec_card : ∀ u : V,
      (sec u).card = (if u ∈ V₀ then 1 else 0) + ∑ c ∈ ch u, (sec c).card := by
    intro u
    have hdisj_ch : (ch u : Set V).PairwiseDisjoint sec := by
      intro c₁ hc₁ c₂ hc₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_coe, ch, Set.Finite.mem_toFinset] at hc₁ hc₂
      simp only [sec, Set.Finite.mem_toFinset] at hx₁ hx₂
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hx₁.1 hx₂.1
    have hdisj_u : Disjoint (if u ∈ V₀ then ({u} : Finset V) else ∅) ((ch u).biUnion sec) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx2
      rw [Set.Finite.mem_toFinset] at hc hxc
      have hxu : x = u := by split_ifs at hx1 <;> simp_all
      exact hT.notMem_sector_of_isChild hc (hxu ▸ hxc.1)
    have hsec_eq : sec u = (if u ∈ V₀ then ({u} : Finset V) else ∅) ∪ (ch u).biUnion sec := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        IsTree.mem_sector_iff, IsTree.mem_children_iff, sec, ch]
      constructor
      · rintro ⟨hx_sec, hx_V₀⟩
        rw [← IsTree.mem_sector_iff, hT.sector_eq_insert_biUnion_children r u] at hx_sec
        rcases Set.mem_insert_iff.mp hx_sec with rfl | hx_bi
        · left; simp [hx_V₀]
        · right
          simp only [Set.mem_iUnion, IsTree.mem_children_iff, IsTree.mem_sector_iff] at hx_bi
          obtain ⟨c, huc, hxc⟩ := hx_bi
          exact ⟨c, huc, hxc, hx_V₀⟩
      · rintro (hx1 | ⟨c, huc, hxc, hx_V₀⟩)
        · by_cases hu : u ∈ V₀
          · simp only [hu, ite_true, Finset.mem_singleton] at hx1
            subst hx1
            exact ⟨hT.isAncestor_refl r x, hu⟩
          · simp [hu] at hx1
        · exact ⟨hT.isAncestor_trans huc.isAncestor hxc, hx_V₀⟩
    rw [hsec_eq, Finset.card_union_of_disjoint hdisj_u, Finset.card_biUnion hdisj_ch]
    split_ifs <;> simp
  have hdeg_card : ∀ u : V,
      {e ∈ E₀ | u ∈ e}.ncard =
        (if u ≠ r ∧ Odd (sec u).card then 1 else 0) +
          ((ch u).filter fun c ↦ Odd (sec c).card).card := by
    intro u
    let Eu : Finset (Sym2 V) := (Set.toFinite {e ∈ E₀ | u ∈ e}).toFinset
    have hEu_ncard : {e ∈ E₀ | u ∈ e}.ncard = Eu.card := by
      rw [← Set.ncard_coe_finset Eu, Set.Finite.coe_toFinset]
    let topEdge : Finset (Sym2 V) :=
      if u ≠ r ∧ Odd (sec u).card then {s(u, hT.treeParent r u)} else ∅
    let childEdges : Finset (Sym2 V) :=
      ((ch u).filter fun c ↦ Odd (sec c).card).image (fun c ↦ s(c, u))
    have hdisj : Disjoint topEdge childEdges := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      by_cases hu : u ≠ r ∧ Odd (sec u).card
      · have htop : topEdge = {s(u, hT.treeParent r u)} := by simp [topEdge, hu]
        rw [htop, Finset.mem_singleton] at he1
        simp only [childEdges, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset,
          IsTree.mem_children_iff, ch] at he2
        obtain ⟨c, ⟨huc, _⟩, rfl⟩ := he2
        rw [Sym2.eq_iff] at he1
        rcases he1 with ⟨hc, _⟩ | ⟨rfl, _⟩
        · exact huc.ne hc.symm
        · have h1 := huc.vertexLength_eq
          have h2 := hT.vertexLength_treeParent_add_one hu.1
          omega
      · simp [topEdge, hu] at he1
    have hEu_eq : Eu = topEdge ∪ childEdges := by
      ext e
      simp only [Eu, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        childEdges, Finset.mem_image, Finset.mem_filter, IsTree.mem_children_iff, ch]
      constructor
      · rintro ⟨⟨v, hv, rfl, hodd⟩, hu_mem⟩
        rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
        · exact Or.inl (by simp [topEdge, hv, hodd])
        · exact Or.inr ⟨v, ⟨hT.isChild_treeParent hv, hodd⟩, rfl⟩
      · rintro (he1 | ⟨c, ⟨huc, hodd⟩, rfl⟩)
        · have hu : u ≠ r ∧ Odd (sec u).card := by by_contra h; simp [topEdge, h] at he1
          have htop : topEdge = {s(u, hT.treeParent r u)} := by simp [topEdge, hu]
          rw [htop, Finset.mem_singleton] at he1
          subst he1
          exact ⟨⟨u, hu.1, rfl, hu.2⟩, Sym2.mem_mk_left u _⟩
        · exact ⟨⟨c, huc.ne_root, by rw [hT.isAncestor_treeParent_of_isChild huc], hodd⟩,
            Sym2.mem_mk_right c u⟩
    have hinj : Set.InjOn (fun c ↦ s(c, u)) ((ch u).filter fun c ↦ Odd (sec c).card) := by
      intro c₁ hc₁ c₂ hc₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
        IsTree.mem_children_iff, ch] at hc₁ hc₂
      rw [Sym2.eq_iff] at h
      exact (h.resolve_right fun h' ↦ hc₂.1.ne h'.2).1
    rw [hEu_ncard, hEu_eq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    congr 1
    by_cases hu : u ≠ r ∧ Odd (sec u).card <;> simp [topEdge, hu]
  have hodd_parity : ∀ u : V, Odd {e ∈ E₀ | u ∈ e}.ncard ↔ u ∈ V₀ := by
    intro u
    rw [← ZMod.natCast_eq_one_iff_odd]
    have hch_sum :
        (((ch u).filter fun c ↦ Odd (sec c).card).card : ZMod 2) =
          ∑ c ∈ ch u, ((sec c).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hodd : Odd (sec c).card
      · simp [hodd, ZMod.natCast_eq_one_iff_odd.mpr hodd]
      · simp [hodd, ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp hodd)]
    have hsec_z2 : ((sec u).card : ZMod 2) =
        (if u ∈ V₀ then (1 : ZMod 2) else 0) + ∑ c ∈ ch u, ((sec c).card : ZMod 2) := by
      have hnat := congrArg (Nat.cast : ℕ → ZMod 2) (hsec_card u)
      simpa [apply_ite (Nat.cast : ℕ → ZMod 2)] using hnat
    have hdeg_z2 : ({e ∈ E₀ | u ∈ e}.ncard : ZMod 2) =
        (if u ≠ r ∧ Odd (sec u).card then (1 : ZMod 2) else 0) +
          ∑ c ∈ ch u, ((sec c).card : ZMod 2) := by
      have hnat := congrArg (Nat.cast : ℕ → ZMod 2) (hdeg_card u)
      rw [Nat.cast_add, hch_sum] at hnat
      simpa [apply_ite (Nat.cast : ℕ → ZMod 2)] using hnat
    by_cases hur : u = r
    · subst hur
      have hsec_r : (sec u).card = V₀.ncard := by
        rw [← Set.ncard_coe_finset (sec u), Set.Finite.coe_toFinset, hT.sector_root, Set.univ_inter]
      have hzero : ((sec u).card : ZMod 2) = 0 :=
        ZMod.natCast_eq_zero_iff_even.mpr (hsec_r ▸ hV₀)
      rw [hdeg_z2]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      rw [hzero] at hsec_z2
      generalize ∑ c ∈ ch u, ((sec c).card : ZMod 2) = s at hsec_z2 ⊢
      by_cases huV : u ∈ V₀
      · simp only [huV, ite_true, iff_true] at hsec_z2 ⊢
        have hs0 : s = 0 ∨ s = 1 := by
          fin_cases s <;> [left; right] <;> rfl
        rcases hs0 with rfl | rfl <;> simp at hsec_z2 ⊢
      · simp only [huV, ite_false, iff_false] at hsec_z2 ⊢
        have hs0 : s = 0 ∨ s = 1 := by
          fin_cases s <;> [left; right] <;> rfl
        rcases hs0 with rfl | rfl <;> simp at hsec_z2 ⊢
    · have hur' : (u ≠ r ∧ Odd (sec u).card) ↔ Odd (sec u).card := by simp [hur]
      have hsec_ite : (if Odd (sec u).card then (1 : ZMod 2) else 0) = ((sec u).card : ZMod 2) := by
        by_cases hodd : Odd (sec u).card
        · simp [hodd, ZMod.natCast_eq_one_iff_odd.mpr hodd]
        · simp [hodd, ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp hodd)]
      rw [hdeg_z2]
      simp only [hur']
      rw [hsec_ite, hsec_z2]
      have htwo : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
      rw [add_assoc, htwo, add_zero]
      by_cases huV : u ∈ V₀ <;> simp [huV]
  exact ⟨E₀, ⟨hE₀_sub, hodd_parity⟩, fun E₁ ⟨hE₁_sub, hE₁_odd⟩ ↦
    parity_edgeSet_unique hT hE₁_sub hE₀_sub hE₁_odd hodd_parity⟩

/-- Any finite connected graph admits a parity `T`-join inside a spanning tree for any even-sized
vertex subset `V₀`. -/
theorem Connected.exists_parity_edgeSet [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {V₀ : Set V} (hV₀ : Even V₀.ncard) :
    ∃ E₀ ⊆ G.edgeSet, ∀ v : V, Odd {e ∈ E₀ | v ∈ e}.ncard ↔ v ∈ V₀ := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨E₀, ⟨hE₀T, hE₀⟩, _⟩ := hT.existsUnique_parity_edgeSet hV₀
  exact ⟨E₀, hE₀T.trans (edgeSet_mono hTG), hE₀⟩

end ParityTJoin

/-! ### 2. Spanning-Tree Extension of a Simple Path -/

section SpanningTreePath

variable {V : Type*}

private lemma isAcyclic_fromEdgeSet_walk_edges {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    (SimpleGraph.fromEdgeSet {e | e ∈ p.edges}).IsAcyclic := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ p.edges}
  have hsub : ({e | e ∈ p.edges} : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦
    p.edges_subset_edgeSet he
  have hH_edge : H.edgeSet = {e | e ∈ p.edges} := edgeSet_fromEdgeSet_of_subset hsub
  have hadj_iff : ∀ a b : V, H.Adj a b ↔
      ∃ i < p.length, (p.getVert i = a ∧ p.getVert (i + 1) = b) ∨
        (p.getVert i = b ∧ p.getVert (i + 1) = a) := by
    intro a b
    rw [← mem_edgeSet, hH_edge, Set.mem_ofPred_eq, Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, heq⟩
      rw [Sym2.eq_iff] at heq
      exact ⟨i, hi, heq⟩
    · rintro ⟨i, hi, heq⟩
      exact ⟨i, hi, Sym2.eq_iff.mpr heq⟩
  let idx (x : V) : ℕ :=
    if hx : ∃ i ≤ p.length, p.getVert i = x then Classical.choose hx else 0
  have hidx_getVert : ∀ i ≤ p.length, idx (p.getVert i) = i := fun i hi ↦ by
    have hx : ∃ j ≤ p.length, p.getVert j = p.getVert i := ⟨i, hi, rfl⟩
    have hspec := Classical.choose_spec hx
    have hval : idx (p.getVert i) = Classical.choose hx := by simp [idx, hx]
    rw [hval]
    exact hp.getVert_injOn (by simp; omega) (by simp; omega) hspec.2
  refine isAcyclic_of_forall_adj_le_eq idx fun a b c hab hac hba hca ↦ ?_
  obtain ⟨i, hi, hib⟩ := (hadj_iff a b).mp hab
  obtain ⟨j, hj, hjc⟩ := (hadj_iff a c).mp hac
  have hia : idx a = i + 1 := by
    rcases hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hidx_getVert i (by omega), hidx_getVert (i + 1) (by omega)] at hba
      omega
    · exact hidx_getVert (i + 1) (by omega)
  have hja : idx a = j + 1 := by
    rcases hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hidx_getVert j (by omega), hidx_getVert (j + 1) (by omega)] at hca
      omega
    · exact hidx_getVert (j + 1) (by omega)
  have hij : i = j := by omega
  have hb_eq : b = p.getVert i := by
    rcases hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hidx_getVert i (by omega), hidx_getVert (i + 1) (by omega)] at hba
      omega
    · rfl
  have hc_eq : c = p.getVert j := by
    rcases hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hidx_getVert j (by omega), hidx_getVert (j + 1) (by omega)] at hca
      omega
    · rfl
  rw [hb_eq, hc_eq, hij]

/-- **Spanning-tree extension of a simple path**: every simple path `p` in a connected simple
graph `G` is contained in some spanning tree `T ≤ G`. -/
theorem Connected.exists_isTree_le_of_isPath {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ e ∈ p.edges, e ∈ T.edgeSet := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ p.edges}
  have hsub : ({e | e ∈ p.edges} : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦
    p.edges_subset_edgeSet he
  have hH_edge : H.edgeSet = {e | e ∈ p.edges} := edgeSet_fromEdgeSet_of_subset hsub
  have hHG : H ≤ G := fun a b hab ↦
    G.mem_edgeSet.mp (hsub (by rwa [← H.mem_edgeSet, hH_edge] at hab))
  obtain ⟨T, hHT, hTG, hT⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic hHG (isAcyclic_fromEdgeSet_walk_edges hp)
  exact ⟨T, hTG, hT, fun e he ↦ edgeSet_mono hHT (by rw [hH_edge]; exact he)⟩

end SpanningTreePath

/-! ### 3. Four-Point Tree Geodesic Avoidance -/

section FourPointTreePath

variable {V : Type*}

/-- **Four-point tree path concatenation**: if `c ≠ d` in a tree `T`, `d` lies on the unique
`b`-`c`-path, and `c` lies on the unique `a`-`d`-path, then `hT.uniquePath a b` is the
concatenation of `hT.uniquePath a c`, `hT.uniquePath c d`, and `hT.uniquePath d b`. -/
theorem IsTree.uniquePath_four_point_concat {T : SimpleGraph V} (hT : T.IsTree)
    {a b c d : V} (hcd : c ≠ d)
    (hbc : d ∈ (hT.uniquePath b c).support) (had : c ∈ (hT.uniquePath a d).support) :
    hT.uniquePath a b =
      (hT.uniquePath a c).append ((hT.uniquePath c d).append (hT.uniquePath d b)) := by
  classical
  have had_eq : (hT.uniquePath a c).append (hT.uniquePath c d) = hT.uniquePath a d :=
    hT.uniquePath_append_of_mem_support had
  have hcb_mem : d ∈ (hT.uniquePath c b).support := by
    rw [← hT.uniquePath_reverse b c, Walk.support_reverse, List.mem_reverse]; exact hbc
  have hcb_eq : (hT.uniquePath c d).append (hT.uniquePath d b) = hT.uniquePath c b :=
    hT.uniquePath_append_of_mem_support hcb_mem
  let Q : T.Walk a b := (hT.uniquePath a d).append (hT.uniquePath d b)
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hT.uniquePath_isPath a d, (hT.uniquePath_isPath d b).tail, List.disjoint_left.mpr ?_⟩
    intro x hx_ad hx_db_tail
    have hx_db : x ∈ (hT.uniquePath d b).support := List.mem_of_mem_tail hx_db_tail
    have hcb_path : ((hT.uniquePath c d).append (hT.uniquePath d b)).IsPath := by
      rw [hcb_eq]; exact hT.uniquePath_isPath c b
    have hx_not_cd : x ∉ (hT.uniquePath c d).support :=
      List.disjoint_right.mp ((Walk.isPath_append _ _).mp hcb_path).2.2 hx_db_tail
    have hx_ac : x ∈ (hT.uniquePath a c).support := by
      rw [← had_eq, Walk.mem_support_append_iff] at hx_ad; exact hx_ad.resolve_right hx_not_cd
    let q₁ : T.Walk x c := (hT.uniquePath a c).dropUntil x hx_ac
    let q₂ : T.Walk c x := (hT.uniquePath c d).append ((hT.uniquePath d b).takeUntil x hx_db)
    have hq₁_path : q₁.IsPath := (hT.uniquePath_isPath a c).dropUntil hx_ac
    have hq₂_path : q₂.IsPath := by
      have hcomp : q₂.append ((hT.uniquePath d b).dropUntil x hx_db) = hT.uniquePath c b := by
        dsimp only [q₂]
        rw [← Walk.append_assoc, Walk.take_spec (hT.uniquePath d b) hx_db]
        exact hcb_eq
      exact Walk.IsPath.of_append_left (hcomp ▸ hT.uniquePath_isPath c b)
    have hq_eq : q₁ = q₂.reverse :=
      (hT.uniquePath_eq_of_isPath hq₁_path).trans (hT.uniquePath_eq_of_isPath hq₂_path.reverse).symm
    have hd_q₁ : d ∈ q₁.support := by
      rw [hq_eq, Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff]
      exact Or.inl (hT.uniquePath c d).end_mem_support
    have hd_ac : d ∈ (hT.uniquePath a c).support :=
      Walk.support_dropUntil_subset_support (hT.uniquePath a c) hx_ac hd_q₁
    have had_path : ((hT.uniquePath a c).append (hT.uniquePath c d)).IsPath := by
      rw [had_eq]; exact hT.uniquePath_isPath a d
    exact List.disjoint_left.mp ((Walk.isPath_append _ _).mp had_path).2.2 hd_ac
      (Walk.end_mem_tail_support_of_ne hcd _)
  have hQ_eq : hT.uniquePath a b = Q := (hT.uniquePath_eq_of_isPath hQ_path).symm
  rw [hQ_eq]
  dsimp [Q]
  rw [← had_eq, Walk.append_assoc]

/-- Under the hypotheses of `IsTree.uniquePath_four_point_concat`, both `c` and `d` lie on the
unique `a`-`b`-path in `T`. -/
theorem IsTree.mem_uniquePath_of_four_point {T : SimpleGraph V} (hT : T.IsTree)
    {a b c d : V} (hcd : c ≠ d)
    (hbc : d ∈ (hT.uniquePath b c).support) (had : c ∈ (hT.uniquePath a d).support) :
    c ∈ (hT.uniquePath a b).support ∧ d ∈ (hT.uniquePath a b).support := by
  rw [hT.uniquePath_four_point_concat hcd hbc had]
  simp [Walk.mem_support_append_iff]

/-- **Four-point tree path avoidance**: if `c ≠ d` in a tree `T` and at least one of `c` or `d`
avoids the unique `a`-`b`-path, then either `d` avoids `hT.uniquePath b c` or `c` avoids
`hT.uniquePath a d`. -/
theorem IsTree.notMem_uniquePath_or_notMem_uniquePath {T : SimpleGraph V} (hT : T.IsTree)
    {a b c d : V} (hcd : c ≠ d)
    (h : c ∉ (hT.uniquePath a b).support ∨ d ∉ (hT.uniquePath a b).support) :
    d ∉ (hT.uniquePath b c).support ∨ c ∉ (hT.uniquePath a d).support := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hc_mem, hd_mem⟩ := hT.mem_uniquePath_of_four_point hcd hcontra.1 hcontra.2
  rcases h with hc | hd
  · exact hc hc_mem
  · exact hd hd_mem

end FourPointTreePath

/-! ### 4. Minimum-Distance Internally Disjoint Paths -/

section MinDistAvoidingPath

variable {V : Type*}

/-- **Minimum-distance internally disjoint path**: for any two nonempty vertex sets `A, B` in a
connected graph `G`, there exist `a ∈ A`, `b ∈ B`, and a shortest `a`-`b`-path `p` realizing the
minimum distance between `A` and `B`, whose internal vertices all avoid `A ∪ B`, and which is
either trivial (`a = b ∈ A ∩ B`) or joins disjoint sets `A, B` with `1 ≤ p.length`. -/
theorem Connected.exists_shortest_path_between_sets_avoiding {G : SimpleGraph V}
    (hG : G.Connected) {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ p.length = G.dist a b ∧
      (∀ x ∈ A, ∀ y ∈ B, G.dist a b ≤ G.dist x y) ∧
      (∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∉ A ∪ B) ∧
      ((a = b ∧ a ∈ A ∩ B ∧ p.Nil) ∨ (Disjoint A B ∧ 1 ≤ p.length ∧ a ∉ B ∧ b ∉ A)) := by
  let D : Set ℕ := {n | ∃ x ∈ A, ∃ y ∈ B, G.dist x y = n}
  have hD : D.Nonempty := let ⟨x, hx⟩ := hA; let ⟨y, hy⟩ := hB; ⟨G.dist x y, x, hx, y, hy, rfl⟩
  obtain ⟨a, ha, b, hb, hdist⟩ := Nat.sInf_mem hD
  have hmin : ∀ x ∈ A, ∀ y ∈ B, G.dist a b ≤ G.dist x y := fun x hx y hy ↦ by
    rw [hdist]; exact Nat.sInf_le ⟨x, hx, y, hy, rfl⟩
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist a b
  have hint : ∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∉ A ∪ B := by
    intro i hi0 hil hmem
    rcases hmem with hmemA | hmemB
    · have hle := hmin (p.getVert i) hmemA b hb
      have hdrop := G.dist_le (p.drop i); rw [Walk.drop_length] at hdrop; omega
    · have hle := hmin a ha (p.getVert i) hmemB
      have htake := G.dist_le (p.take i); rw [Walk.take_length, min_eq_left (by omega)] at htake
      omega
  refine ⟨a, ha, b, hb, p, hp_path, hp_len, hmin, hint, ?_⟩
  by_cases hlen0 : p.length = 0
  · have hp_nil : p.Nil := Walk.length_eq_zero_iff.mp hlen0
    exact Or.inl ⟨hp_nil.eq, ⟨ha, hp_nil.eq ▸ hb⟩, hp_nil⟩
  · have hdisj : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB ↦ by
      have hle := hmin z hzA z hzB; rw [dist_self] at hle; omega
    exact Or.inr ⟨hdisj, Nat.pos_of_ne_zero hlen0,
      Set.disjoint_left.mp hdisj ha, Set.disjoint_right.mp hdisj hb⟩

end MinDistAvoidingPath

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsTree.existsUnique_parity_edgeSet`: on `pathGraph 3`,
the two-element subset `{0, 2}` has even cardinality and admits a unique parity `T`-join. -/
theorem exists_parity_edgeSet_pathGraph_three :
    ∃! E₀ : Set (Sym2 (Fin 3)), E₀ ⊆ (pathGraph 3).edgeSet ∧
      ∀ v : Fin 3, Odd {e ∈ E₀ | v ∈ e}.ncard ↔ v ∈ ({0, 2} : Set (Fin 3)) := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have heven : Even ({0, 2} : Set (Fin 3)).ncard := by
    rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
    exact ⟨1, rfl⟩
  exact hT.existsUnique_parity_edgeSet heven

/-- Sharpness witness for the even-cardinality hypothesis in `IsTree.existsUnique_parity_edgeSet`:
on the tree `pathGraph 2`, the singleton `{0}` has odd cardinality and admits no edge subset with
odd degree precisely at `{0}`. -/
theorem not_exists_parity_edgeSet_pathGraph_two_singleton :
    ¬ ∃ E₀ : Set (Sym2 (Fin 2)), E₀ ⊆ (pathGraph 2).edgeSet ∧
      ∀ v : Fin 2, Odd {e ∈ E₀ | v ∈ e}.ncard ↔ v ∈ ({0} : Set (Fin 2)) := by
  rintro ⟨E₀, hE₀, hodd⟩
  have heq : {e ∈ E₀ | (0 : Fin 2) ∈ e} = {e ∈ E₀ | (1 : Fin 2) ∈ e} := by
    ext e
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨he, hmem⟩ <;> refine ⟨he, ?_⟩ <;>
    · have hadj := hE₀ he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : (pathGraph 2).Adj a b := (pathGraph 2).mem_edgeSet.mp hadj
        fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
  have h0 := (hodd 0).mpr (by simp)
  rw [heq] at h0
  have h1 := (hodd 1).mp h0
  simp at h1

/-- Positive `[Nontrivial]` witness for `IsTree.mem_uniquePath_of_four_point`: on `pathGraph 4`,
the vertices `1` and `2` satisfy `2 ∈ P(3, 1)` and `1 ∈ P(0, 2)`, hence both lie on `P(0, 3)`. -/
theorem mem_uniquePath_pathGraph_four_witness :
    let hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
    (1 : Fin 4) ∈ (hT.uniquePath 0 3).support ∧ (2 : Fin 4) ∈ (hT.uniquePath 0 3).support := by
  let hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have h31 : (2 : Fin 4) ∈ (hT.uniquePath 3 1).support := by
    let p : (pathGraph 4).Walk 3 1 :=
      Walk.cons (by decide : (pathGraph 4).Adj 3 2)
        (Walk.cons (by decide : (pathGraph 4).Adj 2 1) Walk.nil)
    have hp : p.IsPath := Walk.IsPath.mk' (by decide)
    rw [← hT.uniquePath_eq_of_isPath hp]
    simp [p]
  have h02 : (1 : Fin 4) ∈ (hT.uniquePath 0 2).support := by
    let p : (pathGraph 4).Walk 0 2 :=
      Walk.cons (by decide : (pathGraph 4).Adj 0 1)
        (Walk.cons (by decide : (pathGraph 4).Adj 1 2) Walk.nil)
    have hp : p.IsPath := Walk.IsPath.mk' (by decide)
    rw [← hT.uniquePath_eq_of_isPath hp]
    simp [p]
  exact hT.mem_uniquePath_of_four_point (by decide : (1 : Fin 4) ≠ 2) h31 h02

end Witnesses

end SimpleGraph
