module

public import PaperLib.Combinatorics.Ramsey.CliqueUnion

import PaperLib.Combinatorics.SimpleGraph.Brooks

/-!
# Small Triangle vs. Disjoint-Quadruple Ramsey Bounds

This module proves the small-triangle Ramsey upper bounds $R(K_3, 2 K_4) \le 11$ and
$R(K_3, n K_4) \le 4n + 3$ ($n \ge 2$) for `SimpleGraph.cliqueUnion`, combining degree-case
analysis (`d(v) ≥ 7`, `d(v) = 6`, `d(v) = 5`, `d(v) = 4`) via the `5`-vertex complement cycle
extraction of `PaperLib.Combinatorics.Ramsey.CliqueUnion` with Brooks' theorem
(`PaperLib.Combinatorics.SimpleGraph.Brooks`) when every vertex has degree at most `3`.

## Main declarations

- `SimpleGraph.edgeRamseyNumber₂_top_three_cliqueUnion_four_two_le`:
  upper bound $R(K_3, 2 K_4) \le 11$.
- `SimpleGraph.cliqueUnion_four_compl_or_top_three_of_card_ge`,
  `SimpleGraph.edgeRamseyNumber₂_top_three_cliqueUnion_four_le`:
  induced-subgraph extraction and the linear upper bound $R(K_3, n K_4) \le 4n + 3$ ($n \ge 2$).

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Degree Case Analysis and Brooks Coloring for `R(K_3, 2 K_4) ≤ 11` -/

section DegreeCases

private lemma isClique_compl_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (v : V) :
    Gᶜ.IsClique (G.neighborFinset v : Set V) := by
  classical
  intro x hx y hy hne
  exact (G.compl_adj x y).mpr ⟨hne, fun hxy ↦ hG {v, x, y} (is3Clique_triple_iff.mpr
    ⟨(mem_neighborFinset G v x).mp hx, (mem_neighborFinset G v y).mp hy, hxy⟩)⟩

private lemma exists_subset_isNClique_of_isClique {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {r : ℕ} (hS : G.IsClique (S : Set V)) (hr : r ≤ S.card) :
    ∃ T, T ⊆ S ∧ G.IsNClique r T :=
  let ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  ⟨T, hTS, hS.subset (Finset.coe_subset.mpr hTS), hTcard⟩

private lemma not_isNClique_of_cliqueFree_induce {V : Type*} {G : SimpleGraph V} {W U : Finset V}
    {r : ℕ} (hW : (G.induce (W : Set V)).CliqueFree r) (hUW : U ⊆ W) : ¬ G.IsNClique r U := by
  intro hU
  let emb : U ↪ (W : Set V) :=
    ⟨fun z ↦ ⟨z.val, hUW z.property⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z :
        (W : Set V) ↦ z.val) h)⟩
  refine hW (U.attach.map emb) ⟨?_, by simp [hU.card_eq]⟩
  rintro ⟨a, _⟩ ham ⟨b, _⟩ hbm hne
  obtain ⟨⟨a', ha'⟩, -, ha_eq⟩ := Finset.mem_map.mp ham
  obtain ⟨⟨b', hb'⟩, -, hb_eq⟩ := Finset.mem_map.mp hbm
  have ha_eq' : a = a' := (congrArg (fun z : (W : Set V) ↦ z.val) ha_eq).symm
  have hb_eq' : b = b' := (congrArg (fun z : (W : Set V) ↦ z.val) hb_eq).symm
  exact hU.isClique (ha_eq' ▸ ha') (hb_eq' ▸ hb') (fun h ↦ hne (Subtype.ext h))

private lemma card_sdiff_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 11) (v : V) :
    ((Finset.univ.erase v) \ G.neighborFinset v).card = 10 - G.degree v := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨((mem_neighborFinset G v u).mp hu).ne', Finset.mem_univ _⟩
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, hcard, card_neighborFinset_eq_degree]

private lemma two_four_compl_of_outside_three {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : Finset V}
    (hN_cl : Gᶜ.IsClique (N : Set V)) {w : V} (hw_notN : w ∉ N)
    (hw3 : 3 ≤ (N.filter (fun u ↦ ¬ G.Adj w u)).card) (hN7 : 7 ≤ N.card) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  obtain ⟨U, hUN, hUcard⟩ := Finset.exists_subset_card_eq hw3
  have hU_N : U ⊆ N := hUN.trans (Finset.filter_subset _ _)
  have hQ1 : Gᶜ.IsNClique 4 (insert w U) :=
    IsNClique.insert ⟨hN_cl.subset (Finset.coe_subset.mpr hU_N), hUcard⟩ fun u hu ↦
      (G.compl_adj w u).mpr ⟨fun h ↦ hw_notN (h ▸ hU_N hu), (Finset.mem_filter.mp (hUN hu)).2⟩
  obtain ⟨Q2, hQ2N, hQ2⟩ := exists_subset_isNClique_of_isClique
    (hN_cl.subset (Finset.coe_subset.mpr Finset.sdiff_subset))
    (by rw [Finset.card_sdiff_of_subset hU_N]; omega : 4 ≤ (N \ U).card)
  exact cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2
    (Finset.disjoint_insert_left.mpr ⟨fun h ↦ hw_notN (Finset.sdiff_subset (hQ2N h)),
      Finset.disjoint_left.mpr fun x hxU hx2 ↦ (Finset.mem_sdiff.mp (hQ2N hx2)).2 hxU⟩)

private lemma two_four_compl_of_exists_compl_three_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {v : V} (hN4 : 4 ≤ G.degree v)
    (hex : ∃ T, T ⊆ (Finset.univ.erase v) \ G.neighborFinset v ∧ Gᶜ.IsNClique 3 T) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  let N := G.neighborFinset v
  have hN_cl : Gᶜ.IsClique (N : Set V) := isClique_compl_neighborFinset hG v
  obtain ⟨T, hTW, hT⟩ := hex
  have hQ1 : Gᶜ.IsNClique 4 (insert v T) := hT.insert fun u hu ↦
    (G.compl_adj v u).mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTW hu)).1).1.symm,
      fun hadj ↦ (Finset.mem_sdiff.mp (hTW hu)).2 ((mem_neighborFinset G v u).mpr hadj)⟩
  obtain ⟨Q2, hQ2N, hQ2⟩ := exists_subset_isNClique_of_isClique (r := 4) hN_cl
    (by rw [card_neighborFinset_eq_degree]; exact hN4)
  exact cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2
    (Finset.disjoint_insert_left.mpr
      ⟨fun h ↦ ((mem_neighborFinset G v v).mp (hQ2N h)).ne rfl,
      Finset.disjoint_left.mpr fun x hxT hx2 ↦ (Finset.mem_sdiff.mp (hTW hxT)).2 (hQ2N hx2)⟩)

private lemma two_four_compl_of_not_cliqueFree_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (v : V) (hN4 : 4 ≤ G.degree v)
    (hnot : ¬ (Gᶜ.induce
      (((Finset.univ.erase v) \ G.neighborFinset v : Finset V) : Set V)).CliqueFree 3) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  rw [CliqueFree] at hnot; push Not at hnot; obtain ⟨T, hT⟩ := hnot
  rw [isNClique_induce_iff] at hT
  refine two_four_compl_of_exists_compl_three_sdiff hG hN4 ⟨T.map (.subtype _), fun z hz ↦ ?_, hT⟩
  obtain ⟨⟨z', hzW⟩, -, rfl⟩ := Finset.mem_map.mp hz; exact hzW

private lemma two_four_compl_of_deg_ge_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hcard : Fintype.card V = 11)
    {v : V} (hv : 7 ≤ G.degree v) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  let N := G.neighborFinset v
  have hN_cl : Gᶜ.IsClique (N : Set V) := isClique_compl_neighborFinset hG v
  by_cases h8 : 8 ≤ G.degree v
  · exact cliqueUnion_const_two_compl_four_of_isClique_eight hN_cl
      (by rwa [card_neighborFinset_eq_degree])
  · have hdeg7 : G.degree v = 7 := by omega
    have hN_card : N.card = 7 := by rw [card_neighborFinset_eq_degree, hdeg7]
    let W : Finset V := (Finset.univ.erase v) \ N
    have hW_card : W.card = 3 := by rw [card_sdiff_neighborFinset hcard v, hdeg7]
    by_cases hex : ∃ w ∈ W, 3 ≤ (N.filter (fun u ↦ ¬ G.Adj w u)).card
    · obtain ⟨w, hwW, hwc⟩ := hex
      exact two_four_compl_of_outside_three hN_cl (Finset.mem_sdiff.mp hwW).2 hwc (by omega)
    · push Not at hex
      have hW_cl : Gᶜ.IsNClique 3 W := by
        refine ⟨fun w₁ hw₁ w₂ hw₂ hne ↦ (G.compl_adj w₁ w₂).mpr ⟨hne, fun hadj ↦ ?_⟩, hW_card⟩
        have hge5 : ∀ w ∈ W, 5 ≤ (N.filter (G.Adj w)).card := fun w hw ↦ by
          have := hex w hw
          have hsum := Finset.card_filter_add_card_filter_not (s := N) (p := G.Adj w)
          omega
        have hinter : ((N.filter (G.Adj w₁)) ∩ (N.filter (G.Adj w₂))).Nonempty := by
          rw [← Finset.card_pos]
          have huc := Finset.card_union_add_card_inter
            (N.filter (G.Adj w₁)) (N.filter (G.Adj w₂))
          have hu : (N.filter (G.Adj w₁) ∪ N.filter (G.Adj w₂)).card ≤ N.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))
          have := hge5 w₁ hw₁; have := hge5 w₂ hw₂; omega
        obtain ⟨u, hu⟩ := hinter
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hu
        exact hG {w₁, w₂, u} (is3Clique_triple_iff.mpr ⟨hadj, hu.1.2, hu.2.2⟩)
      exact two_four_compl_of_exists_compl_three_sdiff hG (v := v) (by omega)
        ⟨W, Finset.Subset.rfl, hW_cl⟩

private lemma exists_disjoint_three_subsets_of_union_eq {V : Type*} [DecidableEq V]
    {N A B : Finset V} (hN : N.card = 6) (hAN : A ⊆ N) (hBN : B ⊆ N) (hAB : A ∪ B = N)
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) :
    ∃ N₁ N₂ : Finset V, N₁ ⊆ A ∧ N₂ ⊆ B ∧ Disjoint N₁ N₂ ∧ N₁.card = 3 ∧ N₂.card = 3 := by
  have hNA_sub : N \ B ⊆ A := fun x hx ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxB⟩
    rw [← hAB, Finset.mem_union] at hxN
    exact hxN.resolve_right hxB
  have hNA_card : (N \ B).card ≤ 3 := by rw [Finset.card_sdiff_of_subset hBN, hN]; omega
  have hA_diff_card : 3 - (N \ B).card ≤ (A \ (N \ B)).card := by
    rw [Finset.card_sdiff_of_subset hNA_sub]; omega
  obtain ⟨R, hRA, hRcard⟩ := Finset.exists_subset_card_eq hA_diff_card
  let N₁ := (N \ B) ∪ R
  let N₂ := N \ N₁
  have hdisj : Disjoint (N \ B) R :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (hRA hx2)).2 hx1
  have hN₁A : N₁ ⊆ A := Finset.union_subset hNA_sub (hRA.trans Finset.sdiff_subset)
  have hN₁c : N₁.card = 3 := by rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
  have hN₂B : N₂ ⊆ B := fun x hx ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hx1⟩
    by_contra hxB
    exact hx1 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxN, hxB⟩))
  have hN₂c : N₂.card = 3 := by rw [Finset.card_sdiff_of_subset (hN₁A.trans hAN), hN, hN₁c]
  exact ⟨N₁, N₂, hN₁A, hN₂B, disjoint_sdiff_self_right, hN₁c, hN₂c⟩

private lemma exists_two_disjoint_edges_of_card_four {V : Type*}
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {W : Finset V} (hW : W.card = 4)
    (hW_free : (Gᶜ.induce (W : Set V)).CliqueFree 3) :
    ∃ a b c d : V, a ∈ W ∧ b ∈ W ∧ c ∈ W ∧ d ∈ W ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj c d := by
  classical
  by_cases hedge : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj a b
  · obtain ⟨a, ha, b, hb, hab, hadj_ab⟩ := hedge
    have hrem_card : (W \ {a, b}).card = 2 := by
      have hsub : ({a, b} : Finset V) ⊆ W := Finset.insert_subset_iff.mpr
        ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      rw [Finset.card_sdiff_of_subset hsub, hW, Finset.card_pair hab]
    obtain ⟨c, d, hcd, hWcd⟩ := Finset.card_eq_two.mp hrem_card
    have hcW : c ∈ W := (Finset.mem_sdiff.mp (hWcd ▸ Finset.mem_insert_self _ _)).1
    have hdW : d ∈ W := (Finset.mem_sdiff.mp
      (hWcd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    have hne_c : c ≠ a ∧ c ≠ b := by
      have h := (Finset.mem_sdiff.mp (hWcd ▸ Finset.mem_insert_self _ _)).2
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
    have hne_d : d ≠ a ∧ d ≠ b := by
      have h := (Finset.mem_sdiff.mp
        (hWcd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
    by_cases hadj_cd : G.Adj c d
    · exact ⟨a, b, c, d, ha, hb, hcW, hdW, hab, hne_c.1.symm, hne_d.1.symm,
        hne_c.2.symm, hne_d.2.symm, hcd, hadj_ab, hadj_cd⟩
    · have hGc_cd : Gᶜ.Adj c d := (G.compl_adj c d).mpr ⟨hcd, hadj_cd⟩
      have hadj_or : ∀ x ∈ W, x ≠ c → x ≠ d → G.Adj x c ∨ G.Adj x d := fun x hxW hxc hxd ↦ by
        by_contra hno; rw [not_or] at hno
        have hsub : ({x, c, d} : Finset V) ⊆ W := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxW
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact hcW
            · rw [Finset.mem_singleton.mp hz'']; exact hdW
        exact not_isNClique_of_cliqueFree_induce hW_free hsub
          (is3Clique_triple_iff.mpr ⟨(G.compl_adj x c).mpr ⟨hxc, hno.1⟩,
            (G.compl_adj x d).mpr ⟨hxd, hno.2⟩, hGc_cd⟩)
      rcases hadj_or a ha hne_c.1.symm hne_d.1.symm with hac | had <;>
        rcases hadj_or b hb hne_c.2.symm hne_d.2.symm with hbc | hbd
      · exact absurd (is3Clique_triple_iff.mpr ⟨hadj_ab, hac, hbc⟩) (hG {a, b, c})
      · exact ⟨a, c, b, d, ha, hcW, hb, hdW, hne_c.1.symm, hab, hne_d.1.symm,
          hne_c.2, hcd, hne_d.2.symm, hac, hbd⟩
      · exact ⟨a, d, b, c, ha, hdW, hb, hcW, hne_d.1.symm, hab, hne_c.1.symm,
          hne_d.2, hcd.symm, hne_c.2.symm, had, hbc⟩
      · exact absurd (is3Clique_triple_iff.mpr ⟨hadj_ab, had, hbd⟩) (hG {a, b, d})
  · push Not at hedge
    have hW_cl : Gᶜ.IsClique (W : Set V) := fun x hx y hy hne ↦
      (G.compl_adj x y).mpr ⟨hne, hedge x hx y hy hne⟩
    obtain ⟨U, hUW, hU⟩ := exists_subset_isNClique_of_isClique hW_cl (by omega : 3 ≤ W.card)
    exact absurd hU (not_isNClique_of_cliqueFree_induce hW_free hUW)

private lemma two_four_compl_of_pair_inter_six {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : Finset V}
    (hN_cl : Gᶜ.IsClique (N : Set V)) (hN_card : N.card = 6)
    {x y : V} (hxN : x ∉ N) (hyN : y ∉ N) (hxy : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hinter : 2 ≤ (N.filter (fun u ↦ ¬ G.Adj x u) ∩ N.filter (fun u ↦ ¬ G.Adj y u)).card) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  obtain ⟨U, hUinter, hUcard⟩ := Finset.exists_subset_card_eq hinter
  have hUN : U ⊆ N := hUinter.trans (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
  have hxyU_cl : Gᶜ.IsNClique 4 (insert x (insert y U)) := by
    have hU_cl : Gᶜ.IsNClique 2 U := ⟨hN_cl.subset (Finset.coe_subset.mpr hUN), hUcard⟩
    have hyU : Gᶜ.IsNClique 3 (insert y U) := hU_cl.insert fun u hu ↦
      (G.compl_adj y u).mpr ⟨fun h ↦ hyN (h ▸ hUN hu),
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hUinter hu)).2).2⟩
    refine hyU.insert fun u hu ↦ ?_
    rcases Finset.mem_insert.mp hu with huy | hu'
    · rw [huy]; exact (G.compl_adj x y).mpr ⟨hxy, hxy_nadj⟩
    · exact (G.compl_adj x u).mpr ⟨fun h ↦ hxN (h ▸ hUN hu'),
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hUinter hu')).1).2⟩
  have hrem_card : 4 ≤ (N \ U).card := by rw [Finset.card_sdiff_of_subset hUN, hN_card, hUcard]
  obtain ⟨Q2, hQ2N, hQ2⟩ := exists_subset_isNClique_of_isClique
    (hN_cl.subset (Finset.coe_subset.mpr Finset.sdiff_subset)) hrem_card
  refine cliqueUnion_const_two_of_disjoint_isNClique hxyU_cl hQ2 ?_
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases Finset.mem_insert.mp hz1 with rfl | hz1'
  · exact hxN (Finset.sdiff_subset (hQ2N hz2))
  · rcases Finset.mem_insert.mp hz1' with rfl | hz1''
    · exact hyN (Finset.sdiff_subset (hQ2N hz2))
    · exact (Finset.mem_sdiff.mp (hQ2N hz2)).2 hz1''

private lemma two_four_compl_of_deg_eq_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hcard : Fintype.card V = 11)
    {v : V} (hdeg6 : G.degree v = 6) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  let N := G.neighborFinset v
  have hN_cl : Gᶜ.IsClique (N : Set V) := isClique_compl_neighborFinset hG v
  have hN_card : N.card = 6 := by rw [card_neighborFinset_eq_degree, hdeg6]
  let W : Finset V := (Finset.univ.erase v) \ N
  have hW_card : W.card = 4 := by rw [card_sdiff_neighborFinset hcard v, hdeg6]
  by_cases hW_free : (Gᶜ.induce (W : Set V)).CliqueFree 3
  · obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hadj_ab, hadj_cd⟩ :=
      exists_two_disjoint_edges_of_card_four hG hW_card hW_free
    let A : V → Finset V := fun w ↦ N.filter (fun u ↦ ¬ G.Adj w u)
    have hA_union : ∀ x y : V, G.Adj x y → A x ∪ A y = N := fun x y hxy ↦ by
      ext u
      simp only [A, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun huN ↦ ?_⟩
      by_cases hxu : G.Adj x u
      · exact Or.inr ⟨huN, fun hyu ↦ hG {x, y, u} (is3Clique_triple_iff.mpr ⟨hxy, hxu, hyu⟩)⟩
      · exact Or.inl ⟨huN, hxu⟩
    have hpair_N : ∀ x y : V, x ∈ W → y ∈ W → x ≠ y →
        3 ≤ (A x).card → 3 ≤ (A y).card → A x ∪ A y = N →
        cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
      intro x y hxW hyW hxy hx3 hy3 hun
      obtain ⟨N₁, N₂, hN₁A, hN₂A, hdisj, hN₁c, hN₂c⟩ :=
        exists_disjoint_three_subsets_of_union_eq hN_card (Finset.filter_subset _ _)
          (Finset.filter_subset _ _) hun hx3 hy3
      have hxN : x ∉ N := (Finset.mem_sdiff.mp hxW).2
      have hyN : y ∉ N := (Finset.mem_sdiff.mp hyW).2
      have hQ_ins : ∀ z : V, z ∉ N → ∀ S ⊆ A z, S.card = 3 → Gᶜ.IsNClique 4 (insert z S) :=
        fun z hzN S hSA hSc ↦ IsNClique.insert
          ⟨hN_cl.subset (Finset.coe_subset.mpr (hSA.trans (Finset.filter_subset _ _))), hSc⟩
          fun u hu ↦ (G.compl_adj z u).mpr
            ⟨fun h ↦ hzN (h ▸ Finset.filter_subset _ _ (hSA hu)), (Finset.mem_filter.mp (hSA hu)).2⟩
      refine cliqueUnion_const_two_of_disjoint_isNClique (hQ_ins x hxN N₁ hN₁A hN₁c)
        (hQ_ins y hyN N₂ hN₂A hN₂c) (Finset.disjoint_left.mpr ?_)
      intro z hz1 hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
        rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact hxy h2
      · exact hxN (Finset.filter_subset _ _ (hN₂A hz2'))
      · exact hyN (h2 ▸ Finset.filter_subset _ _ (hN₁A hz1'))
      · exact Finset.disjoint_left.mp hdisj hz1' hz2'
    have hsum6 : ∀ x y : V, G.Adj x y → 6 ≤ (A x).card + (A y).card := fun x y hxy ↦ by
      have huc := Finset.card_union_le (A x) (A y)
      rw [hA_union x y hxy, hN_card] at huc; exact huc
    by_cases h_ab : 3 ≤ (A a).card ∧ 3 ≤ (A b).card
    · exact hpair_N a b ha hb hab h_ab.1 h_ab.2 (hA_union a b hadj_ab)
    · by_cases h_cd : 3 ≤ (A c).card ∧ 3 ≤ (A d).card
      · exact hpair_N c d hc hd hcd h_cd.1 h_cd.2 (hA_union c d hadj_cd)
      · have hpick : ∀ p q : V, p ∈ W → q ∈ W → G.Adj p q → ¬ (3 ≤ (A p).card ∧ 3 ≤ (A q).card) →
            ∃ z ∈ W, 4 ≤ (A z).card ∧ (z = p ∨ z = q) := fun p q hp hq hpq _ ↦ by
          have := hsum6 p q hpq
          by_cases hle : (A p).card ≤ (A q).card
          · exact ⟨q, hq, by omega, Or.inr rfl⟩
          · exact ⟨p, hp, by omega, Or.inl rfl⟩
        obtain ⟨x, hxW, hx4, hxa⟩ := hpick a b ha hb hadj_ab h_ab
        obtain ⟨y, hyW, hy4, hyc⟩ := hpick c d hc hd hadj_cd h_cd
        have hxy : x ≠ y := by
          rcases hxa with rfl | rfl <;> rcases hyc with rfl | rfl <;> assumption
        by_cases hadj_xy : G.Adj x y
        · exact hpair_N x y hxW hyW hxy (by omega) (by omega) (hA_union x y hadj_xy)
        · have hinter : 2 ≤ (A x ∩ A y).card := by
            have huc := Finset.card_union_add_card_inter (A x) (A y)
            have hu : (A x ∪ A y).card ≤ N.card := Finset.card_le_card
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            omega
          exact two_four_compl_of_pair_inter_six hN_cl hN_card (Finset.mem_sdiff.mp hxW).2
            (Finset.mem_sdiff.mp hyW).2 hxy hadj_xy hinter
  · exact two_four_compl_of_not_cliqueFree_sdiff hG v (by omega) hW_free

private def inArcBool (k a : Fin 5) : Bool :=
  k == a + 2 || (k == a + 3 || k == a + 4)

private lemma mem_arc_of_inArcBool {k a : Fin 5} (h : inArcBool k a = true) :
    k = a + 2 ∨ k = a + 3 ∨ k = a + 4 := by
  simpa [inArcBool, Bool.or_eq_true, beq_iff_eq] using h

private def quadEdgePtRow (b c x y : Fin 5) : Bool :=
  x != y && x + 1 != y && (
    (inArcBool x b && inArcBool (x + 1) b && inArcBool x c && inArcBool (x + 1) c &&
      inArcBool y 0) ||
    (inArcBool x 0 && inArcBool (x + 1) 0 && inArcBool x b && inArcBool (x + 1) b &&
      inArcBool y 0 && inArcBool y c) ||
    (inArcBool x 0 && inArcBool (x + 1) 0 && inArcBool x c && inArcBool (x + 1) c &&
      inArcBool y 0 && inArcBool y b) ||
    (inArcBool x 0 && inArcBool (x + 1) 0 && inArcBool y 0 && inArcBool y b && inArcBool y c))

private lemma quadEdgePtBool_all : ∀ b c : Fin 5,
    (b == 1 && c == 2 || b == 2 && c == 1 || b == 2 && c == 3 ||
      b == 3 && c == 2 || b == 3 && c == 4 || b == 4 && c == 3) ||
    (List.finRange 5).any (fun x ↦ (List.finRange 5).any (quadEdgePtRow b c x)) = true := by
  decide

private lemma two_four_compl_of_deg_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hcard : Fintype.card V = 11)
    {v : V} (hdeg5 : G.degree v = 5) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  let N := G.neighborFinset v
  have hN_cl : Gᶜ.IsClique (N : Set V) := isClique_compl_neighborFinset hG v
  have hN_card : N.card = 5 := by rw [card_neighborFinset_eq_degree, hdeg5]
  let W : Finset V := (Finset.univ.erase v) \ N
  have hW_card : W.card = 5 := by rw [card_sdiff_neighborFinset hcard v, hdeg5]
  by_cases hW_free : (Gᶜ.induce (W : Set V)).CliqueFree 3
  · obtain ⟨w, hw_inj, hw_mem, hw_cyc, hw_edge⟩ :=
      exists_cycleFive_compl_of_card_five hG hW_card hW_free
    let eN : Fin 5 ≃ N := (Fintype.equivFinOfCardEq (by simp [hN_card])).symm
    let u : Fin 5 → V := fun j ↦ (eN j).val
    have hu_inj : Function.Injective u := fun i j h ↦ eN.injective (Subtype.ext h)
    have hu_mem : ∀ j, u j ∈ N := fun j ↦ (eN j).property
    have hu_adj : ∀ {i j : Fin 5}, i ≠ j → Gᶜ.Adj (u i) (u j) := fun {i j} hij ↦
      hN_cl (hu_mem i) (hu_mem j) (hu_inj.ne hij)
    have hNW_disj : ∀ j k, u j ≠ w k := fun j k heq ↦
      (Finset.mem_sdiff.mp (hw_mem k)).2 (heq ▸ hu_mem j)
    choose f hf using fun j : Fin 5 ↦
      exists_arc_of_subset_cycleFive hG hw_inj hw_mem hw_edge
        (fun h ↦ (Finset.mem_sdiff.mp h).2 (hu_mem j)) hW_free hW_card
    have hmake_pair : ∀ (p q r s t : Fin 5), p ≠ q → p ≠ r → p ≠ s → p ≠ t →
        q ≠ r → q ≠ s → q ≠ t → r ≠ s → r ≠ t → s ≠ t →
        ∀ (x y : Fin 5), x ≠ y → x + 1 ≠ y →
        (x = f p + 2 ∨ x = f p + 3 ∨ x = f p + 4) →
        (x + 1 = f p + 2 ∨ x + 1 = f p + 3 ∨ x + 1 = f p + 4) →
        (x = f q + 2 ∨ x = f q + 3 ∨ x = f q + 4) →
        (x + 1 = f q + 2 ∨ x + 1 = f q + 3 ∨ x + 1 = f q + 4) →
        (y = f r + 2 ∨ y = f r + 3 ∨ y = f r + 4) →
        (y = f s + 2 ∨ y = f s + 3 ∨ y = f s + 4) →
        (y = f t + 2 ∨ y = f t + 3 ∨ y = f t + 4) →
        cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
      intro p q r s t hpq hpr hps hpt hqr hqs hqt hrs hrt hst x y hxy hx1y
        hxp hxp1 hxq hxq1 hyr hys hyt
      have hQ1 : Gᶜ.IsNClique 4 {w x, w (x + 1), u p, u q} :=
        (is3Clique_triple_iff.mpr ⟨(hf p (x + 1) hxp1).symm, (hf q (x + 1) hxq1).symm,
          hu_adj hpq⟩).insert fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hw_cyc x
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact (hf p x hxp).symm
            · rw [Finset.mem_singleton.mp hz'']; exact (hf q x hxq).symm
      have hQ2 : Gᶜ.IsNClique 4 {w y, u r, u s, u t} :=
        (is3Clique_triple_iff.mpr ⟨hu_adj hrs, hu_adj hrt, hu_adj hst⟩).insert fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (hf r y hyr).symm
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact (hf s y hys).symm
            · rw [Finset.mem_singleton.mp hz'']; exact (hf t y hyt).symm
      refine cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2 (Finset.disjoint_left.mpr ?_)
      intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with h | h | h | h <;>
        first | exact hxy (hw_inj h) | exact hx1y (hw_inj h) | exact hNW_disj _ _ h
              | exact hNW_disj _ _ h.symm | exact hpr (hu_inj h) | exact hps (hu_inj h)
              | exact hpt (hu_inj h) | exact hqr (hu_inj h) | exact hqs (hu_inj h)
              | exact hqt (hu_inj h)
    have hmake_two_edges : ∀ (p q r s : Fin 5), p ≠ q → p ≠ r → p ≠ s →
        q ≠ r → q ≠ s → r ≠ s → ∀ i : Fin 5,
        (f p = i + 2 ∨ f p = i + 3) → (f q = i + 2 ∨ f q = i + 3) →
        (f r = i + 4 ∨ f r = i) → (f s = i + 4 ∨ f s = i) →
        cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
      intro p q r s hpq hpr hps hqr hqs hrs i hfp hfq hfr hfs
      have hcov1 : ∀ i a : Fin 5, a = i + 2 ∨ a = i + 3 →
          (i = a + 2 ∨ i = a + 3 ∨ i = a + 4) ∧
          (i + 1 = a + 2 ∨ i + 1 = a + 3 ∨ i + 1 = a + 4) := by decide
      have hcov2 : ∀ i a : Fin 5, a = i + 4 ∨ a = i →
          (i + 2 = a + 2 ∨ i + 2 = a + 3 ∨ i + 2 = a + 4) ∧
          (i + 3 = a + 2 ∨ i + 3 = a + 3 ∨ i + 3 = a + 4) := by decide
      have hQ1 : Gᶜ.IsNClique 4 {w i, w (i + 1), u p, u q} :=
        (is3Clique_triple_iff.mpr ⟨(hf p (i + 1) (hcov1 i _ hfp).2).symm,
          (hf q (i + 1) (hcov1 i _ hfq).2).symm, hu_adj hpq⟩).insert fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hw_cyc i
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact (hf p i (hcov1 i _ hfp).1).symm
            · rw [Finset.mem_singleton.mp hz'']; exact (hf q i (hcov1 i _ hfq).1).symm
      have hQ2 : Gᶜ.IsNClique 4 {w (i + 2), w (i + 3), u r, u s} :=
        (is3Clique_triple_iff.mpr ⟨(hf r (i + 3) (hcov2 i _ hfr).2).symm,
          (hf s (i + 3) (hcov2 i _ hfs).2).symm, hu_adj hrs⟩).insert fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · simpa [add_assoc] using hw_cyc (i + 2)
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact (hf r (i + 2) (hcov2 i _ hfr).1).symm
            · rw [Finset.mem_singleton.mp hz'']; exact (hf s (i + 2) (hcov2 i _ hfs).1).symm
      have hne5 : ∀ k : Fin 5, k ≠ k + 2 ∧ k ≠ k + 3 ∧ k + 1 ≠ k + 2 ∧ k + 1 ≠ k + 3 := by decide
      refine cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2 (Finset.disjoint_left.mpr ?_)
      intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with h | h | h | h <;>
        first | exact (hne5 i).1 (hw_inj h) | exact (hne5 i).2.1 (hw_inj h)
              | exact (hne5 i).2.2.1 (hw_inj h) | exact (hne5 i).2.2.2 (hw_inj h)
              | exact hNW_disj _ _ h | exact hNW_disj _ _ h.symm
              | exact hpr (hu_inj h) | exact hps (hu_inj h)
              | exact hqr (hu_inj h) | exact hqs (hu_inj h)
    let c : Fin 5 → ℕ := fun i ↦ (Finset.univ.filter (fun j : Fin 5 ↦ f j = i)).card
    have hc_sum : c 0 + c 1 + c 2 + c 3 + c 4 = 5 := by
      have hfib : ∑ i : Fin 5, c i = (Finset.univ : Finset (Fin 5)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp
        · intro i _ k _ hik
          exact Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ hik (h1.symm.trans h2)
      have huniv5 : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
      rw [Finset.card_univ, Fintype.card_fin, huniv5, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at hfib
      omega
    by_cases hcase1 : ∃ i : Fin 5, 2 ≤ c (i + 2) + c (i + 3) ∧ 2 ≤ c (i + 4) + c i
    · obtain ⟨i, h1, h2⟩ := hcase1
      have hpair_card : ∀ a b : Fin 5, a ≠ b →
          (Finset.univ.filter (fun j : Fin 5 ↦ f j = a ∨ f j = b)).card = c a + c b := by
        intro a b hab
        have hp : Finset.univ.filter (fun j : Fin 5 ↦ f j = a ∨ f j = b) =
            Finset.univ.filter (fun j : Fin 5 ↦ f j = a) ∪
            Finset.univ.filter (fun j : Fin 5 ↦ f j = b) := by ext j; simp
        rw [hp, Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun j _ h₁ h₂ ↦ hab (h₁.symm.trans h₂))]
      let A1 := Finset.univ.filter (fun j : Fin 5 ↦ f j = i + 2 ∨ f j = i + 3)
      let A2 := Finset.univ.filter (fun j : Fin 5 ↦ f j = i + 4 ∨ f j = i)
      have h23 : i + 2 ≠ i + 3 := fun h ↦ absurd (add_left_cancel h) (by decide)
      have h40 : i + 4 ≠ i := fun h ↦
        absurd (add_left_cancel (h.trans (add_zero i).symm)) (by decide)
      obtain ⟨S1, hS1A, hS1c⟩ := Finset.exists_subset_card_eq (s := A1) (n := 2)
        (by rw [show A1.card = c (i + 2) + c (i + 3) from hpair_card _ _ h23]; exact h1)
      obtain ⟨S2, hS2A, hS2c⟩ := Finset.exists_subset_card_eq (s := A2) (n := 2)
        (by rw [show A2.card = c (i + 4) + c i from hpair_card _ _ h40]; exact h2)
      obtain ⟨p, q, hpq, hS1⟩ := Finset.card_eq_two.mp hS1c
      obtain ⟨r, s, hrs, hS2⟩ := Finset.card_eq_two.mp hS2c
      have hp : p ∈ A1 := hS1A (hS1 ▸ Finset.mem_insert_self _ _)
      have hq : q ∈ A1 := hS1A (hS1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hr : r ∈ A2 := hS2A (hS2 ▸ Finset.mem_insert_self _ _)
      have hs : s ∈ A2 := hS2A (hS2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hdisj12 : ∀ a ∈ A1, ∀ b ∈ A2, a ≠ b := fun a ha b hb heq ↦ by
        rw [Finset.mem_filter] at ha hb; subst heq
        rcases ha.2 with h | h <;> rcases hb.2 with h' | h'
        · exact absurd (add_left_cancel (h.symm.trans h')) (by decide)
        · exact absurd (add_left_cancel (h.symm.trans (by simpa using h' : f a = i + 0)))
            (by decide)
        · exact absurd (add_left_cancel (h.symm.trans h')) (by decide)
        · exact absurd (add_left_cancel (h.symm.trans (by simpa using h' : f a = i + 0)))
            (by decide)
      exact hmake_two_edges p q r s hpq (hdisj12 p hp r hr) (hdisj12 p hp s hs)
        (hdisj12 q hq r hr) (hdisj12 q hq s hs) hrs i
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2
    · have hex3 : ∃ i : Fin 5, 3 ≤ c i := by
        by_contra! hle2
        have hle := fun k : Fin 5 ↦ Nat.lt_succ_iff.mp (hle2 k)
        have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4
        have hn0 : ¬ (2 ≤ c 2 + c 3 ∧ 2 ≤ c 4 + c 0) := fun h ↦ hcase1 ⟨0, by simpa using h⟩
        have hn1 : ¬ (2 ≤ c 3 + c 4 ∧ 2 ≤ c 0 + c 1) := fun h ↦ hcase1 ⟨1, by simpa using h⟩
        have hn2 : ¬ (2 ≤ c 4 + c 0 ∧ 2 ≤ c 1 + c 2) := fun h ↦ hcase1 ⟨2, by simpa using h⟩
        have hn3 : ¬ (2 ≤ c 0 + c 1 ∧ 2 ≤ c 2 + c 3) := fun h ↦ hcase1 ⟨3, by simpa using h⟩
        have hn4 : ¬ (2 ≤ c 1 + c 2 ∧ 2 ≤ c 3 + c 4) := fun h ↦ hcase1 ⟨4, by simpa using h⟩
        omega
      obtain ⟨i₀, hi₀⟩ := hex3
      obtain ⟨S0, hS0B, hS0c⟩ := Finset.exists_subset_card_eq
        (hi₀ : 3 ≤ (Finset.univ.filter (fun j : Fin 5 ↦ f j = i₀)).card)
      let eS0 : Fin 3 ≃ S0 := (Fintype.equivFinOfCardEq (by simp [hS0c])).symm
      let p0 := (eS0 0).val; let p1 := (eS0 1).val; let p2 := (eS0 2).val
      have hp01 : p0 ≠ p1 := fun h ↦ absurd (eS0.injective (Subtype.ext h)) (by decide)
      have hp02 : p0 ≠ p2 := fun h ↦ absurd (eS0.injective (Subtype.ext h)) (by decide)
      have hp12 : p1 ≠ p2 := fun h ↦ absurd (eS0.injective (Subtype.ext h)) (by decide)
      have hS0_rem : (Finset.univ \ S0).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hS0c]
      obtain ⟨q1, q2, hq12, hrem_eq⟩ := Finset.card_eq_two.mp hS0_rem
      have hq1_not : q1 ∉ S0 := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self _ _)).2
      have hq2_not : q2 ∉ S0 := (Finset.mem_sdiff.mp
        (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      have hp0q1 : p0 ≠ q1 := fun h ↦ hq1_not (h ▸ (eS0 0).property)
      have hp0q2 : p0 ≠ q2 := fun h ↦ hq2_not (h ▸ (eS0 0).property)
      have hp1q1 : p1 ≠ q1 := fun h ↦ hq1_not (h ▸ (eS0 1).property)
      have hp1q2 : p1 ≠ q2 := fun h ↦ hq2_not (h ▸ (eS0 1).property)
      have hp2q1 : p2 ≠ q1 := fun h ↦ hq1_not (h ▸ (eS0 2).property)
      have hp2q2 : p2 ≠ q2 := fun h ↦ hq2_not (h ▸ (eS0 2).property)
      have hf0 : f p0 = i₀ ∧ f p1 = i₀ ∧ f p2 = i₀ :=
        ⟨(Finset.mem_filter.mp (hS0B (eS0 0).property)).2, (Finset.mem_filter.mp (hS0B
            (eS0 1).property)).2,
         (Finset.mem_filter.mp (hS0B (eS0 2).property)).2⟩
      let b := f q1 - i₀
      let c' := f q2 - i₀
      have hfq1 : f q1 = i₀ + b := (add_sub_cancel i₀ (f q1)).symm
      have hfq2 : f q2 = i₀ + c' := (add_sub_cancel i₀ (f q2)).symm
      have hnot_bad : ¬ ((b = 1 ∧ c' = 2) ∨ (b = 2 ∧ c' = 1) ∨ (b = 2 ∧ c' = 3) ∨
          (b = 3 ∧ c' = 2) ∨ (b = 3 ∧ c' = 4) ∨ (b = 4 ∧ c' = 3)) := by
        have hpair_ge : ∀ x y : Fin 5, (b = x ∧ c' = y) ∨ (b = y ∧ c' = x) →
            2 ≤ c (i₀ + x) + c (i₀ + y) := fun x y hxy ↦ by
          have hsub : ({q1, q2} : Finset (Fin 5)) ⊆
              Finset.univ.filter (fun j : Fin 5 ↦ f j = i₀ + x) ∪
              Finset.univ.filter (fun j : Fin 5 ↦ f j = i₀ + y) := fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · rcases hxy with ⟨hbx, _⟩ | ⟨hby, _⟩
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rw [hfq1, hbx]⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rw [hfq1, hby]⟩)
            · rw [Finset.mem_singleton.mp hz']
              rcases hxy with ⟨_, hcy⟩ | ⟨_, hcx⟩
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rw [hfq2, hcy]⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rw [hfq2, hcx]⟩)
          have hcard2 := Finset.card_le_card hsub
          rw [Finset.card_pair hq12] at hcard2
          exact hcard2.trans (Finset.card_union_le _ _)
        have hbad2 : b = 1 ∧ c' = 2 ∨ b = 2 ∧ c' = 1 → False := fun h ↦ by
          refine hcase1 ⟨i₀ + 2, ?_, ?_⟩
          · rw [show i₀ + 2 + 3 = i₀ from by rw [add_assoc]; simp]; omega
          · rw [show i₀ + 2 + 4 = i₀ + 1 from by rw [add_assoc]; simp]; exact hpair_ge 1 2 h
        have hbad3 : b = 3 ∧ c' = 4 ∨ b = 4 ∧ c' = 3 → False := fun h ↦ by
          refine hcase1 ⟨i₀ + 1, ?_, ?_⟩
          · rw [show i₀ + 1 + 2 = i₀ + 3 from by rw [add_assoc]; rfl,
              show i₀ + 1 + 3 = i₀ + 4 from by rw [add_assoc]; rfl]
            exact hpair_ge 3 4 h
          · rw [show i₀ + 1 + 4 = i₀ from by rw [add_assoc]; simp]; omega
        rintro (h | h | h | h | h | h)
        · exact hbad2 (Or.inl h)
        · exact hbad2 (Or.inr h)
        · exact hcase1 ⟨i₀, hpair_ge 2 3 (Or.inl h), by omega⟩
        · exact hcase1 ⟨i₀, hpair_ge 2 3 (Or.inr h), by omega⟩
        · exact hbad3 (Or.inl h)
        · exact hbad3 (Or.inr h)
      have hquad := quadEdgePtBool_all b c'
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hquad
      have hrow_ex : (List.finRange 5).any
          (fun x ↦ (List.finRange 5).any (quadEdgePtRow b c' x)) = true := by
        rcases hquad with (((((h | h) | h) | h) | h) | h) | h
        · exact absurd (Or.inl h) hnot_bad
        · exact absurd (Or.inr (Or.inl h)) hnot_bad
        · exact absurd (Or.inr (Or.inr (Or.inl h))) hnot_bad
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) hnot_bad
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hnot_bad
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) hnot_bad
        · exact h
      simp only [List.any_eq_true, List.mem_finRange, true_and] at hrow_ex
      obtain ⟨x, y, hrow⟩ := hrow_ex
      simp only [quadEdgePtRow, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hrow
      rcases hrow with ⟨⟨hxy, hx1y⟩, hcases⟩
      have hshift : ∀ {k a : Fin 5}, inArcBool k a = true → ∀ {j : Fin 5}, f j = i₀ + a →
          (i₀ + k = f j + 2 ∨ i₀ + k = f j + 3 ∨ i₀ + k = f j + 4) := by
        intro k a hk j hj
        rcases mem_arc_of_inArcBool hk with h2 | h3 | h4
        · left; rw [hj, h2, add_assoc]
        · right; left; rw [hj, h3, add_assoc]
        · right; right; rw [hj, h4, add_assoc]
      have hx_ne : i₀ + x ≠ i₀ + y := fun h ↦ hxy (add_left_cancel h)
      have hx1_ne : (i₀ + x) + 1 ≠ i₀ + y := fun h ↦
        hx1y (add_left_cancel ((add_assoc i₀ x 1).symm.trans h))
      have hxp1 : ∀ {a : Fin 5}, inArcBool (x + 1) a = true → ∀ {j : Fin 5}, f j = i₀ + a →
          ((i₀ + x) + 1 = f j + 2 ∨ (i₀ + x) + 1 = f j + 3 ∨ (i₀ + x) + 1 = f j + 4) := by
        intro a ha j hj; rw [add_assoc]; exact hshift ha hj
      have hf0' : f p0 = i₀ + 0 ∧ f p1 = i₀ + 0 ∧ f p2 = i₀ + 0 := by simpa using hf0
      rcases hcases with ((⟨⟨⟨⟨hxb, hx1b⟩, hxc⟩, hx1c⟩, hy0⟩ |
          ⟨⟨⟨⟨⟨hx0, hx10⟩, hxb⟩, hx1b⟩, hy0⟩, hyc⟩) |
          ⟨⟨⟨⟨⟨hx0, hx10⟩, hxc⟩, hx1c⟩, hy0⟩, hyb⟩) |
          ⟨⟨⟨⟨hx0, hx10⟩, hy0⟩, hyb⟩, hyc⟩
      · exact hmake_pair q1 q2 p0 p1 p2 hq12 hp0q1.symm hp1q1.symm hp2q1.symm
          hp0q2.symm hp1q2.symm hp2q2.symm hp01 hp02 hp12 (i₀ + x) (i₀ + y) hx_ne hx1_ne
          (hshift hxb hfq1) (hxp1 hx1b hfq1) (hshift hxc hfq2) (hxp1 hx1c hfq2)
          (hshift hy0 hf0'.1) (hshift hy0 hf0'.2.1) (hshift hy0 hf0'.2.2)
      · exact hmake_pair p0 q1 p1 p2 q2 hp0q1 hp01 hp02 hp0q2 hp1q1.symm hp2q1.symm
          hq12 hp12 hp1q2 hp2q2 (i₀ + x) (i₀ + y) hx_ne hx1_ne
          (hshift hx0 hf0'.1) (hxp1 hx10 hf0'.1) (hshift hxb hfq1) (hxp1 hx1b hfq1)
          (hshift hy0 hf0'.2.1) (hshift hy0 hf0'.2.2) (hshift hyc hfq2)
      · exact hmake_pair p0 q2 p1 p2 q1 hp0q2 hp01 hp02 hp0q1 hp1q2.symm hp2q2.symm
          hq12.symm hp12 hp1q1 hp2q1 (i₀ + x) (i₀ + y) hx_ne hx1_ne
          (hshift hx0 hf0'.1) (hxp1 hx10 hf0'.1) (hshift hxc hfq2) (hxp1 hx1c hfq2)
          (hshift hy0 hf0'.2.1) (hshift hy0 hf0'.2.2) (hshift hyb hfq1)
      · exact hmake_pair p0 p1 p2 q1 q2 hp01 hp02 hp0q1 hp0q2 hp12 hp1q1 hp1q2
          hp2q1 hp2q2 hq12 (i₀ + x) (i₀ + y) hx_ne hx1_ne
          (hshift hx0 hf0'.1) (hxp1 hx10 hf0'.1) (hshift hx0 hf0'.2.1) (hxp1 hx10 hf0'.2.1)
          (hshift hy0 hf0'.2.2) (hshift hyb hfq1) (hshift hyc hfq2)
  · exact two_four_compl_of_not_cliqueFree_sdiff hG v (by omega) hW_free

private lemma two_four_compl_of_deg_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hcard : Fintype.card V = 11)
    {v : V} (hdeg4 : G.degree v = 4) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  have hW_card : ((Finset.univ.erase v) \ G.neighborFinset v).card = 6 := by
    rw [card_sdiff_neighborFinset hcard v, hdeg4]
  exact two_four_compl_of_exists_compl_three_sdiff hG (v := v) (by omega)
    (exists_isNClique_three_compl_of_subset hG (by omega))

private lemma two_four_compl_of_forall_deg_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hcard : Fintype.card V = 11)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  have hG4 : G.CliqueFree 4 := fun s hs ↦ by
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by rw [hs.card_eq]; decide : 3 ≤ s.card)
    exact hG t ⟨hs.isClique.subset hts, ht⟩
  obtain ⟨col⟩ := colorable_of_maxDegree_le_of_cliqueFree (k := 3) le_rfl
    (G.maxDegree_le_of_forall_degree_le 3 hdeg) hG4
  let C : Fin 3 → Finset V := fun i ↦ Finset.univ.filter (fun v ↦ col v = i)
  have hC_cl : ∀ i, Gᶜ.IsClique (C i : Set V) := fun i x hx y hy hne ↦ (G.compl_adj x y).mpr
    ⟨hne, fun hadj ↦ col.valid hadj ((Finset.mem_filter.mp hx).2.trans
      (Finset.mem_filter.mp hy).2.symm)⟩
  have hC_disj : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := fun i j hij ↦
    Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hC_sum : (C 0).card + (C 1).card + (C 2).card = 11 := by
    have hbi : (Finset.univ.biUnion C).card = ∑ i : Fin 3, (C i).card :=
      Finset.card_biUnion fun i _ j _ hij ↦ hC_disj hij
    have huniv : Finset.univ.biUnion C = Finset.univ := by ext v; simp [C]
    have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv, Finset.card_univ, hcard, huniv3, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hbi
    omega
  obtain ⟨A, B, D, hAcl, hBcl, hDcl, hAB, hAD, hBD, hsum, hBA, hDB⟩ :
      ∃ A B D : Finset V, Gᶜ.IsClique (A : Set V) ∧ Gᶜ.IsClique (B : Set V) ∧
        Gᶜ.IsClique (D : Set V) ∧ Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
        A.card + B.card + D.card = 11 ∧ B.card ≤ A.card ∧ D.card ≤ B.card := by
    have mk : ∀ i0 i1 i2 : Fin 3, i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 →
        (C i1).card ≤ (C i0).card → (C i2).card ≤ (C i1).card →
        ∃ A B D : Finset V, Gᶜ.IsClique (A : Set V) ∧ Gᶜ.IsClique (B : Set V) ∧
          Gᶜ.IsClique (D : Set V) ∧ Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
          A.card + B.card + D.card = 11 ∧ B.card ≤ A.card ∧ D.card ≤ B.card := by
      intro i0 i1 i2 h01 h02 h12 hba hdb
      refine ⟨C i0, C i1, C i2, hC_cl i0, hC_cl i1, hC_cl i2, hC_disj h01, hC_disj h02,
        hC_disj h12, ?_, hba, hdb⟩
      fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all <;> omega
    by_cases h01' : (C 1).card ≤ (C 0).card <;> by_cases h12' : (C 2).card ≤ (C 1).card <;>
        by_cases h02' : (C 2).card ≤ (C 0).card
    · exact mk 0 1 2 (by decide) (by decide) (by decide) h01' h12'
    · omega
    · exact mk 0 2 1 (by decide) (by decide) (by decide) h02' (by omega)
    · exact mk 2 0 1 (by decide) (by decide) (by decide) (by omega) h01'
    · exact mk 1 0 2 (by decide) (by decide) (by decide) (by omega) h02'
    · exact mk 1 2 0 (by decide) (by decide) (by decide) h12' (by omega)
    · omega
    · exact mk 2 1 0 (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases hA8 : 8 ≤ A.card
  · exact cliqueUnion_const_two_compl_four_of_isClique_eight hAcl hA8
  · by_cases hB4 : 4 ≤ B.card
    · obtain ⟨Q1, hQ1A, hQ1⟩ := exists_subset_isNClique_of_isClique hAcl (by omega : 4 ≤ A.card)
      obtain ⟨Q2, hQ2B, hQ2⟩ := exists_subset_isNClique_of_isClique hBcl hB4
      exact cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2 (hAB.mono hQ1A hQ2B)
    · have hA5 : A.card = 7 ∨ A.card = 6 ∨ A.card = 5 := by omega
      have hA_deg_le3 : ∀ x, (A.filter (G.Adj x)).card ≤ 3 := fun x ↦
        (Finset.card_le_card fun u hu ↦
          (mem_neighborFinset G x u).mpr (Finset.mem_filter.mp hu).2).trans
          ((card_neighborFinset_eq_degree G x).trans_le (hdeg x))
      have hA_nonadj_ge : ∀ x, A.card - 3 ≤ (A.filter (fun u ↦ ¬ G.Adj x u)).card := fun x ↦ by
        have hsumf := Finset.card_filter_add_card_filter_not (s := A) (p := G.Adj x)
        change (A.filter (G.Adj x)).card +
          (A.filter (fun u ↦ ¬ G.Adj x u)).card = A.card at hsumf
        have := hA_deg_le3 x; omega
      rcases hA5 with hA7 | hA6 | hA5'
      · obtain ⟨w, hwB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact two_four_compl_of_outside_three hAcl (Finset.disjoint_right.mp hAB hwB)
          (by have := hA_nonadj_ge w; omega) (by omega)
      · have hB3 : B.card = 3 := by omega
        have hD2 : D.card = 2 := by omega
        let F : V → Finset V := fun x ↦ A.filter (fun u ↦ ¬ G.Adj x u)
        have hF_ge3 : ∀ x, 3 ≤ (F x).card := fun x ↦ by
          dsimp only [F]; have := hA_nonadj_ge x; omega
        by_cases hinter : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ 2 ≤ (F x ∩ F y).card
        · obtain ⟨x, hxB, y, hyB, hxy, h2⟩ := hinter
          exact two_four_compl_of_pair_inter_six hAcl hA6 (Finset.disjoint_right.mp hAB hxB)
            (Finset.disjoint_right.mp hAB hyB) hxy
            ((G.compl_adj x y).mp (hBcl hxB hyB hxy)).2 h2
        · push Not at hinter
          have eB : Fin 3 ≃ B := (Fintype.equivFinOfCardEq (by simp [hB3])).symm
          let b : Fin 3 → V := fun i ↦ (eB i).val
          have hb_mem : ∀ i, b i ∈ B := fun i ↦ (eB i).property
          have hb_inj : Function.Injective b := fun i j h ↦ eB.injective (Subtype.ext h)
          have hpair_le : ∀ {i j : Fin 3}, i ≠ j → (F (b i) ∩ F (b j)).card ≤ 1 := by
            intro i j hij
            have := hinter (b i) (hb_mem i) (b j) (hb_mem j) (hb_inj.ne hij)
            omega
          have hU3 : (F (b 0) ∪ (F (b 1) ∪ F (b 2))).card ≤ 6 :=
            (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))).trans_eq
              hA6
          have hinc1 := Finset.card_union_add_card_inter (F (b 0)) (F (b 1) ∪ F (b 2))
          have hinc2 := Finset.card_union_add_card_inter (F (b 1)) (F (b 2))
          have hinter_sub : F (b 0) ∩ (F (b 1) ∪ F (b 2)) ⊆
              (F (b 0) ∩ F (b 1)) ∪ (F (b 0) ∩ F (b 2)) := by
            intro z hz; simp only [Finset.mem_inter, Finset.mem_union] at hz ⊢; tauto
          have hinter_le : (F (b 0) ∩ (F (b 1) ∪ F (b 2))).card ≤ 2 :=
            (Finset.card_le_card hinter_sub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add (hpair_le (by decide))
                (hpair_le (by decide))))
          have hF0_eq : (F (b 0)).card = 3 ∧ (F (b 1)).card = 3 ∧ (F (b 2)).card = 3 := by
            have := hF_ge3 (b 0); have := hF_ge3 (b 1); have := hF_ge3 (b 2)
            have := hpair_le (i := 1) (j := 2) (by decide)
            exact ⟨by omega, by omega, by omega⟩
          have hBD_nadj : ∀ x ∈ B, ∀ d ∈ D, ¬ G.Adj x d := fun x hxB d hdD hadj_xd ↦ by
            obtain ⟨i, hi⟩ := eB.surjective ⟨x, hxB⟩
            have hFx : (F x).card = 3 := by
              have hx_eq : x = b i := (congrArg Subtype.val hi).symm
              rw [hx_eq]; fin_cases i <;> simp [hF0_eq]
            have hsumf := Finset.card_filter_add_card_filter_not (s := A) (p := G.Adj x)
            change (A.filter (G.Adj x)).card + (F x).card = A.card at hsumf
            have hsub : insert d (A.filter (G.Adj x)) ⊆ G.neighborFinset x := fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with hzd | hz'
              · rw [hzd]; exact (mem_neighborFinset G x d).mpr hadj_xd
              · exact (mem_neighborFinset G x z).mpr (Finset.mem_filter.mp hz').2
            have hd_notA : d ∉ A.filter (G.Adj x) := fun h ↦
              Finset.disjoint_left.mp hAD (Finset.filter_subset _ _ h) hdD
            have hc := (Finset.card_le_card hsub).trans_eq (card_neighborFinset_eq_degree G x)
            rw [Finset.card_insert_of_notMem hd_notA] at hc
            have := hdeg x; omega
          obtain ⟨d0, d1, hd01, hD_eq⟩ := Finset.card_eq_two.mp hD2
          have hd0D : d0 ∈ D := hD_eq ▸ Finset.mem_insert_self _ _
          have hd1D : d1 ∈ D := hD_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hQ1 : Gᶜ.IsNClique 4 (insert d0 B) := IsNClique.insert ⟨hBcl, hB3⟩ fun x hx ↦
            (G.compl_adj d0 x).mpr ⟨fun h ↦ Finset.disjoint_right.mp hBD hd0D (h ▸ hx),
              fun hadj ↦ hBD_nadj x hx d0 hd0D hadj.symm⟩
          obtain ⟨U, hUA, hUcard⟩ := Finset.exists_subset_card_eq (hF_ge3 d1)
          have hU_A : U ⊆ A := hUA.trans (Finset.filter_subset _ _)
          have hd1_notA : d1 ∉ A := Finset.disjoint_right.mp hAD hd1D
          have hQ2 : Gᶜ.IsNClique 4 (insert d1 U) :=
            IsNClique.insert ⟨hAcl.subset (Finset.coe_subset.mpr hU_A), hUcard⟩ fun u hu ↦
              (G.compl_adj d1 u).mpr ⟨fun h ↦ hd1_notA (h ▸ hU_A hu),
                (Finset.mem_filter.mp (hUA hu)).2⟩
          refine cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2 (Finset.disjoint_left.mpr ?_)
          intro z hz1 hz2
          rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
            rcases Finset.mem_insert.mp hz2 with h2 | hz2'
          · exact hd01 h2
          · exact Finset.disjoint_right.mp hAD hd0D (hU_A hz2')
          · exact Finset.disjoint_left.mp hBD (h2 ▸ hz1') hd1D
          · exact Finset.disjoint_left.mp hAB (hU_A hz2') hz1'
      · have hB3 : B.card = 3 := by omega
        have hD3 : D.card = 3 := by omega
        have hmiss_quad : ∀ {X : Finset V} {u : V}, Gᶜ.IsClique (X : Set V) → X.card = 3 →
            Disjoint A X → u ∉ X → (∀ x ∈ X, ¬ G.Adj u x) →
            ∀ {R : Finset V}, R ⊆ A \ {u} → 4 ≤ R.card →
            cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
          intro X u hXcl hX3 hAX huX hmiss R hRA hR4
          have hQ1 : Gᶜ.IsNClique 4 (insert u X) := IsNClique.insert ⟨hXcl, hX3⟩ fun x hx ↦
            (G.compl_adj u x).mpr ⟨fun h ↦ huX (h ▸ hx), hmiss x hx⟩
          obtain ⟨Q2, hQ2R, hQ2⟩ := exists_subset_isNClique_of_isClique
            (hAcl.subset (Finset.coe_subset.mpr (hRA.trans Finset.sdiff_subset))) hR4
          exact cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2
            (Finset.disjoint_insert_left.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp (hRA (hQ2R h))).2
              (Finset.mem_singleton_self u), Finset.disjoint_left.mpr fun z hzX hz2 ↦
              Finset.disjoint_right.mp hAX hzX (Finset.sdiff_subset (hRA (hQ2R hz2)))⟩)
        by_cases hA_miss : ∃ u ∈ A, ∀ x ∈ B, ¬ G.Adj u x
        · obtain ⟨u, huA, hmiss⟩ := hA_miss
          exact hmiss_quad hBcl hB3 hAB (Finset.disjoint_left.mp hAB huA) hmiss
            Finset.Subset.rfl (by rw [Finset.card_sdiff_of_subset
              (Finset.singleton_subset_iff.mpr huA), hA5', Finset.card_singleton])
        · by_cases hB_miss : ∃ x ∈ B, ∀ y ∈ D, ¬ G.Adj x y
          · obtain ⟨x, hxB, hmiss⟩ := hB_miss
            have hA_sub : A ⊆ A \ {x} := fun z hz ↦ Finset.mem_sdiff.mpr
              ⟨hz, Finset.notMem_singleton.mpr (fun h ↦ Finset.disjoint_left.mp hAB hz (h ▸ hxB))⟩
            exact hmiss_quad hDcl hD3 hAD (Finset.disjoint_left.mp hBD hxB) hmiss hA_sub (by omega)
          · push Not at hA_miss hB_miss
            let K : V → Finset V := fun x ↦ A.filter (G.Adj x)
            have hK_le2 : ∀ x ∈ B, (K x).card ≤ 2 := fun x hxB ↦ by
              obtain ⟨y, hyD, hxy⟩ := hB_miss x hxB
              have hsub : insert y (K x) ⊆ G.neighborFinset x := fun z hz ↦ by
                rcases Finset.mem_insert.mp hz with hzy | hz'
                · rw [hzy]; exact (mem_neighborFinset G x y).mpr hxy
                · exact (mem_neighborFinset G x z).mpr (Finset.mem_filter.mp hz').2
              have hy_notK : y ∉ K x := fun h ↦
                Finset.disjoint_left.mp hAD (Finset.filter_subset _ _ h) hyD
              have hc := (Finset.card_le_card hsub).trans_eq (card_neighborFinset_eq_degree G x)
              rw [Finset.card_insert_of_notMem hy_notK] at hc
              have := hdeg x; omega
            have hsum_eq : ∑ x ∈ B, (K x).card = ∑ u ∈ A, (B.filter (G.Adj u)).card := by
              simp only [K, Finset.card_filter]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
              simp [G.adj_comm]
            have hsum_le6 : ∑ x ∈ B, (K x).card ≤ 6 :=
              (Finset.sum_le_sum hK_le2).trans_eq (by simp [hB3])
            have hdeg_A : ∀ u ∈ A, 1 ≤ (B.filter (G.Adj u)).card := fun u huA ↦ by
              obtain ⟨x, hxB, hux⟩ := hA_miss u huA
              exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, hux⟩⟩
            have hsum_sub : ∀ S : Finset V, S ⊆ A →
                S.card ≤ ∑ u ∈ S, (B.filter (G.Adj u)).card := fun S hSA ↦
              calc S.card = ∑ _u ∈ S, 1 := by simp
                _ ≤ ∑ u ∈ S, (B.filter (G.Adj u)).card :=
                    Finset.sum_le_sum fun u hu ↦ hdeg_A u (hSA hu)
            have hgood_x : ∃ x ∈ B, (K x).card = 2 ∧
                ∀ u ∈ K x, (B.filter (G.Adj u)).card = 1 := by
              by_cases hgt : ∃ u0 ∈ A, 2 ≤ (B.filter (G.Adj u0)).card
              · obtain ⟨u0, hu0A, hu0_ge⟩ := hgt
                have hrest4 : 4 ≤ ∑ u ∈ A.erase u0, (B.filter (G.Adj u)).card := by
                  have h := hsum_sub (A.erase u0) (Finset.erase_subset _ _)
                  rw [Finset.card_erase_of_mem hu0A, hA5'] at h; exact h
                have hsumA_ge6 : 6 ≤ ∑ u ∈ A, (B.filter (G.Adj u)).card := by
                  rw [← Finset.add_sum_erase A _ hu0A]; omega
                have hK_eq2 : ∀ x ∈ B, (K x).card = 2 := fun x hxB ↦ by
                  by_contra hne
                  have hlt : (K x).card ≤ 1 := by have := hK_le2 x hxB; omega
                  have hrest4B : ∑ y ∈ B.erase x, (K y).card ≤ 4 :=
                    (Finset.sum_le_sum fun y hy ↦ hK_le2 y (Finset.mem_of_mem_erase hy)).trans_eq
                      (by rw [Finset.sum_const, Finset.card_erase_of_mem hxB, hB3]; rfl)
                  rw [← hsum_eq, ← Finset.add_sum_erase B _ hxB] at hsumA_ge6
                  omega
                have hu0_eq2 : (B.filter (G.Adj u0)).card = 2 := by
                  by_contra hne
                  have hge3 : 3 ≤ (B.filter (G.Adj u0)).card := by omega
                  rw [← Finset.add_sum_erase A _ hu0A] at hsum_eq; omega
                have hrest_eq1 : ∀ u ∈ A.erase u0, (B.filter (G.Adj u)).card = 1 := by
                  intro u hu
                  by_contra hne
                  have hge2 : 2 ≤ (B.filter (G.Adj u)).card := by
                    have := hdeg_A u (Finset.mem_of_mem_erase hu); omega
                  have h3 := hsum_sub ((A.erase u0).erase u)
                    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
                  rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hu0A, hA5'] at h3
                  rw [← Finset.add_sum_erase A _ hu0A,
                    ← Finset.add_sum_erase (A.erase u0) _ hu] at hsum_eq
                  omega
                have hnot_sub : ¬ B ⊆ B.filter (G.Adj u0) := fun hsub ↦ by
                  have hc := Finset.card_le_card hsub; rw [hB3, hu0_eq2] at hc; omega
                obtain ⟨x, hxB, hx_not⟩ := Finset.not_subset.mp hnot_sub
                refine ⟨x, hxB, hK_eq2 x hxB, fun u huK ↦ hrest_eq1 u (Finset.mem_erase.mpr
                  ⟨fun heq ↦ hx_not (Finset.mem_filter.mpr ⟨hxB,
                    heq ▸ (Finset.mem_filter.mp huK).2.symm⟩), (Finset.mem_filter.mp huK).1⟩)⟩
              · push Not at hgt
                have h5 := hsum_sub A (Finset.Subset.rfl)
                rw [hA5', ← hsum_eq] at h5
                obtain ⟨x, hxB, hxK⟩ : ∃ x ∈ B, (K x).card = 2 := by
                  by_contra! hne
                  have hbad : ∑ x ∈ B, (K x).card ≤ 3 :=
                    (Finset.sum_le_sum (g := fun _ ↦ 1) fun x hx ↦ by
                      have := hK_le2 x hx; have := hne x hx; omega).trans_eq (by simp [hB3])
                  omega
                exact ⟨x, hxB, hxK, fun u huK ↦ by
                  have := hdeg_A u (Finset.filter_subset _ _ huK)
                  have := hgt u (Finset.filter_subset _ _ huK); omega⟩
            obtain ⟨x, hxB, hxK2, hu_uniq⟩ := hgood_x
            have hKx_A : K x ⊆ A := Finset.filter_subset _ _
            have hx_notA : x ∉ A := Finset.disjoint_right.mp hAB hxB
            have hQ1 : Gᶜ.IsNClique 4 (insert x (A \ K x)) :=
              IsNClique.insert ⟨hAcl.subset (Finset.coe_subset.mpr Finset.sdiff_subset),
                by rw [Finset.card_sdiff_of_subset hKx_A, hA5', hxK2]⟩ fun u hu ↦
                (G.compl_adj x u).mpr ⟨fun h ↦ hx_notA (h ▸ Finset.sdiff_subset hu),
                  fun hadj ↦ (Finset.mem_sdiff.mp hu).2
                    (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hu, hadj⟩)⟩
            have hcross : ∀ a ∈ B.erase x, ∀ b ∈ K x, Gᶜ.Adj a b := fun a ha b hb ↦ by
              refine (G.compl_adj a b).mpr ⟨fun heq ↦ Finset.disjoint_left.mp hAB
                (hKx_A hb) (heq ▸ Finset.mem_of_mem_erase ha), fun hadj ↦ ?_⟩
              have h2 : ({a, x} : Finset V) ⊆ B.filter (G.Adj b) := fun z hz ↦ by
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, hadj.symm⟩
                · rw [Finset.mem_singleton.mp hz']
                  exact Finset.mem_filter.mpr ⟨hxB, (Finset.mem_filter.mp hb).2.symm⟩
              have hc := Finset.card_le_card h2
              rw [Finset.card_pair (Finset.ne_of_mem_erase ha), hu_uniq b hb] at hc; omega
            have hQ2_cl : Gᶜ.IsClique ((B.erase x ∪ K x : Finset V) : Set V) := by
              intro a ha b hb hne
              simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
              rcases ha with haB | haK <;> rcases hb with hbB | hbK
              · exact hBcl (Finset.mem_of_mem_erase haB) (Finset.mem_of_mem_erase hbB) hne
              · exact hcross a haB b hbK
              · exact (hcross b hbB a haK).symm
              · exact hAcl (hKx_A haK) (hKx_A hbK) hne
            have hQ2_card : (B.erase x ∪ K x).card = 4 := by
              rw [Finset.card_union_of_disjoint (hAB.symm.mono (Finset.erase_subset x B) hKx_A),
                Finset.card_erase_of_mem hxB, hB3, hxK2]
            refine cliqueUnion_const_two_of_disjoint_isNClique hQ1 ⟨hQ2_cl, hQ2_card⟩ ?_
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            rcases Finset.mem_insert.mp hz1 with rfl | hz1'
            · rcases Finset.mem_union.mp hz2 with hzB | hzK
              · exact Finset.ne_of_mem_erase hzB rfl
              · exact hx_notA (hKx_A hzK)
            · rcases Finset.mem_union.mp hz2 with hzB | hzK
              · exact Finset.disjoint_left.mp hAB (Finset.sdiff_subset hz1')
                  (Finset.mem_of_mem_erase hzB)
              · exact (Finset.mem_sdiff.mp hz1').2 hzK

end DegreeCases

/-! ### 2. Upper Bounds `R(K_3, 2 K_4) ≤ 11` and `R(K_3, n K_4) ≤ 4n + 3` -/

section SmallQuadrupleBounds

/-- Exact two-color Ramsey upper bound `R(K_3, 2 K_4) ≤ 11`. -/
theorem edgeRamseyNumber₂_top_three_cliqueUnion_four_two_le :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ 11 := by
  classical
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hno
  rw [not_or, ← not_cliqueFree_iff_top_isContained, not_not] at hno
  rcases hno with ⟨hG, hno_Gc⟩
  have hcard : Fintype.card (Fin 11) = 11 := Fintype.card_fin 11
  by_cases hdeg4 : ∃ v : Fin 11, 4 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    by_cases h7 : 7 ≤ G.degree v
    · exact hno_Gc (two_four_compl_of_deg_ge_seven hG hcard h7)
    · by_cases h6 : G.degree v = 6
      · exact hno_Gc (two_four_compl_of_deg_eq_six hG hcard h6)
      · by_cases h5 : G.degree v = 5
        · exact hno_Gc (two_four_compl_of_deg_eq_five hG hcard h5)
        · have h4 : G.degree v = 4 := by omega
          exact hno_Gc (two_four_compl_of_deg_eq_four hG hcard h4)
  · push Not at hdeg4
    exact hno_Gc
      (two_four_compl_of_forall_deg_le_three hG hcard fun v ↦ Nat.lt_succ_iff.mp (hdeg4 v))

/-- Any finite graph `G` on at least `4 * n + 3` vertices (`2 ≤ n`) contains either a triangle
`K_3` or `n` vertex-disjoint complement `4`-cliques `n K_4`. -/
theorem cliqueUnion_four_compl_or_top_three_of_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n) (hcard : 4 * n + 3 ≤ Nat.card V) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ G ∨ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ Gᶜ := by
  induction n, hn using Nat.le_induction generalizing V with
  | base =>
    exact isContained_or_compl_of_edgeRamseyNumber₂_le
      (edgeRamseyNumber₂_top_three_cliqueUnion_four_two_le.trans (by omega))
  | succ n hn ih =>
    by_cases hT : (⊤ : SimpleGraph (Fin 3)) ⊑ G
    · exact Or.inl hT
    · rcases exists_isNClique_three_or_compl_four G (by omega) with ⟨T, hTcl⟩ | ⟨Q, hQ⟩
      · exact absurd ((not_cliqueFree_iff_top_isContained 3).mp hTcl.not_cliqueFree) hT
      · classical
        cases nonempty_fintype V
        have hrem_card : 4 * n + 3 ≤ Nat.card ↑((Q : Set V)ᶜ) := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl,
            Finset.card_compl, Finset.toFinset_coe, hQ.card_eq]
          rw [Nat.card_eq_fintype_card] at hcard; omega
        rcases ih (G.induce ((Q : Set V)ᶜ)) hrem_card with h3_rem | hn_rem
        · exact Or.inl (h3_rem.trans (Copy.induce G _).isContained)
        · have hcompl : (G.induce ((Q : Set V)ᶜ))ᶜ = Gᶜ.induce ((Q : Set V)ᶜ) := by
            ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
          exact Or.inr (cliqueUnion_const_isContained_of_isNClique_induce hQ (hcompl ▸ hn_rem))

/-- Linear upper bound `R(K_3, n K_4) ≤ 4 * n + 3` for `2 ≤ n`. -/
theorem edgeRamseyNumber₂_top_three_cliqueUnion_four_le {n : ℕ} (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (cliqueUnion (fun _ : Fin n ↦ 4)) ≤ 4 * n + 3 :=
  edgeRamseyNumber₂_le_iff_forall_isContained_or_compl.mpr fun G ↦
    cliqueUnion_four_compl_or_top_three_of_card_ge G hn (by simp)

end SmallQuadrupleBounds

end SimpleGraph
