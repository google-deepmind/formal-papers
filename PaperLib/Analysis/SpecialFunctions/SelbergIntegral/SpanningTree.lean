/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Minimum Spanning Trees and Hepp-Sector Index Peeling

This module provides the finite-graph and ordered-index combinatorics underlying the Hepp-sector
tree-peeling cluster bound:

* leaf-peeling on trees on `Option (Fin (m + 1))` (`SimpleGraph.exists_leaf_some`,
  `SimpleGraph.isTree_comap_succAbove`);
* Kruskal minimum spanning tree existence and cut-edge optimality
  (`SimpleGraph.exists_mst_and_sorted_edges`,
  `SimpleGraph.kruskalCutFn`, `SimpleGraph.kruskalCutFn_ge_iff`,
  `SimpleGraph.kruskal_cut_le_weight`);
* upper-tail sum stability under leaf peeling (`Fin.sum_Ici_peel_succAbove`,
  `Fin.sum_Ici_peel_add`, `Fin.sum_Ici_peel_zero`).

## Main declarations

* `SimpleGraph.edgeFinset_eq_image`: surjectivity of an injective edge enumeration of a tree.
* `SimpleGraph.exists_leaf_some`, `SimpleGraph.isTree_comap_succAbove`: leaf existence on
  `Option (Fin (m + 1))` and tree preservation under vertex deletion.
* `SimpleGraph.exists_mst_and_sorted_edges`, `SimpleGraph.kruskalCutFn`,
  `SimpleGraph.kruskalCutFn_ge_iff`, `SimpleGraph.kruskal_cut_le_weight`: minimum spanning tree
  with antitone edge weights and cut-edge minimality.
* `Fin.sum_Ici_peel_succAbove`, `Fin.sum_Ici_peel_add`, `Fin.sum_Ici_peel_zero`: Hepp-sector
  tail-sum invariants under leaf deletion.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### Tree edge enumerations and leaf deletion -/

/-- If `e : Fin m → Sym2 V` is injective into `T.edgeSet` and `T.edgeFinset.card = m`, then its
image is `T.edgeFinset`. -/
theorem edgeFinset_eq_image {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {m : ℕ} (hcard : T.edgeFinset.card = m) {e : Fin m → Sym2 V}
    (he_inj : Function.Injective e) (he_mem : ∀ k, e k ∈ T.edgeSet) :
    Finset.image e Finset.univ = T.edgeFinset := by
  refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs; exact T.mem_edgeFinset.mpr (he_mem k)
  · rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin, hcard]

/-- Any tree on `Option (Fin (m + 1))` has a non-root leaf `some p`. -/
theorem exists_leaf_some {m : ℕ} (T : SimpleGraph (Option (Fin (m + 1)))) (hT : T.IsTree) :
    ∃ p : Fin (m + 1), ∃! u : Option (Fin (m + 1)), T.Adj (some p) u := by
  classical
  have : Nontrivial (Option (Fin (m + 1))) := ⟨⟨none, some 0, by simp⟩⟩
  obtain ⟨u, v, huv, hdu, hdv⟩ := hT.exists_ne_and_degree_eq_one
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hdu hdv
  cases u with
  | some p => exact ⟨p, hdu⟩
  | none =>
      cases v with
      | none => exact absurd rfl huv
      | some q => exact ⟨q, hdv⟩

/-- Deleting a non-root leaf `some p` from a tree on `Option (Fin (m + 1))` yields a tree on
`Option (Fin m)`. -/
theorem isTree_comap_succAbove {m : ℕ} {T : SimpleGraph (Option (Fin (m + 1)))}
    (hT : T.IsTree) {p : Fin (m + 1)} (hdeg : ∃! u, T.Adj (some p) u) :
    (T.comap (Option.map p.succAbove)).IsTree := by
  classical
  have hdeg' : T.degree (some p) = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr hdeg
  have hbij : Function.Bijective (fun v : Option (Fin m) ↦
      (⟨Option.map p.succAbove v, by cases v <;> simp [Fin.succAbove_ne]⟩ :
        {w : Option (Fin (m + 1)) // w ≠ some p})) := by
    refine ⟨fun _ _ h ↦ Option.map_injective Fin.succAbove_right_injective
      (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ ?_⟩
    cases w with
    | none => exact ⟨none, rfl⟩
    | some i =>
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hw (congrArg some h))
        exact ⟨some j, rfl⟩
  let φ : (T.comap (Option.map p.succAbove)) ≃g (T.induce {some p}ᶜ) :=
    { toEquiv := Equiv.ofBijective _ hbij
      map_rel_iff' := Iff.rfl }
  rw [φ.isTree_iff]
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg', hT.isAcyclic.induce _⟩

/-! ### Minimum spanning trees and cut-edge optimality -/

/-- Existence of a minimum-weight spanning tree on `Option (Fin n)` with edges sorted in
non-increasing weight order and satisfying the Kruskal cut property. -/
theorem exists_mst_and_sorted_edges {n : ℕ} (hn : 0 < n)
    (w : Sym2 (Option (Fin n)) → ℝ) :
    ∃ (T : SimpleGraph (Option (Fin n))) (e : Fin n → Sym2 (Option (Fin n))),
      T.IsTree ∧ Function.Injective e ∧ (∀ k : Fin n, e k ∈ T.edgeSet) ∧
      Antitone (fun k ↦ w (e k)) ∧
      (∀ (k : Fin n) (u v : Option (Fin n)),
        ¬ (T.deleteEdges {e k}).Reachable u v → w (e k) ≤ w s(u, v)) := by
  classical
  have hfin : Finite (SimpleGraph (Option (Fin n))) :=
    Finite.of_injective (fun G : SimpleGraph (Option (Fin n)) ↦ G.Adj)
      (fun _ _ h ↦ SimpleGraph.ext h)
  have hfin_sub : Finite {T : SimpleGraph (Option (Fin n)) | T.IsTree} :=
    @Subtype.finite (SimpleGraph (Option (Fin n))) hfin (fun T ↦ T.IsTree)
  let trees : Finset (SimpleGraph (Option (Fin n))) :=
    (@Set.toFinite (SimpleGraph (Option (Fin n))) {T | T.IsTree} hfin_sub).toFinset
  have htrees : trees.Nonempty := by
    obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := Option (Fin n))).exists_isTree_le
    exact ⟨T, (Set.Finite.mem_toFinset _).mpr hT⟩
  obtain ⟨T, hT_mem, hT_min⟩ :=
    Finset.exists_min_image trees (fun T ↦ ∑ s ∈ T.edgeFinset, w s) htrees
  have hT : T.IsTree := (Set.Finite.mem_toFinset _).mp hT_mem
  have hcard : T.edgeFinset.card = n := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_option, Fintype.card_fin] at h; omega
  let code : Sym2 (Option (Fin n)) → ℕ := fun s ↦ (Fintype.equivFin _ s).val
  have hcode : Function.Injective code := fun _ _ h ↦ (Fintype.equivFin _).injective (Fin.ext h)
  let r : Sym2 (Option (Fin n)) → Sym2 (Option (Fin n)) → Prop :=
    fun a b ↦ w b < w a ∨ (w b = w a ∧ code a ≤ code b)
  have htrans : IsTrans (Sym2 (Option (Fin n))) r := ⟨fun a b c hab hbc ↦ by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1 ▸ hbc)
    · exact Or.inr ⟨hbc1.trans hab1, hab2.trans hbc2⟩⟩
  have hanti : Std.Antisymm r := ⟨fun a b hab hba ↦ by
    rcases hab with hab | ⟨_, hab2⟩ <;> rcases hba with hba | ⟨_, hba2⟩
    · exact absurd (hab.trans hba) (lt_irrefl _)
    · exact absurd hab (by linarith)
    · exact absurd hba (by linarith)
    · exact hcode (le_antisymm hab2 hba2)⟩
  have htot : Std.Total r := ⟨fun a b ↦ by
    rcases lt_trichotomy (w a) (w b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (code a) (code b) with hc | hc
      · exact Or.inl (Or.inr ⟨h.symm, hc⟩)
      · exact Or.inr (Or.inr ⟨h, hc⟩)
    · exact Or.inl (Or.inl h)⟩
  have hL_len : (@Finset.sort _ T.edgeFinset r _ htrans hanti htot).length = n := by
    simp [Finset.length_sort, hcard]
  let e : Fin n → Sym2 (Option (Fin n)) := fun k ↦
    (@Finset.sort _ T.edgeFinset r _ htrans hanti htot)[k.val]'(by omega)
  have he_inj : Function.Injective e := fun _ _ h ↦ Fin.ext <|
    (@Finset.sort_nodup _ T.edgeFinset r _ htrans hanti htot).getElem_inj_iff.mp h
  have he_mem : ∀ k : Fin n, e k ∈ T.edgeSet := fun k ↦ by
    rw [← T.mem_edgeFinset, ← @Finset.mem_sort _ T.edgeFinset r _ htrans hanti htot]
    exact List.getElem_mem _
  have he_anti : Antitone (fun k ↦ w (e k)) := fun k₁ k₂ hle ↦ by
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hp := List.pairwise_iff_getElem.mp
        (@Finset.pairwise_sort _ T.edgeFinset r _ htrans hanti htot)
        k₁.val k₂.val (by omega) (by omega) hlt
      rcases hp with h | ⟨h, _⟩ <;> exact h.le
  have hcut : ∀ (k : Fin n) (u v : Option (Fin n)),
      ¬ (T.deleteEdges {e k}).Reachable u v → w (e k) ≤ w s(u, v) := by
    intro k u v hnot
    have huv : u ≠ v := fun h ↦ hnot (h ▸ SimpleGraph.Reachable.refl u)
    have hnot_adj : ¬ (T.deleteEdges {e k}).Adj u v := fun h ↦ hnot h.reachable
    let T' := (T.deleteEdges {e k}) ⊔ SimpleGraph.edge u v
    have hT'_acyc : T'.IsAcyclic :=
      (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)).sup_edge_of_not_reachable hnot
    have hk_mem : e k ∈ T.edgeFinset := T.mem_edgeFinset.mpr (he_mem k)
    have hdel_edge : (T.deleteEdges {e k}).edgeFinset = T.edgeFinset.erase (e k) := by
      ext s; simp [and_comm]
    have hT'_edge : T'.edgeFinset = insert s(u, v) (T.edgeFinset.erase (e k)) := by
      rw [← hdel_edge]
      simpa only [Finset.cons_eq_insert] using
        (T.deleteEdges {e k}).edgeFinset_sup_edge hnot_adj huv
    have hns_mem : s(u, v) ∉ T.edgeFinset.erase (e k) := by
      rw [← hdel_edge, SimpleGraph.mem_edgeFinset]; exact hnot_adj
    have hT'_card : T'.edgeSet.ncard + 1 = Nat.card (Option (Fin n)) := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hT'_edge,
        Finset.card_insert_of_notMem hns_mem, Finset.card_erase_of_mem hk_mem, hcard,
        Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
      omega
    have hT' : T'.IsTree := SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
      ⟨hT'_acyc, hT'_card⟩
    have hle : ∑ s ∈ T.edgeFinset, w s ≤ ∑ s ∈ T'.edgeFinset, w s := by
      convert hT_min T' ((Set.Finite.mem_toFinset _).mpr hT')
    rw [hT'_edge, Finset.sum_insert hns_mem, ← Finset.add_sum_erase T.edgeFinset w hk_mem] at hle
    linarith
  exact ⟨T, e, hT, he_inj, he_mem, he_anti, hcut⟩

/-- Bottleneck edge index connecting `u` and `v` in an ordered tree enumeration `e`: the maximum
index `m` such that `u` and `v` remain reachable using only edges `{e k | m ≤ k}`. -/
noncomputable def kruskalCutFn {n : ℕ} (hn : 0 < n) (e : Fin n → Sym2 (Option (Fin n)))
    (u v : Option (Fin n)) : Fin n := by
  classical
  exact if h : ∃ m : Fin n, (SimpleGraph.fromEdgeSet (e '' {k | m ≤ k})).Reachable u v then
    Finset.max' (Finset.univ.filter fun m ↦
      (SimpleGraph.fromEdgeSet (e '' {k | m ≤ k})).Reachable u v)
      (Finset.filter_nonempty_iff.mpr (by obtain ⟨m, hm⟩ := h; exact ⟨m, Finset.mem_univ _, hm⟩))
  else ⟨0, hn⟩

/-- Characterization of `k₀ ≤ kruskalCutFn hn e u v` in terms of reachability in the suffix
subgraph `fromEdgeSet (e '' {k | k₀ ≤ k})`. -/
theorem kruskalCutFn_ge_iff {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Option (Fin n)))
    (hT : T.IsTree) (e : Fin n → Sym2 (Option (Fin n))) (he_inj : Function.Injective e)
    (he_mem : ∀ k : Fin n, e k ∈ T.edgeSet) (k₀ : Fin n) (u v : Option (Fin n)) :
    k₀ ≤ kruskalCutFn hn e u v ↔
      (SimpleGraph.fromEdgeSet (e '' {k | k₀ ≤ k})).Reachable u v := by
  classical
  let G := SimpleGraph.fromEdgeSet (e '' {k | k₀ ≤ k})
  have hG_le : G ≤ T := fun a b hab ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨⟨k, _, hk_eq⟩, _⟩ := hab; have hm := he_mem k; rw [hk_eq] at hm; exact hm
  constructor
  · intro hle
    by_cases hex : ∃ m : Fin n, (SimpleGraph.fromEdgeSet (e '' {k | m ≤ k})).Reachable u v
    · let S : Finset (Fin n) := Finset.univ.filter fun m ↦
        (SimpleGraph.fromEdgeSet (e '' {k | m ≤ k})).Reachable u v
      have hS_ne : S.Nonempty := Finset.filter_nonempty_iff.mpr
        (by obtain ⟨m, hm⟩ := hex; exact ⟨m, Finset.mem_univ _, hm⟩)
      have hmem := Finset.max'_mem S hS_ne
      rw [Finset.mem_filter] at hmem
      have hcut_eq : kruskalCutFn hn e u v = S.max' hS_ne := by
        simp only [kruskalCutFn, hex, ↓reduceDIte, S]
      rw [hcut_eq] at hle
      exact hmem.2.mono (SimpleGraph.fromEdgeSet_mono (Set.image_mono fun k hk ↦ hle.trans hk))
    · have hcut_zero : kruskalCutFn hn e u v = ⟨0, hn⟩ := by
        simp only [kruskalCutFn, hex, ↓reduceDIte]
      rw [hcut_zero] at hle
      have hk0_zero : k₀ = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
      have hcardT : T.edgeFinset.card = n := by
        have h := hT.card_edgeFinset; simp only [Fintype.card_option, Fintype.card_fin] at h; omega
      have he_img := edgeFinset_eq_image hcardT he_inj he_mem
      have hG_top : G = T := by
        apply SimpleGraph.ext; funext a b; apply propext
        refine ⟨fun h ↦ hG_le h, fun h ↦ ?_⟩
        have hs : s(a, b) ∈ Finset.image e Finset.univ := by
          rw [he_img]; exact T.mem_edgeFinset.mpr h
        obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hs
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨⟨k, hk0_zero ▸ Nat.zero_le _, hk_eq⟩, h.ne⟩
      change G.Reachable u v; rw [hG_top]; exact hT.connected u v
  · intro hr
    have hex : ∃ m : Fin n, (SimpleGraph.fromEdgeSet (e '' {k | m ≤ k})).Reachable u v := ⟨k₀, hr⟩
    let S : Finset (Fin n) := Finset.univ.filter fun m ↦
      (SimpleGraph.fromEdgeSet (e '' {k | m ≤ k})).Reachable u v
    have hS_ne : S.Nonempty := Finset.filter_nonempty_iff.mpr ⟨k₀, Finset.mem_univ _, hr⟩
    have hcut_eq : kruskalCutFn hn e u v = S.max' hS_ne := by
      simp only [kruskalCutFn, hex, ↓reduceDIte, S]
    rw [hcut_eq]
    exact Finset.le_max' S k₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)

/-- Bottleneck optimality: for any distinct `u ≠ v`, the weight of the bottleneck edge
`e (kruskalCutFn hn e u v)` is bounded above by `w s(u, v)`. -/
theorem kruskal_cut_le_weight {n : ℕ} (hn : 0 < n) (w : Sym2 (Option (Fin n)) → ℝ)
    (T : SimpleGraph (Option (Fin n))) (hT : T.IsTree) (e : Fin n → Sym2 (Option (Fin n)))
    (he_inj : Function.Injective e) (he_mem : ∀ k : Fin n, e k ∈ T.edgeSet)
    (hcut : ∀ (k : Fin n) (u v : Option (Fin n)),
      ¬ (T.deleteEdges {e k}).Reachable u v → w (e k) ≤ w s(u, v))
    (u v : Option (Fin n)) (huv : u ≠ v) :
    w (e (kruskalCutFn hn e u v)) ≤ w s(u, v) := by
  classical
  apply hcut
  intro hdel
  obtain ⟨p, hp⟩ := hdel.exists_isPath
  have hcardT : T.edgeFinset.card = n := by
    have h := hT.card_edgeFinset; simp only [Fintype.card_option, Fintype.card_fin] at h; omega
  have he_img := edgeFinset_eq_image hcardT he_inj he_mem
  have hex : ∃ m : Fin n, (SimpleGraph.fromEdgeSet (e '' {k | m ≤ k})).Reachable u v :=
    ⟨⟨0, hn⟩, (hT.connected u v).mono fun a b hab ↦ by
      have hs : s(a, b) ∈ Finset.image e Finset.univ := by
        rw [he_img]; exact T.mem_edgeFinset.mpr hab
      obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hs
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨⟨k, Nat.zero_le _, hk_eq⟩, hab.ne⟩⟩
  let m₀ := kruskalCutFn hn e u v
  have hm₀_reach : (SimpleGraph.fromEdgeSet (e '' {k | m₀ ≤ k})).Reachable u v :=
    (kruskalCutFn_ge_iff hn T hT e he_inj he_mem m₀ u v).mp le_rfl
  obtain ⟨q, hq⟩ := hm₀_reach.exists_isPath
  let pT := p.mapLe (SimpleGraph.deleteEdges_le _)
  let qT := q.mapLe (fun a b hab ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨⟨k, _, hk_eq⟩, _⟩ := hab; have hm := he_mem k; rw [hk_eq] at hm; exact hm)
  have hpq : pT = qT := Subtype.mk.inj <|
    (hT.isAcyclic.subsingleton_path u v).elim ⟨pT, hp.mapLe _⟩ ⟨qT, hq.mapLe _⟩
  have hnot_e : e m₀ ∉ qT.edges := by
    rw [← hpq]; simp only [pT, SimpleGraph.Walk.edges_mapLe_eq_edges]
    intro hmem; have h1 := p.edges_subset_edgeSet hmem
    simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at h1
    exact h1.2 rfl
  have hq_after : (SimpleGraph.fromEdgeSet (e '' {k | m₀ < k})).Reachable u v := by
    refine ⟨qT.transfer _ fun s hs ↦ ?_⟩
    have hs_set := q.edges_subset_edgeSet (by simpa only [qT,
      SimpleGraph.Walk.edges_mapLe_eq_edges] using hs)
    rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at hs_set
    obtain ⟨⟨k, hk, rfl⟩, hnd⟩ := hs_set
    have hkne : k ≠ m₀ := fun heq ↦ hnot_e (by simpa only [heq] using hs)
    rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact ⟨⟨k, lt_of_le_of_ne hk hkne.symm, rfl⟩, hnd⟩
  by_cases hm₀_last : m₀.val + 1 < n
  · let m₁ : Fin n := ⟨m₀.val + 1, hm₀_last⟩
    have hm₁_reach : (SimpleGraph.fromEdgeSet (e '' {k | m₁ ≤ k})).Reachable u v := by
      refine hq_after.mono (SimpleGraph.fromEdgeSet_mono ?_)
      rintro s ⟨k, hk, hks⟩; exact ⟨k, show m₁ ≤ k from hk, hks⟩
    have hle : m₁ ≤ m₀ := (kruskalCutFn_ge_iff hn T hT e he_inj he_mem m₁ u v).mpr hm₁_reach
    have hle_val : m₁.val ≤ m₀.val := hle
    simp only [m₁] at hle_val; omega
  · have heq_bot : SimpleGraph.fromEdgeSet (e '' {k | m₀ < k}) = ⊥ := by
      ext a b; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image, Set.mem_ofPred_eq,
        SimpleGraph.bot_adj, iff_false, not_and]
      rintro ⟨k, hk, _⟩ _; change m₀.val < k.val at hk; omega
    rw [heq_bot] at hq_after
    obtain ⟨w_bot⟩ := hq_after
    cases w_bot with
    | nil => exact huv rfl
    | cons hadj _ => simp only [SimpleGraph.bot_adj] at hadj

end SimpleGraph

namespace Fin

/-! ### Hepp-sector tail-sum peeling lemmas -/

private lemma image_succAbove_Ici_of_lt {m : ℕ} (k₀ : Fin (m + 1)) (k : Fin m)
    (hk : k.castSucc < k₀) :
    Finset.image k₀.succAbove (Finset.Ici k) = (Finset.Ici k.castSucc).erase k₀ := by
  ext r; simp only [Finset.mem_image, Finset.mem_Ici, Finset.mem_erase]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Fin.succAbove_ne k₀ j, ?_⟩
    by_cases hjk : j.castSucc < k₀
    · rw [Fin.succAbove_of_castSucc_lt _ _ hjk]; exact hj
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hjk)]
      have h1 : k.val < k₀.val := hk
      have h2 : k₀.val ≤ j.val := not_lt.mp hjk
      change k.val ≤ j.val + 1; omega
  · rintro ⟨hrne, hkr⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hrne
    refine ⟨j, ?_, rfl⟩
    by_cases hjk : j.castSucc < k₀
    · rw [Fin.succAbove_of_castSucc_lt _ _ hjk] at hkr; exact hkr
    · have h1 : k.val < k₀.val := hk; have h2 : k₀.val ≤ j.val := not_lt.mp hjk
      change k.val ≤ j.val; omega

private lemma image_succAbove_Ici_of_le {m : ℕ} (k₀ : Fin (m + 1)) (k : Fin m)
    (hk : k₀ ≤ k.castSucc) :
    Finset.image k₀.succAbove (Finset.Ici k) = Finset.Ici k.succ := by
  ext r; simp only [Finset.mem_image, Finset.mem_Ici]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Fin.succAbove_of_le_castSucc _ _ (hk.trans hj)]
    exact Fin.succ_le_succ_iff.mpr hj
  · intro hr
    have hrne : r ≠ k₀ := Fin.ne_of_gt (lt_of_le_of_lt hk (k.castSucc_lt_succ.trans_le hr))
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hrne
    refine ⟨j, ?_, rfl⟩
    by_cases hjk : j.castSucc < k₀
    · rw [Fin.succAbove_of_castSucc_lt _ _ hjk] at hr
      exfalso; have h1 : k₀.val ≤ k.val := hk; have h2 : k.val + 1 ≤ j.val := hr
      have h3 : j.val < k₀.val := hjk; omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hjk)] at hr
      exact Fin.succ_le_succ_iff.mp hr

/-- Rewriting an upper-tail sum over `Finset.Ici k` composed with `k₀.succAbove`. -/
theorem sum_Ici_peel_succAbove {m : ℕ} (k₀ : Fin (m + 1)) (a : Fin (m + 1) → ℝ) (k : Fin m) :
    ∑ j ∈ Finset.Ici k, a (k₀.succAbove j) =
      if k.castSucc < k₀ then (∑ r ∈ Finset.Ici k.castSucc, a r) - a k₀
      else ∑ r ∈ Finset.Ici k.succ, a r := by
  rw [(Finset.sum_image (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)).symm]
  split_ifs with hkc
  · rw [image_succAbove_Ici_of_lt k₀ k hkc, Finset.sum_erase_eq_sub (Finset.mem_Ici.mpr hkc.le)]
  · rw [image_succAbove_Ici_of_le k₀ k (not_lt.mp hkc)]

/-- Preserving the strict upper-tail bound `(m + 1) * ε < ∑_{j ≥ k} a j` after peeling a nonzero
edge `a k₀` onto an adjacent edge index `i`. -/
theorem sum_Ici_peel_add {m : ℕ} (k₀ : Fin (m + 1)) {a : Fin (m + 1) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (ha : ∀ k : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * ε < ∑ j ∈ Finset.Ici k, a j)
    {i : Fin m} (hik : k₀ = i.succ ∨ k₀ = i.castSucc) :
    let a' : Fin m → ℝ := fun j ↦ a (k₀.succAbove j) + if j = i then a k₀ else 0
    ∀ k : Fin m, (m : ℝ) * ε < ∑ j ∈ Finset.Ici k, a' j := by
  intro a' k
  have hm_lt : (m : ℝ) * ε < ((m + 1 : ℕ) : ℝ) * ε := by
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  rw [Finset.sum_add_distrib, sum_Ici_peel_succAbove]
  rcases hik with rfl | rfl
  · by_cases hki : k ≤ i
    · have hkc : k.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr hki
      simp only [hkc, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_Ici, hki, sub_add_cancel]
      exact hm_lt.trans (ha k.castSucc)
    · have hik' : ¬ k.castSucc < i.succ := not_lt.mpr (by
        have : i < k := not_le.mp hki; change i.val + 1 ≤ k.val; omega)
      simp only [hik', ↓reduceIte, Finset.sum_ite_eq', Finset.mem_Ici, hki, add_zero]
      exact hm_lt.trans (ha k.succ)
  · by_cases hki : k ≤ i
    · simp only [Finset.sum_ite_eq', Finset.mem_Ici, hki, ↓reduceIte]
      rcases hki.eq_or_lt with rfl | hlt
      · have heq : Finset.Ici k.succ = (Finset.Ici k.castSucc).erase k.castSucc := by
          ext r; simp only [Finset.mem_Ici, Finset.mem_erase, ne_eq, Fin.ext_iff,
            Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          omega
        simp only [lt_irrefl, ↓reduceIte, heq,
          Finset.sum_erase_eq_sub (Finset.mem_Ici.mpr le_rfl), sub_add_cancel]
        exact hm_lt.trans (ha k.castSucc)
      · have hkc : k.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        simp only [hkc, ↓reduceIte, sub_add_cancel]
        exact hm_lt.trans (ha k.castSucc)
    · have hkc : ¬ k.castSucc < i.castSucc :=
        not_lt.mpr (Fin.castSucc_le_castSucc_iff.mpr (not_le.mp hki).le)
      simp only [hkc, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_Ici, hki, add_zero]
      exact hm_lt.trans (ha k.succ)

/-- Preserving the strict upper-tail bound `(m + 1) * ε < ∑_{j ≥ k} a j` after peeling a zero
edge `a k₀ = 0` by transferring `ε` across the adjacent brackets. -/
theorem sum_Ici_peel_zero {m : ℕ} (k₀ : Fin (m + 1)) {a : Fin (m + 1) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (ha : ∀ k : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * ε < ∑ j ∈ Finset.Ici k, a j)
    (ha0 : a k₀ = 0) :
    ∃ i : Fin m, k₀ = i.castSucc ∧
      let a' : Fin m → ℝ := fun j ↦
        a (k₀.succAbove j) +
          (if hk : k₀ ≠ 0 then if j = ⟨k₀.val - 1, by omega⟩ then ε else 0 else 0) -
          (if j = i then ε else 0)
      ∀ k : Fin m, (m : ℝ) * ε < ∑ j ∈ Finset.Ici k, a' j := by
  have hk_ne : k₀ ≠ Fin.last m := by
    intro hlast
    have h1 := ha k₀
    have hIci : Finset.Ici k₀ = {k₀} := by
      ext r; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
      have hrv : r.val ≤ m := Nat.lt_succ_iff.mp r.isLt
      have hk0v : k₀.val = m := by rw [hlast]; simp
      omega
    rw [hIci, Finset.sum_singleton, ha0] at h1
    rw [Nat.cast_add, Nat.cast_one] at h1
    nlinarith
  have hkm : k₀.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k₀.isLt) (fun h ↦ hk_ne (Fin.ext h))
  refine ⟨⟨k₀.val, hkm⟩, Fin.ext rfl, fun k ↦ ?_⟩
  have hm_lt : (m : ℝ) * ε < ((m + 1 : ℕ) : ℝ) * ε := by
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  dsimp only
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, sum_Ici_peel_succAbove]
  by_cases hk0 : k₀ = 0
  · subst hk0
    simp only [ne_eq, not_true_eq_false, ↓reduceDIte, Finset.sum_const_zero, add_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_Ici]
    have h0n : ¬ k.castSucc < (0 : Fin (m + 1)) := not_lt.mpr (Fin.zero_le _)
    simp only [h0n, ↓reduceIte]
    by_cases hkz : k.val = 0
    · have heq : Finset.Ici k.succ = (Finset.Ici (0 : Fin (m + 1))).erase 0 := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_erase, ne_eq, Fin.ext_iff,
          Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero]
        omega
      have hle0 : k ≤ ⟨(0 : Fin (m + 1)).val, hkm⟩ := by change k.val ≤ 0; omega
      simp only [hle0, ↓reduceIte, heq, Finset.sum_erase_eq_sub (Finset.mem_Ici.mpr le_rfl),
        ha0, sub_zero]
      have h1 := ha 0; rw [Nat.cast_add, Nat.cast_one] at h1; linarith
    · have hk' : ¬ k ≤ (⟨(0 : Fin (m + 1)).val, hkm⟩ : Fin m) :=
        fun h ↦ hkz (Nat.eq_zero_of_le_zero h)
      simp only [hk', ↓reduceIte, neg_zero, add_zero]
      exact hm_lt.trans (ha k.succ)
  · simp only [hk0, ne_eq, not_false_eq_true, ↓reduceDIte, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_Ici]
    let l : Fin m := ⟨k₀.val - 1, by omega⟩
    let i : Fin m := ⟨k₀.val, hkm⟩
    change (if k.castSucc < k₀ then (∑ r ∈ Finset.Ici k.castSucc, a r) - a k₀
        else ∑ r ∈ Finset.Ici k.succ, a r) + (if k ≤ l then ε else 0) +
        -(if k ≤ i then ε else 0) > (m : ℝ) * ε
    rcases le_or_gt k l with hkl | hlk
    · have hkc : k.castSucc < k₀ := by
        change k.val < k₀.val; have : k.val ≤ l.val := hkl; change k.val ≤ k₀.val - 1 at this
        have := Fin.pos_of_ne_zero hk0; omega
      have hki : k ≤ i := hkl.trans (by change k₀.val - 1 ≤ k₀.val; omega)
      simp only [hkc, ↓reduceIte, ha0, sub_zero, hkl, hki]
      linarith [hm_lt, ha k.castSucc]
    · have hk_ge_i : i ≤ k := by
        change i.val ≤ k.val; have : l.val < k.val := hlk; change k₀.val - 1 < k.val at this
        have := Fin.pos_of_ne_zero hk0; change k₀.val ≤ k.val; omega
      have hkc : ¬ k.castSucc < k₀ := not_lt.mpr hk_ge_i
      have hnl : ¬ k ≤ l := not_le.mpr hlk
      simp only [hkc, ↓reduceIte, hnl]
      rcases hk_ge_i.eq_or_lt with rfl | hlt
      · have heq : Finset.Ici i.succ = (Finset.Ici k₀).erase k₀ := by
          ext r; simp only [Finset.mem_Ici, Finset.mem_erase, ne_eq, Fin.ext_iff,
            Fin.le_iff_val_le_val, Fin.val_succ]
          change k₀.val + 1 ≤ r.val ↔ r.val ≠ k₀.val ∧ k₀.val ≤ r.val; omega
        simp only [le_rfl, ↓reduceIte, heq,
          Finset.sum_erase_eq_sub (Finset.mem_Ici.mpr le_rfl), ha0, sub_zero]
        have h1 := ha k₀; rw [Nat.cast_add, Nat.cast_one] at h1; linarith
      · simp only [not_le.mpr hlt, ↓reduceIte, neg_zero, add_zero]
        exact hm_lt.trans (ha k.succ)

end Fin
