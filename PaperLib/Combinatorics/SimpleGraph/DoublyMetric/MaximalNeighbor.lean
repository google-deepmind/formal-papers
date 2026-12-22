/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric

import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
import PaperLib.Combinatorics.SimpleGraph.DoublyMetric.DimensionClassifications

/-!
# Maximal Neighbor Graphs and Maximal Mixed Metric Dimension

This module defines maximal neighbor graphs (`SimpleGraph.IsMaximalNeighborGraph`) and proves
the Kelenc–Kuziak–Taranenko–Yero characterization `G.mixedMetricDim = Fintype.card V ↔
G.IsMaximalNeighborGraph` for finite simple graphs, together with separation witnesses on
`⊤ : SimpleGraph (Fin 3)` and `pathGraph 3`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SimpleGraph.IsMaximalNeighborGraph`: a simple graph in which every vertex `v` admits an
  adjacent neighbor `u` satisfying `G.closedNeighborSet v ⊆ G.closedNeighborSet u`.

## Main results

* `SimpleGraph.isMaximalNeighborGraph_def`, `SimpleGraph.isMaximalNeighborGraph_iff`:
  definitional and logical characterizations of `SimpleGraph.IsMaximalNeighborGraph`.
* `SimpleGraph.Iso.isMaximalNeighborGraph_iff`: graph isomorphisms preserve maximal neighbor
  graphs.
* `SimpleGraph.mixedMetricDim_eq_card_iff_isMaximalNeighborGraph`: a finite simple graph `G`
  satisfies `G.mixedMetricDim = Fintype.card V` if and only if `G.IsMaximalNeighborGraph`.
* `SimpleGraph.isMaximalNeighborGraph_top_fin_three`,
  `SimpleGraph.not_isMaximalNeighborGraph_pathGraph_three`: non-vacuity and separation witnesses
  showing that `⊤ : SimpleGraph (Fin 3)` is a maximal neighbor graph whereas `pathGraph 3` is not.

## References

* A. Kelenc, D. Kuziak, A. Taranenko, and I. G. Yero, *Mixed metric dimension of graphs*,
  Applied Mathematics and Computation **314** (2017), 429–438,
  doi:10.1016/j.amc.2017.07.027.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics
  **173**, Springer, doi:10.1007/978-3-662-70107-2.
* Jozef Kratica, Vera Kovačević-Vujčić, Mirjana Čangalović, *A new lower bound for doubly metric
  dimension and related extremal differences*, arXiv:2310.06071 (2023) (source licensed under CC
  BY 4.0).

## Tags

simple graph, mixed metric dimension, maximal neighbor graph, closed neighborhood
-/

public section

namespace SimpleGraph

section MaximalNeighbor

variable {V W : Type*}

/-- A simple graph `G` is a *maximal neighbor graph* if every vertex `v` has an adjacent
vertex `u` whose closed neighborhood contains the closed neighborhood of `v`
(`G.closedNeighborSet v ⊆ G.closedNeighborSet u`). -/
@[expose]
def IsMaximalNeighborGraph (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.Adj v u ∧ G.closedNeighborSet v ⊆ G.closedNeighborSet u

/-- Definitional expansion of `SimpleGraph.IsMaximalNeighborGraph`. -/
theorem isMaximalNeighborGraph_def (G : SimpleGraph V) :
    G.IsMaximalNeighborGraph ↔
      ∀ v : V, ∃ u : V, G.Adj v u ∧ G.closedNeighborSet v ⊆ G.closedNeighborSet u := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsMaximalNeighborGraph`. -/
@[simp, grind =] theorem isMaximalNeighborGraph_iff (G : SimpleGraph V) :
    G.IsMaximalNeighborGraph ↔
      ∀ v : V, ∃ u : V, G.Adj v u ∧ G.closedNeighborSet v ⊆ G.closedNeighborSet u := Iff.rfl

private lemma Iso.mem_closedNeighborSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v z : V) :
    f z ∈ H.closedNeighborSet (f v) ↔ z ∈ G.closedNeighborSet v := by
  simp only [mem_closedNeighborSet, EmbeddingLike.apply_eq_iff_eq, f.map_adj_iff]

private lemma Iso.isMaximalNeighborGraph_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : G.IsMaximalNeighborGraph) : H.IsMaximalNeighborGraph := by
  intro w
  obtain ⟨u, hadj, hsub⟩ := h (f.symm w)
  refine ⟨f u, by simpa using f.map_adj_iff.mpr hadj, fun z hz ↦ ?_⟩
  have hfz : f.symm z ∈ G.closedNeighborSet (f.symm w) :=
    (f.symm.mem_closedNeighborSet_iff w z).mpr hz
  have hfu : f (f.symm z) ∈ H.closedNeighborSet (f u) :=
    (f.mem_closedNeighborSet_iff u (f.symm z)).mpr (hsub hfz)
  simpa using hfu

/-- Graph isomorphisms preserve `SimpleGraph.IsMaximalNeighborGraph`. -/
theorem Iso.isMaximalNeighborGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.IsMaximalNeighborGraph ↔ G.IsMaximalNeighborGraph :=
  ⟨f.symm.isMaximalNeighborGraph_of_iso, f.isMaximalNeighborGraph_of_iso⟩

private lemma closerSet_eq_singleton_of_closedNeighborSet_subset {G : SimpleGraph V} {v u : V}
    (hadj : G.Adj v u) (hsub : G.closedNeighborSet v ⊆ G.closedNeighborSet u) :
    G.closerSet v u = {v} := by
  ext w
  simp only [mem_closerSet, Set.mem_singleton_iff]
  refine ⟨fun hlt ↦ ?_, fun hw ↦ ?_⟩
  · by_contra hne
    have hreach : G.Reachable v w := edist_ne_top_iff_reachable.mp fun htop ↦ by
      rw [SimpleGraph.edist_comm, htop] at hlt
      exact not_top_lt hlt
    obtain ⟨p, _, hp_len⟩ := hreach.exists_path_of_dist
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hne)
    have hdist_le : G.edist u w ≤ G.edist v w := by
      cases p with
      | nil => exact (hnil .nil).elim
      | @cons _ x _ hvx q =>
        have hxu : x ∈ G.closedNeighborSet u :=
          hsub ((G.mem_closedNeighborSet v x).mpr (Or.inr hvx))
        rw [mem_closedNeighborSet] at hxu
        have hvw_eq : G.edist v w = 1 + G.edist x w := by
          have hreach_xw : G.Reachable x w := hvx.symm.reachable.trans hreach
          have hq : q.length = G.dist x w := by
            have h1 : G.dist x w ≤ q.length := dist_le q
            have h2 : G.edist v w ≤ 1 + G.edist x w := by
              calc G.edist v w ≤ G.edist v x + G.edist x w := SimpleGraph.edist_triangle
                _ = 1 + G.edist x w := by rw [edist_eq_one_iff_adj.mpr hvx]
            rw [← hreach.coe_dist_eq_edist, ← hreach_xw.coe_dist_eq_edist] at h2
            have h2' : G.dist v w ≤ 1 + G.dist x w := by exact_mod_cast h2
            rw [Walk.length_cons] at hp_len
            omega
          rw [← hreach.coe_dist_eq_edist, ← hp_len, Walk.length_cons, Nat.cast_add, Nat.cast_one,
            add_comm, ← hreach_xw.coe_dist_eq_edist, hq]
        rcases hxu with rfl | hux
        · rw [hvw_eq]
          exact le_add_self
        · have h1 : G.edist u w ≤ 1 + G.edist x w := by
            calc G.edist u w ≤ G.edist u x + G.edist x w := SimpleGraph.edist_triangle
              _ = 1 + G.edist x w := by rw [edist_eq_one_iff_adj.mpr hux]
          exact h1.trans_eq hvw_eq.symm
    rw [SimpleGraph.edist_comm (G := G) (u := w) (v := u),
      SimpleGraph.edist_comm (G := G) (u := w) (v := v)] at hlt
    exact hlt.not_ge hdist_le
  · subst hw
    rw [edist_self]
    exact edist_pos_of_ne hadj.ne

private lemma two_le_edist_of_notMem_closedNeighborSet {G : SimpleGraph V} {w x : V}
    (hwx : w ∉ G.closedNeighborSet x) : 2 ≤ G.edist w x := by
  rw [mem_closedNeighborSet, not_or] at hwx
  by_contra hlt
  have hlt2 : G.edist w x < 2 := lt_of_not_ge hlt
  rcases eq_or_ne (G.edist w x) ⊤ with htop | hne_top
  · rw [htop] at hlt2
    exact not_top_lt hlt2
  · lift G.edist w x to ℕ using hne_top with d hd
    have hd2 : d < 2 := by simpa using hlt2
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl
    · exact hwx.1 (edist_eq_zero_iff.mp hd.symm)
    · exact hwx.2 (edist_eq_one_iff_adj.mp hd.symm).symm

private lemma exists_mem_notMem_of_ne_edge {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hne : s(a, b) ≠ s(c, d)) : ∃ u ∈ s(a, b), u ∉ s(c, d) := by
  by_contra hnot
  push Not at hnot
  rcases Sym2.mem_iff.mp (hnot a (by simp)) with rfl | rfl <;>
    rcases Sym2.mem_iff.mp (hnot b (by simp)) with rfl | rfl
  · exact hab.ne rfl
  · exact hne rfl
  · exact hne Sym2.eq_swap
  · exact hab.ne rfl

private lemma exists_sep_vertex_edge_compl_singleton {G : SimpleGraph V} {v : V}
    (hv : ∀ u : V, G.Adj v u → ¬ G.closedNeighborSet v ⊆ G.closedNeighborSet u)
    (x : V) (e : G.edgeSet) :
    ∃ w ∈ ({v}ᶜ : Set V), G.elemEDist w (.inl x) ≠ G.elemEDist w (.inr e) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    by_cases hxv : x = v
    · subst hxv
      have hab : a ≠ b := hs.ne
      by_cases hav : a = x
      · subst hav
        refine ⟨b, hab.symm, ?_⟩
        simp only [elemEDist_inl, elemEDist_inr, edgeEDist_mk, edist_self, min_eq_right zero_le]
        exact (edist_pos_of_ne hab.symm).ne'
      · refine ⟨a, hav, ?_⟩
        simp only [elemEDist_inl, elemEDist_inr, edgeEDist_mk, edist_self, min_eq_left zero_le]
        exact (edist_pos_of_ne hav).ne'
    · by_cases hxe : x ∈ s(a, b)
      · have hne : a ≠ b := hs.ne
        have hex : ∃ y, y ∈ s(a, b) ∧ y ≠ x := by
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact ⟨b, by simp, hne.symm⟩
          · exact ⟨a, by simp, hne⟩
        obtain ⟨y, hy, hyx⟩ := hex
        by_cases hyv : y = v
        · subst hyv
          have hadj : G.Adj y x := by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hy with h1 | h2
            · exact (hyx h1).elim
            · rw [h2]; exact hs.symm
            · rw [h1]; exact hs
            · exact (hyx h2).elim
          obtain ⟨w, hwv, hwx⟩ := Set.not_subset.mp (hv x hadj)
          have hw_ne_v : w ≠ y := fun h ↦
            hwx (h ▸ (G.mem_closedNeighborSet x y).mpr (Or.inr hadj.symm))
          refine ⟨w, hw_ne_v, ?_⟩
          simp only [elemEDist_inl, elemEDist_inr, edgeEDist_mk]
          have hwe_v : G.edist w y = 1 := by
            rcases (G.mem_closedNeighborSet y w).mp hwv with rfl | hvw
            · exact (hw_ne_v rfl).elim
            · exact edist_eq_one_iff_adj.mpr hvw.symm
          have hwe_x : 2 ≤ G.edist w x := two_le_edist_of_notMem_closedNeighborSet hwx
          have hmin_eq : min (G.edist w a) (G.edist w b) = 1 := by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hy with h1 | h2
            · exact (hyx h1).elim
            · rw [← h2, hwe_v]; exact min_eq_right (le_trans (by decide) hwe_x)
            · rw [← h1, hwe_v]; exact min_eq_left (le_trans (by decide) hwe_x)
            · exact (hyx h2).elim
          rw [hmin_eq]
          exact (lt_of_lt_of_le (by decide) hwe_x).ne'
        · refine ⟨y, hyv, ?_⟩
          simp only [elemEDist_inl, elemEDist_inr]
          rw [G.edgeEDist_eq_zero_iff.mpr hy]
          exact (edist_pos_of_ne hyx).ne'
      · refine ⟨x, hxv, ?_⟩
        simp only [elemEDist_inl, elemEDist_inr, edist_self, ne_eq]
        exact fun h ↦ hxe (G.edgeEDist_eq_zero_iff.mp h.symm)

private lemma isMixedMetricGenerator_compl_singleton {G : SimpleGraph V} {v : V}
    (hv : ∀ u : V, G.Adj v u → ¬ G.closedNeighborSet v ⊆ G.closedNeighborSet u) :
    G.IsMixedMetricGenerator (({v}ᶜ : Set V)) := by
  rintro (x | e₁) (y | e₂) hxy
  · have hne : x ≠ y := fun h ↦ hxy (congrArg Sum.inl h)
    by_cases hxv : x = v
    · subst hxv
      exact ⟨y, hne.symm, by simp [(edist_pos_of_ne hne.symm).ne']⟩
    · exact ⟨x, hxv, by simp [(edist_pos_of_ne hne).ne]⟩
  · exact exists_sep_vertex_edge_compl_singleton hv x e₂
  · obtain ⟨w, hw, hdiff⟩ := exists_sep_vertex_edge_compl_singleton hv y e₁
    exact ⟨w, hw, hdiff.symm⟩
  · have hne : e₁ ≠ e₂ := fun h ↦ hxy (congrArg Sum.inr h)
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with
    | _ a b =>
      induction s₂ using Sym2.ind with
      | _ c d =>
        have hsne : s(a, b) ≠ s(c, d) := fun h ↦ hne (Subtype.ext h)
        obtain ⟨u, hu1, hu2⟩ := exists_mem_notMem_of_ne_edge hs₁ hsne
        obtain ⟨w, hw2, hw1⟩ := exists_mem_notMem_of_ne_edge hs₂ hsne.symm
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := fun h ↦ hw1 (h ▸ hu1)
          refine ⟨w, hwv, ?_⟩
          simp only [elemEDist_inr]
          rw [G.edgeEDist_eq_zero_iff.mpr hw2]
          exact fun h ↦ hw1 (G.edgeEDist_eq_zero_iff.mp h)
        · refine ⟨u, huv, ?_⟩
          simp only [elemEDist_inr]
          rw [G.edgeEDist_eq_zero_iff.mpr hu1]
          exact fun h ↦ hu2 (G.edgeEDist_eq_zero_iff.mp h.symm)

/-- For any finite simple graph `G`, `G.mixedMetricDim = Fintype.card V` if and only if
`G` is a maximal neighbor graph. -/
theorem mixedMetricDim_eq_card_iff_isMaximalNeighborGraph [Fintype V] (G : SimpleGraph V) :
    G.mixedMetricDim = Fintype.card V ↔ G.IsMaximalNeighborGraph := by
  classical
  constructor
  · -- Step 1: a vertex with no maximal neighbor yields a mixed metric generator of size `|V| - 1`.
    intro hdim
    by_contra hnot
    rw [isMaximalNeighborGraph_iff] at hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    have hgen : G.IsMixedMetricGenerator (({v}ᶜ : Set V)) :=
      isMixedMetricGenerator_compl_singleton hv
    have hcoe : ((Finset.univ.erase v : Finset V) : Set V) = ({v}ᶜ : Set V) := by ext x; simp
    have hle := mixedMetricDim_le_of_isMixedMetricGenerator (hcoe ▸ hgen)
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  · -- Step 2: every vertex `v` is forced into any mixed metric generator via a maximal neighbor.
    intro hmng
    refine le_antisymm G.mixedMetricDim_le_card ?_
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
    rw [← hcard]
    have hall : ∀ v : V, v ∈ S := by
      intro v
      obtain ⟨u, hadj, hsub⟩ := hmng v
      let e : G.edgeSet := ⟨s(v, u), hadj⟩
      obtain ⟨w, hwS, hdiff⟩ := hS (Sum.inl_ne_inr (a := u) (b := e))
      simp only [elemEDist_inl, elemEDist_inr, e, edgeEDist_mk] at hdiff
      have hlt : G.edist w v < G.edist w u := by
        rcases le_total (G.edist w v) (G.edist w u) with h | h
        · rw [min_eq_left h] at hdiff; exact lt_of_le_of_ne h hdiff.symm
        · rw [min_eq_right h] at hdiff; exact (hdiff rfl).elim
      have hw_mem : w ∈ G.closerSet v u := hlt
      rw [closerSet_eq_singleton_of_closedNeighborSet_subset hadj hsub, Set.mem_singleton_iff]
        at hw_mem
      exact hw_mem ▸ hwS
    simpa [← Finset.card_univ] using Finset.card_le_card fun v _ ↦ hall v

end MaximalNeighbor

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `⊤ : SimpleGraph (Fin 3)` is a maximal neighbor graph. -/
theorem isMaximalNeighborGraph_top_fin_three :
    Nontrivial (Fin 3) ∧ (⊤ : SimpleGraph (Fin 3)).IsMaximalNeighborGraph := by
  refine ⟨inferInstance, fun v ↦ ?_⟩
  obtain ⟨u, huv⟩ := exists_ne v
  exact ⟨u, huv.symm, fun z _ ↦ by
    rw [mem_closedNeighborSet, top_adj]
    rcases eq_or_ne z u with rfl | hzu
    · exact Or.inl rfl
    · exact Or.inr hzu.symm⟩

/-- Negative witness: `pathGraph 3` is not a maximal neighbor graph (since its mixed metric
dimension is `2 < 3`). -/
theorem not_isMaximalNeighborGraph_pathGraph_three :
    Nontrivial (Fin 3) ∧ ¬ (pathGraph 3).IsMaximalNeighborGraph := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have heq := (mixedMetricDim_eq_card_iff_isMaximalNeighborGraph (pathGraph 3)).mpr h
  rw [mixedMetricDim_pathGraph (by decide), Fintype.card_fin] at heq
  omega

end Witnesses

end SimpleGraph

end
