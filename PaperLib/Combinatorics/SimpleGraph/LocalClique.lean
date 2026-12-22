/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Vertex and Edge Clique Numbers for Simple Graphs

This module develops vertex-localized and edge-localized clique numbers on finite simple graphs:

1. **Vertex and edge clique numbers**: `SimpleGraph.vertexCliqueNum` (`cl_G(v)`, the
   maximum order of a clique containing `v`) and `SimpleGraph.edgeCliqueNum` (`cl_G(e)`,
   the maximum order of a clique containing both endpoints of `e`), together with monotonicity,
   isomorphism invariance, component-closed restriction identities, degree bounds, and behavior on
   complete multipartite subgraphs.
2. **Concrete witness**: `SimpleGraph.trianglePendantGraph`, a 4-vertex triangle with a pendant
   edge strictly separating `vertexCliqueNum`, `edgeCliqueNum`, and `cliqueNum`.

## Main declarations

- `SimpleGraph.vertexCliqueNum`, `SimpleGraph.vertexCliqueNum_def`,
  `SimpleGraph.IsNClique.le_vertexCliqueNum`, `SimpleGraph.IsClique.card_le_vertexCliqueNum`,
  `SimpleGraph.exists_isNClique_vertexCliqueNum`, `SimpleGraph.one_le_vertexCliqueNum`,
  `SimpleGraph.vertexCliqueNum_ne_zero`, `SimpleGraph.two_le_vertexCliqueNum_of_adj`,
  `SimpleGraph.vertexCliqueNum_le_cliqueNum`, `SimpleGraph.vertexCliqueNum_le_degree_add_one`,
  `SimpleGraph.vertexCliqueNum_mono`, `SimpleGraph.Iso.vertexCliqueNum_eq`,
  `SimpleGraph.vertexCliqueNum_bot`, `SimpleGraph.vertexCliqueNum_top`,
  `SimpleGraph.vertexCliqueNum_induce_le`, `SimpleGraph.IsCompClosed.vertexCliqueNum_induce`.
- `SimpleGraph.edgeCliqueNum`, `SimpleGraph.edgeCliqueNum_def`, `SimpleGraph.edgeCliqueNum_mk`,
  `SimpleGraph.IsNClique.le_edgeCliqueNum`, `SimpleGraph.IsClique.card_le_edgeCliqueNum`,
  `SimpleGraph.exists_isNClique_edgeCliqueNum`, `SimpleGraph.two_le_edgeCliqueNum_of_adj`,
  `SimpleGraph.two_le_edgeCliqueNum_of_mem_edgeFinset`,
  `SimpleGraph.edgeCliqueNum_le_vertexCliqueNum_left`,
  `SimpleGraph.edgeCliqueNum_le_vertexCliqueNum_right`,
  `SimpleGraph.edgeCliqueNum_le_vertexCliqueNum`, `SimpleGraph.edgeCliqueNum_le_cliqueNum`,
  `SimpleGraph.edgeCliqueNum_mono`, `SimpleGraph.Iso.edgeCliqueNum_eq`,
  `SimpleGraph.edgeCliqueNum_self`, `SimpleGraph.edgeCliqueNum_bot`,
  `SimpleGraph.edgeCliqueNum_top`, `SimpleGraph.edgeCliqueNum_induce_le`,
  `SimpleGraph.IsCompClosed.edgeCliqueNum_induce`,
  `SimpleGraph.le_vertexCliqueNum_of_isCompleteBetween`,
  `SimpleGraph.le_edgeCliqueNum_of_isCompleteBetween`,
  `SimpleGraph.localCliqueNum_eq_of_partition_support`.
- `SimpleGraph.trianglePendantGraph`, `SimpleGraph.edgeCliqueNum_trianglePendantGraph_zero_one`,
  `SimpleGraph.edgeCliqueNum_trianglePendantGraph_two_three`,
  `SimpleGraph.vertexCliqueNum_trianglePendantGraph_two`,
  `SimpleGraph.vertexCliqueNum_trianglePendantGraph_three`.

## References

* Lele Liu, Bo Ning, *A new spectral Turán theorem for weighted graphs and consequences*,
  arXiv:2510.26410 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### Private Combinatorial Helpers -/

private lemma IsNClique.map_iso {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) {n : ℕ} {s : Finset V} (hs : G.IsNClique n s) :
    K.IsNClique n (s.map e.toEquiv.toEmbedding) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, (Finset.card_map _).trans hs.card_eq⟩
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact e.map_rel_iff.mpr (hs.isClique ha hb (fun h ↦ hxy (congrArg e h)))

/-! ### 1. Vertex and Edge Clique Numbers -/

section LocalClique

variable {V W : Type*}

/-- The **vertex clique number** `cl_G(v)` of a vertex `v` in a simple graph `G`, defined as the
maximum cardinality of a finite clique of `G` containing `v` (returning `0` if unbounded). -/
noncomputable def vertexCliqueNum (G : SimpleGraph V) (v : V) : ℕ :=
  sSup {n | ∃ s : Finset V, G.IsNClique n s ∧ v ∈ s}

theorem vertexCliqueNum_def (G : SimpleGraph V) (v : V) :
    G.vertexCliqueNum v = sSup {n | ∃ s : Finset V, G.IsNClique n s ∧ v ∈ s} := by
  rw [vertexCliqueNum]

private lemma bddAbove_vertexCliqueNum [Finite V] (G : SimpleGraph V) (v : V) :
    BddAbove {n | ∃ s : Finset V, G.IsNClique n s ∧ v ∈ s} := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨s, hs, _⟩
  exact hs.card_eq ▸ Finset.card_le_univ s

/-- Every finite `n`-clique containing `v` satisfies `n ≤ G.vertexCliqueNum v`. -/
theorem IsNClique.le_vertexCliqueNum [Finite V] {G : SimpleGraph V} {n : ℕ} {s : Finset V}
    {v : V} (hs : G.IsNClique n s) (hv : v ∈ s) : n ≤ G.vertexCliqueNum v :=
  le_csSup (bddAbove_vertexCliqueNum G v) ⟨s, hs, hv⟩

/-- Every finite clique `s` containing `v` satisfies `#s ≤ G.vertexCliqueNum v`. -/
theorem IsClique.card_le_vertexCliqueNum [Finite V] {G : SimpleGraph V} {s : Finset V} {v : V}
    (hs : G.IsClique (s : Set V)) (hv : v ∈ s) : #s ≤ G.vertexCliqueNum v :=
  IsNClique.le_vertexCliqueNum ⟨hs, rfl⟩ hv

/-- Every vertex in a finite simple graph belongs to a clique of cardinality
`G.vertexCliqueNum v`. -/
theorem exists_isNClique_vertexCliqueNum [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ s : Finset V, G.IsNClique (G.vertexCliqueNum v) s ∧ v ∈ s := by
  have hne : {n | ∃ s : Finset V, G.IsNClique n s ∧ v ∈ s}.Nonempty :=
    ⟨1, {v}, (isNClique_singleton (G := G) (a := v)).mpr rfl, Finset.mem_singleton_self v⟩
  exact Nat.sSup_mem hne (bddAbove_vertexCliqueNum G v)

/-- In a finite simple graph, every vertex has `1 ≤ G.vertexCliqueNum v`. -/
theorem one_le_vertexCliqueNum [Finite V] (G : SimpleGraph V) (v : V) :
    1 ≤ G.vertexCliqueNum v :=
  ((isNClique_singleton (G := G) (a := v)).mpr rfl).le_vertexCliqueNum
    (Finset.mem_singleton_self v)

/-- In a finite simple graph, the vertex clique number is never `0`. -/
theorem vertexCliqueNum_ne_zero [Finite V] (G : SimpleGraph V) (v : V) :
    G.vertexCliqueNum v ≠ 0 :=
  Nat.ne_of_gt (G.one_le_vertexCliqueNum v)

/-- If `v` has a neighbor in a finite simple graph `G`, then `2 ≤ G.vertexCliqueNum v`. -/
theorem two_le_vertexCliqueNum_of_adj [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    2 ≤ G.vertexCliqueNum u := by
  classical
  have h2 : G.IsNClique 2 ({u, v} : Finset V) :=
    ⟨by simpa [Finset.coe_insert, Finset.coe_singleton] using isClique_pair.mpr fun _ ↦ h,
      Finset.card_pair h.ne⟩
  exact h2.le_vertexCliqueNum (Finset.mem_insert_self u {v})

/-- Every vertex clique number is bounded above by the global clique number `G.cliqueNum`. -/
theorem vertexCliqueNum_le_cliqueNum [Finite V] (G : SimpleGraph V) (v : V) :
    G.vertexCliqueNum v ≤ G.cliqueNum := by
  obtain ⟨s, hs, _⟩ := G.exists_isNClique_vertexCliqueNum v
  exact hs.card_eq ▸ hs.isClique.card_le_cliqueNum

/-- For every vertex `v` in a finite simple graph, `G.vertexCliqueNum v ≤ G.degree v + 1`. -/
theorem vertexCliqueNum_le_degree_add_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.vertexCliqueNum v ≤ G.degree v + 1 := by
  classical
  obtain ⟨s, hs, hv⟩ := G.exists_isNClique_vertexCliqueNum v
  have hsub : s.erase v ⊆ G.neighborFinset v := fun w hw ↦ by
    obtain ⟨hwne, hws⟩ := Finset.mem_erase.mp hw
    exact (G.mem_neighborFinset v w).mpr (hs.isClique hv hws hwne.symm)
  have hle : #(s.erase v) ≤ G.degree v :=
    (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree v)
  have hcard : #s = #(s.erase v) + 1 := (Finset.card_erase_add_one hv).symm
  have hsc : #s = G.vertexCliqueNum v := hs.card_eq
  omega

/-- Vertex clique numbers are monotone with respect to spanning subgraph inclusion. -/
@[gcongr]
theorem vertexCliqueNum_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (v : V) :
    G.vertexCliqueNum v ≤ H.vertexCliqueNum v := by
  obtain ⟨s, hs, hv⟩ := G.exists_isNClique_vertexCliqueNum v
  exact (hs.mono h).le_vertexCliqueNum hv

/-- Graph isomorphisms preserve `SimpleGraph.vertexCliqueNum`. -/
theorem Iso.vertexCliqueNum_eq [Finite V] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) (v : V) : G.vertexCliqueNum v = K.vertexCliqueNum (e v) := by
  have : Finite W := Finite.of_equiv V e.toEquiv
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hv⟩ := G.exists_isNClique_vertexCliqueNum v
    exact (hs.map_iso e).le_vertexCliqueNum (Finset.mem_map_of_mem _ hv)
  · obtain ⟨t, ht, hvt⟩ := K.exists_isNClique_vertexCliqueNum (e v)
    simpa [e.symm_apply_apply] using
      (ht.map_iso e.symm).le_vertexCliqueNum (Finset.mem_map_of_mem _ hvt)

@[simp]
theorem vertexCliqueNum_bot [Finite V] (v : V) :
    (⊥ : SimpleGraph V).vertexCliqueNum v = 1 := by
  refine le_antisymm ?_ ((⊥ : SimpleGraph V).one_le_vertexCliqueNum v)
  obtain ⟨s, hs, _⟩ := (⊥ : SimpleGraph V).exists_isNClique_vertexCliqueNum v
  exact (isNClique_bot_iff.mp hs).1

@[simp]
theorem vertexCliqueNum_top [Finite V] (v : V) :
    (⊤ : SimpleGraph V).vertexCliqueNum v = Nat.card V :=
  le_antisymm ((⊤ : SimpleGraph V).vertexCliqueNum_le_cliqueNum v |>.trans_eq (cliqueNum_top V))
    (by
      have := Fintype.ofFinite V
      simpa [Nat.card_eq_fintype_card] using
        IsClique.card_le_vertexCliqueNum (G := (⊤ : SimpleGraph V))
          (s := Finset.univ) (v := v) (IsClique.top _) (Finset.mem_univ v))

/-- The vertex clique number of an induced subgraph is at most that in the ambient graph. -/
theorem vertexCliqueNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) (v : S) :
    (G.induce S).vertexCliqueNum v ≤ G.vertexCliqueNum v.val := by
  obtain ⟨s, hs, hv⟩ := (G.induce S).exists_isNClique_vertexCliqueNum v
  rw [isNClique_induce_iff] at hs
  exact hs.le_vertexCliqueNum (Finset.mem_map.mpr ⟨v, hv, rfl⟩)

/-- Restriction to a component-closed vertex subset preserves `SimpleGraph.vertexCliqueNum`. -/
theorem IsCompClosed.vertexCliqueNum_induce [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsCompClosed S) (v : S) :
    (G.induce S).vertexCliqueNum v = G.vertexCliqueNum v.val := by
  classical
  refine le_antisymm (G.vertexCliqueNum_induce_le S v) ?_
  obtain ⟨K, hK, hvK⟩ := G.exists_isNClique_vertexCliqueNum v.val
  have hmem : ∀ w ∈ K, w ∈ S := fun w hw ↦ by
    by_cases hwv : w = v.val
    · exact hwv ▸ v.property
    · exact hS v.property (hK.isClique hvK hw (Ne.symm hwv))
  let K' : Finset S := K.subtype (· ∈ S)
  have hmap : K'.map (.subtype _) = K := Finset.subtype_map_of_mem hmem
  have hK' : (G.induce S).IsNClique (G.vertexCliqueNum v.val) K' :=
    (isNClique_induce_iff S K' _).mpr (hmap.symm ▸ hK)
  exact hK'.le_vertexCliqueNum (Finset.mem_subtype.mpr hvK)

/-- The **edge clique number** `cl_G(e)` of a vertex pair `e : Sym2 V` in `G`, defined as the
maximum cardinality of a finite clique of `G` containing both endpoints of `e` (returning `0` when
no such clique exists). -/
noncomputable def edgeCliqueNum (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  sSup {n | ∃ s : Finset V, G.IsNClique n s ∧ ∀ v ∈ e, v ∈ s}

theorem edgeCliqueNum_def (G : SimpleGraph V) (e : Sym2 V) :
    G.edgeCliqueNum e = sSup {n | ∃ s : Finset V, G.IsNClique n s ∧ ∀ v ∈ e, v ∈ s} := by
  rw [edgeCliqueNum]

theorem edgeCliqueNum_mk (G : SimpleGraph V) (u v : V) :
    G.edgeCliqueNum s(u, v) = sSup {n | ∃ s : Finset V, G.IsNClique n s ∧ u ∈ s ∧ v ∈ s} := by
  simp only [edgeCliqueNum_def, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

private lemma bddAbove_edgeCliqueNum [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    BddAbove {n | ∃ s : Finset V, G.IsNClique n s ∧ ∀ v ∈ e, v ∈ s} := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨s, hs, _⟩
  exact hs.card_eq ▸ Finset.card_le_univ s

/-- Every finite `n`-clique containing both endpoints of `e` satisfies `n ≤ G.edgeCliqueNum e`. -/
theorem IsNClique.le_edgeCliqueNum [Finite V] {G : SimpleGraph V} {n : ℕ} {s : Finset V}
    {e : Sym2 V} (hs : G.IsNClique n s) (he : ∀ v ∈ e, v ∈ s) : n ≤ G.edgeCliqueNum e :=
  le_csSup (bddAbove_edgeCliqueNum G e) ⟨s, hs, he⟩

/-- Every finite clique `s` containing both endpoints of `e` satisfies `#s ≤ G.edgeCliqueNum e`. -/
theorem IsClique.card_le_edgeCliqueNum [Finite V] {G : SimpleGraph V} {s : Finset V} {e : Sym2 V}
    (hs : G.IsClique (s : Set V)) (he : ∀ v ∈ e, v ∈ s) : #s ≤ G.edgeCliqueNum e :=
  IsNClique.le_edgeCliqueNum ⟨hs, rfl⟩ he

/-- Every adjacent pair `{u, v}` in a finite graph belongs to a clique of size
`G.edgeCliqueNum s(u, v)`. -/
theorem exists_isNClique_edgeCliqueNum [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ∃ s : Finset V, G.IsNClique (G.edgeCliqueNum s(u, v)) s ∧ u ∈ s ∧ v ∈ s := by
  classical
  have h2 : G.IsNClique 2 ({u, v} : Finset V) :=
    ⟨by simpa [Finset.coe_insert, Finset.coe_singleton] using isClique_pair.mpr fun _ ↦ h,
      Finset.card_pair h.ne⟩
  have hne : {n | ∃ s : Finset V, G.IsNClique n s ∧ ∀ w ∈ s(u, v), w ∈ s}.Nonempty :=
    ⟨2, {u, v}, h2, fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
  obtain ⟨s, hs, hmem⟩ := Nat.sSup_mem hne (bddAbove_edgeCliqueNum G s(u, v))
  exact ⟨s, hs, hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v)⟩

/-- Every adjacent pair `{u, v}` in a finite graph has `2 ≤ G.edgeCliqueNum s(u, v)`. -/
theorem two_le_edgeCliqueNum_of_adj [Finite V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    2 ≤ G.edgeCliqueNum s(u, v) := by
  classical
  have h2 : G.IsNClique 2 ({u, v} : Finset V) :=
    ⟨by simpa [Finset.coe_insert, Finset.coe_singleton] using isClique_pair.mpr fun _ ↦ h,
      Finset.card_pair h.ne⟩
  exact h2.le_edgeCliqueNum fun w hw ↦ by
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp

/-- Every edge `e ∈ G.edgeFinset` satisfies `2 ≤ G.edgeCliqueNum e`. -/
theorem two_le_edgeCliqueNum_of_mem_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) : 2 ≤ G.edgeCliqueNum e := by
  induction e using Sym2.ind with | _ u v =>
    exact two_le_edgeCliqueNum_of_adj (G.mem_edgeFinset.mp he)

/-- For adjacent vertices `u` and `v`, `G.edgeCliqueNum s(u, v) ≤ G.vertexCliqueNum u`. -/
theorem edgeCliqueNum_le_vertexCliqueNum_left [Finite V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edgeCliqueNum s(u, v) ≤ G.vertexCliqueNum u := by
  obtain ⟨s, hs, hu, _⟩ := exists_isNClique_edgeCliqueNum h
  exact hs.le_vertexCliqueNum hu

/-- For adjacent vertices `u` and `v`, `G.edgeCliqueNum s(u, v) ≤ G.vertexCliqueNum v`. -/
theorem edgeCliqueNum_le_vertexCliqueNum_right [Finite V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edgeCliqueNum s(u, v) ≤ G.vertexCliqueNum v := by
  obtain ⟨s, hs, _, hv⟩ := exists_isNClique_edgeCliqueNum h
  exact hs.le_vertexCliqueNum hv

/-- For any edge `e ∈ G.edgeSet`, `G.edgeCliqueNum e ≤ G.vertexCliqueNum w` for each endpoint
`w ∈ e`. -/
theorem edgeCliqueNum_le_vertexCliqueNum [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) {w : V} (hw : w ∈ e) : G.edgeCliqueNum e ≤ G.vertexCliqueNum w := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact edgeCliqueNum_le_vertexCliqueNum_left he
    · exact edgeCliqueNum_le_vertexCliqueNum_right he

/-- Every edge clique number is bounded above by the global clique number `G.cliqueNum`. -/
theorem edgeCliqueNum_le_cliqueNum [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    G.edgeCliqueNum e ≤ G.cliqueNum := by
  by_cases hne : {n | ∃ s : Finset V, G.IsNClique n s ∧ ∀ v ∈ e, v ∈ s}.Nonempty
  · obtain ⟨s, hs, _⟩ := Nat.sSup_mem hne (bddAbove_edgeCliqueNum G e)
    exact le_of_eq_of_le hs.card_eq.symm hs.isClique.card_le_cliqueNum
  · rw [edgeCliqueNum_def, Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le _

/-- Edge clique numbers are monotone with respect to spanning subgraph inclusion. -/
@[gcongr]
theorem edgeCliqueNum_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (e : Sym2 V) :
    G.edgeCliqueNum e ≤ H.edgeCliqueNum e := by
  by_cases hne : {n | ∃ s : Finset V, G.IsNClique n s ∧ ∀ v ∈ e, v ∈ s}.Nonempty
  · obtain ⟨s, hs, he⟩ := Nat.sSup_mem hne (bddAbove_edgeCliqueNum G e)
    exact (hs.mono h).le_edgeCliqueNum he
  · rw [edgeCliqueNum_def, Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le _

private lemma edgeCliqueNum_iso_le [Finite V] [Finite W] {G : SimpleGraph V}
    {K : SimpleGraph W} (e : G ≃g K) (p : Sym2 V) :
    G.edgeCliqueNum p ≤ K.edgeCliqueNum (Sym2.map e p) := by
  by_cases hne : {n | ∃ s : Finset V, G.IsNClique n s ∧ ∀ v ∈ p, v ∈ s}.Nonempty
  · obtain ⟨s, hs, hp⟩ := Nat.sSup_mem hne (bddAbove_edgeCliqueNum G p)
    refine (hs.map_iso e).le_edgeCliqueNum fun y hy ↦ ?_
    rcases Sym2.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_map_of_mem _ (hp a ha)
  · rw [edgeCliqueNum_def, Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le _

/-- Graph isomorphisms preserve `SimpleGraph.edgeCliqueNum`. -/
theorem Iso.edgeCliqueNum_eq [Finite V] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) (p : Sym2 V) : G.edgeCliqueNum p = K.edgeCliqueNum (Sym2.map e p) := by
  have : Finite W := Finite.of_equiv V e.toEquiv
  refine le_antisymm (edgeCliqueNum_iso_le e p) ?_
  have hrev := edgeCliqueNum_iso_le e.symm (Sym2.map e p)
  simpa [Sym2.map_map, Function.comp_def, e.symm_apply_apply] using hrev

@[simp]
theorem edgeCliqueNum_self (G : SimpleGraph V) (v : V) :
    G.edgeCliqueNum s(v, v) = G.vertexCliqueNum v := by
  simp [edgeCliqueNum_mk, vertexCliqueNum_def]

@[simp]
theorem edgeCliqueNum_bot {u v : V} (h : u ≠ v) :
    (⊥ : SimpleGraph V).edgeCliqueNum s(u, v) = 0 := by
  rw [edgeCliqueNum_mk]
  have hem :
      {n | ∃ s : Finset V, (⊥ : SimpleGraph V).IsNClique n s ∧ u ∈ s ∧ v ∈ s} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro n ⟨s, hs, hu, hv⟩
    exact hs.isClique hu hv h
  rw [hem, sSup_empty, Nat.bot_eq_zero]

@[simp]
theorem edgeCliqueNum_top [Finite V] (e : Sym2 V) :
    (⊤ : SimpleGraph V).edgeCliqueNum e = Nat.card V :=
  le_antisymm ((⊤ : SimpleGraph V).edgeCliqueNum_le_cliqueNum e |>.trans_eq (cliqueNum_top V))
    (by
      have := Fintype.ofFinite V
      simpa [Nat.card_eq_fintype_card] using
        IsClique.card_le_edgeCliqueNum (G := (⊤ : SimpleGraph V))
          (s := Finset.univ) (e := e) (IsClique.top _) (fun v _ ↦ Finset.mem_univ v))

/-- The edge clique number of an induced subgraph is at most that in the ambient graph. -/
theorem edgeCliqueNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) (e : Sym2 S) :
    (G.induce S).edgeCliqueNum e ≤ G.edgeCliqueNum (Sym2.map Subtype.val e) := by
  by_cases hne :
      {n | ∃ s : Finset S, (G.induce S).IsNClique n s ∧ ∀ w ∈ e, w ∈ s}.Nonempty
  · obtain ⟨s, hs, he⟩ := Nat.sSup_mem hne (bddAbove_edgeCliqueNum (G.induce S) e)
    rw [isNClique_induce_iff] at hs
    refine hs.le_edgeCliqueNum fun w hw ↦ ?_
    rcases Sym2.mem_map.mp hw with ⟨x, hx, rfl⟩
    exact Finset.mem_map.mpr ⟨x, he x hx, rfl⟩
  · rw [edgeCliqueNum_def, Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le _

/-- Restriction to a component-closed vertex subset preserves `SimpleGraph.edgeCliqueNum`. -/
theorem IsCompClosed.edgeCliqueNum_induce [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsCompClosed S) {u v : S} (h : G.Adj u.val v.val) :
    (G.induce S).edgeCliqueNum s(u, v) = G.edgeCliqueNum s(u.val, v.val) := by
  classical
  refine le_antisymm (by simpa [Sym2.map_mk] using G.edgeCliqueNum_induce_le S s(u, v)) ?_
  obtain ⟨K, hK, huK, hvK⟩ := exists_isNClique_edgeCliqueNum h
  have hmem : ∀ w ∈ K, w ∈ S := fun w hw ↦ by
    by_cases hwu : w = u.val
    · exact hwu ▸ u.property
    · exact hS u.property (hK.isClique huK hw (Ne.symm hwu))
  let K' : Finset S := K.subtype (· ∈ S)
  have hmap : K'.map (.subtype _) = K := Finset.subtype_map_of_mem hmem
  have hK' : (G.induce S).IsNClique (G.edgeCliqueNum s(u.val, v.val)) K' :=
    (isNClique_induce_iff S K' _).mpr (hmap.symm ▸ hK)
  refine hK'.le_edgeCliqueNum fun w hw ↦ Finset.mem_subtype.mpr ?_
  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

private lemma card_le_of_isClique_subset_iUnion_isIndepSet {G : SimpleGraph V} {r : ℕ}
    {P : Fin r → Finset V} (hindep : ∀ i, G.IsIndepSet (P i : Set V)) {K : Finset V}
    (hK : G.IsClique (K : Set V)) (hK_sub : (K : Set V) ⊆ ⋃ i, (P i : Set V)) : #K ≤ r := by
  classical
  have hpick : ∀ v ∈ K, ∃ i : Fin r, v ∈ P i := fun v hv ↦ by
    have hvU : v ∈ ⋃ i, (P i : Set V) := hK_sub hv
    simpa using hvU
  let f : K → Fin r := fun v ↦ (hpick v.val v.property).choose
  have hf_mem : ∀ v : K, v.val ∈ P (f v) := fun v ↦ (hpick v.val v.property).choose_spec
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_contra hne
    have hne' : u.val ≠ v.val := fun h ↦ hne (Subtype.ext h)
    exact hindep (f u) (hf_mem u) (huv ▸ hf_mem v) hne' (hK u.property v.property hne')
  simpa using Fintype.card_le_of_injective f hf_inj

/-- Any family of `r` nonempty pairwise completely joined parts `P i` forces
`r ≤ G.vertexCliqueNum v` at every member `v ∈ P i₀`. -/
theorem le_vertexCliqueNum_of_isCompleteBetween [Finite V] {G : SimpleGraph V} {r : ℕ}
    {P : Fin r → Finset V} (hne : ∀ i, (P i).Nonempty)
    (hcomp : Pairwise fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V))
    {i₀ : Fin r} {v : V} (hv : v ∈ P i₀) :
    r ≤ G.vertexCliqueNum v := by
  classical
  let pick : Fin r → V := fun i ↦ if i = i₀ then v else (hne i).choose
  have hpick_mem : ∀ i, pick i ∈ P i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [pick, hv]
    · simp [pick, hi, (hne i).choose_spec]
  have hpick_inj : Function.Injective pick := fun i j hij ↦ by
    by_contra hne_ij
    exact (hcomp hne_ij (hpick_mem i) (hpick_mem j)).ne hij
  let K : Finset V := Finset.univ.image pick
  have hK_card : #K = r := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
  have hK_cliq : G.IsClique (K : Set V) := by
    rintro x hx y hy hxy
    simp only [K, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
    exact hcomp hij (hpick_mem i) (hpick_mem j)
  have hvK : v ∈ K := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, by simp [pick]⟩
  exact hK_card ▸ hK_cliq.card_le_vertexCliqueNum hvK

/-- Any family of `r` nonempty pairwise completely joined parts `P i` forces
`r ≤ G.edgeCliqueNum s(u, v)` whenever `u ∈ P i₀`, `v ∈ P j₀`, and `i₀ ≠ j₀`. -/
theorem le_edgeCliqueNum_of_isCompleteBetween [Finite V] {G : SimpleGraph V} {r : ℕ}
    {P : Fin r → Finset V} (hne : ∀ i, (P i).Nonempty)
    (hcomp : Pairwise fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V))
    {i₀ j₀ : Fin r} (hij : i₀ ≠ j₀) {u v : V} (hu : u ∈ P i₀) (hv : v ∈ P j₀) :
    r ≤ G.edgeCliqueNum s(u, v) := by
  classical
  let pick : Fin r → V := fun i ↦ if i = i₀ then u else if i = j₀ then v else (hne i).choose
  have hpick_mem : ∀ i, pick i ∈ P i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [pick, hu]
    · by_cases hj : i = j₀
      · subst hj; simp [pick, hi, hv]
      · simp [pick, hi, hj, (hne i).choose_spec]
  have hpick_inj : Function.Injective pick := fun i j heq ↦ by
    by_contra hne_ij
    exact (hcomp hne_ij (hpick_mem i) (hpick_mem j)).ne heq
  let K : Finset V := Finset.univ.image pick
  have hK_card : #K = r := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
  have hK_cliq : G.IsClique (K : Set V) := by
    rintro x hx y hy hxy
    simp only [K, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij' : i ≠ j := fun h ↦ hxy (h ▸ rfl)
    exact hcomp hij' (hpick_mem i) (hpick_mem j)
  have huK : u ∈ K := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, by simp [pick]⟩
  have hvK : v ∈ K := Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, by simp [pick, hij.symm]⟩
  exact hK_card ▸ hK_cliq.card_le_edgeCliqueNum fun w hw ↦ by
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

/-- If `G.support` partitions into `r ≥ 2` nonempty independent sets `P i` that are pairwise
completely joined in `G`, then `G.vertexCliqueNum v = r` on `G.support` and
`G.edgeCliqueNum s(u, v) = r` on every edge of `G`. -/
theorem localCliqueNum_eq_of_partition_support [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hr : 2 ≤ r) {P : Fin r → Finset V} (hne : ∀ i, (P i).Nonempty)
    (hsupp : (⋃ i, (P i : Set V)) = G.support)
    (hindep : ∀ i, G.IsIndepSet (P i : Set V))
    (hcomp : Pairwise fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V)) :
    (∀ v ∈ G.support, G.vertexCliqueNum v = r) ∧
      (∀ u v, G.Adj u v → G.edgeCliqueNum s(u, v) = r) := by
  have hcliq_le : ∀ {K : Finset V}, G.IsClique (K : Set V) → 2 ≤ #K → #K ≤ r := by
    intro K hK hK2
    refine card_le_of_isClique_subset_iUnion_isIndepSet hindep hK fun z hz ↦ ?_
    rw [hsupp]
    obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne hK2 z
    exact ⟨w, hK hz hw hwz.symm⟩
  constructor
  · intro v hv
    obtain ⟨i, hi⟩ : ∃ i, v ∈ P i := by simpa [← hsupp] using hv
    refine le_antisymm ?_ (le_vertexCliqueNum_of_isCompleteBetween hne hcomp hi)
    obtain ⟨K, hK, _⟩ := G.exists_isNClique_vertexCliqueNum v
    by_cases hK2 : 2 ≤ #K
    · exact hK.card_eq ▸ hcliq_le hK.isClique hK2
    · exact le_trans (hK.card_eq ▸ (show #K ≤ 2 by omega)) hr
  · intro u v hadj
    obtain ⟨i, hi⟩ : ∃ i, u ∈ P i := by simpa [← hsupp] using hadj.mem_support_left
    obtain ⟨j, hj⟩ : ∃ j, v ∈ P j := by simpa [← hsupp] using hadj.mem_support_right
    have hij : i ≠ j := fun h ↦ hindep i hi (h ▸ hj) hadj.ne hadj
    refine le_antisymm ?_ (le_edgeCliqueNum_of_isCompleteBetween hne hcomp hij hi hj)
    obtain ⟨K, hK, _, _⟩ := exists_isNClique_edgeCliqueNum hadj
    have hK2 : 2 ≤ #K := hK.card_eq ▸ two_le_edgeCliqueNum_of_adj hadj
    exact hK.card_eq ▸ hcliq_le hK.isClique hK2

end LocalClique

/-! ### 2. Concrete Witness: Triangle with Pendant Edge -/

section Witnesses

/-- Triangle `{0, 1, 2}` with pendant edge `{2, 3}` on `Fin 4`, strictly separating
`edgeCliqueNum`, `vertexCliqueNum`, and `cliqueNum`. -/
@[expose] def trianglePendantGraph : SimpleGraph (Fin 4) where
  Adj a b := (a.val < 3 ∧ b.val < 3 ∧ a ≠ b) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun a b hab ↦ by
    rcases hab with ⟨ha, hb, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hb, ha, hne.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun a ha ↦ by
    rcases ha with ⟨_, _, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)⟩

/-- Decidable adjacency for `SimpleGraph.trianglePendantGraph`. -/
instance instDecidableRelAdjTrianglePendantGraph :
    DecidableRel trianglePendantGraph.Adj := fun a b ↦ by
  dsimp [trianglePendantGraph]; infer_instance

theorem edgeCliqueNum_trianglePendantGraph_zero_one :
    trianglePendantGraph.edgeCliqueNum s(0, 1) = 3 := by
  refine le_antisymm ?_ (IsClique.card_le_edgeCliqueNum (G := trianglePendantGraph)
    (s := ({0, 1, 2} : Finset (Fin 4))) (by decide) fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide)
  obtain ⟨K, hK, _, _⟩ := exists_isNClique_edgeCliqueNum (G := trianglePendantGraph)
    (u := (0 : Fin 4)) (v := 1) (by decide)
  by_contra! hgt
  have hK4 : K = Finset.univ := Finset.eq_univ_of_card K (by
    have := hK.card_eq; have hle := Finset.card_le_univ K
    simp only [Fintype.card_fin] at hle ⊢; omega)
  exact absurd (hK.isClique (hK4 ▸ Finset.mem_univ 0) (hK4 ▸ Finset.mem_univ 3) (by decide))
    (by decide)

theorem edgeCliqueNum_trianglePendantGraph_two_three :
    trianglePendantGraph.edgeCliqueNum s(2, 3) = 2 := by
  refine le_antisymm ?_
    (two_le_edgeCliqueNum_of_adj (G := trianglePendantGraph) (u := (2 : Fin 4)) (v := 3)
      (by decide))
  obtain ⟨K, hK, _, h3K⟩ := exists_isNClique_edgeCliqueNum
    (G := trianglePendantGraph) (u := (2 : Fin 4)) (v := 3) (by decide)
  have hsub : K ⊆ ({2, 3} : Finset (Fin 4)) := fun z hz ↦ by
    fin_cases z
    · exact absurd (hK.isClique h3K hz (by decide)) (by decide)
    · exact absurd (hK.isClique h3K hz (by decide)) (by decide)
    · decide
    · decide
  exact hK.card_eq ▸ Finset.card_le_card hsub

theorem vertexCliqueNum_trianglePendantGraph_two :
    trianglePendantGraph.vertexCliqueNum 2 = 3 := by
  have h3 : 3 ≤ trianglePendantGraph.vertexCliqueNum 2 :=
    IsClique.card_le_vertexCliqueNum (G := trianglePendantGraph)
      (s := ({0, 1, 2} : Finset (Fin 4))) (by decide) (by decide)
  refine le_antisymm ?_ h3
  obtain ⟨K, hK, _⟩ := trianglePendantGraph.exists_isNClique_vertexCliqueNum 2
  by_contra! hgt
  have hK4 : K = Finset.univ := Finset.eq_univ_of_card K (by
    have := hK.card_eq; have hle := Finset.card_le_univ K
    simp only [Fintype.card_fin] at hle ⊢; omega)
  exact absurd (hK.isClique (hK4 ▸ Finset.mem_univ 0) (hK4 ▸ Finset.mem_univ 3) (by decide))
    (by decide)

theorem vertexCliqueNum_trianglePendantGraph_three :
    trianglePendantGraph.vertexCliqueNum 3 = 2 := by
  have h2 : 2 ≤ trianglePendantGraph.vertexCliqueNum 3 :=
    two_le_vertexCliqueNum_of_adj (G := trianglePendantGraph) (u := (3 : Fin 4)) (v := 2)
      (by decide)
  refine le_antisymm ?_ h2
  obtain ⟨K, hK, h3K⟩ := trianglePendantGraph.exists_isNClique_vertexCliqueNum 3
  have hsub : K ⊆ ({2, 3} : Finset (Fin 4)) := fun z hz ↦ by
    fin_cases z
    · exact absurd (hK.isClique h3K hz (by decide)) (by decide)
    · exact absurd (hK.isClique h3K hz (by decide)) (by decide)
    · decide
    · decide
  exact hK.card_eq ▸ Finset.card_le_card hsub

end Witnesses

end SimpleGraph
