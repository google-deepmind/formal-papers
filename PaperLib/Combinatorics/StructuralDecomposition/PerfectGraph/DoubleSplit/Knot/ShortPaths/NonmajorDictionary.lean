/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.MajorPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Bookkeeping for a vertex that is not major

This file collects small facts used when the result on paths with nonlocal attachments is applied in
the complement to a single vertex `f`. It lists the neighbours in the complement of the eight ends
of a knot whose paths have length one. It moves a statement that `f` and a vertex `a` have the same
neighbours in a set from the complement back to `G`. It also shows that a branch is determined by
its two ends, and that an edge between two branch-vertices is a branch.

## Main results

* `knot_compl_neighbours`: the neighbours of the ends in the complement
* `branch_edges_eq`: a branch is determined by its ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `f` lie outside `K`. Suppose that in the complement `f` is complete to `S` and all
neighbours of `f` in `K` lie in `T`. Let `a` be a vertex outside `W ⊆ K` whose neighbours in the
complement inside `W` are exactly the vertices of `W` in `S`. If every vertex of `W` in `T` lies in
`S`, then `f` and `a` have the same neighbours in `W`. -/
theorem adj_iff_of_compl_neighbour_bounds {G : SimpleGraph V} {K : Set V} {f a : V} (hfK : f ∉ K)
    {S T W : Set V}
    (hsup : ∀ w ∈ S, Gᶜ.Adj f w)
    (hsub : ∀ w ∈ K, Gᶜ.Adj f w → w ∈ T)
    (hTW : ∀ w ∈ W, w ∈ T → w ∈ S)
    (ha : ∀ w ∈ W, (Gᶜ.Adj a w ↔ w ∈ S))
    (hW : W ⊆ K) (haW : a ∉ W) :
    ∀ w ∈ W, (G.Adj f w ↔ G.Adj a w) := by
  intro w hw
  have hwK : w ∈ K := hW hw
  have hfw : f ≠ w := fun h => hfK (h ▸ hwK)
  have haw : a ≠ w := fun h => haW (h ▸ hw)
  have hf : Gᶜ.Adj f w ↔ w ∈ S := by
    refine ⟨fun h => hTW w hw (hsub w hwK h), fun h => hsup w h⟩
  have h1 : G.Adj f w ↔ ¬ (w ∈ S) := by
    rw [← hf]
    simp only [SimpleGraph.compl_adj, not_and, not_not]
    exact ⟨fun h h' => h, fun h => h hfw⟩
  have h2 : G.Adj a w ↔ ¬ (w ∈ S) := by
    rw [← ha w hw]
    simp only [SimpleGraph.compl_adj, not_and, not_not]
    exact ⟨fun h h' => h, fun h => h haw⟩
  rw [h1, h2]

section Neighbourhoods

variable {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K : Set V}

omit [Fintype V] [DecidableEq V] in
/-- From a two-clause non-adjacency description between `Q` and `{a, b}`, `a` is nonadjacent to
`w ∈ Q` precisely when `w = z`. -/
private theorem not_adj_left_iff_eq {G : SimpleGraph V} {Q : List V} {a b z z' w : V}
    (hab : a ≠ b) (hw : w ∈ Q)
    (hn : ∀ u ∈ Q, ∀ v ∈ ({a, b} : Set V), ¬ G.Adj u v ↔ (v = a ∧ u = z) ∨ (v = b ∧ u = z')) :
    ¬ G.Adj a w ↔ w = z := by
  rw [SimpleGraph.adj_comm, hn w hw a (by simp)]
  exact ⟨fun h => h.elim (fun t => t.2) (fun t => absurd t.1 hab), fun h => Or.inl ⟨rfl, h⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- From a two-clause non-adjacency description between `Q` and `{a, b}`, `b` is nonadjacent to
`w ∈ Q` precisely when `w = z'`. -/
private theorem not_adj_right_iff_eq {G : SimpleGraph V} {Q : List V} {a b z z' w : V}
    (hab : a ≠ b) (hw : w ∈ Q)
    (hn : ∀ u ∈ Q, ∀ v ∈ ({a, b} : Set V), ¬ G.Adj u v ↔ (v = a ∧ u = z) ∨ (v = b ∧ u = z')) :
    ¬ G.Adj b w ↔ w = z' := by
  rw [SimpleGraph.adj_comm, hn w hw b (by simp)]
  exact ⟨fun h => h.elim (fun t => absurd t.1 hab.symm) (fun t => t.2), fun h => Or.inr ⟨rfl, h⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- The `G̅`-neighbourhoods of the four path ends `b₁, a₁, a₂, b₂` on the rest of a short-path
knot. -/
private theorem knot_compl_neighbours_paths
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K) :
    (∀ w ∈ ({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj b₁ w ↔ w ∈ ({a₂, b₂, x₁, x₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj a₁ w ↔ w ∈ ({a₂, b₂, y₁, y₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj a₂ w ↔ w ∈ ({a₁, b₁, y₁, x₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj b₂ w ↔ w ∈ ({a₁, b₁, x₁, y₂} : Set V))) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hanti, -, -, -, -, -, hN11, hN12, hN21, hN22⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨⟨d1, d2, d3, -, -, -, -⟩, ⟨d8, d9, -, -, -, -⟩, ⟨d14, -, -, -, -⟩, -, -⟩ :=
    ShortPathKnotLabels.pairwise_ne hL
  have hP1mem : ∀ w ∈ P₁, w = a₁ ∨ w = b₁ := by intro w hw; rw [hL.P₁_eq] at hw; simpa using hw
  have hP2mem : ∀ w ∈ P₂, w = a₂ ∨ w = b₂ := by intro w hw; rw [hL.P₂_eq] at hw; simpa using hw
  have ha₁P : a₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have hb₁P : b₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have ha₂P : a₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hb₂P : b₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hna : ∀ u ∈ P₁, ∀ v ∈ P₂, ¬ G.Adj u v := fun _ hu _ hv => hanti hu hv
  have hna' : ∀ u ∈ P₁, ∀ v ∈ P₂, ¬ G.Adj v u := fun _ hu _ hv hh => hanti hu hv hh.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro w ((hw | hw) | hw)
    · rcases hP2mem w hw with hw | hw
      · rw [hw]; simp [SimpleGraph.compl_adj, hna b₁ hb₁P a₂ ha₂P, d8]
      · rw [hw]; simp [SimpleGraph.compl_adj, hna b₁ hb₁P b₂ hb₂P, d9]
    · obtain ⟨-, q2, q3, q4, q5, -⟩ := hL.Q₁_ne w hw
      have hn := not_adj_right_iff_eq d1 hw hN11
      simp [SimpleGraph.compl_adj, hn, q2.symm, q3, q4, q5]
    · obtain ⟨-, q2, q3, q4, q5, -⟩ := hL.Q₂_ne w hw
      have hn := not_adj_right_iff_eq d1 hw hN12
      simp [SimpleGraph.compl_adj, hn, q2.symm, q3, q4, q5]
  · rintro w ((hw | hw) | hw)
    · rcases hP2mem w hw with hw | hw
      · rw [hw]; simp [SimpleGraph.compl_adj, hna a₁ ha₁P a₂ ha₂P, d2]
      · rw [hw]; simp [SimpleGraph.compl_adj, hna a₁ ha₁P b₂ hb₂P, d3]
    · obtain ⟨q1, -, q3, q4, -, q6⟩ := hL.Q₁_ne w hw
      have hn := not_adj_left_iff_eq d1 hw hN11
      simp [SimpleGraph.compl_adj, hn, q1.symm, q3, q4, q6]
    · obtain ⟨q1, -, q3, q4, -, q6⟩ := hL.Q₂_ne w hw
      have hn := not_adj_left_iff_eq d1 hw hN12
      simp [SimpleGraph.compl_adj, hn, q1.symm, q3, q4, q6]
  · rintro w ((hw | hw) | hw)
    · rcases hP1mem w hw with hw | hw
      · rw [hw]; simp [SimpleGraph.compl_adj, hna' a₁ ha₁P a₂ ha₂P, d2.symm]
      · rw [hw]; simp [SimpleGraph.compl_adj, hna' b₁ hb₁P a₂ ha₂P, d8.symm]
    · obtain ⟨q1, q2, q3, -, q5, -⟩ := hL.Q₁_ne w hw
      have hn := not_adj_left_iff_eq d14 hw hN21
      simp [SimpleGraph.compl_adj, hn, q3.symm, q1, q2, q5]
    · obtain ⟨q1, q2, q3, -, -, q6⟩ := hL.Q₂_ne w hw
      have hn := not_adj_left_iff_eq d14 hw hN22
      simp [SimpleGraph.compl_adj, hn, q3.symm, q1, q2, q6]
  · rintro w ((hw | hw) | hw)
    · rcases hP1mem w hw with hw | hw
      · rw [hw]; simp [SimpleGraph.compl_adj, hna' a₁ ha₁P b₂ hb₂P, d3.symm]
      · rw [hw]; simp [SimpleGraph.compl_adj, hna' b₁ hb₁P b₂ hb₂P, d9.symm]
    · obtain ⟨q1, q2, -, q4, -, q6⟩ := hL.Q₁_ne w hw
      have hn := not_adj_right_iff_eq d14 hw hN21
      simp [SimpleGraph.compl_adj, hn, q4.symm, q1, q2, q6]
    · obtain ⟨q1, q2, -, q4, q5, -⟩ := hL.Q₂_ne w hw
      have hn := not_adj_right_iff_eq d14 hw hN22
      simp [SimpleGraph.compl_adj, hn, q4.symm, q1, q2, q5]

omit [Fintype V] [DecidableEq V] in
/-- The `G̅`-neighbourhoods of the first antipath ends `x₁, y₁` on the rest of a short-path knot. -/
private theorem knot_compl_neighbours_Q₁
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K) :
    (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj x₁ w ↔ w ∈ ({b₁, b₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj y₁ w ↔ w ∈ ({a₁, a₂} : Set V))) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcomp, hE11, -, hE21, -, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨⟨d1, -, d3, -, d5, -, -⟩, ⟨d8, -, d10, -, -, -⟩,
    ⟨d14, -, d16, -, -⟩, ⟨d19, -, -, -⟩, ⟨d23, -, -, -, -, -⟩⟩ :=
    ShortPathKnotLabels.pairwise_ne hL
  have hP1mem : ∀ w ∈ P₁, w = a₁ ∨ w = b₁ := by intro w hw; rw [hL.P₁_eq] at hw; simpa using hw
  have hP2mem : ∀ w ∈ P₂, w = a₂ ∨ w = b₂ := by intro w hw; rw [hL.P₂_eq] at hw; simpa using hw
  have ha₁P : a₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have hb₁P : b₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have ha₂P : a₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hb₂P : b₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  refine ⟨?_, ?_⟩
  · rintro w ((hw | hw) | hw)
    · rcases hP1mem w hw with hw | hw
      · rw [hw]
        have e : G.Adj x₁ a₁ := ((hE11 a₁ ha₁P x₁ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d1, d3]
      · rw [hw]
        have e : ¬ G.Adj x₁ b₁ := fun hh =>
          ((hE11 b₁ hb₁P x₁ (by simp)).mp hh.symm).elim (fun h => d1 h.1.symm) (fun h => d23 h.2)
        simp [SimpleGraph.compl_adj, e, d10.symm]
    · rcases hP2mem w hw with hw | hw
      · rw [hw]
        have e : G.Adj x₁ a₂ := ((hE21 a₂ ha₂P x₁ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d8.symm, d14]
      · rw [hw]
        have e : ¬ G.Adj x₁ b₂ := fun hh =>
          ((hE21 b₂ hb₂P x₁ (by simp)).mp hh.symm).elim (fun h => d14 h.1.symm) (fun h => d23 h.2)
        simp [SimpleGraph.compl_adj, e, d19.symm]
    · obtain ⟨-, q2, -, q4, -, -⟩ := hL.Q₂_ne w hw
      have e : G.Adj x₁ w := hcomp hL.x₁_mem hw
      simp [SimpleGraph.compl_adj, e, q2, q4]
  · rintro w ((hw | hw) | hw)
    · rcases hP1mem w hw with hw | hw
      · rw [hw]
        have e : ¬ G.Adj y₁ a₁ := fun hh =>
          ((hE11 a₁ ha₁P y₁ (by simp)).mp hh.symm).elim (fun h => d23 h.2.symm) (fun h => d1 h.1)
        simp [SimpleGraph.compl_adj, e, d5.symm]
      · rw [hw]
        have e : G.Adj y₁ b₁ := ((hE11 b₁ hb₁P y₁ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d1.symm, d8]
    · rcases hP2mem w hw with hw | hw
      · rw [hw]
        have e : ¬ G.Adj y₁ a₂ := fun hh =>
          ((hE21 a₂ ha₂P y₁ (by simp)).mp hh.symm).elim (fun h => d23 h.2.symm) (fun h => d14 h.1)
        simp [SimpleGraph.compl_adj, e, d16.symm]
      · rw [hw]
        have e : G.Adj y₁ b₂ := ((hE21 b₂ hb₂P y₁ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d3.symm, d14.symm]
    · obtain ⟨q1, -, q3, -, -, -⟩ := hL.Q₂_ne w hw
      have e : G.Adj y₁ w := hcomp hL.y₁_mem hw
      simp [SimpleGraph.compl_adj, e, q1, q3]

omit [Fintype V] [DecidableEq V] in
/-- The `G̅`-neighbourhoods of the second antipath ends `x₂, y₂` on the rest of a short-path
knot. -/
private theorem knot_compl_neighbours_Q₂
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K) :
    (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V),
        (Gᶜ.Adj x₂ w ↔ w ∈ ({b₁, a₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V),
        (Gᶜ.Adj y₂ w ↔ w ∈ ({a₁, b₂} : Set V))) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcomp, -, hE12, -, hE22, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨⟨d1, d2, -, -, -, -, d7⟩, ⟨-, d9, -, -, d12, -⟩,
    ⟨d14, -, -, d17, -⟩, ⟨-, -, -, d22⟩, ⟨-, -, -, -, -, d28⟩⟩ :=
    ShortPathKnotLabels.pairwise_ne hL
  have hP1mem : ∀ w ∈ P₁, w = a₁ ∨ w = b₁ := by intro w hw; rw [hL.P₁_eq] at hw; simpa using hw
  have hP2mem : ∀ w ∈ P₂, w = a₂ ∨ w = b₂ := by intro w hw; rw [hL.P₂_eq] at hw; simpa using hw
  have ha₁P : a₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have hb₁P : b₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have ha₂P : a₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hb₂P : b₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  refine ⟨?_, ?_⟩
  · rintro w ((hw | hw) | hw)
    · rcases hP1mem w hw with hw | hw
      · rw [hw]
        have e : G.Adj x₂ a₁ := ((hE12 a₁ ha₁P x₂ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d1, d2]
      · rw [hw]
        have e : ¬ G.Adj x₂ b₁ := fun hh =>
          ((hE12 b₁ hb₁P x₂ (by simp)).mp hh.symm).elim (fun h => d1 h.1.symm) (fun h => d28 h.2)
        simp [SimpleGraph.compl_adj, e, d12.symm]
    · rcases hP2mem w hw with hw | hw
      · rw [hw]
        have e : ¬ G.Adj x₂ a₂ := fun hh =>
          ((hE22 a₂ ha₂P x₂ (by simp)).mp hh.symm).elim (fun h => d28 h.2) (fun h => d14 h.1)
        simp [SimpleGraph.compl_adj, e, d17.symm]
      · rw [hw]
        have e : G.Adj x₂ b₂ := ((hE22 b₂ hb₂P x₂ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d9.symm, d14.symm]
    · obtain ⟨-, q2, q3, -, -, -⟩ := hL.Q₁_ne w hw
      have e : G.Adj x₂ w := (hcomp hw hL.x₂_mem).symm
      simp [SimpleGraph.compl_adj, e, q2, q3]
  · rintro w ((hw | hw) | hw)
    · rcases hP1mem w hw with hw | hw
      · rw [hw]
        have e : ¬ G.Adj y₂ a₁ := fun hh =>
          ((hE12 a₁ ha₁P y₂ (by simp)).mp hh.symm).elim (fun h => d28 h.2.symm) (fun h => d1 h.1)
        simp [SimpleGraph.compl_adj, e, d7.symm]
      · rw [hw]
        have e : G.Adj y₂ b₁ := ((hE12 b₁ hb₁P y₂ (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d1.symm, d9]
    · rcases hP2mem w hw with hw | hw
      · rw [hw]
        have e : G.Adj y₂ a₂ := ((hE22 a₂ ha₂P y₂ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)).symm
        simp [SimpleGraph.compl_adj, e, d2.symm, d14]
      · rw [hw]
        have e : ¬ G.Adj y₂ b₂ := fun hh =>
          ((hE22 b₂ hb₂P y₂ (by simp)).mp hh.symm).elim (fun h => d14 h.1.symm)
            (fun h => d28 h.2.symm)
        simp [SimpleGraph.compl_adj, e, d22.symm]
    · obtain ⟨q1, -, -, q4, -, -⟩ := hL.Q₁_ne w hw
      have e : G.Adj y₂ w := (hcomp hw hL.y₂_mem).symm
      simp [SimpleGraph.compl_adj, e, q1, q4]

omit [Fintype V] [DecidableEq V] in
/-- The `G̅`-neighbourhoods of the four antipath ends `x₁, y₁, x₂, y₂` on the rest of a short-path
knot. -/
private theorem knot_compl_neighbours_antipaths
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K) :
    (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj x₁ w ↔ w ∈ ({b₁, b₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj y₁ w ↔ w ∈ ({a₁, a₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V),
        (Gᶜ.Adj x₂ w ↔ w ∈ ({b₁, a₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V),
        (Gᶜ.Adj y₂ w ↔ w ∈ ({a₁, b₂} : Set V))) := by
  obtain ⟨hx₁, hy₁⟩ := knot_compl_neighbours_Q₁ hknot hP₁ hP₂ hQ₁ hQ₂ hL
  obtain ⟨hx₂, hy₂⟩ := knot_compl_neighbours_Q₂ hknot hP₁ hP₂ hQ₁ hQ₂ hL
  exact ⟨hx₁, hy₁, hx₂, hy₂⟩

omit [Fintype V] [DecidableEq V] in
/-- The `G̅`-neighbourhoods of the eight labelled vertices of a knot whose two paths have
length `1`, each read off the part of `K` that avoids the label's own path or antipath.

These are just the knot axioms, one vertex at a time; in the language of the degenerate
appearance carried by the knot they are the four triangles `N(c₁), …, N(c₄)`. -/
theorem knot_compl_neighbours
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL : ShortPathKnotLabels P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K) :
    ((∀ w ∈ ({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj b₁ w ↔ w ∈ ({a₂, b₂, x₁, x₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj a₁ w ↔ w ∈ ({a₂, b₂, y₁, y₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj a₂ w ↔ w ∈ ({a₁, b₁, y₁, x₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj b₂ w ↔ w ∈ ({a₁, b₁, x₁, y₂} : Set V)))) ∧
    ((∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj x₁ w ↔ w ∈ ({b₁, b₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gᶜ.Adj y₁ w ↔ w ∈ ({a₁, a₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V),
        (Gᶜ.Adj x₂ w ↔ w ∈ ({b₁, a₂} : Set V))) ∧
      (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V),
        (Gᶜ.Adj y₂ w ↔ w ∈ ({a₁, b₂} : Set V)))) :=
  ⟨knot_compl_neighbours_paths hknot hP₁ hP₂ hQ₁ hQ₂ hL,
    knot_compl_neighbours_antipaths hknot hP₁ hP₂ hQ₁ hQ₂ hL⟩

end Neighbourhoods

section Branches

/-- A branch is determined by its two ends, in either orientation. -/
theorem branch_edges_eq {m n : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3)
    {H : SimpleGraph (Fin n)} (hsub : IsSubdivision J H)
    {B C : List (Fin n)} {d₁ d₂ d₁' d₂' : Fin n}
    (hB : IsBranch H B) (hB2 : 2 ≤ B.length) (hBfrom : IsTrackFrom H B d₁ d₂)
    (hC : IsBranch H C) (hC2 : 2 ≤ C.length) (hCfrom : IsTrackFrom H C d₁' d₂')
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hmatch : (d₁' = d₁ ∧ d₂' = d₂) ∨ (d₁' = d₂ ∧ d₂' = d₁)) :
    trackEdges B = trackEdges C := by
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  exact trackEdges_eq_of_same_ends hι htrack hlen hrev hdisj hnew hcover
    hedges (three_le_degree_of_three_connected J hJ) hB hB2 hBfrom hC hC2
    hCfrom hd₁ hd₂ hmatch

/-- If `u` and `v` are adjacent branch-vertices of `H`, then `[u, v]` is a branch and a track from
`u` to `v`, and its only edge is `uv`. -/
theorem isBranch_and_trackEdges_pair {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hadj : H.Adj u v) (hu : u ∈ branchVertices H) (hv : v ∈ branchVertices H) :
    IsBranch H [u, v] ∧ IsTrackFrom H [u, v] u v ∧
      trackEdges ([u, v] : List (Fin n)) = ({s(u, v)} : Set (Sym2 (Fin n))) := by
  have hlist : IsTrackList H [u, v] := by
    refine ⟨by simp, by simp [hadj.ne], ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    simpa using hadj
  have hfrom : IsTrackFrom H [u, v] u v := ⟨hlist, by simp, by simp⟩
  have hint : ∀ w ∈ trackInterior ([u, v] : List (Fin n)), w ∉ branchVertices H := by
    intro w hw
    simp [trackInterior] at hw
  have hedges : trackEdges ([u, v] : List (Fin n)) = ({s(u, v)} : Set (Sym2 (Fin n))) := by
    ext e
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst hi0
      simp
    · intro he
      refine ⟨0, by simp, ?_⟩
      simpa using he
  exact ⟨isBranch_of_ends_branch hfrom hadj.ne hint hu hv, hfrom, hedges⟩

omit [Fintype V] [DecidableEq V] in
/-- The image under `φ` of a one-edge branch is a single vertex of `K`. -/
theorem image_singleton_edge {n : ℕ} {D : SimpleGraph V} {H : SimpleGraph (Fin n)} {K : Set V}
    (phi : H.lineGraph ≃g D.induce K) {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) :
    {x : V | ∃ (e' : Sym2 (Fin n)) (he' : e' ∈ H.edgeSet),
        e' ∈ ({e} : Set (Sym2 (Fin n))) ∧ x = (↑(phi ⟨e', he'⟩) : V)} =
      ({(↑(phi ⟨e, he⟩) : V)} : Set V) := by
  ext x
  constructor
  · rintro ⟨e', he', hmem, rfl⟩
    have : e' = e := hmem
    subst this
    rfl
  · intro hx
    exact ⟨e, he, rfl, hx⟩

end Branches

end PaperLib.PerfectGraph
