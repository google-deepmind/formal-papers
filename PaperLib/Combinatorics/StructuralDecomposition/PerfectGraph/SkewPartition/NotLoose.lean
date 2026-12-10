/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.LeapPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Skew partitions that are not loose

This file gives facts about anticomponents of the side `B` of a skew partition `(A, B)`, and one
length bound. If the skew partition is not loose and `G` is in `F₆`, then an odd path with ends in
`B` and interior in `A` has length less than five. Otherwise the Roussel-Rubio lemma gives a leap,
and the leap gives a long prism. The same holds for odd antipaths with ends in `A` and interior in
`B`.

## Main results

* `no_long_odd_path`: short odd paths
* `no_long_odd_antipath`: short odd antipaths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-! ## Anticomponents of the `B` side -/

/-- The empty set is anticonnected, so a skew partition has both sides nonempty. -/
theorem nonempty_of_not_anticonnected {G : SimpleGraph V} {B : Set V}
    (h : ¬ AnticonnectedSet G B) : B.Nonempty := by
  rcases Set.eq_empty_or_nonempty B with rfl | hne
  · exact absurd (fun p _ => absurd p.2 (Set.notMem_empty _)) h
  · exact hne

/-- Two vertices of `B` that are nonadjacent in `G` lie in the same anticomponent of `B`. -/
theorem same_anticomponent [Finite V] {G : SimpleGraph V} {B B₁ B₂ : Set V}
    (h₁ : IsAnticomponent G B B₁) (h₂ : IsAnticomponent G B B₂)
    {u v : V} (hu : u ∈ B₁) (hv : v ∈ B₂) (hne : u ≠ v) (hadj : ¬ G.Adj u v) :
    B₁ = B₂ := by
  have := Fintype.ofFinite V
  by_contra hB
  exact (anticomplete_of_isComponent Gᶜ h₁ h₂ hB) hu hv ⟨hne, hadj⟩

/-- A vertex of `B` outside an anticomponent `B₂` of `B` is `B₂`-complete. -/
theorem vertexComplete_of_notMem_anticomponent [Finite V] {G : SimpleGraph V} {B B₂ : Set V}
    (h₂ : IsAnticomponent G B B₂) {u : V} (hu : u ∈ B) (hnu : u ∉ B₂) :
    VertexComplete G u B₂ := by
  have := Fintype.ofFinite V
  obtain ⟨B₁, h₁, hu₁⟩ := exists_isComponent_mem Gᶜ B hu
  have hne : B₁ ≠ B₂ := fun h => hnu (h ▸ hu₁)
  intro y hy
  have := (anticomplete_of_isComponent Gᶜ h₁ h₂ hne) hu₁ hy
  by_contra hg
  exact this ⟨fun he => hnu (he ▸ hy), hg⟩

/-- The `B` side of a skew partition has an anticomponent missing any two of its vertices that
are nonadjacent in `G`. -/
theorem exists_far_anticomponent [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hAB : IsSkewPartition G A B) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    (hne : u ≠ v) (hadj : ¬ G.Adj u v) :
    ∃ B₂ : Set V, IsAnticomponent G B B₂ ∧ u ∉ B₂ ∧ v ∉ B₂ := by
  classical
  obtain ⟨_, _, _, hBnanti⟩ := hAB
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_two_isComponent Gᶜ hBnanti
  obtain ⟨B₁, h₁, hu₁⟩ := exists_isComponent_mem Gᶜ B hu
  obtain ⟨B₁', h₁', hv₁⟩ := exists_isComponent_mem Gᶜ B hv
  have hsame : B₁ = B₁' := same_anticomponent h₁ h₁' hu₁ hv₁ hne hadj
  subst hsame
  by_cases hPB : P = B₁
  · refine ⟨Q, hQ, ?_, ?_⟩
    · exact fun h => (disjoint_of_isComponent Gᶜ h₁ hQ
        (fun he => hPQ (hPB.trans he))).le_bot ⟨hu₁, h⟩
    · exact fun h => (disjoint_of_isComponent Gᶜ h₁ hQ
        (fun he => hPQ (hPB.trans he))).le_bot ⟨hv₁, h⟩
  · refine ⟨P, hP, ?_, ?_⟩
    · exact fun h => (disjoint_of_isComponent Gᶜ h₁ hP
        (fun he => hPB he.symm)).le_bot ⟨hu₁, h⟩
    · exact fun h => (disjoint_of_isComponent Gᶜ h₁ hP
        (fun he => hPB he.symm)).le_bot ⟨hv₁, h⟩

/-! ## No such path has length at least five -/

/-- Let `G` be in `F₆` with a skew partition `(A, B)` that is not loose. If `P` is an odd path
between nonadjacent `u, v ∈ B` with interior in `A`, then `P` has length less than five. -/
theorem no_long_odd_path [Finite V] {G : SimpleGraph V} (hG : InF6 G) {A B : Set V}
    (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    {P : List V} {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huv : ¬ G.Adj u v)
    (hP : IsPathFrom G P u v) (hint : ∀ x ∈ interior P, x ∈ A)
    (hodd : Odd (pathLength P)) : pathLength P < 5 := by
  classical
  have := Fintype.ofFinite V
  by_contra hge
  push Not at hge
  have hberge : IsBerge G := hG.isBerge
  have hne : u ≠ v := by
    rintro rfl
    obtain ⟨t, ht⟩ := hodd
    have hlen : P.length = 1 := by
      by_contra hc
      have h2 : 2 ≤ P.length := by
        have := path_length_pos hP.isPathList
        omega
      exact path_ne_of_ne_index hP.isPathList (by omega) (by omega) (by omega)
        ((getElem_zero_of_head? hP.head?_eq (by omega)).trans
          (getElem_last_of_getLast? hP.getLast?_eq (by omega)).symm)
    have : pathLength P = 0 := by simp only [pathLength, hlen]
    omega
  obtain ⟨B₂, hB₂, hnu, hnv⟩ := exists_far_anticomponent hAB hu hv hne huv
  have hcu : VertexComplete G u B₂ := vertexComplete_of_notMem_anticomponent hB₂ hu hnu
  have hcv : VertexComplete G v B₂ := vertexComplete_of_notMem_anticomponent hB₂ hv hnv
  have hB₂anti : AnticonnectedSet G B₂ := hB₂.2.1
  have hAB' : ∀ x ∈ A, x ∉ B := by
    intro x hx hxB
    exact (Set.disjoint_left.mp hAB.2.1) hx hxB
  -- no vertex of `P` lies in `B₂`
  have hPB₂ : ∀ w ∈ P, w ∉ B₂ := by
    intro w hw hwB₂
    by_cases hint' : w ∈ interior P
    · exact hAB' w (hint w hint') (hB₂.1 hwB₂)
    · have hnot := (mem_interior_iff_of_pathFrom hP).not.mp hint'
      push Not at hnot
      by_cases hwu : w = u
      · exact hnu (hwu ▸ hwB₂)
      · exact hnv ((hnot hw hwu) ▸ hwB₂)
  -- no internal vertex of `P` is `B₂`-complete, since `(A,B)` is not loose
  have hnotcomp : ∀ w ∈ interior P, ¬ VertexComplete G w B₂ := by
    intro w hw hcw
    exact hnl ⟨hAB, Or.inr ⟨w, hint w hw, B₂, hB₂, hcw⟩⟩
  rcases completeEdge_or_leap_or_short_antipath G hberge B₂ hB₂anti P u v hP hPB₂
      hodd hcu hcv with hedge | ⟨-, a, ha, b, hb, hleap⟩ | ⟨h3, -⟩
  · -- an `B₂`-complete edge of `P` would join two `B₂`-complete vertices of `P`,
    -- and the only ones are the two (nonadjacent) ends
    obtain ⟨x, hx, y, hy, hxy, hcx, hcy⟩ := hedge
    have honly : ∀ w ∈ P, VertexComplete G w B₂ → w = u ∨ w = v := by
      intro w hw hcw
      by_contra hc
      push Not at hc
      exact hnotcomp w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hc.1, hc.2⟩) hcw
    rcases honly x hx hcx with rfl | rfl <;> rcases honly y hy hcy with rfl | rfl
    · exact G.irrefl hxy
    · exact huv hxy
    · exact huv hxy.symm
    · exact G.irrefl hxy
  · exact hG.inF5.not_isLongPrism (longPrism_of_leap hleap (by omega))
  · omega

/-! ## No odd antipath with ends in `A` and interior in `B` has length at least five -/

/-- A loose skew partition of `Ḡ`, sides swapped, is a loose skew partition of `G`.
(The two bullets of *loose* swap, exactly as the two clauses of *balanced* do.) -/
theorem isLooseSkewPartition_of_compl {G : SimpleGraph V} {A B : Set V}
    (h : IsLooseSkewPartition Gᶜ B A) : IsLooseSkewPartition G A B := by
  obtain ⟨hskew, hcase⟩ := h
  have hAB : IsSkewPartition G A B := isSkewPartition_compl.mp hskew
  have hdisj : ∀ x ∈ A, x ∉ B := fun x hx hxB => (Set.disjoint_left.mp hAB.2.1) hx hxB
  refine ⟨hAB, ?_⟩
  rcases hcase with ⟨a, ha, B', hB', hanti⟩ | ⟨b, hb, A', hA', hcomp⟩
  · -- `a ∈ A` has no `Ḡ`-neighbour in the `Ḡ`-component `B'` of `B`, i.e. `a` is
    -- `B'`-complete in `G` and `B'` is an anticomponent of `B`
    refine Or.inr ⟨a, ha, B', hB', ?_⟩
    intro y hy
    have hne : a ≠ y := fun he => hdisj a ha (he ▸ hB'.1 hy)
    by_contra hg
    exact hanti y hy ⟨hne, hg⟩
  · -- dually
    refine Or.inl ⟨b, hb, A', by rwa [IsAnticomponent, compl_compl] at hA', ?_⟩
    intro y hy
    have hA'sub : A' ⊆ A := by
      have : IsComponent G A A' := by rwa [IsAnticomponent, compl_compl] at hA'
      exact this.1
    exact (hcomp y hy).2

/-- Let `G` be in `F₆` with a skew partition `(A, B)` that is not loose. If `Q` is an odd antipath
between adjacent `u, v ∈ A` with interior in `B`, then `Q` has length less than five. -/
theorem no_long_odd_antipath [Finite V] {G : SimpleGraph V} (hG : InF6 G) {A B : Set V}
    (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    {Q : List V} {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : G.Adj u v)
    (hQ : IsAntipathFrom G Q u v) (hint : ∀ x ∈ interior Q, x ∈ B)
    (hodd : Odd (pathLength Q)) : pathLength Q < 5 :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  no_long_odd_path (inF6_compl.mpr hG)
    (isSkewPartition_compl.mpr hAB)
    (fun h => hnl (isLooseSkewPartition_of_compl h))
    hu hv (fun h => h.2 huv) hQ hint hodd

end PaperLib.PerfectGraph
