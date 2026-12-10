/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Facts about a diagonal antipath

This file collects the list facts about an antipath whose vertices are left-diagonal or
right-diagonal. It also shows that when both banister ends are complete to the antipath and each
antipath vertex sees the banister interior, the absence of a 1-breaker makes the two antipath ends
stars.

## Main results

* `stars_of_complete_ends_and_interior_neighbours`: the ends are stars

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- The two specially classified ends of the antipath are distinct. -/
theorem endpoint_ne
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {q₁ qk : V}
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk) :
    q₁ ≠ qk := by
  intro he
  exact hqk.2 (he ▸ hq₁.1)

/-- Every antipath vertex other than its last one inherits left-diagonality. -/
theorem leftDiagonal_of_mem_ne_last
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ q : List V} {q₁ qk w : V}
    (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ z ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ z ∧
        RightDiagonal G A C B a₀ R₀ z)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁)
    (hwq : w ∈ q) (hwk : w ≠ qk) :
    LeftDiagonal G A C B R₀ b₀ w := by
  classical
  by_cases hw₁ : w = q₁
  · simpa [hw₁] using hq₁
  · exact (hqint w ((mem_interior_iff_of_pathFrom hq).2
      ⟨hwq, hw₁, hwk⟩)).1

/-- Every antipath vertex other than its first one inherits right-diagonality. -/
theorem rightDiagonal_of_mem_ne_first
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ q : List V} {q₁ qk w : V}
    (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ z ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ z ∧
        RightDiagonal G A C B a₀ R₀ z)
    (hqk : RightDiagonal G A C B a₀ R₀ qk)
    (hwq : w ∈ q) (hw₁ : w ≠ q₁) :
    RightDiagonal G A C B a₀ R₀ w := by
  classical
  by_cases hwk : w = qk
  · simpa [hwk] using hqk
  · exact (hqint w ((mem_interior_iff_of_pathFrom hq).2
      ⟨hwq, hw₁, hwk⟩)).2

/-- Every vertex of an antipath with the diagonal pattern lies outside the staircase. -/
theorem not_mem_staircase_of_mem_diagonal_antipath
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ q : List V} {q₁ qk w : V}
    (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ z ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ z ∧
        RightDiagonal G A C B a₀ R₀ z)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk)
    (hwq : w ∈ q) : w ∉ staircaseVertices A C B R₀ := by
  classical
  by_cases hw₁ : w = q₁
  · simpa [hw₁] using hq₁.1
  by_cases hwk : w = qk
  · simpa [hwk] using hqk.1
  exact (hqint w ((mem_interior_iff_of_pathFrom hq).2
    ⟨hwq, hw₁, hwk⟩)).1.1

/-- A vertex outside a banister and adjacent to both its ends has an interior
neighbour when the banister has odd length.  Otherwise it closes the banister
to an odd hole. -/
theorem exists_interior_neighbour
    {G : SimpleGraph V} (hG : IsBerge G) {A C B : Set V} {a₀ b₀ z : V} {R₀ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR3 : 3 ≤ pathLength R₀) (hodd : Odd (pathLength R₀))
    (hzout : z ∉ R₀) (hza : G.Adj z a₀) (hzb : G.Adj z b₀) :
    ∃ w ∈ interior R₀, G.Adj z w := by
  by_contra hno
  push Not at hno
  have hR4 : 4 ≤ R₀.length := by
    rw [pathLength.eq_1] at hR3
    omega
  have heven := even_of_path_closed_by_vertex
    hG hban.isPathFrom hR4 hzout hza hzb hno
  obtain ⟨ko, hko⟩ := hodd
  obtain ⟨ke, hke⟩ := heven
  rw [pathLength.eq_1] at hko
  omega

/-- The final logical step in the one-sided 1-breaker argument: if every
possible clause of a 1-breaker has been verified and the only possible
left-star in `Q` is `q₁`, then `q₁` must be a left-star. -/
private theorem designated_leftStar_of_no_oneBreaker
    (G : SimpleGraph V)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B F Q : Set V) (q₁ : V)
    (hS : StepConnected G A C B)
    (hF : (∀ z ∈ F, z ∉ A ∪ B ∪ C) ∧ ConnectedSet G F ∧
      G.IsAntiCompleteBetween F (A ∪ B ∪ C) ∧
      (∃ u, IsLeftStar G A C B u ∧ ∃ f ∈ F, G.Adj u f) ∧
      (∃ w, IsRightStar G A C B w ∧ ∃ f ∈ F, G.Adj w f))
    (hQ : (∀ z ∈ Q, z ∉ (A ∪ B ∪ C) ∪ F) ∧ AnticonnectedSet G Q)
    (hmiss : (∃ a ∈ A, ∃ z ∈ Q, ¬ G.Adj a z) ∧
      (∃ b ∈ B, ∃ z ∈ Q, ¬ G.Adj b z))
    (hnbr : ∀ z ∈ Q,
      (∃ f ∈ F, G.Adj z f) ∧ (∃ w ∈ A ∪ B ∪ C, G.Adj z w))
    (hcomplete : ∃ u, IsLeftStar G A C B u ∧
      (∃ f ∈ F, G.Adj u f) ∧ VertexComplete G u Q)
    (honly : ∀ z ∈ Q, IsLeftStar G A C B z → z = q₁) :
    IsLeftStar G A C B q₁ := by
  by_contra hnot
  apply hbreaker
  exact ⟨A, C, B, F, Q, hS, hF, hQ, hmiss, hnbr, hcomplete,
    fun z hz hs => hnot ((honly z hz hs).symm ▸ hs)⟩

/-- The interior of a banister of length at least three is connected, avoids and is anticomplete
to the strip, and contains neighbours of both banister ends. -/
private theorem banister_interior_data {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀) (hR3 : 3 ≤ pathLength R₀) :
    let F : Set V := {z : V | z ∈ interior R₀}
    (∀ z ∈ F, z ∉ A ∪ B ∪ C) ∧ ConnectedSet G F ∧ G.IsAntiCompleteBetween F (A ∪ B ∪ C) ∧
      (∃ fL ∈ F, G.Adj a₀ fL) ∧ (∃ fR ∈ F, G.Adj b₀ fR) := by
  have hR4 : 4 ≤ R₀.length := by rw [pathLength.eq_1] at hR3; omega
  refine ⟨fun z hz => hban.notMem z (interior_subset hz),
    connectedSet_setOf_mem_of_isPathList (isPathFrom_interior hban.isPathFrom.isPathList
      (by omega)).isPathList,
    hban.interior_anticomplete, ?_, ?_⟩
  · refine ⟨R₀[1]'(by omega),
      getElem_mem_interior hban.isPathFrom.isPathList (k := 1) (by omega) (by omega) (by omega), ?_⟩
    have h := path_adj_succ hban.isPathFrom.isPathList (i := 0) (by omega)
    have h0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hban.isPathFrom.head?_eq (by omega)
    rwa [h0] at h
  · refine ⟨R₀[R₀.length - 2]'(by omega),
      getElem_mem_interior hban.isPathFrom.isPathList (k := R₀.length - 2)
        (by omega) (by omega) (by omega), ?_⟩
    have h := path_adj_succ hban.isPathFrom.isPathList (i := R₀.length - 2) (by omega)
    have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
      getElem_last_of_getLast? hban.isPathFrom.getLast?_eq (by omega)
    have he : R₀[R₀.length - 2 + 1]'(by omega) = b₀ := by
      calc R₀[R₀.length - 2 + 1]'(by omega) = R₀[R₀.length - 1]'(by omega) := by congr 1; omega
        _ = b₀ := hl
    exact he ▸ h.symm

/-- Suppose `G` has no 1-breaker and the staircase is strongly maximal. Let the staircase be
strongly maximal, and let `q₁-⋯-q_k` be an antipath whose interior vertices are left-diagonal and
right-diagonal, with `q₁` left-diagonal and not right-diagonal and `q_k` right-diagonal and not
left-diagonal. If `a₀` and `b₀` are complete to the antipath, every antipath vertex has a neighbour
in the interior of the banister, `q₁` misses some vertex of `B`, and `q_k` misses some vertex of
`A`, then `q₁` is a left star and `q_k` is a right star. -/
theorem stars_of_complete_ends_and_interior_neighbours [Finite V]
    (G : SimpleGraph V)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (ha₀Q : VertexComplete G a₀ {z : V | z ∈ q})
    (hb₀Q : VertexComplete G b₀ {z : V | z ∈ q})
    (hqF : ∀ z ∈ q, ∃ f ∈ interior R₀, G.Adj z f)
    (hmissB : ∃ b ∈ B, ¬ G.Adj q₁ b)
    (hmissA : ∃ a ∈ A, ¬ G.Adj qk a) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  have := Fintype.ofFinite V
  classical
  let F : Set V := {z : V | z ∈ interior R₀}
  let Q : Set V := {z : V | z ∈ q}
  have hstair := hK.1.1
  have hS := hstair.stepConnected
  have hban := hstair.isBanister
  obtain ⟨hFout, hFconn, hFant, ⟨fL, hfLF, ha₀fL⟩, ⟨fR, hfRF, hb₀fR⟩⟩ :=
    banister_interior_data hban hstair.three_le_length
  have hQanti : AnticonnectedSet G Q := anticonnectedSet_setOf_mem_of_isAntipathList hq.isPathList
  have hQout : ∀ z ∈ Q, z ∉ (A ∪ B ∪ C) ∪ F := fun z hz hmem =>
    let hzout := not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hz
    hmem.elim (fun hzS => hzout (Or.inr hzS)) (fun hzF => hzout (Or.inl (interior_subset hzF)))
  have hQstripNbr : ∀ z ∈ Q, ∃ w ∈ A ∪ B ∪ C, G.Adj z w := by
    intro z hz
    by_cases hz₁ : z = q₁
    · obtain ⟨a, haA⟩ := hS.nonempty.1
      exact ⟨a, Or.inl (Or.inl haA), hz₁ ▸ hq₁.1.2 a (Or.inl haA)⟩
    · obtain ⟨b, hbB⟩ := hS.nonempty.2
      exact ⟨b, Or.inl (Or.inr hbB),
        (rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 b (Or.inl hbB)⟩
  have honlyLeft : ∀ z ∈ Q, IsLeftStar G A C B z → z = q₁ := fun z hz hstar => by
    by_contra hne
    obtain ⟨b, hbB⟩ := hS.nonempty.2
    exact hstar.anticomplete b (Or.inl hbB)
      ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hne).2 b (Or.inl hbB))
  have honlyRight : ∀ z ∈ Q, IsRightStar G A C B z → z = qk := fun z hz hstar => by
    by_contra hne
    obtain ⟨a, haA⟩ := hS.nonempty.1
    exact hstar.anticomplete a (Or.inl haA)
      ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hz hne).2 a (Or.inl haA))
  obtain ⟨a, haA, hqa⟩ := hmissA
  obtain ⟨b, hbB, hqb⟩ := hmissB
  have hleft : IsLeftStar G A C B q₁ := designated_leftStar_of_no_oneBreaker G hbreaker A C B F Q
    q₁ hS ⟨hFout, hFconn, hFant, ⟨a₀, hban.isLeftStar, fL, hfLF, ha₀fL⟩,
      ⟨b₀, hban.isRightStar, fR, hfRF, hb₀fR⟩⟩
    ⟨hQout, hQanti⟩
    ⟨⟨a, haA, qk, mem_of_getLast?_eq_some hq.getLast?_eq, fun h => hqa h.symm⟩,
      ⟨b, hbB, q₁, mem_of_head?_eq_some hq.head?_eq, fun h => hqb h.symm⟩⟩
    (fun z hz => ⟨hqF z hz, hQstripNbr z hz⟩)
    ⟨a₀, hban.isLeftStar, ⟨fL, hfLF, ha₀fL⟩, ha₀Q⟩ honlyLeft
  have hright : IsRightStar G A C B qk := isRightStar_swap.mpr <|
    designated_leftStar_of_no_oneBreaker G hbreaker B C A F Q qk
      (stronglyMaximalStaircase_swap.mp hK).1.1.stepConnected
      ⟨fun z hz h => hFout z hz (by simpa [Set.union_comm A B] using h), hFconn,
        fun _ hu _ hv => hFant hu (by simpa [Set.union_comm A B] using hv),
        ⟨b₀, isRightStar_swap.mp hban.isRightStar, fR, hfRF, hb₀fR⟩,
        ⟨a₀, isLeftStar_swap.mp hban.isLeftStar, fL, hfLF, ha₀fL⟩⟩
      ⟨fun z hz h => hQout z hz (by simpa [Set.union_comm A B] using h), hQanti⟩
      ⟨⟨b, hbB, q₁, mem_of_head?_eq_some hq.head?_eq, fun h => hqb h.symm⟩,
        ⟨a, haA, qk, mem_of_getLast?_eq_some hq.getLast?_eq, fun h => hqa h.symm⟩⟩
      (fun z hz => ⟨hqF z hz, let ⟨w, hw, hzw⟩ := hQstripNbr z hz;
        ⟨w, by simpa [Set.union_comm A B] using hw, hzw⟩⟩)
      ⟨b₀, isRightStar_swap.mp hban.isRightStar, ⟨fR, hfRF, hb₀fR⟩, hb₀Q⟩
      (fun z hz hs => honlyRight z hz (isRightStar_swap.mpr hs))
  exact ⟨hleft, hright⟩

end PaperLib.PerfectGraph
