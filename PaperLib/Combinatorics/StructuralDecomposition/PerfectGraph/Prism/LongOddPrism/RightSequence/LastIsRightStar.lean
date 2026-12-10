/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.OptimalTrajectoryData
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightEndComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.StarEnds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# The trajectory ends in a right star

The last trajectory vertex has a diagonal pattern, so it is a right star. If `a₀` and `r` were not
adjacent, gluing the trajectory antipath to the path `last-a-b₀-a₀` of the complement would give an
odd hole in the complement.

## Main results

* `left_end_adj_and_last_rightStar`: `a₀` sees `r` and the trajectory ends in a right star

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem pathList_three {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hacne : a ≠ c)
    (hac : ¬ G.Adj a c) :
    IsPathList G [a, b, c] := by
  have habne : a ≠ b := hab.ne
  have hbcne : b ≠ c := hbc.ne
  refine ⟨by simp, by simp [habne, hbcne, hacne], ?_⟩
  have key : ∀ i j : ℕ, i < 3 → j < 3 →
      ∀ (hi : i < [a, b, c].length) (hj : j < [a, b, c].length),
      (G.Adj ([a, b, c][i]'hi) ([a, b, c][j]'hj) ↔
        (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi3 hj3
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true hab (by decide)
      | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hbc (by decide)
      | exact iff_of_true hbc.symm (by decide)
      | exact iff_of_false hac (by decide)
      | exact iff_of_false (fun h => hac h.symm) (by decide)
  exact fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj

omit [DecidableEq V] [Fintype V] in
/-- The last vertex of the trajectory is a right star when `b₀` is complete to the tail. -/
private theorem last_isRightStar_of_complete_tail [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hrne : d.r ≠ a₀) :
    IsRightStar G A C B d.last := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hS := hStair.stepConnected
  have hrLeft : IsLeftStar G A C B d.r := d.optimal.1.isLeftStar
  have hrb : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one d.optimal.1.isPathFrom d.R_length_one
  have hrout := leftStar_adj_rightEnd_outside hStair hrLeft hrne hrb
  have hrleft : LeftDiagonal G A C B R₀ b₀ d.r := by
    refine ⟨hrout, ?_⟩
    intro z hz
    rcases hz with hzA | rfl
    · exact hrLeft.complete z hzA
    · exact hrb
  have hrright : ¬ RightDiagonal G A C B a₀ R₀ d.r := by
    rintro ⟨-, hc⟩
    obtain ⟨b, hb⟩ := hS.nonempty.2
    exact hrLeft.anticomplete b (Or.inl hb) (hc b (Or.inl hb))
  have hwne : d.w ≠ [] := by
    intro he
    obtain ⟨k, hk⟩ := d.w_odd
    rw [he, List.length_nil] at hk
    omega
  have hlastMem : d.last ∈ d.w := by
    have hc' : d.w.getLast? = some d.last := by
      simpa [List.getLast?_cons_of_ne_nil hwne] using d.trajectory_antipath.2.2
    exact mem_of_getLast?_eq_some hc'
  have hlastOut : d.last ∉ staircaseVertices A C B R₀ :=
    bComplete_adj_left_not_mem_staircase hStair
      (d.w_B_complete d.last hlastMem) (d.a₀_complete_w d.last hlastMem).symm
  have hlastRightDiag : RightDiagonal G A C B a₀ R₀ d.last := by
    refine ⟨hlastOut, ?_⟩
    intro z hz
    rcases hz with hzB | rfl
    · exact d.w_B_complete d.last hlastMem z hzB
    · exact (d.a₀_complete_w d.last hlastMem).symm
  have hlastNotLeft : ¬ LeftDiagonal G A C B R₀ b₀ d.last := by
    rintro ⟨-, hc⟩
    obtain ⟨a, ha, hna⟩ := d.last_misses_A
    exact hna (hc a (Or.inl ha))
  have hInt : ∀ z ∈ interior (d.r :: d.w),
      LeftDiagonal G A C B R₀ b₀ z ∧ RightDiagonal G A C B a₀ R₀ z := by
    intro z hz
    obtain ⟨hzmem, hzr, hzl⟩ := (mem_interior_iff_of_pathFrom d.trajectory_antipath).mp hz
    have hzw : z ∈ d.w := by simpa [hzr] using hzmem
    have hzA := d.before_last_A_complete z hzw hzl
    have hzout := bComplete_adj_left_not_mem_staircase hStair
      (d.w_B_complete z hzw) (d.a₀_complete_w z hzw).symm
    refine ⟨⟨hzout, ?_⟩, ⟨hzout, ?_⟩⟩
    · intro y hy
      rcases hy with hyA | rfl
      · exact hzA y hyA
      · exact (hbW z hzw).symm
    · intro y hy
      rcases hy with hyB | rfl
      · exact d.w_B_complete z hzw y hyB
      · exact (d.a₀_complete_w z hzw).symm
  exact (stars_of_diagonal_antipath G hG hK4 heven h1br h2br
    A C B a₀ b₀ R₀ hK (d.r :: d.w) d.r d.last d.trajectory_antipath
    hInt ⟨hrleft, hrright⟩ ⟨hlastRightDiag, hlastNotLeft⟩).2

omit [DecidableEq V] [Fintype V] in
/-- If the trajectory ends in a right star and `b₀` is complete to the tail, then `a₀` sees `r`,
since otherwise `(r :: w) ++ [a, b₀, a₀]` forms an odd hole in the complement. -/
private theorem left_end_adj_of_last_rightStar [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hrne : d.r ≠ a₀) (hlastStar : IsRightStar G A C B d.last) :
    G.Adj a₀ d.r := by
  have := Fintype.ofFinite V
  classical
  by_contra hnra
  have hStair := hK.1.1
  have hS := hStair.stepConnected
  have hban₀ := hStair.isBanister
  have hrLeft : IsLeftStar G A C B d.r := d.optimal.1.isLeftStar
  have hrb : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one d.optimal.1.isPathFrom d.R_length_one
  obtain ⟨a, ha, hlastA⟩ := d.last_misses_A
  have ha₀a : G.Adj a₀ a := hban₀.isLeftStar.complete a ha
  have hb₀a_non : ¬ G.Adj b₀ a := hban₀.isRightStar.anticomplete a (Or.inl ha)
  have hb₀a_ne : b₀ ≠ a := fun heq => hban₀.isRightStar.notMem (heq ▸ Or.inl (Or.inl ha))
  have ha_b₀c : Gᶜ.Adj a b₀ :=
    (G.compl_adj a b₀).mpr ⟨hb₀a_ne.symm, fun h => hb₀a_non h.symm⟩
  have hRlen : 3 ≤ R₀.length := by
    have := hStair.three_le_length
    rw [pathLength.eq_1] at this
    omega
  have ha₀b₀_non : ¬ G.Adj a₀ b₀ := by
    have hn := path_ends_not_adj hban₀.isPathFrom.1 hRlen
    have h0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hban₀.isPathFrom.2.1 (by omega)
    have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
      getElem_last_of_getLast? hban₀.isPathFrom.2.2 (by omega)
    simpa [h0, hl] using hn
  have ha₀b₀_ne : a₀ ≠ b₀ := isPathFrom_ends_ne hban₀.isPathFrom (by
    have := hStair.three_le_length; omega)
  have hb₀_a₀c : Gᶜ.Adj b₀ a₀ :=
    (G.compl_adj b₀ a₀).mpr ⟨ha₀b₀_ne.symm, fun h => ha₀b₀_non h.symm⟩
  have ha_a₀c_non : ¬ Gᶜ.Adj a a₀ := fun hc => ((G.compl_adj a a₀).mp hc).2 ha₀a.symm
  have hsmall : IsPathFrom Gᶜ [a, b₀, a₀] a a₀ :=
    ⟨pathList_three ha_b₀c hb₀_a₀c ha₀a.ne' ha_a₀c_non, rfl, rfl⟩
  have hdisj : ∀ z ∈ d.r :: d.w, z ∉ [a, b₀, a₀] := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact ⟨fun heq => hrLeft.notMem (heq ▸ Or.inl (Or.inl ha)), hrb.ne, hrne⟩
    · refine ⟨?_, fun heq => G.irrefl (heq ▸ hbW z hzw),
        fun heq => G.irrefl (heq ▸ d.a₀_complete_w z hzw)⟩
      intro heq
      exact bComplete_not_mem_strip hS (d.w_B_complete z hzw) (heq ▸ Or.inl (Or.inl ha))
  have hcross : ∀ z ∈ d.r :: d.w, ∀ y ∈ [a, b₀, a₀],
      (Gᶜ.Adj z y ↔ (z = d.last ∧ y = a) ∨ (z = d.r ∧ y = a₀)) := by
    intro z hz y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | hy | hy
    · subst y
      by_cases hzl : z = d.last
      · subst z
        exact iff_of_true ((G.compl_adj d.last a).mpr
          ⟨fun heq => hlastStar.notMem (heq ▸ Or.inl (Or.inl ha)), hlastA⟩) (Or.inl ⟨rfl, rfl⟩)
      · refine iff_of_false ?_ (by rintro (⟨h, -⟩ | ⟨-, haa⟩); exacts [hzl h, ha₀a.ne' haa])
        intro hc
        rcases List.mem_cons.mp hz with rfl | hzw
        · exact ((G.compl_adj d.r a).mp hc).2 (hrLeft.complete a ha)
        · exact ((G.compl_adj z a).mp hc).2 (d.before_last_A_complete z hzw hzl a ha)
    · subst y
      refine iff_of_false ?_ (by rintro (⟨-, h⟩ | ⟨-, h⟩); exacts [hb₀a_ne h, ha₀b₀_ne h.symm])
      intro hc
      rcases List.mem_cons.mp hz with rfl | hzw
      · exact ((G.compl_adj d.r b₀).mp hc).2 hrb
      · exact ((G.compl_adj z b₀).mp hc).2 (hbW z hzw).symm
    · subst y
      by_cases hzr : z = d.r
      · subst z
        exact iff_of_true ((G.compl_adj d.r a₀).mpr ⟨hrne, fun h => hnra h.symm⟩)
          (Or.inr ⟨rfl, rfl⟩)
      · refine iff_of_false ?_ (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [ha₀a.ne h, hzr h])
        intro hc
        have hzw : z ∈ d.w := by simpa [hzr] using hz
        exact ((G.compl_adj z a₀).mp hc).2 (d.a₀_complete_w z hzw).symm
  have hh : IsHoleList Gᶜ ((d.r :: d.w) ++ [a, b₀, a₀]) :=
    glue_hole d.trajectory_antipath hsmall hdisj hcross (by simp)
  obtain ⟨kw, hkw⟩ := d.w_odd
  obtain ⟨ke, hke⟩ := hG.compl.even_of_isHoleList hh
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hke
  omega

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. If `b₀` is complete to the tail, then `a₀` is adjacent to `r` and the last
trajectory vertex is a right star. -/
theorem left_end_adj_and_last_rightStar [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    {i : ℕ} (hi : i < x.length)
    (hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w}) :
    G.Adj a₀ d.r ∧ IsRightStar G A C B d.last := by
  have hrne : d.r ≠ a₀ := by
    intro hre
    obtain ⟨-, -, j', _, hj'eq, hj'non, -⟩ := d.birth_r
    have hj'j : j' = d.birthIndex := (List.Nodup.getElem_inj_iff hx.1.1).mp hj'eq
    subst j'
    exact hj'non (by simpa [hre] using (hprev d.birthIndex d.birth_before_bad).symm)
  have hlastStar : IsRightStar G A C B d.last :=
    last_isRightStar_of_complete_tail hG hK4 heven h1br h2br hK d hbW hrne
  exact ⟨left_end_adj_of_last_rightStar hG hK d hbW hrne hlastStar, hlastStar⟩

end PaperLib.PerfectGraph
