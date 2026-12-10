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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# No interior vertex of the banister is complete to the trajectory

For a rung `a-P-b`, adding the two old banister ends gives the odd path `a₀-a-P-b-b₀`. Its ends are
complete to the trajectory, while no rung vertex is, since the trajectory contains a left star and a
right star. A consequence of the Roussel–Rubio lemma then rules out a vertex in the interior of the
old banister that is complete to the trajectory.

## Main results

* `no_trajectory_complete_interior`: no interior vertex of `R₀` is complete to the trajectory

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
private theorem extended_rung_path [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ a b : V} {p : List V}
    (hLS : IsLeftStar G A C B a₀)
    (hRS : IsRightStar G A C B b₀)
    (ha₀b₀_ne : a₀ ≠ b₀) (ha₀b₀_non : ¬ G.Adj a₀ b₀)
    (hr : IsRungOfStrip G A C B a p b) :
    IsPathFrom G (a₀ :: (p ++ [b₀])) a₀ b₀ := by
  classical
  have := Fintype.ofFinite V
  have ha₀p : a₀ ∉ p := by
    intro ha₀mem
    exact hLS.notMem (rung_mem_strip hr a₀ ha₀mem)
  have hleftEdges : ∀ y ∈ p, (G.Adj a₀ y ↔ y = a) := by
    intro y hy
    have hyS := rung_mem_strip hr y hy
    constructor
    · intro hadj
      rcases hyS with (hyA | hyB) | hyC
      · exact hr.eq_left y hy hyA
      · exact absurd hadj (hLS.anticomplete y (Or.inl hyB))
      · exact absurd hadj (hLS.anticomplete y (Or.inr hyC))
    · intro hya
      subst y
      exact hLS.complete a hr.left_mem
  have hfirst : IsPathFrom G (a₀ :: p) a₀ b :=
    isPathFrom_cons_of_adj_iff_head hr.isPathFrom ha₀p hleftEdges
  have hb₀p : b₀ ∉ p := by
    intro hb₀mem
    exact hRS.notMem (rung_mem_strip hr b₀ hb₀mem)
  have hdisj : ∀ y ∈ a₀ :: p, y ∉ [b₀] := by
    intro y hy
    simp only [List.mem_singleton]
    intro hyb₀
    rcases List.mem_cons.mp hy with hya₀ | hyp
    · exact ha₀b₀_ne (hya₀.symm.trans hyb₀)
    · exact hb₀p (hyb₀ ▸ hyp)
  have hright : ∀ y ∈ a₀ :: p, ∀ z ∈ [b₀],
      (G.Adj y z ↔ (y = b ∧ z = b₀)) := by
    intro y hy z hz
    simp only [List.mem_singleton] at hz
    subst z
    constructor
    · intro hadj
      rcases List.mem_cons.mp hy with hya₀ | hyp
      · subst y
        exact absurd hadj ha₀b₀_non
      · have hyS := rung_mem_strip hr y hyp
        refine ⟨?_, rfl⟩
        rcases hyS with (hyA | hyB) | hyC
        · exact absurd hadj.symm (hRS.anticomplete y (Or.inl hyA))
        · exact hr.eq_right y hyp hyB
        · exact absurd hadj.symm (hRS.anticomplete y (Or.inr hyC))
    · rintro ⟨hyb, hzb₀⟩
      simpa [hyb] using (hRS.complete b hr.right_mem).symm
  have hlast : IsPathFrom G ((a₀ :: p) ++ [b₀]) a₀ b₀ :=
    glue_path hfirst
      ⟨isPathList_singleton G b₀, by simp, by simp⟩ hdisj hright
  simpa using hlast

omit [DecidableEq V] [Fintype V] in
/-- For a rung `a₁-P-b₁`, the extended path `a₀ :: (P ++ [b₀])` misses the trajectory `T` and has
no `T`-complete edge. -/
private theorem extended_rung_misses_and_no_complete_edge
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ : V} {R₀ x P : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (ha₀b₀_non : ¬ G.Adj a₀ b₀)
    (hlast : IsRightStar G A C B d.last)
    (hlastMem : d.last ∈ d.w)
    (ha₀T : VertexComplete G a₀ {z : V | z ∈ d.r :: d.w})
    (hb₀T : VertexComplete G b₀ {z : V | z ∈ d.r :: d.w})
    (hP : IsRungOfStrip G A C B a₁ P b₁) :
    let T : Set V := {z : V | z ∈ d.r :: d.w}
    (∀ z ∈ a₀ :: (P ++ [b₀]), z ∉ T) ∧
      ¬ ∃ u ∈ a₀ :: (P ++ [b₀]), ∃ v ∈ a₀ :: (P ++ [b₀]), EdgeComplete G T u v := by
  intro T
  have hStair := hK.1.1
  have hS : StepConnected G A C B := hStair.stepConnected
  have hrLeft : IsLeftStar G A C B d.r := d.optimal.1.isLeftStar
  have hTout : ∀ z ∈ T, z ∉ A ∪ B ∪ C := by
    intro z hz
    simp only [T, Set.mem_ofPred_eq] at hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact hrLeft.notMem
    · exact bComplete_not_mem_strip hS (d.w_B_complete z hzw)
  have hEPT : ∀ z ∈ a₀ :: (P ++ [b₀]), z ∉ T := by
    intro z hzP hzT
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzP
    rcases hzP with rfl | hzP | rfl
    · exact G.irrefl (ha₀T z hzT)
    · exact hTout z hzT (rung_mem_strip hP z hzP)
    · exact G.irrefl (hb₀T z hzT)
  have hRungNotComplete : ∀ z ∈ P, ¬ VertexComplete G z T := by
    intro z hzP hzC
    have hzr : G.Adj z d.r := hzC d.r (by simp [T])
    have hzl : G.Adj z d.last := hzC d.last (List.mem_cons_of_mem d.r hlastMem)
    rcases rung_mem_strip hP z hzP with (hzA | hzB) | hzCmem
    · exact hlast.anticomplete z (Or.inl hzA) hzl.symm
    · exact hrLeft.anticomplete z (Or.inl hzB) hzr.symm
    · exact hrLeft.anticomplete z (Or.inr hzCmem) hzr.symm
  have hcomplete_ends : ∀ z ∈ a₀ :: (P ++ [b₀]), VertexComplete G z T → z = a₀ ∨ z = b₀ := by
    intro z hzP hzC
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzP
    rcases hzP with hza₀ | hzP | hzb₀
    · exact Or.inl hza₀
    · exact absurd hzC (hRungNotComplete z hzP)
    · exact Or.inr hzb₀
  refine ⟨hEPT, ?_⟩
  rintro ⟨u, hu, v, hv, huv, huT, hvT⟩
  rcases hcomplete_ends u hu huT with rfl | rfl <;>
    rcases hcomplete_ends v hv hvT with rfl | rfl
  · exact G.irrefl huv
  · exact ha₀b₀_non huv
  · exact ha₀b₀_non huv.symm
  · exact G.irrefl huv

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. If `b₀` is complete to the tail, `a₀` sees `r`, and the last trajectory
vertex is a right star, then no interior vertex of `R₀` is complete to `r :: w`. -/
theorem no_trajectory_complete_interior [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hra : G.Adj a₀ d.r)
    (hlast : IsRightStar G A C B d.last) :
    ¬ ∃ v ∈ interior R₀, VertexComplete G v {z : V | z ∈ d.r :: d.w} := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hS : StepConnected G A C B := hStair.stepConnected
  have hban₀ : IsBanister G A C B a₀ R₀ b₀ := hStair.isBanister
  have hrb : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one d.optimal.1.isPathFrom d.R_length_one
  have hwne : d.w ≠ [] := by
    intro he
    obtain ⟨k, hk⟩ := d.w_odd
    rw [he, List.length_nil] at hk
    omega
  have hlastMem : d.last ∈ d.w := by
    have hc' : d.w.getLast? = some d.last := by
      simpa [List.getLast?_cons_of_ne_nil hwne] using d.trajectory_antipath.2.2
    exact mem_of_getLast?_eq_some hc'
  let T : Set V := {z : V | z ∈ d.r :: d.w}
  have hTanti : AnticonnectedSet G T :=
    anticonnectedSet_setOf_mem_of_isAntipathList d.trajectory_antipath.1
  have ha₀T : VertexComplete G a₀ T := by
    intro z hz
    simp only [T, Set.mem_ofPred_eq] at hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact hra
    · exact d.a₀_complete_w z hzw
  have hb₀T : VertexComplete G b₀ T := by
    intro z hz
    simp only [T, Set.mem_ofPred_eq] at hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact hrb.symm
    · exact hbW z hzw
  obtain ⟨a, haA⟩ := hS.nonempty.1
  obtain ⟨a₁, P, b₁, hP, -⟩ := hS.exists_rung a (Or.inl (Or.inl haA))
  have ha₀b₀_ne : a₀ ≠ b₀ :=
    isPathFrom_ends_ne hban₀.isPathFrom (by have := hStair.three_le_length; omega)
  have ha₀b₀_non : ¬ G.Adj a₀ b₀ := by
    have hpos := path_length_pos hban₀.isPathFrom.1
    have hn := path_ends_not_adj hban₀.isPathFrom.1 (by
      have := hStair.three_le_length; rw [pathLength.eq_1] at this; omega)
    have h0 : R₀[0]'hpos = a₀ := getElem_zero_of_head? hban₀.isPathFrom.2.1 hpos
    have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
      getElem_last_of_getLast? hban₀.isPathFrom.2.2 hpos
    simpa [h0, hl] using hn
  have hEP : IsPathFrom G (a₀ :: (P ++ [b₀])) a₀ b₀ :=
    extended_rung_path hban₀.isLeftStar hban₀.isRightStar ha₀b₀_ne ha₀b₀_non hP
  have hPodd : Odd (pathLength P) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hban₀).1 a₁ P b₁ hP
  have hEPodd : Odd (pathLength (a₀ :: (P ++ [b₀]))) := by
    obtain ⟨k, hk⟩ := hPodd
    refine ⟨k + 1, ?_⟩
    simp only [pathLength, List.length_cons, List.length_append, List.length_nil] at hk ⊢
    omega
  obtain ⟨hEPT, hnoedge⟩ :=
    extended_rung_misses_and_no_complete_edge hK d ha₀b₀_non hlast hlastMem ha₀T hb₀T hP
  rintro ⟨v, hvint, hvT⟩
  obtain ⟨z, hzint, hvz⟩ :=
    exists_interior_adj_of_vertexComplete G hG T hTanti
      (a₀ :: (P ++ [b₀])) a₀ b₀ hEP hEPT hEPodd ha₀T hb₀T hnoedge v hvT
  obtain ⟨hzmem, hza, hzb⟩ := (mem_interior_iff_of_pathFrom hEP).mp hzint
  have hzP : z ∈ P := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzmem
    rcases hzmem with h | hzP | h
    · exact absurd h hza
    · exact hzP
    · exact absurd h hzb
  exact hban₀.interior_anticomplete hvint (rung_mem_strip hP z hzP) hvz

end PaperLib.PerfectGraph
