/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TrajectoryAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The middle class is empty

A long trajectory whose last vertex is a right star forces the middle class of the strip to be
empty.

## Main results

* `middle_empty_of_last_rightStar`: the middle class is empty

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
/-- Swapping the two rungs of a step gives a step. -/
private theorem step_symm {G : SimpleGraph V} {A C B : Set V}
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsStep G A C B a₂ R₂ b₂ a₁ R₁ b₁ := by
  classical
  refine ⟨h.rung₂, h.rung₁, ?_, ?_⟩
  · intro z hz₂ hz₁
    exact h.disjoint z hz₁ hz₂
  · intro u hu v hv
    rw [G.adj_comm, h.adj_iff v hv u hu]
    tauto

omit [DecidableEq V] [Fintype V] in
/-- No vertex of `C` can be complete to `w.dropLast` when `a :: w` is an odd-tail antipath from a
left star to a right star. -/
private theorem false_of_middle_vertex_complete_dropLast [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a last v : V} (ha : IsLeftStar G A C B a) (hlast : IsRightStar G A C B last)
    (hvC : v ∈ C) {w : List V} (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hvW : VertexComplete G v {z : V | z ∈ w.dropLast}) : False := by
  have := Fintype.ofFinite V
  classical
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastW : w.getLast? = some last := by
    have hh := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at hh
    exact hh
  have hlastEq : w.getLast hwne = last := by
    have hh := hlastW
    rw [List.getLast?_eq_some_getLast hwne] at hh
    exact Option.some.inj hh
  have hva : ¬ G.Adj v a := fun hadj => ha.anticomplete v (Or.inr hvC) hadj.symm
  have hvlast : ¬ G.Adj v last := fun hadj => hlast.anticomplete v (Or.inr hvC) hadj.symm
  have hvout : v ∉ a :: w := by
    intro hv
    rcases List.mem_cons.mp hv with hvaeq | hvw
    · exact ha.notMem (hvaeq ▸ Or.inr hvC)
    · exact bComplete_not_mem_strip hS (hwB v hvw) (Or.inr hvC)
  have hvpath : IsPathFrom Gᶜ [v] v v := ⟨isPathList_singleton Gᶜ v, rfl, rfl⟩
  have hcross : ∀ z ∈ a :: w, ∀ y ∈ [v],
      (Gᶜ.Adj z y ↔ (z = last ∧ y = v) ∨ (z = a ∧ y = v)) := by
    intro z hz y hy
    have hyv : y = v := List.mem_singleton.mp hy
    subst y
    constructor
    · intro hcomp
      by_cases hza : z = a
      · exact Or.inr ⟨hza, rfl⟩
      by_cases hzl : z = last
      · exact Or.inl ⟨hzl, rfl⟩
      have hzw : z ∈ w := (List.mem_cons.mp hz).resolve_left hza
      have hzW : z ∈ w.dropLast :=
        (mem_dropLast_iff (List.nodup_cons.mp (path_nodup hanti.1)).2 hwne).2
          ⟨hzw, fun he => hzl (he.trans hlastEq)⟩
      exact absurd (hvW z hzW).symm hcomp.2
    · rintro (⟨hzl, -⟩ | ⟨hza, -⟩)
      · rw [hzl]
        exact (G.compl_adj last v).2
          ⟨fun he => hvout (he ▸ List.mem_cons.mpr (Or.inr (mem_of_getLast?_eq_some hlastW))),
            fun h => hvlast h.symm⟩
      · rw [hza]
        exact (G.compl_adj a v).2
          ⟨fun he => hvout (he ▸ List.mem_cons_self), fun h => hva h.symm⟩
  have hhole : IsHoleList Gᶜ ((a :: w) ++ [v]) :=
    glue_hole hanti hvpath (fun z hz h => hvout (List.mem_singleton.mp h ▸ hz)) hcross
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hev := hG.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
  obtain ⟨ko, hko⟩ := hodd
  obtain ⟨ke, hke⟩ := hev
  omega

omit [DecidableEq V] [Fintype V] in
/-- A path of length at least two whose interior has no vertex complete to `W` has no edge complete
to `W`. -/
private theorem no_complete_edge_of_no_complete_interior
    {G : SimpleGraph V} {W : Set V} {a₁ b₁ : V} {R₁ : List V}
    (hR₁ : IsPathFrom G R₁ a₁ b₁) (hR₁len : 3 ≤ R₁.length)
    (hno : ¬ ∃ v ∈ interior R₁, VertexComplete G v W) :
    ¬ ∃ u ∈ R₁, ∃ v ∈ R₁, EdgeComplete G W u v := by
  classical
  have ha₁b₁ : ¬ G.Adj a₁ b₁ := by
    have hn := path_ends_not_adj hR₁.1 hR₁len
    have h0 := getElem_zero_of_head? hR₁.2.1 (by omega)
    have hl := getElem_last_of_getLast? hR₁.2.2 (by omega)
    rw [h0, hl] at hn
    exact hn
  have hend : ∀ u ∈ R₁, VertexComplete G u W → u = a₁ ∨ u = b₁ := by
    intro u hu huW
    by_cases hua : u = a₁
    · exact Or.inl hua
    by_cases hub : u = b₁
    · exact Or.inr hub
    exact absurd ⟨u, (mem_interior_iff_of_pathFrom hR₁).2 ⟨hu, hua, hub⟩, huW⟩ hno
  rintro ⟨u, hu, v, hv, huv, huW, hvW⟩
  rcases hend u hu huW with rfl | rfl <;> rcases hend v hv hvW with rfl | rfl
  · exact G.irrefl huv
  · exact ha₁b₁ huv
  · exact ha₁b₁ huv.symm
  · exact G.irrefl huv

omit [DecidableEq V] [Fintype V] in
/-- In a strongly maximal staircase with no even prism, if the trajectory of a left star has an odd
tail of more than one vertex and its last vertex is a right star, then the middle class `C` is
empty. -/
theorem middle_empty_of_last_rightStar [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    {a last : V} (ha : IsLeftStar G A C B a)
    (hlast : IsRightStar G A C B last)
    {w : List V} (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B) : C = ∅ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hKstair, -⟩, -⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  obtain ⟨-, hdAC, hdBC⟩ := hS.disjoint
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c hcC
  have hstepAt : ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ c ∈ R₁ := by
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hcR⟩ := hS.exists_step c (Or.inr hcC)
    rcases hcR with hcR | hcR
    · exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hcR⟩
    · exact ⟨a₂, R₂, b₂, a₁, R₁, b₁, step_symm hs, hcR⟩
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hcR₁⟩ := hstepAt
  have ha₁A : a₁ ∈ A := hs.rung₁.left_mem
  have hb₁B : b₁ ∈ B := hs.rung₁.right_mem
  have hb₂B : b₂ ∈ B := hs.rung₂.right_mem
  have hca : c ≠ a₁ := fun he => Set.disjoint_left.mp hdAC ha₁A (he.symm ▸ hcC)
  have hcb : c ≠ b₁ := fun he => Set.disjoint_left.mp hdBC hb₁B (he.symm ▸ hcC)
  have hcint : c ∈ interior R₁ :=
    (mem_interior_iff_of_pathFrom hs.rung₁.isPathFrom).2 ⟨hcR₁, hca, hcb⟩
  have hR₁len : 3 ≤ R₁.length := by
    obtain ⟨i, hi, hi1, hi2, -⟩ := exists_getElem_of_mem_interior hs.rung₁.isPathFrom.1 hcint
    omega
  have hR₁odd : Odd (pathLength R₁) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hKstair.isBanister).1 a₁ R₁ b₁
      hs.rung₁
  let W : Set V := {z : V | z ∈ w.dropLast}
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastW : w.getLast? = some last := by
    have hh := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at hh
    exact hh
  have hlastEq : w.getLast hwne = last := by
    have hh := hlastW
    rw [List.getLast?_eq_some_getLast hwne] at hh
    exact Option.some.inj hh
  have hWmem : ∀ z ∈ W, z ∈ w ∧ z ≠ last := by
    intro z hz
    have h := (mem_dropLast_iff (List.nodup_cons.mp (path_nodup hanti.1)).2 hwne).1 hz
    exact ⟨h.1, hlastEq ▸ h.2⟩
  have hWanti : AnticonnectedSet G W := by
    apply connectedSet_setOf_mem_of_isPathList
    have htail : IsPathList Gᶜ w :=
      isPathList_tail hanti.1 (by simp only [List.length_cons]; omega)
    exact isPathList_dropLast htail (by obtain ⟨k, hk⟩ := hodd; omega)
  have hR₁W : ∀ z ∈ R₁, z ∉ W := fun z hzR hzW =>
    bComplete_not_mem_strip hS (hwB z (hWmem z hzW).1) (IsRungOfStrip.mem_strip hs.rung₁ z hzR)
  have ha₁W : VertexComplete G a₁ W := fun z hz =>
    (hbeforeA z (hWmem z hz).1 (hWmem z hz).2 a₁ ha₁A).symm
  have hb₁W : VertexComplete G b₁ W := fun z hz => (hwB z (hWmem z hz).1 b₁ hb₁B).symm
  have hb₂W : VertexComplete G b₂ W := fun z hz => (hwB z (hWmem z hz).1 b₂ hb₂B).symm
  by_cases hex : ∃ v ∈ interior R₁, VertexComplete G v W
  · obtain ⟨v, hvint, hvW⟩ := hex
    exact false_of_middle_vertex_complete_dropLast hG hS ha hlast (hs.rung₁.interior_mem v hvint)
      hanti hodd hwlong hwB hvW
  · have hnoedge := no_complete_edge_of_no_complete_interior hs.rung₁.isPathFrom hR₁len hex
    obtain ⟨z, hzint, hzb₂⟩ := exists_interior_adj_of_vertexComplete G hG W hWanti
      R₁ a₁ b₁ hs.rung₁.isPathFrom hR₁W hR₁odd ha₁W hb₁W hnoedge b₂ hb₂W
    have hcross := (hs.adj_iff z (interior_subset hzint)
      b₂ (mem_of_getLast?_eq_some hs.rung₂.isPathFrom.2.2)).1 hzb₂.symm
    obtain ⟨-, hza₁, hzb₁⟩ := (mem_interior_iff_of_pathFrom hs.rung₁.isPathFrom).1 hzint
    rcases hcross with h | h
    · exact hza₁ h.1
    · exact hzb₁ h.1

end PaperLib.PerfectGraph
