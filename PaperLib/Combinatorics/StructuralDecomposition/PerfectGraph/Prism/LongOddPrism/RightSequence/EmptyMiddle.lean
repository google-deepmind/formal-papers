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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.AntipathOnHole
import Mathlib.Tactic.TypeStar

/-!
# The middle class is empty for a long trajectory

If the trajectory had more than one term, the theorem on an antipath on a hole, applied to a rung,
the hole `r-a-P-b-b₀-r` and the even antipath `r-W-a`, would give two vertices where at most one is
allowed. So the middle class of the strip is empty.

## Main results

* `C_eq_empty_of_long_trajectory`: the middle class is empty

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
private theorem rung_trajectory_hole [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {r b₀ a b : V} {P : List V}
    (hleft : IsLeftStar G A C B r) (hright : IsRightStar G A C B b₀)
    (hrb₀ : G.Adj r b₀) (hP : IsRungOfStrip G A C B a P b)
    (hP3 : 3 ≤ pathLength P) :
    IsHoleList G (r :: (P ++ [b₀])) := by
  classical
  have := Fintype.ofFinite V
  have hb₀P : b₀ ∉ P := by
    intro hb₀P
    exact hright.notMem (rung_mem_strip hP b₀ hb₀P)
  have hb₀single : IsPathFrom G [b₀] b₀ b₀ :=
    ⟨isPathList_singleton G b₀, by simp, by simp⟩
  have hPS : IsPathFrom G (P ++ [b₀]) a b₀ := by
    refine glue_path
      (u₀ := a) (u₁ := b) (w₀ := b₀) (w₁ := b₀)
      hP.isPathFrom hb₀single ?_ ?_
    · intro z hz
      simp only [List.mem_singleton]
      exact fun he => hb₀P (he ▸ hz)
    · intro z hz y hy
      simp only [List.mem_singleton] at hy
      subst y
      constructor
      · intro hzb₀
        have hzS := rung_mem_strip hP z hz
        refine ⟨?_, rfl⟩
        rcases hzS with (hzA | hzB) | hzC
        · exact absurd hzb₀.symm (hright.anticomplete z (Or.inl hzA))
        · exact hP.eq_right z hz hzB
        · exact absurd hzb₀.symm (hright.anticomplete z (Or.inr hzC))
      · rintro ⟨hzb, -⟩
        subst z
        exact (hright.complete b hP.right_mem).symm
  have hrPS : r ∉ P ++ [b₀] := by
    intro hr
    rcases List.mem_append.mp hr with hrP | hrb
    · exact hleft.notMem (rung_mem_strip hP r hrP)
    · exact hrb₀.ne (by simpa using hrb)
  have hr : IsPathFrom G [r] r r :=
    ⟨isPathList_singleton G r, by simp, by simp⟩
  have hcross : ∀ x ∈ [r], ∀ y ∈ P ++ [b₀],
      (G.Adj x y ↔ (x = r ∧ y = a) ∨ (x = r ∧ y = b₀)) := by
    intro x hx y hy
    simp only [List.mem_singleton] at hx
    subst x
    simp only [true_and]
    rcases List.mem_append.mp hy with hyP | hyb₀
    · have hyS := rung_mem_strip hP y hyP
      constructor
      · intro hry
        left
        rcases hyS with (hyA | hyB) | hyC
        · exact hP.eq_left y hyP hyA
        · exact absurd hry (hleft.anticomplete y (Or.inl hyB))
        · exact absurd hry (hleft.anticomplete y (Or.inr hyC))
      · rintro (hya | hyb)
        · subst y
          exact hleft.complete a hP.left_mem
        · subst y
          exact hrb₀
    · have hyb : y = b₀ := by simpa using hyb₀
      subst y
      exact iff_of_true hrb₀ (Or.inr rfl)
  have hh := glue_hole hr hPS
    (by
      intro z hz
      simp only [List.mem_singleton] at hz
      subst z
      exact hrPS)
    hcross (by
      rw [pathLength.eq_1] at hP3
      simp only [List.length_singleton, List.length_append]
      omega)
  simpa using hh

omit [DecidableEq V] [Fintype V] in
/-- Appending a vertex `a ∈ A` to the trajectory `r :: w` produces an even antipath of length at
least four to which `a₀` is complete. -/
private theorem trajectory_antipath_to_left
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hra : G.Adj a₀ d.r) (hlast : IsRightStar G A C B d.last)
    (hwlong : 1 < d.w.length) (haA : a ∈ A) :
    let Q := d.r :: (d.w ++ [a])
    IsAntipathFrom G Q d.r a ∧ 4 ≤ pathLength Q ∧ Even (pathLength Q) ∧
      VertexComplete G a₀ {z : V | z ∈ Q} := by
  classical
  have hStair := hK.1.1
  have hS := hStair.stepConnected
  have hban₀ := hStair.isBanister
  have hrLeft : IsLeftStar G A C B d.r := d.optimal.1.isLeftStar
  have haNotTraj : a ∉ d.r :: d.w := by
    intro haT
    rcases List.mem_cons.mp haT with h | h
    · exact hrLeft.notMem (h ▸ Or.inl (Or.inl haA))
    · exact bComplete_not_mem_strip hS (d.w_B_complete a h) (Or.inl (Or.inl haA))
  have haLastC : Gᶜ.Adj a d.last :=
    (G.compl_adj a d.last).mpr
      ⟨fun he => hlast.notMem (he.symm ▸ Or.inl (Or.inl haA)),
        fun hadj => hlast.anticomplete a (Or.inl haA) hadj.symm⟩
  have haOther : ∀ z ∈ d.r :: d.w, z ≠ d.last → ¬ Gᶜ.Adj a z := by
    intro z hz hzlast hcomp
    have haz : G.Adj a z := by
      rcases List.mem_cons.mp hz with rfl | hzw
      · exact (hrLeft.complete a haA).symm
      · exact (d.before_last_A_complete z hzw hzlast a haA).symm
    exact ((G.compl_adj a z).mp hcomp).2 haz
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [IsAntipathFrom] using
      isPathFrom_concat (G := Gᶜ) d.trajectory_antipath haLastC haNotTraj haOther
  · simp only [pathLength, List.length_cons, List.length_append, List.length_nil]
    obtain ⟨k, hk⟩ := d.w_odd
    omega
  · obtain ⟨k, hk⟩ := d.w_odd
    refine ⟨k + 1, ?_⟩
    simp only [pathLength, List.length_cons, List.length_append, List.length_nil] at hk ⊢
    omega
  · intro z hz
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hzw | rfl
    · exact hra
    · exact d.a₀_complete_w z hzw
    · exact hban₀.isLeftStar.complete z haA

omit [DecidableEq V] [Fintype V] in
/-- A rung of length at least three cannot exist when the trajectory tail has more than one vertex,
because both `b` and `b₀` would be complete to `w.dropLast` on the hole `r-P-b₀`. -/
private theorem false_of_long_rung [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ a b : V} {R₀ x P : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hra : G.Adj a₀ d.r) (hlast : IsRightStar G A C B d.last)
    (hwlong : 1 < d.w.length)
    (hP : IsRungOfStrip G A C B a P b) (hP3 : 3 ≤ pathLength P) : False := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hS := hStair.stepConnected
  have hban₀ := hStair.isBanister
  have hrLeft : IsLeftStar G A C B d.r := d.optimal.1.isLeftStar
  have hrb₀ : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one d.optimal.1.isPathFrom d.R_length_one
  have ha₀b₀_non : ¬ G.Adj a₀ b₀ := by
    have hlen : 3 ≤ R₀.length := by
      have := hStair.three_le_length
      rw [pathLength.eq_1] at this
      omega
    have hn := path_ends_not_adj hban₀.isPathFrom.1 hlen
    have h0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hban₀.isPathFrom.2.1 (by omega)
    have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
      getElem_last_of_getLast? hban₀.isPathFrom.2.2 (by omega)
    simpa [h0, hl] using hn
  have hH : IsHoleList G (d.r :: (P ++ [b₀])) :=
    rung_trajectory_hole hrLeft hban₀.isRightStar hrb₀ hP hP3
  let H : List V := d.r :: (P ++ [b₀])
  have hP1 : 1 < P.length := by rw [pathLength.eq_1] at hP3; omega
  have hPpos : 0 < P.length := by omega
  let p₃ : V := P[1]'hP1
  let rest : List V := P.drop 2 ++ [b₀]
  have hHdef : H = d.r :: a :: p₃ :: rest := by
    have hPa : P[0]'hPpos = a := getElem_zero_of_head? hP.isPathFrom.2.1 hPpos
    have hd0 : P = P[0]'hPpos :: P.drop 1 := by
      simpa using List.drop_eq_getElem_cons (l := P) (i := 0) hPpos
    have hd1 : P.drop 1 = P[1]'hP1 :: P.drop 2 := by simp
    have hPdef : P = a :: p₃ :: P.drop 2 := by conv_lhs => rw [hd0, hPa, hd1]
    exact congrArg (fun L => d.r :: (L ++ [b₀])) hPdef
  have hHlast : H.getLast? = some b₀ := by
    simp only [H]
    rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_concat]
  have hH6 : 6 ≤ holeLength H := by
    simp only [H, holeLength, List.length_cons, List.length_append]
    rw [pathLength.eq_1] at hP3
    omega
  obtain ⟨hQanti, hQ4, hQeven, ha₀Q⟩ :=
    trajectory_antipath_to_left hK d hra hlast hwlong hP.left_mem
  have ha₀H : VertexAnticomplete G a₀ {z : V | z ∈ H.drop 2} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have hzH : z ∈ H := List.mem_of_mem_drop hz
    have hnd : H.Nodup := hH.2.1
    rw [hHdef] at hnd hz
    simp only [List.drop_succ_cons, List.drop_zero] at hz
    have hrnot : d.r ∉ a :: p₃ :: rest := (List.nodup_cons.mp hnd).1
    have hanot : a ∉ p₃ :: rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hzr : z ≠ d.r := fun he => hrnot (he ▸ List.mem_cons.mpr (Or.inr hz))
    have hza : z ≠ a := fun he => hanot (he ▸ hz)
    simp only [H, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzH
    rcases hzH with hzrr | hzP | rfl
    · exact absurd hzrr hzr
    · rcases rung_mem_strip hP z hzP with (hzA | hzB) | hzC
      · exact absurd (hP.eq_left z hzP hzA) hza
      · exact hban₀.isLeftStar.anticomplete z (Or.inl hzB)
      · exact hban₀.isLeftStar.anticomplete z (Or.inr hzC)
    · exact ha₀b₀_non
  have h33 := unique_complete_vertex_of_antipath_on_hole G hG H d.r a p₃ b₀ rest
    hH hH6 hHdef hHlast d.w (d.r :: (d.w ++ [a])) rfl hQanti hQ4 hQeven a₀ ha₀Q ha₀H
  have hbDrop : b ∈ H.drop 2 := by
    have hb : b ∈ H := by
      simp only [H, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      exact Or.inr (Or.inl (mem_of_getLast?_eq_some hP.isPathFrom.2.2))
    rw [hHdef] at hb ⊢
    simp only [List.mem_cons, List.drop_succ_cons, List.drop_zero] at hb ⊢
    rcases hb with hbr | hba | hbrest
    · exact absurd hbr (fun he => hrLeft.notMem (he.symm ▸ Or.inl (Or.inr hP.right_mem)))
    · exact False.elim (Set.disjoint_left.mp hS.disjoint.1 hP.left_mem (hba ▸ hP.right_mem))
    · exact hbrest
  have hb₀Drop : b₀ ∈ H.drop 2 := by
    have hb : b₀ ∈ H := by simp [H]
    rw [hHdef] at hb ⊢
    simp only [List.mem_cons, List.drop_succ_cons, List.drop_zero] at hb ⊢
    rcases hb with hb₀r | hb₀a | hbrest
    · exact absurd hb₀r hrb₀.ne.symm
    · exact absurd hb₀a (fun he => hban₀.isRightStar.notMem
        (he.symm ▸ Or.inl (Or.inl hP.left_mem)))
    · exact hbrest
  have hbComp : VertexComplete G b {z : V | z ∈ d.w.dropLast} := fun z hz =>
    (d.w_B_complete z (List.mem_of_mem_dropLast hz) b hP.right_mem).symm
  have hb₀Comp : VertexComplete G b₀ {z : V | z ∈ d.w.dropLast} := fun z hz =>
    hbW z (List.mem_of_mem_dropLast hz)
  have hbb₀ : b = b₀ := h33.1 b hbDrop b₀ hb₀Drop (Or.inl hbComp) (Or.inl hb₀Comp)
  exact hban₀.isRightStar.notMem (hbb₀.symm ▸ Or.inl (Or.inr hP.right_mem))

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. If `b₀` is complete to the tail, `a₀` sees `r`, the last trajectory vertex
is a right star, and the tail has more than one vertex, then `C` is empty. -/
theorem C_eq_empty_of_long_trajectory [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hra : G.Adj a₀ d.r)
    (hlast : IsRightStar G A C B d.last)
    (hwlong : 1 < d.w.length) : C = ∅ := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hS := hStair.stepConnected
  have hban₀ := hStair.isBanister
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c hcC
  obtain ⟨a, P, b, hP, hcP⟩ := hS.exists_rung c (Or.inr hcC)
  have hca : c ≠ a := fun hca =>
    Set.disjoint_left.mp hS.disjoint.2.1 hP.left_mem (hca.symm ▸ hcC)
  have hcb : c ≠ b := fun hcb =>
    Set.disjoint_left.mp hS.disjoint.2.2 hP.right_mem (hcb.symm ▸ hcC)
  have hcint : c ∈ interior P :=
    (mem_interior_iff_of_pathFrom hP.isPathFrom).mpr ⟨hcP, hca, hcb⟩
  have hP2 : 2 ≤ pathLength P := by
    have hlen : 3 ≤ P.length := by
      obtain ⟨_, _, _, _, -⟩ := exists_getElem_of_mem_interior hP.isPathFrom.1 hcint
      omega
    rw [pathLength.eq_1]
    omega
  have hPodd : Odd (pathLength P) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hban₀).1 a P b hP
  have hP3 : 3 ≤ pathLength P := by
    obtain ⟨k, hk⟩ := hPodd
    omega
  exact false_of_long_rung hG hK d hbW hra hlast hwlong hP hP3

end PaperLib.PerfectGraph
