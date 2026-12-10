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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoCompleteInterior
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightEndComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar
import Aesop.BuiltinRules
import Aesop.Frontend.Tactic
import Aesop.Main

/-!
# The final odd path

When the trajectory has one term, the Roussel–Rubio lemma gives an odd path between `r` and the last
trajectory vertex whose interior is the interior of the old banister.

## Main results

* `exists_final_odd_path`: the odd path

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

omit [Fintype V] [DecidableEq V] in
private theorem adj_of_not_compl_adj {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (h : ¬ Gᶜ.Adj u v) : G.Adj u v := by
  by_contra hn
  exact h (by rw [SimpleGraph.compl_adj]; exact ⟨hne, hn⟩)

omit [DecidableEq V] [Fintype V] in
/-- A four-vertex antipath `[c, r, w, e]` with `G.Adj c e` and `¬ G.Adj r w` reorders to the
induced path `[r, e, c, w]`. -/
private theorem path_of_four_antipath {G : SimpleGraph V} {c r w e : V}
    (hq : IsAntipathFrom G [c, r, w, e] c e) (hce : G.Adj c e) (hrw : ¬ G.Adj r w) :
    IsPathFrom G [r, e, c, w] r w := by
  have ⟨⟨_, hndq, _⟩, _, _⟩ := hq
  have hlen : ([c, r, w, e] : List V).length = 4 := rfl
  have hre : G.Adj r e := adj_of_not_compl_adj
    (path_ne_of_ne_index hq.1 (i := 1) (j := 3) (by omega) (by omega) (by omega))
    (fun h => by rcases (path_adj_iff hq.1 (i := 1) (j := 3) (by omega) (by omega)).mp h with
      h | h <;> omega)
  have hcw : G.Adj c w := adj_of_not_compl_adj
    (path_ne_of_ne_index hq.1 (i := 0) (j := 2) (by omega) (by omega) (by omega))
    (fun h => by rcases (path_adj_iff hq.1 (i := 0) (j := 2) (by omega) (by omega)).mp h with
      h | h <;> omega)
  have hrc : ¬ G.Adj r c := by
    have hc := (path_adj_iff hq.1 (i := 1) (j := 0) (by omega) (by omega)).mpr (Or.inr rfl)
    exact ((G.compl_adj r c).mp hc).2
  have hew : ¬ G.Adj e w := by
    have hc := (path_adj_iff hq.1 (i := 2) (j := 3) (by omega) (by omega)).mpr (Or.inl rfl)
    exact fun h => ((G.compl_adj w e).mp hc).2 h.symm
  have hnd : ([r, e, c, w] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or,
      List.not_mem_nil, not_false_eq_true, and_true] at hndq ⊢
    aesop
  exact ⟨isPathList_four hnd hre hce.symm hcw hrc hrw hew, rfl, rfl⟩

omit [DecidableEq V] [Fintype V] in
/-- The four-vertex antipath in the short Roussel–Rubio alternative can be read in the
complementary order as a path through the two old interior vertices. -/
private theorem path_of_short_antipath [Finite V]
    {G : SimpleGraph V} {q : List V} {c e r w : V}
    (hq : IsAntipathFrom G q c e) (hqodd : Odd (pathLength q))
    (hqinner : ∀ z ∈ interior q, z = r ∨ z = w)
    (hce : G.Adj c e) (hrw : ¬ G.Adj r w) :
    ∃ P : List V, IsPathFrom G P r w ∧ Odd (pathLength P) ∧
      ∀ z, z ∈ interior P ↔ z ∈ [c, e] := by
  have := Fintype.ofFinite V
  classical
  have hqnotone : pathLength q ≠ 1 := by
    intro hone
    have hc := isPathFrom_ends_adj_of_length_one hq hone
    rw [SimpleGraph.compl_adj] at hc
    exact hc.2 hce
  have hqlt : q.length < 5 := by
    by_contra hn
    have h5 : 5 ≤ q.length := by omega
    have hm1 : q[1] ∈ interior q := getElem_mem_interior hq.1 (by omega) (by omega) (by omega)
    have hm2 : q[2] ∈ interior q := getElem_mem_interior hq.1 (by omega) (by omega) (by omega)
    have hm3 : q[3] ∈ interior q := getElem_mem_interior hq.1 (by omega) (by omega) (by omega)
    rcases hqinner q[1] hm1 with h1 | h1 <;>
      rcases hqinner q[2] hm2 with h2 | h2 <;>
      rcases hqinner q[3] hm3 with h3 | h3
    all_goals
      first
      | exact (path_ne_of_ne_index hq.1 (by omega) (by omega) (by omega)) (h1.trans h2.symm)
      | exact (path_ne_of_ne_index hq.1 (by omega) (by omega) (by omega)) (h1.trans h3.symm)
      | exact (path_ne_of_ne_index hq.1 (by omega) (by omega) (by omega)) (h2.trans h3.symm)
  have hqlen : q.length = 4 := by
    obtain ⟨k, hk⟩ := hqodd
    rw [pathLength.eq_1] at hk hqnotone
    have hpos := path_length_pos hq.1
    omega
  obtain ⟨q₀, q₁, q₂, q₃, rfl⟩ := length_eq_four hqlen
  have hq₀ : q₀ = c := by simpa using hq.2.1
  have hq₃ : q₃ = e := by simpa using hq.2.2
  subst q₀; subst q₃
  have h1 : q₁ = r ∨ q₁ = w := hqinner q₁ (by simp [interior])
  have h2 : q₂ = r ∨ q₂ = w := hqinner q₂ (by simp [interior])
  have hlen4 : ([c, q₁, q₂, e] : List V).length = 4 := rfl
  have h12 : q₁ ≠ q₂ :=
    path_ne_of_ne_index hq.1 (i := 1) (j := 2) (by omega) (by omega) (by omega)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl h12
  · refine ⟨[q₁, e, c, q₂], path_of_four_antipath hq hce hrw, ⟨1, rfl⟩, ?_⟩
    intro z; simp [interior, or_comm]
  · have hqrev : IsAntipathFrom G [e, q₂, q₁, c] e c := by
      simpa [IsAntipathFrom] using isPathFrom_reverse hq
    refine ⟨[q₂, c, e, q₁], path_of_four_antipath hqrev hce.symm hrw, ⟨1, rfl⟩, ?_⟩
    intro z; simp [interior]
  · exact absurd rfl h12

omit [DecidableEq V] [Fintype V] in
/-- For a one-vertex trajectory tail, the two-vertex trajectory set `T` misses `R₀`, both ends of
`R₀` are `T`-complete, and no edge of `R₀` is `T`-complete. -/
private theorem banister_setup_for_single_tail [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hra : G.Adj a₀ d.r) (hlast : IsRightStar G A C B d.last)
    (hwshape : d.w = [d.last]) :
    let T : Set V := {z : V | z ∈ d.r :: d.w}
    (∀ z ∈ R₀, z ∉ T) ∧ VertexComplete G a₀ T ∧ VertexComplete G b₀ T ∧
      ¬ ∃ u ∈ R₀, ∃ v ∈ R₀, EdgeComplete G T u v := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hban₀ := hStair.isBanister
  have hrb₀ : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one d.optimal.1.isPathFrom d.R_length_one
  have hrout : d.r ∉ staircaseVertices A C B R₀ :=
    leftStar_adj_rightEnd_outside hStair d.optimal.1.isLeftStar hra.ne' hrb₀
  have hlastMem : d.last ∈ d.w := by rw [hwshape]; exact List.mem_singleton_self _
  let T : Set V := {z : V | z ∈ d.r :: d.w}
  have hTout : ∀ z ∈ T, z ∉ staircaseVertices A C B R₀ := by
    intro z hz
    simp only [T, Set.mem_ofPred_eq, hwshape, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hrout
    · exact bComplete_adj_left_not_mem_staircase hStair
        (d.w_B_complete d.last hlastMem) (d.a₀_complete_w d.last hlastMem).symm
  have hR₀T : ∀ z ∈ R₀, z ∉ T := fun z hzR hzT => hTout z hzT (Or.inl hzR)
  have ha₀T : VertexComplete G a₀ T := by
    intro z hz
    simp only [T, Set.mem_ofPred_eq, hwshape, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hra
    · exact d.a₀_complete_w d.last hlastMem
  have hb₀T : VertexComplete G b₀ T := by
    intro z hz
    simp only [T, Set.mem_ofPred_eq, hwshape, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hrb₀.symm
    · exact hbW d.last hlastMem
  have ha₀b₀ : ¬ G.Adj a₀ b₀ := by
    have hlen : 3 ≤ R₀.length := by
      have hlong := hStair.three_le_length
      rw [pathLength.eq_1] at hlong
      omega
    have hn := path_ends_not_adj hban₀.isPathFrom.1 hlen
    have h0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hban₀.isPathFrom.2.1 (by omega)
    have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
      getElem_last_of_getLast? hban₀.isPathFrom.2.2 (by omega)
    simpa [h0, hl] using hn
  have hcompleteEnds : ∀ z ∈ R₀, VertexComplete G z T → z = a₀ ∨ z = b₀ := by
    intro z hz hzT
    by_cases hza : z = a₀
    · exact Or.inl hza
    by_cases hzb : z = b₀
    · exact Or.inr hzb
    have hzint : z ∈ interior R₀ :=
      (mem_interior_iff_of_pathFrom hban₀.isPathFrom).mpr ⟨hz, hza, hzb⟩
    exact absurd ⟨z, hzint, hzT⟩ (no_trajectory_complete_interior hG heven hK d hbW hra hlast)
  refine ⟨hR₀T, ha₀T, hb₀T, ?_⟩
  rintro ⟨u, hu, v, hv, huv, huT, hvT⟩
  rcases hcompleteEnds u hu huT with rfl | rfl <;>
    rcases hcompleteEnds v hv hvT with rfl | rfl
  · exact G.irrefl huv
  · exact ha₀b₀ huv
  · exact ha₀b₀ huv.symm
  · exact G.irrefl huv

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. If `b₀` is complete to the tail, `a₀` sees `r`, the last trajectory vertex
is a right star, and the tail has one vertex, then there is an odd path from `r` to that vertex
whose interior is the interior of `R₀`. -/
theorem exists_final_odd_path [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hra : G.Adj a₀ d.r)
    (hlast : IsRightStar G A C B d.last)
    (hwone : d.w.length = 1) :
    ∃ P : List V, IsPathFrom G P d.r d.last ∧ Odd (pathLength P) ∧
      ∀ z, z ∈ interior P ↔ z ∈ interior R₀ := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hban₀ := hStair.isBanister
  have hrw : ¬ G.Adj d.r d.last := by
    have hc := isPathFrom_ends_adj_of_length_one d.trajectory_antipath (by
      rw [pathLength.eq_1]; simp [hwone])
    exact ((G.compl_adj d.r d.last).mp hc).2
  have hwshape : d.w = [d.last] := by
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hwone
    have hc := d.trajectory_antipath.2.2
    rw [hz] at hc
    simp only [List.getLast?_cons_of_ne_nil (List.cons_ne_nil z []), List.getLast?_singleton,
      Option.some.injEq] at hc
    simp [hz, hc]
  let T : Set V := {z : V | z ∈ d.r :: d.w}
  have hTanti : AnticonnectedSet G T :=
    anticonnectedSet_setOf_mem_of_isAntipathList d.trajectory_antipath.1
  obtain ⟨hR₀T, ha₀T, hb₀T, hnoedge⟩ :=
    banister_setup_for_single_tail hG heven hK d hbW hra hlast hwshape
  have hRodd : Odd (pathLength R₀) :=
    (odd_rungs_and_odd_banister G hG heven A C B hStair.stepConnected a₀ b₀ R₀ hban₀).2
  rcases completeEdge_or_leap_or_short_antipath G hG T hTanti R₀ a₀ b₀
      hban₀.isPathFrom hR₀T hRodd ha₀T hb₀T with hedge | hleap | hshort
  · exact absurd hedge hnoedge
  · obtain ⟨hR5, u, huT, v, hvT, huv⟩ := hleap
    have ⟨_, _, huvne, _⟩ := huv
    obtain ⟨hP, hlen⟩ := leap_path hban₀.isPathFrom hR5 hR₀T huT hvT huv
    have hu : u = d.r ∨ u = d.last := by
      simp only [T, Set.mem_ofPred_eq, hwshape, List.mem_cons, List.not_mem_nil, or_false] at huT
      exact huT
    have hv : v = d.r ∨ v = d.last := by
      simp only [T, Set.mem_ofPred_eq, hwshape, List.mem_cons, List.not_mem_nil, or_false] at hvT
      exact hvT
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huvne
    · exact ⟨_, hP, by simpa [hlen] using hRodd, fun z => by simp [interior]⟩
    · refine ⟨_, isPathFrom_reverse hP, by rw [pathLength_reverse, hlen]; exact hRodd, ?_⟩
      intro z
      rw [interior_reverse, List.mem_reverse]
      simp [interior]
    · exact absurd rfl huvne
  · obtain ⟨hR3, c, e, hinterior, q, hq, hqodd, hqinner⟩ := hshort
    have hce : G.Adj c e := by
      have hlen : 3 ≤ R₀.length := by rw [pathLength.eq_1] at hR3; omega
      have hi := isPathFrom_interior hban₀.isPathFrom.1 hlen
      rw [hinterior] at hi
      have hc : c = R₀[1]'(by omega) := by simpa using hi.2.1
      have he : e = R₀[R₀.length - 2]'(by omega) := by simpa using hi.2.2
      have hadj := isPathFrom_ends_adj_of_length_one hi
        (by simp only [pathLength, List.length_cons, List.length_nil])
      simpa [hc, he] using hadj
    obtain ⟨P, hP, hPodd, hPint⟩ := path_of_short_antipath hq hqodd
      (fun z hz => by
        have hm := hqinner z hz
        simp only [T, Set.mem_ofPred_eq, hwshape, List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hm) hce hrw
    exact ⟨P, hP, hPodd, fun z => by simpa [hinterior] using hPint z⟩

end PaperLib.PerfectGraph
