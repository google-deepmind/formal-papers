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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightEndComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar

/-!
# No leap for a long trajectory

A leap for the old banister gives an odd path between two nonadjacent trajectory vertices, with the
interior of the old banister as its interior. Closing it through a vertex of `B` shows one leap
vertex is `r`. When the trajectory is longer, the other leap vertex is an earlier term and is
`A`-complete, and closing through a vertex of `A` gives an odd hole.

## Main results

* `leap_path`: the path through a leap
* `no_odd_path_closer`: an odd path is not closed by a vertex seeing only its ends
* `no_leap_of_long_trajectory`: no leap when the trajectory is long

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
/-- The path between the two vertices of a leap, whose interior is the
interior of the path on which the leap sits. -/
theorem leap_path {G : SimpleGraph V} {T : Set V}
    {P : List V} {p₀ pₙ u v : V}
    (hP : IsPathFrom G P p₀ pₙ) (hP5 : 5 ≤ pathLength P)
    (hPT : ∀ z ∈ P, z ∉ T) (huT : u ∈ T) (hvT : v ∈ T)
    (hleap : IsLeapForPath G P u v) :
    IsPathFrom G (u :: (interior P ++ [v])) u v ∧
      pathLength (u :: (interior P ++ [v])) = pathLength P := by
  obtain ⟨-, -, huv, hnuv, huadj, hvadj⟩ := hleap
  have ⟨⟨_, hPnd, _⟩, _, _⟩ := hP
  have hP6 : 6 ≤ P.length := by
    rw [pathLength.eq_1] at hP5
    omega
  have hIP : IsPathFrom G (interior P) (P[1]'(by omega))
      (P[P.length - 2]'(by omega)) :=
    isPathFrom_interior hP.1 (by omega)
  have huFirst : G.Adj u (P[1]'(by omega)) :=
    (huadj 1 (by omega)).mpr (Or.inr (Or.inl rfl))
  have hvLast : G.Adj v (P[P.length - 2]'(by omega)) :=
    (hvadj (P.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))
  have huNot : u ∉ interior P := fun hm => hPT u (interior_subset hm) huT
  have hvNot : v ∉ interior P := fun hm => hPT v (interior_subset hm) hvT
  have huOther : ∀ z ∈ interior P, z ≠ P[1]'(by omega) → ¬ G.Adj u z := by
    intro z hz hzne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hP.1 hz
    have hkne : k ≠ 1 := fun he => hzne (hPnd.getElem_inj_iff.mpr he)
    rcases (huadj k hk).mp hadj with h | h | h <;> omega
  have hvOther : ∀ z ∈ interior P, z ≠ P[P.length - 2]'(by omega) →
      ¬ G.Adj v z := by
    intro z hz hzne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hP.1 hz
    have hkne : k ≠ P.length - 2 := fun he => hzne (hPnd.getElem_inj_iff.mpr he)
    rcases (hvadj k hk).mp hadj with h | h | h <;> omega
  have hQ : IsPathFrom G (u :: (interior P ++ [v])) u v :=
    isPathFrom_cons_concat hIP huFirst hvLast hnuv huv huNot hvNot huOther hvOther
  refine ⟨hQ, ?_⟩
  rw [pathLength_cons_append_singleton, length_interior,
    pathLength.eq_1]
  omega

omit [DecidableEq V] [Fintype V] in
/-- An odd induced path cannot be closed by a vertex whose only neighbours on
the path are its two ends. -/
theorem no_odd_path_closer {G : SimpleGraph V} (hG : IsBerge G)
    {Q : List V} {u v c : V} (hQ : IsPathFrom G Q u v)
    (hodd : Odd (pathLength Q)) (hQ4 : 3 ≤ Q.length)
    (hcQ : c ∉ Q)
    (hcross : ∀ z ∈ Q, (G.Adj z c ↔ z = u ∨ z = v)) : False := by
  classical
  have hc : IsPathFrom G [c] c c :=
    ⟨isPathList_singleton G c, by simp, by simp⟩
  have hh : IsHoleList G (Q ++ [c]) := by
    refine glue_hole hQ hc ?_ ?_ ?_
    · intro z hz
      simp only [List.mem_singleton]
      exact fun he => hcQ (he ▸ hz)
    · intro z hz y hy
      simp only [List.mem_singleton] at hy
      subst y
      rw [hcross z hz]
      tauto
    · simp only [List.length_singleton]
      omega
  have heven := hG.even_of_isHoleList hh
  obtain ⟨ko, hko⟩ := hodd
  obtain ⟨ke, hke⟩ := heven
  rw [pathLength.eq_1] at hko
  simp only [holeLength, List.length_append, List.length_singleton] at hke
  omega

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. If `a₀` sees `r`, the tail has more than one vertex, and `R₀` has length at
least five, then no two vertices of `r :: w` form a leap for `R₀`. -/
theorem no_leap_of_long_trajectory [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hra : G.Adj a₀ d.r)
    (hwlong : 1 < d.w.length)
    (hR5 : 5 ≤ pathLength R₀)
    {u v : V} (huT : u ∈ d.r :: d.w) (hvT : v ∈ d.r :: d.w)
    (hleap : IsLeapForPath G R₀ u v) : False := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hS : StepConnected G A C B := hStair.stepConnected
  have hban₀ : IsBanister G A C B a₀ R₀ b₀ := hStair.isBanister
  have hrLeft : IsLeftStar G A C B d.r := d.optimal.1.isLeftStar
  have hrb : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one d.optimal.1.isPathFrom d.R_length_one
  have hrout : d.r ∉ staircaseVertices A C B R₀ :=
    leftStar_adj_rightEnd_outside hStair hrLeft hra.ne' hrb
  have hTout : ∀ z ∈ d.r :: d.w, z ∉ staircaseVertices A C B R₀ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact hrout
    · exact bComplete_adj_left_not_mem_staircase hStair
        (d.w_B_complete z hzw) (d.a₀_complete_w z hzw).symm
  have hR₀T : ∀ z ∈ R₀, z ∉ {y : V | y ∈ d.r :: d.w} := fun z hzR hzT =>
    hTout z hzT (Or.inl hzR)
  obtain ⟨hQ, hQlen⟩ := leap_path hban₀.isPathFrom hR5 hR₀T huT hvT hleap
  let Q : List V := u :: (interior R₀ ++ [v])
  have hQodd : Odd (pathLength Q) := by
    rw [hQlen]
    exact (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hban₀).2
  have hQmem : ∀ z ∈ Q, z = u ∨ z ∈ interior R₀ ∨ z = v := fun z hz => by simpa [Q] using hz
  have hQ3 : 3 ≤ Q.length := by
    simp only [Q, List.length_cons, List.length_append, length_interior]
    rw [pathLength.eq_1] at hR5
    omega
  have hnotBoth : ∀ c ∈ A ∪ B ∪ C, ¬ (G.Adj u c ∧ G.Adj v c) := by
    rintro c hcS ⟨huc, hvc⟩
    have hcQ : c ∉ Q := by
      intro hcmem
      rcases hQmem c hcmem with rfl | hcint | rfl
      · exact hTout c huT (Or.inr hcS)
      · exact hban₀.notMem c (interior_subset hcint) hcS
      · exact hTout c hvT (Or.inr hcS)
    have hcross : ∀ z ∈ Q, (G.Adj z c ↔ z = u ∨ z = v) := by
      intro z hz
      rcases hQmem z hz with rfl | hzint | rfl
      · exact iff_of_true huc (Or.inl rfl)
      · refine iff_of_false (hban₀.interior_anticomplete hzint hcS) ?_
        rintro (rfl | rfl)
        · exact hTout z huT (Or.inl (interior_subset hzint))
        · exact hTout z hvT (Or.inl (interior_subset hzint))
      · exact iff_of_true hvc (Or.inr rfl)
    exact no_odd_path_closer hG hQ hQodd hQ3 hcQ hcross
  obtain ⟨b, hbB⟩ := hS.nonempty.2
  have hEndR : u = d.r ∨ v = d.r := by
    by_cases hub : G.Adj u b
    · right
      rcases List.mem_cons.mp hvT with hvr | hvw
      · exact hvr
      · exact False.elim (hnotBoth b (Or.inl (Or.inr hbB)) ⟨hub, d.w_B_complete v hvw b hbB⟩)
    · left
      rcases List.mem_cons.mp huT with hur | huw
      · exact hur
      · exact False.elim (hub (d.w_B_complete u huw b hbB))
  obtain ⟨-, -, huv_ne, huv_non, -, -⟩ := hleap
  have hrlast_non : ¬ Gᶜ.Adj d.r d.last := by
    have hlen : 3 ≤ (d.r :: d.w).length := by simp only [List.length_cons]; omega
    have hn := path_ends_not_adj d.trajectory_antipath.1 hlen
    have h0 : (d.r :: d.w)[0]'(by omega) = d.r := rfl
    have hl : (d.r :: d.w)[(d.r :: d.w).length - 1]'(by omega) = d.last :=
      getElem_last_of_getLast? d.trajectory_antipath.2.2 (by omega)
    rw [h0, hl] at hn
    exact hn
  obtain ⟨a, haA⟩ := hS.nonempty.1
  rcases hEndR with hur | hvr
  · have hvw : v ∈ d.w := (List.mem_cons.mp hvT).resolve_left (fun h => huv_ne (hur.trans h.symm))
    have hvlast : v ≠ d.last := fun he =>
      hrlast_non (hur ▸ he ▸ (G.compl_adj u v).mpr ⟨huv_ne, huv_non⟩)
    exact hnotBoth a (Or.inl (Or.inl haA))
      ⟨hur ▸ hrLeft.complete a haA, d.before_last_A_complete v hvw hvlast a haA⟩
  · have huw : u ∈ d.w := (List.mem_cons.mp huT).resolve_left (fun h => huv_ne (h.trans hvr.symm))
    have hulast : u ≠ d.last := fun he =>
      hrlast_non (hvr ▸ he ▸ (G.compl_adj v u).mpr ⟨huv_ne.symm, fun h => huv_non h.symm⟩)
    exact hnotBoth a (Or.inl (Or.inl haA))
      ⟨d.before_last_A_complete u huw hulast a haA, hvr ▸ hrLeft.complete a haA⟩

end PaperLib.PerfectGraph
