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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.ComplementStaircase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.EmptyMiddle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightEndComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No short antipath for a long trajectory

The antipath from the Roussel–Rubio lemma for a banister of length three must contain both ends of
the trajectory, or an odd antihole appears. So it runs through the whole trajectory. With the middle
class empty, the trajectory is then the banister of a larger staircase in the complement, which
contradicts strong maximality.

## Main results

* `no_short_antipath_of_long_trajectory`: the third outcome cannot occur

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
/-- An odd antipath `q` between the two interior vertices `c, e` of `R₀` whose interior lies in the
trajectory `r :: w` must contain both `r` and `last`, since otherwise a vertex of `B` or `A` closes
`q` to an odd hole in `Gᶜ`. -/
private theorem trajectory_ends_mem_antipath
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ c e : V} {R₀ x q : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hToutK : ∀ z ∈ d.r :: d.w, z ∉ staircaseVertices A C B R₀)
    (hcint : c ∈ interior R₀) (heint : e ∈ interior R₀)
    (hcd : G.Adj c e)
    (hq : IsAntipathFrom G q c e) (hqodd : Odd (pathLength q))
    (hqinner : ∀ z ∈ interior q, z ∈ d.r :: d.w) :
    d.r ∈ q ∧ d.last ∈ q := by
  classical
  have hStair := hK.1.1
  have hS := hStair.stepConnected
  have hban₀ := hStair.isBanister
  have hrLeft := d.optimal.1.isLeftStar
  have hcStrip : c ∉ A ∪ B ∪ C := hban₀.notMem c (interior_subset hcint)
  have heStrip : e ∉ A ∪ B ∪ C := hban₀.notMem e (interior_subset heint)
  have hqOutside : ∀ z ∈ q, z ∉ A ∪ B ∪ C := by
    intro z hz
    by_cases hzc : z = c
    · simpa [hzc] using hcStrip
    by_cases hze : z = e
    · simpa [hze] using heStrip
    have hzT := hqinner z ((mem_interior_iff_of_pathFrom hq).mpr ⟨hz, hzc, hze⟩)
    exact fun hzS => hToutK z hzT (Or.inr hzS)
  have hq3 : 3 ≤ q.length := three_le_length_of_antipath hq hcd
  have no_strip_closer : ∀ s ∈ A ∪ B ∪ C, (∀ z ∈ interior q, G.Adj z s) → False := by
    intro s hsS hsInt
    have hsq : s ∉ q := fun hsmem => hqOutside s hsmem hsS
    have hcross : ∀ z ∈ q, (Gᶜ.Adj z s ↔ z = c ∨ z = e) := by
      intro z hz
      by_cases hzc : z = c
      · subst z
        exact iff_of_true ((G.compl_adj c s).mpr
          ⟨fun he => hcStrip (he ▸ hsS), hban₀.interior_anticomplete hcint hsS⟩) (Or.inl rfl)
      by_cases hze : z = e
      · subst z
        exact iff_of_true ((G.compl_adj e s).mpr
          ⟨fun he => heStrip (he ▸ hsS), hban₀.interior_anticomplete heint hsS⟩) (Or.inr rfl)
      · have hzint : z ∈ interior q := (mem_interior_iff_of_pathFrom hq).mpr ⟨hz, hzc, hze⟩
        exact iff_of_false (fun hcomp => ((G.compl_adj z s).mp hcomp).2 (hsInt z hzint)) (by tauto)
    exact no_odd_path_closer hG.compl hq hqodd hq3 hsq hcross
  constructor
  · by_contra hrnot
    obtain ⟨b, hbB⟩ := hS.nonempty.2
    refine no_strip_closer b (Or.inl (Or.inr hbB)) fun z hzint => ?_
    have hzw : z ∈ d.w := (List.mem_cons.mp (hqinner z hzint)).resolve_left
      (fun hzr => hrnot (hzr ▸ interior_subset hzint))
    exact d.w_B_complete z hzw b hbB
  · by_contra hsnot
    obtain ⟨a, haA⟩ := hS.nonempty.1
    refine no_strip_closer a (Or.inl (Or.inl haA)) fun z hzint => ?_
    rcases List.mem_cons.mp (hqinner z hzint) with rfl | hzw
    · exact hrLeft.complete a haA
    · exact d.before_last_A_complete z hzw (fun he => hsnot (he ▸ interior_subset hzint)) a haA

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. If the tail has more than one vertex and `R₀` has length three with
interior `c, e`, then there is no odd antipath from `c` to `e` with interior in `r :: w`. -/
theorem no_short_antipath_of_long_trajectory [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hbW : VertexComplete G b₀ {z : V | z ∈ d.w})
    (hra : G.Adj a₀ d.r)
    (hlast : IsRightStar G A C B d.last)
    (hwlong : 1 < d.w.length)
    (hR3 : pathLength R₀ = 3)
    {c e : V} (hinterior : interior R₀ = [c, e])
    {q : List V} (hq : IsAntipathFrom G q c e)
    (hqodd : Odd (pathLength q))
    (hqinner : ∀ z ∈ interior q, z ∈ d.r :: d.w) : False := by
  have := Fintype.ofFinite V
  classical
  have hStair := hK.1.1
  have hS : StepConnected G A C B := hStair.stepConnected
  have hban₀ : IsBanister G A C B a₀ R₀ b₀ := hStair.isBanister
  have hrLeft : IsLeftStar G A C B d.r := d.optimal.1.isLeftStar
  have hRlen : R₀.length = 4 := by
    rw [pathLength.eq_1] at hR3
    have := path_length_pos hban₀.isPathFrom.1
    omega
  have hcint : c ∈ interior R₀ := by rw [hinterior]; simp
  have heint : e ∈ interior R₀ := by rw [hinterior]; simp
  have hcd : G.Adj c e := by
    have hI : IsPathList G (interior R₀) := (isPathFrom_interior hban₀.isPathFrom.1 (by omega)).1
    rw [hinterior] at hI
    simpa using path_adj_succ hI (i := 0) (by simp)
  have hcStrip : c ∉ A ∪ B ∪ C := hban₀.notMem c (interior_subset hcint)
  have heStrip : e ∉ A ∪ B ∪ C := hban₀.notMem e (interior_subset heint)
  have hcAnti : VertexAnticomplete G c (A ∪ B) := fun z hz =>
    hban₀.interior_anticomplete hcint (Or.inl hz)
  have heAnti : VertexAnticomplete G e (A ∪ B) := fun z hz =>
    hban₀.interior_anticomplete heint (Or.inl hz)
  let T : List V := d.r :: d.w
  have hTpath : IsPathFrom Gᶜ T d.r d.last := d.trajectory_antipath
  have hTlen : 3 ≤ pathLength T := by
    simp only [T, pathLength, List.length_cons]
    obtain ⟨k, hk⟩ := d.w_odd
    omega
  have hT2 : 2 ≤ T.length := by rw [pathLength.eq_1] at hTlen; omega
  have hrb₀ : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one d.optimal.1.isPathFrom d.R_length_one
  have hToutK : ∀ z ∈ T, z ∉ staircaseVertices A C B R₀ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · exact leftStar_adj_rightEnd_outside hStair hrLeft hra.ne' hrb₀
    · exact bComplete_adj_left_not_mem_staircase hStair
        (d.w_B_complete z hzw) (d.a₀_complete_w z hzw).symm
  have hcT : c ∉ T := fun h => hToutK c h (Or.inl (interior_subset hcint))
  have heT : e ∉ T := fun h => hToutK e h (Or.inl (interior_subset heint))
  obtain ⟨hrq, hsq⟩ :=
    trajectory_ends_mem_antipath hG hK d hToutK hcint heint hcd hq hqodd hqinner
  have hCempty : C = ∅ :=
    C_eq_empty_of_long_trajectory hG heven hK d hbW hra hlast hwlong
  have hS0 : StepConnected G A (∅ : Set V) B := hCempty ▸ hS
  have hleft0 : IsLeftStar G A (∅ : Set V) B d.r := hCempty ▸ hrLeft
  have hright0 : IsRightStar G A (∅ : Set V) B d.last := hCempty ▸ hlast
  have hTint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B) := by
    intro z hz u hu
    obtain ⟨hzT, hzr, hzl⟩ := (mem_interior_iff_of_pathFrom hTpath).mp hz
    have hzw : z ∈ d.w := (List.mem_cons.mp hzT).resolve_left hzr
    rcases hu with huA | huB
    · exact d.before_last_A_complete z hzw hzl u huA
    · exact d.w_B_complete z hzw u huB
  have hno : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V),
      IsStaircase Gᶜ A' C' B' a' R' b' ∧ (A ∪ B ∪ C) ⊂ (A' ∪ B' ∪ C') :=
    hK.2.resolve_left (by rw [hCempty]; simp)
  have finish : ∀ {u v : V} {Q : List V},
      u ∉ A ∪ B ∪ C → v ∉ A ∪ B ∪ C → u ∉ T → v ∉ T → G.Adj u v →
      VertexAnticomplete G u (A ∪ B) → VertexAnticomplete G v (A ∪ B) →
      IsPathFrom Gᶜ Q u v → Q = u :: (T ++ [v]) → False := by
    intro u v Q huS hvS huT hvT huv huA hvA hQ hQeq
    have hstairs := staircase_compl_of_outer_path G A B u v d.r d.last T Q
      hS0 hleft0 hright0 hTpath hTlen (fun z hz hAB => hToutK z hz (Or.inr (Or.inl hAB))) hTint
      (fun h => huS (Or.inl h)) (fun h => hvS (Or.inl h)) huT hvT huv huA hvA hQ hQeq
    refine hno ⟨B ∪ {u}, ∅, A ∪ {v}, d.r, T, d.last, hstairs, ?_, ?_⟩
    · intro z hz
      rcases hz with (hzA | hzB) | hzC
      · exact Or.inl (Or.inr (Or.inl hzA))
      · exact Or.inl (Or.inl (Or.inl hzB))
      · exact absurd (hCempty ▸ hzC) (Set.notMem_empty z)
    · intro hback
      exact huS (hback (Or.inl (Or.inl (Or.inr rfl))))
  rcases path_orientation_of_inner_subset hTpath hT2 hq hcT heT hqinner hrq hsq with hfwd | hrev
  · exact finish hcStrip heStrip hcT heT hcd hcAnti heAnti hq hfwd
  · exact finish heStrip hcStrip heT hcT hcd.symm heAnti hcAnti (isPathFrom_reverse hq)
      (by rw [hrev]; simp)

end PaperLib.PerfectGraph
