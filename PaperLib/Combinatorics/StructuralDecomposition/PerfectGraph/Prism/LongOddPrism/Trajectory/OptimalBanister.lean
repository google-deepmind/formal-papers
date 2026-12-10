/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.CompleteInteriorVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.EarlyMiss
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.LastSeesLeft
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.NoCompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.SingleTailVertex
import Mathlib.Tactic.TypeStar

/-!
# Trajectories of optimal banisters

Let `a-R-b` be a `b`-optimal banister for a strongly maximal staircase, and let `a-w₁-⋯-wₙ` be the
trajectory of `a`. Then `n` is odd, and either `b` is the only vertex of `R` complete to the
trajectory, or `R` has length one and an even initial piece of the trajectory followed by `b` is an
antipath.

## Main results

* `trajectoryConclusion_of_optimal_banister`: the conclusion for an optimal banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- One step of the strong induction on the length of the right-sequence. -/
private theorem trajectoryConclusion_step [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    {y : List V} (hy : IsRightSequence G A C B y)
    {d : V} (hd : IsRightStar G A C B d)
    {c : V} {P : List V} (hP : BOptimalBanister G A C B y c P d)
    {z : List V} (hz : IsTrajectoryOfVertex G A y c (c :: z))
    (hIH : ∀ (q : List V), q.length < y.length →
      IsRightSequence G A C B q →
      ∀ (d' : V), IsRightStar G A C B d' →
      ∀ (c' : V) (Q : List V), BOptimalBanister G A C B q c' Q d' →
      ∀ (z' : List V), IsTrajectoryOfVertex G A q c' (c' :: z') →
        TrajectoryConclusion G c' Q d' z') :
    TrajectoryConclusion G c P d z := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hodd : Odd z.length := trajectory_tail_odd hG hS hy hP.1.isLeftStar hz
  obtain ⟨_, _, j, hj, _, hantiData, _⟩ :=
    IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom hS hy hP.1.isLeftStar hz
  let last : V := y[j]'hj
  have hanti : IsAntipathFrom G (c :: z) c last := hantiData
  have hbeforeA : ∀ u ∈ z, u ≠ last → VertexComplete G u A :=
    trajectory_before_last_left_complete hz hanti
  have hzB : ∀ u ∈ z, VertexComplete G u B :=
    trajectory_tail_right_complete hS hy hP.1.isLeftStar hz
  have hdnotz : d ∉ z := optimal_right_end_not_mem_trajectory hS hy hd hP hz
  have hzpos : 0 < z.length := by obtain ⟨k, hk⟩ := hodd; omega
  have hz_ne : z ≠ [] := List.ne_nil_of_length_pos hzpos
  have hlastZ : z.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hz_ne] at h
    exact h
  obtain ⟨aMiss, haMissA, hlastMiss⟩ := trajectory_last_misses_left hz hanti
  by_cases hAnb : ∃ u ∈ A, G.Adj last u
  · exact trajectoryConclusion_of_last_has_left_neighbour hG heven hK hP.1 hanti hodd hbeforeA
      hzB hdnotz hAnb ⟨aMiss, haMissA, hlastMiss⟩
  · push Not at hAnb
    have hlastAntiA : VertexAnticomplete G last A := fun u hu => hAnb u hu
    have hlastB : VertexComplete G last B := hzB last (mem_of_getLast?_eq_some hlastZ)
    have hlastStar : IsRightStar G A C B last := by
      by_cases heq : last = b₀
      · exact heq ▸ hKstair.isBanister.isRightStar
      · have hout : last ∉ staircaseVertices A C B R₀ :=
          bComplete_not_mem_staircase hKstair hlastB heq
        rcases bComplete_rightStar_or_major hG hK4 heven h1br hK.1 hout hlastB with hs | hm
        · exact hs
        · obtain ⟨u, huA, hlu⟩ := hm.exists_adj_left
          exact absurd hlu (hlastAntiA u huA)
    by_cases hzone : z.length = 1
    · exact trajectoryConclusion_of_length_one hG heven hK hy hd hlastStar hP
        hz hIH hanti hzone
    · have hzlong : 1 < z.length := by obtain ⟨ko, hko⟩ := hodd; omega
      by_cases hother : ∃ r ∈ P, r ≠ d ∧ VertexComplete G r {u : V | u ∈ z}
      · exact (false_of_complete_vertex_off_right_end hG heven hK hP.1 hanti hodd hzlong
          hbeforeA hzB hdnotz hlastStar hother).elim
      · push Not at hother
        by_cases hdW : VertexComplete G d {u : V | u ∈ z}
        · exact ⟨hodd, Or.inl fun r hr =>
            ⟨fun hc => by by_contra hne; exact hother r hr hne hc, fun h => h ▸ hdW⟩⟩
        · refine trajectoryConclusion_of_no_complete_vertex hG heven hK hy hd hP
            hz hanti hodd hzlong hbeforeA hzB hdnotz hlastStar ?_
          intro r hr hc
          exact if hrd : r = d then hdW (hrd ▸ hc) else hother r hr hrd hc

omit [DecidableEq V] [Fintype V] in
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be strongly maximal, let `x` be a right-sequence, let `b` be a right star with a
`b`-optimal banister `a-R-b`, and let `a :: w` be the trajectory of `a`. Then `w` has odd length,
and either `b` is the only vertex of `R` complete to `w`, or `R` has length one and `a :: (w.take m
++ [b])` is an antipath for some even `m` with `1 ≤ m < w.length`. This is statement 13.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem trajectoryConclusion_of_optimal_banister [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (x : List V) (hx : IsRightSequence G A C B x)
    (b : V) (hb : IsRightStar G A C B b)
    (a : V) (R : List V) (hopt : BOptimalBanister G A C B x a R b)
    (w : List V) (htraj : IsTrajectoryOfVertex G A x a (a :: w)) :
    Odd w.length ∧
      ((∀ r ∈ R, (VertexComplete G r {u : V | u ∈ w} ↔ r = b)) ∨
        (pathLength R = 1 ∧
          ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < w.length ∧
            IsAntipathList G (a :: (w.take m ++ [b])))) := by
  have claim : ∀ n : ℕ, ∀ (y : List V), y.length = n →
      IsRightSequence G A C B y →
      ∀ (d : V), IsRightStar G A C B d →
      ∀ (c : V) (P : List V), BOptimalBanister G A C B y c P d →
      ∀ (z : List V), IsTrajectoryOfVertex G A y c (c :: z) →
        TrajectoryConclusion G c P d z := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hylen hy d hd c P hP z hz
      exact trajectoryConclusion_step hG hK4 heven h1br hK hy hd hP hz
        fun q hq => ih q.length (by omega) q rfl
  exact claim x.length x rfl hx b hb a R hopt w htraj

end PaperLib.PerfectGraph
