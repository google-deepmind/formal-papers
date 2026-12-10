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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.FinalOddPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.LastIsRightStar
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightEndComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.SecondTrajectory
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.SingleTerm
import Mathlib.Tactic.TypeStar

/-!
# Right-sequences see the left end

For a strongly maximal staircase, every term of a right-sequence is adjacent to the left end `a₀` of
the banister.

## Main results

* `rightSequence_adj_left_end`: every term is adjacent to `a₀`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker.
For a strongly maximal staircase with banister `a₀-R₀-b₀`, every term of a right-sequence is
adjacent to `a₀`. This is statement 13.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem rightSequence_adj_left_end [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (x : List V) (hx : IsRightSequence G A C B x) :
    ∀ v ∈ x, G.Adj v a₀ := by
  have := Fintype.ofFinite V
  classical
  suffices H : ∀ n : ℕ, ∀ (a₀' b₀' : V) (R₀' x' : List V), x'.length = n →
      StronglyMaximalStaircase G A C B a₀' R₀' b₀' → IsRightSequence G A C B x' →
      ∀ v ∈ x', G.Adj v a₀' from
    H x.length a₀ b₀ R₀ x rfl hK hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
    intro a₀ b₀ R₀ x hxlen hK hx
    have hIH : ∀ y : List V, y.length < x.length → IsRightSequence G A C B y →
        ∀ (a' b' : V) (R' : List V), StronglyMaximalStaircase G A C B a' R' b' →
        ∀ v ∈ y, G.Adj v a' := by
      intro y hylen hy a' b' R' hK' v hv
      exact IHn y.length (by omega) a' b' R' y rfl hK' hy v hv
    intro v hv
    by_contra hvbad
    -- Pick the first index `i` of `x` whose term is not adjacent to `a₀`.
    have hex : ∃ k : ℕ, ∃ hk : k < x.length, ¬ G.Adj x[k] a₀ := by
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
      exact ⟨k, hk, by simpa [hkv] using hvbad⟩
    let i : ℕ := Nat.find hex
    obtain ⟨hi, hbad⟩ := Nat.find_spec hex
    have hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀ := by
      intro j hj
      by_contra hn
      exact Nat.find_min hex hj ⟨by omega, hn⟩
    obtain ⟨d⟩ := exists_optimalTrajectoryData
      hG hK4 heven h1br h2br hK hx i hi hprev hbad hIH
    have hbW := right_end_complete_trajectory
      hG hK4 heven h1br h2br hK hx hi hprev d
    obtain ⟨hra, hlast⟩ :=
      left_end_adj_and_last_rightStar
        hG hK4 heven h1br h2br hK hx hi hprev d hbW
    have hwone := trajectory_length_one
      hG heven hK d hbW hra hlast
    obtain ⟨P, hP, hPodd, hPint⟩ :=
      exists_final_odd_path
        hG heven hK d hbW hra hlast hwone
    exact false_of_second_optimal_banister
      hG hK4 heven h1br hK hx d hlast hwone P hP hPodd hPint hIH

end PaperLib.PerfectGraph
