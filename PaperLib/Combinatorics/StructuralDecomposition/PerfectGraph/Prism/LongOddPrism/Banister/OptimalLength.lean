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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar

/-!
# Optimal banisters are edges

The proof that terms of a right-sequence see `a₀` is an induction on the length of the
right-sequence. If an optimal banister `r-R-b₀` had length more than one, it would have length at
least three. Replacing the original banister by it gives a strongly maximal staircase with a shorter
right-sequence, and the induction hypothesis gives a contradiction.

## Main results

* `optimal_banister_length_one`: an optimal banister has length one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem isRightSequence_take {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : IsRightSequence G A C B x) (m : ℕ) :
    IsRightSequence G A C B (x.take m) := by
  classical
  have hsub : ∀ (i : ℕ) (hi : i < (x.take m).length),
      ∃ hi' : i < x.length, (x.take m)[i]'hi = x[i]'hi' ∧ (x.take m).take i = x.take i := by
    intro i hi
    have hlt : i < min m x.length := by rwa [List.length_take] at hi
    refine ⟨by omega, List.getElem_take, ?_⟩
    rw [List.take_take]
    congr 1
    omega
  refine ⟨⟨List.Nodup.sublist (List.take_sublist m x) hx.1.1,
    fun v hv => hx.1.2 v (List.mem_of_mem_take hv)⟩, ?_, ?_⟩
  · intro i hi hA
    obtain ⟨hi', hget, htake⟩ := hsub i hi
    rw [hget] at hA ⊢
    obtain ⟨y, hy, hny⟩ := hx.2.1 i hi' hA
    exact ⟨y, by rw [htake]; exact hy, hny⟩
  · intro i hi hA
    obtain ⟨hi', hget, htake⟩ := hsub i hi
    rw [hget] at hA ⊢
    obtain ⟨r, R, hban, y, hy, hny⟩ := hx.2.2 i hi' hA
    exact ⟨r, R, hban, y, by rw [htake]; exact hy, hny⟩

omit [DecidableEq V] [Fintype V] in
/-- Assume the result for all shorter right-sequences. If `a-R-b₀` is `b₀`-optimal and the birth of
`a` is not the last term of the right-sequence, then `R` has length one. -/
theorem optimal_banister_length_one [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    {a b : V} {R : List V}
    (hopt : BOptimalBanister G A C B x a R b)
    (j : ℕ) (hj : j < x.length) (hbirth : IsBirth G A C B x a (x[j]'hj))
    (hjlast : j + 1 < x.length)
    (hIH : ∀ y : List V, y.length < x.length → IsRightSequence G A C B y →
      ∀ (a' b' : V) (R' : List V), StronglyMaximalStaircase G A C B a' R' b' →
      ∀ v ∈ y, G.Adj v a') :
    pathLength R = 1 := by
  obtain ⟨⟨hStair, hMax⟩, hStrong⟩ := hK
  obtain ⟨-, -, i, hi, hieq, hnon, -⟩ := hbirth
  have hij : i = j := (List.Nodup.getElem_inj_iff hx.1.1).mp hieq
  subst i
  by_contra hne
  have hodd : Odd (pathLength R) :=
    (odd_rungs_and_odd_banister G hG heven A C B hStair.stepConnected a b R hopt.1).2
  have hge : 3 ≤ pathLength R := by
    obtain ⟨k, hk⟩ := hodd
    omega
  -- Replacing the banister keeps the staircase strongly maximal on the same strip.
  have hK' : StronglyMaximalStaircase G A C B a R b :=
    ⟨⟨⟨hStair.stepConnected, hopt.1, hge⟩, hMax⟩, hStrong⟩
  have hylen : (x.take (j + 1)).length < x.length := by
    simp only [List.length_take]
    omega
  have hmem : x[j] ∈ x.take (j + 1) := by
    have hjt : j < (x.take (j + 1)).length := by
      simp only [List.length_take]
      omega
    have hget : (x.take (j + 1))[j]'hjt = x[j] := List.getElem_take
    exact hget ▸ List.getElem_mem hjt
  -- By the induction hypothesis, every term of the shorter sequence is adjacent to `a`.
  exact hnon (hIH (x.take (j + 1)) hylen (isRightSequence_take hx (j + 1)) a b R hK'
    x[j] hmem).symm

end PaperLib.PerfectGraph
