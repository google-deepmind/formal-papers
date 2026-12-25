/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StripEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Separated banisters

Let `a-P-b` and `r-Q-v` be two banisters for the same strip. They are separated if `P` without `a`
and `Q` without `v` share no vertex and have no edge between them. An optimal banister is separated
from every banister whose left end is born earlier. This file shows that separated banisters cannot
be joined only by the edge `bv` when `a-P-b` is the banister of a maximal staircase.

## Main definitions

* `Separated`: separated banisters

## Main results

* `BOptimalBanister.separated`: an optimal banister is separated from the banisters of earlier birth
* `Separated.adj_left_iff`: if `v` sees exactly `b` on `P`, then `a` sees exactly `r` on `Q`
* `MaximalStaircase.false_of_separated`: this is impossible in a maximal staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a b r v : V} {P Q : List V}

/-- The path `P` without its end `a` and the path `Q` without its end `v` share no vertex, and there
is no edge between them. -/
@[expose] def Separated (G : SimpleGraph V) (P : List V) (a : V) (Q : List V) (v : V) : Prop :=
  ∀ p ∈ P, p ≠ a → ∀ q ∈ Q, q ≠ v → p ≠ q ∧ ¬ G.Adj p q

/-- Reversing both paths and exchanging them keeps them separated. -/
theorem Separated.swap (h : Separated G P a Q v) : Separated G Q.reverse v P.reverse a :=
  fun q hq hqv p hp hpa =>
    have hpq := h p (List.mem_reverse.mp hp) hpa q (List.mem_reverse.mp hq) hqv
    ⟨hpq.1.symm, fun hqp => hpq.2 hqp.symm⟩

/-- Separated banisters are disjoint if `A` is nonempty. A common vertex would be `a` or `v`, and
then the first edge of `P` or the last edge of `Q` would join the two parts. -/
theorem Separated.disjoint (h : Separated G P a Q v) (hA : A.Nonempty)
    (hP : IsBanister G A C B a P b) (hQ : IsBanister G A C B r Q v) : ∀ z ∈ P, z ∉ Q := by
  obtain ⟨a₁, ha₁⟩ := hA
  have hav : a ≠ v := fun hav => hQ.isRightStar.anticomplete a₁ (Or.inl ha₁)
    (hav ▸ hP.isLeftStar.complete a₁ ha₁)
  intro z hzP hzQ
  by_cases hza : z = a
  · subst hza
    have hadj := hP.isPathFrom.adj_second
      (hP.isPathFrom.two_le_length_of_ends_ne (hP.ends_ne ⟨a₁, ha₁⟩))
    exact (h _ (List.getElem_mem _) hadj.ne' z hzQ hav).2 hadj.symm
  by_cases hzv : z = v
  · subst hzv
    have hadj := hQ.isPathFrom.adj_penultimate
      (hQ.isPathFrom.two_le_length_of_ends_ne (hQ.ends_ne ⟨a₁, ha₁⟩))
    exact (h z hzP hza _ (List.getElem_mem _) hadj.ne').2 hadj
  · exact (h z hzP hza z hzQ hzv).1 rfl

/-- Let `A` be nonempty, let `e-E-b` be `b`-optimal, and let `a-P-b` and `r-Q-v` be banisters. If
`r` is born before `e`, then `P` and `Q` are separated. Otherwise the two paths contain a banister
from `r` to `b`, against the optimality of `E`. -/
theorem BOptimalBanister.separated {x E : List V} {e : V} {i j : ℕ} (hA : A.Nonempty)
    (hopt : BOptimalBanister G A C B x e E b i) (hP : IsBanister G A C B a P b)
    (hQ : IsBanister G A C B r Q v) (hr : IsBirth G x r j) (hji : j < i) :
    Separated G P a Q v := by
  intro p hp hpa q hq hqv
  by_contra hpq
  have hconn := hP.isPathFrom.connectedSet_sdiff_first.union
    hQ.isPathFrom.connectedSet_sdiff_last <| by
      by_cases hpq' : p = q
      · exact Or.inl ⟨p, ⟨hp, hpa⟩, hpq' ▸ hq, hpq' ▸ hqv⟩
      · exact Or.inr ⟨p, ⟨hp, hpa⟩, q, ⟨hq, hqv⟩, not_not.mp fun h => hpq ⟨hpq', h⟩⟩
  obtain ⟨T, hT, hTmem⟩ := hconn.exists_isPathFrom (Or.inr ⟨hQ.first_mem, hQ.ends_ne hA⟩)
    (Or.inl ⟨hP.last_mem, (hP.ends_ne hA).symm⟩)
  refine absurd (hopt.le_birth r T j ⟨hT, fun z hz => ?_, hQ.isLeftStar, hP.isRightStar,
    fun z hz s hs => ?_⟩ hr) (not_le.mpr hji)
  · exact (hTmem z hz).elim (fun h => hP.notMem z h.1) fun h => hQ.notMem z h.1
  · obtain ⟨hzT, hzr, hzb⟩ := hT.mem_interior_iff.mp hz
    rcases hTmem z hzT with h | h
    · exact hP.interior_anticomplete
        (hP.isPathFrom.mem_interior_iff.mpr ⟨h.1, h.2, hzb⟩) hs
    · exact hQ.interior_anticomplete
        (hQ.isPathFrom.mem_interior_iff.mpr ⟨h.1, hzr, h.2⟩) hs

/-- Let `r-Q-v` be a banister of a step-connected strip in a Berge graph with no even prism, and let
`a` be a left-star outside `Q` that misses `v`. If `a` has a neighbour on `Q` other than `r`, then
the part of `Q` from the last such neighbour to `v` has an odd number of vertices, because it forms
a hole with `a` and a rung. -/
theorem IsBanister.exists_odd_suffix (hG : IsBerge G)
    (heven : ¬ ∃ s t R, IsEvenPrism G s t R)
    (hS : StepConnected G A C B) (hQ : IsBanister G A C B r Q v) (ha : IsLeftStar G A C B a)
    (haQ : a ∉ Q) (hav : ¬ G.Adj a v) (hex : ∃ q ∈ Q, q ≠ r ∧ G.Adj a q) :
    ∃ (S : List V) (q : V), IsPathFrom G S q v ∧ (∀ y ∈ S, y ∈ Q) ∧ (∀ y ∈ S, (G.Adj a y ↔ y = q)) ∧
      Odd S.length := by
  obtain ⟨S, q, hSQ, hrS, hS', haS⟩ := hQ.isPathFrom.exists_suffix_from_last_of_ne hex
  refine ⟨S, q, hS', fun _ hy => hSQ.subset hy, haS, ?_⟩
  obtain ⟨a₁, ha₁⟩ := hS.left_nonempty
  obtain ⟨c, U, d, hU, ha₁U⟩ := hS.exists_rung a₁ (Or.inl (Or.inl ha₁))
  obtain rfl : a₁ = c := hU.eq_left a₁ ha₁U ha₁
  have haU : a ∉ U := fun h => ha.notMem (hU.mem_strip a h)
  have hU' : IsPathFrom G (a :: U) a d := hU.isPathFrom.cons (ha.complete a₁ ha₁) haU
    fun x hx hxa h => ha.anticomplete x (hU.mem_right_or_middle hx hxa) h
  have had : a ≠ d := fun h => haU (h ▸ hU.last_mem)
  have hS2 := hS'.two_le_length_of_ends_ne fun h => hav <| (haS v hS'.ends_mem.2).mpr h.symm
  have hU1 := List.length_pos_of_mem ha₁U
  have hsum := even_length_add_of_ends_joined hG hU' hS' (List.forall_mem_cons.mpr
      ⟨fun h => haQ (hSQ.subset h), fun x hx h => hQ.notMem x (hSQ.subset h) (hU.mem_strip x hx)⟩)
    (List.forall_mem_cons.mpr ⟨fun y hy => by simp [haS y hy, had], fun x hx y hy => by
      have hxa : x ≠ a := fun h => haU (h ▸ hx)
      rw [G.adj_comm, hQ.adj_rung_iff hU y (hSQ.subset hy) x hx]
      simp [hxa, ne_of_mem_of_not_mem hy hrS, and_comm]⟩) (by simp only [List.length_cons]; omega)
  have hUodd := (odd_rungs_and_odd_banister G hG heven A C B hS r v Q hQ).1 _ _ _ hU
  have hUlen := hU.isPathFrom.isPathList.length_eq_pathLength_add_one
  simp only [List.length_cons] at hsum
  grind

/-- Let `a-P-b` and `r-Q-v` be separated banisters in a Berge graph with no even prism. If `v` sees
exactly `b` on `P`, then `a` sees exactly `r` on `Q`. -/
theorem Separated.adj_left_iff (hG : IsBerge G)
    (heven : ¬ ∃ s t R, IsEvenPrism G s t R)
    (hS : StepConnected G A C B) (hP : IsBanister G A C B a P b) (hQ : IsBanister G A C B r Q v)
    (hsep : Separated G P a Q v) (hv : ∀ z ∈ P, (G.Adj z v ↔ z = b)) :
    ∀ z ∈ Q, (G.Adj a z ↔ z = r) := by
  obtain ⟨a₁, ha₁⟩ := hS.left_nonempty
  have hdisj := hsep.disjoint ⟨a₁, ha₁⟩ hP hQ
  have hab := hP.ends_ne ⟨a₁, ha₁⟩
  have haP := hP.first_mem
  have hvQ := hQ.last_mem
  have hP2 := hP.isPathFrom.two_le_length_of_ends_ne hab
  have hQ2 := hQ.isPathFrom.two_le_length_of_ends_ne (hQ.ends_ne ⟨a₁, ha₁⟩)
  have hPodd := (odd_rungs_and_odd_banister G hG heven A C B hS a b P hP).2
  have hQodd := (odd_rungs_and_odd_banister G hG heven A C B hS r v Q hQ).2
  -- the edges between `P` and `Q` that do not meet `a`
  have hcross : ∀ x ∈ P, x ≠ a → ∀ y ∈ Q, (G.Adj x y ↔ x = b ∧ y = v) := by
    intro x hx hxa y hy
    by_cases hyv : y = v
    · rw [hyv, hv x hx, and_iff_left rfl]
    · exact iff_of_false (hsep x hx hxa y hy hyv).2 fun h => hyv h.2
  -- the part of `Q` after a neighbour of `a` other than `r` would form an odd hole with `P`
  have honly : ∀ z ∈ Q, G.Adj a z → z = r := by
    intro z hz haz
    by_contra hzr
    obtain ⟨S, q, hS', hsub, haS, hSodd⟩ := hQ.exists_odd_suffix hG heven hS hP.isLeftStar
      (hdisj a haP) (fun h => hab ((hv a haP).mp h)) ⟨z, hz, hzr, haz⟩
    have hPlen := hP.isPathFrom.isPathList.length_eq_pathLength_add_one
    have hS2 := hS'.two_le_length_of_ends_ne fun h => hab <| (hv a haP).mp <|
      (haS v hS'.ends_mem.2).mpr h.symm
    have hsum := even_length_add_of_ends_joined hG hP.isPathFrom hS'
      (fun x hx h => hdisj x hx (hsub x h)) (fun x hx y hy => by
        by_cases hxa : x = a
        · simp [hxa, haS y hy, hab]
        · simp [hxa, hcross x hx hxa y (hsub y hy)]) (by omega)
    grind
  -- if `a` saw nothing on `Q`, then `P` and `a₁-Q` would give an odd hole
  have hsome : ∃ z ∈ Q, G.Adj a z := by
    by_contra! hn
    have ha₁Q : a₁ ∉ Q := fun h => hQ.notMem a₁ h (Or.inl (Or.inl ha₁))
    have ha₁v : a₁ ≠ v := fun h => ha₁Q (h ▸ hvQ)
    have ha₁P : a₁ ∉ P := fun h => hP.notMem a₁ h (Or.inl (Or.inl ha₁))
    have h₁ := even_length_add_of_ends_joined hG hP.isPathFrom
      (hQ.isPathFrom.cons_of_seesOnly ⟨ha₁Q, fun x hx => hQ.adj_left_iff ha₁ hx⟩)
      (fun x hx h => (List.mem_cons.mp h).elim (fun h => ha₁P (h ▸ hx)) (hdisj x hx))
      (fun x hx => List.forall_mem_cons.mpr ⟨by
        rw [G.adj_comm, hP.adj_left_iff ha₁ hx]
        simp [ha₁v], fun y hy => by
        have hya₁ : y ≠ a₁ := fun h => ha₁Q (h ▸ hy)
        by_cases hxa : x = a
        · simp [hxa, hn y hy, hya₁, hab]
        · simp [hxa, hcross x hx hxa y hy]⟩) (by simp only [List.length_cons]; omega)
    have := hP.isPathFrom.isPathList.length_eq_pathLength_add_one
    have := hQ.isPathFrom.isPathList.length_eq_pathLength_add_one
    simp only [List.length_cons] at h₁
    grind
  obtain ⟨z, hz, haz⟩ := hsome
  exact fun y hy => ⟨honly y hy, fun h => h ▸ honly z hz haz ▸ haz⟩

/-- Let `a-P-b` be the banister of a maximal staircase in a Berge graph with no even prism, and let
`r-Q-v` be a banister for the same strip that is separated from `P`. Then `v` does not see exactly
`b` on `P`. Otherwise `Q` could be added to the strip as a new rung. -/
theorem MaximalStaircase.false_of_separated (hG : IsBerge G)
    (heven : ¬ ∃ s t R, IsEvenPrism G s t R)
    (hK : MaximalStaircase G A C B a P b) (hQ : IsBanister G A C B r Q v)
    (hsep : Separated G P a Q v) (hv : ∀ z ∈ P, (G.Adj z v ↔ z = b)) : False := by
  have hS := hK.stepConnected
  have hP := hK.isBanister
  obtain ⟨a₁, ha₁⟩ := hS.left_nonempty
  obtain ⟨c, R, d, hR, -⟩ := hS.exists_rung a₁ (Or.inl (Or.inl ha₁))
  have hab := hP.ends_ne ⟨a₁, ha₁⟩
  have hdisj := hsep.disjoint ⟨a₁, ha₁⟩ hP hQ
  refine hK.false_of_new_rung hR hQ.isPathFrom (hQ.ends_ne ⟨a₁, ha₁⟩)
    (fun x hx h => absurd h (hQ.notMem x hx)) hQ.first_mem (hQ.notMem r hQ.first_mem)
    (fun x hx h => hQ.notMem x hx (hR.mem_strip x h)) (hQ.adj_rung_iff hR)
    fun x hx _ => ⟨fun hxP => hdisj x hxP hx, fun y hy => ?_⟩
  by_cases hya : y = a
  · rw [hya, G.adj_comm, hsep.adj_left_iff hG heven hS hP hQ hv x hx]
    simp [hab]
  by_cases hxv : x = v
  · rw [hxv, G.adj_comm, hv y hy]
    simp [hya]
  · exact iff_of_false (fun h => (hsep y hy hya x hx hxv).2 h.symm) (by simp [hya, hxv])

/-! ### Examples -/

/-- In the path `0-1-2`, the edge `1-0` without `1` and the edge `1-2` without `1` are separated. -/
example : Separated (SimpleGraph.pathGraph 3) [1, 0] 1 [1, 2] 1 := by
  unfold Separated
  decide

end PaperLib.PerfectGraph
