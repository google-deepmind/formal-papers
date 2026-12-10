/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TrajectoryAntipath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Edge cases for trajectories

This file collects three facts used in the trajectory argument: a path of length one is its two
ends, the right end of an optimal banister is not in the trajectory tail, and an early miss of the
right end gives an even antipath.

## Main results

* `early_miss_gives_second_outcome`: an early miss gives the required even antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A named path of length one is the two-element list of its ends. -/
theorem path_eq_pair_of_length_one {G : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hlen : pathLength P = 1) : P = [a, b] := by
  have hPtwo : P.length = 2 := by
    rw [pathLength.eq_1] at hlen
    have hpos := path_length_pos hP.1
    omega
  obtain ⟨p, q, rfl⟩ := length_eq_two hPtwo
  have hp : p = a := Option.some.inj hP.2.1
  have hq : q = b := Option.some.inj hP.2.2
  rw [hp, hq]

omit [DecidableEq V] [Fintype V] in
/-- The right end of an optimal banister cannot occur in the trajectory tail. Otherwise the
right-sequence property at that occurrence supplies a strictly earlier-born banister with the same
right end. -/
theorem optimal_right_end_not_mem_trajectory [Finite V]
    {G : SimpleGraph V} {A C B : Set V} (hS : StepConnected G A C B)
    {x : List V}
    (hx : IsRightSequence G A C B x)
    {a b : V} {R w : List V}
    (hb : IsRightStar G A C B b)
    (hopt : BOptimalBanister G A C B x a R b)
    (htraj : IsTrajectoryOfVertex G A x a (a :: w)) : b ∉ w := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hR, -, hoptmin⟩ := hopt
  have hxnodup := hx.1.1
  have hxanti := hx.2.2
  obtain ⟨i, hi, -, -, habirth, -, hidx⟩ :=
    IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom hS hx hR.isLeftStar htraj
  intro hbw
  obtain ⟨k, hk, hki, hxkb⟩ := hidx b hbw
  have hbanti : VertexAnticomplete G x[k] A := fun z hz => by
    rw [hxkb]
    exact hb.anticomplete z (Or.inl hz)
  obtain ⟨r, Q, hQ, y, hy, hry⟩ := hxanti k hk hbanti
  have hyx : y ∈ x := List.mem_of_mem_take hy
  have hrnc : ¬ VertexComplete G r {z : V | z ∈ x} := fun hrc => hry (hrc y hyx)
  obtain ⟨j, hj, hrbirth⟩ := exists_isBirth hQ.isLeftStar hrnc
  obtain ⟨ell, hell, helly⟩ := List.mem_iff_getElem.mp hy
  have hellk : ell < k := by
    have h := hell
    simp only [List.length_take] at h
    omega
  have hyget : (x.take k)[ell]'hell = x[ell]'(by omega) := List.getElem_take
  have hjle : j ≤ ell := by
    by_contra hn
    have hellj : ell < j := by omega
    obtain ⟨-, -, j', hj', hj'eq, -, hjbefore⟩ := hrbirth
    have hj'j : j' = j := (List.Nodup.getElem_inj_iff hxnodup).mp hj'eq
    subst j'
    have hadj := hjbefore ell hellj
    apply hry
    rw [← helly, hyget]
    exact hadj
  have hji : j < i := lt_of_le_of_lt hjle (lt_of_lt_of_le hellk hki)
  have hQb : IsBanister G A C B r Q b := hxkb ▸ hQ
  exact hoptmin ⟨r, Q, hQb, hrnc, x[j], x[i], hrbirth, habirth, j, i, hj, hi, rfl, rfl, hji⟩

omit [DecidableEq V] [Fintype V] in
/-- Appending `b` to the prefix of `a :: w` ending at its first nonneighbour gives an antipath from
`a` to `b`. -/
private theorem antipath_prefix_concat_right_end
    {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    {w : List V} {last : V} (hanti : IsAntipathFrom G (a :: w) a last)
    (hbnotw : b ∉ w) (k : ℕ) (hk : k < w.length)
    (hbmiss : ¬ G.Adj b w[k])
    (hbprev : ∀ (j : ℕ) (hj : j < k), G.Adj b (w[j]'(by omega))) :
    IsAntipathFrom G (a :: (w.take (k + 1) ++ [b])) a b := by
  let L : List V := a :: w.take (k + 1)
  have hpref₀ := isPathFrom_slice hanti.1 (i := 0) (j := k + 1) (by omega)
    (by simp only [List.length_cons]; omega)
  have hslice : ((a :: w).drop 0).take (k + 1 - 0 + 1) = L := rfl
  have hpref : IsAntipathFrom G L a w[k] := by
    rw [hslice] at hpref₀
    exact hpref₀
  have hb_ne_wk : b ≠ w[k] := fun he => hbnotw (he ▸ List.getElem_mem hk)
  have hbc : Gᶜ.Adj b w[k] := (G.compl_adj b w[k]).2 ⟨hb_ne_wk, hbmiss⟩
  have hbnotL : b ∉ L := fun hmem =>
    (List.mem_cons.mp hmem).elim hab.ne' (fun hwt => hbnotw (List.mem_of_mem_take hwt))
  have hbother : ∀ z ∈ L, z ≠ w[k] → ¬ Gᶜ.Adj b z := by
    intro z hz hzne hcomp
    apply hcomp.2
    rcases List.mem_cons.mp hz with hza | hzt
    · subst z; exact hab.symm
    · obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hzt
      have hjlt : j < k + 1 := by
        have h := hj
        simp only [List.length_take] at h
        omega
      have hjw : j < w.length := by omega
      have hget : (w.take (k + 1))[j]'hj = w[j]'hjw := List.getElem_take
      have hjne : j ≠ k := by
        intro he
        subst j
        exact hzne (hjz.symm.trans hget)
      have hadj : G.Adj b (w[j]'hjw) := hbprev j (by omega)
      rw [← hjz, hget]
      exact hadj
  exact isPathFrom_concat hpref hbc hbnotL hbother

omit [DecidableEq V] [Fintype V] in
/-- A nonadjacent pair in `A` and `B` joins adjacent stars `b` and `a` by a four-vertex antipath.
-/
private theorem antipath_four_through_strip
    {G : SimpleGraph V} {A C B : Set V} (hS : StepConnected G A C B)
    {a b a₁ b₂ : V} (ha : IsLeftStar G A C B a) (hb : IsRightStar G A C B b)
    (hab : G.Adj a b) (ha₁A : a₁ ∈ A) (hb₂B : b₂ ∈ B) (ha₁b₂ : ¬ G.Adj a₁ b₂) :
    IsAntipathFrom G [b, a₁, b₂, a] b a := by
  have hmid : IsPathFrom Gᶜ [a₁, b₂] a₁ b₂ :=
    ⟨isPathList_pair ((G.compl_adj a₁ b₂).2
      ⟨fun he => Set.disjoint_left.mp hS.disjoint.1 ha₁A (he ▸ hb₂B), ha₁b₂⟩), rfl, rfl⟩
  refine isPathFrom_cons_concat hmid
    ((G.compl_adj b a₁).2
      ⟨fun he => hb.notMem (he ▸ Or.inl (Or.inl ha₁A)), hb.anticomplete a₁ (Or.inl ha₁A)⟩)
    ((G.compl_adj a b₂).2
      ⟨fun he => ha.notMem (he ▸ Or.inl (Or.inr hb₂B)), ha.anticomplete b₂ (Or.inl hb₂B)⟩)
    (fun h => h.2 hab.symm) hab.ne' ?_ ?_ ?_ ?_
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact hb.notMem (h ▸ Or.inl (Or.inl ha₁A))
    · exact hb.notMem (h ▸ Or.inl (Or.inr hb₂B))
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ha.notMem (h ▸ Or.inl (Or.inl ha₁A))
    · exact ha.notMem (h ▸ Or.inl (Or.inr hb₂B))
  · intro z hz hza hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz
    · exact hza hz
    · subst z; exact hc.2 (hb.complete b₂ hb₂B)
  · intro z hz hzb hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz
    · subst z; exact hc.2 (ha.complete a₁ ha₁A)
    · exact hzb hz

omit [DecidableEq V] [Fintype V] in
/-- If the right end first misses a trajectory vertex before the terminal
vertex, the required even prefix antipath exists. -/
theorem early_miss_gives_second_outcome [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a b : V} (ha : IsLeftStar G A C B a)
    (hb : IsRightStar G A C B b) (hab : G.Adj a b)
    {w : List V} {last : V}
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hbnotw : b ∉ w)
    (k : ℕ) (hk : k < w.length)
    (hbmiss : ¬ G.Adj b w[k])
    (hbprev : ∀ (j : ℕ) (hj : j < k), G.Adj b (w[j]'(by omega)))
    (hkearly : k + 1 < w.length) :
    Even (k + 1) ∧ IsAntipathList G (a :: (w.take (k + 1) ++ [b])) := by
  have := Fintype.ofFinite V
  classical
  let Q : List V := a :: (w.take (k + 1) ++ [b])
  have hQfrom : IsAntipathFrom G Q a b :=
    antipath_prefix_concat_right_end hab hanti hbnotw k hk hbmiss hbprev
  obtain ⟨a₁, ha₁A⟩ := hS.nonempty.1
  obtain ⟨b₂, hb₂B, ha₁b₂⟩ := exists_right_nonneighbor hS ha₁A
  let S : List V := [b, a₁, b₂, a]
  have hSfrom : IsAntipathFrom G S b a :=
    antipath_four_through_strip hS ha hb hab ha₁A hb₂B ha₁b₂
  let X : Set V := {z : V | z ∈ w.take (k + 1)}
  let Y : Set V := {a₁, b₂}
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun z hzX hzY => by
    have hzout := bComplete_not_mem_strip hS (hwB z (List.mem_of_mem_take hzX))
    simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hzY
    rcases hzY with rfl | rfl
    · exact hzout (Or.inl (Or.inl ha₁A))
    · exact hzout (Or.inl (Or.inr hb₂B))
  have hXYcomp : G.IsCompleteBetween X Y := by
    intro z hzX y hyY
    have hzw : z ∈ w := List.mem_of_mem_take hzX
    have hzneLast : z ≠ last := by
      obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hzX
      have hjlt : j < k + 1 := by simp only [List.length_take] at hj; omega
      intro he
      have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlastW : w.getLast? = some last := by
        have hh := hanti.2.2
        rw [List.getLast?_cons_of_ne_nil hwne] at hh
        exact hh
      have hlastElem : w[w.length - 1]'(by omega) = last :=
        getElem_last_of_getLast? hlastW (by omega)
      have hget : (w.take (k + 1))[j]'hj = w[j]'(by omega) := List.getElem_take
      have heq : w[j]'(by omega) = w[w.length - 1]'(by omega) :=
        hget.symm.trans (hjz.trans (he.trans hlastElem.symm))
      have := (List.Nodup.getElem_inj_iff (List.nodup_cons.mp (path_nodup hanti.1)).2).1 heq
      omega
    simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hyY
    rcases hyY with rfl | rfl
    · exact hbeforeA z hzw hzneLast y ha₁A
    · exact hwB z hzw y hb₂B
  have haX : a ∉ X := fun h =>
    (List.nodup_cons.mp (path_nodup hanti.1)).1 (List.mem_of_mem_take h)
  have hbX : b ∉ X := fun h => hbnotw (List.mem_of_mem_take h)
  have haY : a ∉ Y := by
    intro h
    simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · exact ha.notMem (h ▸ Or.inl (Or.inl ha₁A))
    · exact ha.notMem (h ▸ Or.inl (Or.inr hb₂B))
  have hbY : b ∉ Y := by
    intro h
    simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · exact hb.notMem (h ▸ Or.inl (Or.inl ha₁A))
    · exact hb.notMem (h ▸ Or.inl (Or.inr hb₂B))
  have hQint : ∀ z ∈ interior Q, z ∈ X := by
    intro z hz
    obtain ⟨hzQ, hza, hzb⟩ := (mem_interior_iff_of_pathFrom hQfrom).1 hz
    simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, hza, hzb, false_or,
      or_false] at hzQ
    exact hzQ
  have hSintRev : ∀ z ∈ interior S.reverse, z ∈ Y := by
    intro z hz
    have hrev : interior S.reverse = [b₂, a₁] := rfl
    rw [hrev] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hz.symm
  have hYXcomp : G.IsCompleteBetween Y X := fun _ hy _ hx => (hXYcomp hx hy).symm
  have hsum := even_add_pathLength_of_two_antipaths
    (X := Y) (Y := X) hG hXY.symm hYXcomp hab haY hbY hQfrom hQint
    (isPathFrom_reverse hSfrom) hSintRev
  have hQlen : pathLength Q = k + 2 := by
    simp only [Q, pathLength, List.length_cons, List.length_append, List.length_nil,
      List.length_take]
    omega
  have hSrevLen : pathLength S.reverse = 3 := rfl
  obtain ⟨t, ht⟩ := hsum
  refine ⟨⟨t - 2, ?_⟩, hQfrom.1⟩
  rw [hQlen, hSrevLen] at ht
  omega

end PaperLib.PerfectGraph
