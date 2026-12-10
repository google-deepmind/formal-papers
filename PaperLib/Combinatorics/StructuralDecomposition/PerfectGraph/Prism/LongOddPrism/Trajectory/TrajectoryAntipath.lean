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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import Mathlib.Tactic.TypeStar

/-!
# Trajectories are antipaths

The trajectory of a left star is defined by recursive predecessor conditions. This file shows that
these conditions determine a unique antipath, and proves the basic facts about it, including that
its tail has odd length.

## Main definitions

* `TrajectoryConclusion`: the conclusion of the trajectory theorem

## Main results

* `IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom`: a trajectory is the canonical antipath
* `trajectory_tail_odd`: the tail of a trajectory has odd length

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The tail `w` has odd length, and either `b` is the only vertex of `R` complete to `w`, or `R`
has length one and `a :: (w.take m ++ [b])` is an antipath for some even `m` with `1 ≤ m <
w.length`. -/
@[expose] def TrajectoryConclusion (G : SimpleGraph V) (a : V) (R : List V) (b : V)
    (w : List V) : Prop :=
  Odd w.length ∧
    ((∀ r ∈ R, (VertexComplete G r {u : V | u ∈ w} ↔ r = b)) ∨
      (pathLength R = 1 ∧
        ∃ m : ℕ, Even m ∧ 1 ≤ m ∧ m < w.length ∧
          IsAntipathList G (a :: (w.take m ++ [b]))))

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of a rung of a strip lies in `A ∪ B ∪ C`. -/
theorem IsRungOfStrip.mem_strip {G : SimpleGraph V} {A C B : Set V}
    {a b : V} {R : List V} (hR : IsRungOfStrip G A C B a R b) :
    ∀ z ∈ R, z ∈ A ∪ B ∪ C := by
  classical
  intro z hz
  by_cases hza : z = a
  · exact Or.inl (Or.inl (hza ▸ hR.left_mem))
  by_cases hzb : z = b
  · exact Or.inl (Or.inr (hzb ▸ hR.right_mem))
  exact Or.inr (hR.interior_mem z ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩))

omit [Fintype V] [DecidableEq V] in
/-- The earliest earlier non-neighbour of a term of a right-sequence is unique. -/
private theorem predecessor_unique {G : SimpleGraph V} {x : List V} {u p q : V}
    (hx : x.Nodup) (hp : Predecessor G x u p) (hq : Predecessor G x u q) :
    p = q := by
  obtain ⟨i, hi, hiu, h, hh, hhp, hn, hmin⟩ := hp
  obtain ⟨i', hi', hiu', h', hh', h'hq, hn', hmin'⟩ := hq
  have hii : i = i' := (List.Nodup.getElem_inj_iff hx).mp (hiu.trans hiu'.symm)
  subst i'
  have hhh : h = h' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hn (hmin' h hlt)
    · exact hn' (hmin h' hgt)
  subst h'
  exact hhp.symm.trans h'hq

omit [Fintype V] [DecidableEq V] in
/-- Removing the first term of a nontrivial trajectory leaves the trajectory of its predecessor. -/
private theorem trajectoryOfIndex_tail
    {G : SimpleGraph V} {A : Set V} {x : List V} {i : ℕ} {w : List V}
    (hx : x.Nodup) (hi : i < x.length) (hw : IsTrajectoryOfIndex G A x i w)
    (hlen : 2 ≤ w.length) :
    ∃ (h : ℕ) (hh : h < x.length), h < i ∧
      Predecessor G x x[i] x[h] ∧ IsTrajectoryOfIndex G A x h w.tail := by
  obtain ⟨⟨hw1, hhead⟩, hlast, hstepAll⟩ := hw
  have hpos : 0 < w.length := by omega
  obtain ⟨-, ii, hii, hiiw, h, hh, hhp, hnon, hmin⟩ := hstepAll 0 (by omega)
  have hw0 : w[0]'hpos = x[i]'hi := by
    rw [List.getElem?_eq_getElem hi] at hhead
    exact getElem_zero_of_head? hhead hpos
  have hii_eq : ii = i := (List.Nodup.getElem_inj_iff hx).mp (hiiw.trans hw0)
  subst ii
  have hhx : h < x.length := lt_trans hh hi
  refine ⟨h, hhx, hh, ⟨i, hi, rfl, h, hh, rfl, hnon, hmin⟩, ?_⟩
  have htailpos : 1 ≤ w.tail.length := by rw [List.length_tail]; omega
  refine ⟨⟨htailpos, ?_⟩, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hhx,
      List.getElem_tail]
    exact congrArg some hhp.symm
  · obtain ⟨u, hu, a, ha, hna⟩ := hlast
    refine ⟨u, ?_, a, ha, hna⟩
    cases w with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons y ys =>
      cases ys with
      | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons z zs =>
        rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hu
        exact hu
  · intro j hj
    have hj' : (j + 1) + 1 < w.length := by rw [List.length_tail] at hj; omega
    simpa only [List.getElem_tail] using hstepAll (j + 1) hj'

omit [Fintype V] [DecidableEq V] in
/-- A trajectory ending immediately at a term which is not `A`-complete has one vertex. -/
private theorem trajectoryOfIndex_length_one_of_not_complete
    {G : SimpleGraph V} {A : Set V} {x : List V} {i : ℕ} {w : List V}
    (hi : i < x.length) (hw : IsTrajectoryOfIndex G A x i w)
    (hn : ¬ VertexComplete G x[i] A) : w.length = 1 := by
  obtain ⟨⟨hw1, hhead⟩, -, hstepAll⟩ := hw
  have hpos : 0 < w.length := by omega
  by_contra hne
  have hc := (hstepAll 0 (by omega)).1
  have hw0 : w[0]'hpos = x[i]'hi := by
    rw [List.getElem?_eq_getElem hi] at hhead
    exact getElem_zero_of_head? hhead hpos
  exact hn (hw0 ▸ hc)

omit [DecidableEq V] [Fintype V] in
/-- The recursive conditions in `IsTrajectoryOfIndex` determine its list uniquely. -/
private theorem trajectoryOfIndex_unique
    {G : SimpleGraph V} {A : Set V} {x : List V} (hxnodup : x.Nodup) :
    ∀ (i : ℕ) (_hi : i < x.length) (p q : List V),
      IsTrajectoryOfIndex G A x i p → IsTrajectoryOfIndex G A x i q → p = q := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi p q hp hq
    by_cases hc : VertexComplete G x[i] A
    · have hge2 : ∀ r : List V, IsTrajectoryOfIndex G A x i r → 2 ≤ r.length := by
        intro r hr
        by_contra hn
        obtain ⟨⟨hr1, hrhead⟩, ⟨u, hu, a, ha, hna⟩, -⟩ := hr
        have hlen1 : r.length = 1 := by omega
        rw [List.getElem?_eq_getElem hi] at hrhead
        have h0 := getElem_zero_of_head? hrhead (by omega)
        have hlast : r[0]'(by omega) = u := by
          have h := getElem_last_of_getLast? hu (by omega)
          exact (getElem_congr rfl (by omega) (by omega)).trans h
        exact hna (hlast ▸ h0.symm ▸ hc a ha)
      obtain ⟨j, hj, hji, hpj, hpt⟩ := trajectoryOfIndex_tail hxnodup hi hp (hge2 p hp)
      obtain ⟨k, hk, hki, hqk, hqt⟩ := trajectoryOfIndex_tail hxnodup hi hq (hge2 q hq)
      have hjk : j = k :=
        (List.Nodup.getElem_inj_iff hxnodup).mp (predecessor_unique hxnodup hpj hqk)
      subst k
      have htails : p.tail = q.tail := IH j hji hj p.tail q.tail hpt hqt
      have hphead : p.head? = some x[i] := by rw [← List.getElem?_eq_getElem hi]; exact hp.1.2
      have hqhead : q.head? = some x[i] := by rw [← List.getElem?_eq_getElem hi]; exact hq.1.2
      cases p with
      | nil => simp at hphead
      | cons pu pt =>
        cases q with
        | nil => simp at hqhead
        | cons qu qt =>
          simp only [List.head?_cons, Option.some.injEq] at hphead hqhead
          simp only [List.tail_cons] at htails
          rw [hphead, hqhead, htails]
    · obtain ⟨pu, rfl⟩ := List.length_eq_one_iff.mp
        (trajectoryOfIndex_length_one_of_not_complete hi hp hc)
      obtain ⟨qu, rfl⟩ := List.length_eq_one_iff.mp
        (trajectoryOfIndex_length_one_of_not_complete hi hq hc)
      have heq : pu = qu := Option.some.inj (hp.1.2.trans hq.1.2.symm)
      rw [heq]

omit [DecidableEq V] [Fintype V] in
/-- The trajectory of a general vertex is unique. -/
private theorem trajectoryOfVertex_unique
    {G : SimpleGraph V} {A : Set V} {x : List V} {a : V} {p q : List V}
    (hxnodup : x.Nodup)
    (hp : IsTrajectoryOfVertex G A x a p)
    (hq : IsTrajectoryOfVertex G A x a q) : p = q := by
  obtain ⟨-, i, hi, wi, hfirsti, hwi, rfl⟩ := hp
  obtain ⟨-, j, hj, wj, hfirstj, hwj, rfl⟩ := hq
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfirsti.1 (hfirstj.2 i hlt)
    · exact hfirstj.1 (hfirsti.2 j hgt)
  subst j
  rw [trajectoryOfIndex_unique hxnodup i hi wi wj hwi hwj]

omit [DecidableEq V] [Fintype V] in
/-- Let `a :: w` be the trajectory of a left-star `a` for a right-sequence `x` of a step-connected
strip. Then `a :: w` is an antipath from `a` to some term of `x`, and every vertex of `w` is a term
of `x` that occurs no later than the birth of `a`. -/
theorem IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {x : List V} {a : V} {w : List V}
    (hS : StepConnected G A C B) (hx : IsRightSequence G A C B x)
    (ha : IsLeftStar G A C B a)
    (htraj : IsTrajectoryOfVertex G A x a (a :: w)) :
    ∃ (i : ℕ) (hi : i < x.length) (j : ℕ) (hj : j < x.length),
      IsBirth G A C B x a x[i] ∧
      IsAntipathFrom G (a :: w) a x[j] ∧
      (∀ z ∈ w, ∃ (k : ℕ) (hk : k < x.length), k ≤ i ∧ x[k] = z) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨-, -, hanc⟩, -⟩ := id htraj
  obtain ⟨wc, i, hi, j, hj, hcanonical, hbirth, hanti, hidx⟩ :=
    exists_isTrajectoryOfVertex_of_isLeftStar hS hx ha hanc
  have heq : a :: w = a :: wc := trajectoryOfVertex_unique hx.1.1 htraj hcanonical
  have hww : w = wc := (List.cons.inj heq).2
  subst wc
  exact ⟨i, hi, j, hj, hbirth, hanti, hidx⟩

omit [Fintype V] [DecidableEq V] in
/-- Every vertex of the left class of a step-connected strip has a non-neighbour in its right class.
-/
theorem exists_right_nonneighbor
    {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨⟨hdAB, -, -⟩, -, -, hinstep, -⟩ := hS
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ := hinstep a (Or.inl (Or.inl ha))
  obtain ⟨hr₁, hr₂, -, hcross⟩ := hstep
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
    Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  rcases hmem with hmem | hmem
  · refine ⟨b₂, hr₂.right_mem, fun hadj => ?_⟩
    rcases (hcross a hmem b₂ (isPathFrom_ends_mem hr₂.isPathFrom).2).mp hadj with
      ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hne a₂ hr₂.left_mem b₂ hr₂.right_mem h2.symm
    · exact hne a ha b₁ hr₁.right_mem h1
  · refine ⟨b₁, hr₁.right_mem, fun hadj => ?_⟩
    rcases (hcross b₁ (isPathFrom_ends_mem hr₁.isPathFrom).2 a hmem).mp hadj.symm with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hne a₁ hr₁.left_mem b₁ hr₁.right_mem h1.symm
    · exact hne a ha b₂ hr₂.right_mem h2

omit [DecidableEq V] [Fintype V] in
/-- A prescribed vertex of `A` can be used as the left end of the first rung of a step. -/
theorem exists_step_with_left_end
    {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {a : V} (ha : a ∈ A) :
    ∃ (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a R₁ b₁ a₂ R₂ b₂ := by
  classical
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hm⟩ := hS.exists_step a (Or.inl (Or.inl ha))
  rcases hm with hm | hm
  · have haa₁ : a = a₁ := hs.rung₁.eq_left a hm ha
    subst a₁
    exact ⟨R₁, b₁, a₂, R₂, b₂, hs⟩
  · have haa₂ : a = a₂ := hs.rung₂.eq_left a hm ha
    subst a₂
    refine ⟨R₂, b₂, a₁, R₁, b₁, hs.rung₂, hs.rung₁, fun z hz₂ hz₁ => hs.disjoint z hz₁ hz₂, ?_⟩
    intro z hz₂ y hy₁
    rw [G.adj_comm, hs.adj_iff y hy₁ z hz₂]
    tauto

omit [Fintype V] [DecidableEq V] in
/-- If the trajectory `a :: w` of `a` is an antipath from `a` to `last`, then `last` has a
nonneighbour in `A`. -/
theorem trajectory_last_misses_left
    {G : SimpleGraph V} {A : Set V} {x : List V} {a last : V} {w : List V}
    (htraj : IsTrajectoryOfVertex G A x a (a :: w))
    (hanti : IsAntipathFrom G (a :: w) a last) :
    ∃ a₁ ∈ A, ¬ G.Adj last a₁ := by
  obtain ⟨-, ti, -, wt, -, hwt, hshape⟩ := htraj
  have hwtw : wt = w := (List.cons.inj hshape).2.symm
  subst wt
  have hwpos : 0 < w.length := by have := hwt.1.1; omega
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hwpos
  have hlast : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  obtain ⟨u, hu, a₁, ha₁, hnon⟩ := hwt.2.1
  have hulast : u = last := Option.some.inj (hu.symm.trans hlast)
  exact ⟨a₁, ha₁, hulast ▸ hnon⟩

omit [Fintype V] [DecidableEq V] in
/-- Every nonterminal tail vertex of a trajectory is complete to the left class. -/
theorem trajectory_before_last_left_complete
    {G : SimpleGraph V} {A : Set V} {x : List V} {a last : V} {w : List V}
    (htraj : IsTrajectoryOfVertex G A x a (a :: w))
    (hanti : IsAntipathFrom G (a :: w) a last) :
    ∀ z ∈ w, z ≠ last → VertexComplete G z A := by
  obtain ⟨-, ti, -, wt, -, hwt, hshape⟩ := htraj
  have hwtw : wt = w := (List.cons.inj hshape).2.symm
  subst wt
  have hwpos : 0 < w.length := by have := hwt.1.1; omega
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hwpos
  have hlastW : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  intro z hz hzne
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
  have hklast : k ≠ w.length - 1 := by
    intro heq
    have hlastElem : w[w.length - 1]'(by omega) = last := getElem_last_of_getLast? hlastW hwpos
    subst k
    exact hzne (hkz.symm.trans hlastElem)
  exact hkz ▸ (hwt.2.2 k (by omega)).1

omit [DecidableEq V] [Fintype V] in
/-- Every tail vertex of a right-sequence trajectory is complete to the right class of the strip. -/
theorem trajectory_tail_right_complete [Finite V]
    {G : SimpleGraph V} {A C B : Set V} (hS : StepConnected G A C B)
    {x : List V} (hx : IsRightSequence G A C B x)
    {a : V} (ha : IsLeftStar G A C B a)
    {w : List V}
    (htraj : IsTrajectoryOfVertex G A x a (a :: w)) :
    ∀ z ∈ w, VertexComplete G z B := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, _, _, _, -, -, hidx⟩ :=
    IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom hS hx ha htraj
  intro z hz
  obtain ⟨k, hk, -, hkz⟩ := hidx z hz
  exact hkz ▸ hx.1.2 x[k] (List.getElem_mem hk)

omit [DecidableEq V] [Fintype V] in
/-- In a Berge graph, the tail of the trajectory of a left star has odd length. The cycle
`b₁-a-w₁-⋯-wₙ-a₂-b₁` is an antihole. -/
theorem trajectory_tail_odd [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} (hS : StepConnected G A C B)
    {x : List V} (hx : IsRightSequence G A C B x)
    {a : V} (ha : IsLeftStar G A C B a)
    {w : List V} (htraj : IsTrajectoryOfVertex G A x a (a :: w)) :
    Odd w.length := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, j, _, -, hanti, -⟩ :=
    IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom hS hx ha htraj
  let last : V := x[j]
  have hanti' : IsAntipathFrom G (a :: w) a last := hanti
  have hwpos : 0 < w.length := by
    obtain ⟨_, _, _, wt, _, hwt, hshape⟩ := htraj
    have hwtw : wt = w := (List.cons.inj hshape).2.symm
    have hlen : 1 ≤ wt.length := hwt.1.1
    rw [hwtw] at hlen
    omega
  have hwne : w ≠ [] := List.ne_nil_of_length_pos hwpos
  have hlastW : w.getLast? = some last := by
    have h := hanti'.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  obtain ⟨a₂, ha₂A, hlasta₂⟩ := trajectory_last_misses_left htraj hanti'
  have hbeforeA := trajectory_before_last_left_complete htraj hanti'
  have hwB := trajectory_tail_right_complete hS hx ha htraj
  obtain ⟨b₁, hb₁B, ha₂b₁⟩ := exists_right_nonneighbor hS ha₂A
  have ha₂_ne_b₁ : a₂ ≠ b₁ := fun heq => Set.disjoint_left.mp hS.disjoint.1 ha₂A (heq ▸ hb₁B)
  have hR : IsPathFrom Gᶜ [a₂, b₁] a₂ b₁ :=
    ⟨isPathList_pair ((G.compl_adj a₂ b₁).mpr ⟨ha₂_ne_b₁, ha₂b₁⟩), rfl, rfl⟩
  have hQout : ∀ z ∈ a :: w, z ∉ A ∪ B ∪ C := fun z hz =>
    (List.mem_cons.mp hz).elim (fun h => h ▸ ha.notMem)
      (fun h => bComplete_not_mem_strip hS (hwB z h))
  have hdisj : ∀ z ∈ a :: w, z ∉ [a₂, b₁] := by
    intro z hz hzr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzr
    rcases hzr with hza₂ | hzb₁
    · exact hQout z hz (hza₂ ▸ Or.inl (Or.inl ha₂A))
    · exact hQout z hz (hzb₁ ▸ Or.inl (Or.inr hb₁B))
  have hcross : ∀ z ∈ a :: w, ∀ y ∈ [a₂, b₁],
      (Gᶜ.Adj z y ↔ (z = last ∧ y = a₂) ∨ (z = a ∧ y = b₁)) := by
    intro z hz y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | hy <;> subst y
    · refine ⟨fun hza₂ => Or.inl ⟨?_, rfl⟩, ?_⟩
      · by_contra hzne
        exact hza₂.2 ((List.mem_cons.mp hz).elim (fun h => h ▸ ha.complete a₂ ha₂A)
          (fun hzw => hbeforeA z hzw hzne a₂ ha₂A))
      · rintro (⟨rfl, -⟩ | ⟨-, hbad⟩)
        · exact (G.compl_adj last a₂).mpr
            ⟨fun heq => hQout last (List.mem_cons_of_mem a (mem_of_getLast?_eq_some hlastW))
                (heq ▸ Or.inl (Or.inl ha₂A)), hlasta₂⟩
        · exact absurd hbad ha₂_ne_b₁
    · refine ⟨fun hzb₁ => Or.inr ⟨?_, rfl⟩, ?_⟩
      · rcases List.mem_cons.mp hz with hza | hzw
        · exact hza
        · exact absurd (hwB z hzw b₁ hb₁B) hzb₁.2
      · rintro (⟨-, hbad⟩ | ⟨hza, -⟩)
        · exact absurd hbad ha₂_ne_b₁.symm
        · subst z
          exact (G.compl_adj a b₁).mpr
            ⟨fun heq => ha.notMem (heq ▸ Or.inl (Or.inr hb₁B)), ha.anticomplete b₁ (Or.inl hb₁B)⟩
  have hhole : IsHoleList Gᶜ ((a :: w) ++ [a₂, b₁]) :=
    glue_hole hanti' hR hdisj hcross
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hev := hG.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
  rw [Nat.even_iff] at hev
  rw [Nat.odd_iff]
  omega

end PaperLib.PerfectGraph
