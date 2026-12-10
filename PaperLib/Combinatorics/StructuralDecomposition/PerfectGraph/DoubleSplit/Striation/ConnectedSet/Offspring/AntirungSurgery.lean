/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.AntirungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.StripReplacement
import Mathlib.Tactic.TypeStar

/-!
# Joining pieces of two antirungs

Let `T = (X, Z, Y)` be an antistrip. Say that `w` reaches `x` through `Z` if some set inside `Z ∪
{x}` that contains `w` and `x` is connected in the complement. Along an antirung, every vertex other
than the end in `Y` reaches the end in `X`, and every vertex other than the end in `X` reaches the
end in `Y`. This file shows that if `u` reaches `x ∈ X`, `v` reaches `y ∈ Y`, and `u` and `v` are
not adjacent, then `T` has an antirung from `x` to `y`. The two connected sets join along the
nonedge `uv` into a set that is connected in the complement, and an induced path in it from `x` to
`y` is the antirung. This is used to show that a nonedge between the two offspring of an antistrip
joins two vertices of `X` or two vertices of `Y`.

## Main definitions

* `ReachThroughZ`: reaching an end through the middle set

## Main results

* `exists_sRung_of_reachThroughZ`: an antirung from the two reaches

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Some set inside `Z ∪ {x}` that contains `w` and `x` is connected in the complement of `G`. -/
def ReachThroughZ (G : SimpleGraph V) (Z : Set V) (w x : V) : Prop :=
  ∃ A : Set V, ConnectedSet Gᶜ A ∧ w ∈ A ∧ x ∈ A ∧ A ⊆ insert x Z

/-! ### Reading `ReachThroughZ` off a piece of an antirung -/

omit [Fintype V] [DecidableEq V] in
/-- Extract `getLast` from `getLast? = some y`. -/
private theorem getLast_eq {Q : List V} (hne : Q ≠ []) {y : V} (h : Q.getLast? = some y) :
    Q.getLast hne = y :=
  Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h)

omit [Fintype V] [DecidableEq V] in
/-- Any element of `Q` distinct from its head lies in `Q.tail`. -/
private theorem mem_tail_of_ne_head {Q : List V} {x w : V} (hh : Q.head? = some x)
    (hw : w ∈ Q) (hne : w ≠ x) : w ∈ Q.tail := by
  cases Q with
  | nil => simp at hh
  | cons c t =>
    have hc : c = x := Option.some.inj hh
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact absurd hc hne
    · exact hw'

omit [Fintype V] [DecidableEq V] in
/-- Elements of `Q.tail` belong to `Q`. -/
private theorem mem_of_mem_tail' {Q : List V} {w : V} (hw : w ∈ Q.tail) : w ∈ Q :=
  List.mem_of_mem_tail hw

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of an antirung of `T` other than its end `y` in the last set reaches its end `x` in
the first set through the middle set of `T`. -/
theorem reachThroughZ_head [Finite V] {Tx : Set V × Set V × Set V} {Q : List V} (hQ : IsSRung
    Gᶜ Tx Q)
    {x y : V} (hxy : IsPathFrom Gᶜ Q x y) {w : V} (hw : w ∈ Q) (hwy : w ≠ y) :
    ReachThroughZ G Tx.2.1 w x := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨hne, hnd, -⟩, hhd, hlt⟩ := id hxy
  have hlast : Q.getLast hne = y := getLast_eq hne hlt
  have hxQ : x ∈ Q := mem_of_head?_eq_some hhd
  have hint : ∀ v ∈ interior Q, v ∈ Tx.2.1 := mem_middle_of_mem_interior_sRung Tx Q hQ
  have hlen2 : 2 ≤ Q.length := by
    match Q, hne with
    | (a :: t), _ =>
      match t with
      | [] =>
        have hay : a = y := Option.some.inj hxy.2.2
        have hwa : w = a := by simpa using hw
        exact absurd (hwa.trans hay) hwy
      | (b :: t') => simp
  have hxy' : x ≠ y :=
    isPathFrom_ends_ne hxy (by simp only [pathLength]; omega)
  have hdl : Q.dropLast = Q.take (Q.length - 1) := List.dropLast_eq_take
  have hpath : IsPathList Gᶜ Q.dropLast := by
    rw [hdl]
    exact isPathList_take hxy.1 (by omega)
  refine ⟨{z : V | z ∈ Q.dropLast},
    connectedSet_setOf_mem_of_isPathList hpath, ?_, ?_, ?_⟩
  · exact (mem_dropLast_iff hnd hne).mpr ⟨hw, by rw [hlast]; exact hwy⟩
  · exact (mem_dropLast_iff hnd hne).mpr ⟨hxQ, by rw [hlast]; exact hxy'⟩
  · intro z hz
    obtain ⟨hzQ, hzy⟩ := (mem_dropLast_iff hnd hne).mp hz
    rw [hlast] at hzy
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (hint z ((mem_interior_iff_of_pathFrom hxy).mpr ⟨hzQ, hzx, hzy⟩))

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of an antirung of `T` other than its end `x` in the first set reaches its end `y`
in the last set through the middle set of `T`. -/
theorem reachThroughZ_last [Finite V] {Tx : Set V × Set V × Set V} {Q : List V} (hQ : IsSRung
    Gᶜ Tx Q)
    {x y : V} (hxy : IsPathFrom Gᶜ Q x y) {w : V} (hw : w ∈ Q) (hwx : w ≠ x) :
    ReachThroughZ G Tx.2.1 w y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨hne, -, -⟩, hhd, hlt⟩ := id hxy
  have hyQ : y ∈ Q := mem_of_getLast?_eq_some hlt
  have hint : ∀ v ∈ interior Q, v ∈ Tx.2.1 := mem_middle_of_mem_interior_sRung Tx Q hQ
  have hlen2 : 2 ≤ Q.length := by
    match Q, hne with
    | (a :: t), _ =>
      match t with
      | [] =>
        have hax : a = x := Option.some.inj hxy.2.1
        have hwa : w = a := by simpa using hw
        exact absurd (hwa.trans hax) hwx
      | (b :: t') => simp
  have hxy' : x ≠ y :=
    isPathFrom_ends_ne hxy (by simp only [pathLength]; omega)
  have hpath : IsPathList Gᶜ Q.tail := by
    have h1 : Q.tail = Q.drop 1 := List.drop_one.symm
    rw [h1]
    exact isPathList_drop hxy.1 (by omega)
  refine ⟨{z : V | z ∈ Q.tail},
    connectedSet_setOf_mem_of_isPathList hpath, ?_, ?_, ?_⟩
  · exact mem_tail_of_ne_head hxy.2.1 hw hwx
  · exact mem_tail_of_ne_head hxy.2.1 hyQ (Ne.symm hxy')
  · intro z hz
    have hzQ : z ∈ Q := mem_of_mem_tail' hz
    have hzx : z ≠ x := ne_of_mem_tail_of_isPathFrom hxy hz
    by_cases hzy : z = y
    · exact Or.inl hzy
    · exact Or.inr (hint z ((mem_interior_iff_of_pathFrom hxy).mpr ⟨hzQ, hzx, hzy⟩))

/-! ### Gluing two pieces along a nonedge -/

omit [DecidableEq V] [Fintype V] in
/-- Let `T` be an antistrip with `x` in its first set and `y` in its last set. If `u` reaches `x`
and `v` reaches `y` through the middle set of `T`, and `u` and `v` are not adjacent, then `T` has an
antirung from `x` to `y`. Here `u = v` is allowed. -/
theorem exists_sRung_of_reachThroughZ [Finite V] {Tx : Set V × Set V × Set V} (hTx :
    IsAntistrip G Tx)
    {u v x y : V} (hx : x ∈ Tx.1) (hy : y ∈ Tx.2.2)
    (hu : ReachThroughZ G Tx.2.1 u x) (hv : ReachThroughZ G Tx.2.1 v y)
    (huv : ¬ G.Adj u v) :
    ∃ Q : List V, IsSRung Gᶜ Tx Q ∧ IsPathFrom Gᶜ Q x y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨A, hAconn, huA, hxA, hAsub⟩ := hu
  obtain ⟨B, hBconn, hvB, hyB, hBsub⟩ := hv
  have hlink : (A ∩ B).Nonempty ∨ ∃ a ∈ A, ∃ b ∈ B, Gᶜ.Adj a b := by
    by_cases huv' : u = v
    · exact Or.inl ⟨u, huA, huv' ▸ hvB⟩
    · exact Or.inr ⟨u, huA, v, hvB, (SimpleGraph.compl_adj G u v).mpr ⟨huv', huv⟩⟩
  have hconn : ConnectedSet Gᶜ (A ∪ B) :=
    connectedSet_union hAconn hBconn hlink
  obtain ⟨P, hP, hPsub⟩ :=
    exists_isPathFrom_of_connected (G := Gᶜ) hconn
      (Or.inl hxA) (Or.inr hyB)
  have hmem : ∀ z ∈ P, z = x ∨ z = y ∨ z ∈ Tx.2.1 := by
    intro z hz
    rcases hPsub z hz with h | h
    · rcases hAsub h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rcases hBsub h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  refine ⟨P, ?_, hP⟩
  obtain ⟨X, Z, Y⟩ := Tx
  obtain ⟨hdXY, hdXZ, hdYZ, -⟩ := hTx
  refine ⟨x, y, hP, hx, hy, ?_, ?_, ?_⟩
  · intro z hz hzX
    have hzx : z ≠ x := ne_of_mem_tail_of_isPathFrom hP hz
    rcases hmem z (mem_of_mem_tail' hz) with h | h | h
    · exact hzx h
    · exact Set.disjoint_left.mp hdXY hzX (h ▸ hy)
    · exact Set.disjoint_left.mp hdXZ hzX h
  · intro z hz hzY
    have hzy : z ≠ y := ne_of_mem_dropLast_of_isPathFrom hP hz
    rcases hmem z (List.mem_of_mem_dropLast hz) with h | h | h
    · exact Set.disjoint_left.mp hdXY (h ▸ hx) hzY
    · exact hzy h
    · exact Set.disjoint_left.mp hdYZ hzY h
  · intro z hz
    obtain ⟨hzP, hzx, hzy⟩ := (mem_interior_iff_of_pathFrom hP).mp hz
    rcases hmem z hzP with h | h | h
    · exact absurd h hzx
    · exact absurd h hzy
    · exact h

end PaperLib.PerfectGraph
