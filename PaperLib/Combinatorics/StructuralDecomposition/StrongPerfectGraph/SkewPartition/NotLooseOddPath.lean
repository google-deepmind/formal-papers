/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.EightVertexPairing
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# Odd paths across a non-loose skew partition

Let `G` be in `F₆` and let `(A, B)` be a skew partition of `G` that is not loose. This file shows
that no odd path with interior in `A` joins two nonadjacent vertices of `B`. Such a path must have
length three, say `b₁-a₁-a₁'-b₁'`, since a non-loose skew partition has no longer odd paths of this
kind. For a second anticomponent `B₂` of `B`, the vertices `a₁, a₁'` are joined by an antipath with
interior in `B₂`, and for a second component `A₂` of `A`, the vertices `b₁, b₁'` are joined by a
path with interior in `A₂`. Both have length three, since they close into an antihole and a hole.
Odd holes rule out all but two ways for the remaining edges to look, and both are excluded in `F₆`.
The file also shows how to close a path into a hole through two adjacent vertices.

## Main results

* `hole_of_path_add_edge`: closing a path into a hole
* `length_append_pair_eq_pathLength_add_three`: the length of that hole
* `no_odd_path_of_not_loose`: the main result

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-! ## Two small utilities -/

/-- An induced path of length `3` from `u` to `v` is literally the list `[u, x, y, v]`. -/
private theorem path_three {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (h3 : pathLength p = 3) :
    ∃ x y : V, p = [u, x, y, v] := by
  have hlen : p.length = 4 := by
    have := length_eq_pathLength_add_one hp.isPathList
    omega
  obtain ⟨a, b, c, d, rfl⟩ := length_eq_four hlen
  refine ⟨b, c, ?_⟩
  have ha : a = u := by simpa using hp.head?_eq
  have hd : d = v := by simpa using hp.getLast?_eq
  rw [ha, hd]

/-- Let `Q` be a path from `u` to `v` with at least two vertices, and let `s, t` be adjacent
vertices off `Q`. If `s` is adjacent to `v` but not to `u`, `t` is adjacent to `u` but not to `v`,
and no other vertex of `Q` is adjacent to `s` or `t`, then `Q ++ [s, t]` is a hole. -/
theorem hole_of_path_add_edge {G : SimpleGraph V} {Q : List V} {u v s t : V}
    (hQ : IsPathFrom G Q u v) (h2 : 2 ≤ Q.length)
    (hst : G.Adj s t) (hsv : G.Adj v s) (htu : G.Adj u t)
    (hsu : ¬ G.Adj u s) (htv : ¬ G.Adj v t)
    (hsQ : s ∉ Q) (htQ : t ∉ Q)
    (hint : ∀ x ∈ Q, x ≠ u → x ≠ v → ¬ G.Adj x s ∧ ¬ G.Adj x t) :
    IsHoleList G (Q ++ [s, t]) := by
  classical
  have hstne : s ≠ t := G.ne_of_adj hst
  have huv : u ≠ v := by
    rintro rfl
    exact hsu hsv
  have hst2 : IsPathFrom G [s, t] s t := ⟨isPathList_pair hst, rfl, by simp⟩
  refine glue_hole hQ hst2 ?_ ?_ ?_
  · intro x hx hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hsQ hx
    · have hxt : x = t := by simpa using hmem'
      exact htQ (hxt ▸ hx)
  · intro x hx y hy
    by_cases hxu : x = u
    · subst hxu
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact iff_of_false hsu (by simp [huv, hstne])
      · have hyt : y = t := by simpa using hy'
        subst hyt
        exact iff_of_true htu (by simp)
    · by_cases hxv : x = v
      · subst hxv
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact iff_of_true hsv (by simp)
        · have hyt : y = t := by simpa using hy'
          subst hyt
          exact iff_of_false htv (by simp [Ne.symm hstne, Ne.symm huv])
      · obtain ⟨hns, hnt⟩ := hint x hx hxu hxv
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact iff_of_false hns (by simp [hxv, hxu])
        · have hyt : y = t := by simpa using hy'
          subst hyt
          exact iff_of_false hnt (by simp [hxv, hxu])
  · simp only [List.length_cons, List.length_nil]
    omega

/-- Length bookkeeping for `hole_of_path_add_edge`. -/
theorem length_append_pair_eq_pathLength_add_three {Q : List V} (s t : V) (h : 0 < Q.length) :
    (Q ++ [s, t]).length = pathLength Q + 3 := by
  simp only [pathLength, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## The body of the proof -/

/-- Inside a far anticomponent `B₂` of `B`, the adjacent vertices `a₁, a₁' ∈ A` from the
length-three path `b₁-a₁-a₁'-b₁'` are joined by a length-three antipath `a₁-b₂'-b₂-a₁'` with
`b₂, b₂' ∈ B₂`. -/
private theorem antipath_len3_in_far_anticomponent [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {A B B₂ : Set V} {b₁ b₁' a₁ a₁' : V}
    (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    (hb₁ : b₁ ∈ B) (hb₁' : b₁' ∈ B) (hne : b₁ ≠ b₁') (hnadj : ¬ G.Adj b₁ b₁')
    (ha₁A : a₁ ∈ A) (ha₁'A : a₁' ∈ A)
    (hb₁a₁ : G.Adj b₁ a₁) (ha₁a₁' : G.Adj a₁ a₁') (ha₁'b₁' : G.Adj a₁' b₁')
    (hnb₁a₁' : ¬ G.Adj b₁ a₁') (hna₁b₁' : ¬ G.Adj a₁ b₁')
    (hB₂ : IsAnticomponent G B B₂) (hb₁B₂ : b₁ ∉ B₂) (hb₁'B₂ : b₁' ∉ B₂) :
    ∃ b₂ b₂' : V, b₂ ∈ B₂ ∧ b₂' ∈ B₂ ∧ ¬ G.Adj a₁ b₂' ∧ ¬ G.Adj b₂ b₂' ∧
      ¬ G.Adj b₂ a₁' ∧ G.Adj b₂ a₁ ∧ G.Adj a₁' b₂' := by
  classical
  have hdisjAB : ∀ x ∈ A, x ∉ B := fun _ hx hxB => Set.disjoint_left.mp hAB.2.1 hx hxB
  have hdisjBA : ∀ x ∈ B, x ∉ A := fun _ hx hxA => Set.disjoint_left.mp hAB.2.1 hxA hx
  have hb₁c : VertexComplete G b₁ B₂ := vertexComplete_of_notMem_anticomponent hB₂ hb₁ hb₁B₂
  have hb₁'c : VertexComplete G b₁' B₂ := vertexComplete_of_notMem_anticomponent hB₂ hb₁' hb₁'B₂
  have ha₁nn : ∃ x ∈ B₂, ¬ G.Adj a₁ x := by
    by_contra hc; push Not at hc; exact hnl ⟨hAB, Or.inr ⟨a₁, ha₁A, B₂, hB₂, hc⟩⟩
  have ha₁'nn : ∃ x ∈ B₂, ¬ G.Adj a₁' x := by
    by_contra hc; push Not at hc; exact hnl ⟨hAB, Or.inr ⟨a₁', ha₁'A, B₂, hB₂, hc⟩⟩
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hB₂.2.1
    (fun h => hdisjAB a₁ ha₁A (hB₂.1 h)) (fun h => hdisjAB a₁' ha₁'A (hB₂.1 h)) ha₁nn ha₁'nn
  have hQlen : 2 ≤ Q.length := by
    by_contra hc
    have h1 : 0 < Q.length := path_length_pos hQ.isAntipathList.isPathList
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : Q.length = 1)
    have e1 : z = a₁ := by simpa using hQ.head?_eq
    have e2 : z = a₁' := by simpa using hQ.getLast?_eq
    exact ha₁a₁'.ne (e1 ▸ e2 ▸ rfl)
  have hb₁nQ : b₁ ∉ Q := fun h => hb₁B₂ (hQint b₁ ((mem_interior_iff_of_pathFrom hQ).mpr
    ⟨h, fun hc => hdisjBA b₁ hb₁ (hc ▸ ha₁A), fun hc => hdisjBA b₁ hb₁ (hc ▸ ha₁'A)⟩))
  have hb₁'nQ : b₁' ∉ Q := fun h => hb₁'B₂ (hQint b₁' ((mem_interior_iff_of_pathFrom hQ).mpr
    ⟨h, fun hc => hdisjBA b₁' hb₁' (hc ▸ ha₁A), fun hc => hdisjBA b₁' hb₁' (hc ▸ ha₁'A)⟩))
  have hholeQ : IsHoleList Gᶜ (Q ++ [b₁, b₁']) :=
    hole_of_path_add_edge hQ hQlen ((SimpleGraph.compl_adj G b₁ b₁').mpr ⟨hne, hnadj⟩)
      ((SimpleGraph.compl_adj G a₁' b₁).mpr
        ⟨fun hc => hdisjAB a₁' ha₁'A (hc ▸ hb₁), fun hc => hnb₁a₁' hc.symm⟩)
      ((SimpleGraph.compl_adj G a₁ b₁').mpr ⟨fun hc => hdisjAB a₁ ha₁A (hc ▸ hb₁'), hna₁b₁'⟩)
      (fun h => h.2 hb₁a₁.symm) (fun h => h.2 ha₁'b₁') hb₁nQ hb₁'nQ
      (fun x hx hxu hxv => by
        have hxB₂ := hQint x ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hx, hxu, hxv⟩)
        exact ⟨fun h => h.2 (hb₁c x hxB₂).symm, fun h => h.2 (hb₁'c x hxB₂).symm⟩)
  have hQodd : Odd (pathLength Q) := by
    have hev := hG.isBerge.even_of_isHoleList_compl hholeQ
    rw [length_append_pair_eq_pathLength_add_three b₁ b₁' (by omega), Nat.even_iff] at hev
    rw [Nat.odd_iff]; omega
  have hQlt5 := no_long_odd_antipath hG hAB hnl ha₁A ha₁'A ha₁a₁' hQ
    (fun x hx => hB₂.1 (hQint x hx)) hQodd
  have hQ3 : pathLength Q = 3 := by
    obtain ⟨k, hk⟩ := hQodd
    have h13 : pathLength Q = 1 ∨ pathLength Q = 3 := by omega
    rcases h13 with h1 | h3
    · exact absurd (isPathFrom_ends_adj_of_length_one hQ h1) (fun h => h.2 ha₁a₁')
    · exact h3
  obtain ⟨b₂', b₂, hQeq⟩ := path_three hQ hQ3
  have hQl : IsPathList Gᶜ [a₁, b₂', b₂, a₁'] := hQeq ▸ hQ.isAntipathList.isPathList
  have hQinteq : interior ([a₁, b₂', b₂, a₁'] : List V) = [b₂', b₂] := rfl
  have hb₂'B₂ : b₂' ∈ B₂ := hQint b₂' (by rw [hQeq, hQinteq]; simp)
  have hb₂B₂ : b₂ ∈ B₂ := hQint b₂ (by rw [hQeq, hQinteq]; simp)
  refine ⟨b₂, b₂', hb₂B₂, hb₂'B₂,
    ((hQl.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)).2,
    fun h => ((hQl.adj_iff (i := 1) (j := 2) (by simp) (by simp)).mpr (Or.inl rfl)).2 h.symm,
    ((hQl.adj_iff (i := 2) (j := 3) (by simp) (by simp)).mpr (Or.inl rfl)).2, ?_, ?_⟩
  · by_contra hc
    have := (hQl.adj_iff (i := 0) (j := 2) (by simp) (by simp)).mp
      ((SimpleGraph.compl_adj G a₁ b₂).mpr
        ⟨fun he => hdisjAB a₁ ha₁A (he ▸ hB₂.1 hb₂B₂), fun h => hc h.symm⟩)
    omega
  · by_contra hc
    have := (hQl.adj_iff (i := 1) (j := 3) (by simp) (by simp)).mp
      ((SimpleGraph.compl_adj G b₂' a₁').mpr
        ⟨fun he => hdisjAB a₁' ha₁'A (he ▸ hB₂.1 hb₂'B₂), fun h => hc h.symm⟩)
    omega

/-- Inside another component `A₂` of `A`, the nonadjacent vertices `b₁, b₁' ∈ B` are joined by a
length-three path `[b₁, a₂, a₂', b₁']` with `a₂, a₂' ∈ A₂`. -/
private theorem path_len3_in_other_component [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {A B A₁ A₂ : Set V} {b₁ b₁' a₁ a₁' : V}
    (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    (hb₁ : b₁ ∈ B) (hb₁' : b₁' ∈ B) (hne : b₁ ≠ b₁') (hnadj : ¬ G.Adj b₁ b₁')
    (ha₁A : a₁ ∈ A) (ha₁'A : a₁' ∈ A)
    (hA₁ : IsComponent G A A₁) (hA₂ : IsComponent G A A₂) (hA₁A₂ : A₁ ≠ A₂)
    (ha₁A₁ : a₁ ∈ A₁) (ha₁'A₁ : a₁' ∈ A₁) (ha₁A₂ : a₁ ∉ A₂) (ha₁'A₂ : a₁' ∉ A₂)
    (hb₁a₁ : G.Adj b₁ a₁) (ha₁a₁' : G.Adj a₁ a₁') (ha₁'b₁' : G.Adj a₁' b₁')
    (hnb₁a₁' : ¬ G.Adj b₁ a₁') (hna₁b₁' : ¬ G.Adj a₁ b₁') :
    ∃ a₂ a₂' : V, a₂ ∈ A₂ ∧ a₂' ∈ A₂ ∧ IsPathFrom G [b₁, a₂, a₂', b₁'] b₁ b₁' ∧
      G.Adj b₁ a₂ ∧ G.Adj a₂ a₂' ∧ G.Adj a₂' b₁' ∧ ¬ G.Adj b₁ a₂' ∧ ¬ G.Adj a₂ b₁' := by
  classical
  have hdisjAB : ∀ x ∈ A, x ∉ B := fun _ hx hxB => Set.disjoint_left.mp hAB.2.1 hx hxB
  have hanti12 : G.IsAntiCompleteBetween A₁ A₂ := anticomplete_of_isComponent G hA₁ hA₂ hA₁A₂
  have hb₁nbr : ∃ f ∈ A₂, G.Adj b₁ f := by
    by_contra hc; push Not at hc; exact hnl ⟨hAB, Or.inl ⟨b₁, hb₁, A₂, hA₂, hc⟩⟩
  have hb₁'nbr : ∃ f ∈ A₂, G.Adj b₁' f := by
    by_contra hc; push Not at hc; exact hnl ⟨hAB, Or.inl ⟨b₁', hb₁', A₂, hA₂, hc⟩⟩
  obtain ⟨R, hR, hRint⟩ := exists_path_interior_in hA₂.2.1 hb₁nbr hb₁'nbr
  have hRlen : 2 ≤ R.length := by
    by_contra hc
    have h1 : 0 < R.length := path_length_pos hR.isPathList
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : R.length = 1)
    have e1 : z = b₁ := by simpa using hR.head?_eq
    have e2 : z = b₁' := by simpa using hR.getLast?_eq
    exact hne (e1 ▸ e2 ▸ rfl)
  have ha₁nR : a₁ ∉ R := fun h => ha₁A₂ (hRint a₁ ((mem_interior_iff_of_pathFrom hR).mpr
    ⟨h, fun hc => hdisjAB a₁ ha₁A (hc ▸ hb₁), fun hc => hdisjAB a₁ ha₁A (hc ▸ hb₁')⟩))
  have ha₁'nR : a₁' ∉ R := fun h => ha₁'A₂ (hRint a₁' ((mem_interior_iff_of_pathFrom hR).mpr
    ⟨h, fun hc => hdisjAB a₁' ha₁'A (hc ▸ hb₁), fun hc => hdisjAB a₁' ha₁'A (hc ▸ hb₁')⟩))
  have hholeR : IsHoleList G (R ++ [a₁', a₁]) :=
    hole_of_path_add_edge hR hRlen ha₁a₁'.symm ha₁'b₁'.symm hb₁a₁ hnb₁a₁'
      (fun h => hna₁b₁' h.symm) ha₁'nR ha₁nR (fun x hx hxu hxv => by
        have hxA₂ := hRint x ((mem_interior_iff_of_pathFrom hR).mpr ⟨hx, hxu, hxv⟩)
        exact ⟨fun h => hanti12 ha₁'A₁ hxA₂ h.symm, fun h => hanti12 ha₁A₁ hxA₂ h.symm⟩)
  have hRodd : Odd (pathLength R) := by
    have hev := hG.isBerge.even_of_isHoleList hholeR
    rw [length_append_pair_eq_pathLength_add_three a₁' a₁ (by omega), Nat.even_iff] at hev
    rw [Nat.odd_iff]; omega
  have hRlt5 := no_long_odd_path hG hAB hnl hb₁ hb₁' hnadj hR (fun x hx => hA₂.1 (hRint x hx)) hRodd
  have hR3 : pathLength R = 3 := by
    obtain ⟨k, hk⟩ := hRodd
    have h13 : pathLength R = 1 ∨ pathLength R = 3 := by omega
    rcases h13 with h1 | h3
    · exact absurd (isPathFrom_ends_adj_of_length_one hR h1) hnadj
    · exact h3
  obtain ⟨a₂, a₂', hReq⟩ := path_three hR hR3
  subst hReq
  have hRl : IsPathList G [b₁, a₂, a₂', b₁'] := hR.isPathList
  have hRinteq : interior ([b₁, a₂, a₂', b₁'] : List V) = [a₂, a₂'] := rfl
  refine ⟨a₂, a₂', hRint a₂ (by rw [hRinteq]; simp), hRint a₂' (by rw [hRinteq]; simp), hR,
    (hRl.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl),
    (hRl.adj_iff (i := 1) (j := 2) (by simp) (by simp)).mpr (Or.inl rfl),
    (hRl.adj_iff (i := 2) (j := 3) (by simp) (by simp)).mpr (Or.inl rfl),
    fun h => by have := (hRl.adj_iff (i := 0) (j := 2) (by simp) (by simp)).mp h; omega,
    fun h => by have := (hRl.adj_iff (i := 1) (j := 3) (by simp) (by simp)).mp h; omega⟩

/-- In the eight-vertex configuration, each of `b₂, b₂'` sees at least one of `a₂, a₂'`, and
neither of `a₂, a₂'` sees both `b₂` and `b₂'`. -/
private theorem pairing_constraints_of_eight_vertex [Finite V] {G : SimpleGraph V}
    (hberge : IsBerge G) {A B A₁ A₂ B₂ : Set V} {b₁ b₁' a₁ a₁' a₂ a₂' b₂ b₂' : V}
    (hAB : IsSkewPartition G A B) (hcfg : EightVertexConfig G b₁ b₁' a₁ a₁' a₂ a₂' b₂ b₂')
    (hA₁ : IsComponent G A A₁) (hA₂ : IsComponent G A A₂) (hA₁A₂ : A₁ ≠ A₂)
    (hB₂ : IsAnticomponent G B B₂) (hb₁ : b₁ ∈ B) (hb₁' : b₁' ∈ B)
    (hb₁B₂ : b₁ ∉ B₂) (hb₁'B₂ : b₁' ∉ B₂)
    (ha₁A₁ : a₁ ∈ A₁) (ha₁'A₁ : a₁' ∈ A₁) (ha₁A₂ : a₁ ∉ A₂) (ha₁'A₂ : a₁' ∉ A₂)
    (ha₂A₂ : a₂ ∈ A₂) (ha₂'A₂ : a₂' ∈ A₂) (hb₂B₂ : b₂ ∈ B₂) (hb₂'B₂ : b₂' ∈ B₂)
    (hR : IsPathFrom G [b₁, a₂, a₂', b₁'] b₁ b₁') :
    (∀ w ∈ B₂, G.Adj a₂ w ∨ G.Adj a₂' w) ∧ (∀ v ∈ A₂, ¬ (G.Adj v b₂ ∧ G.Adj v b₂')) := by
  have hdisjAB : ∀ x ∈ A, x ∉ B := fun _ hx hxB => Set.disjoint_left.mp hAB.2.1 hx hxB
  have hanti12 : G.IsAntiCompleteBetween A₁ A₂ := anticomplete_of_isComponent G hA₁ hA₂ hA₁A₂
  have hb₁c : VertexComplete G b₁ B₂ := vertexComplete_of_notMem_anticomponent hB₂ hb₁ hb₁B₂
  have hb₁'c : VertexComplete G b₁' B₂ := vertexComplete_of_notMem_anticomponent hB₂ hb₁' hb₁'B₂
  constructor
  · intro w hw
    by_contra hc; push Not at hc
    have hwR : w ∉ ([b₁, a₂, a₂', b₁'] : List V) := fun hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hb₁B₂ hw
      · exact hdisjAB w (hA₂.1 ha₂A₂) (hB₂.1 hw)
      · exact hdisjAB w (hA₂.1 ha₂'A₂) (hB₂.1 hw)
      · exact hb₁'B₂ hw
    have hhole : IsHoleList G (w :: [b₁, a₂, a₂', b₁']) :=
      isHoleList_of_path_add_vertex hR (by simp [pathLength])
        (hb₁c w hw).symm (hb₁'c w hw).symm hwR (fun x hx => by
          have hxeq : interior ([b₁, a₂, a₂', b₁'] : List V) = [a₂, a₂'] := rfl
          rw [hxeq] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact fun h => hc.1 h.symm
          · exact fun h => hc.2 h.symm)
    have hev := hberge.even_of_isHoleList hhole
    simp only [List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev; omega
  · obtain ⟨_, _, _, _, _, _, _, d8, _, d10, _, d12, _, _, d15, _, d17, _,
      _, _, _, _, _, d24, _, _, _, _⟩ := eightVertexConfig_ne hcfg
    have hSpath : IsPathFrom G [b₂, a₁, a₁', b₂'] b₂ b₂' :=
      ⟨isPathList_four (by simp [d8, d10, d12, d15, d17, d24.symm])
        hcfg.b₂a₁ hcfg.a₁a₁' hcfg.a₁'b₂' hcfg.nb₂a₁' hcfg.nb₂b₂' hcfg.na₁b₂', rfl, by simp⟩
    rintro v hv ⟨hv2, hv2'⟩
    have hvR : v ∉ ([b₂, a₁, a₁', b₂'] : List V) := fun hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hdisjAB v (hA₂.1 hv) (hB₂.1 hb₂B₂)
      · exact ha₁A₂ hv
      · exact ha₁'A₂ hv
      · exact hdisjAB v (hA₂.1 hv) (hB₂.1 hb₂'B₂)
    have hhole : IsHoleList G (v :: [b₂, a₁, a₁', b₂']) :=
      isHoleList_of_path_add_vertex hSpath (by simp [pathLength]) hv2 hv2' hvR (fun x hx => by
        have hxeq : interior ([b₂, a₁, a₁', b₂'] : List V) = [a₁, a₁'] := rfl
        rw [hxeq] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun h => hanti12 ha₁A₁ hv h.symm
        · exact fun h => hanti12 ha₁'A₁ hv h.symm)
    have hev := hberge.even_of_isHoleList hhole
    simp only [List.length_cons, List.length_nil] at hev
    rw [Nat.even_iff] at hev; omega

/-- Let `G` be in `F₆`, and let `(A, B)` be a skew partition of `G` that is not loose. Then no odd
path joins two nonadjacent vertices of `B` with interior in `A`. -/
theorem no_odd_path_of_not_loose [Finite V] {G : SimpleGraph V} (hG : InF6 G) {A B : Set V}
    (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    {P : List V} {b₁ b₁' : V} (hb₁ : b₁ ∈ B) (hb₁' : b₁' ∈ B) (hnadj : ¬ G.Adj b₁ b₁')
    (hP : IsPathFrom G P b₁ b₁') (hintP : ∀ x ∈ interior P, x ∈ A)
    (hodd : Odd (pathLength P)) : False := by
  classical
  have hlt5 := no_long_odd_path hG hAB hnl hb₁ hb₁' hnadj hP hintP hodd
  have hpos : 1 ≤ pathLength P := by obtain ⟨k, hk⟩ := hodd; omega
  have hne : b₁ ≠ b₁' := isPathFrom_ends_ne hP hpos
  have h3 : pathLength P = 3 := by
    obtain ⟨k, hk⟩ := hodd
    have h13 : pathLength P = 1 ∨ pathLength P = 3 := by omega
    rcases h13 with h1 | h3
    · exact absurd (isPathFrom_ends_adj_of_length_one hP h1) hnadj
    · exact h3
  obtain ⟨a₁, a₁', rfl⟩ := path_three hP h3
  have hPl : IsPathList G [b₁, a₁, a₁', b₁'] := hP.isPathList
  have hb₁a₁ : G.Adj b₁ a₁ :=
    (hPl.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)
  have ha₁a₁' : G.Adj a₁ a₁' :=
    (hPl.adj_iff (i := 1) (j := 2) (by simp) (by simp)).mpr (Or.inl rfl)
  have ha₁'b₁' : G.Adj a₁' b₁' :=
    (hPl.adj_iff (i := 2) (j := 3) (by simp) (by simp)).mpr (Or.inl rfl)
  have hnb₁a₁' : ¬ G.Adj b₁ a₁' := fun h => by
    have := (hPl.adj_iff (i := 0) (j := 2) (by simp) (by simp)).mp h; omega
  have hna₁b₁' : ¬ G.Adj a₁ b₁' := fun h => by
    have := (hPl.adj_iff (i := 1) (j := 3) (by simp) (by simp)).mp h; omega
  have hintPeq : interior [b₁, a₁, a₁', b₁'] = [a₁, a₁'] := rfl
  have ha₁A : a₁ ∈ A := hintP a₁ (by rw [hintPeq]; simp)
  have ha₁'A : a₁' ∈ A := hintP a₁' (by rw [hintPeq]; simp)
  obtain ⟨B₂, hB₂, hb₁B₂, hb₁'B₂⟩ := exists_far_anticomponent hAB hb₁ hb₁' hne hnadj
  have hb₁c : VertexComplete G b₁ B₂ := vertexComplete_of_notMem_anticomponent hB₂ hb₁ hb₁B₂
  have hb₁'c : VertexComplete G b₁' B₂ := vertexComplete_of_notMem_anticomponent hB₂ hb₁' hb₁'B₂
  obtain ⟨A₂, hA₂c, ha₁A₂, ha₁'A₂⟩ := exists_far_anticomponent (isSkewPartition_compl.mpr hAB)
    ha₁A ha₁'A ha₁a₁'.ne (fun h => h.2 ha₁a₁')
  have hA₂ : IsComponent G A A₂ := by rwa [IsAnticomponent, compl_compl] at hA₂c
  obtain ⟨A₁, hA₁, ha₁A₁⟩ := exists_isComponent_mem G A ha₁A
  have ha₁'A₁ : a₁' ∈ A₁ := by
    obtain ⟨A₁', hA₁', ha₁'A₁'⟩ := exists_isComponent_mem G A ha₁'A
    have heq : A₁ = A₁' := by
      by_contra hc; exact anticomplete_of_isComponent G hA₁ hA₁' hc ha₁A₁ ha₁'A₁' ha₁a₁'
    exact heq ▸ ha₁'A₁'
  have hA₁A₂ : A₁ ≠ A₂ := fun h => ha₁A₂ (h ▸ ha₁A₁)
  have hanti12 : G.IsAntiCompleteBetween A₁ A₂ := anticomplete_of_isComponent G hA₁ hA₂ hA₁A₂
  obtain ⟨b₂, b₂', hb₂B₂, hb₂'B₂, hcna₁b₂', hcnb₂b₂', hcnb₂a₁', hb₂a₁, ha₁'b₂'⟩ :=
    antipath_len3_in_far_anticomponent hG hAB hnl hb₁ hb₁' hne hnadj ha₁A ha₁'A
      hb₁a₁ ha₁a₁' ha₁'b₁' hnb₁a₁' hna₁b₁' hB₂ hb₁B₂ hb₁'B₂
  obtain ⟨a₂, a₂', ha₂A₂, ha₂'A₂, hR, hb₁a₂, ha₂a₂', ha₂'b₁', hnb₁a₂', hna₂b₁'⟩ :=
    path_len3_in_other_component hG hAB hnl hb₁ hb₁' hne hnadj ha₁A ha₁'A
      hA₁ hA₂ hA₁A₂ ha₁A₁ ha₁'A₁ ha₁A₂ ha₁'A₂ hb₁a₁ ha₁a₁' ha₁'b₁' hnb₁a₁' hna₁b₁'
  have hcfg : EightVertexConfig G b₁ b₁' a₁ a₁' a₂ a₂' b₂ b₂' :=
    { a₁a₁' := ha₁a₁', a₂a₂' := ha₂a₂', nb₁b₁' := hnadj, nb₂b₂' := hcnb₂b₂',
      b₁b₂ := hb₁c b₂ hb₂B₂, b₁b₂' := hb₁c b₂' hb₂'B₂,
      b₁'b₂ := hb₁'c b₂ hb₂B₂, b₁'b₂' := hb₁'c b₂' hb₂'B₂,
      b₁a₁ := hb₁a₁, a₁'b₁' := ha₁'b₁', nb₁a₁' := hnb₁a₁', na₁b₁' := hna₁b₁',
      b₁a₂ := hb₁a₂, a₂'b₁' := ha₂'b₁', nb₁a₂' := hnb₁a₂', na₂b₁' := hna₂b₁',
      b₂a₁ := hb₂a₁, a₁'b₂' := ha₁'b₂', nb₂a₁' := hcnb₂a₁', na₁b₂' := hcna₁b₂',
      na₁a₂ := hanti12 ha₁A₁ ha₂A₂, na₁a₂' := hanti12 ha₁A₁ ha₂'A₂,
      na₁'a₂ := hanti12 ha₁'A₁ ha₂A₂, na₁'a₂' := hanti12 ha₁'A₁ ha₂'A₂ }
  obtain ⟨step6, step7⟩ := pairing_constraints_of_eight_vertex hG.isBerge hAB hcfg
    hA₁ hA₂ hA₁A₂ hB₂ hb₁ hb₁' hb₁B₂ hb₁'B₂ ha₁A₁ ha₁'A₁ ha₁A₂ ha₁'A₂ ha₂A₂ ha₂'A₂ hb₂B₂ hb₂'B₂ hR
  have h6b₂ := step6 b₂ hb₂B₂
  have h6b₂' := step6 b₂' hb₂'B₂
  have h7a₂ := step7 a₂ ha₂A₂
  have h7a₂' := step7 a₂' ha₂'A₂
  have hG' := hG
  obtain ⟨⟨⟨hF3, _⟩, _⟩, hnoDD⟩ := hG'
  by_cases hp1 : G.Adj a₂ b₂
  · have hnp3 : ¬ G.Adj a₂ b₂' := fun h => h7a₂ ⟨hp1, h⟩
    have hp4 : G.Adj a₂' b₂' := h6b₂'.resolve_left hnp3
    exact hnoDD (doubleDiamond_of_pairing_one hcfg hp1 hp4 hnp3 (fun h => h7a₂' ⟨h, hp4⟩))
  · have hp2 : G.Adj a₂' b₂ := h6b₂.resolve_left hp1
    have hnp4 : ¬ G.Adj a₂' b₂' := fun h => h7a₂' ⟨hp2, h⟩
    exact not_inF3_of_pairing_two hcfg (h6b₂'.resolve_right hnp4) hp2 hp1 hnp4 hF3

end PaperLib.PerfectGraph
