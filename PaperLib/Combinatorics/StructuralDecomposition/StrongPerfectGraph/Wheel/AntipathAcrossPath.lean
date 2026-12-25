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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# An antipath across an edge of a path

Let `G` be in `F₆`, and let `P` be a path. Let `Q` be an antipath of length at least three between
the ends of an edge of the interior of `P`, and let all internal vertices of `Q` be adjacent to both
ends of `P`. This file shows that `Q` has odd length and that `P` has four vertices.

Suppose first that `Q` has even length. The parts of `P` before and after the edge are connected,
and the result on even paths with complete ends, applied in the complement, shows that `Q` has
length two, which is false. So `Q` has odd length. Then an end of `P` that is nonadjacent to both
ends of `Q` would close `Q` to an odd antihole. So each end of `P` is adjacent to an end of the
edge.

## Main results

* `odd_and_eq_four_of_antipath_across_path`: `Q` has odd length and `P` has four vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B L M P Q : List V} {a b x y : V}

/-- Suppose that the edge `xy` cuts a path into the paths `L` from `a` to `x` and `M` from `y` to
`b`. Then there is no other edge between `L` and `M`. -/
private theorem compl_adj_of_ne (hP : IsPathFrom G (L ++ M) a b) (hL : IsPathFrom G L a x)
    (hM : IsPathFrom G M y b) {u v : V} (hu : u ∈ L) (hv : v ∈ M) (h : u ≠ x ∨ v ≠ y) :
    Gᶜ.Adj u v :=
  ⟨fun huv => List.disjoint_of_nodup_append hP.nodup hu (huv ▸ hv),
    fun huv => (h.elim fun h h' => h h'.1) (fun h h' => h h'.2)
      ((hP.isPathList.adj_iff_of_append hL hM hu hv).mp huv)⟩

/-- The antipath `Q` between two consecutive vertices `x` and `y` of the path `a-⋯-x-y-⋯-b` has odd
length. The sets of vertices before `x` and after `y` are connected. In the complement they are
complete to each other, and each of them is complete to exactly one vertex of `Q`. So `Q` would have
length two if its length were even. -/
private theorem odd_pathLength [Finite V] (hG : InF6 G)
    (hP : IsPathFrom G ((A ++ [x]) ++ y :: B) a b) (haA : a ∈ A) (hbB : b ∈ B)
    (hQ : IsAntipathFrom G Q x y) (h3 : 3 ≤ pathLength Q)
    (hends : ∀ q ∈ interior Q, G.Adj a q ∧ G.Adj b q) : Odd (pathLength Q) := by
  have hL : IsPathFrom G (A ++ [x]) a x :=
    IsPathFrom.of_append_cons (M := y :: B) (by simpa using hP) |>.1
  have hM := hP.of_append_cons.2
  have hA := List.ne_nil_of_mem haA
  have hB := List.ne_nil_of_mem hbB
  have hxA : ∀ u ∈ A, u ≠ x := fun u hu h =>
    List.disjoint_of_nodup_append hL.nodup hu (List.mem_singleton.mpr h)
  have hyB : ∀ v ∈ B, v ≠ y := fun v hv h => (List.nodup_cons.mp hM.nodup).1 (h ▸ hv)
  have hAB : Gᶜ.IsCompleteBetween {w | w ∈ B} {w | w ∈ A} := fun v hv u hu =>
    (compl_adj_of_ne hP hL hM (List.mem_append_left _ hu) (List.mem_cons_of_mem _ hv)
      (Or.inl (hxA u hu))).symm
  obtain ⟨u, hu, hxu⟩ := hL.isPathList.exists_adj_mem
    (by simpa using Nat.succ_le_of_lt (List.length_pos_iff.mpr hA)) hL.ends_mem.2
  obtain ⟨w, hw, hyw⟩ := hM.isPathList.exists_adj_mem
    (by simpa using Nat.succ_le_of_lt (List.length_pos_iff.mpr hB)) hM.ends_mem.1
  by_contra heven
  have := length_two_of_even_antipath hG.toInF5
    (IsPathList.connectedSet_setOf_mem (hM.isPathList.of_infix ⟨[y], [], by simp⟩ hB))
    (IsPathList.connectedSet_setOf_mem (hL.isPathList.of_infix ⟨[], [x], by simp⟩ hA)) hAB hQ
    (Nat.not_odd_iff_even.mp heven) (hQ.ends_ne (by omega))
    (fun v hv => compl_adj_of_ne hP hL hM (by simp) (List.mem_cons_of_mem _ hv) (Or.inr (hyB v hv)))
    (fun u hu => (compl_adj_of_ne hP hL hM (List.mem_append_left _ hu) (by simp)
      (Or.inl (hxA u hu))).symm)
    ⟨u, by simpa [hxu.ne'] using hu, hxu⟩ ⟨w, by simpa [hyw.ne'] using hw, hyw⟩
    fun q hq => ⟨⟨b, hbB, (hends q hq).2.symm⟩, a, haA, (hends q hq).1.symm⟩
  omega

/-- Let `G` be in `F₆`, and let `P` be a path from `a` to `b`. Let `Q` be an antipath of length at
least three between two internal vertices of `P` that are adjacent. If every internal vertex of `Q`
is adjacent to `a` and `b`, then `Q` has odd length and `P` has four vertices. This is statement
15.4 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_and_eq_four_of_antipath_across_path [Finite V] (hG : InF6 G) (hP : IsPathFrom G P a b)
    (hx : x ∈ interior P) (hy : y ∈ interior P) (hxy : G.Adj x y) (hQ : IsAntipathFrom G Q x y)
    (h3 : 3 ≤ pathLength Q) (hends : ∀ q ∈ interior Q, G.Adj a q ∧ G.Adj b q) :
    Odd (pathLength Q) ∧ P.length = 4 := by
  obtain ⟨hxP, hxa, hxb⟩ := hP.mem_interior_iff.mp hx
  obtain ⟨hyP, hya, hyb⟩ := hP.mem_interior_iff.mp hy
  obtain ⟨L, M, rfl, hLM⟩ := hP.exists_append_of_adj hxP hyP hxy
  clear hx hy hxP hyP
  -- by symmetry `x` comes before `y` on `P`
  wlog h : IsPathFrom G L a x ∧ IsPathFrom G M y b generalizing x y Q
  · have h := hLM.resolve_left h
    have := this hxy.symm hQ.reverse (by rwa [pathLength_reverse])
      (by simpa [interior_reverse] using hends) hya hyb hxa hxb (Or.inl h) h
    rwa [pathLength_reverse] at this
  obtain ⟨hL, hM⟩ := h
  obtain ⟨A, rfl⟩ : ∃ A, L = A ++ [x] := List.getLast?_eq_some_iff.mp hL.getLast?_eq
  obtain ⟨B, rfl⟩ : ∃ B, M = y :: B := List.head?_eq_some_iff.mp hM.head?_eq
  have haL := hL.ends_mem.1
  have hbM := hM.ends_mem.2
  have hodd := odd_pathLength hG hP (by simpa [hxa.symm] using haL)
    (by simpa [hyb.symm] using hbM) hQ h3 hends
  -- an end of `P` that is nonadjacent to `x` and to `y` closes `Q` to an odd antihole
  have key : ∀ w, Gᶜ.Adj w x → Gᶜ.Adj w y → (∀ q ∈ interior Q, G.Adj w q) → False := by
    intro w hwx hwy hwQ
    have hw : w ∉ Q := fun h => by
      rcases hQ.eq_or_eq_or_mem_interior h with h | h | h
      exacts [hwx.ne h, hwy.ne h, G.irrefl (hwQ _ h)]
    have heven := hG.isBerge.even_of_isHoleList_compl
      (hQ.isHoleList_cons (by omega) hwx hwy hw fun q hq h => h.2 (hwQ q hq))
    rw [List.length_cons, hQ.isPathList.length_eq_pathLength_add_one] at heven
    grind
  have hax : G.Adj a x := by_contra fun hax => key a ⟨hxa.symm, hax⟩
    (compl_adj_of_ne hP hL hM haL (by simp) (Or.inl hxa.symm)) fun q hq => (hends q hq).1
  have hyb' : G.Adj y b := by_contra fun h => key b
    (compl_adj_of_ne hP hL hM (by simp) hbM (Or.inr hyb.symm)).symm
    ⟨hyb.symm, fun h' => h h'.symm⟩ fun q hq => (hends q hq).2
  have h1 := hL.adj_ends_iff.mp hax
  have h2 := hM.adj_ends_iff.mp hyb'
  refine ⟨hodd, ?_⟩
  rw [List.length_append, hL.isPathList.length_eq_pathLength_add_one,
    hM.isPathList.length_eq_pathLength_add_one, h1, h2]

end PaperLib.PerfectGraph
