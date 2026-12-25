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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedNoLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.InsideNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.SecondPair
import Mathlib.Tactic.TypeStar

/-!
# No hole consists of two pairs of joined spokes

Let `A`, `B` and `R` be the three paths of a hole as in `SpokeRim`. This file shows that this does
not occur in a graph of the class `F₆`.

The path `R` also consists of two joined spokes `U` and `T`. Suppose first that `A ++ B` has more
than three vertices. Then `v` closes it to a hole of length at least six with exactly two
`Y`-complete vertices `c` and `d`. By the result on a hat or a leap, some vertex `y` of `Y` has only
the neighbours `c` and `d` on this hole. So the set `{y}` can play the part of `Y`. The rim with `v`
and `y` is then the line graph of a subdivision of `K₄`, and leaving out `B` or `T` gives a long
prism. So `A ++ B` has three vertices, and the same holds for `U ++ T` by symmetry. Then the hole
has length six, and the path of the hole from `a` to the first vertex of `U` contradicts the result
on paths of a hole with complete ends.

## Main results

* `SpokeRim.length_eq`: the numbers of vertices of `A` and `B`
* `SpokeRim.false_of_inF6`: a contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (step (1) in the proof of 16.1)
-/

public section

namespace PaperLib.PerfectGraph

namespace SpokeRim

variable {V : Type*} {G : SimpleGraph V} {Y : Set V} {A B R T U : List V}
  {a b c d r s v y z z' : V}

/-- If `A` and `B` have more than three vertices together, then the set `Y` can be replaced by the
set of one of its vertices. -/
private theorem exists_singleton [Finite V] (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G)
    (hlong : 4 ≤ A.length + B.length) : ∃ y ∈ Y, SpokeRim G {y} v A B R a b c d := by
  have hBerge := hG.isBerge
  have hP := h.isPathFrom_append
  have hvP : v ∉ A ++ B := fun hv => h.notMem (List.mem_append_left R hv)
  have hH : IsHoleList G (v :: (A ++ B)) := by
    refine hP.isHoleList_cons (by rw [pathLength, List.length_append]; omega)
      h.left.adj h.right.adj hvP fun x hx hvx => ?_
    obtain ⟨hx, hxa, hxb⟩ := hP.mem_interior_iff.mp hx
    rcases List.mem_append.mp hx with hx | hx
    exacts [hxa ((h.left.adj_iff x hx).mp hvx),
      hxb ((h.right.adj_iff x (List.mem_reverse.mpr hx)).mp hvx)]
  have hcd := h.adj_left_right h.last_mem_left h.first_mem_right
  -- the hole has only two complete vertices, and some complete vertex has no neighbour on it
  have honly : ∀ x ∈ v :: (A ++ B), VertexComplete G x Y → x = c ∨ x = d := fun x hx hxY => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (h.not_complete hxY).elim
    · exact (List.mem_append.mp hx).imp (fun hx => (h.left.vertexComplete_iff x hx).mp hxY)
        fun hx => (h.right.vertexComplete_iff x (List.mem_reverse.mpr hx)).mp hxY
  obtain ⟨U, T, r, s, z, z', rfl, h'⟩ := h.exists_swap hG
  have hbal := balanced_of_complete_anticomplete_vertex G hBerge {x | x ∈ v :: (A ++ B)} Y z'
    h'.right.complete fun x hx => (List.mem_cons.mp hx).elim (fun hxv => hxv ▸ h'.not_adj_right)
      h'.not_adj_first_right
  rcases hat_or_leap_of_complete_edge G hBerge Y h.anticonnected _ hH
    (fun x hx => h.notMem_hub (by
        simp only [List.mem_cons, List.mem_append, List.append_assoc] at hx ⊢
        tauto)) (by grind) c d
    (by simp [h.last_mem_left]) (by simp [h.first_mem_right]) (hcd.2.mpr ⟨rfl, rfl⟩) h.left.complete
    h.right.complete honly with ⟨y, hyY, hhat⟩ | ⟨p, hp, q, hq, hleap⟩
  · have hy : ∀ x ∈ v :: (A ++ B), (VertexComplete G x {y} ↔ x = c ∨ x = d) := fun x hx => by
      rw [vertexComplete_singleton]
      refine ⟨fun hxy => by_contra fun hne => ?_, ?_⟩
      · exact hhat.not_adj x hx (fun h => hne (Or.inl h)) (fun h => hne (Or.inr h)) hxy.symm
      · rintro (rfl | rfl)
        exacts [hhat.adj_left.symm, hhat.adj_right.symm]
    refine ⟨y, hyY, { h with
      anticonnected := anticonnectedSet_singleton y
      not_complete := ?_
      left := { h.left with vertexComplete_iff := ?_ }
      right := { h.right with vertexComplete_iff := ?_ }
      exists_complete := ?_ }⟩
    · rw [hy v List.mem_cons_self]
      rintro (rfl | rfl)
      exacts [hvP (by simp [h.last_mem_left]), hvP (by simp [h.first_mem_right])]
    · intro x hx
      rw [hy x (by simp [hx]), or_iff_left (h.adj_left_right hx h.first_mem_right).1]
    · intro x hx
      rw [List.mem_reverse] at hx
      rw [hy x (by simp [hx]), or_iff_right (h.adj_left_right h.last_mem_left hx).1.symm]
    · obtain ⟨w, hw, hwY⟩ := h.exists_complete
      exact ⟨w, hw, hwY.mono (Set.singleton_subset_iff.mpr hyY)⟩
  · exact (hleap.elim (not_leap_of_balanced (hBerge.even_of_isHoleList hH) hbal hp hq)
      (not_leap_of_balanced (hBerge.even_of_isHoleList hH) hbal hp hq)).elim

/-- Suppose that `Y` consists of one vertex `y`, and that `R` consists of the two joined spokes `U`
and `T`. The vertices outside `B` form a prism with triangles `{s, v, a}` and `{z', z, y}`. Since
`G` has no long prism, this bounds the numbers of vertices of `A`, `U` and `T`. -/
private theorem lengths_of_singleton (h : SpokeRim G {y} v A B (U ++ T) a b c d)
    (h' : SpokeRim G {y} v U T (A ++ B) r s z z') (hG : InF5 G) :
    A.length ≤ 1 ∧ U.length ≤ 1 ∧ T.length ≤ 2 := by
  by_contra hlong
  have hP := h.isPathFrom_append
  -- the vertices of the rim are different from `y`, and those of the spokes from `v`
  have hrim : ∀ x ∈ v :: (A ++ B ++ (U ++ T)), x ≠ y := fun x hx => h.notMem_hub hx
  have hvrim : ∀ x ∈ A ++ B ++ (U ++ T), x ≠ v := fun x hx hxv => h.notMem (hxv ▸ hx)
  have hvU : v ∉ U := fun hv => hvrim v (by simp [hv]) rfl
  -- the neighbours of `y` on `A`, `U` and `T`
  have hyA := fun x hx => vertexComplete_singleton.symm.trans (h.left.vertexComplete_iff x hx)
  have hyU := fun x hx => vertexComplete_singleton.symm.trans (h'.left.vertexComplete_iff x hx)
  have hyT := fun x hx => vertexComplete_singleton.symm.trans (h'.right.vertexComplete_iff x hx)
  have hvy : ¬ G.Adj v y := fun hvy => h.not_complete (vertexComplete_singleton.mpr hvy)
  -- the three paths of the prism are the reversed `T`, `v-U` and `A-y`
  have hvU' : IsPathFrom G (v :: U) v z :=
    h'.left.isPathFrom.cons_of_seesOnly ⟨hvU, h'.left.adj_iff⟩
  have hAy : IsPathFrom G (A ++ [y]) a y := h.left.isPathFrom.concat
    ((hyA c h.last_mem_left).mpr rfl).symm (fun hy => hrim y (by simp [hy]) rfl)
    fun x hx hxc hyx => hxc ((hyA x hx).mp hyx.symm)
  have hvz : v ≠ z := (hvrim z (by simp [h'.last_mem_left])).symm
  have hya : a ≠ y := hrim a (by simp [h.first_mem_left])
  refine hG.not_isLongPrism ⟨_, _, _, isPrism_of_paths h'.ne_right.symm hvz hya
    h'.right.isPathFrom hvU' hAy (fun x hx x' hx' => ?_) (fun x hx x' hx' => ?_)
    (fun x hx x' hx' => ?_), not_forall_not.mp fun hle => ?_⟩
  · -- the edges between `T` and `v-U`
    rcases List.mem_cons.mp hx' with rfl | hx'
    · rw [G.adj_comm, h'.right.adj_iff x hx]
      simp [hvz]
    · have hne : x' ≠ v := fun h => hvU (h ▸ hx')
      rw [G.adj_comm, (h'.adj_left_right hx' (List.mem_reverse.mp hx)).2]
      simp [hne, and_comm]
  · -- the edges between `T` and `A-y`
    rcases List.mem_append.mp hx' with hx' | hx'
    · have hne : x' ≠ y := hrim x' (by simp [hx'])
      rw [(h'.adj_right_rest hP (List.mem_reverse.mp hx) (List.mem_append_left B hx')).2]
      simp [hne]
    · obtain rfl := List.mem_singleton.mp hx'
      rw [hyT x hx]
      simp [hya.symm]
  · -- the edges between `v-U` and `A-y`
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
    · rw [h.left.adj_iff x' hx']
      simp [hvz]
    · obtain rfl := List.mem_singleton.mp hx'
      simp [hvy, hvz, hya.symm]
    · have h1 : x' ≠ b := (h.adj_left_right hx' h.last_mem_right).1
      have h2 : x' ≠ y := hrim x' (by simp [hx'])
      have h3 : x ≠ v := fun h => hvU (h ▸ hx)
      rw [(h'.adj_left_rest hP hx (List.mem_append_left B hx')).2]
      simp [h1, h2, h3]
    · obtain rfl := List.mem_singleton.mp hx'
      rw [hyU x hx]
      simp [hya.symm]
  · -- if the three paths have length at most one, then the bounds hold
    have hT : ¬ 1 < pathLength T.reverse := hle 0
    have hU : ¬ 1 < pathLength (v :: U) := hle 1
    have hA : ¬ 1 < pathLength (A ++ [y]) := hle 2
    rw [pathLength, List.length_reverse] at hT
    rw [pathLength, List.length_cons] at hU
    rw [pathLength, List.length_append, List.length_singleton] at hA
    omega

/-- In a graph of the class `F₆`, the path `A` has one vertex and the path `B` has two. -/
theorem length_eq [Finite V] (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G) :
    A.length = 1 ∧ B.length = 2 := by
  have h1 := h.left.length_pos
  have h2 : 2 ≤ B.length := h.isPathFrom_right.two_le_length_of_ends_ne h.ne_right
  by_contra hne
  obtain ⟨y, -, h⟩ := h.exists_singleton hG (by omega)
  obtain ⟨U, T, r, s, z, z', rfl, h'⟩ := h.exists_swap hG
  have h3 := h.lengths_of_singleton h' hG.toInF5
  have h4 := h'.lengths_of_singleton h hG.toInF5
  omega

/-- In a graph of the class `F₆` no hole consists of the paths `A`, `B` and `R` as in `SpokeRim`. -/
theorem false_of_inF6 [Finite V] (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G) : False := by
  obtain ⟨U, T, r, s, z, z', rfl, h'⟩ := h.exists_swap hG
  obtain ⟨rfl, rfl⟩ := h.left.eq_singleton (h.length_eq hG).1
  obtain ⟨rfl, rfl⟩ := h'.left.eq_singleton (h'.length_eq hG).1
  exact absurd (h.odd_length_before (X := []) hG h'.isPathFrom_right.ne_nil h'.left.complete
    h'.left.adj (by simp)) (by simp)

end SpokeRim

end PaperLib.PerfectGraph
