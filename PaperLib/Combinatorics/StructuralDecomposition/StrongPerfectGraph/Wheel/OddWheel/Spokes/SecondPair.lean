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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.InsideNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The second pair of spokes

Let `A`, `B` and `R` be the three paths of a hole as in `SpokeRim`. This file shows that the path
`R` also consists of two joined spokes of the same kind. So the situation is symmetric between
`A ++ B` and `R`.

The vertex `v` has no neighbour inside `R`. The lengths of the paths and holes through `v` show that
`v` is adjacent to both ends of `R`. So `R` up to its first `Y`-complete vertex is a spoke, and so
is `R` from its last `Y`-complete vertex on, read backwards. The first one has an odd number of
vertices and the second one an even number. If there were other vertices of `R` between them, then
these two numbers would have the same parity.

## Main results

* `SpokeRim.exists_swap`: the path `R` consists of two joined spokes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (step (1) in the proof of 16.1)
-/

public section

namespace PaperLib.PerfectGraph

namespace SpokeRim

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y : Set V} {A B R X Z : List V}
  {a b c d r s v x z : V}

omit [Finite V] in
/-- Let `X-z` be a path whose first vertex is its only neighbour of `v`. If `z` is its only
`Y`-complete vertex, then it is a spoke. -/
private theorem isSpoke_concat (hP : IsPathFrom G (X ++ [z]) r z)
    (hv : ∀ x ∈ X ++ [z], (G.Adj v x ↔ x = r)) (hz : VertexComplete G z Y)
    (hX : ∀ x ∈ X, ¬ VertexComplete G x Y) : IsSpoke G Y v (X ++ [z]) r z := by
  refine ⟨hP, hv, List.forall_mem_append.mpr ⟨fun x hx => iff_of_false (hX x hx) ?_, by simp [hz]⟩⟩
  rintro rfl
  exact hX x hx hz

/-- If `v` is adjacent to one end of `R`, then it is adjacent to the other end. Otherwise `v` and
the neighbour of the other end among `a` and `b` close `R` to a hole of odd length. -/
private theorem adj_first_iff_adj_last (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G)
    (hR : IsPathFrom G R r s) : G.Adj v r ↔ G.Adj v s := by
  obtain ⟨w, hw, -⟩ := h.exists_complete
  have hvR := h.not_adj_interior hG
  have hlen : 1 ≤ pathLength R := by
    have := List.length_pos_of_mem hw
    rw [length_interior] at this
    rw [pathLength]
    omega
  have hodd := h.odd_rest hG.isBerge
  rw [hR.isPathList.length_eq_pathLength_add_one, Nat.odd_add_one] at hodd
  refine ⟨fun hvr => by_contra fun hvs => hodd ?_, fun hvs => by_contra fun hvr => hodd ?_⟩
  · exact odd_pathLength_of_two_attachments hG.isBerge hR hlen h.left.adj
      (hR.adj_iff_eq_first hvr hvs hvR)
      fun x hx => by simpa using (h.adj_left_rest hR h.first_mem_left hx).2
  · exact odd_pathLength_of_two_attachments hG.isBerge hR hlen h.right.adj.symm
      (fun x hx => h.adj_last_right_iff hR hx) (hR.adj_iff_eq_last hvr hvs hvR)

/-- The neighbours of `v` on `R` are the two ends of `R`. If `v` had no neighbour on `R`, then `b`
and `R` up to its first `Y`-complete vertex would form a spoke. Together with `A` this contradicts
the result on two spokes with an odd number of vertices. -/
private theorem adj_rest_iff (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G)
    (hR : IsPathFrom G R r s) : ∀ x ∈ R, (G.Adj v x ↔ x = r ∨ x = s) := by
  have hvR := h.not_adj_interior hG
  have hvrs := h.adj_first_iff_adj_last hG hR
  have hvx : ∀ x ∈ R, G.Adj v x → x = r ∨ x = s := fun x hx hvx =>
    (hR.eq_or_eq_or_mem_interior hx).imp_right fun hx => hx.resolve_right fun hx => hvR x hx hvx
  suffices hvr : G.Adj v r from
    fun x hx => ⟨hvx x hx, by rintro (rfl | rfl); exacts [hvr, hvrs.mp hvr]⟩
  by_contra hvr
  have hvR' : ∀ x ∈ R, ¬ G.Adj v x := fun x hx hvx' => by
    rcases hvx x hx hvx' with rfl | rfl
    exacts [hvr hvx', hvr (hvrs.mpr hvx')]
  -- otherwise `b` followed by `R` up to its first complete vertex is a spoke
  obtain ⟨w, hw, hwY⟩ := h.exists_complete
  obtain ⟨hwR, hwr, hws⟩ := hR.mem_interior_iff.mp hw
  obtain ⟨X, z, Z, rfl, hz, hX⟩ := exists_split_first (Q := fun w => VertexComplete G w Y)
    ⟨w, hwR, hwY⟩
  have hXR : ∀ x ∈ X ++ [z], x ∈ X ++ z :: Z := by simp; tauto
  have hbR : ∀ x ∈ X ++ z :: Z, b ≠ x := fun x hx => (h.adj_right_rest hR h.last_mem_right hx).1
  have hS : IsSpoke G Y v (b :: X ++ [z]) b z := isSpoke_concat
    (hR.of_append_cons.1.cons_of_seesOnly ⟨fun hb => hbR b (hXR b hb) rfl,
      fun x hx => h.adj_last_right_iff hR (hXR x hx)⟩)
    (List.forall_mem_cons.mpr ⟨by simp [h.right.adj], fun x hx =>
      iff_of_false (hvR' x (hXR x hx)) (hbR x (hXR x hx)).symm⟩)
    hz (List.forall_mem_cons.mpr ⟨h.not_complete_right, hX⟩)
  have hXeven := h.even_length_before hG.isBerge hz hX
  obtain ⟨h3, h4⟩ := h.left.length_add_eq_three hG.toInF5 h.anticonnected h.not_complete hS
    (fun x hx => List.forall_mem_cons.mpr
      ⟨by simpa [h.ne_right.symm] using h.adj_left_right hx h.last_mem_right, fun y hy =>
        ⟨(h.adj_left_rest hR hx (hXR y hy)).1, h.not_adj_left_before (h.ne_nil_after hX) hx hy⟩⟩)
    (by
      have := h.odd_left
      simp only [List.length_cons, List.length_append, List.length_nil]
      grind)
  obtain rfl : X = [] := by
    have := h.left.length_pos
    simp only [List.length_cons, List.length_append, List.length_nil] at h3
    exact List.length_eq_zero_iff.mp (by omega)
  rcases h4 w hwY with hwv | ⟨x, hx, -, hwx⟩ | ⟨x, hx, hxz, hwx⟩
  · exact hvR w hw hwv.symm
  · exact hws ((h.adj_left_rest hR hx hwR).2.mp hwx.symm).2
  · obtain rfl : x = b := by simpa [hxz] using hx
    exact hwr ((h.adj_last_right_iff hR hwR).mp hwx.symm)

/-- The path `R` up to its first `Y`-complete vertex is a spoke. -/
private theorem isSpoke_before (h : SpokeRim G Y v A B (X ++ z :: Z) a b c d) (hG : InF6 G)
    (hR : IsPathFrom G (X ++ z :: Z) r s) (hz : VertexComplete G z Y)
    (hX : ∀ w ∈ X, ¬ VertexComplete G w Y) : IsSpoke G Y v (X ++ [z]) r z := by
  have hs := hR.last_notMem (h.ne_nil_after hX)
  refine isSpoke_concat hR.of_append_cons.1 (fun x hx => ?_) hz hX
  rw [h.adj_rest_iff hG hR x (by simp at hx ⊢; tauto), or_iff_left fun hxs : x = s => hs (hxs ▸ hx)]

/-- The path `R` from its last `Y`-complete vertex on, read backwards, is a spoke. -/
private theorem isSpoke_after (h : SpokeRim G Y v A B (X ++ z :: Z) a b c d) (hG : InF6 G)
    (hR : IsPathFrom G (X ++ z :: Z) r s) (hz : VertexComplete G z Y)
    (hZ : ∀ w ∈ Z, ¬ VertexComplete G w Y) : IsSpoke G Y v (z :: Z).reverse s z := by
  obtain ⟨w, hw, hwY⟩ := h.exists_complete
  have hr := hR.first_notMem hw fun hw => hZ w hw hwY
  have hP := hR.of_append_cons.2.reverse
  rw [List.reverse_cons] at hP ⊢
  refine isSpoke_concat hP (fun x hx => ?_) hz (by simpa using hZ)
  have hx : x ∈ z :: Z := by simpa [or_comm] using hx
  rw [h.adj_rest_iff hG hR x (List.mem_append_right X hx),
    or_iff_right fun hxr : x = r => hr (hxr ▸ hx)]

/-- After its last `Y`-complete vertex the path `R` has an odd number of vertices. This holds since
the path from this vertex along `R` and `A` to `c` has `Y`-complete ends, and `d` has no neighbour
in its interior. -/
private theorem odd_length_after (h : SpokeRim G Y v A B (X ++ z :: Z) a b c d) (hG : InF6 G)
    (hz : VertexComplete G z Y) (hZ : ∀ w ∈ Z, ¬ VertexComplete G w Y) : Odd Z.length := by
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  obtain ⟨w, hw, hwY⟩ := h.exists_complete
  obtain ⟨hwR, hwr, -⟩ := hR.mem_interior_iff.mp hw
  have hr := hR.first_notMem hw fun hw => hZ w hw hwY
  have hTR : ∀ x ∈ z :: Z, x ∈ X ++ z :: Z := fun x hx => List.mem_append_right X hx
  have hZne : Z ≠ [] := by
    rintro rfl
    have := h.right.even_length_add hG.isBerge h.anticonnected h.not_complete
      (h.isSpoke_after hG hR hz hZ)
      (fun x hx y hy => ?_) hwY (fun hwv => h.not_adj_interior hG w hw hwv.symm)
      (fun x hx hwx => ?_)
      fun x hx _ => List.mem_singleton.mp hx
    · have h1 := h.even_right
      simp only [List.length_reverse, List.length_singleton] at this
      grind
    · rw [List.mem_reverse] at hx hy
      have hyr : y ≠ r := fun hyr => hr (hyr ▸ hy)
      simpa [hyr] using h.adj_right_rest hR hx (hTR y hy)
    · exact (hwr ((h.adj_right_rest hR (List.mem_reverse.mp hx) hwR).2.mp hwx.symm).2).elim
  have hAT : ∀ x ∈ z :: Z, ∀ y ∈ A, y ≠ x ∧ (G.Adj y x ↔ y = a ∧ x = s) :=
    fun x hx y hy => h.adj_left_rest hR hy (hTR x hx)
  have hP : IsPathFrom G (z :: Z ++ A) z c := hR.of_append_cons.2.append h.left.isPathFrom
    (fun x hx hx' => (hAT x hx x hx').1 rfl) fun x hx y hy => by
      rw [G.adj_comm, (hAT x hx y hy).2, and_comm]
  have hlen : pathLength (z :: Z ++ A) = Z.length + A.length := by simp [pathLength]
  have h1 := h.left.length_pos
  have h2 := List.length_pos_iff.mpr hZne
  have := even_pathLength_of_no_interior_adj hG.isBerge hP (by omega) h.anticonnected
    (hP.not_vertexComplete_interior_of_only_ends fun x hx hxY => ?_) hz h.left.complete
    h.right.complete fun x hx hdx => ?_
  · have h3 := h.odd_left
    rw [hlen] at this
    grind
  · rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl ((List.mem_cons.mp hx).resolve_right fun hx => hZ x hx hxY)
    · exact Or.inr ((h.left.vertexComplete_iff x hx).mp hxY)
  · obtain ⟨hx, -, hxc⟩ := hP.mem_interior_iff.mp hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.not_adj_first_right (hTR x hx) hdx
    · exact hxc ((h.adj_left_right hx h.first_mem_right).2.mp hdx.symm).1

/-- In a graph of the class `F₆`, the path `R` also consists of two joined spokes. -/
theorem exists_swap (h : SpokeRim G Y v A B R a b c d) (hG : InF6 G) :
    ∃ U T r s z z', R = U ++ T ∧ SpokeRim G Y v U T (A ++ B) r s z z' := by
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  obtain ⟨w, hw, hwY⟩ := h.exists_complete
  have hRodd := h.odd_rest hG.isBerge
  -- the first complete vertex `z` and the last complete vertex `z'` of `R`
  obtain ⟨X, z, Z, rfl, hz, hX⟩ := exists_split_first (Q := fun w => VertexComplete G w Y)
    ⟨w, interior_subset hw, hwY⟩
  have hXeven := h.even_length_before hG.isBerge hz hX
  have hU := h.isSpoke_before hG hR hz hX
  obtain ⟨M, z', N, hsplit, hz', hN⟩ := exists_split_last (Q := fun w => VertexComplete G w Y)
    ⟨z, List.mem_cons_self (l := Z), hz⟩
  have hRM : X ++ z :: Z = (X ++ M) ++ z' :: N := by rw [hsplit, List.append_assoc]
  have hNodd := (hRM ▸ h).odd_length_after hG hz' hN
  have hT := (hRM ▸ h).isSpoke_after hG (hRM ▸ hR) hz' hN
  -- these two spokes are consecutive, since their numbers of vertices have different parity
  obtain ⟨rfl, rfl⟩ : M = [z] ∧ Z = z' :: N := by
    cases M with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
      simp only [List.length_append, List.length_cons] at hRodd
      grind
    | cons m M =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
      obtain rfl : M = [] := by
        by_contra hM
        have hR' : IsPathList G (X ++ [z] ++ M ++ z' :: N) := by simpa using hR.isPathList
        have hXR : ∀ x ∈ X ++ [z], x ∈ X ++ z :: (M ++ z' :: N) := by simp; tauto
        have hNR : ∀ x ∈ (z' :: N).reverse, x ∈ X ++ z :: (M ++ z' :: N) := by simp; tauto
        have := hU.even_length_add hG.isBerge h.anticonnected h.not_complete hT
          (fun x hx y hy => ⟨?_, hR'.not_adj_of_append hM hx (List.mem_reverse.mp hy)⟩)
          h.right.complete h.not_adj_right
          (fun x hx hdx => (h.not_adj_first_right (hXR x hx) hdx).elim)
          fun x hx hdx => (h.not_adj_first_right (hNR x hx) hdx).elim
        · simp only [List.length_append, List.length_reverse, List.length_cons] at this
          grind
        · rintro rfl
          exact List.disjoint_of_nodup_append hR'.nodup (List.mem_append_left M hx)
            (List.mem_reverse.mp hy)
      exact ⟨rfl, rfl⟩
  refine ⟨X ++ [z], z' :: N, r, s, z, z', by simp, ⟨?_, ?_, h.anticonnected, h.not_complete, hU,
    hT, by simpa using hXeven.add_one, by simpa using hNodd.add_one, d, ?_, h.right.complete⟩⟩
  · simpa using h.isHoleList.append_comm
  · have := h.notMem
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto
  · exact h.isPathFrom_append.mem_interior_iff.mpr
      ⟨List.mem_append_right A h.first_mem_right,
        (h.adj_left_right h.first_mem_left h.first_mem_right).1.symm, h.ne_right⟩

end SpokeRim

end PaperLib.PerfectGraph
