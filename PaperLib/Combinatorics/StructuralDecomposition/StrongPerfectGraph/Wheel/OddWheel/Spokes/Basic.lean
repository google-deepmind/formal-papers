/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Spoke
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Two joined spokes on a rim

Let `v` be a vertex and `Y` a set. Suppose that a hole consists of the paths `A`, `B` and `R` in
this order, where `A` and the reverse of `B` are spokes for `v`, `A` has an odd number of vertices
and `B` has an even number. This is what is left to exclude in the proof that a path of the rim
between two consecutive neighbours of `v` of opposite wheel parity has length one. This file sets up
this situation.

## Main definitions

* `SpokeRim`: a hole that consists of two joined spokes and a path

## Main results

* `SpokeRim.even_length_before`: the parity of the position of the first `Y`-complete vertex of `R`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (step (1) in the proof of 16.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {Y : Set V} {A B R X Z : List V}
  {a b c d r s v w x z : V}

/-- The paths `A`, `B` and `R` form a hole in this order. The set `Y` is anticonnected, and the
vertex `v` is off the hole and not `Y`-complete. The path `A` runs from the neighbour `a` of `v` to
the `Y`-complete vertex `c`, the path `B` runs from the `Y`-complete vertex `d` to the neighbour `b`
of `v`, and there are no other such vertices on them. The path `A` has an odd number of vertices,
`B` has an even number, and `R` has an internal `Y`-complete vertex. It follows that `Y` contains
neither `v` nor a vertex of the hole, see `SpokeRim.notMem_hub`. -/
structure SpokeRim (G : SimpleGraph V) (Y : Set V) (v : V) (A B R : List V) (a b c d : V) :
    Prop where
  /-- The three paths form a hole. -/
  isHoleList : IsHoleList G ((A ++ B) ++ R)
  /-- The vertex `v` is off the hole. -/
  notMem : v ∉ (A ++ B) ++ R
  /-- The set `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- The vertex `v` is not `Y`-complete. -/
  not_complete : ¬ VertexComplete G v Y
  /-- The path `A` is a spoke from `a` to `c`. -/
  left : IsSpoke G Y v A a c
  /-- The path `B`, read backwards, is a spoke from `b` to `d`. -/
  right : IsSpoke G Y v B.reverse b d
  /-- The path `A` has an odd number of vertices. -/
  odd_left : Odd A.length
  /-- The path `B` has an even number of vertices. -/
  even_right : Even B.length
  /-- Some internal vertex of `R` is `Y`-complete. -/
  exists_complete : ∃ w ∈ interior R, VertexComplete G w Y

namespace SpokeRim

/-- The path `B` runs from `d` to `b`. -/
theorem isPathFrom_right (h : SpokeRim G Y v A B R a b c d) : IsPathFrom G B d b := by
  simpa using h.right.isPathFrom.reverse

/-- The vertex `a` is on `A`. -/
theorem first_mem_left (h : SpokeRim G Y v A B R a b c d) : a ∈ A :=
  h.left.isPathFrom.ends_mem.1

/-- The vertex `c` is on `A`. -/
theorem last_mem_left (h : SpokeRim G Y v A B R a b c d) : c ∈ A :=
  h.left.isPathFrom.ends_mem.2

/-- The vertex `d` is on `B`. -/
theorem first_mem_right (h : SpokeRim G Y v A B R a b c d) : d ∈ B :=
  h.isPathFrom_right.ends_mem.1

/-- The vertex `b` is on `B`. -/
theorem last_mem_right (h : SpokeRim G Y v A B R a b c d) : b ∈ B :=
  h.isPathFrom_right.ends_mem.2

/-- The path `R` is not empty. -/
private theorem ne_nil (h : SpokeRim G Y v A B R a b c d) : R ≠ [] := by
  obtain ⟨w, hw, -⟩ := h.exists_complete
  exact List.ne_nil_of_mem (interior_subset hw)

/-- The paths `A` and `B` together form a path from `a` to `b`. -/
theorem isPathFrom_append (h : SpokeRim G Y v A B R a b c d) : IsPathFrom G (A ++ B) a b :=
  ⟨h.isHoleList.isPathList_of_append (by simp [h.left.isPathFrom.ne_nil]) h.ne_nil,
    by simp [h.left.isPathFrom.head?_eq], by
      rw [List.getLast?_append, h.isPathFrom_right.getLast?_eq]; rfl⟩

/-- The rest `R` of the hole is a path. -/
theorem exists_isPathFrom (h : SpokeRim G Y v A B R a b c d) : ∃ r s, IsPathFrom G R r s :=
  ⟨_, _, IsPathList.isPathFrom (h.isHoleList.append_comm.isPathList_of_append
    h.ne_nil h.isPathFrom_append.ne_nil)⟩

/-- The paths `A` and `B` are disjoint and joined only by the edge `cd`. -/
theorem adj_left_right (h : SpokeRim G Y v A B R a b c d) (hx : x ∈ A) (hz : z ∈ B) :
    x ≠ z ∧ (G.Adj x z ↔ x = c ∧ z = d) :=
  ⟨fun hxz => List.disjoint_of_nodup_append h.isPathFrom_append.nodup hx (hxz ▸ hz),
    h.isPathFrom_append.isPathList.adj_iff_of_append h.left.isPathFrom h.isPathFrom_right hx hz⟩

/-- The path formed by `A` and `B` is disjoint from `R`, and joined to it only by two edges between
the ends. -/
theorem adj_append_rest (h : SpokeRim G Y v A B R a b c d) (hR : IsPathFrom G R r s)
    (hx : x ∈ A ++ B) (hz : z ∈ R) :
    x ≠ z ∧ (G.Adj x z ↔ (x = b ∧ z = r) ∨ (x = a ∧ z = s)) :=
  ⟨fun hxz => List.disjoint_of_nodup_append h.isHoleList.nodup hx (hxz ▸ hz),
    h.isHoleList.joinedAtEnds_of_append h.isPathFrom_append hR _ hx _ hz⟩

/-- The path `A` is disjoint from `R`, and joined to it only by the edge between `a` and the last
vertex of `R`. -/
theorem adj_left_rest (h : SpokeRim G Y v A B R a b c d) (hR : IsPathFrom G R r s) (hx : x ∈ A)
    (hz : z ∈ R) : x ≠ z ∧ (G.Adj x z ↔ x = a ∧ z = s) := by
  have hne : x ≠ b := (h.adj_left_right hx h.last_mem_right).1
  simpa [hne] using h.adj_append_rest hR (List.mem_append_left B hx) hz

/-- The path `B` is disjoint from `R`, and joined to it only by the edge between `b` and the first
vertex of `R`. -/
theorem adj_right_rest (h : SpokeRim G Y v A B R a b c d) (hR : IsPathFrom G R r s) (hx : x ∈ B)
    (hz : z ∈ R) : x ≠ z ∧ (G.Adj x z ↔ x = b ∧ z = r) := by
  have hne : x ≠ a := (h.adj_left_right h.first_mem_left hx).1.symm
  simpa [hne] using h.adj_append_rest hR (List.mem_append_right A hx) hz

/-- On the path `R` the vertex `b` is adjacent only to the first vertex. -/
theorem adj_last_right_iff (h : SpokeRim G Y v A B R a b c d) (hR : IsPathFrom G R r s)
    (hx : x ∈ R) : G.Adj b x ↔ x = r := by
  simpa using (h.adj_right_rest hR h.last_mem_right hx).2

/-- If `z` is not the last vertex of `R`, then `A` has no neighbour among the vertices of `R` up to
`z`. -/
theorem not_adj_left_before (h : SpokeRim G Y v A B (X ++ z :: Z) a b c d) (hZ : Z ≠ [])
    (hx : x ∈ A) (hw : w ∈ X ++ [z]) : ¬ G.Adj x w := fun hxw => by
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  have hwR : w ∈ X ++ z :: Z := by simp at hw ⊢; tauto
  exact hR.last_notMem hZ (((h.adj_left_rest hR hx hwR).2.mp hxw).2 ▸ hw)

/-- If no vertex of `R` before `z` is `Y`-complete, then `z` is not the last vertex of `R`. -/
theorem ne_nil_after (h : SpokeRim G Y v A B (X ++ z :: Z) a b c d)
    (hX : ∀ w ∈ X, ¬ VertexComplete G w Y) : Z ≠ [] := by
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  obtain ⟨w, hw, hwY⟩ := h.exists_complete
  exact hR.ne_nil_of_mem_interior hw fun hw => hX w hw hwY

/-- The vertices `b` and `d` are different, since `B` has an even number of vertices. -/
theorem ne_right (h : SpokeRim G Y v A B R a b c d) : d ≠ b := by
  rintro rfl
  have := h.even_right
  simp [h.isPathFrom_right.eq_singleton_of_self] at this

/-- The vertex `d` is not adjacent to `v`. -/
theorem not_adj_right (h : SpokeRim G Y v A B R a b c d) : ¬ G.Adj d v := fun hdv =>
  h.ne_right ((h.right.adj_iff d (List.mem_reverse.mpr h.first_mem_right)).mp hdv.symm)

/-- The set `Y` contains neither `v` nor a vertex of the hole. Such a vertex would be adjacent to
the `Y`-complete vertices `c` and `d`. But `d` is not adjacent to `v`, and the hole has no
triangle. -/
theorem notMem_hub (h : SpokeRim G Y v A B R a b c d) (hx : x ∈ v :: ((A ++ B) ++ R)) : x ∉ Y :=
  fun hxY => by
    have hcx := h.left.complete x hxY
    have hdx := h.right.complete x hxY
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.not_adj_right hdx
    · exact h.isHoleList.no_triangle (by simp [h.last_mem_left]) (by simp [h.first_mem_right])
        hx ((h.adj_left_right h.last_mem_left h.first_mem_right).2.mpr ⟨rfl, rfl⟩) hdx hcx

/-- The vertex `d` has no neighbour on `R`. -/
theorem not_adj_first_right (h : SpokeRim G Y v A B R a b c d) (hx : x ∈ R) : ¬ G.Adj d x :=
  fun hdx => by
    obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
    exact h.ne_right ((h.adj_right_rest hR h.first_mem_right hx).2.mp hdx).1

/-- The vertex `b` is not `Y`-complete. -/
theorem not_complete_right (h : SpokeRim G Y v A B R a b c d) : ¬ VertexComplete G b Y := fun hb =>
  h.ne_right ((h.right.vertexComplete_iff b (List.mem_reverse.mpr h.last_mem_right)).mp hb).symm

/-- In a Berge graph the path `R` has an odd number of vertices. -/
theorem odd_rest (h : SpokeRim G Y v A B R a b c d) (hG : IsBerge G) : Odd R.length := by
  have h1 := hG.even_of_isHoleList h.isHoleList
  have h2 := h.odd_left
  have h3 := h.even_right
  rw [List.length_append, List.length_append] at h1
  grind

/-- Let `z` be the first `Y`-complete vertex of `R`. If the graph is Berge, then `R` has an even
number of vertices before `z`. This holds since the path from `d` along `B` and `R` to `z` has
`Y`-complete ends, and `c` has no neighbour in its interior. -/
theorem even_length_before [Finite V] (h : SpokeRim G Y v A B (X ++ z :: Z) a b c d)
    (hG : IsBerge G) (hz : VertexComplete G z Y) (hX : ∀ w ∈ X, ¬ VertexComplete G w Y) :
    Even X.length := by
  obtain ⟨r, s, hR⟩ := h.exists_isPathFrom
  have hBR : ∀ w ∈ B, ∀ w' ∈ X ++ [z], w ≠ w' ∧ (G.Adj w w' ↔ w = b ∧ w' = r) :=
    fun w hw w' hw' => h.adj_right_rest hR hw (by simp at hw' ⊢; tauto)
  have hP : IsPathFrom G (B ++ (X ++ [z])) d z := h.isPathFrom_right.append hR.of_append_cons.1
    (fun w hw hw' => (hBR w hw w hw').1 rfl) fun w hw w' hw' => (hBR w hw w' hw').2
  have hlen : pathLength (B ++ (X ++ [z])) = B.length + X.length := by simp [pathLength]
  have hB2 : 2 ≤ B.length := h.isPathFrom_right.two_le_length_of_ends_ne h.ne_right
  have := even_pathLength_of_no_interior_adj hG hP (by omega) h.anticonnected
    (hP.not_vertexComplete_interior_of_only_ends fun w hw hwY => ?_) h.right.complete hz
    h.left.complete fun w hw hcw => ?_
  · rw [hlen, Nat.even_add] at this
    exact this.mp h.even_right
  · rcases List.mem_append.mp hw with hw | hw
    · exact Or.inl ((h.right.vertexComplete_iff w (List.mem_reverse.mpr hw)).mp hwY)
    · exact Or.inr (List.mem_singleton.mp
        ((List.mem_append.mp hw).resolve_left fun hw => hX w hw hwY))
  · obtain ⟨hw, hwd, -⟩ := hP.mem_interior_iff.mp hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hwd ((h.adj_left_right h.last_mem_left hw).2.mp hcw).2
    · exact h.not_adj_left_before (h.ne_nil_after hX) h.last_mem_left hw hcw

end SpokeRim

/-! ### Example -/

section Example

/-- The hole `0, 1, 2, 3, 4, 5`, the vertex `6` adjacent to `0` and `2`, and the vertex `7` adjacent
to `0`, `1` and `4`. -/
private def spokeRimWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y =>
    (x.val < 6 ∧ y.val < 6 ∧ y.val = (x.val + 1) % 6) ∨ (x = 6 ∧ (y = 0 ∨ y = 2)) ∨
      (x = 7 ∧ (y = 0 ∨ y = 1 ∨ y = 4))

private instance : DecidableRel spokeRimWitness.Adj := fun x y => by
  unfold spokeRimWitness; infer_instance

/-- The hole `0, 1, 2, 3, 4, 5` consists of the spokes `0` and `2-1` for the vertex `6` and the set
`{7}`, and of the path `3-4-5`, whose internal vertex `4` is adjacent to `7`. -/
example : SpokeRim spokeRimWitness {7} 6 [0] [1, 2] [3, 4, 5] 0 2 0 1 where
  isHoleList := by
    refine ⟨by decide, by decide, fun i j hi hj => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  notMem := by decide
  anticonnected := anticonnectedSet_singleton 7
  not_complete := by simp only [vertexComplete_singleton]; decide
  left := ⟨isPathFrom_singleton _ 0, by decide, by simp only [vertexComplete_singleton]; decide⟩
  right := ⟨isPathFrom_pair (by decide), by decide, by
    simp only [vertexComplete_singleton]; decide⟩
  odd_left := by decide
  even_right := by decide
  exists_complete := ⟨4, by simp [interior], vertexComplete_singleton.mpr (by decide)⟩

end Example

end PaperLib.PerfectGraph
