/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Spokes

Let `v` be a vertex and `Y` a set. A spoke is a path whose first vertex is its only neighbour of `v`
and whose last vertex is its only `Y`-complete vertex. A path with exactly two `Y`-complete vertices
that are adjacent is cut by the edge between them into two spokes for the neighbours of its ends.

Let `F` be a path from `v` to `w` without `Y`-complete vertices, and let `X` and `Z` be spokes for
`v` and `w`. If there are no other edges between `F`, `X` and `Z`, then they form a path with
`Y`-complete ends and no other `Y`-complete vertex. So the results on such paths control the numbers
of vertices of `F`, `X` and `Z`.

## Main definitions

* `IsSpoke`: a path from a neighbour of `v` to a `Y`-complete vertex
* `JoinedSpokes`: two spokes joined by a path

## Main results

* `IsPathFrom.exists_isSpoke_append`: an edge between the two `Y`-complete vertices of a path cuts
  it into spokes
* `JoinedSpokes.length_add_eq_four`: the path and the spokes have an odd number of vertices
  together, or this number is four
* `IsSpoke.even_length_add`, `IsSpoke.length_add_eq_three`: the case of two spokes for one vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {Y : Set V} {F P X Z : List V}
  {a b c d p q u v w x z : V}

/-- A path `X` from a neighbour `p` of `v` to a `Y`-complete vertex `x`, such that `X` contains no
other neighbour of `v` and no other `Y`-complete vertex. -/
structure IsSpoke (G : SimpleGraph V) (Y : Set V) (v : V) (X : List V) (p x : V) : Prop where
  /-- The list is a path from `p` to `x`. -/
  isPathFrom : IsPathFrom G X p x
  /-- The first vertex is the only neighbour of `v`. -/
  adj_iff : ∀ w ∈ X, (G.Adj v w ↔ w = p)
  /-- The last vertex is the only `Y`-complete vertex. -/
  vertexComplete_iff : ∀ w ∈ X, (VertexComplete G w Y ↔ w = x)

/-- Let `P` be a path from `a` to `b` with exactly two `Y`-complete vertices `c` and `d`, which are
adjacent. Let `v` be adjacent to `a`, let `w` be adjacent to `b`, and let neither of them have a
neighbour inside `P`. Then the edge `cd` cuts `P` into a spoke for `v` and a spoke for `w`. -/
theorem IsPathFrom.exists_isSpoke_append (hP : IsPathFrom G P a b) (hva : G.Adj v a)
    (hwb : G.Adj w b) (hv : ∀ x ∈ P, G.Adj v x → x = a ∨ x = b)
    (hw : ∀ x ∈ P, G.Adj w x → x = a ∨ x = b) (hPY : {x | x ∈ P ∧ VertexComplete G x Y} = {c, d})
    (hcd : G.Adj c d) : ∃ A B s t, P = A ++ B ∧ IsSpoke G Y v A a s ∧
    IsSpoke G Y w B.reverse b t := by
  have hPY : ∀ x, x ∈ P ∧ VertexComplete G x Y ↔ x = c ∨ x = d := Set.ext_iff.mp hPY
  have key : ∀ {A B c d}, P = A ++ B → (∀ x, x ∈ P ∧ VertexComplete G x Y ↔ x = c ∨ x = d) →
      IsPathFrom G A a c → IsPathFrom G B d b →
      ∃ A B s t, P = A ++ B ∧ IsSpoke G Y v A a s ∧ IsSpoke G Y w B.reverse b t := by
    rintro A B c d rfl hPY hA hB
    have hdisj := List.disjoint_of_nodup_append hP.nodup
    obtain ⟨haA, hcA⟩ := hA.ends_mem
    obtain ⟨hdB, hbB⟩ := hB.ends_mem
    refine ⟨A, B, c, d, rfl, ⟨hA, fun x hx => ⟨fun hvx => ?_, by rintro rfl; exact hva⟩,
      fun x hx => ⟨fun hxY => ?_, ?_⟩⟩, hB.reverse,
      fun x hx => ⟨fun hwx => ?_, by rintro rfl; exact hwb⟩, fun x hx => ⟨fun hxY => ?_, ?_⟩⟩
    · exact (hv x (List.mem_append_left B hx) hvx).resolve_right fun h => hdisj hx (h ▸ hbB)
    · exact ((hPY x).mp ⟨List.mem_append_left B hx, hxY⟩).resolve_right fun h =>
        hdisj hx (h ▸ hdB)
    · rintro rfl
      exact ((hPY x).mpr (Or.inl rfl)).2
    · rw [List.mem_reverse] at hx
      exact (hw x (List.mem_append_right A hx) hwx).resolve_left fun h => hdisj (h ▸ haA) hx
    · rw [List.mem_reverse] at hx
      exact ((hPY x).mp ⟨List.mem_append_right A hx, hxY⟩).resolve_left fun h =>
        hdisj (h ▸ hcA) hx
    · rintro rfl
      exact ((hPY x).mpr (Or.inr rfl)).2
  obtain ⟨A, B, hAB, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩ := hP.exists_append_of_adj
    ((hPY c).mpr (Or.inl rfl)).1 ((hPY d).mpr (Or.inr rfl)).1 hcd
  exacts [key hAB hPY hA hB, key hAB (fun x => (hPY x).trans or_comm) hA hB]

/-- The path `F` from `v` to `w` has no `Y`-complete vertex, `X` is a spoke for `v`, and `Z` is a
spoke for `w`. These three paths are disjoint, and there are no edges between them other than the
edge between `v` and `X` and the edge between `w` and `Z`. -/
structure JoinedSpokes (G : SimpleGraph V) (Y : Set V) (F X Z : List V) (v w p q x z : V) :
    Prop where
  /-- The list `F` is a path from `v` to `w`. -/
  isPathFrom : IsPathFrom G F v w
  /-- No vertex of `F` is `Y`-complete. -/
  not_complete : ∀ u ∈ F, ¬ VertexComplete G u Y
  /-- The path `X` is a spoke for `v`. -/
  left : IsSpoke G Y v X p x
  /-- The path `Z` is a spoke for `w`. -/
  right : IsSpoke G Y w Z q z
  /-- Only `v` has a neighbour on `X`. -/
  eq_left : ∀ u ∈ F, ∀ u' ∈ X, u ≠ u' ∧ (G.Adj u u' → u = v)
  /-- Only `w` has a neighbour on `Z`. -/
  eq_right : ∀ u ∈ F, ∀ u' ∈ Z, u ≠ u' ∧ (G.Adj u u' → u = w)
  /-- There are no edges between the two spokes. -/
  not_adj : ∀ u ∈ X, ∀ u' ∈ Z, u ≠ u' ∧ ¬ G.Adj u u'

namespace IsSpoke

/-- The last vertex of a spoke is `Y`-complete. -/
theorem complete (hX : IsSpoke G Y v X p x) : VertexComplete G x Y :=
  (hX.vertexComplete_iff x hX.isPathFrom.ends_mem.2).mpr rfl

/-- The first vertex of a spoke is adjacent to `v`. -/
theorem adj (hX : IsSpoke G Y v X p x) : G.Adj v p :=
  (hX.adj_iff p hX.isPathFrom.ends_mem.1).mpr rfl

/-- A spoke has at least one vertex. -/
theorem length_pos (hX : IsSpoke G Y v X p x) : 0 < X.length :=
  hX.isPathFrom.isPathList.length_pos

/-- A spoke with only one vertex consists of `p`, and `p` is also its last vertex. -/
theorem eq_singleton (hX : IsSpoke G Y v X p x) (h : X.length = 1) : X = [p] ∧ x = p := by
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h
  obtain rfl : y = p := by simpa using hX.isPathFrom.head?_eq
  obtain rfl : y = x := by simpa using hX.isPathFrom.getLast?_eq
  exact ⟨rfl, rfl⟩

/-- If a spoke has only one vertex, then its first vertex is `Y`-complete. -/
theorem complete_of_length_eq_one (hX : IsSpoke G Y v X p x) (h : X.length = 1) :
    VertexComplete G p Y :=
  (hX.eq_singleton h).2 ▸ hX.complete

end IsSpoke

namespace JoinedSpokes

variable (h : JoinedSpokes G Y F X Z v w p q x z)
include h

/-- The three paths form a path from `x` to `z`. -/
theorem isPathFrom_append : IsPathFrom G (X.reverse ++ (F ++ Z)) x z := by
  have hF := h.isPathFrom.ends_mem
  refine h.left.isPathFrom.reverse.append
    (h.isPathFrom.append h.right.isPathFrom (fun u hu hu' => (h.eq_right u hu u hu').1 rfl)
      fun u hu u' hu' => ⟨fun huu' => ?_, ?_⟩)
    (fun u hu hu' => ?_) fun u hu u' hu' => ⟨fun huu' => ?_, ?_⟩
  · obtain rfl := (h.eq_right u hu u' hu').2 huu'
    exact ⟨rfl, (h.right.adj_iff u' hu').mp huu'⟩
  · rintro ⟨rfl, rfl⟩
    exact h.right.adj
  · rw [List.mem_reverse] at hu
    rcases List.mem_append.mp hu' with hu' | hu'
    exacts [(h.eq_left u hu' u hu).1 rfl, (h.not_adj u hu u hu').1 rfl]
  · rw [List.mem_reverse] at hu
    rcases List.mem_append.mp hu' with hu' | hu'
    · obtain rfl := (h.eq_left u' hu' u hu).2 huu'.symm
      exact ⟨(h.left.adj_iff u hu).mp huu'.symm, rfl⟩
    · exact ((h.not_adj u hu u' hu').2 huu').elim
  · rintro ⟨rfl, rfl⟩
    exact h.left.adj.symm

/-- The internal vertices of the path from `x` to `z`. -/
private theorem mem_interior (hu : u ∈ interior (X.reverse ++ (F ++ Z))) :
    u ∈ F ∨ (u ∈ X ∧ u ≠ x) ∨ (u ∈ Z ∧ u ≠ z) := by
  obtain ⟨hu, hux, huz⟩ := h.isPathFrom_append.mem_interior_iff.mp hu
  simp only [List.mem_append, List.mem_reverse] at hu
  tauto

/-- No internal vertex of the path from `x` to `z` is `Y`-complete. -/
private theorem not_complete_interior :
    ∀ u ∈ interior (X.reverse ++ (F ++ Z)), ¬ VertexComplete G u Y := fun u hu huY => by
  rcases h.mem_interior hu with hu | ⟨hu, hne⟩ | ⟨hu, hne⟩
  exacts [h.not_complete u hu huY, hne ((h.left.vertexComplete_iff u hu).mp huY),
    hne ((h.right.vertexComplete_iff u hu).mp huY)]

omit h in
/-- The number of edges of the path from `x` to `z`. -/
private theorem pathLength_append_add_one (hF : F ≠ []) :
    pathLength (X.reverse ++ (F ++ Z)) + 1 = X.length + F.length + Z.length := by
  have := List.length_pos_iff.mpr hF
  rw [pathLength, List.length_append, List.length_append, List.length_reverse]
  omega

/-- The path from `x` to `z` has at least two edges. -/
theorem two_le_pathLength : 2 ≤ pathLength (X.reverse ++ (F ++ Z)) := by
  have h1 := pathLength_append_add_one (X := X) (Z := Z) h.isPathFrom.ne_nil
  have h2 := List.length_pos_iff.mpr h.isPathFrom.ne_nil
  have h3 := h.left.length_pos
  have h4 := h.right.length_pos
  omega

/-- Let `G` be in the class `F₅` and let `Y` be anticonnected. If the three paths have an even
number of vertices together, then this number is four, and every `Y`-complete vertex is adjacent to
a vertex of `F` or to a vertex of the spokes other than their last vertices. -/
theorem length_add_eq_four [Finite V] (hG : InF5 G) (hY : AnticonnectedSet G Y)
    (heven : Even (X.length + F.length + Z.length)) :
    X.length + F.length + Z.length = 4 ∧ ∀ u, VertexComplete G u Y → (∃ u' ∈ F, G.Adj u u') ∨
      (∃ u' ∈ X, u' ≠ x ∧ G.Adj u u') ∨ ∃ u' ∈ Z, u' ≠ z ∧ G.Adj u u' := by
  rw [← pathLength_append_add_one h.isPathFrom.ne_nil, Nat.even_add_one, Nat.not_even_iff_odd]
    at heven
  rw [← pathLength_append_add_one h.isPathFrom.ne_nil]
  refine ⟨?_, fun u hu => ?_⟩
  · obtain ⟨_, _, h4, -⟩ := exists_odd_antipath_of_odd_path hG h.isPathFrom_append heven
      h.two_le_pathLength hY h.not_complete_interior h.left.complete h.right.complete
    rw [h4]
    rfl
  · obtain ⟨u', hu', huu'⟩ := exists_interior_adj_of_odd_path hG.isBerge h.isPathFrom_append heven
      h.two_le_pathLength hY h.not_complete_interior h.left.complete h.right.complete hu
    rcases h.mem_interior hu' with hu' | ⟨hu', hne⟩ | ⟨hu', hne⟩
    exacts [Or.inl ⟨u', hu', huu'⟩, Or.inr (Or.inl ⟨u', hu', hne, huu'⟩),
      Or.inr (Or.inr ⟨u', hu', hne, huu'⟩)]

end JoinedSpokes

namespace IsSpoke

/-- Two disjoint spokes for `v` with no edges between them are joined by `v`. -/
private theorem joinedSpokes (hv : ¬ VertexComplete G v Y) (hX : IsSpoke G Y v X p x)
    (hZ : IsSpoke G Y v Z q z)
    (hXZ : ∀ w ∈ X, ∀ w' ∈ Z, w ≠ w' ∧ ¬ G.Adj w w') : JoinedSpokes G Y [v] X Z v v p q x z := by
  have hvX : v ∉ X := fun h => (hXZ v h q hZ.isPathFrom.ends_mem.1).2 hZ.adj
  have hvZ : v ∉ Z := fun h => (hXZ p hX.isPathFrom.ends_mem.1 v h).2 hX.adj.symm
  refine ⟨isPathFrom_singleton G v, ?_, hX, hZ, ?_, ?_, hXZ⟩ <;>
    simp only [List.mem_singleton, forall_eq]
  exacts [hv, fun u hu => ⟨fun h => hvX (h ▸ hu), fun _ => trivial⟩,
    fun u hu => ⟨fun h => hvZ (h ▸ hu), fun _ => trivial⟩]

/-- Let `G` be Berge and let `Y` be anticonnected. Let `v` be a vertex that is not `Y`-complete. Let
two disjoint spokes for `v` have no edges between them. If some `Y`-complete vertex `u` is not
adjacent to `v` or to a vertex of the spokes other than their last vertices, then the two spokes
have an even number of vertices together. -/
theorem even_length_add [Finite V] (hG : IsBerge G) (hY : AnticonnectedSet G Y)
    (hv : ¬ VertexComplete G v Y) (hX : IsSpoke G Y v X p x) (hZ : IsSpoke G Y v Z q z)
    (hXZ : ∀ w ∈ X, ∀ w' ∈ Z, w ≠ w' ∧ ¬ G.Adj w w')
    (hu : VertexComplete G u Y) (huv : ¬ G.Adj u v) (huX : ∀ w ∈ X, G.Adj u w → w = x)
    (huZ : ∀ w ∈ Z, G.Adj u w → w = z) : Even (X.length + Z.length) := by
  have h := hX.joinedSpokes hv hZ hXZ
  have := even_pathLength_of_no_interior_adj hG h.isPathFrom_append h.two_le_pathLength hY
    h.not_complete_interior hX.complete hZ.complete hu fun w hw huw => by
      rcases h.mem_interior hw with hw | ⟨hw, hne⟩ | ⟨hw, hne⟩
      exacts [huv (List.mem_singleton.mp hw ▸ huw), hne (huX w hw huw), hne (huZ w hw huw)]
  have hlen := JoinedSpokes.pathLength_append_add_one (X := X) (Z := Z) h.isPathFrom.ne_nil
  rw [List.length_singleton] at hlen
  rwa [show X.length + Z.length = pathLength (X.reverse ++ ([v] ++ Z)) by omega]

/-- Let `G` be in the class `F₅` and let `Y` be anticonnected. Let `v` be a vertex that is not
`Y`-complete. Let two disjoint spokes for `v` have no edges between them. If they have an odd number
of vertices together, then this number is three, and every `Y`-complete vertex is adjacent to `v` or
to a vertex of the spokes other than their last vertices. -/
theorem length_add_eq_three [Finite V] (hG : InF5 G) (hY : AnticonnectedSet G Y)
    (hv : ¬ VertexComplete G v Y) (hX : IsSpoke G Y v X p x) (hZ : IsSpoke G Y v Z q z)
    (hXZ : ∀ w ∈ X, ∀ w' ∈ Z, w ≠ w' ∧ ¬ G.Adj w w')
    (hodd : Odd (X.length + Z.length)) :
    X.length + Z.length = 3 ∧ ∀ u, VertexComplete G u Y → G.Adj u v ∨
      (∃ w ∈ X, w ≠ x ∧ G.Adj u w) ∨ ∃ w ∈ Z, w ≠ z ∧ G.Adj u w := by
  obtain ⟨h1, h2⟩ := (hX.joinedSpokes hv hZ hXZ).length_add_eq_four hG hY (by
    rw [List.length_singleton]
    grind)
  rw [List.length_singleton] at h1
  exact ⟨by omega, by simpa using h2⟩

end IsSpoke

/-! ### Examples -/

section Examples

/-- The cycle `0-1-2-3-4-5-0`. -/
private def spokeWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b => b.val = (a.val + 1) % 6

private instance : DecidableRel spokeWitness.Adj := fun a b => by
  unfold spokeWitness; infer_instance

private theorem isSpoke_spokeWitness : IsSpoke spokeWitness {5} 2 [1, 0] 1 0 where
  isPathFrom := isPathFrom_pair (by decide)
  adj_iff := by decide
  vertexComplete_iff := by
    simp only [vertexComplete_singleton]
    decide

/-- The path `1-0` is a spoke for the vertex `2` and the set `{5}`. -/
example : IsSpoke spokeWitness {5} 2 [1, 0] 1 0 := isSpoke_spokeWitness

/-- The vertex `2` joins the spokes `1-0` and `3-4`. -/
example : JoinedSpokes spokeWitness {5} [2] [1, 0] [3, 4] 2 2 1 3 0 4 where
  isPathFrom := isPathFrom_singleton _ 2
  not_complete := by
    simp only [vertexComplete_singleton]
    decide
  left := isSpoke_spokeWitness
  right :=
    { isPathFrom := isPathFrom_pair (by decide)
      adj_iff := by decide
      vertexComplete_iff := by
        simp only [vertexComplete_singleton]
        decide }
  eq_left := by decide
  eq_right := by decide
  not_adj := by decide

end Examples

end PaperLib.PerfectGraph
