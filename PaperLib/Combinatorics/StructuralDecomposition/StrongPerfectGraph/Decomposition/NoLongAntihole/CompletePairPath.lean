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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.NoCompleteNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.CompleteToTwo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import Mathlib.Tactic.TypeStar

/-!
# A vertex complete to a pair sees an end of the path

Let `G` be in `F₁₁` with no balanced skew partition, and let `X, Y` be anticonnected and complete to
each other. Let `p` be a path with distinct ends `p₁` and `pₙ`, whose only `X`-complete vertex is
`p₁` and whose only `Y`-complete vertex is `pₙ`. This file shows that every vertex `z` complete to
`X ∪ Y` is adjacent to `p₁` or `pₙ`.

Suppose `z` misses both, and choose `X` maximal with these properties. Some path `Q` from `z` to
`p₁` has no internal vertex in `X` and no `X`-complete internal vertex. If `z` has a neighbour in
`p`, then `Q` can be taken in `p ∪ {z}`. The set `(Q \ {z}) ∪ p` is connected and contains
`X`-complete, `Y`-complete and `{z}`-complete vertices. By the result on three complete sets, it
contains a `Y`-complete neighbour `q` of `z`. Since `z` misses `pₙ`, the vertex `q` is not on `p`,
so it is the second vertex of `Q`, and `z` has no neighbour in `p`. By the maximality of `X`, the
vertex `q` misses `p₁`. So `Q` has at least four vertices, and every vertex of `Y` is `X`-complete
and adjacent to the first two vertices of `Q`. The result on complete vertices next to the start of
a path rules this out.

## Main results

* `adj_end_of_vertexComplete_pair`: the vertex `z` sees an end of the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be in `F₆` with no balanced skew partition. Let `p` be a path from `p₁` to `pₙ ≠ p₁`
that avoids `X` and whose only `X`-complete vertex is `p₁`. Let `z ≠ p₁` be `X`-complete. Then some
path `Q` from `z` to `p₁` has no internal vertex that lies in `X` or is `X`-complete. If `z` has a
neighbour in `p`, then every vertex of `Q` other than `z` lies in `p`. -/
private theorem exists_path_to_first_vertex [Finite V] (hG : InF6 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {X : Set V} {p : List V} {p₁ pₙ z : V}
    (hp : IsPathFrom G p p₁ pₙ) (hne : p₁ ≠ pₙ) (hpX : ∀ w ∈ p, w ∉ X)
    (hXp : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁)) (hzX : VertexComplete G z X)
    (hzp₁ : z ≠ p₁) :
    ∃ Q : List V, IsPathFrom G Q z p₁ ∧ (∀ w ∈ interior Q, w ∉ X ∧ ¬ VertexComplete G w X) ∧
      ((∃ w ∈ p, G.Adj z w) → ∀ w ∈ Q, w ≠ z → w ∈ p) := by
  obtain ⟨hp₁, hpₙ⟩ := hp.ends_mem
  by_cases hzp : ∃ w ∈ p, G.Adj z w
  · obtain ⟨Q, hQ, hQp⟩ := ConnectedSet.exists_isPathFrom
      (hp.isPathList.connectedSet_setOf_mem.union_singleton hzp) (Or.inr rfl) (Or.inl hp₁)
    refine ⟨Q, hQ, fun w hw => ?_, fun _ w hw hwz => (hQp w hw).resolve_right hwz⟩
    obtain ⟨hwQ, hwz, hwp₁⟩ := hQ.mem_interior_iff.mp hw
    have hwp : w ∈ p := (hQp w hwQ).resolve_right hwz
    exact ⟨hpX w hwp, fun h => hwp₁ ((hXp w hwp).mp h)⟩
  · have hXne : X.Nonempty := (not_vertexComplete_iff.mp fun h =>
      hne ((hXp pₙ hpₙ).mp h).symm).imp fun _ => And.left
    obtain ⟨hconn, hattach⟩ := (connectedSet_outside_complete_pair G hG hbsp
      {w | VertexComplete G w X} X ⟨z, hzX⟩ hXne fun _ hw x hx => hw x hx).2 fun h =>
        (h ▸ Set.mem_univ pₙ : pₙ ∈ {w | VertexComplete G w X} ∪ X).elim
          (fun h => hne ((hXp pₙ hpₙ).mp h).symm) (hpX pₙ hpₙ)
    have hnt : {w | VertexComplete G w X}.Nontrivial :=
      ⟨z, hzX, p₁, (hXp p₁ hp₁).mpr rfl, hzp₁⟩
    obtain ⟨Q, hQ, hQint⟩ := hconn.exists_path_interior_in (hattach hnt z hzX)
      (hattach hnt p₁ ((hXp p₁ hp₁).mpr rfl))
    exact ⟨Q, hQ, fun w hw => ⟨fun h => hQint w hw (Or.inr h), fun h => hQint w hw (Or.inl h)⟩,
      fun h => (hzp h).elim⟩

/-- Let `G` be in `F₁₁` with no balanced skew partition, and let `X, Y` be anticonnected and
complete to each other. Let `p` be a path with distinct ends `p₁` and `pₙ`, whose only `X`-complete
vertex is `p₁` and whose only `Y`-complete vertex is `pₙ`. Then every vertex complete to `X` and
to `Y` is adjacent to `p₁` or to `pₙ`. This is statement 24.5 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem adj_end_of_vertexComplete_pair [Finite V] (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {X Y : Set V} (hX : AnticonnectedSet G X)
    (hY : AnticonnectedSet G Y) (hXY : G.IsCompleteBetween X Y) {p : List V} {p₁ pₙ : V}
    (hp : IsPathFrom G p p₁ pₙ) (hne : p₁ ≠ pₙ) (hXp : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYp : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ)) {z : V} (hzX : VertexComplete G z X)
    (hzY : VertexComplete G z Y) : G.Adj z p₁ ∨ G.Adj z pₙ := by
  by_contra! ⟨hz₁, hzₙ⟩
  obtain ⟨hp₁, hpₙ⟩ := hp.ends_mem
  -- replace `X` by a maximal set `S` with the same properties
  obtain ⟨S, -, ⟨hS, hSY, hSp, hzS⟩, hmax⟩ := (Set.toFinite {S | AnticonnectedSet G S ∧
    G.IsCompleteBetween S Y ∧ (∀ w ∈ p, (VertexComplete G w S ↔ w = p₁)) ∧
      VertexComplete G z S}).exists_le_maximal (a := X) ⟨hX, hXY, hXp, hzX⟩
  have hpS : ∀ w ∈ p, w ∉ S := fun w hw hwS =>
    hzₙ ((hYp w hw).mp (fun _ h => hSY hwS h) ▸ hzS w hwS)
  have hzp₁ : z ≠ p₁ := by
    rintro rfl
    exact hne ((hYp z hp₁).mp hzY)
  obtain ⟨Q, hQ, hQS, hQp⟩ := exists_path_to_first_vertex hG.toInF6 hbsp hp hne hpS hSp hzS hzp₁
  have hQ2 := hQ.two_le_length_of_ends_ne hzp₁
  -- a `Y`-complete neighbour `q` of `z` in `(Q \ {z}) ∪ p`
  obtain ⟨q, hq, hqY, hzq⟩ :
      ∃ q ∈ ({w | w ∈ Q} \ {z}) ∪ {w | w ∈ p}, VertexComplete G q Y ∧ G.Adj q z := by
    obtain ⟨f, hf, i, j, hij, hi, hj⟩ := exists_vertex_complete_to_two_of_three hG
      (X := ![S, Y, {z}]) (F := ({w | w ∈ Q} \ {z}) ∪ {w | w ∈ p})
      (by simp [Fin.forall_fin_succ, hS, hY, anticonnectedSet_singleton])
      (fin3_pairs (fun _ _ h => h.symm) hSY (fun s hs w hw => hw ▸ (hzS s hs).symm)
        fun y hy w hw => hw ▸ (hzY y hy).symm)
      (hQ.connectedSet_sdiff_first.union hp.isPathList.connectedSet_setOf_mem
        (Or.inl ⟨p₁, ⟨hQ.ends_mem.2, hzp₁.symm⟩, hp₁⟩))
      (Fin.forall_fin_succ.mpr ⟨⟨p₁, Or.inr hp₁, (hSp p₁ hp₁).mpr rfl⟩, Fin.forall_fin_two.mpr
        ⟨⟨pₙ, Or.inr hpₙ, (hYp pₙ hpₙ).mpr rfl⟩, Q[1], Or.inl ⟨List.getElem_mem _,
          (hQ.adj_second hQ2).ne'⟩, vertexComplete_singleton.mpr (hQ.adj_second hQ2).symm⟩⟩)
    -- the only `S`-complete vertex of this set is `p₁`, which is neither `Y`-complete nor sees `z`
    have hfS : VertexComplete G f S → ¬ VertexComplete G f Y ∧ ¬ VertexComplete G f {z} := by
      intro h
      obtain rfl : f = p₁ := by
        rcases hf with ⟨hfQ, hfz⟩ | hf
        · exact by_contra fun hfp₁ =>
            (hQS f (hQ.mem_interior_iff.mpr ⟨hfQ, hfz, hfp₁⟩)).2 h
        · exact (hSp f hf).mp h
      exact ⟨fun h => hne ((hYp f hp₁).mp h), fun h => hz₁ (h z rfl).symm⟩
    refine ⟨f, hf, ?_⟩
    rw [← vertexComplete_singleton (x := z)]
    revert hij hi hj
    revert i j
    refine fin3_pairs (fun i j h hj hi => h hi hj) (fun h h' => ((hfS h).1 h').elim)
      (fun h h' => ((hfS h).2 h').elim) And.intro
  -- the vertex `q` is not on `p`, so it is the second vertex of `Q`
  have hqp : q ∉ p := fun h => hzₙ ((hYp q h).mp hqY ▸ hzq.symm)
  obtain ⟨hqQ, hqz⟩ := hq.resolve_right hqp
  have hqp₁ : q ≠ p₁ := fun h => hqp (h ▸ hp₁)
  obtain ⟨hqS, hqS'⟩ := hQS q (hQ.mem_interior_iff.mpr ⟨hqQ, hqz, hqp₁⟩)
  -- the maximality of `S` shows that `q` misses `p₁`
  have hqp₁' : ¬ G.Adj q p₁ := fun hadj => hqS <| hmax ⟨hS.union_singleton hqS',
    fun s hs => hs.elim (fun hs => hSY hs) fun hs y hy => (hs : s = q) ▸ hqY y hy, fun w hw =>
      vertexComplete_union_singleton.trans ⟨fun h => (hSp w hw).mp h.1, fun h =>
        h ▸ ⟨(hSp p₁ hp₁).mpr rfl, hadj.symm⟩⟩,
    vertexComplete_union_singleton.mpr ⟨hzS, hzq.symm⟩⟩ Set.subset_union_left (Or.inr rfl)
  obtain ⟨y, hy⟩ : Y.Nonempty :=
    (not_vertexComplete_iff.mp fun h => hne ((hYp p₁ hp₁).mp h)).imp fun _ => And.left
  obtain ⟨q', r, rfl⟩ : ∃ q' r, Q = z :: q' :: r := by
    obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.mp hQ.head?_eq
    rw [List.length_cons] at hQ2
    obtain ⟨q', r, rfl⟩ := List.exists_cons_of_length_pos (l := s) (by omega)
    exact ⟨q', r, rfl⟩
  obtain rfl : q = q' := hQ.eq_of_adj_head hqQ hzq.symm (by simp) (hQ.adj_second (by simp))
  have hr := IsPathFrom.three_le_length_of_not_adj (hQ.tail (by simp)) hqp₁ hqp₁'
  exact not_exists_complete_adj_first_edge hG hS hQ (by simpa using hr) hzS ((hSp p₁ hp₁).mpr rfl)
    (fun w hw => (hQS w hw).2) ⟨y, fun s hs => (hSY hs hy).symm, (hzY y hy).symm, (hqY y hy).symm⟩

end PaperLib.PerfectGraph
