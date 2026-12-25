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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompletePair
import Mathlib.Tactic.TypeStar

/-!
# The first part of a tail

Let `T = z-y-⋯` be a tail for a wheel `(C, Y)`, and let `x₀, …, x_{t+1}` be a wheel system with hub
`Y ∪ {y}`. Suppose `y` has no neighbour in `A_t ∪ {x_{t+1}}`. Let `w` be the first vertex of `T`
with a neighbour in `A = A_t`, and let `u` be the part of `T` between `y` and `w`. This file
collects the facts about `u`, `w`, `A`, `X = X_t` and `q = x_{t+1}` that the proof uses, and proves
the first steps. Some vertex of `u` is adjacent to `q`, unless `w` is adjacent to every `Y`-complete
vertex of `A`.

## Main definitions

* `IsTailSegment`: the facts about the first part of a tail

## Main results

* `IsTailSegment.exists_path_last`: an odd path from `w` to a `Y`-complete vertex
* `IsTailSegment.adj_last_or_odd_length`: the number of vertices of `u` is odd, or `w` is adjacent
  to every `Y`-complete vertex of `A`
* `IsTailSegment.exists_adj_next`: if the number is odd, then `q` has a neighbour in `u`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The path `z-y-u-w` is the first part of a tail, where `y` has no neighbour in `A ∪ {q}`. The
sets `X` and `Y` are anticonnected and complete to each other. The set `A` is connected, contains a
`Y`-complete edge, and has no `X`-complete vertex. The vertex `q` is not `X`-complete, and `y` and
`w` are. The vertex `w` has a neighbour in `A`, but `z`, `y` and the vertices of `u` do not. -/
structure IsTailSegment (G : SimpleGraph V) (Y A X : Set V) (z y q : V) (u : List V) (w : V) :
    Prop where
  /-- The set `X` is anticonnected. -/
  anticonnected_left : AnticonnectedSet G X
  /-- The set `Y` is anticonnected. -/
  anticonnected_right : AnticonnectedSet G Y
  /-- The sets `X` and `Y` are complete to each other. -/
  isCompleteBetween : G.IsCompleteBetween X Y
  /-- The set `A` is connected. -/
  connectedSet : ConnectedSet G A
  /-- The set `A` contains both ends of a `Y`-complete edge. -/
  exists_edge : ∃ a ∈ A, ∃ b ∈ A, EdgeComplete G Y a b
  /-- No vertex of `A` is `X`-complete. -/
  not_vertexComplete : ∀ a ∈ A, ¬ VertexComplete G a X
  /-- The vertex `q` is not `X`-complete. -/
  not_vertexComplete_next : ¬ VertexComplete G q X
  /-- Every vertex of `X ∪ {q}` has a neighbour in `A`. -/
  exists_adj : ∀ v ∈ X ∪ {q}, ∃ a ∈ A, G.Adj v a
  /-- The vertex `z` is complete to `X`, `Y` and `q`. -/
  vertexComplete_start : VertexComplete G z (X ∪ {q} ∪ Y)
  /-- The vertex `z` has no neighbour in `A`. -/
  not_adj_start : VertexAnticomplete G z A
  /-- The vertex `y` is `X`-complete. -/
  vertexComplete_second : VertexComplete G y X
  /-- The vertex `y` has no neighbour in `A ∪ {q}`. -/
  not_adj_second : VertexAnticomplete G y (A ∪ {q})
  /-- The list `z-y-u-w` is a path. -/
  isPathFrom : IsPathFrom G (z :: y :: (u ++ [w])) z w
  /-- Among the vertices of this path, only `z` is `Y`-complete. -/
  not_vertexComplete_hub : ∀ v ∈ y :: (u ++ [w]), ¬ VertexComplete G v Y
  /-- The vertex `w` is `X`-complete. -/
  vertexComplete_last : VertexComplete G w X
  /-- The vertex `w` has a neighbour in `A`. -/
  exists_adj_last : ∃ a ∈ A, G.Adj w a
  /-- No vertex of `u` has a neighbour in `A`. -/
  not_adj_of_mem : ∀ v ∈ u, VertexAnticomplete G v A

namespace IsTailSegment

variable {G : SimpleGraph V} {Y A X : Set V} {z y q w : V} {u : List V}

/-- The vertices `z` and `q` are adjacent. -/
theorem adj_start_next (h : IsTailSegment G Y A X z y q u w) : G.Adj z q :=
  h.vertexComplete_start q (Or.inl (Or.inr rfl))

/-- The vertex `z` is `X`-complete. -/
theorem vertexComplete_start_left (h : IsTailSegment G Y A X z y q u w) : VertexComplete G z X :=
  h.vertexComplete_start.mono fun _ hv => Or.inl (Or.inl hv)

/-- The vertex `z` is `Y`-complete. -/
theorem vertexComplete_start_right (h : IsTailSegment G Y A X z y q u w) : VertexComplete G z Y :=
  h.vertexComplete_start.mono fun _ hv => Or.inr hv

/-- An `X`-complete vertex is not in `A`. -/
theorem notMem_of_vertexComplete (h : IsTailSegment G Y A X z y q u w) {v : V}
    (hv : VertexComplete G v X) : v ∉ A := fun hvA => h.not_vertexComplete v hvA hv

/-- No vertex of `u` is in `A`. -/
theorem notMem_of_mem (h : IsTailSegment G Y A X z y q u w) {v : V} (hv : v ∈ u) : v ∉ A := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.exists_edge
  exact h.connectedSet.notMem_of_vertexAnticomplete ha hb hab.1.ne (h.not_adj_of_mem v hv)

/-- The vertices `z` and `y` are adjacent. -/
theorem adj_start_second (h : IsTailSegment G Y A X z y q u w) : G.Adj z y := by
  simpa using h.isPathFrom.isPathList.adj_succ (i := 0) (by simp)

/-- The vertices `y` and `q` are distinct, since only `y` is `X`-complete. -/
theorem second_ne_next (h : IsTailSegment G Y A X z y q u w) : y ≠ q := by
  rintro rfl
  exact h.not_vertexComplete_next h.vertexComplete_second

/-- The list `y-u-w` is a path. -/
theorem isPathFrom_second (h : IsTailSegment G Y A X z y q u w) :
    IsPathFrom G (y :: (u ++ [w])) y w := by
  simpa using h.isPathFrom.tail (by simp)

/-- The vertex `z` is not in `u` and is different from `w`, and it is not adjacent to these
vertices. -/
theorem start_ne_and_not_adj (h : IsTailSegment G Y A X z y q u w) {v : V} (hv : v ∈ u ++ [w]) :
    z ≠ v ∧ ¬ G.Adj z v := by
  obtain ⟨y', -, hz, hadj⟩ := h.isPathFrom.exists_of_cons (by simp)
  obtain ⟨-, -, hy, -⟩ := h.isPathFrom_second.exists_of_cons (by simp)
  refine ⟨fun hzv => hz (hzv ▸ List.mem_cons_of_mem _ hv), fun hzv => hy ?_⟩
  exact ((hadj y (by simp)).mp h.adj_start_second).trans
    ((hadj v (List.mem_cons_of_mem _ hv)).mp hzv).symm ▸ hv

/-- The only neighbour of `y` in `u` and `w` is the first vertex of `u`. -/
theorem adj_second_iff {u₁ : V} (h : IsTailSegment G Y A X z y q (u₁ :: u) w) {v : V}
    (hv : v ∈ u₁ :: u ++ [w]) : G.Adj y v ↔ v = u₁ := by
  obtain ⟨u₂, hP, -, hadj⟩ := h.isPathFrom_second.exists_of_cons (by simp)
  obtain rfl : u₁ = u₂ := by simpa using hP.head?_eq
  exact hadj v hv

/-- The vertices `z`, `y` and those of `u` are not in `A` and have no neighbour in `A`. -/
private theorem notMem_and_not_adj (h : IsTailSegment G Y A X z y q u w) {v : V}
    (hv : v ∈ z :: y :: (u ++ [w])) (hvw : v ≠ w) : v ∉ A ∧ VertexAnticomplete G v A := by
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hvw] at hv
  rcases hv with rfl | rfl | hv
  · exact ⟨h.notMem_of_vertexComplete h.vertexComplete_start_left, h.not_adj_start⟩
  · exact ⟨h.notMem_of_vertexComplete h.vertexComplete_second,
      fun a ha => h.not_adj_second a (Or.inl ha)⟩
  · exact ⟨h.notMem_of_mem hv, h.not_adj_of_mem v hv⟩

/-- Let `R` be a path that starts at `q`. If no other vertex of `R` is equal or adjacent to `z`,
then `z-R` is a path. -/
theorem isPathFrom_start_cons (h : IsTailSegment G Y A X z y q u w) {R : List V} {r : V}
    (hR : IsPathFrom G R q r) (hzR : ∀ v ∈ R, v ≠ q → z ≠ v ∧ ¬ G.Adj z v) :
    IsPathFrom G (z :: R) z r :=
  hR.cons h.adj_start_next (fun hz => (hzR z hz h.adj_start_next.ne).1 rfl)
    fun v hv hvq => (hzR v hv hvq).2

/-- The vertex `q` is not in `u`, because it has a neighbour in `A`. -/
theorem next_notMem (h : IsTailSegment G Y A X z y q u w) : q ∉ u := fun hq => by
  obtain ⟨a, ha, hqa⟩ := h.exists_adj q (Or.inr rfl)
  exact h.not_adj_of_mem q hq a ha hqa

/-- The vertices of `u` form a connected set. -/
theorem connectedSet_middle (h : IsTailSegment G Y A X z y q u w) (hu : u ≠ []) :
    ConnectedSet G {v | v ∈ u} := by
  have hpos := List.length_pos_iff.mpr hu
  refine IsPathList.connectedSet_setOf_mem ?_
  simpa using IsPathList.dropLast (h.isPathFrom_second.isPathList.tail (by simp))
    (by grind)

/-- In a graph of the class `F₈`, there is a path `P` of odd length from `w` to a `Y`-complete
vertex `p` of `A`. The other vertices of `P` are in `A`, and none of them is `Y`-complete. -/
theorem exists_path_last [Finite V] (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G) :
    ∃ p ∈ A, VertexComplete G p Y ∧ ∃ P, IsPathFrom G P w p ∧ Odd (pathLength P) ∧
      (∀ v ∈ P, v ≠ w → v ∈ A) ∧ ∀ v ∈ P, VertexComplete G v Y ↔ v = p := by
  obtain ⟨a, ha, b, -, hab⟩ := h.exists_edge
  have hwY : ¬ VertexComplete G w Y := h.not_vertexComplete_hub w (by simp)
  obtain ⟨p, ⟨hpA, hpY⟩, P, hP, -, hPA, hPY⟩ := h.connectedSet.exists_path_to_first_target
    (B := {v | VertexComplete G v Y}) h.exists_adj_last ⟨a, ha, hab.2.1⟩ hwY
  refine ⟨p, hpA, hpY, P, hP, ?_, hPA, hPY⟩
  have hzP : ∀ v ∈ P, ¬ G.Adj z v := fun v hv hzv => by
    by_cases hvw : v = w
    · exact (h.start_ne_and_not_adj (v := w) (by simp)).2 (hvw ▸ hzv)
    · exact h.not_adj_start v (hPA v hv hvw) hzv
  exact odd_pathLength_of_complete_pair hG.isBerge h.anticonnected_left h.anticonnected_right
    h.isCompleteBetween hP (fun he => hwY (he ▸ hpY))
    (fun v hv => ⟨fun hvX => by_contra fun hvw => h.not_vertexComplete v (hPA v hv hvw) hvX,
      fun hvw => hvw ▸ h.vertexComplete_last⟩) hPY
    h.vertexComplete_start_left (fun v hv _ => hzP v hv) h.vertexComplete_start_right
    fun v hv _ => hzP v hv

/-- Let `P` be a path from `w` to a vertex of `A`, with all other vertices in `A`. Then `z-y-u-P` is
a path. -/
theorem isPathFrom_append (h : IsTailSegment G Y A X z y q u w) {P : List V} {p : V}
    (hP : IsPathFrom G P w p) (hPA : ∀ v ∈ P, v ≠ w → v ∈ A) :
    IsPathFrom G (z :: y :: (u ++ P)) z p := by
  obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.mp hP.head?_eq
  simpa using h.isPathFrom.append_tail hP
    (fun v hv hvP => by_contra fun hvw => (h.notMem_and_not_adj hv hvw).1 (hPA v hvP hvw))
    fun v hv hvw a ha haw => (h.notMem_and_not_adj hv hvw).2 a (hPA a ha haw)

/-- In a graph of the class `F₈`, either `u` has an odd number of vertices, or `w` is adjacent to
every `Y`-complete vertex of `A`. To see this, let `P` be the odd path from `w` to a `Y`-complete
vertex. If `u` has an even number of vertices, then `z-y-u-P` is an odd path with `Y`-complete ends.
So it has length three, and an odd antipath through `Y` joins `y` to `w`. -/
theorem adj_last_or_odd_length [Finite V] (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G) :
    (∀ a ∈ A, VertexComplete G a Y → G.Adj w a) ∨ Odd u.length := by
  refine or_iff_not_imp_right.mpr fun hu a ha haY => by_contra fun hwa => ?_
  obtain ⟨p, hpA, hpY, P, hP, hPodd, hPA, hPY⟩ := h.exists_path_last hG
  have hQ := h.isPathFrom_append hP hPA
  have hPlen := hP.isPathList.length_eq_pathLength_add_one
  have hQlen : pathLength (z :: y :: (u ++ P)) = u.length + pathLength P + 2 := by
    simp only [pathLength_cons, List.length_cons, List.length_append]
    omega
  have hQodd : Odd (pathLength (z :: y :: (u ++ P))) := by
    rw [hQlen, add_assoc]
    exact (Nat.not_odd_iff_even.mp hu).add_odd (hPodd.add_even even_two)
  have hQY : ∀ v ∈ interior (z :: y :: (u ++ P)), ¬ VertexComplete G v Y := fun v hv hvY => by
    obtain ⟨hv, hvz, hvp⟩ := hQ.mem_interior_iff.mp hv
    have hv' : v = y ∨ v ∈ u ∨ v ∈ P := by simpa [hvz] using hv
    rcases hv' with rfl | hv | hv
    · exact h.not_vertexComplete_hub v (by simp) hvY
    · exact h.not_vertexComplete_hub v (by simp [hv]) hvY
    · exact hvp ((hPY v hv).mp hvY)
  obtain ⟨c, d, hcd, L, hL, hLodd, hLY⟩ := exists_odd_antipath_of_odd_path hG.toInF5 hQ hQodd
    (by omega) h.anticonnected_right hQY h.vertexComplete_start_right hpY
  have hlen := congrArg List.length hcd
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  have hPpos := hPodd.pos
  obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨rfl, hP'⟩ : y = c ∧ P = [d, p] := by simpa using hcd
  obtain rfl : d = w := by simpa [hP'] using hP.head?_eq
  have hyd : G.Adj y d := by simpa using h.isPathFrom_second.isPathList.adj_succ (i := 0)
  have hya := h.not_adj_second a (Or.inl ha)
  exact Nat.not_even_iff_odd.mpr hLodd (even_pathLength_of_witness hG.isBerge hyd haY
    (fun hay => hya hay.symm) (fun had => hwa had.symm) hL hLY)

/-- Let `G` be in the class `F₈`. If `u` has an odd number of vertices, then `q` has a neighbour in
`u`. Otherwise `z-y-u-w` and a path from `z` through `q` and `A` to `w` form a hole. So the second
path is odd, its ends are `X`-complete, and no internal vertex is. But then the `X`-complete vertex
`y` has a neighbour in its interior. -/
theorem exists_adj_next [Finite V] (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G)
    (hu : Odd u.length) : ∃ v ∈ u, G.Adj q v := by
  by_contra! hqu
  obtain ⟨N, hN, hNA⟩ := h.connectedSet.exists_path_interior_in (h.exists_adj q (Or.inr rfl))
    h.exists_adj_last
  have hzN : IsPathFrom G (z :: N) z w := h.isPathFrom_start_cons hN fun v hv hvq => by
    rcases (hN.eq_or_eq_or_mem_interior hv).resolve_left hvq with rfl | hv
    · exact h.start_ne_and_not_adj (by simp)
    · exact ⟨fun hzv => h.notMem_of_vertexComplete h.vertexComplete_start_left (hzv ▸ hNA v hv),
        h.not_adj_start v (hNA v hv)⟩
  have hint : ∀ v ∈ interior (z :: N), v ∈ A ∪ {q} := fun v hv => by
    obtain ⟨hv, hvz, hvw⟩ := hzN.mem_interior_iff.mp hv
    rcases hN.eq_or_eq_or_mem_interior ((List.mem_cons.mp hv).resolve_left hvz) with hv | hv | hv
    exacts [Or.inr hv, (hvw hv).elim, Or.inl (hNA v hv)]
  have hmem : ∀ v ∈ interior (z :: y :: (u ++ [w])),
      v ∉ A ∪ {q} ∧ VertexAnticomplete G v (A ∪ {q}) := fun v hv => by
    obtain ⟨hv, hvz, hvw⟩ := h.isPathFrom.mem_interior_iff.mp hv
    obtain ⟨hvA, hva⟩ := h.notMem_and_not_adj hv hvw
    obtain rfl | hvu : v = y ∨ v ∈ u := by simpa [hvz, hvw] using hv
    · exact ⟨fun hv => hv.elim hvA h.second_ne_next, h.not_adj_second⟩
    · refine ⟨fun hv => hv.elim hvA fun hvq => h.next_notMem (hvq ▸ hvu), ?_⟩
      rintro a (ha | rfl) hadj
      exacts [hva a ha hadj, hqu v hvu hadj.symm]
  have hqw : q ≠ w := by rintro rfl; exact h.not_vertexComplete_next h.vertexComplete_last
  have hNlen := hN.two_le_length_of_ends_ne hqw
  have hodd : Odd (pathLength (z :: N)) := by
    by_contra heven
    rcases exists_mem_interior_or_adj_of_odd_add_pathLength hG.isBerge h.isPathFrom hzN fun hsum =>
      heven ((Nat.even_add'.mp hsum).mp (by simpa [pathLength, Nat.odd_add] using hu)) with
      ⟨v, hv, hv'⟩ | ⟨v, hv, v', hv', hadj⟩
    exacts [(hmem v hv).1 (hint v hv'), (hmem v hv).2 v' (hint v' hv') hadj]
  obtain ⟨v, hv, hyv⟩ := exists_interior_adj_of_odd_path hG.isBerge hzN hodd
    (by simp only [pathLength_cons]; omega) h.anticonnected_left
    (fun v hv => (hint v hv).elim (h.not_vertexComplete v) fun (hvq : v = q) =>
      hvq ▸ h.not_vertexComplete_next)
    h.vertexComplete_start_left h.vertexComplete_last h.vertexComplete_second
  exact h.not_adj_second v (hint v hv) hyv

end IsTailSegment

/-- The graph used in the witness below. The path is `0, 1, 2`, with `q = 3`, `X = {4, 5}`,
`Y = {6}` and `A = {7, 8}`. -/
private def tailSegmentWitnessGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b =>
    (a = 0 ∧ (b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6)) ∨ (a = 1 ∧ (b = 2 ∨ b = 4 ∨ b = 5)) ∨
      (a = 2 ∧ (b = 4 ∨ b = 5 ∨ b = 7)) ∨ (a = 3 ∧ b = 7) ∨ (a = 4 ∧ (b = 6 ∨ b = 7)) ∨
      (a = 5 ∧ (b = 6 ∨ b = 8)) ∨ (a = 6 ∧ (b = 7 ∨ b = 8)) ∨ (a = 7 ∧ b = 8)

private instance : DecidableRel tailSegmentWitnessGraph.Adj := fun a b => by
  unfold tailSegmentWitnessGraph; infer_instance

/-- In the witness graph, the path `0, 1, 2` is the first part of a tail, where `u` is empty. -/
example : IsTailSegment tailSegmentWitnessGraph {6} {7, 8} {4, 5} 0 1 3 [] 2 where
  anticonnected_left := anticonnectedSet_pair (by decide)
  anticonnected_right := anticonnectedSet_singleton 6
  isCompleteBetween := by
    simp only [SimpleGraph.IsCompleteBetween, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  connectedSet := (SimpleGraph.induce_pair_connected_of_adj (by decide)).preconnected
  exists_edge := ⟨7, by simp, 8, by simp, by decide, vertexComplete_singleton.mpr (by decide),
    vertexComplete_singleton.mpr (by decide)⟩
  not_vertexComplete := by
    simp only [VertexComplete, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  not_vertexComplete_next h := absurd (h 4 (by simp)) (by decide)
  exists_adj := by simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  vertexComplete_start := by
    simp only [VertexComplete, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  not_adj_start := by
    simp only [VertexAnticomplete, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  vertexComplete_second := by
    simp only [VertexComplete, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  not_adj_second := by
    simp only [VertexAnticomplete, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  isPathFrom := IsPathFrom.cons (isPathFrom_pair (by decide)) (by decide) (by decide) (by decide)
  not_vertexComplete_hub := by simp only [vertexComplete_singleton]; decide
  vertexComplete_last := by
    simp only [VertexComplete, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  exists_adj_last := ⟨7, by simp, by decide⟩
  not_adj_of_mem := by simp

end PaperLib.PerfectGraph
