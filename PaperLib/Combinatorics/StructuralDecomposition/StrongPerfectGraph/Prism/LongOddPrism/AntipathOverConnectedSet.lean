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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Antipaths whose internal vertices see a connected set

Several proofs apply results in the complement to an antipath whose internal vertices have
neighbours in a connected set `T` while its ends may not. This file states these results once. If
the antipath is odd, then an end also has a neighbour in `T`, or the antipath has length three. If
it is even, one more vertex is added at an end first.

## Main results

* `exists_adj_end_of_odd_antipath`: an end with a neighbour in `T`
* `antipath_length_three_of_odd`: the short case
* `IsAntipathFrom.concat_of_vertexComplete`: one more vertex at the end of an antipath
* `exists_middle_vertex_of_even_antipath`: an even antipath with one internal vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `T` be connected, and let `Q` be an antipath between adjacent vertices `u` and `v` whose
internal vertices all have neighbours in `T`. If `u` has no neighbour in `T`, then `u` is
`T`-complete in `Ḡ`. If `u` were in `T`, then the second vertex of `Q` would have a neighbour in `T`
other than `u`, so `T` would have another vertex, and `u` would have a neighbour in `T`. -/
private theorem vertexComplete_compl_of_antipath_end {G : SimpleGraph V} {T : Set V}
    (hTcon : ConnectedSet G T) {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v)
    (huvadj : G.Adj u v) (huT : ∀ a ∈ T, ¬ G.Adj u a)
    (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a) : VertexComplete Gᶜ u T := by
  refine vertexComplete_compl_iff.mpr fun a ha => ⟨?_, huT a ha⟩
  rintro rfl
  have h3 := hQ.three_le_length_of_adj huvadj
  obtain ⟨b, hb, hadj⟩ := hintT _ (getElem_mem_interior le_rfl (by omega))
  have h01 := hQ.isPathList.adj_succ (i := 0) (by omega)
  rw [getElem_zero_of_head? hQ.head?_eq (by omega)] at h01
  obtain ⟨c, hc, huc⟩ := hTcon.exists_adj ha hb fun h => h01.2 (h ▸ hadj.symm)
  exact huT c hc huc

/-- Let `G` be Berge, `T` connected, and `z ∉ T` with no neighbour in `T`. Let `Q` be an odd
antipath between adjacent vertices `u` and `v`, whose internal vertices all have neighbours in `T`
and are adjacent to `z`. Then `u` or `v` has a neighbour in `T`. -/
theorem exists_adj_end_of_odd_antipath [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {T : Set V} (hTcon : ConnectedSet G T) (hzT : z ∉ T)
    (hzTnadj : ∀ a ∈ T, ¬ G.Adj z a)
    {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v) (hodd : Odd (pathLength Q))
    (huvadj : G.Adj u v) (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a)
    (hintz : ∀ w ∈ interior Q, G.Adj z w) :
    (∃ a ∈ T, G.Adj u a) ∨ (∃ a ∈ T, G.Adj v a) := by
  by_contra! hcon
  obtain ⟨w, hwint, hzw⟩ := exists_interior_adj_of_odd_path hBerge.compl hQ hodd
    (Nat.le_sub_one_of_lt (hQ.three_le_length_of_adj huvadj)) hTcon.anticonnectedSet_compl
    (fun w hw hc => let ⟨a, ha, hadj⟩ := hintT w hw; (hc a ha).2 hadj)
    (vertexComplete_compl_of_antipath_end hTcon hQ huvadj hcon.1 hintT)
    (vertexComplete_compl_of_antipath_end hTcon hQ.reverse huvadj.symm hcon.2
      fun w hw => hintT w (mem_interior_reverse.mp hw))
    (vertexComplete_compl_iff.mpr fun a ha => ⟨fun h : z = a => hzT (h ▸ ha), hzTnadj a ha⟩)
  exact hzw.2 (hintz w hwint)

/-- Let `G` be in `F₅` and `T` connected. Let `Q` be an odd antipath between adjacent vertices `u`
and `v`, where `u` and `v` have no neighbours in `T` and every internal vertex does. Then `Q` has
just four vertices, and its two internal vertices are joined by an odd path with interior in
`T`. -/
private theorem exists_odd_path_of_odd_antipath [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {T : Set V} (hTcon : ConnectedSet G T)
    {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v) (hodd : Odd (pathLength Q))
    (huvadj : G.Adj u v) (huT : ∀ a ∈ T, ¬ G.Adj u a) (hvT : ∀ a ∈ T, ¬ G.Adj v a)
    (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a) :
    ∃ c d : V, Q = [u, c, d, v] ∧ ∃ P : List V, IsPathFrom G P c d ∧ Odd (pathLength P) ∧
      ∀ y ∈ interior P, y ∈ T := by
  obtain ⟨c, d, hcd, P, hP, hPodd, hPint⟩ := exists_odd_antipath_of_odd_path hF5.compl hQ hodd
    (Nat.le_sub_one_of_lt (hQ.three_le_length_of_adj huvadj)) hTcon.anticonnectedSet_compl
    (fun w hw hc => let ⟨a, ha, hadj⟩ := hintT w hw; (hc a ha).2 hadj)
    (vertexComplete_compl_of_antipath_end hTcon hQ huvadj huT hintT)
    (vertexComplete_compl_of_antipath_end hTcon hQ.reverse huvadj.symm hvT
      fun w hw => hintT w (mem_interior_reverse.mp hw))
  exact ⟨c, d, hcd, P, isAntipathFrom_compl.mp hP, hPodd, hPint⟩

/-- Let `G` be in `F₅` and `T` connected. Let `Q` be an odd antipath between adjacent vertices `u`
and `v`, where `u` and `v` have no neighbours in `T` and every internal vertex does. Then `Q` has
length three. -/
theorem antipath_length_three_of_odd [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {T : Set V} (hTcon : ConnectedSet G T)
    {Q : List V} {u v : V} (hQ : IsAntipathFrom G Q u v) (hodd : Odd (pathLength Q))
    (huvadj : G.Adj u v) (huT : ∀ a ∈ T, ¬ G.Adj u a) (hvT : ∀ a ∈ T, ¬ G.Adj v a)
    (hintT : ∀ w ∈ interior Q, ∃ a ∈ T, G.Adj w a) :
    pathLength Q = 3 := by
  obtain ⟨c, d, hcd, -⟩ := exists_odd_path_of_odd_antipath hF5 hTcon hQ hodd huvadj huT hvT hintT
  rw [hcd]; rfl

/-- Let `Q` be an antipath from `u` to `w` with interior in `X`. Let `p ≠ w` be `X`-complete and
adjacent to `u` but not to `w`. Then `Q` followed by `p` is an antipath from `u` to `p`, longer by
one, and each of its internal vertices is in `X` or equal to `w`. -/
theorem IsAntipathFrom.concat_of_vertexComplete {G : SimpleGraph V} {X : Set V} {Q : List V}
    {u w p : V} (hQ : IsAntipathFrom G Q u w) (hQX : ∀ y ∈ interior Q, y ∈ X) (hpu : G.Adj p u)
    (hpX : VertexComplete G p X) (hpw : p ≠ w) (hnadj : ¬ G.Adj p w) :
    IsAntipathFrom G (Q ++ [p]) u p ∧ (∀ y ∈ interior (Q ++ [p]), y ∈ X ∨ y = w) ∧
      pathLength (Q ++ [p]) = pathLength Q + 1 := by
  have hadj : ∀ y ∈ Q, y ≠ w → G.Adj p y := fun y hy hne => by
    rcases hQ.mem_ends_or_mem_of_interior_subset hQX hy with rfl | h | h
    exacts [hpu, (hne h).elim, hpX y h]
  have hP : IsAntipathFrom G (Q ++ [p]) u p :=
    IsPathFrom.concat (G := Gᶜ) hQ ⟨hpw, hnadj⟩ (fun h => G.irrefl (hadj p h hpw))
      fun y hy hne h => h.2 (hadj y hy hne)
  refine ⟨hP, fun y hy => ?_, hQ.isPathList.pathLength_concat p⟩
  obtain ⟨hy, hyu, hyp⟩ := hP.mem_interior_iff.mp hy
  have hyQ := (List.mem_append.mp hy).resolve_right fun h => hyp (List.mem_singleton.mp h)
  exact ((hQ.mem_ends_or_mem_of_interior_subset hQX hyQ).resolve_left hyu).symm

/-- Let `G` be in `F₅` and `T` connected. Let `Q` be an even antipath from `u` to `w` with interior
in `X`. Let `z` be `X`-complete and adjacent to `u` but not to `w`. Suppose `u` and `z` have no
neighbour in `T`, while `w` and every vertex of `X` have one. Then `Q` has just one internal vertex
`c`, and there is an odd path from `w` to `c` with interior in `T`. To see this, add `z` to the end
of `Q`. -/
theorem exists_middle_vertex_of_even_antipath [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {T X : Set V} (hT : ConnectedSet G T) {Q : List V} {u w z : V} (hQ : IsAntipathFrom G Q u w)
    (hQX : ∀ y ∈ interior Q, y ∈ X) (heven : Even (pathLength Q)) (hzu : G.Adj z u)
    (hzX : VertexComplete G z X) (hzw : ¬ G.Adj z w) (huT : ∀ a ∈ T, ¬ G.Adj u a)
    (hzT : ∀ a ∈ T, ¬ G.Adj z a) (hwT : ∃ a ∈ T, G.Adj w a)
    (hXT : ∀ y ∈ X, ∃ a ∈ T, G.Adj y a) :
    ∃ c ∈ X, Q = [u, c, w] ∧ Gᶜ.Adj u c ∧ Gᶜ.Adj c w ∧
      ∃ P : List V, IsPathFrom G P w c ∧ Odd (pathLength P) ∧ ∀ y ∈ interior P, y ∈ T := by
  have hne : z ≠ w := by
    rintro rfl
    obtain ⟨a, ha, h⟩ := hwT
    exact hzT a ha h
  obtain ⟨hR, hRX, hlen⟩ := hQ.concat_of_vertexComplete hQX hzu hzX hne hzw
  obtain ⟨c, d, hcd, P, hP, hPodd, hPT⟩ := exists_odd_path_of_odd_antipath hF5 hT hR
    (hlen ▸ heven.add_one) hzu.symm huT hzT fun y hy =>
      (hRX y hy).elim (hXT y) fun h => h ▸ hwT
  have h3 : pathLength (Q ++ [z]) = 3 := by rw [hcd]; rfl
  obtain ⟨c', rfl, huc, hcw⟩ := hQ.exists_eq_triple_of_length_two (by omega)
  obtain ⟨rfl, rfl⟩ : c' = c ∧ w = d := by simpa using hcd
  exact ⟨c', hQX c' (by simp [interior]), rfl, huc, hcw, P.reverse, hP.reverse,
    by rwa [pathLength_reverse], fun y hy => hPT y (mem_interior_reverse.mp hy)⟩

end PaperLib.PerfectGraph
