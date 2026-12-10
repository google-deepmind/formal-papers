/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The auxiliary graph on six ends

Given three marked edges and a set `A`, this file defines the auxiliary graph `K` on the six ends of
the marked edges. Two ends are adjacent in `K` when a track in `A` with no edge in `X` joins them
without passing through another end. The file shows that `K` is symmetric, that the ends of its
edges lie in `A`, and that its edges between different marked edges join vertices of different
colours.

## Main definitions

* `Terminals`: the six ends of three marked edges
* `KAdj`: adjacency in the auxiliary graph on the six ends

## Main results

* `kAdj_col_ne`: edges of the auxiliary graph between different marked edges join different colours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The six ends of the three marked edges. They are the vertices of the auxiliary graph `K`. -/
@[expose] def Terminals (x : Fin 3 → Sym2 W) : Set W := {u | ∃ i, u ∈ x i}

omit [Fintype W] [DecidableEq W] in
/-- Any endpoint of a marked edge belongs to `Terminals x`. -/
private theorem mem_terminals {x : Fin 3 → Sym2 W} {i : Fin 3} {u : W} (h : u ∈ x i) :
    u ∈ Terminals x := ⟨i, h⟩

/-- Adjacency in the auxiliary graph `K`: `u` and `v` are joined by a track in `H \ X` whose
vertices lie in `A` and which uses no other vertex of `Terminals x`. -/
@[expose] def KAdj (H : SimpleGraph W) (X : Set (Sym2 W)) (A : Set W) (x : Fin 3 → Sym2 W)
    (u v : W) : Prop :=
  ∃ P : List W, IsTrackFrom (H.deleteEdges X) P u v ∧ (∀ z ∈ P, z ∈ A) ∧
    (∀ z ∈ P, z ∈ Terminals x → z = u ∨ z = v)

omit [Fintype W] [DecidableEq W] in
/-- Adjacency in the auxiliary graph is symmetric. -/
theorem kAdj_symm {H : SimpleGraph W} {X : Set (Sym2 W)} {A : Set W} {x : Fin 3 → Sym2 W}
    {u v : W} (h : KAdj H X A x u v) : KAdj H X A x v u := by
  obtain ⟨P, hP, hPA, hPT⟩ := h
  exact ⟨P.reverse, isTrackFrom_reverse hP,
    fun z hz => hPA z (List.mem_reverse.mp hz),
    fun z hz hzT => (hPT z (List.mem_reverse.mp hz) hzT).symm⟩

omit [Fintype W] [DecidableEq W] in
/-- The first vertex of an edge of the auxiliary graph lies in `A`. -/
theorem kAdj_mem_left {H : SimpleGraph W} {X : Set (Sym2 W)} {A : Set W} {x : Fin 3 → Sym2 W}
    {u v : W} (h : KAdj H X A x u v) : u ∈ A := by
  obtain ⟨P, hP, hPA, -⟩ := h
  exact hPA u (List.mem_of_mem_head? hP.2.1)

omit [DecidableEq W] [Fintype W] in
/-- The second vertex of an edge of the auxiliary graph lies in `A`. -/
private theorem kAdj_mem_right {H : SimpleGraph W} {X : Set (Sym2 W)} {A : Set W}
    {x : Fin 3 → Sym2 W}
    {u v : W} (h : KAdj H X A x u v) : v ∈ A :=
  kAdj_mem_left (kAdj_symm h)

omit [DecidableEq W] [Fintype W] in
/-- An edge of `K` between ends of two different marked edges joins vertices of different colours,
provided every clean connection between different marked edges does. -/
theorem kAdj_col_ne [Finite W] {H : SimpleGraph W} {X : Set (Sym2 W)} {A : Set W}
    {x : Fin 3 → Sym2 W}
    {col : H.Coloring Bool}
    (hdisj : ∀ i j, i ≠ j → DisjointEdges (x i) (x j))
    (hpair : ∀ i j, i ≠ j → ∀ u v P, u ∈ x i → v ∈ x j →
      (IsTrackFrom (H.deleteEdges X) P u v ∧ (∀ z ∈ P, z ∈ x i → z = u) ∧
        (∀ z ∈ P, z ∈ x j → z = v)) → col u ≠ col v)
    {i j : Fin 3} (hij : i ≠ j) {u v : W} (hu : u ∈ x i) (hv : v ∈ x j)
    (h : KAdj H X A x u v) : col u ≠ col v := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨P, hP, -, hPT⟩ := h
  refine hpair i j hij u v P hu hv ⟨hP, ?_, ?_⟩
  · intro z hz hzi
    rcases hPT z hz (mem_terminals hzi) with h | h
    · exact h
    · exact absurd (h ▸ hzi) (fun hc => hdisj i j hij v ⟨hc, hv⟩)
  · intro z hz hzj
    rcases hPT z hz (mem_terminals hzj) with h | h
    · exact absurd (h ▸ hzj) (fun hc => hdisj i j hij u ⟨hu, hc⟩)
    · exact h

end PaperLib.PerfectGraph
