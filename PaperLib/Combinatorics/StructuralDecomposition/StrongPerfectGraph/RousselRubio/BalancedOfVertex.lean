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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# A vertex that makes a pair balanced

If disjoint sets `A` and `B` of a Berge graph have a vertex outside them that is complete to `B` and
anticomplete to `A`, then `(A, B)` is balanced. An odd path that breaks the balance would close an
odd hole with this vertex.

## Main results

* `balanced_of_complete_anticomplete_vertex`: the pair is balanced

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Odd paths and odd holes -/

section Glue

variable {V : Type*}

/-- The single argument behind both clauses of `Balanced`: a vertex `w` outside
`A' ∪ B'`, complete to `B'` and anticomplete to `A'`, turns an odd path between
nonadjacent vertices of `B'` with interior in `A'` into an odd hole. -/
private theorem no_odd_path {H : SimpleGraph V}
    (hHberge : ∀ c : List V, IsHoleList H c → Even (holeLength c))
    (A' B' : Set V) (w : V) (hw : w ∉ A' ∪ B')
    (hwB : VertexComplete H w B') (hwA : VertexAnticomplete H w A')
    (u v : V) (p : List V) (hu : u ∈ B') (hv : v ∈ B') (hnadj : ¬ H.Adj u v)
    (hp : IsPathFrom H p u v) (hint : ∀ x ∈ interior p, x ∈
        A') :
    ¬ Odd (pathLength p) := by
  intro hodd
  obtain ⟨k, hk⟩ := hodd
  -- the path has length at least 2, hence at least 3 vertices
  have hne1 : pathLength p ≠ 1 := by
    intro h
    exact hnadj (isPathFrom_ends_adj_of_length_one hp
        h)
  have hplen : 3 ≤ p.length := by
    have h := length_eq_pathLength_add_one hp.1
    omega
  -- `w` is not a vertex of the path
  have hwp : w ∉ p := by
    intro hmem
    by_cases h1 : w = u
    · apply hw; rw [Set.mem_union]; right; rw [h1]; exact hu
    by_cases h2 : w = v
    · apply hw; rw [Set.mem_union]; right; rw [h2]; exact hv
    · have hint' : w ∈ interior p :=
        (mem_interior_iff_of_pathFrom hp).mpr
            ⟨hmem, h1, h2⟩
      apply hw; rw [Set.mem_union]; left; exact hint w hint'
  -- `w` is adjacent to exactly the two ends of the path
  have hadjw : ∀ x ∈ p, (H.Adj x w ↔ (x = v ∨ x = u)) := by
    intro x hx
    constructor
    · intro hxw
      by_contra hcon
      push Not at hcon
      have hint' : x ∈ interior p :=
        (mem_interior_iff_of_pathFrom hp).mpr
          ⟨hx, hcon.2, hcon.1⟩
      exact hwA x (hint x hint') hxw.symm
    · rintro (rfl | rfl)
      · exact (hwB _ hv).symm
      · exact (hwB _ hu).symm
  -- close the path into a hole with `w`
  have hsing : IsPathFrom H [w] w w :=
    ⟨isPathList_singleton H w, by simp, by simp⟩
  have hhole : IsHoleList H (p ++ [w]) := by
    refine glue_hole hp hsing ?_ ?_ ?_
    · intro x hx hx'
      rw [List.mem_singleton] at hx'
      subst hx'
      exact hwp hx
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [hadjw x hx]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
    · simp only [List.length_singleton]; omega
  have hev : Even ((p ++ [w]).length) := hHberge _ hhole
  simp only [List.length_append, List.length_singleton] at hev
  rw [Nat.even_iff] at hev
  rw [pathLength.eq_1] at hk
  omega

end Glue

variable {V : Type*}
/-- Let `G` be Berge. If some `v` outside `A ∪ B` is complete to `B` and
anticomplete to `A`, then `(A, B)` is balanced. This is statement 2.6 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem balanced_of_complete_anticomplete_vertex (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V)
    (v : V) (hv : v ∉ A ∪ B)
    (hvB : VertexComplete G v B) (hvA : VertexAnticomplete G v A) :
    Balanced G A B := by
  constructor
  · -- no odd path between nonadjacent vertices of `B` with interior in `A`
    intro u v' p hu hv' hnadj hp hint
    exact no_odd_path
      (fun _ hc => hG.even_of_isHoleList hc) A B v hv hvB hvA u v' p hu hv' hnadj hp hint
  · -- no odd antipath between adjacent vertices of `A` with interior in `B`;
    -- this is the same statement for `Ḡ`, in which `v` is `A`-complete and
    -- `B`-anticomplete and the two ends are nonadjacent
    intro u v' p hu hv' hadj hp hint
    have hvA' : VertexComplete Gᶜ v A := by
      intro x hx
      rw [SimpleGraph.compl_adj]
      refine ⟨?_, hvA x hx⟩
      rintro rfl
      exact hv (Or.inl hx)
    have hvB' : VertexAnticomplete Gᶜ v B := by
      intro x hx hcon
      rw [SimpleGraph.compl_adj] at hcon
      exact hcon.2 (hvB x hx)
    have hvunion : v ∉ B ∪ A := by
      rw [Set.union_comm]; exact hv
    have hnadj : ¬ Gᶜ.Adj u v' := by
      intro hcon
      rw [SimpleGraph.compl_adj] at hcon
      exact hcon.2 hadj
    exact no_odd_path
      (fun _ hc => hG.even_of_isHoleList_compl hc) B A v hvunion hvA' hvB' u v' p hu hv' hnadj
      hp hint

end PaperLib.PerfectGraph
