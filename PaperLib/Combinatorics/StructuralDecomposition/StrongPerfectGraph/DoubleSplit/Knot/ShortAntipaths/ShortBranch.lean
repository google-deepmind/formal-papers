/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortAntipaths.LongBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Short branches give the fourth outcome

Let a knot have antipaths of length one. Four branches of the line graph carried by the knot are
single edges, and they carry the vertices `x₁, y₁, x₂, y₂`. The two cliques at the ends of such a
branch meet in the vertex `x` that it carries. Without `x`, their union is the set of neighbours of
`x` in the other three lists of the knot. This file treats a path with a single vertex `p` that
attaches to such a branch as in the result on paths with nonlocal attachments. It shows that `p` has
the same neighbours as `x` in those three lists and is not adjacent to the other end `y` of the
antipath of `x`. So the fourth outcome of the attachment theorem for knots holds.

## Main definitions

* `KnotShortBranch`: a branch that is a single edge carrying an antipath vertex

## Main results

* `copy_and_not_adj_of_one_vertex_path`: the single vertex copies `x` and misses `y`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The vertices `x ≠ y` lie outside `S ⊆ K`, and `y` lies in `K`. Without `x`, the union of the
cliques `N₁` and `N₂` is exactly the set of neighbours of `x` in `S`. This describes a branch that
is a single edge carrying `x`, where `y` is the other end of the antipath of `x` and `S` is the
union of the other three lists of the knot. -/
structure KnotShortBranch {V : Type*} (G : SimpleGraph V) (x y : V) (K S N₁ N₂ : Set V) : Prop where
  distinct : x ≠ y
  x_not_mem : x ∉ S
  y_not_mem : y ∉ S
  y_mem_K : y ∈ K
  subset_K : S ⊆ K
  neighbours : (N₁ ∪ N₂) \ {x} = {w ∈ S | G.Adj x w}

/-- Let the branch be described by `KnotShortBranch` for `x` and `y`, and carried by the path `R`
with vertex set `{x}`. If the path `[p]` with one vertex attaches to this branch in one of the four
patterns, then `p` has the same neighbours as `x` in `S` and is not adjacent to `y`. -/
theorem copy_and_not_adj_of_one_vertex_path {V : Type*} {G : SimpleGraph V} {x y p : V}
    {K S N₁ N₂ : Set V} {R T : List V}
    (hs : KnotShortBranch G x y K S N₁ N₂)
    (hset : {v | v ∈ R} = {x}) (hT : IsPathFrom G T p p)
    (halt : BranchAlternatives G K N₁ N₂ R x x T p p) :
    (∀ w ∈ S, G.Adj p w ↔ G.Adj x w) ∧ ¬ G.Adj p y := by
  have hp := (isPathFrom_ends_mem hT).1
  have hyN : y ∉ N₁ ∪ N₂ := by
    intro hy
    have : y ∈ {w ∈ S | G.Adj x w} := hs.neighbours ▸ ⟨hy, hs.distinct.symm⟩
    exact hs.y_not_mem this.1
  have finish
      (hcomplete : ∀ w ∈ (N₁ ∪ N₂) \ {x}, G.Adj p w)
      (hno : ∀ w ∈ K, w ≠ x → G.Adj p w → w ∈ N₁ ∪ N₂) :
      (∀ w ∈ S, G.Adj p w ↔ G.Adj x w) ∧ ¬ G.Adj p y := by
    refine ⟨?_, fun h => hyN (hno y hs.y_mem_K hs.distinct.symm h)⟩
    intro w hw
    have hwx : w ≠ x := fun h => hs.x_not_mem (h ▸ hw)
    constructor
    · intro hadj
      have hmem : w ∈ (N₁ ∪ N₂) \ {x} := ⟨hno w (hs.subset_K hw) hwx hadj, hwx⟩
      rw [hs.neighbours] at hmem
      exact hmem.2
    · intro hadj
      exact hcomplete w (by rw [hs.neighbours]; exact ⟨hw, hadj⟩)
  have complete_union (h₁ : ∀ w ∈ N₁ \ {x}, G.Adj p w)
      (h₂ : ∀ w ∈ N₂ \ {x}, G.Adj p w) : ∀ w ∈ (N₁ ∪ N₂) \ {x}, G.Adj p w := by
    rintro w ⟨h | h, hw⟩
    exacts [h₁ w ⟨h, hw⟩, h₂ w ⟨h, hw⟩]
  rcases halt with ⟨_, hhit, _⟩ | ⟨h₁, h₂, hno, _⟩ | ⟨_, hcomp, hno, _⟩ | ⟨_, h₁, h₂, hno, _⟩
  · obtain ⟨w, hw, _⟩ := hhit
    rw [hset] at hw
    exact (hw.2 hw.1).elim
  · apply finish (complete_union h₁ h₂)
    intro w hw hwx hadj
    rcases hno p hp w hw hadj with h | h | h | h
    exacts [Or.inl h.2.1, Or.inr h.2.1, (hwx h.2).elim, (hwx h.2).elim]
  · apply finish (by simpa using hcomp)
    intro w hw hwx hadj
    rcases hno w hw hadj with h | h
    · exact h
    · rw [hset] at h
      exact (hwx h).elim
  · apply finish (complete_union h₁ h₂)
    intro w hw hwx hadj
    rcases hno p hp w hw hwx hadj with h | h
    exacts [Or.inl h.2.1, Or.inr h.2.1]

end PaperLib.PerfectGraph
