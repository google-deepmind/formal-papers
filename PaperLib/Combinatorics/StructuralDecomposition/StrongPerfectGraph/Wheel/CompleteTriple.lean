/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths

/-!
# Three consecutive complete rim vertices

Let `C` be the rim of a wheel with hub `Y`. Several results on wheels end with three consecutive
`Y`-complete vertices `p, q, r` of `C`, and some of them also give a path from `p` to `r` that
leaves the rim. If this path replaces `q`, then the rim becomes a hole with fewer `Y`-complete
edges. This file defines such triples and paths.

## Main definitions

* `IsCompleteTriple`: three consecutive complete vertices of the rim
* `IsTriplePath`: a path off the rim that joins the first one to the last one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C P : List V} {Y Y' F F' : Set V} {p q r u v : V}

/-- The vertices `p, q, r` of the rim `C` are consecutive, and all three are `Y`-complete. -/
structure IsCompleteTriple (G : SimpleGraph V) (C : List V) (Y : Set V) (p q r : V) : Prop
    extends IsRimNeighbours G C q p r where
  /-- The first vertex `p` is `Y`-complete. -/
  vertexComplete_left : VertexComplete G p Y
  /-- The middle vertex `q` is `Y`-complete. -/
  vertexComplete_middle : VertexComplete G q Y
  /-- The last vertex `r` is `Y`-complete. -/
  vertexComplete_right : VertexComplete G r Y

/-- The vertices `p, q, r` of the rim `C` are consecutive and `Y`-complete, and `P` is a path from
`p` to `r` with interior in `F`. The interior of `P` has no neighbours on `C` other than
`p, q, r`. -/
structure IsTriplePath (G : SimpleGraph V) (C : List V) (Y F : Set V) (p q r : V) (P : List V) :
    Prop extends IsCompleteTriple G C Y p q r where
  /-- The list `P` is a path from `p` to `r`. -/
  isPathFrom : IsPathFrom G P p r
  /-- Every internal vertex of `P` is in `F`. -/
  interior_mem : ∀ v ∈ interior P, v ∈ F
  /-- An internal vertex of `P` has no rim neighbours other than `p, q, r`. -/
  eq_of_adj : ∀ v ∈ interior P, ∀ u ∈ C, G.Adj v u → u = p ∨ u = q ∨ u = r

namespace IsCompleteTriple

/-- The set `Y` can be replaced by a smaller set. -/
theorem mono (h : IsCompleteTriple G C Y p q r) (hY : Y' ⊆ Y) : IsCompleteTriple G C Y' p q r where
  __ := h
  vertexComplete_left := h.vertexComplete_left.mono hY
  vertexComplete_middle := h.vertexComplete_middle.mono hY
  vertexComplete_right := h.vertexComplete_right.mono hY

/-- A vertex `v` of the set is adjacent to all three vertices. -/
theorem adj (h : IsCompleteTriple G C Y p q r) (hv : v ∈ Y) :
    G.Adj v p ∧ G.Adj v q ∧ G.Adj v r :=
  ⟨(h.vertexComplete_left v hv).symm, (h.vertexComplete_middle v hv).symm,
    (h.vertexComplete_right v hv).symm⟩

/-- If a vertex `v` of the set has another neighbour on the rim, then it has at least four. -/
theorem four_le_ncard (h : IsCompleteTriple G C Y p q r) (hv : v ∈ Y) (hu : u ∈ C)
    (hvu : G.Adj v u) (hp : u ≠ p) (hq : u ≠ q) (hr : u ≠ r) :
    4 ≤ {c | c ∈ C ∧ G.Adj v c}.ncard := by
  obtain ⟨hvp, hvq, hvr⟩ := h.adj hv
  exact PerfectGraph.four_le_ncard ((List.finite_toSet C).subset fun _ hc => hc.1)
    ⟨h.left_mem, hvp⟩ ⟨h.mem, hvq⟩ ⟨h.right_mem, hvr⟩ ⟨hu, hvu⟩ h.adj_left.ne' h.ne hp.symm
    h.adj_right.ne hq.symm hr.symm

end IsCompleteTriple

/-- The set `F` that contains the interior of the path can be replaced by a larger set. -/
theorem IsTriplePath.mono (h : IsTriplePath G C Y F p q r P) (hF : ∀ v ∈ F, v ∈ F') :
    IsTriplePath G C Y F' p q r P :=
  { h with interior_mem := fun v hv => hF v (h.interior_mem v hv) }

/-! ### Examples -/

section Examples

/-- The graph of the examples below: the hole `0, 1, 2, 3, 4, 5`, the vertex `6` adjacent to `0`,
`1` and `2`, and the vertex `7` adjacent to `0` and `2`. -/
private def tripleWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 6 ∧ b.val < 6 ∧ b.val = (a.val + 1) % 6) ∨ (a = 6 ∧ b.val < 3) ∨
      (a = 7 ∧ (b = 0 ∨ b = 2))

private instance : DecidableRel tripleWitness.Adj := fun a b => by
  unfold tripleWitness; infer_instance

private theorem isCompleteTriple_tripleWitness :
    IsCompleteTriple tripleWitness [0, 1, 2, 3, 4, 5] {6} 0 1 2 where
  toIsRimNeighbours :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  vertexComplete_left := vertexComplete_singleton.mpr (by decide)
  vertexComplete_middle := vertexComplete_singleton.mpr (by decide)
  vertexComplete_right := vertexComplete_singleton.mpr (by decide)

/-- The consecutive rim vertices `0, 1, 2` are complete to `{6}`. -/
example : IsCompleteTriple tripleWitness [0, 1, 2, 3, 4, 5] {6} 0 1 2 :=
  isCompleteTriple_tripleWitness

/-- The path `0-7-2` joins the ends of this triple, and `7` has no other rim neighbours. -/
example : IsTriplePath tripleWitness [0, 1, 2, 3, 4, 5] {6} {7} 0 1 2 [0, 7, 2] where
  toIsCompleteTriple := isCompleteTriple_tripleWitness
  isPathFrom := ⟨isPathList_of_two_edges (by decide) (by decide) (by decide) (by decide), rfl, rfl⟩
  interior_mem := by simp [interior]
  eq_of_adj := by
    simp only [interior, List.tail_cons, List.dropLast_cons_cons, List.dropLast_singleton,
      List.mem_singleton, forall_eq]
    decide

end Examples

end PaperLib.PerfectGraph
