/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33LineGraphComplement
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import Mathlib.Data.Fin.VecNotation

/-!
# A concrete model of `K₃,₃` minus an edge

This file fixes `K₃,₃` on `Fin 6` and the graph `rookTheta` obtained by deleting one edge. It
matches the eight edges of `rookTheta` with eight cells of the `3 × 3` board, so that two edges meet
exactly when their cells are adjacent in the complement of the rook's graph. This model is the host
of the complement appearance in the `K₃,₃` case of the major attachment theorem.

## Main definitions

* `K33Adj`: adjacency of `K₃,₃` on `Fin 6`
* `k33Six`: the graph `K₃,₃` on `Fin 6`
* `RookThetaAdj`: adjacency of `K₃,₃` minus one edge
* `rookTheta`: the graph `K₃,₃` on `Fin 6` minus the edge `s(1, 3)`
* `rookCell`: the board cell of each edge of `rookTheta`
* `rookEdge`: the eight edges of `rookTheta`
* `rookEdgeEquiv`: the edges of `rookTheta` indexed by `Fin 8`
* `rookColoring`: a two-colouring of `rookTheta`

## Main results

* `rookEdge_lineGraph_adj`: two edges of `rookTheta` meet exactly when their cells are adjacent in
  the complement of the rook graph
* `rookTheta_sup_edge`: adding back the deleted edge gives `K₃,₃`
* `k33Six_iso`: `k33Six` is isomorphic to `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### The two fixed graphs on `Fin 6` -/

/-- Adjacency of the complete bipartite graph between `{0,1,2}` and `{3,4,5}`. -/
@[expose] def K33Adj (a b : Fin 6) : Prop :=
  ((a : ℕ) < 3 ∧ 3 ≤ (b : ℕ)) ∨ ((b : ℕ) < 3 ∧ 3 ≤ (a : ℕ))

instance : DecidableRel K33Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- `K₃,₃` on `Fin 6`, with parts `{0,1,2}` and `{3,4,5}`. -/
def k33Six : SimpleGraph (Fin 6) where
  Adj := K33Adj
  symm := by refine ⟨?_⟩; intro a b h; exact h.symm
  loopless := ⟨by decide⟩

instance : DecidableRel k33Six.Adj := inferInstanceAs (DecidableRel K33Adj)

/-- Adjacency of `k33Six` with the edge `s(1, 3)` removed. -/
@[expose] def RookThetaAdj (a b : Fin 6) : Prop :=
  K33Adj a b ∧ ¬ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))

instance : DecidableRel RookThetaAdj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `K₃,₃` on `Fin 6` with the edge `s(1, 3)` deleted: the host of the appearance before the
antipath is put back in place of that edge. -/
@[expose] def rookTheta : SimpleGraph (Fin 6) where
  Adj := RookThetaAdj
  symm := by
    refine ⟨?_⟩
    intro a b h
    exact ⟨h.1.symm, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h.2 (by simp)⟩
  loopless := ⟨by decide⟩

instance : DecidableRel rookTheta.Adj := inferInstanceAs (DecidableRel RookThetaAdj)

/-! ### The eight edges -/

/-- The eight edges of `rookTheta`, in the order of the cells listed by `rookCell`. -/
def rookEdgeVal : Fin 8 → Sym2 (Fin 6)
  | 0 => s(0, 3)
  | 1 => s(1, 5)
  | 2 => s(2, 4)
  | 3 => s(1, 4)
  | 4 => s(2, 3)
  | 5 => s(0, 5)
  | 6 => s(2, 5)
  | 7 => s(0, 4)

/-- The cell of the original `3 × 3` board that each edge of `rookTheta` comes from: the eight
cells other than `(2, 2)`, in lexicographic order.  The pairing is the shear
`(i, j) ↦ (i + j, i + 2j)`, with a row `p` written as the vertex `p` and a column `q` as the
vertex `q + 3`. -/
@[expose] def rookCell : Fin 8 → Fin 3 × Fin 3
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 0)
  | 4 => (1, 1)
  | 5 => (1, 2)
  | 6 => (2, 0)
  | 7 => (2, 1)

/-- Different edges of `rookTheta` come from different cells. -/
theorem rookCell_injective : Function.Injective rookCell := by decide

/-- No edge of `rookTheta` comes from the cell `(2, 2)`. -/
theorem rookCell_ne_two_two (k : Fin 8) : rookCell k ≠ (2, 2) := by revert k; decide

private theorem rookCell_surjective (i : Fin 3 × Fin 3) (hi : i ≠
    (2, 2)) : ∃ k, rookCell k = i := by
  revert i
  decide

theorem rookEdgeVal_mem (k : Fin 8) : rookEdgeVal k ∈ rookTheta.edgeSet := by revert k; decide

/-- The eight edges of `rookTheta` as elements of its edge set. -/
@[expose] def rookEdge (k : Fin 8) : rookTheta.edgeSet := ⟨rookEdgeVal k, rookEdgeVal_mem k⟩

private theorem rookEdgeVal_surj (a b : Fin 6) (h : rookTheta.Adj a b) :
    ∃ k, rookEdgeVal k = s(a, b) := by
  revert a b
  decide

/-- The map `rookEdge` is a bijection onto the edges of `rookTheta`. -/
theorem rookEdge_bijective : Function.Bijective rookEdge := by
  constructor
  · intro k l h
    have hv : rookEdgeVal k = rookEdgeVal l := congrArg Subtype.val h
    revert hv
    revert k l
    decide
  · rintro ⟨e, he⟩
    revert he
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      obtain ⟨k, hk⟩ := rookEdgeVal_surj a b ((SimpleGraph.mem_edgeSet _).mp he)
      exact ⟨k, Subtype.ext hk⟩

/-- The equivalence `Fin 8 ≃ E(rookTheta)`. -/
@[expose] noncomputable def rookEdgeEquiv : Fin 8 ≃ rookTheta.edgeSet :=
  Equiv.ofBijective rookEdge rookEdge_bijective

/-- **The dictionary.**  Two of the eight edges of `rookTheta` share an end exactly when the
two cells they come from differ in both coordinates, i.e. are adjacent in `rook33ᶜ`. -/
theorem rookEdge_lineGraph_adj (k l : Fin 8) :
    rookTheta.lineGraph.Adj (rookEdge k) (rookEdge l) ↔ rook33ᶜ.Adj (rookCell k) (rookCell l) := by
  simp only [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.compl_adj, rook33_adj_iff]
  revert k l
  decide

/-! ### The two ends of the deleted edge -/

/-- The vertex `3` lies on the edges with index `0` and `4` and on no others. -/
theorem rookEdge_mem_three (k : Fin 8) :
    (3 : Fin 6) ∈ (rookEdge k : Sym2 (Fin 6)) ↔ (k = 0 ∨ k = 4) := by
  revert k
  decide

/-- The vertex `1` lies on the edges with index `1` and `3` and on no others. -/
theorem rookEdge_mem_one (k : Fin 8) :
    (1 : Fin 6) ∈ (rookEdge k : Sym2 (Fin 6)) ↔ (k = 1 ∨ k = 3) := by
  revert k
  decide

/-- The vertices `3` and `1` are not adjacent in `rookTheta`. -/
theorem rookTheta_not_adj : ¬ rookTheta.Adj 3 1 := by decide

/-- The vertices `3` and `0` are adjacent in `rookTheta`. -/
theorem rookTheta_adj_three_zero : rookTheta.Adj 3 0 := by decide

/-- The vertices `3` and `2` are adjacent in `rookTheta`. -/
theorem rookTheta_adj_three_two : rookTheta.Adj 3 2 := by decide

/-- The vertices `1` and `4` are adjacent in `rookTheta`. -/
theorem rookTheta_adj_one_four : rookTheta.Adj 1 4 := by decide

/-- The vertices `1` and `5` are adjacent in `rookTheta`. -/
theorem rookTheta_adj_one_five : rookTheta.Adj 1 5 := by decide

/-! ### Putting the deleted edge back -/

/-- Adding the edge `s(3, 1)` to `rookTheta` gives `k33Six`. -/
theorem rookTheta_sup_edge : rookTheta ⊔ SimpleGraph.edge (3 : Fin 6) 1 = k33Six := by
  ext a b
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  revert a b
  decide

/-- The graph `k33Six` is isomorphic to the complete bipartite graph `K₃,₃`. -/
theorem k33Six_iso : Nonempty (k33Six ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
  iso_completeBipartite_three_three
    ![0, 1, 2] ![3, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The bipartition of `rookTheta` that puts the two ends of the deleted edge on opposite
sides, with the column end `3` coloured `0`. -/
def rookColoring : rookTheta.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v => if (v : ℕ) < 3 then 1 else 0) (by decide)

/-- The colouring `rookColoring` gives the vertex `3` the colour `0`. -/
theorem rookColoring_three : rookColoring 3 = 0 := by decide

/-- The colouring `rookColoring` gives the vertex `1` the colour `1`. -/
theorem rookColoring_one : rookColoring 1 = 1 := by decide

end PaperLib.PerfectGraph
