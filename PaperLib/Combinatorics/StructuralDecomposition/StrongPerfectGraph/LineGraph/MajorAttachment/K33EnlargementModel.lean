/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# A fixed model of a `K₃,₃` enlargement

This file fixes `K₃,₃` on `Fin 6`, indexes its nine edges by `Fin 3 × Fin 3`, and adds one edge
inside a part. A shear of the indices turns disjoint edges into meeting edges. The enlargement in
the odd antipath case of the major attachment theorem is built from this model.

## Main definitions

* `k33Model`: a model of `K₃,₃` on six vertices
* `k33ModelEdgeVal`: the edges of the model as pairs
* `k33ModelEdge`: the edges of the model as edge set elements
* `k33ModelEdgeEquiv`: the edges of the model indexed by a finite type
* `k33ModelShear`: the matching of model edges with old indices
* `k33ModelEnlarged`: the model with one extra edge
* `k33ModelColoring`: a two-colouring of the model

## Main results

* `k33Model_lineGraph_adj`: adjacency in the line graph of the model
* `isJEnlargement_k33ModelEnlarged`: the enlarged model is a `K₃,₃`-enlargement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- `K₃,₃` on `Fin 6`, with parts `0, 1, 2` and `3, 4, 5`. -/
@[expose] def k33Model : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val)
  symm := by refine ⟨?_⟩; tauto
  loopless := ⟨by intro u h; rcases h with h | h <;> omega⟩

instance : DecidableRel k33Model.Adj := fun u v => inferInstanceAs (Decidable
  ((u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val)))

/-- The map sends the left part to `0,1,2` and the right part to `3,4,5`. -/
private def k33Iso : completeBipartiteGraph (Fin 3) (Fin 3) ≃g k33Model where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro u v
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [completeBipartiteGraph_adj, k33Model, finSumFinEquiv]

/-- The edge of `k33Model` with the given ends in the two parts. -/
@[expose] def k33ModelEdgeVal (ij : Fin 3 × Fin 3) : Sym2 (Fin 6) :=
  s(Fin.castAdd 3 ij.1, Fin.natAdd 3 ij.2)

/-- Each `k33ModelEdgeVal ij` is an edge of `k33Model`. -/
theorem k33ModelEdgeVal_mem (ij : Fin 3 × Fin 3) : k33ModelEdgeVal ij ∈ k33Model.edgeSet := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

/-- The edge of `k33Model` for a pair of ends in `Fin 3 × Fin 3`. -/
@[expose] def k33ModelEdge (ij : Fin 3 × Fin 3) : k33Model.edgeSet :=
    ⟨k33ModelEdgeVal ij, k33ModelEdgeVal_mem ij⟩

/-- `k33ModelEdge` is a bijection onto the edge set of `k33Model`. -/
theorem k33ModelEdge_bijective : Function.Bijective k33ModelEdge := by
  constructor
  · intro i j h
    have hval : k33ModelEdgeVal i = k33ModelEdgeVal j := congrArg Subtype.val h
    exact (show Function.Injective k33ModelEdgeVal by decide) hval
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> try (contradiction)
      all_goals first
        | exact ⟨(0, 0), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩ | exact
            ⟨(0, 1), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩ | exact
            ⟨(0, 2), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩
        | exact ⟨(1, 0), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩ | exact
            ⟨(1, 1), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩ | exact
            ⟨(1, 2), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩
        | exact ⟨(2, 0), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩ | exact
            ⟨(2, 1), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩ | exact
            ⟨(2, 2), by apply Subtype.ext; dsimp only [k33ModelEdge]; decide⟩

/-- The bijection between `Fin 3 × Fin 3` and the edge set of `k33Model`. -/
@[expose] noncomputable def k33ModelEdgeEquiv : (Fin 3 × Fin 3) ≃ k33Model.edgeSet :=
  Equiv.ofBijective k33ModelEdge k33ModelEdge_bijective

/-- Two edges of `k33Model` meet exactly when their indices are distinct and agree in one
coordinate. -/
theorem k33Model_lineGraph_adj (i j : Fin 3 × Fin 3) :
    k33Model.lineGraph.Adj (k33ModelEdge i) (k33ModelEdge j) ↔ i ≠ j ∧ (i.1 = j.1 ∨ i.2 = j.2) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  have hinj := k33ModelEdge_bijective.1
  simp only [ne_eq, hinj.eq_iff]
  revert i j
  decide

/-- The shear of indices that turns disjoint edges of the old graph into meeting edges of the new
one. -/
@[expose] def k33ModelShear (ij : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (ij.1 - ij.2, -ij.1 - ij.2)

/-- The shear `k33ModelShear` is injective. -/
theorem k33ModelShear_injective : Function.Injective k33ModelShear := by decide

/-- Two sheared indices differ in both coordinates exactly when the original indices are distinct
and agree in one coordinate. -/
theorem k33ModelShear_disjoint (i j : Fin 3 × Fin 3) :
    (k33ModelShear i).1 ≠ (k33ModelShear j).1 ∧ (k33ModelShear i).2 ≠ (k33ModelShear j).2 ↔
      i ≠ j ∧ (i.1 = j.1 ∨ i.2 = j.2) := by revert i j; decide

/-- The first coordinate of an index is read off from the difference of the coordinates of its
shear. -/
theorem k33ModelShear_class (i : Fin 3 × Fin 3) :
    ((k33ModelShear i).2 = (k33ModelShear i).1 ↔ i.1 = 0) ∧
    ((k33ModelShear i).2 = (k33ModelShear i).1 + 1 ↔ i.1 = 1) := by revert i; decide

/-- The vertex `0` lies on `k33ModelEdgeVal i` exactly when the first coordinate of `i` is `0`. -/
theorem zero_mem_k33ModelEdgeVal (i : Fin 3 × Fin 3) : (0 : Fin 6) ∈ k33ModelEdgeVal i ↔ i.1 =
    0 := by
  revert i; decide

/-- The vertex `1` lies on `k33ModelEdgeVal i` exactly when the first coordinate of `i` is `1`. -/
theorem one_mem_k33ModelEdgeVal (i : Fin 3 × Fin 3) : (1 : Fin 6) ∈ k33ModelEdgeVal i ↔ i.1 =
    1 := by
  revert i; decide

/-- `k33Model` with the edge between the vertices `0` and `1` added. -/
@[expose] def k33ModelEnlarged : SimpleGraph (Fin 6) := k33Model ⊔ SimpleGraph.edge 0 1

/-- The bipartite colouring of `k33Model`. -/
@[expose] def k33ModelColoring : k33Model.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v => if v.val < 3 then 0 else 1) (by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [k33Model])

/-- If `J` is `K₃,₃`, then `k33ModelEnlarged` is a `J`-enlargement. The added edge keeps the graph
3-connected and contains `K₃,₃` as a proper spanning subgraph. -/
theorem isJEnlargement_k33ModelEnlarged {m : ℕ} (J : SimpleGraph (Fin m))
    (hJ : Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    IsJEnlargement J k33ModelEnlarged := by
  obtain ⟨ψ⟩ := hJ
  have h3 : IsKConnected k33Model 3 := isKConnected_of_iso k33Iso k33_three_connected
  refine ⟨⟨h3.1, ?_⟩, ?_⟩
  · intro S hS
    exact (h3.2 S hS).mono (fun _ _ h => Or.inl h)
  · let S : k33ModelEnlarged.Subgraph :=
      SimpleGraph.toSubgraph k33Model (show k33Model ≤ k33ModelEnlarged from le_sup_left)
    refine ⟨S, ?_, 6, k33Model, ?_, ?_⟩
    · intro htop
      have h01 : S.Adj 0 1 := by
        rw [htop]
        exact Or.inr (by simp [SimpleGraph.edge_adj])
      exact (show ¬ k33Model.Adj 0 1 by decide) h01
    · exact isSubdivision_of_iso_base (ψ.trans k33Iso).symm
        (isSubdivision_self k33Model)
    · exact ⟨(SimpleGraph.toSubgraph k33Model (show k33Model ≤ k33ModelEnlarged from
          le_sup_left)).spanningCoeEquivCoeOfSpanning
        (SimpleGraph.toSubgraph.isSpanning k33Model (show k33Model ≤ k33ModelEnlarged from
            le_sup_left)) |>.symm⟩

end PaperLib.PerfectGraph
