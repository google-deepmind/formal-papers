/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
import PaperLib.Combinatorics.WordRepresentable.Orientation
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Basic
import Mathlib.Tactic.FinCases

/-!
# A fixed model of `K₃,₃`

This file fixes `K₃,₃` on `Fin 6`, with parts `0, 1, 2` and `3, 4, 5`. Its nine edges are indexed by
the cells of the `3 × 3` board, and two edges meet exactly when their cells share a row or a column.
The file also removes the edge of one cell and indexes the other eight edges in the same way.
Appearances of `K₃,₃` and of its enlargements are built from these models.

## Main definitions

* `k33Model`: `K₃,₃` on six vertices
* `k33ModelIso`: the isomorphism between `K₃,₃` and the model
* `k33ModelColoring`: a two-colouring of the model
* `k33ModelEdgeVal`: the edge of the model for a cell of the board
* `k33ModelMinus`: the model without the edge of one cell
* `k33ModelMinusEdgeEquiv`: the eight edges of that graph, indexed by the other cells

## Main results

* `k33ModelMinus_lineGraph_adj`: two of the eight edges meet exactly when their cells are adjacent
  in the rook's graph
* `k33ModelMinus_sup_edge`: adding back the removed edge gives the model

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### The model and its edges -/

/-- `K₃,₃` on `Fin 6`, with parts `0, 1, 2` and `3, 4, 5`. -/
@[expose] def k33Model : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro u h; rcases h with h | h <;> omega⟩

/-- The adjacency of `k33Model` is decidable. -/
instance : DecidableRel k33Model.Adj := fun u v => inferInstanceAs (Decidable
  ((u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val)))

/-- The isomorphism from `K₃,₃` to `k33Model`. It sends the left part to `0, 1, 2` and the right
part to `3, 4, 5`. -/
@[expose] def k33ModelIso : completeBipartiteGraph (Fin 3) (Fin 3) ≃g k33Model where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro u v
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [completeBipartiteGraph_adj, k33Model, finSumFinEquiv]

/-- The two-colouring of `k33Model` by its two parts. -/
@[expose] def k33ModelColoring : k33Model.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v => if v.val < 3 then 0 else 1) (by decide)

/-- The edge of `k33Model` for the cell `(i, j)`. It joins the vertices `i` and `3 + j`. -/
@[expose] def k33ModelEdgeVal (p : Fin 3 × Fin 3) : Sym2 (Fin 6) :=
  s(Fin.castAdd 3 p.1, Fin.natAdd 3 p.2)

/-- Different cells give different edges. -/
private theorem k33ModelEdgeVal_injective : Function.Injective k33ModelEdgeVal := by decide

/-- The isomorphism from the `3 × 3` rook's graph to the line graph of `k33Model`. It sends each
cell to its edge. -/
private noncomputable def k33ModelLineGraphIso :
    (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) ≃g k33Model.lineGraph :=
  (SimpleGraph.completeBipartiteGraphLineGraphIso (Fin 3) (Fin 3)).symm.trans k33ModelIso.lineGraph

/-- The isomorphism `k33ModelLineGraphIso` sends the cell `p` to the edge `k33ModelEdgeVal p`. -/
private theorem coe_k33ModelLineGraphIso (p : Fin 3 × Fin 3) :
    (k33ModelLineGraphIso p : Sym2 (Fin 6)) = k33ModelEdgeVal p :=
  SimpleGraph.Iso.coe_lineGraph_apply _ _

/-- The edge of a cell is an edge of `k33Model`. -/
private theorem k33ModelEdgeVal_mem (p : Fin 3 × Fin 3) : k33ModelEdgeVal p ∈ k33Model.edgeSet :=
  coe_k33ModelLineGraphIso p ▸ (k33ModelLineGraphIso p).property

/-! ### The model without one edge -/

/-- The graph `k33Model` without the edge of the cell `c`. -/
@[expose] def k33ModelMinus (c : Fin 3 × Fin 3) : SimpleGraph (Fin 6) :=
  k33Model.deleteEdges {k33ModelEdgeVal c}

/-- The adjacency of `k33ModelMinus c` is decidable. -/
instance (c : Fin 3 × Fin 3) : DecidableRel (k33ModelMinus c).Adj := fun u v =>
  decidable_of_iff (k33Model.Adj u v ∧ s(u, v) ≠ k33ModelEdgeVal c)
    (by rw [k33ModelMinus, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff])

/-- The edge of a cell other than `c` is an edge of `k33ModelMinus c`. -/
private theorem k33ModelEdgeVal_mem_minus {c p : Fin 3 × Fin 3} (hp : p ≠ c) :
    k33ModelEdgeVal p ∈ (k33ModelMinus c).edgeSet := by
  rw [k33ModelMinus, SimpleGraph.edgeSet_deleteEdges]
  exact ⟨k33ModelEdgeVal_mem p, fun h => hp (k33ModelEdgeVal_injective h)⟩

/-- The bijection from the cells other than `c` to the edges of `k33ModelMinus c`. -/
noncomputable def k33ModelMinusEdgeEquiv (c : Fin 3 × Fin 3) :
    {p : Fin 3 × Fin 3 // p ≠ c} ≃ (k33ModelMinus c).edgeSet :=
  Equiv.ofBijective (fun p => ⟨k33ModelEdgeVal p, k33ModelEdgeVal_mem_minus p.property⟩) <| by
    refine ⟨fun p q h => Subtype.ext (k33ModelEdgeVal_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨e, he⟩
    have he' := he
    rw [k33ModelMinus, SimpleGraph.edgeSet_deleteEdges] at he'
    obtain ⟨p, hp⟩ := k33ModelLineGraphIso.surjective ⟨e, he'.1⟩
    have hpe : k33ModelEdgeVal p = e := by rw [← coe_k33ModelLineGraphIso, hp]
    exact ⟨⟨p, fun hpc => he'.2 (by rw [← hpe, hpc]; rfl)⟩, Subtype.ext hpe⟩

/-- The bijection `k33ModelMinusEdgeEquiv c` sends the cell `p` to the edge `k33ModelEdgeVal p`. -/
private theorem coe_k33ModelMinusEdgeEquiv (c : Fin 3 × Fin 3) (p : {p : Fin 3 × Fin 3 // p ≠ c}) :
    (k33ModelMinusEdgeEquiv c p : Sym2 (Fin 6)) = k33ModelEdgeVal p := by
  rfl

/-- Two edges of `k33ModelMinus c` meet exactly when their cells are adjacent in the rook's
graph. -/
theorem k33ModelMinus_lineGraph_adj (c : Fin 3 × Fin 3) (p q : {p : Fin 3 × Fin 3 // p ≠ c}) :
    (k33ModelMinus c).lineGraph.Adj (k33ModelMinusEdgeEquiv c p) (k33ModelMinusEdgeEquiv c q) ↔
      ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj p.val q.val := by
  rw [← k33ModelLineGraphIso.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists,
    SimpleGraph.lineGraph_adj_iff_exists, coe_k33ModelMinusEdgeEquiv, coe_k33ModelMinusEdgeEquiv,
    coe_k33ModelLineGraphIso, coe_k33ModelLineGraphIso, (k33ModelMinusEdgeEquiv c).injective.ne_iff,
    k33ModelLineGraphIso.injective.ne_iff, Subtype.coe_injective.ne_iff]

/-- Adding back the removed edge gives `k33Model`. -/
theorem k33ModelMinus_sup_edge (c : Fin 3 × Fin 3) :
    k33ModelMinus c ⊔ SimpleGraph.edge (Fin.castAdd 3 c.1) (Fin.natAdd 3 c.2) = k33Model := by
  have hc : k33Model.Adj (Fin.castAdd 3 c.1) (Fin.natAdd 3 c.2) := k33ModelEdgeVal_mem c
  ext a b
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj, k33ModelMinus, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, k33ModelEdgeVal, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
    · exact h.1
    · exact hc
    · exact hc.symm
  · intro h
    by_cases hab : (a = Fin.castAdd 3 c.1 ∧ b = Fin.natAdd 3 c.2) ∨
        (a = Fin.natAdd 3 c.2 ∧ b = Fin.castAdd 3 c.1)
    · exact Or.inr ⟨hab, h.ne⟩
    · exact Or.inl ⟨h, hab⟩

end PaperLib.PerfectGraph
