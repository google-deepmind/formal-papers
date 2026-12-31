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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33LineGraphComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33MinusEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33Model
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import Mathlib.Tactic.TypeStar

/-!
# Eight vertices that do not occur in the class `F₆`

`K₃,₃` with one edge removed is a bipartite subdivision of `K₄`, with branch-vertices the four
vertices of degree three. So its line graph is an appearance of `K₄` with eight vertices, and no
eight vertices of a graph in `F₃` induce this line graph.

Now take a hole of length six and two nonadjacent vertices, both adjacent to the same two opposite
vertices of the hole. The other four vertices of the hole form two edges. If each of these edges is
joined to the two vertices by a matching, then the eight vertices induce either this line graph or a
double diamond. So this does not occur in `F₆`.

## Main results

* `InF6.false_of_isHoleList_six`: such a hole of length six does not occur in `F₆`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### `K₃,₃` minus an edge

The parts are `0, 1, 2` and `3, 4, 5`, and the removed edge joins `2` and `5`. -/

/-- `K₃,₃` on `Fin 6` without the edge between the vertices `2` and `5`. -/
private abbrev k33MinusEdge : SimpleGraph (Fin 6) := k33ModelMinus (2, 2)

/-- `K₃,₃` minus an edge is bipartite. -/
private theorem k33MinusEdge_bipartite : k33MinusEdge.IsBipartite :=
  ⟨k33ModelColoring.comp (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))⟩

/-- `K₃,₃` minus an edge is a bipartite subdivision of `K₄`. -/
private theorem k33MinusEdge_isBipartiteSubdivision :
    IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) k33MinusEdge :=
  ⟨⟨_, _, isSubdivisionWith_k33ModelMinus⟩, k33MinusEdge_bipartite⟩

/-! ### An appearance of `K₃,₃` minus an edge in a graph -/

/-- Let `w` map the cells of a `3 × 3` board to `V`. If any two of the eight cells other than `(2,
2)` go to adjacent vertices exactly when the cells share a row or a column, then `G` is not in `F₃`.
-/
private theorem not_inF3_of_lineK33MinusEdge {V : Type*} {G : SimpleGraph V}
    (w : Fin 3 × Fin 3 → V)
    (hadj : ∀ p q, p ≠ (2, 2) → q ≠ (2, 2) → p ≠ q →
      (G.Adj (w p) (w q) ↔ (p.1 = q.1 ∨ p.2 = q.2))) :
    ¬ InF3 G := by
  intro hF
  -- for any two cells, some third cell shares a line with the first one only
  have hthird : ∀ p q : Fin 3 × Fin 3, p ≠ (2, 2) → p ≠ q → ¬ (p.1 = q.1 ∨ p.2 = q.2) →
      ∃ r, r ≠ (2, 2) ∧ p ≠ r ∧ q ≠ r ∧ (p.1 = r.1 ∨ p.2 = r.2) ∧ ¬ (q.1 = r.1 ∨ q.2 = r.2) := by
    decide
  have hinj : Function.Injective fun p : {p : Fin 3 × Fin 3 // p ≠ (2, 2)} => w p := by
    intro p q (h : w p = w q)
    by_contra hpq
    have hpq' : p.val ≠ q.val := fun h' => hpq (Subtype.ext h')
    have hn : ¬ (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) := fun h' =>
      G.irrefl (h ▸ (hadj p q p.property q.property hpq').mpr h')
    obtain ⟨r, hr, hpr, hqr, hpr', hqr'⟩ := hthird p q p.property hpq' hn
    exact hqr' ((hadj q r q.property hr hqr).mp (h ▸ (hadj p r p.property hr hpr).mpr hpr'))
  let edge := k33ModelMinusEdgeEquiv (2, 2)
  let f : k33MinusEdge.lineGraph ↪g G :=
    { toFun x := w (edge.symm x)
      inj' := hinj.comp edge.symm.injective
      map_rel_iff' := by
        intro x y
        obtain ⟨p, rfl⟩ := edge.surjective x
        obtain ⟨q, rfl⟩ := edge.surjective y
        refine Iff.trans ?_ (k33ModelMinus_lineGraph_adj _ p q).symm
        simp only [Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, rookGraph_adj_iff]
        by_cases hpq : p.val = q.val
        · simp [hpq]
        · simp [hadj p q p.property q.property hpq, hpq] }
  exact hF.not_appears
    ⟨6, k33MinusEdge, _, k33MinusEdge_isBipartiteSubdivision, ⟨f.isoInduceRange⟩⟩

/-! ### A hole of length six -/

/-- Let `u-c-d-v-e-f-u` be a hole of length six, and let `r, s` be nonadjacent vertices, both
adjacent to `u` and `v`. Suppose that `c` sees `s` but not `r`, that `d` sees `r` but not `s`, and
that `{e, f}` is joined to `{r, s}` by two disjoint edges. Then `G` is not in `F₆`. If the edges are
`es` and `fr`, then the eight vertices induce the line graph of `K₃,₃` minus an edge. Otherwise they
induce a double diamond. -/
theorem InF6.false_of_isHoleList_six {V : Type*} {G : SimpleGraph V} (hG : InF6 G)
    {u c d v e f r s : V} (hC : IsHoleList G [u, c, d, v, e, f]) (hur : G.Adj u r)
    (hus : G.Adj u s) (hvr : G.Adj v r) (hvs : G.Adj v s) (hrs : ¬ G.Adj r s)
    (hc : G.Adj c s ∧ ¬ G.Adj c r) (hd : G.Adj d r ∧ ¬ G.Adj d s)
    (hef : (G.Adj e s ∧ ¬ G.Adj e r ∧ G.Adj f r ∧ ¬ G.Adj f s) ∨
      (G.Adj e r ∧ ¬ G.Adj e s ∧ G.Adj f s ∧ ¬ G.Adj f r)) : False := by
  have hadj := hC.adj_of_six
  simp only [SimpleGraph.compl_adj] at hadj
  clear hC
  rcases hef with hef | hef
  · refine not_inF3_of_lineK33MinusEdge
      (fun p => (![![u, s, c], ![r, v, d], ![f, e, u]] : Fin 3 → Fin 3 → V) p.1 p.2) ?_ hG.toInF3
    simp [Prod.forall, Fin.forall_fin_succ]
    grind [G.adj_comm]
  · refine hG.not_isDoubleDiamond ⟨u, s, c, f, r, v, d, e, ?_⟩
    simp only [isDoubleDiamond_def, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    grind [G.adj_comm]

end PaperLib.PerfectGraph
