/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockStructure
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.TwoVertexSides
import Mathlib.Tactic.TypeStar

/-!
# The two sets form one antipath

In an optimal counterexample, there is an antipath `x₁-⋯-x_s-y₁-⋯-y_t` with `s, t > 1`, whose first
part is `X` and whose second part is `Y`. This combines the size bound, the non-cut vertices of each
side, and the unique missing pair between the sides.

## Main results

* `exists_antipath_blocks`: the antipath exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. Suppose the result on two deletable vertices holds for both `X` and `Y`.
Then there are lists `p` and `q`, each with more than one vertex, such that `p ++ q` is an antipath,
the vertices of `p` are exactly `X`, and the vertices of `q` are exactly `Y`. -/
theorem exists_antipath_blocks [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p, (VertexComplete G w c.X ↔ w = c.core.p₁))
    (hsfirst : ∀ w ∈ (swapCounterexample G z c hfirst).core.p,
      (VertexComplete G w (swapCounterexample G z c hfirst).X ↔
        w = (swapCounterexample G z c hfirst).core.p₁))
    (hc : ∀ a ∈ c.X, ∀ b ∈ c.X, a ≠ b →
      AnticonnectedSet G (c.X \ {a}) → AnticonnectedSet G (c.X \ {b}) →
      Disjoint c.X c.Y ∧
        ((∀ v ∈ c.X, ((∃ y ∈ c.Y, ¬ G.Adj v y) ↔ v = a)) ∨
         (∀ v ∈ c.X, ((∃ y ∈ c.Y, ¬ G.Adj v y) ↔ v = b))))
    (hsc : ∀ a ∈ c.Y, ∀ b ∈ c.Y, a ≠ b →
      AnticonnectedSet G (c.Y \ {a}) → AnticonnectedSet G (c.Y \ {b}) →
      Disjoint c.Y c.X ∧
        ((∀ v ∈ c.Y, ((∃ y ∈ c.X, ¬ G.Adj v y) ↔ v = a)) ∨
         (∀ v ∈ c.Y, ((∃ y ∈ c.X, ¬ G.Adj v y) ↔ v = b)))) :
    ∃ p q : List V, ∃ a b : V,
      1 < p.length ∧ 1 < q.length ∧ p.head? = some a ∧ q.getLast? = some b ∧
      IsAntipathFrom G (p ++ q) a b ∧
      (∀ v, v ∈ p ↔ v ∈ c.X) ∧ (∀ v, v ∈ q ↔ v ∈ c.Y) := by
  classical
  have hX := not_subsingleton_X G hG z c hfirst
  have hY : ¬ c.Y.Subsingleton :=
    not_subsingleton_X G hG z (swapCounterexample G z c hfirst) hsfirst
  obtain ⟨p, a, x, hp, hpl, hpX, hd, hx⟩ :=
    exists_block_antipath G c.X c.Y c.anticonnectedSet_X hX hc
  obtain ⟨q, b, y, hq, hql, hqY, _, hy⟩ :=
    exists_block_antipath G c.Y c.X c.anticonnectedSet_Y hY hsc
  refine ⟨p, q.reverse, a, b, hpl, ?_, hp.head?_eq, ?_, ?_, hpX, ?_⟩
  · simpa only [List.length_reverse] using hql
  · simpa only [List.getLast?_reverse] using hq.head?_eq
  · exact isAntipathFrom_append_reverse_blocks G c.X c.Y p q a x b y hp hq hpX hqY hd hx hy
  · intro v
    simpa only [List.mem_reverse] using hqY v

end PaperLib.PerfectGraph
