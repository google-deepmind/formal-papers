/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.LocalOfMinimal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.MissedRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import Mathlib.Tactic.TypeStar

/-!
# Attachments of a vertex to a maximal striation

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `L` be a maximal striation. This file states that
for a vertex `f` off `L`, the set of neighbours of `f` in `V(L)` is local for `L` or resolves `L`.
If `f` sees no whole antirung, then the set is local, by the result on connected sets for `{f}`. If
`f` sees a whole antirung, then it has a neighbour on every rung. So the first case applies in the
complement, and the set resolves `L`.

## Main results

* `local_or_resolves_of_maximalStriation`: the vertex attachment theorem for striations

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `(S, T)` be a striation satisfying `MaximalStriationHypotheses`, and let `f` be a vertex off
it. If every antirung has a vertex that is not adjacent to `f`, then the set of neighbours of `f` in
the striation is local. -/
private theorem localForStriation_neighborSet [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → StripTriple V} {T : Fin n → StripTriple V}
    (hs : MaximalStriationHypotheses G S T) {f : V} (hf : f ∉ striationVertices S T)
    (hanti : ∀ j Q, IsSRung Gᶜ (T j) Q → ∃ v ∈ Q, ¬ G.Adj f v) :
    LocalForStriation G S T (G.neighborSet f ∩ striationVertices S T) := by
  rw [← attachments_singleton]
  refine hs.localForStriation_of_connected (Set.singleton_subset_iff.mpr hf)
    (connectedSet_singleton G f) ?_
  rintro _ rfl j Q hQ hcov
  obtain ⟨v, hv, hfv⟩ := hanti j Q hQ
  exact (hfv (hcov v hv)).elim

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `(S, T)` be a maximal striation, and let `f` be a
vertex off it. Then the set of neighbours of `f` in the striation is local for the striation or
resolves it. This is statement 9.4 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem local_or_resolves_of_maximalStriation [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → StripTriple V} {T : Fin n → StripTriple V} (h : MaximalStriationHypotheses G S T)
    {f : V} (hf : f ∉ striationVertices S T) :
    LocalForStriation G S T (G.neighborSet f ∩ striationVertices S T) ∨
      ResolvesStriation G S T (G.neighborSet f ∩ striationVertices S T) := by
  have hL := h.toIsStriation
  by_cases hanti : ∀ j Q, IsSRung Gᶜ (T j) Q → ∃ v ∈ Q, ¬ G.Adj f v
  · exact Or.inl (localForStriation_neighborSet h hf hanti)
  · -- some antirung is seen by `f`, so `f` has a neighbour on every rung
    right
    push Not at hanti
    obtain ⟨j, Q, hQ, hcov⟩ := hanti
    have hf' : f ∉ striationVertices T S := by rwa [striationVertices_swap S T]
    have hkey := localForStriation_neighborSet h.compl hf' fun i P hP => by
      rw [compl_compl] at hP
      have hfP : f ∉ P := fun h => hf (hP.mem_striationVertices_left h)
      by_contra! hnone
      obtain ⟨v, hv, hfv⟩ := exists_not_adj_of_not_adj_rung h.isBerge hL hP hQ hfP
        fun v hv => (hnone v hv).2
      exact hfv (hcov v hv)
    rw [striationVertices_swap S T, compl_neighborSet_inter hf] at hkey
    exact hL.resolves_iff_local_compl.mpr hkey

end PaperLib.PerfectGraph
