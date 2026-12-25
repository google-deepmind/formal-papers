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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.LocalOfMinimal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Attachments of a connected set to a maximal striation

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `L` be a maximal striation. This file states that
a connected set `F` off `L`, each of whose vertices has local neighbours in `V(L)`, has local
attachments in `V(L)`. Since the neighbours of each vertex of `F` are local, each vertex has
neighbours on at most one strip. So the result on connected sets applies.

## Main results

* `localForStriation_attachments_of_connected`: the connected set theorem for striations

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a maximal striation. Let `F` be a
connected set off the striation such that every vertex of `F` has local neighbours in the striation.
Then the attachments of `F` in the striation are local. This is statement 9.5 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem localForStriation_attachments_of_connected [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → StripTriple V} {T : Fin n → StripTriple V} (h : MaximalStriationHypotheses G S T)
    {F : Set V} (hF : F ⊆ (striationVertices S T)ᶜ) (hFconn : ConnectedSet G F)
    (hFlocal : ∀ f ∈ F, LocalForStriation G S T (G.neighborSet f ∩ striationVertices S T)) :
    LocalForStriation G S T (attachments G F (striationVertices S T)) := by
  refine h.localForStriation_of_connected hF hFconn ?_
  rintro f hf - - - - i i' ⟨v, hv, hfv⟩ ⟨w, hw, hfw⟩
  exact (hFlocal f hf).eq_of_nonempty
    ⟨v, ⟨hfv, strip_subset_striationVertices S T i hv⟩, hv⟩
    ⟨w, ⟨hfw, strip_subset_striationVertices S T i' hw⟩, hw⟩

end PaperLib.PerfectGraph
