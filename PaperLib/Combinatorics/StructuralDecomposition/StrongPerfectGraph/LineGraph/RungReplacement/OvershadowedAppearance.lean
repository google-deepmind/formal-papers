/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.LinkedSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungOfBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungSystem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.SeparatedSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.FromAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import Mathlib.Tactic.TypeStar

/-!
# Overshadowed appearances

This file proves the main result about overshadowed appearances of line graphs. If a Berge graph has
an overshadowed appearance of a 3-connected graph `J`, then some `J`-enlargement has a nondegenerate
appearance or the graph has a balanced skew partition. The appearance gives a rung system in which
one rung has positive even length, and some vertex is dominant for the sets at its two ends. We take
a maximal dominant set `Y`. Either some connected set links the two sides of the cutset given by
`Y`, or no such set exists.

## Main results

* `enlargement_or_balancedSkewPartition_of_overshadowed`: an overshadowed appearance gives a
  nondegenerate enlargement or a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}

/-- Suppose that `φ` sends the edges of `H` at `d` onto the vertices of `K` in `A`. If at most one
edge at `d` is not sent to a neighbour of `v`, then at most one vertex of `A` in `K` is not a
neighbour of `v`. -/
private theorem subsingleton_diff_neighborSet (φ : H.lineGraph ≃g G.induce K) {d : W} {A : Set V}
    (hd : ∀ e : H.edgeSet, d ∈ (e : Sym2 W) ↔ (φ e : V) ∈ A) {v : V}
    (h : (H.incidenceSet d \ edgePreimage φ (G.neighborSet v)).Subsingleton) :
    ((A ∩ K) \ G.neighborSet v).Subsingleton := by
  rintro x ⟨⟨hxA, hxK⟩, hxv⟩ y ⟨⟨hyA, hyK⟩, hyv⟩
  obtain ⟨e, he, rfl⟩ := exists_edge φ hxK
  obtain ⟨f, hf, rfl⟩ := exists_edge φ hyK
  obtain rfl : e = f := h ⟨⟨he, (hd ⟨e, he⟩).mpr hxA⟩, fun ⟨_, h⟩ => hxv h⟩
    ⟨⟨hf, (hd ⟨f, hf⟩).mpr hyA⟩, fun ⟨_, h⟩ => hyv h⟩
  rfl

/-- Let `G` be Berge, and let some appearance of a 3-connected graph `J` in `G` be overshadowed.
Then some `J`-enlargement has a nondegenerate appearance in `G` or `G` admits a balanced skew
partition. This is statement 7.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem enlargement_or_balancedSkewPartition_of_overshadowed [Finite V] [Finite U]
    (hG : IsBerge G) {J : SimpleGraph U} (hJ : J.IsVertexConnected 3)
    (h : HasOvershadowedAppearance G J) :
    HasNondegenerateEnlargement G J ∨ AdmitsBalancedSkewPartition G := by
  obtain ⟨n, H, K, φ, happ, D, d₁, d₂, v, hD, hDfrom, hodd, hlen, hv₁, hv₂⟩ := h
  obtain ⟨S, N, R, hSN, hForms, -, rfl⟩ := happ.exists_stripSystem
  have hchoice := rungChoice_of_formsLineGraph hJ hSN hForms
  -- the long odd branch comes from a rung of positive even length
  obtain ⟨c₁, c₂, hc, hc₁, hc₂, -, hlen'⟩ := exists_rung_of_branch hJ hSN hForms φ hD hDfrom
  have hv : IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) v := by
    rw [IsDominantFor, hchoice.rungHeads_eq hSN, hchoice.rungHeads_eq hSN]
    exact ⟨subsingleton_diff_neighborSet φ hc₁ hv₁, subsingleton_diff_neighborSet φ hc₂ hv₂⟩
  obtain ⟨Y, hvY, hY⟩ := hv.exists_maximal_isDominantSet
  have hdom : IsDominatedRung G J R c₁ c₂ Y :=
    ⟨⟨hchoice.isRungSystem hG hJ hSN, hc, by grind, by omega⟩, hY⟩
  by_cases hlink : ∃ F, IsLink G J R c₁ c₂ Y F
  · obtain ⟨F, hF⟩ := hlink
    exact Or.inl (hdom.hasNondegenerateEnlargement_of_isLink hG hJ hF)
  · exact Or.inr (hdom.balancedSkewPartition_of_not_isLink hG hJ ⟨v, hvY⟩ (not_exists.mp hlink))

end PaperLib.PerfectGraph
