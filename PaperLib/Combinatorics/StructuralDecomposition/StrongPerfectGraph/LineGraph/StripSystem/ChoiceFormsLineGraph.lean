/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.BergeBipartite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSubdivision
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Triangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Every choice of rungs forms a line graph

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Choose a
`uv`-rung `R u v` for every edge `uv` of `J`, such that `R v u` is the reverse of `R u v`. This file
shows that the subgraph induced on the vertices of these rungs is the line graph of a bipartite
subdivision `H` of `J`, with `H` on `Fin n` for some `n`. In other words, the choice of rungs forms
`L(H)`.

The file on the subdivision of a choice of rungs gives a subdivision `H`. If `H` has no triangle,
then it is bipartite, since its line graph is an induced subgraph of the Berge graph `G`. A triangle
of `H` would give a triangle of `J` whose three rungs have length zero. This is impossible, because
the total length of the rungs around a triangle of `J` is odd for the special rungs, and by 8.1 it
has the same parity for all rungs.

The condition that `R v u` is the reverse of `R u v` is needed. Without it, two different rungs of
one strip could both be chosen, and then no such `H` exists.

## Main results

* `exists_formsLineGraph_of_rungs`: every choice of rungs forms a line graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let `R`
be a choice of rungs. Then for some `n` there is a graph `H` on `Fin n` such that `R` forms `L(H)`.
-/
theorem exists_formsLineGraph_of_rungs {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : J.IsVertexConnected 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    {R : U → U → List V} (hR : RungChoice G J S N R) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), FormsLineGraph G J S N R H := by
  obtain ⟨W, H, ι, T, φ, hT, hlen, -⟩ := hSN.exists_subdivision_of_rungs hR
  have hbip : H.IsBipartite := by
    refine isBipartite_of_lineGraph_iso hG φ fun a b c hab hbc hac => ?_
    obtain ⟨u, v, w, huv, hvw, hwu, h₁, h₂, h₃⟩ := hT.exists_of_triangle hab hbc hac
    have hodd := odd_sum_rung_lengths_triangle hG hJ hSN hR.isUVRung huv hvw hwu
    rw [hlen u v huv] at h₁
    rw [hlen v w hvw] at h₂
    rw [hlen w u hwu] at h₃
    simp [pathLength, Nat.succ_injective h₁, Nat.succ_injective h₂, Nat.succ_injective h₃] at hodd
  have := hT.finite
  have := Fintype.ofFinite W
  have ψ := H.overFinIso rfl
  exact ⟨_, _, hR.isUVRung, IsBipartiteSubdivision.map ψ ⟨⟨ι, T, hT⟩, hbip⟩,
    ⟨ψ.lineGraph.symm.trans φ⟩⟩

end PaperLib.PerfectGraph
