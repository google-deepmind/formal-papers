/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.SymmetricRungChoice
import Mathlib.Tactic.TypeStar

/-!
# A choice of rungs through a given rung

Let `(S, N)` be a `J`-strip system in a Berge graph, where `J` is 3-connected, and let `R₀` be a
`uv`-rung. This file shows that some choice of rungs that uses `R₀` on the edge `uv` forms a line
graph `L(H)`. A choice with one rung on every edge, symmetric under reversal and equal to `R₀` on
`uv`, exists by the previous file. Every such choice forms a line graph, as shown in a separate
file.

## Main results

* `exists_formsLineGraph_with_rung`: the choice

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, with `J` 3-connected, and let `R₀` be a
`uv`-rung. Then there are a graph `H` on `Fin n` and a choice of rungs `R` that forms `L(H)` and has
`R u v = R₀`. -/
theorem exists_formsLineGraph_with_rung {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (u v : U) (huv : J.Adj u v) (R₀ : List V) (hR₀ : IsUVRung G J S N u v R₀) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V),
      FormsLineGraph G J S N R H ∧ R u v = R₀ := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  -- Choose an `ij`-rung for each edge `ij` of `J`, with the prescribed rung `R₀` at `uv`.
  -- Reversing the edge reverses the rung.
  obtain ⟨R, hR, hRrev, hRuv⟩ :=
    exists_symmetric_rung_family hSN huv hR₀
  -- This choice of rungs forms a line graph `L(H)`.
  obtain ⟨n, H, hforms⟩ :=
    exists_formsLineGraph_of_rungs G hG J hJ S N hSN R hR
      hRrev
  exact ⟨n, H, R, hforms, hRuv⟩

end PaperLib.PerfectGraph
