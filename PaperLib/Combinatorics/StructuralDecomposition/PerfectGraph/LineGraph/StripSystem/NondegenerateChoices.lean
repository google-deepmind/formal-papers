/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.MixedRungLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import Mathlib.Tactic.TypeStar

/-!
# Every choice of rungs in a nondegenerate system is nondegenerate

Let `(S, N)` be a nondegenerate `J`-strip system in a Berge graph `G`, where `J` is 3-connected.
This file states that if no appearance of `J` in `G` is overshadowed, then every choice of rungs
forms a nondegenerate appearance of `J`. Suppose some choice forms a degenerate appearance. Since
the system is nondegenerate, another choice forms a nondegenerate one. Comparing the two gives an
edge of `J` with a rung of length zero and a rung of positive length. Then the result on strips with
rungs of mixed length gives an overshadowed appearance.

## Main results

* `nondegenerateAppearance_of_formsLineGraph`: every choice is nondegenerate

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a nondegenerate `J`-strip system in a Berge graph `G`, where `J` is 3-connected.
If no appearance of `J` in `G` is overshadowed, then for every choice of rungs forming `L(H)`, the
appearance given by `H` is nondegenerate. This is statement 8.3 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem nondegenerateAppearance_of_formsLineGraph [Finite V] {U : Type*} [Finite U] (G :
    SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hnd : NondegenerateStripSystem G J S N)
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
        (φ : H.lineGraph ≃g G.induce K'),
        IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' φ) :
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V),
      FormsLineGraph G J S N R H → NondegenerateAppearance J H := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  obtain ⟨n₀, H₀, R₀, hForms₀, hnd₀⟩ := hnd
  intro n H R hForms hdeg
  obtain ⟨u, v, huv, hzero, hpos⟩ :=
    exists_zero_rung_of_degenerate G J hJ S N hSN
      hForms₀ hnd₀ hForms hdeg
  exact hnoover
    (exists_overshadowed_of_mixed_rungs G hG J hJ S N hSN
      ⟨u, v, huv, R u v, R₀ u v, hForms.1 u v huv, hzero, hForms₀.1 u v huv, hpos⟩)

end PaperLib.PerfectGraph
