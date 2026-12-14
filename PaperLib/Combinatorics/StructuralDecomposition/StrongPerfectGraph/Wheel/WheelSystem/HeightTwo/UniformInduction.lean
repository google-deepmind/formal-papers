/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs

/-!
# Induction on the size of the hub

The proof of the height-two theorem takes a counterexample with `|Y|` minimum. The counterexample is
a whole tuple: a graph, a frame, a wheel system and a hub. Only `|Y|` is minimized, so the proof may
use the theorem in any graph, as long as the hub is smaller. This file states the induction in that
form, for all graphs on types in one universe.

## Main results

* `heightTwoConclusion_of_induction_step`: the induction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

universe u

/-- Strong induction on `|Y|`, uniform over all graphs on types in one universe. Suppose `step`
proves the conclusion of the height-two theorem for a hub `Y` from its hypotheses, the theorem for
smaller hubs in the same graph, and the theorem for smaller hubs in every induced subgraph. Then for
every `n`, the conclusion holds for every hub with at most `n` vertices. -/
theorem heightTwoConclusion_of_induction_step
    (step : ∀ (W : Type u) (_instF : Fintype W) (_instD : DecidableEq W) (G : SimpleGraph W)
      (z : W) (A₀ : Set W) (x : ℕ → W) (Y : Set W), InF7 G → IsFrame G z A₀ →
      IsWheelSystem G z A₀ x 2 → HeightTwoHypothesis G z A₀ x Y →
      ((∀ Y' : Set W, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion G
          z A₀ x Y') ∧
        HeightTwoInduction G Y.ncard) → HeightTwoConclusion G z A₀ x Y) :
    ∀ (n : ℕ) (W : Type u) (_instF : Fintype W) (_instD : DecidableEq W) (G : SimpleGraph W)
      (z : W) (A₀ : Set W) (x : ℕ → W) (Y : Set W), InF7 G → IsFrame G z A₀ →
      IsWheelSystem G z A₀ x 2 → Y.ncard ≤ n → HeightTwoHypothesis G z A₀ x Y →
      HeightTwoConclusion G z A₀ x Y := by
  intro n
  induction n with
  | zero =>
      intro W iF iD G z A₀ x Y hG hfr hws hcard hHyp
      exfalso
      have := iF
      have hpos : 0 < Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr
          (nonempty_of_heightTwoHypothesis hHyp)
      omega
  | succ n ihn =>
      intro W iF iD G z A₀ x Y hG hfr hws hcard hHyp
      have := iF
      refine step W iF iD G z A₀ x Y hG hfr hws hHyp ⟨?_, ?_⟩
      · intro Y' hlt hHyp'
        exact ihn W iF iD G z A₀ x Y' hG hfr hws (by omega) hHyp'
      · intro S z' A' x' Y' hG' hfr' hws' hlt hHyp'
        exact ihn ↥S (Fintype.ofFinite ↥S) (Classical.decEq ↥S) (G.induce S) z' A' x' Y'
          hG' hfr' hws' (by omega) hHyp'

end PaperLib.PerfectGraph
