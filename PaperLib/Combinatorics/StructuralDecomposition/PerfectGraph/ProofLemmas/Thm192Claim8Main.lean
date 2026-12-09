/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Claim8Path
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Claim8Unique
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Claim8ZComplete
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm192Claim8Endgame

/-!
# Claim (8) of 19.2: the one-sided statement

*"For assume `x₂` is nonadjacent to `y` and adjacent to `x₀` say."*  The four preceding
modules are chained here: the path `f₁-⋯-f_k` (`Thm192Claim8Path`), the two uniqueness
statements (`Thm192Claim8Unique`), *"`z` is `Y`-complete"* (`Thm192Claim8ZComplete`), and
the closing 2.10/13.6 contradiction (`Thm192Claim8Endgame`).

The *"say"* — i.e. the `x₀ ↔ x₁` symmetry — is discharged in `Thm192Claim8` itself, by
`Thm192Symmetry.sw`.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm192Claim8Main

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm192Setup

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- *"`x₂` is nonadjacent to `y` and adjacent to `x₀`"* is impossible. -/
theorem half [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : Hyp192 G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → Hyp192 G z A₀ x Y' → Concl192 G z A₀ x Y') ∧
      PaperLib.PerfectGraph.ProofLemmas.Thm192Setup.IHInduced G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : GoodA G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, GoodA G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ Concl192 G z A₀ x Y)
    (h2y : ¬ G.Adj (x 2) y) (hx20 : G.Adj (x 2) (x 0)) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨R, f₁, fk, hR, hRA, h0f₁, h2f₁, h1fk, hyfk, hfne⟩ :=
    Thm192Claim8Path.path_structure G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      hAmin hx20 h2y
  obtain ⟨hu2, hu1, hnuy⟩ :=
    Thm192Claim8Unique.unique_nbs G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA hAmin
      hcex hx20 h2y R f₁ fk hR hRA h0f₁ h2f₁ h1fk hyfk hfne
  have hzY : VertexComplete G z Y :=
    Thm192Claim8ZComplete.zComplete G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      hAmin hx20 h2y R f₁ fk hR hRA h0f₁ h2f₁ h1fk hyfk hfne hu2 hu1 hnuy
  exact Thm192Claim8Endgame.endgame G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
    hAmin hcex hx20 h2y R f₁ fk hR hRA h0f₁ h2f₁ h1fk hyfk hfne hu2 hu1 hzY

end PaperLib.PerfectGraph.ProofLemmas.Thm192Claim8Main
