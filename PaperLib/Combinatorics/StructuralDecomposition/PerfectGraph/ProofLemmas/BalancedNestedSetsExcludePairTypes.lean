/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.SkewTools

@[expose] public section


namespace PaperLib.PerfectGraph.Types.BalancedNestedSetsExcludePairTypes

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.SkewTools.SPGT

theorem balancedNestedSetsExcludePairTypes
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B L Y A₁ B₁ : Set V)
    (hbalanced : Balanced G L Y) (hA₁ : A₁ ⊆ L) (hB₁ : B₁ ⊆ Y) :
    ¬ IsPathPair G A B A₁ B₁ ∧ ¬ IsAntipathPair G A B A₁ B₁ := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro hpair
    rcases hpair.2.2.2 with ⟨p, u, v, hu, hv, huv, hp, hint, hodd⟩
    exact hbalanced.1 u v p (hB₁ hu) (hB₁ hv) huv hp
      (fun x hx => hA₁ (hint x hx)) hodd
  · intro hpair
    rcases hpair.2.2.2 with ⟨p, u, v, hu, hv, huv, hp, hint, hodd⟩
    exact hbalanced.2 u v p (hA₁ hu) (hA₁ hv) huv hp
      (fun x hx => hB₁ (hint x hx)) hodd

end PaperLib.PerfectGraph.Types.BalancedNestedSetsExcludePairTypes
