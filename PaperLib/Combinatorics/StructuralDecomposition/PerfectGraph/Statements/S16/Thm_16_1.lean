/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.LongOddPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OddWheelClaimOne
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OddWheelTrichotomy

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S16

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.LongOddPrism PaperLib.PerfectGraph.Types.LongOddPrism.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **16.1** (printed p. 96) -/
theorem thm_16_1 [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (Y : Set V) (hwheel : IsWheel G C Y)
    (v : V) (hvC : v ∉ C) (hvY : v ∉ Y) (hv : ¬ VertexComplete G v Y)
    (a b : V) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hab : OppositeWheelParity G C Y a b) :
    (∀ P : List V, IsPathList G P →
        (∃ k : ℕ, P <+: C.rotate k ∨ P.reverse <+: C.rotate k) →
        (IsPathFrom G P a b ∨ IsPathFrom G P b a) →
        ∃ x ∈ P, ∃ y ∈ P, EdgeComplete G (Y ∪ {v}) x y) ∧
    ((∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ {u : V | u ∈ C ∧ G.Adj v u} = {a₁, a₂} ∧
          G.Adj a₁ a₂ ∧ VertexComplete G a₁ Y ∧ VertexComplete G a₂ Y) ∨
      (∃ p₁ p₂ p₃ : V, IsPathList G [p₁, p₂, p₃] ∧
          (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) ∧
          VertexComplete G p₁ (Y ∪ {v}) ∧ VertexComplete G p₂ (Y ∪ {v}) ∧
          VertexComplete G p₃ (Y ∪ {v}) ∧
          ∀ u ∈ C, G.Adj v u → u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → SameWheelParity G C Y u p₁) ∨
      IsWheel G C (Y ∪ {v})) := by
  classical
  have := Fintype.ofFinite V
  -- The whole of 16.1 follows from claim (1) of its printed proof:
  -- `OddWheelTrichotomy.thm_16_1_of_claim1` is *"From (1) the first assertion of the theorem
  -- follows.  Now we prove the second assertion. …"* (printed p. 97), and
  -- `OddWheelClaimOne.claim_one` is claim (1) itself.
  exact PaperLib.PerfectGraph.ProofLemmas.OddWheelTrichotomy.thm_16_1_of_claim1 hG.1.1.1 hwheel hvC
      hvY hv
    (PaperLib.PerfectGraph.ProofLemmas.OddWheelClaimOne.claim_one hG hwheel hvC hvY hv) hva hvb hab


end SPGT

end PaperLib.PerfectGraph.Statements.S16
