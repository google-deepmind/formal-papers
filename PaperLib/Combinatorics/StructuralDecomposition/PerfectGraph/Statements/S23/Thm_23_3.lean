/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.SkewTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.LongOddPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm233Descent

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S23

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.BasicClasses.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.SkewTools PaperLib.PerfectGraph.Types.SkewTools.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.LongOddPrism PaperLib.PerfectGraph.Types.LongOddPrism.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem thm_23_3 [Finite V] (G : SimpleGraph V) (hG : InF9 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (s : ℕ) (hws : IsWheelSystem G z A₀ x s) :
    ¬ ∃ y : V,
        y ∉ insert z (wheelSystemX x s) ∧
        VertexComplete G y (insert z (wheelSystemX x s)) ∧
        (∃ a ∈ wheelSystemA G z A₀ x s, G.Adj y a) := by
  classical
  have := Fintype.ofFinite V
  -- *"choose them with `s` minimum (it is important here that we minimize over all
  -- choices of the frame, not just of the wheel system)"* — run as strong induction
  -- on the height, with the frame, the base set and the sequence all quantified.
  have main : ∀ n : ℕ, ∀ (z' : V) (A' : Set V) (x' : ℕ → V),
      IsFrame G z' A' → IsWheelSystem G z' A' x' n →
      ¬ ∃ y : V,
          y ∉ insert z' (wheelSystemX x' n) ∧
          VertexComplete G y (insert z' (wheelSystemX x' n)) ∧
          (∃ a ∈ wheelSystemA G z' A' x' n, G.Adj y a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z' A' x' hf hw
      rintro ⟨y, hy₁, hy₂, hy₃⟩
      obtain ⟨r, -, hrn, hfr, hwr, hz₁, hz₂, hz₃⟩ :=
        PaperLib.PerfectGraph.ProofLemmas.Thm233Descent.descent G hG hbsp z' A' hf x' n hw y hy₁ hy₂
            hy₃
      exact ih r hrn y A' x' hfr hwr ⟨z', hz₁, hz₂, hz₃⟩
  exact main s z A₀ x hframe hws


end SPGT

end PaperLib.PerfectGraph.Statements.S23
