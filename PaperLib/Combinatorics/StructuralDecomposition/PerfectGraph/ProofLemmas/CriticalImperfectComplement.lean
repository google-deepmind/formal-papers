/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S01.Thm_1_1

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

open PaperLib.PerfectGraph.Types.Core

/-- A finite graph that is nonperfect while all of its proper induced subgraphs
are perfect has the same critical-imperfect property after complementation. -/
theorem CriticalImperfectComplement
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ SPGT.IsPerfect K)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → SPGT.IsPerfect (K.induce X)) :
    ¬ SPGT.IsPerfect (Kᶜ) ∧
      ∀ X : Set W, X ≠ Set.univ → SPGT.IsPerfect ((Kᶜ).induce X) := by
  classical
  have := Fintype.ofFinite W
  constructor
  · intro hKcperfect
    apply hKnonperfect
    simpa using PaperLib.PerfectGraph.MainTheorem.SPGT.thm_1_1 Kᶜ hKcperfect
  · intro X hX
    let : Fintype X := Fintype.ofFinite X
    have hperfect : SPGT.IsPerfect (K.induce X) := hKproper X hX
    have hcompl : SPGT.IsPerfect (K.induce X)ᶜ :=
      PaperLib.PerfectGraph.MainTheorem.SPGT.thm_1_1 (K.induce X) hperfect
    have hinduce : (K.induce X)ᶜ = (Kᶜ).induce X := by
      ext u v
      simp [SimpleGraph.compl_adj, Subtype.ext_iff]
    rw [hinduce] at hcompl
    exact hcompl

end PaperLib.PerfectGraph.ProofLemmas
