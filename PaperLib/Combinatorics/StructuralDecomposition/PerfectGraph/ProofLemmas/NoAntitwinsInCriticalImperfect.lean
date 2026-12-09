/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AntitwinExtremalClique
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AntitwinDualExtremalStableSet
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AntitwinExtremalsForceProperInducedC5

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

open PaperLib.PerfectGraph.Types.Core

/-- A finite graph that is nonperfect while all of its proper induced
subgraphs are perfect has no distinct antitwin pair. -/
theorem NoAntitwinsInCriticalImperfect
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ SPGT.IsPerfect K)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → SPGT.IsPerfect (K.induce X)) :
    ¬ ∃ u v : W, u ≠ v ∧
      ∀ z : W, z ≠ u → z ≠ v → Xor (K.Adj z u) (K.Adj z v) := by
  classical
  have := Fintype.ofFinite W
  rintro ⟨u, v, huv, hanti⟩
  obtain ⟨D, hDsub, hDnonempty, hDclique, hDmax⟩ :=
    AntitwinExtremalClique K hKnonperfect hKproper u v huv hanti
  obtain ⟨R, hRsub, hRnonempty, hRstable, hRmax⟩ :=
    AntitwinDualExtremalStableSet K hKnonperfect hKproper u v huv hanti
  obtain ⟨S, hSproper, hSnonperfect⟩ :=
    AntitwinExtremalsForceProperInducedC5 K u v huv hanti D R
      hDsub hDnonempty hDclique hDmax hRsub hRnonempty hRstable hRmax
  exact hSnonperfect (hKproper S hSproper)

end PaperLib.PerfectGraph.ProofLemmas
