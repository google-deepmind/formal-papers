/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.IsoTransport

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

open PaperLib.PerfectGraph.Types.Core.SPGT

/-- Every induced subgraph of a finite perfect graph is perfect. -/
theorem PerfectInducedSubgraph
    {W : Type*} [Finite W]
    (K : SimpleGraph W) (Y : Set W)
    (hK : IsPerfect K) :
    IsPerfect (K.induce Y) := by
  have := Fintype.ofFinite W
  classical
  intro X
  let e : (K.induce Y).induce X ≃g K.induce (Subtype.val '' X) :=
    { Equiv.Set.image (Subtype.val : Y → W) X Subtype.val_injective with
      map_rel_iff' := by
        intro a b
        rfl }
  rw [PaperLib.PerfectGraph.ProofLemmas.IsoTransport.chromaticNumber_iso e,
    PaperLib.PerfectGraph.ProofLemmas.IsoTransport.cliqueNum_iso e]
  exact hK (Subtype.val '' X)

end PaperLib.PerfectGraph.ProofLemmas
