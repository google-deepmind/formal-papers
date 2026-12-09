/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.FormsLineGraphForcesRungSymmetry

/-!
# Alias: a family of rungs that forms a line graph is edge-indexed

This module is a **thin re-export** of
`FormsLineGraphForcesRungSymmetry.formsLineGraph_forces_rung_symmetry`,
kept because `StrongPerfectGraphTheorem/Statements/S08/Thm_8_4.lean` cites it under this name.  All
the
mathematics, the passage of the paper it transcribes, the reason the on-the-nose form
`R u v = R v u` is **false**, the three lemmas `rung_end_unique`, `rung_ends_swap`,
`strip_inter_eq_union`, and the proof itself are documented in
`FormsLineGraphForcesRungSymmetry.lean`.  Do not duplicate content here.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm84FormsLineGraphSymmetric

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.StripSystems PaperLib.PerfectGraph.Types.StripSystems.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- **A choice of rungs that forms a line graph is edge-indexed**: reversing the orientation of an
edge of `J` reverses the chosen rung.  Alias for
`FormsLineGraphForcesRungSymmetry.formsLineGraph_forces_rung_symmetry`. -/
theorem formsLineGraph_symm [Finite V] {U W : Type*} [Fintype U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H) :
    ∀ u v : U, J.Adj u v → R v u = (R u v).reverse :=
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  open scoped Classical in
  FormsLineGraphForcesRungSymmetry.formsLineGraph_forces_rung_symmetry
    G J hJ S N hSN H R hForms

end PaperLib.PerfectGraph.ProofLemmas.Thm84FormsLineGraphSymmetric
