/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.IsoTransport
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubdivisionCounting
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AppearanceVertexTypeTransport

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm84GluedTransport

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem glued_transport {U Wt : Type*} [Finite Wt]
    (G : SimpleGraph V) (J : SimpleGraph U) (K : Set V) (Hs : SimpleGraph Wt)
    (hsub : IsSubdivision J Hs) (hbip : Hs.IsBipartite)
    (hiso : Nonempty (Hs.lineGraph ≃g G.induce K)) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision J H ∧ Nonempty (H.lineGraph ≃g G.induce K) := by
  classical
  let : Fintype Wt := Fintype.ofFinite Wt
  obtain ⟨H, ⟨ψ⟩⟩ := PaperLib.PerfectGraph.ProofLemmas.IsoTransport.exists_iso_fin Hs
  obtain ⟨φ⟩ := hiso
  exact ⟨Fintype.card Wt, H,
    PaperLib.PerfectGraph.Thm75Claim2Transport.isBipartiteSubdivision_map ψ ⟨hsub, hbip⟩,
    ⟨(PaperLib.PerfectGraph.Thm75Claim2Transport.lineGraphIso ψ).symm.trans φ⟩⟩

end PaperLib.PerfectGraph.ProofLemmas.Thm84GluedTransport
