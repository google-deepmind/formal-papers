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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.K4AppearanceEightVertices

/-  Proof of the 9.6 leaf `BipartiteK4AppearanceHasAtLeastEightVertices`.

PAPER (9.6, printed p. 55): *"We may assume that there is an appearance of `K₄` in one of
`G, Ḡ`, and consequently `|V(G)| ≥ 8`."*

The counting behind the *"consequently"* — a bipartite subdivision of `K₄` has at least eight
edges, and the vertex set of the appearance is in bijection with that edge set through the
isomorphism `L(H) ≃g G|K` — is already carried out in
`PaperLib.PerfectGraph.ProofLemmas.K4AppearanceEightVertices`; this file is the one-line
consequence. -/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices

open PaperLib.PerfectGraph.Types.Appearances.SPGT

theorem bipartiteK4AppearanceHasAtLeastEightVertices
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (happears : Appears G (⊤ : SimpleGraph (Fin 4))) :
    8 ≤ Nat.card V :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  PaperLib.PerfectGraph.ProofLemmas.K4AppearanceEightVertices.eight_le_card_of_appears G happears

end PaperLib.PerfectGraph.ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices
