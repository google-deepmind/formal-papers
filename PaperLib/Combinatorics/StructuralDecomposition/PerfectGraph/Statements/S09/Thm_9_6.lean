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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Knots
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm96Assembly
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.DegenerateK4AppearanceYieldsStriation
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MaximalStriationForcesThm96Conclusion

/-  **9.6** — the proof.

    The proof uses the paper's own parenthetical on printed p. 2, *"(Note that if `G` is a
    double split graph then so is `Ḡ`.)"*, which cites nothing.  It lives in the statement-free
    module `PaperLib.PerfectGraph.ProofLemmas.DoubleSplitSelfComplementary`, not in
    `PaperLib.PerfectGraph.ProofLemmas.RecalcitrantInF5` (which re-exports it).  The reason
    is the import order: `RecalcitrantInF5` imports
    `PaperLib.PerfectGraph.Statements.S09.Thm_9_7`, which imports this module, so this
    module cannot import `RecalcitrantInF5`.  Nothing in the mathematics is circular: the
    paper's 9.7 cites 9.6, never the reverse. -/

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S09

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Overshadowed PaperLib.PerfectGraph.Types.Overshadowed.SPGT
open PaperLib.PerfectGraph.Types.Knots PaperLib.PerfectGraph.Types.Knots.SPGT
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.BasicClasses.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
theorem thm_9_6 [Finite V] (G : SimpleGraph V) (hG : Berge G)
    (hdegG : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hdegGc : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K →
        DegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (hnoL33 : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    IsDoubleSplitGraph G ∨
    AdmitsBalancedSkewPartition G ∨
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
    (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧ ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have := Fintype.ofFinite V
  exact ProofLemmas.Thm96Assembly.thm_9_6_of_steps G hG hdegG hdegGc hnoL33
    (fun Gx =>
      open ProofLemmas.DegenerateK4AppearanceYieldsStriation in
      degenerateK4AppearanceYieldsStriation Gx)
    (fun Gx =>
      open ProofLemmas.BipartiteK4AppearanceHasAtLeastEightVertices in
      bipartiteK4AppearanceHasAtLeastEightVertices Gx)
    (fun Gx =>
      open ProofLemmas.MaximalStriationForcesThm96Conclusion in
      maximalStriationForcesThm96Conclusion Gx)


end SPGT

end PaperLib.PerfectGraph.Statements.S09
