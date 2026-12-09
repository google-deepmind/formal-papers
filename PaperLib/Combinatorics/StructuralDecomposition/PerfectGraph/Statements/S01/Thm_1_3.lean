/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Replication
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.LongOddPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S13.Thm_13_5

/-  Proof of statement 1.3 (`PaperLib.PerfectGraph.MainTheorem.SPGT.thm_1_3`).

    The paper's argument, printed p. 86 immediately after 13.5:

      "Clearly any counterexample to 1.3 is recalcitrant, so 13.5 will imply 1.3."

    So: suppose 1.3 fails for `G`.  The failure of the four printed alternatives is
    literally the four bullets of *recalcitrant* (`G` Berge; `G`, `Ḡ` not line graphs of
    bipartite graphs and `G` not a double split graph; neither `G` nor `Ḡ` admits a proper
    2-join; `G` admits neither a proper homogeneous pair nor a balanced skew partition) —
    the middle bullet coming from the failure of the first alternative, `G` basic.  Apply
    13.5: `G` or `Ḡ` is bipartite.  But that is also one of the disjuncts of `IsBasic G`,
    which we assumed to fail.  Contradiction.  -/

@[expose] public section

namespace PaperLib.PerfectGraph.MainTheorem

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Decompositions
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.Replication
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Prisms

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **1.3** (printed p. 4) — the structure theorem for Berge graphs; the whole of
sections 2–24 of the paper is devoted to its proof.

PAPER: *"For every Berge graph `G`, either `G` is basic, or one of `G, Ḡ` admits a proper
2-join, or `G` admits a proper homogeneous pair, or `G` admits a balanced skew
partition."*

The four printed alternatives are kept in the printed order; *"one of `G, Ḡ` admits a
proper 2-join"* is the two-way disjunction `AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ`. -/
theorem thm_1_3 [Finite V] (G : SimpleGraph V) (hG : SPGT.Berge G) :
    SPGT.IsBasic G ∨
      (SPGT.AdmitsProper2Join G ∨ SPGT.AdmitsProper2Join Gᶜ) ∨
      SPGT.AdmitsProperHomogeneousPair G ∨
      SPGT.AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  -- "Clearly any counterexample to 1.3 is recalcitrant": suppose `G` is a counterexample.
  by_contra hcon
  push Not at hcon
  obtain ⟨hbasic, ⟨h2j, h2jc⟩, hhp, hskew⟩ := hcon
  -- The failure of the first alternative unpacks into the six negations of `IsBasic`.
  rw [PaperLib.PerfectGraph.Types.BasicClasses.SPGT.IsBasic] at hbasic
  push Not at hbasic
  obtain ⟨⟨hbip, hlg, hds⟩, ⟨hbipc, hlgc, _hdsc⟩⟩ := hbasic
  -- `G` is therefore recalcitrant, in the sense defined on printed page 86.
  have hrec : PaperLib.PerfectGraph.Types.LongOddPrism.SPGT.Recalcitrant G :=
    ⟨hG, ⟨hlg, hlgc, hds⟩, ⟨h2j, h2jc⟩, ⟨hhp, hskew⟩⟩
  -- 13.5: if `G` is recalcitrant then `G` or `Ḡ` is bipartite.
  rcases PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_5 G hrec with h | h
  · exact hbip h
  · exact hbipc h


end SPGT

end PaperLib.PerfectGraph.MainTheorem
