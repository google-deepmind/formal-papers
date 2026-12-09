/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.DoubleDiamond
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.LongOddPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S14.Thm_14_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.RecalcitrantInF5

/-!
# Section 14 — The double diamond

The three numbered statements 14.1–14.3 of Chudnovsky–Robertson–Seymour–Thomas, *The Strong
Perfect Graph Theorem* (published/Annals version, printed pages 87–91).

Every defined term used here is imported and never restated:

* *double diamond*, *cube*, *maximal cube*, *the graph formed by a cube*, *minor* and *major*
  (with respect to a maximal cube) come from `PaperLib.PerfectGraph.Types.DoubleDiamond`;
* *attachment* from `PaperLib.PerfectGraph.Types.Appearances`;
* the classes `F₅`, `F₆` from `PaperLib.PerfectGraph.Types.Classes`;
* *recalcitrant* from `PaperLib.PerfectGraph.Types.LongOddPrism` (it is defined in §13);
* *proper 2-join* and *balanced skew partition* from `PaperLib.PerfectGraph.Types.Decompositions`;
* *connected*, *complete to*, *anticomplete to* from `PaperLib.PerfectGraph.Types.Core`.

Encoding conventions:

* a cube is the quadruple of vertex sets `(A, B, C, D)`, and the vertex set `V(K)` of the
  graph `K = G|(A ∪ B ∪ C ∪ D)` that it forms is `A ∪ B ∪ C ∪ D`;
* *"the set of neighbours of `v` in `V(K)`"* is `G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)`, and
  *"the set of attachments of `F` in `V(K)`"* is `attachments G F (A ∪ B ∪ C ∪ D)`;
* *"`X` includes `S`"* is `S ⊆ X`;
* quantification over all finite graphs is `∀ (n : ℕ) (H : SimpleGraph (Fin n))`.

Published-vs-draft note: **14.3** is the published form, *"either one of `G, Ḡ` admits a
**proper** 2-join"* (the arXiv draft says *"a 2-join"*).

The closing sentence of 14.3, *"In particular, every recalcitrant graph belongs to `F₆`"*, has
no free `G` and is asserted by the paper outright, so it is a **separate, hypothesis-free**
  theorem `thm_14_3_recalcitrant` rather than a conjunct sitting under 14.3's hypotheses.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S14

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.DoubleDiamond PaperLib.PerfectGraph.Types.DoubleDiamond.SPGT
open PaperLib.PerfectGraph.Types.LongOddPrism PaperLib.PerfectGraph.Types.LongOddPrism.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **14.3**, final sentence (printed p. 91) — the closing corollary of 14.3, stated on its own
because the paper asserts it of *every* recalcitrant graph, under no hypothesis.

PAPER: *"In particular, every recalcitrant graph belongs to `F₆`."*

`G` here is an arbitrary finite graph (it is unrelated to the `G ∈ F₅` of `thm_14_3`);
*recalcitrant* is the four-bullet notion of §13. -/
theorem thm_14_3_recalcitrant [Finite V] (G : SimpleGraph V)
    (hG : SPGT.Recalcitrant G) : SPGT.InF6 G := by
  classical
  have := Fintype.ofFinite V
  -- Printed p. 86: *"Certainly every recalcitrant graph belongs to `F₅`, by 10.6 and 9.7."*
  have hF5 : SPGT.InF5 G :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.RecalcitrantInF5.recalcitrant_inF5 G hG
  refine ⟨hF5, ?_⟩
  -- The remaining conjunct of `F₆`: `G` contains no double diamond.
  intro hdd
  -- 14.3 itself, applied to `G ∈ F₅`.
  rcases thm_14_3 G hF5 hdd with (h | h) | h
  · exact hG.2.2.1.1 h            -- `G` admits no proper 2-join
  · exact hG.2.2.1.2 h            -- nor does `Ḡ`
  · exact hG.2.2.2.2 h            -- `G` admits no balanced skew partition


end SPGT

end PaperLib.PerfectGraph.Statements.S14
