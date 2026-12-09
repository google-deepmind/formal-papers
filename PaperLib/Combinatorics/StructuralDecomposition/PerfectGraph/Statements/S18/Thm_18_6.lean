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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Pseudowheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.LongOddPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Assembly

/-  One numbered statement of the paper per module.  The module docstring below describes the
    whole of Section 18. -/

/-!
# Section 18 — Pseudowheels

The seven numbered statements 18.1 … 18.7 of Chudnovsky–Robertson–Seymour–Thomas,
*The Strong Perfect Graph Theorem* (published/Annals version, printed pages
109–116).

Every defined term used here already lives in an imported module; nothing is
restated:

* `PaperLib.PerfectGraph.Types.Core` — `IsPathList`, `IsPathFrom`, `IsAntipathFrom`,
  `pathLength`, `SPGT.interior`, `VertexComplete`, `EdgeComplete`, `Complete`,
  `ConnectedSet`, `AnticonnectedSet`;
* `PaperLib.PerfectGraph.Types.Tracks` — `IsTrackList` (§5's *track*: a **subgraph**, not
  necessarily induced), used in 18.1;
* `PaperLib.PerfectGraph.Types.Appearances` — `attachments` (§5's *attachment*), used in 18.6;
* `PaperLib.PerfectGraph.Types.Pseudowheels` — `IsPseudowheel`, `OptimalPseudowheel`;
* `PaperLib.PerfectGraph.Types.Decompositions` — `AdmitsBalancedSkewPartition`;
* `PaperLib.PerfectGraph.Types.LongOddPrism` — `Recalcitrant` (§13);
* `PaperLib.PerfectGraph.Types.Classes` — `InF7`, `InF8` (the classes `F₇`, `F₈` of §1).

Encoding conventions:

* a *path* of the paper is the list `p : List V` of its vertices in order,
  together with `IsPathList G p`; its length is `pathLength p`, its interior is
  `SPGT.interior p` (always qualified — a bare `interior` is Mathlib's topological
  one), and `V(P)` is `{w : V | w ∈ p}`.  The paper's `n` is `p.length`;
* "`P` is a path of `G \ (X ∪ Y)`" is `IsPathList G p ∧ ∀ w ∈ p, w ∉ X ∪ Y`;
* **a subpath** of a path `P` is a contiguous block of the list, `q <:+: p`
  (`List.IsInfix`), which is automatically a path of `G` when it is non-null,
  since `P` is induced;
* **the number of `X`-complete edges of `P`.**  Paths of the paper are induced, so
  the edges of `P` are exactly the adjacent pairs of vertices of `P`, and their
  number is
  `{e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}.ncard` —
  a set of *unordered* pairs, so each edge is counted exactly once (the
  convention already used in `PaperLib.PerfectGraph.Statements.S02`);
* the paper's `pₙ₋₁`, `pₙ₋₂` are written `pn1`, `pn2` (the subscript minus `₋` is
  not a Lean identifier character), pinned down by `p.dropLast.getLast?` and
  `p.dropLast.dropLast.getLast?`;
* "have the same parity" is `a % 2 = b % 2`.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S18

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.LongOddPrism PaperLib.PerfectGraph.Types.LongOddPrism.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **18.6** (printed p. 114).

PAPER: *"Let `G ∈ F₇`, and let `(X,Y,P)` be an optimal pseudowheel in `G`, where
`P` is `p₁`-`⋯`-`pₙ`.  Let `F ⊆ V(G) \ (X ∪ Y ∪ V(P))` be connected, such that no
vertex in `F` is `Y`-complete.  Then there is a subpath `P'` of `P` such that*

* *`V(P')` contains all the attachments of `F` in `P`,*

* *there is no `Y`-complete vertex in the interior of `P'`, and*

* *if some vertex of `F` is `X`-complete then either `V(P') = {p₁}` or
  `pₙ ∈ V(P')`."*

*"The attachments of `F` in `P`"* is `attachments G F {w | w ∈ P}` — the vertices
of `P` having a neighbour in `F` (§5, printed p. 20).  Otherwise the encoding is
that of 18.5. -/
theorem thm_18_6 [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V) (P : List V)
    (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hF : ∀ f ∈ F, f ∉ X ∪ Y ∧ f ∉ P)
    (hFconn : ConnectedSet G F)
    (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y) :
    ∃ q : List V, IsPathList G q ∧ q <:+: P ∧
      (∀ w ∈ attachments G F {w : V | w ∈ P}, w ∈ q) ∧
      (∀ w ∈ SPGT.interior q, ¬ VertexComplete G w Y) ∧
      ((∃ f ∈ F, VertexComplete G f X) → ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q)) := by
  classical
  have := Fintype.ofFinite V
  -- The printed proof is a minimal-counterexample argument; it is reproduced across the
  -- `Thm186*` modules (see `Thm186Assembly`).
  exact PaperLib.PerfectGraph.ProofLemmas.Thm186Assembly.thm_18_6_full G hG X Y P p₁ pₙ hopt hhead
      hlast
    F hF hFconn hFY


end SPGT

end PaperLib.PerfectGraph.Statements.S18
