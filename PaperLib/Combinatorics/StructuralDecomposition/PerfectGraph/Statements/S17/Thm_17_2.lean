/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.TriangleCatching
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm172Core

/-  One numbered statement of the paper per module.  The module docstring below describes the
    whole of Section 17. -/

/-!
# Section 17 — Another extension of the Roussel–Rubio lemma

The five numbered statements 17.1 … 17.5 of Chudnovsky–Robertson–Seymour–Thomas,
*The Strong Perfect Graph Theorem* (published/Annals version, printed pages
102–109).

Every defined term used here already lives in an imported module; nothing is
restated:

* `PaperLib.PerfectGraph.Types.Core` — `IsPathList`, `IsPathFrom`, `IsAntipathFrom`,
  `pathLength`, `SPGT.interior`, `VertexComplete`, `VertexAnticomplete`,
  `EdgeComplete`, `ConnectedSet`, `AnticonnectedSet`;
* `PaperLib.PerfectGraph.Types.RousselRubio` — `IsTriangle` (§2's *triangle*);
* `PaperLib.PerfectGraph.Types.TriangleCatching` — `IsReflectionOfTriangle` (§17's
  *reflection*), `Catches` (§17's *catch*);
* `PaperLib.PerfectGraph.Types.Classes` — `InF7` (the class `F₇` of §1).

Encoding conventions:

* a *path* of the paper is the list `p : List V` of its vertices in order,
  together with `IsPathList G p`; its length is `pathLength p`, its interior `P*`
  is `SPGT.interior p` (always written qualified — a bare `interior` is Mathlib's
  topological one), and `V(P)` is `{w : V | w ∈ p}`;
* "`X ⊆ V(G) \ V(P)`" is `∀ w ∈ p, w ∉ X`;
* an "`X`-complete vertex" is `VertexComplete G v X` and an "`X`-complete edge" is
  `EdgeComplete G X u v`;
* **the number of `X`-complete edges of `P`.**  Paths of the paper are *induced*
  subgraphs, so the edges of `P` are exactly the adjacent pairs of vertices of
  `P`, and their number is
  `{e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}.ncard` —
  a set of *unordered* pairs, so each edge is counted exactly once (this is the
  convention already used in `PaperLib.PerfectGraph.Statements.S02`);
* the paper's `pₙ₋₁` is written `pn1` (the subscript minus `₋` is not a Lean
  identifier character), pinned down by `p.dropLast.getLast? = some pn1`.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S17

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
open PaperLib.PerfectGraph.Types.TriangleCatching PaperLib.PerfectGraph.Types.TriangleCatching.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
/-- **17.2** (printed p. 104).

PAPER: *"Let `G ∈ F₇`, and let `F,Y ⊆ V(G)` be disjoint, such that `F` is
connected and `Y` is anticonnected.  Let `a₀,b₀ ∈ V(G) \ (F ∪ Y)` and `a,b ∈ F`
such that `a`-`a₀`-`b₀`-`b` is a 3-edge path in `G`.  Suppose that:*

* *`a₀,b₀` are both `Y`-complete, and `a,b` are not `Y`-complete,*
* *the only neighbours of `a₀,b₀` in `F` are `a` and `b` respectively,*
* *`F \ {a}` and `F \ {b}` are both connected.*

*Then either:*

*1. there is a vertex in `Y` with no neighbour in `F`, or*

*2. there are two nonadjacent vertices `y₁,y₂ ∈ Y`, such that `a` is the only
neighbour of `y₁` in `F`, and `b` is the only neighbour of `y₂` in `F`."*

Encoding notes.

* *"`a`-`a₀`-`b₀`-`b` is a 3-edge path in `G`"* is `IsPathList G [a, a₀, b₀, b]`:
  paths of the paper are induced, and a four-vertex list has length `3`.
* *"the only neighbours of `a₀` in `F` are `a`"* is the set equality
  `{f ∈ F | G.Adj a₀ f} = {a}`, and likewise for `b₀`, `y₁`, `y₂`.
* *"there is a vertex in `Y` with no neighbour in `F`"* is
  `∃ y ∈ Y, VertexAnticomplete G y F`.
* *"two nonadjacent vertices `y₁,y₂ ∈ Y`"* is `∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂`;
  their distinctness is not stated separately by the paper (and follows, since
  `a ≠ b`). -/
theorem thm_17_2 [Finite V] (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a}) (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) (hFb : ConnectedSet G (F \ {b})) :
    (∃ y ∈ Y, VertexAnticomplete G y F) ∨
    (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
      {f ∈ F | G.Adj y₁ f} = {a} ∧ {f ∈ F | G.Adj y₂ f} = {b}) := by
  classical
  have := Fintype.ofFinite V
  exact PaperLib.PerfectGraph.ProofLemmas.Thm172Core.main G hG F Y hFY hF hY a₀ b₀ a b
    ha₀ hb₀ ha hb hpath ha₀Y hb₀Y haY hbY ha₀F hb₀F hFa hFb


end SPGT

end PaperLib.PerfectGraph.Statements.S17
