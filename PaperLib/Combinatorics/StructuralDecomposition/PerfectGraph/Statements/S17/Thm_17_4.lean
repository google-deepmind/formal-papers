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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm174Main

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
/-- **17.4** (printed p. 105).

PAPER: *"Let `G ∈ F₇` and let `P` be a path in `G` with length `> 1`, with
vertices `p₁,…,pₙ` in order.  Let `X,Y ⊆ V(G) \ V(P)` be anticonnected sets, such
that `X ∪ Y` is anticonnected, `p₁` is `X`-complete, and `pₙ` is the unique
`Y`-complete vertex in `P`.  (Note that `X,Y` need not be disjoint.)  Let
`z ∈ V(G) \ (X ∪ Y ∪ V(P))`, complete to `X ∪ Y` and with no neighbours in `P`.
Assume that `pₙ` is not `X`-complete.  Let `pₙ`-`x₁`-`⋯`-`x_k`-`y` be an antipath
with interior in `X` from `pₙ` to some `y ∈ Y`.  Then `pₙ₋₁` is nonadjacent to
`x₁`."*

(Introduced by: *"The next result is just a technical lemma for use in proving the
main result of this section, which is 17.5."*)

Encoding notes.

* The antipath is the list `q` with `IsAntipathFrom G q pₙ y` and interior in `X`.
  The paper names its vertices `pₙ, x₁, …, x_k, y`, so `x₁` is the vertex right
  after `pₙ`, i.e. the *first interior vertex*:
  `(SPGT.interior q).head? = some x₁`.  This also records that the list of
  `x`'s is non-empty (`k ≥ 1`), which the paper's notation presupposes — without
  it the "antipath" could be the single edge `pₙ`-`y`, in which case there is no
  `x₁` at all.
* `pₙ₋₁` is written `pn1`, pinned by `p.dropLast.getLast? = some pn1`. -/
theorem thm_17_4 [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (p : List V) (p₁ pn1 pₙ : V) (hp : IsPathList G p) (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hlast1 : p.dropLast.getLast? = some pn1)
    (X Y : Set V) (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hXYa : AnticonnectedSet G (X ∪ Y))
    (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p})
    (hpₙX : ¬ VertexComplete G pₙ X)
    (y x₁ : V) (hy : y ∈ Y) (q : List V) (hq : IsAntipathFrom G q pₙ y)
    (hqint : ∀ w ∈ SPGT.interior q, w ∈ X)
    (hx₁ : (SPGT.interior q).head? = some x₁) :
    ¬ G.Adj pn1 x₁ := by
  classical
  have := Fintype.ofFinite V
  exact PaperLib.PerfectGraph.ProofLemmas.Thm174Main.main G hG p p₁ pn1 pₙ hp hlen hhead hlast
    hlast1 X Y hXP hYP hXa hYa hXYa hp₁X hYuniq z hz hzP hzXY hznb hpₙX
    y x₁ hy q hq hqint hx₁


end SPGT

end PaperLib.PerfectGraph.Statements.S17
