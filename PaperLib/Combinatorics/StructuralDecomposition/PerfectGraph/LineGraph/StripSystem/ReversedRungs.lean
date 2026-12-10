/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungSymmetry
import Mathlib.Tactic.TypeStar

/-!
# A choice of rungs that forms a line graph is symmetric

This file restates, under a second name, that a choice of rungs which forms a line graph is
symmetric: for every edge `uv` of `J`, the rung `R v u` is the reverse of `R u v`. The proof is in
the file on rung symmetry. The plain equation `R v u = R u v` would be false for every rung of
positive length, because a `uv`-rung starts in `N u` and a `vu`-rung starts in `N v`.

## Main results

* `formsLineGraph_symm`: the rung for `vu` is the reverse of the rung for `uv`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected. If a choice of rungs `R` forms `L(H)`,
then `R v u` is the reverse of `R u v` for every edge `uv` of `J`. -/
theorem formsLineGraph_symm [Finite V] {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H) :
    ∀ u v : U, J.Adj u v → R v u = (R u v).reverse :=
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  open scoped Classical in
  rung_reverse_of_formsLineGraph
    G J hJ S N hSN H R hForms

end PaperLib.PerfectGraph
