/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEndsPath.HoleCases
import Mathlib.Tactic.TypeStar

/-!
# Paths of a hole between complete vertices are even

Let `G` be in `F₆`, let `C` be a hole, and let `X` be an anticonnected set off `C`. This file shows
that a path `P` of length more than one along `C`, whose ends are `X`-complete and whose internal
vertices are not, has even length. Since `G` is Berge, `C` has length four or at least six, and the
two cases are handled by the other results in this folder.

## Main results

* `even_pathLength_of_complete_ends_on_hole`: the path has even length

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₆`, let `C` be a hole, and let `X` be anticonnected and disjoint from `C`. If a
path `P` along `C` from `u` to `v` has length more than one, `u` and `v` are `X`-complete, and no
internal vertex of `P` is `X`-complete, then `P` has even length. This is statement 15.5 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem even_pathLength_of_complete_ends_on_hole [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (hC : IsHoleList G C)
    (X : Set V) (hXC : ∀ x ∈ X, x ∉ C) (hXanti : AnticonnectedSet G X)
    (P : List V) (u v : V) (hP : IsPathFrom G P u v)
    (hPC : ∃ k : ℕ, P <+: C.rotate k ∨ P.reverse <+: C.rotate k)
    (hPlen : 1 < pathLength P)
    (hu : VertexComplete G u X) (hv : VertexComplete G v X)
    (hint : ∀ w ∈ interior P, ¬ VertexComplete G w X) :
    Even (pathLength P) := by
  classical
  have := Fintype.ofFinite V
  -- `G` is Berge, so `holeLength C` is even and at least `4`, hence `4` or at least `6`.
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have heven : Even (holeLength C) := hBerge.even_of_isHoleList hC
  have hge4 : 4 ≤ holeLength C := hC.1
  rcases Nat.lt_or_ge (holeLength C) 6 with hlt | hge
  · have h4 : holeLength C = 4 := by
      obtain ⟨m, hm⟩ := heven
      omega
    exact even_of_holeLength_four G C hC h4 P hP.1 hPC hPlen
  · exact even_of_holeLength_ge_six G hG C hC hge X hXC hXanti P u v hP hPC hPlen hu hv hint

end PaperLib.PerfectGraph
