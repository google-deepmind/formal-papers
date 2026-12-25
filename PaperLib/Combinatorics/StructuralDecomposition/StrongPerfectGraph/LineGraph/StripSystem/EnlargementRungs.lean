/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# Rungs survive an enlargement

A strip system `(S, N)` enlarges `(S₀, N₀)` if its vertex set is larger, it agrees with `S₀` on the
old vertices, and each `N u` contains `N₀ u`. This file shows that if `J` is 3-connected, then a
choice of rungs of the small system is a choice of rungs of the large system. So it forms the same
line graph in both systems.

The point is that a vertex `x` of `S₀ u v` cannot lie in the new part of `N u`. Take another edge
`uw` of `J` and a vertex `z` of `S₀ u w` in `N₀ u`. If `x` lies in `N u`, then `x` and `z` are
adjacent by the axioms of the large system. The axioms of the small system then give `x ∈ N₀ u`.

## Main results

* `formsLineGraph_of_enlarges`: a choice of rungs forms the same line graph after enlargement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S₀ S : U → U → Set V} {N₀ N : U → Set V}

/-- If `J` is 3-connected, then a vertex of a strip `S₀ u v` of the small system that lies in `N u`
also lies in `N₀ u`. -/
private theorem mem_N_of_enlarges [Finite U] (hJ : J.IsVertexConnected 3)
    (h₀ : IsJStripSystem G J S₀ N₀) (h : IsJStripSystem G J S N) (hE : Enlarges J S₀ N₀ S N)
    {u v : U} {x : V} (huv : J.Adj u v) (hx : x ∈ S₀ u v) (hxN : x ∈ N u) : x ∈ N₀ u := by
  have hS : ∀ {w y}, J.Adj u w → y ∈ S₀ u w → y ∈ S u w := fun huw hy =>
    ((hE.strip_inter u _ huw).superset hy).1
  obtain ⟨w, huw, hwv, -⟩ := hJ.exists_adj_ne_ne u v v
  obtain ⟨z, hzN, hzS⟩ := h₀.stripSystemNuv_nonempty huw
  exact (h₀.mem_N_of_adj huv huw hwv.symm hx hzS (h.stripSystemNuv_complete huv huw hwv.symm
    ⟨hxN, hS huv hx⟩ ⟨hE.N_subset u hzN, hS huw hzS⟩)).1

/-- If `(S, N)` enlarges `(S₀, N₀)` and `J` is 3-connected, then a choice of rungs of `(S₀, N₀)`
that forms a line graph forms the same line graph for `(S, N)`. -/
theorem formsLineGraph_of_enlarges [Finite U] {W : Type*} {H : SimpleGraph W}
    {R : U → U → List V} (hJ : J.IsVertexConnected 3)
    (h₀ : IsJStripSystem G J S₀ N₀) (h : IsJStripSystem G J S N)
    (hE : Enlarges J S₀ N₀ S N) (hF : FormsLineGraph G J S₀ N₀ R H) :
    FormsLineGraph G J S N R H := by
  refine ⟨fun u v huv => ?_, hF.isAppearance⟩
  obtain ⟨-, hsub, s, t, hp, hs, ht⟩ := hF.isUVRung u v huv
  exact ⟨huv, fun x hx => ((hE.strip_inter u v huv).superset (hsub x hx)).1, s, t, hp,
    fun x hx => ⟨fun hN => (hs x hx).mp (mem_N_of_enlarges hJ h₀ h hE huv (hsub x hx) hN),
      fun hN => hE.N_subset u ((hs x hx).mpr hN)⟩,
    fun x hx => ⟨fun hN => (ht x hx).mp (mem_N_of_enlarges hJ h₀ h hE huv.symm
      ((h₀.symm u v huv).subset (hsub x hx)) hN), fun hN => hE.N_subset v ((ht x hx).mpr hN)⟩⟩

end PaperLib.PerfectGraph
