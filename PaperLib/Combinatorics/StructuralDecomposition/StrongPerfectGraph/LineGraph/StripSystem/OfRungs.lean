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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Strip systems in which every strip is one rung

In a `J`-strip system every strip `S u v` is a union of rungs. The simplest case is a single rung `R
u v` for every edge `uv` of `J`. Then there is less to check. The rungs of two different edges must
be disjoint, and a vertex of one rung must see a vertex of the other exactly when some set `N c`
contains both. The parity condition on the rungs of a cycle holds if the vertices of `J` have two
colours such that `R u v` has odd length exactly when `u` and `v` have the same colour, since every
vertex of a cycle is an end of two edges of the cycle.

## Main results

* `isJStripSystem_of_rungs`: a strip system from one path for each edge of `J`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- For each edge `uv` of `J` let `R u v` be a path with exactly one vertex in `N u`, its first
vertex, and exactly one vertex in `N v`, its last vertex. In other words, `R u v` is a rung of its
own vertex set. Let `R u v` and `R v u` have the same vertices, let the paths of different edges be
disjoint, and let every vertex of `N u` lie on the path of an edge at `u`. Suppose that vertices on
the paths of two different edges are adjacent exactly when some `N c` contains both. Finally suppose
that the vertices of `J` have two colours such that `R u v` has odd length exactly when `u` and `v`
have the same colour. Then the vertex sets of the paths, with the sets `N u`, form a `J`-strip
system. -/
theorem isJStripSystem_of_rungs {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {R : U → U → List V} {N : U → Set V}
    (hR : ∀ u v, J.Adj u v → IsUVRung G J (fun u v => {x | x ∈ R u v}) N u v (R u v))
    (hsymm : ∀ u v, J.Adj u v → ∀ x ∈ R u v, x ∈ R v u)
    (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → ∀ z ∈ R u v, z ∈ R w x → s(u, v) = s(w, x))
    (hN : ∀ u, ∀ x ∈ N u, ∃ v, J.Adj u v ∧ x ∈ R u v)
    (hadj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ a ∈ R u v, ∀ b ∈ R w x,
      (G.Adj a b ↔ ∃ c, a ∈ N c ∧ b ∈ N c))
    (γ : U → Bool) (hγ : ∀ u v, J.Adj u v → (Odd (pathLength (R u v)) ↔ γ u = γ v)) :
    IsJStripSystem G J (fun u v => {x | x ∈ R u v}) N := by
  refine isJStripSystem_of_adj_iff
    (fun u v huv => Set.ext fun x => ⟨hsymm u v huv x, hsymm v u huv.symm x⟩) hdisj hN
    (fun u v huv x hx => ⟨R u v, hR u v huv, hx⟩) hadj ⟨R, hR, fun c _ _ hc => ?_⟩
  exact sum_modEq_length_of_odd_iff (ℓ := fun u v => pathLength (R u v)) γ
    fun p hp => hγ p.1 p.2 (hc p hp)

end PaperLib.PerfectGraph
