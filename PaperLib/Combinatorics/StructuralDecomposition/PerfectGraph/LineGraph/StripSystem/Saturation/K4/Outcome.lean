/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.Reduction
import Mathlib.Tactic.TypeStar

/-!
# Two adjacent choices of rungs when `J` is `K₄`

This file states the case `J = K₄` in the proof of the saturation theorem for strip systems. Let
`(S, N)` be a nondegenerate `J`-strip system in a Berge graph, where `J` is isomorphic to `K₄`, and
let `X` be the set of neighbours of a vertex `y` outside it. Let `R` and `R'` be choices of rungs
that differ only on the edge `ab`, where `X` saturates the line graph of `R` but not that of `R'`.
Then some `J`-enlargement has a nondegenerate appearance, or some appearance of `K₄` is
overshadowed. The proof is in the file on the reduction. There, the theorem on edge sets with no
even track is applied to the line graph of `R'`, and its last outcome gives a branch of odd length.
A long branch gives an overshadowed appearance directly. A branch with one edge leads, through odd
holes and links onto triangles, to rungs of length zero, and then to a degenerate line graph.

## Main results

* `enlargement_or_overshadowed_of_k4_adjacent_choices`: the outcome when `J` is `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is isomorphic to `K₄` and the
system is nondegenerate, and let `X` be the set of neighbours of a vertex `y` outside the system.
Let `R` and `R'` be symmetric choices of rungs forming `L(H)` and `L(H')`, which agree on every edge
of `J` other than `ab`. If `X` saturates `L(H)` and does not saturate `L(H')`, then some
`J`-enlargement has a nondegenerate appearance in `G`, or some appearance of `J` in `G` is
overshadowed. -/
theorem enlargement_or_overshadowed_of_k4_adjacent_choices [Finite V] {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N)
    (y : V) (hy : y ∉ stripSystemVertices J S)
    (X : Set V) (hX : X = G.neighborSet y)
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (a b : U) (hab : J.Adj a b)
    (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V)
    (φ : H.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}))
    (n' : ℕ) (H' : SimpleGraph (Fin n')) (R' : U → U → List V)
    (φ' : H'.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R' u v}))
    (hForms : FormsLineGraph G J S N R H)
    (hsym : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse)
    (hForms' : FormsLineGraph G J S N R' H')
    (hsym' : ∀ u v : U, J.Adj u v → R' v u = (R' u v).reverse)
    (hSat : SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X})
    (hUnsat : ¬ SaturatesLineGraph H'
      {e : Sym2 (Fin n') | ∃ he : e ∈ H'.edgeSet, (↑(φ' ⟨e, he⟩) : V) ∈ X})
    (hdiff : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v) :
    (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (k : ℕ) (H'' : SimpleGraph (Fin k)) (K'' : Set V),
        IsAppearance G J' H'' K'' ∧ NondegenerateAppearance J' H'') ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧
      ∃ (k : ℕ) (H'' : SimpleGraph (Fin k)) (K'' : Set V)
        (ψ : H''.lineGraph ≃g G.induce K''),
        IsAppearance G J H'' K'' ∧ IsOvershadowedAppearance G H'' K'' ψ) := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  exact saturationOutcome_of_k4_adjacent_choices
    G hG J hJ S N hSN hnd y hy X hX hK4 a b hab n H R φ n' H' R' φ'
    hForms hsym hForms' hsym' hSat hUnsat hdiff

end PaperLib.PerfectGraph
