/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
import Mathlib.Tactic.TypeStar

/-!
# Three properties used in the even case

This file defines the three properties of `X`, `X₁` and `X₂` that the even antipath case of the
major attachment theorem proves first and then uses many times.

## Main definitions

* `ExtraEdgesMeet`: the extra edges of the two antipath ends meet
* `PenultimateIncidence`: the incidence of extra edges at the penultimate vertices
* `CompleteAtTripleJunction`: edges at a triple junction are complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Every edge in `X₁` meets every edge in `X₂`. -/
@[expose] def ExtraEdgesMeet {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin n)) (K :
    Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V) (y₁ y₂ : V) : Prop :=
  ∀ h₁ h₂ : Sym2 (Fin n),
    h₁ ∈ extraEdges G H K φ Y y₁ → h₂ ∈ extraEdges G H K φ Y y₂ → MeetEdges h₁ h₂

/-- For each `W` among `X`, `X ∪ X₁` and `X ∪ X₂`, and each even track `P` of `H` of length at least
four whose end edges are in `W` and whose internal edges are not, every edge in `W` meets a vertex
of `P` adjacent in `P` to an end of `P`. -/
@[expose] def PenultimateIncidence {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin
    n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V) (y₁ y₂ : V) : Prop :=
  ∀ Y' : Set V, (Y' = Y ∨ Y' = Y \ {y₁} ∨ Y' = Y \ {y₂}) →
    ∀ P : List (Fin n), IsTrackList H P → ∀ _hlen : 5 ≤ P.length, Even (trackLength P) →
      s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y' →
      s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))
        ∈ completeEdges G H K φ Y' →
      (∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < P.length,
        s(P[i]'(by omega), P[i + 1]'(by omega)) ∉ completeEdges G H K φ Y') →
      ∀ f ∈ completeEdges G H K φ Y',
        (P[1]'(by omega)) ∈ f ∨ (P[P.length - 2]'(by omega)) ∈ f

/-- If three tracks of `H` share one end `v`, are otherwise disjoint, and each has an edge in `X`,
then at least two of their three edges at `v` are in `X`. -/
@[expose] def CompleteAtTripleJunction {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph
    (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V) : Prop :=
  ∀ (v v₁ v₂ v₃ : Fin n) (P₁ P₂ P₃ : List (Fin n)),
    IsTrackFrom H P₁ v v₁ → IsTrackFrom H P₂ v v₂ → IsTrackFrom H P₃ v v₃ →
    ∀ _h₁ : 2 ≤ P₁.length, ∀ _h₂ : 2 ≤ P₂.length, ∀ _h₃ : 2 ≤ P₃.length,
      (∀ w ∈ P₁, w ∈ P₂ → w = v) → (∀ w ∈ P₁, w ∈ P₃ → w = v) →
      (∀ w ∈ P₂, w ∈ P₃ → w = v) →
      (∃ e ∈ trackEdges P₁, e ∈ completeEdges G H K φ Y) →
      (∃ e ∈ trackEdges P₂, e ∈ completeEdges G H K φ Y) →
      (∃ e ∈ trackEdges P₃, e ∈ completeEdges G H K φ Y) →
      (s(P₁[0]'(by omega), P₁[1]'(by omega)) ∈ completeEdges G H K φ Y ∧
        s(P₂[0]'(by omega), P₂[1]'(by omega)) ∈ completeEdges G H K φ Y) ∨
      (s(P₁[0]'(by omega), P₁[1]'(by omega)) ∈ completeEdges G H K φ Y ∧
        s(P₃[0]'(by omega), P₃[1]'(by omega)) ∈ completeEdges G H K φ Y) ∨
      (s(P₂[0]'(by omega), P₂[1]'(by omega)) ∈ completeEdges G H K φ Y ∧
        s(P₃[0]'(by omega), P₃[1]'(by omega)) ∈ completeEdges G H K φ Y)

end PaperLib.PerfectGraph
