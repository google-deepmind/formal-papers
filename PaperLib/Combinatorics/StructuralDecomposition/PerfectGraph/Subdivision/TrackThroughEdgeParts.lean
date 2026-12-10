/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.EdgePartitionEnds
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.PartitionedEndTracks
import Mathlib.Tactic.TypeStar

/-!
# Tracks through prescribed edge parts

Let `c₁, c₂` be nonadjacent vertices whose deletion leaves `H` connected, and split the edges at
each `cᵢ` into two parts `Aᵢ` and `Bᵢ`. Under connectivity conditions, there is a track whose first
edge is in `A₁`, whose second edge is in `B₁`, and whose last edge is in `A₂` at `c₂`, possibly
after exchanging the two sides.

## Main results

* `exists_track_through_edge_parts`: a track through the prescribed parts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Let `c₁, c₂` be nonadjacent vertices of `H` such that `H` minus both is connected. Split the
edges at each `cᵢ` into `Aᵢ` and `Bᵢ`, with `A₁, A₂` nonempty and one of `B₁, B₂` nonempty. Assume
that deleting the ends of any edge in `A₁ ∪ A₂` leaves `H` connected, and that no vertex meets every
edge of `A₁ ∪ A₂`. Then there is a track with first edge in `A₁`, second edge in `B₁`, last vertex
`c₂` and last edge in `A₂`, or the same with the two sides exchanged. This is statement 5.6 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_track_through_edge_parts {W : Type*} [Finite W] (H : SimpleGraph W) (c₁ c₂ : W)
    (hnadj : ¬ H.Adj c₁ c₂)
    (hconn : ConnectedSet H (({c₁, c₂} : Set W)ᶜ))
    (A₁ B₁ A₂ B₂ : Set (Sym2 W))
    (hpart₁ : A₁ ∪ B₁ = incidentEdges H c₁) (hdisj₁ : Disjoint A₁ B₁)
    (hpart₂ : A₂ ∪ B₂ = incidentEdges H c₂) (hdisj₂ : Disjoint A₂ B₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B₁.Nonempty ∨ B₂.Nonempty)
    (hAconn : ∀ e ∈ A₁ ∪ A₂, ∀ u v : W, e = s(u, v) → ConnectedSet H (({u, v} : Set W)ᶜ))
    (hnocover : ¬ ∃ w : W, ∀ e ∈ A₁ ∪ A₂, w ∈ e) :
    (∃ (q : List W) (_hq : 3 ≤ q.length),
      IsTrackList H q ∧
      s(q[0], q[1]) ∈ A₁ ∧ s(q[1], q[2]) ∈ B₁ ∧
      q.getLast? = some c₂ ∧ s(q[q.length - 2], q[q.length - 1]) ∈ A₂) ∨
    (∃ (q : List W) (_hq : 3 ≤ q.length),
      IsTrackList H q ∧
      s(q[0], q[1]) ∈ A₂ ∧ s(q[1], q[2]) ∈ B₂ ∧
      q.getLast? = some c₁ ∧ s(q[q.length - 2], q[q.length - 1]) ∈ A₁) := by
  classical
  have := Fintype.ofFinite W
  simpa only [PartitionedEndTrack] using
    exists_partitionedEndTrack H c₁ c₂ hnadj hconn A₁ B₁ A₂ B₂
      hpart₁ hdisj₁ hpart₂ hdisj₂ hA₁ hA₂ hB hAconn hnocover

end PaperLib.PerfectGraph
