/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Copyright 2026 The Formal Conjectures Authors (original statement).
Modifications copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar (aliuyar1234), lefttosolve2/open-math-agents, PR 88555,
with contributions by yuka30240 (compactness), dk8827 (waves and concatenation)
and AttaQ (source trimming). See README.md for the pinned sources and license notices.
Changes include generalization to arbitrary universes, modularization and the Lean 4.36 port.
Authors: Chunqing Liu, Chuyu Liu (adaptation)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
import PaperLib.Combinatorics.InfiniteMatching.Menger.ScheduledDiagrams

/-!
# The infinite Menger theorem for undirected graphs

Given two sets of vertices, choose a family of pairwise vertex-disjoint finite
paths between them and a separator consisting of precisely one vertex from each
chosen path. The two sets may overlap. A vertex in their intersection lies on a
path of length zero and must therefore belong to every separator.

## Main results

* `PaperLib.SimpleGraph.infiniteMenger` gives the undirected case in any universe.
  A path starts in the first set and ends in the second. No restriction on internal
  visits to the two sets is needed.

## Proof

The cardinal induction takes three inputs. A free web admits a removable path.
A linkage can be repaired at an uncountable regular cardinal. Scheduled diagrams
supply halfway linkages. The proof combines these with the countable and singular
cardinal cases within the induction.

## References

* R. Aharoni and E. Berger, *Menger's theorem for infinite graphs*,
  Invent. Math. 176 (2009), no. 1, 1–62. DOI 10.1007/s00222-008-0157-3.
  The undirected result specializes the directed theorem (Theorem 1.6 in the
  authors' manuscript) by allowing both directions along each edge.
-/

universe z

public section

namespace PaperLib
open PaperLib.Menger.Web.CardinalInduction in
/-- **Undirected infinite Menger theorem.** For arbitrary vertex sets `A` and `B`,
there are pairwise vertex-disjoint paths from `A` to `B` and a set `S` meeting every
such path. Each selected path contains exactly one point of `S`, and these points
exhaust `S`. This also covers empty sets and intersecting terminal sets. -/
theorem SimpleGraph.infiniteMenger {V : Type z} (G : SimpleGraph V) (A B : Set V) :
    ∃ (ι : Type z) (a b : ι → V) (p : ∀ i, G.Walk (a i) (b i)) (S : Set V),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (p i).IsPath) ∧
      (Pairwise fun i j ↦ Disjoint {v | v ∈ (p i).support} {v | v ∈ (p j).support}) ∧
      S ⊆ {v | ∃ i, v ∈ (p i).support} ∧
      (∀ i, ∃! v, v ∈ S ∧ v ∈ (p i).support) ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ q : G.Walk x y, q.IsPath → ∃ v ∈ q.support, v ∈ S :=
  cardinalInduction HalfwayExistence
    (fun _ half V G A B hu S hs ↦ (half V G A B hu S hs).elim fun h ↦ h.exists_linkageStep)
    (fun _ _ _ _ h ↦ h.hasRemovablePath) regular_batch_repair halfway_all V G A B

end PaperLib
