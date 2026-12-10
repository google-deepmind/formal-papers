/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar's Lean formalization in lefttosolve2/open-math-agents, PR 88555,
including components by yuka30240, dk8827 and AttaQ. Changes include generalization to
arbitrary universes, cardinal bounds, modularization and adaptation to Lean 4.36.
Authors: Chunqing Liu, Chuyu Liu
Authorship is for the adaptation and new contributions in this revision,
not the pre-existing formalization credited above.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
import PaperLib.Combinatorics.InfiniteMatching.Menger.ScheduledDiagrams

/-!
# The infinite Menger theorem for undirected graphs

Aharoni and Berger proved the infinite Menger theorem for directed graphs in
*Inventiones Mathematicae* 176 (2009), 1–62. This file gives the undirected version.
There is a family of vertex-disjoint paths and a separator that chooses exactly one
vertex from each of the paths and contains no other vertices.
-/

universe z

public section

namespace PaperLib
open PaperLib.Menger.Web.CardinalInduction in
/-- The undirected Aharoni–Berger infinite Menger theorem. -/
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
