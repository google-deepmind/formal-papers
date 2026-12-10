/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Vertex.AdjoinToStrip
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Vertex.LargerStriation
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex that can be added to a strip

Let `(S, T)` be a maximal striation of a Berge graph, and let `f` be a vertex off it with no
neighbours in strips other than `Sᵢ = (A, C, B)`. Suppose `f` has the same neighbours as a vertex `a
∈ A` on every antistrip, and has a neighbour other than `a` on a rung from `a`. This file shows that
this cannot happen. Adding `f` to `A` gives a strip whose rungs are odd and which is parallel or
co-parallel to each antistrip just as `Sᵢ` is, so the striation could be enlarged. The same holds at
the other end `B`.

## Main results

* `adjoin_left_contradiction`: the first end
* `adjoin_right_contradiction`: the last end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a maximal striation of a Berge graph and `f` a vertex off it. Let `P` be a rung
from `a` to `b` of the strip `Sᵢ = (A, C, B)`, with `a ∈ A`. Suppose `f` has a neighbour in `P`
other than `a`, has the same neighbours as `a` on every antistrip, and has no neighbour in any other
strip. Then we get a contradiction. -/
theorem adjoin_left_contradiction [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hmax : MaximalStriation G S T) {f : V}
    (hfL : f ∉ striationVertices S T) (i : Fin m) {A C B : Set V}
    (hSi : S i = (A, C, B)) {P : List V} {a b : V}
    (hP : IsSRung G (S i) P) (hPab : IsPathFrom G P a b) (ha : a ∈ A)
    (hnear : ∃ z ∈ ({z : V | z ∈ P} \ {a} : Set V), G.Adj f z)
    (hcopy : ∀ j : Fin n, ∀ z ∈ stripVertices (T j), G.Adj f z ↔ G.Adj a z)
    (hfanti : ∀ k : Fin m, i ≠ k → VertexAnticomplete G f (stripVertices (S k))) : False := by
  classical
  have := Fintype.ofFinite V
  let R : Set V × Set V × Set V := (A ∪ {f}, C, B)
  have hSold : IsStrip G (A, C, B) := by rw [← hSi]; exact hmax.1.1 i
  have hfstrip : f ∉ stripVertices ((A, C, B) : Set V × Set V × Set V) := by
    rw [← hSi]
    intro hf
    exact hfL (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hf⟩))
  have hP' : IsSRung G (A, C, B) P := by rwa [← hSi]
  have hR : IsStrip G R :=
    isStrip_adjoin_left hSold hfstrip hP' hPab hnear
  have hverts : stripVertices R = stripVertices (S i) ∪ {f} := by
    rw [hSi]
    ext x
    simp only [R, stripVertices, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hpar : ∀ j : Fin n, ParallelStripAntistrip G (S i) (T j) →
      ParallelStripAntistrip G R (T j) := by
    intro j h
    rw [hSi] at h
    exact parallel_adjoin_left ha (hcopy j) h
  have hco : ∀ j : Fin n, CoParallel G (S i) (T j) → CoParallel G R (T j) := by
    intro j h
    rw [hSi] at h
    exact coParallel_adjoin_left ha (hcopy j) h
  have hodd := odd_rungs_of_replacement hG hmax.1 hfL i R hR hverts
    hfanti hpar hco
  exact replacement_contradicts_maximality hmax hfL i R hR hverts hodd
    hfanti hpar hco

omit [DecidableEq V] [Fintype V] in
/-- The last-end mirror of `adjoin_left_contradiction`. -/
theorem adjoin_right_contradiction [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hmax : MaximalStriation G S T) {f : V}
    (hfL : f ∉ striationVertices S T) (i : Fin m) {A C B : Set V}
    (hSi : S i = (A, C, B)) {P : List V} {a b : V}
    (hP : IsSRung G (S i) P) (hPab : IsPathFrom G P a b) (hb : b ∈ B)
    (hnear : ∃ z ∈ ({z : V | z ∈ P} \ {b} : Set V), G.Adj f z)
    (hcopy : ∀ j : Fin n, ∀ z ∈ stripVertices (T j), G.Adj f z ↔ G.Adj b z)
    (hfanti : ∀ k : Fin m, i ≠ k → VertexAnticomplete G f (stripVertices (S k))) : False := by
  classical
  have := Fintype.ofFinite V
  let R : Set V × Set V × Set V := (A, C, B ∪ {f})
  have hSold : IsStrip G (A, C, B) := by rw [← hSi]; exact hmax.1.1 i
  have hfstrip : f ∉ stripVertices ((A, C, B) : Set V × Set V × Set V) := by
    rw [← hSi]
    intro hf
    exact hfL (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hf⟩))
  have hP' : IsSRung G (A, C, B) P := by rwa [← hSi]
  have hR : IsStrip G R :=
    isStrip_adjoin_right hSold hfstrip hP' hPab hnear
  have hverts : stripVertices R = stripVertices (S i) ∪ {f} := by
    rw [hSi]
    ext x
    simp only [R, stripVertices, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hpar : ∀ j : Fin n, ParallelStripAntistrip G (S i) (T j) →
      ParallelStripAntistrip G R (T j) := by
    intro j h
    rw [hSi] at h
    exact parallel_adjoin_right hb (hcopy j) h
  have hco : ∀ j : Fin n, CoParallel G (S i) (T j) → CoParallel G R (T j) := by
    intro j h
    rw [hSi] at h
    exact coParallel_adjoin_right hb (hcopy j) h
  have hodd := odd_rungs_of_replacement hG hmax.1 hfL i R hR hverts
    hfanti hpar hco
  exact replacement_contradicts_maximality hmax hfL i R hR hverts hodd
    hfanti hpar hco

end PaperLib.PerfectGraph
