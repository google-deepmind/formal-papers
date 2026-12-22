/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# A path through a connected set

Let `F` be connected and let `u, v ∉ F` each have a neighbour in `F`. This file finds a path from
`u` to `v` whose interior lies in `F`. When `u` and `v` are nonadjacent, the interior is itself a
connected subset of `F` attached to both. A minimality argument then shows that `F` is the interior
of a path.

## Main results

* `exists_path_interior_in`: a path with interior in `F`
* `exists_path_interior_attached`: the form used by minimality arguments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

/-- If `F` is connected and `u, v` each have a neighbour in `F`, then there is a path from `u`
to `v` with interior in `F`. -/
theorem exists_path_interior_in {F : Set V} (hF : ConnectedSet G F) {u v : V}
    (hu : ∃ f ∈ F, G.Adj u f) (hv : ∃ f ∈ F, G.Adj v f) :
    ∃ p : List V, IsPathFrom G p u v ∧ ∀ z ∈ interior p, z ∈ F := by
  obtain ⟨a, haF, hua⟩ := hu
  obtain ⟨b, hbF, hvb⟩ := hv
  have h1 : ConnectedSet G (F ∪ {u}) :=
    connectedSet_union_singleton hF ⟨a, haF, hua⟩
  have h2 : ConnectedSet G ((F ∪ {u}) ∪ {v}) :=
    connectedSet_union_singleton h1 ⟨b, Or.inl hbF, hvb⟩
  have humem : u ∈ (F ∪ {u}) ∪ {v} := Or.inl (Or.inr rfl)
  have hvmem : v ∈ (F ∪ {u}) ∪ {v} := Or.inr rfl
  obtain ⟨p, hp, hpmem⟩ :=
    exists_isPathFrom_of_connected h2 humem hvmem
  refine ⟨p, hp, ?_⟩
  intro z hz
  rw [mem_interior_iff_of_pathFrom hp] at hz
  obtain ⟨hzp, hzu, hzv⟩ := hz
  rcases hpmem z hzp with h | h
  · rcases h with h | h
    · exact h
    · exact absurd h hzu
  · exact absurd h hzv

/-- A path whose two ends are distinct and non-adjacent has at least three vertices. -/
theorem three_le_length_of_not_adj {p : List V} {u v : V} (hp : IsPathFrom G p u v)
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) : 3 ≤ p.length := by
  have hpos : 0 < p.length := path_length_pos hp.1
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = v :=
    getElem_last_of_getLast? hp.2.2 hpos
  rcases (show p.length = 1 ∨ p.length = 2 ∨ 3 ≤ p.length by omega) with h | h | h
  · refine absurd ?_ huv
    rw [← h0, ← hl]
    exact gidx p (show (0 : ℕ) = p.length - 1 by omega) hpos (by omega)
  · refine absurd ?_ hnadj
    have hadj := path_adj_succ hp.1 (show 0 + 1 < p.length by omega)
    rw [h0] at hadj
    have he : p[0 + 1]'(show 0 + 1 < p.length by omega) = v := by
      rw [← hl]
      exact gidx p (show 0 + 1 = p.length - 1 by omega) (by omega) (by omega)
    rw [he] at hadj
    exact hadj
  · exact h

/-- The vertex set of the interior of a path is connected (it is empty, or a path in its own
right). -/
theorem connectedSet_interior {p : List V} {u v : V} (hp : IsPathFrom G p u v) :
    ConnectedSet G {z : V | z ∈ interior p} := by
  by_cases h3 : 3 ≤ p.length
  · exact connectedSet_setOf_mem_of_isPathList
      (isPathFrom_interior hp.1 h3).1
  · intro a b
    exfalso
    have hmem : (a : V) ∈ interior p := a.property
    have h1 : 0 < (interior p).length := List.length_pos_of_mem hmem
    have h2 : (interior p).length = p.length - 2 := length_interior p
    omega

/-- Let `F` be connected and let `u ≠ v` be nonadjacent vertices, each with a neighbour in `F`.
 Then there is a path from `u` to `v` with at least three vertices, whose interior lies in
`F`, is connected, and contains a neighbour of `u` and a neighbour of `v`. -/
theorem exists_path_interior_attached {F : Set V} (hF : ConnectedSet G F) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hu : ∃ f ∈ F, G.Adj u f) (hv : ∃ f ∈ F, G.Adj v f) :
    ∃ p : List V, IsPathFrom G p u v ∧ 3 ≤ p.length ∧
      (∀ z ∈ interior p, z ∈ F) ∧
      ConnectedSet G {z : V | z ∈ interior p} ∧
      (∃ d ∈ interior p, G.Adj u d) ∧ (∃ d ∈ interior p, G.Adj v d) := by
  obtain ⟨p, hp, hint⟩ := exists_path_interior_in hF hu hv
  have h3 : 3 ≤ p.length := three_le_length_of_not_adj hp huv hnadj
  have hpos : 0 < p.length := by omega
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = v :=
    getElem_last_of_getLast? hp.2.2 hpos
  have hnd : p.Nodup := hp.1.nodup
  refine ⟨p, hp, h3, hint, connectedSet_interior hp, ⟨p[1]'(by omega), ?_, ?_⟩,
    ⟨p[p.length - 2]'(by omega), ?_, ?_⟩⟩
  · rw [mem_interior_iff_of_pathFrom hp]
    refine ⟨List.getElem_mem _, ?_, ?_⟩
    · rw [← h0]
      exact path_ne_of_ne_index hp.1 (by omega) (by omega) (by omega)
    · rw [← hl]
      exact path_ne_of_ne_index hp.1 (by omega) (by omega) (by omega)
  · have hadj := path_adj_succ hp.1 (show 0 + 1 < p.length by omega)
    rw [h0] at hadj
    exact hadj
  · rw [mem_interior_iff_of_pathFrom hp]
    refine ⟨List.getElem_mem _, ?_, ?_⟩
    · rw [← h0]
      exact path_ne_of_ne_index hp.1 (by omega) (by omega) (by omega)
    · rw [← hl]
      exact path_ne_of_ne_index hp.1 (by omega) (by omega) (by omega)
  · have hadj := path_adj_succ hp.1
      (show (p.length - 2) + 1 < p.length by omega)
    have he : p[(p.length - 2) + 1]'(show (p.length - 2) + 1 < p.length by omega) = v := by
      rw [← hl]
      exact gidx p (show (p.length - 2) + 1 = p.length - 1 by omega) (by omega) (by omega)
    rw [he] at hadj
    exact hadj.symm

end PaperLib.PerfectGraph
