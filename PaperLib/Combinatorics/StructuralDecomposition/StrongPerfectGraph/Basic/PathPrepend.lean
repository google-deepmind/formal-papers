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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Adding a vertex at the front of a path

Since paths are induced, a vertex can be put in front of a path only if its only neighbour on the
path is the first vertex. This file proves that this gives a path.

## Main results

* `isPathFrom_cons_of_unique_adj`: adding a vertex in front of a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {S : List V} {v : V}

/-- Prepending `v` to the path `S` gives a path, provided `v ∉ S` and the only vertex of `S`
adjacent to `v` is the first vertex of `S`. -/
private theorem isPathList_cons (hS : IsPathList G S) (hvS : v ∉ S)
    (hadj : ∀ (i : ℕ) (hi : i < S.length), (G.Adj v (S[i]'hi) ↔ i = 0)) :
    IsPathList G (v :: S) := by
  refine ⟨by simp, List.nodup_cons.mpr ⟨hvS, hS.2.1⟩, ?_⟩
  intro i j hi hj
  cases i with
  | zero =>
    cases j with
    | zero => simp
    | succ m =>
      have hm : m < S.length := by simpa using hj
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [hadj m hm]
      omega
  | succ n =>
    have hn : n < S.length := by simpa using hi
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [SimpleGraph.adj_comm, hadj n hn]
      omega
    | succ m =>
      have hm : m < S.length := by simpa using hj
      simp only [List.getElem_cons_succ]
      rw [hS.2.2 n m hn hm]
      omega

/-- If `S` is an induced path from `x` to `b`, `v` is off `S`, and the only vertex of `S` adjacent
to `v` is `x`, then `v :: S` is an induced path from `v` to `b`. -/
theorem isPathFrom_cons_of_unique_adj {x b : V} (hS : IsPathFrom G S x b) (hvS : v ∉ S)
    (hadj : ∀ y ∈ S, (G.Adj v y ↔ y = x)) :
    IsPathFrom G (v :: S) v b := by
  have hne : S ≠ [] := hS.1.1
  have hlen : 0 < S.length := path_length_pos hS.1
  have hx0 : S[0]'hlen = x :=
    getElem_zero_of_head? hS.2.1 hlen
  refine ⟨isPathList_cons hS.1 hvS ?_, rfl, ?_⟩
  · intro i hi
    rw [hadj (S[i]'hi) (List.getElem_mem hi), ← hx0]
    exact hS.nodup.getElem_inj_iff
  · rcases S with _ | ⟨y, t⟩
    · exact absurd rfl hne
    · rw [List.getLast?_cons_cons]
      exact hS.2.2

end PaperLib.PerfectGraph
