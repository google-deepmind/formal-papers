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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# A hole through a gap of a path

Let `P` be a path and let `x` be a vertex off `P` that misses two consecutive vertices of `P` but
has neighbours on both sides of them. Take the last neighbour of `x` before the gap and the first
one after it. The part of `P` between them, closed through `x`, is a hole. This file proves this
construction, which is used in the study of wheels and pseudowheels.

## Main results

* `exists_hole_through_gap`: the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `P` be a path and `x ∉ P` nonadjacent to `P[i]` and `P[i + 1]`, with a neighbour on `P`
before position `i` and one after position `i + 1`. Then there are positions `a < i` and `b > i + 1`
such that `x` is adjacent to `P[a]` and `P[b]` and to nothing strictly between them, and the part of
`P` from `P[a]` to `P[b]` closed through `x` is a hole of length `b - a + 2`. -/
theorem exists_hole_through_gap
    {P : List V} (hP : IsPathList G P) {x : V} (hxP : x ∉ P)
    {i : ℕ} (hi : i + 1 < P.length)
    (hxi : ¬ G.Adj x (P[i]'(by omega))) (hxi1 : ¬ G.Adj x (P[i + 1]'hi))
    {a₀ : ℕ} (ha₀ : a₀ < i) (hxa₀ : G.Adj x (P[a₀]'(by omega)))
    {b₀ : ℕ} (hb₀ : i + 1 < b₀) (hb₀len : b₀ < P.length)
    (hxb₀ : G.Adj x (P[b₀]'hb₀len)) :
    ∃ (a b : ℕ) (ha : a < i) (hb : i + 1 < b) (hblen : b < P.length),
      G.Adj x (P[a]'(by omega)) ∧ G.Adj x (P[b]'hblen) ∧
      (∀ (k : ℕ) (hk : k < P.length), a < k → k < b → ¬ G.Adj x (P[k]'hk)) ∧
      IsHoleList G (x :: (P.drop a).take (b - a + 1)) ∧
      (x :: (P.drop a).take (b - a + 1)).length = (b - a) + 2 := by
  classical
  -- `a` is the last neighbour of `x` on `P` before position `i`
  obtain ⟨a, ha, hxa', hamax⟩ :=
    exists_greatest_index_below (Q := fun k => ∃ hk : k < P.length, G.Adj x (P[k]'hk)) i
      ⟨a₀, ha₀, ⟨by omega, hxa₀⟩⟩
  obtain ⟨hka, hxa⟩ := hxa'
  -- `b` is the first neighbour of `x` on `P` after position `a`
  have hex : ∃ t : ℕ, ∃ hk : a + 1 + t < P.length, G.Adj x (P[a + 1 + t]'hk) := by
    refine ⟨b₀ - (a + 1), by omega, ?_⟩
    rw [getElem_eq_of_index_eq P (show a + 1 + (b₀ - (a + 1)) = b₀ from by omega) (by omega) hb₀len]
    exact hxb₀
  obtain ⟨hblen, hxb⟩ := Nat.find_spec hex
  have hbmin : ∀ t : ℕ, t < Nat.find hex → ¬ ∃ hk : a + 1 + t < P.length,
      G.Adj x (P[a + 1 + t]'hk) := fun t ht => Nat.find_min hex ht
  -- the bracketing positions really do bracket the gap
  have hnone : ∀ (k : ℕ) (hk : k < P.length), a < k → k < a + 1 + Nat.find hex →
      ¬ G.Adj x (P[k]'hk) := by
    intro k hk h1 h2 hadj
    refine hbmin (k - (a + 1)) (by omega) ⟨by omega, ?_⟩
    rw [getElem_eq_of_index_eq P (show a + 1 + (k - (a + 1)) = k from by omega) (by omega) hk]
    exact hadj
  have hbgap : i + 1 < a + 1 + Nat.find hex := by
    by_contra hcon
    rcases (by omega : a + 1 + Nat.find hex < i ∨ a + 1 + Nat.find hex = i ∨
      a + 1 + Nat.find hex = i + 1) with h | h | h
    · have := hamax (a + 1 + Nat.find hex) h ⟨hblen, hxb⟩
      omega
    · refine hxi ?_
      rw [← getElem_eq_of_index_eq P h hblen (by omega)]
      exact hxb
    · refine hxi1 ?_
      rw [← getElem_eq_of_index_eq P h hblen hi]
      exact hxb
  have hsne : (P.drop a).take (a + 1 + Nat.find hex - a + 1) ≠ [] := by
    intro hnil
    have hl := length_slice P (show a ≤ a + 1 + Nat.find hex by omega) hblen
    rw [hnil] at hl
    simp only [List.length_nil] at hl
    omega
  refine ⟨a, a + 1 + Nat.find hex, ha, hbgap, hblen, hxa, hxb, hnone, ?_, ?_⟩
  · refine isHoleList_of_path_add_vertex
      (isPathFrom_slice hP (by omega) hblen) ?_ hxa hxb ?_ ?_
    · rw [pathLength.eq_1, length_slice P (by omega) hblen]
      omega
    · intro hmem
      obtain ⟨k, hk, -, -, hkx⟩ := (mem_slice_iff P (by omega) hblen).mp hmem
      exact hxP (hkx ▸ List.getElem_mem hk)
    · intro y hy
      obtain ⟨k, hk, h1, h2, rfl⟩ :=
        (mem_interior_slice_iff _ (by omega) hblen).mp hy
      exact hnone k hk h1 h2
  · rw [length_cons_eq_pathLength_add_two x hsne, pathLength.eq_1,
      length_slice P (show a ≤ a + 1 + Nat.find hex by omega) hblen]
    omega

end PaperLib.PerfectGraph
