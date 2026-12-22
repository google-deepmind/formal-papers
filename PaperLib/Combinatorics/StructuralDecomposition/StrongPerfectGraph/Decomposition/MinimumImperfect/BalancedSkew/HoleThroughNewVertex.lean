/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AdjoinVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import Mathlib.Tactic.TypeStar

/-!
# No odd hole through the added vertex

Let `(A, B)` be a balanced skew partition and `B₁` an anticomponent of `B`. Add a new vertex `z`
adjacent exactly to `B₁`. This file shows that every hole of the new graph through `z` has even
length. The two neighbours of `z` on the hole lie in `B₁`, and no other vertex of `B` is on it. So
the rest of the hole is an odd path with ends in `B₁` and interior in `A`, which balance forbids.

## Main results

* `even_length_adjoinVertex`: holes through the new vertex are even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The cyclic successor `(i + 1) % n` of an index `i < n`, with the `%` eliminated. -/
private theorem succ_mod {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  by_cases h : i + 1 = n
  · simp [h]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

/-- Rewriting the index of a `getElem`. -/
private theorem getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : (l[a]'ha) = (l[b]'hb) := by
  subst h; rfl

/-- On a hole of `adjoinVertex G B₁` of length at least five starting at `Sum.inr ()`, every vertex
from `B` lies at position `1` or `d.length - 1`. -/
private theorem mem_B_eq_ends_of_adjoinVertex_hole {V : Type*}
    {G : SimpleGraph V} {B B₁ : Set V}
    (hcompl : G.IsCompleteBetween B₁ (B \ B₁))
    {d : List (V ⊕ Unit)} (hd : IsHoleList (adjoinVertex G B₁) d) (hlen : 5 ≤ d.length)
    (hd0 : ∀ h : 0 < d.length, (d[0]'h) = Sum.inr ())
    {x₀ y₀ : V} (hx0 : (d[1]'(by omega)) = Sum.inl x₀) (hx0B₁ : x₀ ∈ B₁)
    (hy0 : (d[d.length - 1]'(by omega)) = Sum.inl y₀) (hy0B₁ : y₀ ∈ B₁)
    (w : V) (j : ℕ) (hj : j < d.length) (hjw : (d[j]'hj) = Sum.inl w) (hwB : w ∈ B) :
    (d[j]'hj) = (d[1]'(by omega)) ∨ (d[j]'hj) = (d[d.length - 1]'(by omega)) := by
  by_cases hwB₁ : w ∈ B₁
  · have hadj : (adjoinVertex G B₁).Adj (d[0]'(by omega)) (d[j]'hj) := by
      rw [hd0 (by omega), hjw]; exact hwB₁
    rcases (hole_adj_head_iff hd hlen hj).mp hadj with h1 | h1
    · exact Or.inl (getElem_congr_idx d hj (by omega) h1)
    · exact Or.inr (getElem_congr_idx d hj (by omega) h1)
  · exfalso
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [hd0 (by omega)] at hjw
      exact absurd hjw (by simp)
    have hax : (adjoinVertex G B₁).Adj (d[1]'(by omega)) (d[j]'hj) := by
      rw [hx0, hjw]; exact hcompl hx0B₁ ⟨hwB, hwB₁⟩
    have hay : (adjoinVertex G B₁).Adj (d[d.length - 1]'(by omega)) (d[j]'hj) := by
      rw [hy0, hjw]; exact hcompl hy0B₁ ⟨hwB, hwB₁⟩
    have e1 := (hd.adj_iff (show 1 < d.length by omega) hj).mp hax
    have e2 := (hd.adj_iff (show d.length - 1 < d.length by omega) hj).mp hay
    have m1 : (1 + 1) % d.length = 2 := Nat.mod_eq_of_lt (by omega)
    have m2 : (d.length - 1 + 1) % d.length = 0 := by
      rw [show d.length - 1 + 1 = d.length from by omega, Nat.mod_self]
    have m3 : (j + 1) % d.length = if j + 1 = d.length then 0 else j + 1 := succ_mod hj
    rw [m1, m3] at e1
    rw [m2, m3] at e2
    by_cases hjn : j + 1 = d.length
    · rw [ite_eq_left hjn] at e1 e2; omega
    · rw [ite_eq_right hjn] at e1 e2; omega

/-- Every hole of `G' = adjoinVertex G B₁` that passes through the new vertex `z = Sum.inr ()`
has even length. -/
theorem even_length_adjoinVertex {V : Type*}
    {G : SimpleGraph V} {A B B₁ : Set V}
    (hAB : A ∪ B = Set.univ) (hbal : Balanced G A B)
    (hB₁ : IsAnticomponent G B B₁)
    {c : List (V ⊕ Unit)} (hc : IsHoleList (adjoinVertex G B₁) c)
    (hz : (Sum.inr () : V ⊕ Unit) ∈ c) :
    Even c.length := by
  classical
  by_contra hnoteven
  rw [Nat.not_even_iff_odd, Nat.odd_iff] at hnoteven
  have hc4 : 4 ≤ c.length := hc.four_le_length
  have hlen5 : 5 ≤ c.length := by
    have : c.length = c.length := rfl
    omega
  obtain ⟨m, hm, hmz⟩ := List.getElem_of_mem hz
  let d := c.rotate m
  have hd : IsHoleList (adjoinVertex G B₁) d := isHoleList_rotate hc m
  have hdlen : d.length = c.length := List.length_rotate ..
  have hd0 : ∀ h : 0 < d.length, (d[0]'h) = Sum.inr () := fun h => by
    simp only [d, List.getElem_rotate]
    exact (getElem_congr_idx c _ hm
      (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hm)).trans hmz
  have hlen : 5 ≤ d.length := by omega
  have hzx : (adjoinVertex G B₁).Adj (d[0]'(by omega)) (d[1]'(by omega)) :=
    (hole_adj_head_iff hd hlen (by omega)).mpr (Or.inl rfl)
  have hzy : (adjoinVertex G B₁).Adj (d[0]'(by omega)) (d[d.length - 1]'(by omega)) :=
    (hole_adj_head_iff hd hlen (by omega)).mpr (Or.inr rfl)
  rw [hd0 (by omega)] at hzx hzy
  have hinl : ∀ t : V ⊕ Unit, (adjoinVertex G B₁).Adj (Sum.inr ()) t →
      ∃ w : V, t = Sum.inl w ∧ w ∈ B₁ := by
    rintro (a | u) h
    · exact ⟨a, rfl, h⟩
    · exact absurd h (adjoinVertex_not_adj_inr_inr G B₁ () u)
  obtain ⟨x₀, hx0, hx0B₁⟩ := hinl _ hzx
  obtain ⟨y₀, hy0, hy0B₁⟩ := hinl _ hzy
  have hcompl : G.IsCompleteBetween B₁ (B \ B₁) := complete_sdiff_of_isAnticomponent G hB₁
  have hpath := isPathFrom_tail_of_isHoleList hd hlen
  have hqz : ∀ u ∈ d.tail, u ≠ (Sum.inr () : V ⊕ Unit) := fun u hu => by
    rw [hole_mem_tail_iff hd hlen u] at hu
    rw [← hd0 (by omega)]
    exact hu.2
  obtain ⟨q₀, hq₀, hq₀len⟩ := exists_eq_map_inl hqz
  have hpath0 : IsPathFrom G q₀ x₀ y₀ := by
    rw [isPathFrom_map_inl G B₁ q₀ x₀ y₀, ← hq₀, ← hx0, ← hy0]
    exact hpath
  have hnadj : ¬ G.Adj x₀ y₀ := by
    have h := hole_not_adj_getElem_one_last hd hlen
    rw [hx0, hy0, adjoinVertex_adj_inl_inl] at h
    exact h
  have hint : ∀ u ∈ interior q₀, u ∈ A := by
    intro u hu
    have hmapu : (Sum.inl u : V ⊕ Unit) ∈ interior d.tail := by
      rw [hq₀, interior_map]; exact List.mem_map_of_mem hu
    rw [hole_mem_interior_tail_iff hd hlen _] at hmapu
    obtain ⟨humem, -, hune1, hune2⟩ := hmapu
    have huB : u ∉ B := fun hB => by
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem humem
      rcases mem_B_eq_ends_of_adjoinVertex_hole hcompl hd hlen hd0 hx0 hx0B₁ hy0 hy0B₁
          u j hj hjeq hB with h1 | h1
      · exact hune1 (hjeq.symm.trans h1)
      · exact hune2 (hjeq.symm.trans h1)
    exact (hAB ▸ Set.mem_univ u : u ∈ A ∪ B).resolve_right huB
  have hodd : Odd (pathLength q₀) := by
    have hpl : pathLength (q₀.map (Sum.inl : V → V ⊕ Unit)) = pathLength q₀ :=
      pathLength_map Sum.inl q₀
    rw [← hpl, ← hq₀, pathLength_tail, Nat.odd_iff]
    have : c.length = c.length := rfl
    omega
  exact hbal.1 x₀ y₀ q₀ (hB₁.1 hx0B₁) (hB₁.1 hy0B₁) hnadj hpath0 hint hodd

end PaperLib.PerfectGraph
