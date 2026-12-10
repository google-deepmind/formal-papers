/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# A line with an incomplete end is odd

This file shows that the line from the last `Y`-complete vertex of the path to the end `pₙ` has odd
length when `pₙ` is not `Y`-complete.

## Main results

* `line_odd_of_last_end_not_YComplete`: the line is odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Reversing the suffix of `p` starting at `a` gives a path from `pₙ` to `p[a]` whose unique
`X`-complete vertex is `pₙ` and whose unique `Y`-complete vertex is `p[a]`. -/
private theorem reversed_suffix_completeness {G : SimpleGraph V} {X Y : Set V}
    {p : List V} {p₁ pₙ : V} {a : ℕ} (hp : IsPathList G p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (hapos : 0 < a) (ha2 : a + 2 ≤ p.length - 1)
    (hint : ∀ (k : ℕ) (hk : k < p.length), a < k → k < p.length - 1 →
      ¬ VertexComplete G (p[k]'hk) Y)
    (hca : VertexComplete G (p[a]'(by omega)) Y)
    (hcn : ¬ VertexComplete G pₙ Y) :
    let S := ((p.drop a).take (p.length - 1 - a + 1)).reverse
    IsPathFrom G S pₙ (p[a]'(by omega)) ∧ pathLength S = p.length - 1 - a ∧
      (∀ u ∈ S, VertexComplete G u X ↔ u = pₙ) ∧
      (∀ u ∈ S, VertexComplete G u Y ↔ u = p[a]'(by omega)) := by
  have h0lt : 0 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have halt : a < p.length := by omega
  have haj : a < p.length - 1 := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpe : p[p.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hSlen : ((p.drop a).take (p.length - 1 - a + 1)).length = p.length - 1 - a + 1 :=
    length_slice p (by omega) hnlt
  have hRpath : IsPathFrom G ((p.drop a).take (p.length - 1 - a + 1)).reverse
      pₙ (p[a]'halt) := by
    rw [← hpe]; exact isPathFrom_reverse (isPathFrom_slice hp haj hnlt)
  have hplR : pathLength ((p.drop a).take (p.length - 1 - a + 1)).reverse = p.length - 1 - a := by
    rw [pathLength_reverse, pathLength.eq_1, hSlen]; omega
  have hmemS : ∀ x : V, x ∈ (p.drop a).take (p.length - 1 - a + 1) ↔
      ∃ (k : ℕ) (hk : k < p.length), a ≤ k ∧ k ≤ p.length - 1 ∧ p[k]'hk = x :=
    fun _ => mem_slice_iff p (by omega) hnlt
  refine ⟨hRpath, hplR, ?_, ?_⟩
  · intro u hu
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hmemS u).mp (List.mem_reverse.mp hu)
    refine ⟨fun hcu => ?_, fun h =>
      h ▸ (hXuniq pₙ (mem_of_getLast?_eq_some hlast)).mpr (Or.inr rfl)⟩
    rcases (hXuniq _ (List.getElem_mem hk)).mp hcu with h | h
    · exact absurd (h.trans hp0.symm) (path_ne_of_ne_index hp hk h0lt (by omega))
    · exact h
  · intro u hu
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hmemS u).mp (List.mem_reverse.mp hu)
    refine ⟨fun hcu => ?_, fun h => h ▸ hca⟩
    rcases Nat.lt_or_ge a k with hlt | hge
    · rcases Nat.lt_or_ge k (p.length - 1) with hlt2 | hge2
      · exact absurd hcu (hint k hk hlt hlt2)
      · exfalso
        have hkn : k = p.length - 1 := by omega
        subst hkn
        exact hcn (hpe ▸ hcu)
    · have hke : k = a := by omega
      subst hke; rfl

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other. Let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` with `n ≥ 5` whose only `X`-complete vertices are
`p₁` and `pₙ`. Suppose `pₙ` is not `Y`-complete, the vertex at position `a > 0` is the last
`Y`-complete vertex with at least two positions after it, and some earlier vertex is `Y`-complete.
Then the subpath from position `a` to `pₙ` has odd length. -/
theorem line_odd_of_last_end_not_YComplete [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (a : ℕ) (hapos : 0 < a) (ha2 : a + 2 ≤ p.length - 1)
    (hint : ∀ (k : ℕ) (hk : k < p.length), a < k → k < p.length - 1 →
       ¬ VertexComplete G (p[k]'hk) Y)
    (hca : VertexComplete G (p[a]'(by omega)) Y)
    (hcn : ¬ VertexComplete G pₙ Y)
    (hwit : ∃ (h : ℕ) (hh : h < p.length), h < a ∧ VertexComplete G (p[h]'hh) Y) :
    Odd (p.length - 1 - a) := by
  classical
  have := Fintype.ofFinite V
  rcases Nat.even_or_odd (p.length - 1 - a) with hev | hodd
  · exfalso
    have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hG5
    have h0lt : 0 < p.length := by omega
    have halt : a < p.length := by omega
    have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
    obtain ⟨hRpath, hplR, hXu, hYu⟩ :=
      reversed_suffix_completeness hp hhead hlast hXuniq hapos ha2 hint hca hcn
    obtain ⟨hlen2, c, hSeq, Q, R, ⟨hQ, hQint⟩, ⟨hR, hRint⟩, hxor⟩ :=
      length_two_and_antipaths_of_even_path G hG5 X Y hXY hXa hYa hcompl
        ((p.drop a).take (p.length - 1 - a + 1)).reverse pₙ (p[a]'halt) hRpath.1
        (by rw [hplR]; exact hev) (by rw [hplR]; omega) hRpath.2.1 hRpath.2.2 hXu hYu
    have hla : p.length - 1 - a = 2 := by rw [← hplR]; exact hlen2
    have ha1lt : a + 1 < p.length := by omega
    have ha2lt : a + 2 < p.length := by omega
    have hSeq' : (p.drop a).take (p.length - 1 - a + 1) = [p[a]'halt, c, pₙ] := by
      simpa using congrArg List.reverse hSeq
    have hSlen : ((p.drop a).take (p.length - 1 - a + 1)).length = p.length - 1 - a + 1 :=
      length_slice p (by omega) (by omega)
    have h1lt : 1 < ((p.drop a).take (p.length - 1 - a + 1)).length := by omega
    have h2lt : 2 < ((p.drop a).take (p.length - 1 - a + 1)).length := by omega
    have hc : c = p[a + 1]'ha1lt := by
      have hq : ((p.drop a).take (p.length - 1 - a + 1))[1]? = some c := by rw [hSeq']; simp
      rw [List.getElem?_eq_getElem h1lt, getElem_slice' p h1lt ha1lt (by omega)] at hq
      exact (Option.some_injective _ hq).symm
    have hpn2 : p[a + 2]'ha2lt = pₙ := by
      have hq : ((p.drop a).take (p.length - 1 - a + 1))[2]? = some pₙ := by rw [hSeq']; simp
      rw [List.getElem?_eq_getElem h2lt, getElem_slice' p h2lt ha2lt (by omega)] at hq
      exact Option.some_injective _ hq
    have hadjQ : G.Adj c (p[a]'halt) := by
      rw [hc]; exact ((path_adj_iff hp halt ha1lt).mpr (Or.inl rfl)).symm
    have hadjR : G.Adj pₙ c := by
      rw [hc, ← hpn2]; exact ((path_adj_iff hp ha1lt ha2lt).mpr (Or.inl (by omega))).symm
    have hz1X : VertexComplete G (p[0]'h0lt) X :=
      (hXuniq _ (List.getElem_mem h0lt)).mpr (Or.inl hp0)
    have hQeven : Even (pathLength Q) := by
      refine even_pathLength_of_witness hBerge hadjQ hz1X ?_ ?_ ?_ ?_ hQ hQint
      · rw [hc]; exact path_not_adj_of_gap hp h0lt ha1lt (by omega) (by omega)
      · exact path_not_adj_of_gap hp h0lt halt (by omega) (by omega)
      · rw [hc]; exact path_ne_of_ne_index hp h0lt ha1lt (by omega)
      · exact path_ne_of_ne_index hp h0lt halt (by omega)
    obtain ⟨w, hwlt, hwa, hwY⟩ := hwit
    have hReven : Even (pathLength R) := by
      refine even_pathLength_of_witness hBerge hadjR hwY ?_ ?_ ?_ ?_ hR hRint
      · rw [← hpn2]; exact path_not_adj_of_gap hp hwlt ha2lt (by omega) (by omega)
      · rw [hc]; exact path_not_adj_of_gap hp hwlt ha1lt (by omega) (by omega)
      · rw [← hpn2]; exact path_ne_of_ne_index hp hwlt ha2lt (by omega)
      · rw [hc]; exact path_ne_of_ne_index hp hwlt ha1lt (by omega)
    rcases hxor with ⟨hq, -⟩ | ⟨hr, -⟩
    · exact Nat.not_odd_iff_even.mpr hQeven hq
    · exact Nat.not_odd_iff_even.mpr hReven hr
  · exact hodd

end PaperLib.PerfectGraph
