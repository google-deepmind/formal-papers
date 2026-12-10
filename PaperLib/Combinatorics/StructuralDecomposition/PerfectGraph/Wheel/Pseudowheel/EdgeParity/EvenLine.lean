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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# A line with complete ends is even

A line of a path is a maximal subpath with no `Y`-complete internal vertex. This file shows that a
line of length at least two whose two ends are `Y`-complete has even length.

## Main results

* `line_even_of_both_ends_YComplete`: the line is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If adjacent vertices `c` and `d` outside `X` are not `X`-complete, are joined by an odd
antipath with interior in `Y`, and both miss an `X`-complete vertex `z`, then an antipath through
`X` yields an odd antihole contradiction. -/
private theorem endgame
    {G : SimpleGraph V} (hBerge : IsBerge G) {X Y : Set V}
    (hXY : Disjoint X Y) (hcompl : G.IsCompleteBetween X Y)
    (hXa : AnticonnectedSet G X)
    {c d z : V} (hadjcd : G.Adj c d)
    (hcX : c ∉ X) (hdX : d ∉ X)
    (hcnX : ¬ VertexComplete G c X) (hdnX : ¬ VertexComplete G d X)
    (hzX : VertexComplete G z X) (hzc : ¬ G.Adj z c) (hzd : ¬ G.Adj z d)
    (hznec : z ≠ c) (hzned : z ≠ d)
    {Q : List V} (hQ : IsAntipathFrom G Q c d) (hQodd : Odd (pathLength Q))
    (hQint : ∀ w ∈ interior Q, w ∈ Y) : False := by
  have hcex : ∃ x ∈ X, ¬ G.Adj c x := by
    by_contra hcon
    push Not at hcon
    exact hcnX hcon
  have hdex : ∃ x ∈ X, ¬ G.Adj d x := by
    by_contra hcon
    push Not at hcon
    exact hdnX hcon
  obtain ⟨Q', hQ', hQ'int⟩ :=
    exists_antipath_interior_in hXa hcX hdX hcex hdex
  have hsum : Even (pathLength Q + pathLength Q') :=
    even_add_pathLength_of_two_antipaths hBerge hXY hcompl hadjcd
      hcX hdX hQ hQint hQ' hQ'int
  have heven : Even (pathLength Q') :=
    even_pathLength_of_witness hBerge hadjcd hzX hzc hzd hznec hzned
      hQ' hQ'int
  rw [Nat.even_iff] at hsum heven
  rw [Nat.odd_iff] at hQodd
  omega

/-- A length-three line whose interior vertices are joined by an odd antipath through `Y` gives a
contradiction using whichever end of `P` is nonadjacent to the interior. -/
private theorem false_of_length_three_line
    {G : SimpleGraph V} (hBerge : IsBerge G) {X Y : Set V}
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pₙ : V} (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    {i j : ℕ} (hji : j = i + 3) (hj : j < p.length)
    {c d : V} (hIeq : interior ((p.drop i).take (j - i + 1)) = [c, d])
    {q : List V} (hq : IsAntipathFrom G q c d) (hqodd : Odd (pathLength q))
    (hqint : ∀ w ∈ interior q, w ∈ Y) : False := by
  have hij' : i < j := by omega
  have h0lt : 0 < p.length := by omega
  have hLlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpL : p[p.length - 1]'hLlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnX : ∀ (m : ℕ) (hm : m < p.length), (p[m]'hm) ∉ X := fun m hm h =>
    hpXY _ (List.getElem_mem hm) (Set.mem_union_left _ h)
  have hnotend : ∀ (m : ℕ) (hm : m < p.length), 0 < m → m < p.length - 1 →
      ¬ VertexComplete G (p[m]'hm) X := by
    intro m hm hm0 hmL hcon
    rcases (hXuniq _ (List.getElem_mem hm)).mp hcon with h | h
    · exact path_ne_of_ne_index hp hm h0lt (by omega) (h.trans hp0.symm)
    · exact path_ne_of_ne_index hp hm hLlt (by omega) (h.trans hpL.symm)
  have hSnd : ((p.drop i).take (j - i + 1)).Nodup := path_nodup (isPathFrom_slice hp hij' hj).1
  have hInd : (interior ((p.drop i).take (j - i + 1))).Nodup := by
    rw [interior]
    exact List.Nodup.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _)) hSnd
  have hcd : c ≠ d := by rw [hIeq] at hInd; simpa using hInd
  have hcmem : c ∈ interior ((p.drop i).take (j - i + 1)) := by rw [hIeq]; simp
  have hdmem : d ∈ interior ((p.drop i).take (j - i + 1)) := by rw [hIeq]; simp
  obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_interior_slice_iff hp hij' hj).mp hcmem
  obtain ⟨k', hk', hk'1, hk'2, rfl⟩ := (mem_interior_slice_iff hp hij' hj).mp hdmem
  have hkne : k ≠ k' := by rintro rfl; exact hcd rfl
  have hadjcd : G.Adj (p[k]'hk) (p[k']'hk') := (path_adj_iff hp hk hk').mpr (by omega)
  have hcnX : ¬ VertexComplete G (p[k]'hk) X := hnotend k hk (by omega) (by omega)
  have hdnX : ¬ VertexComplete G (p[k']'hk') X := hnotend k' hk' (by omega) (by omega)
  -- Since `p.length ≥ 5`, either `0 < i` (use `p₁`) or `j < p.length - 1` (use `pₙ`).
  have hsym : 0 < i ∨ j < p.length - 1 := by omega
  rcases hsym with hlo | hhi
  · refine endgame (z := p[0]'h0lt) hBerge hXY hcompl hXa hadjcd (hnX k hk) (hnX k' hk')
      hcnX hdnX ?_ ?_ ?_ ?_ ?_ hq hqodd hqint
    · exact (hXuniq _ (List.getElem_mem h0lt)).mpr (Or.inl hp0)
    · rw [path_adj_iff hp h0lt hk]; omega
    · rw [path_adj_iff hp h0lt hk']; omega
    · exact path_ne_of_ne_index hp h0lt hk (by omega)
    · exact path_ne_of_ne_index hp h0lt hk' (by omega)
  · refine endgame (z := p[p.length - 1]'hLlt) hBerge hXY hcompl hXa hadjcd (hnX k hk)
      (hnX k' hk') hcnX hdnX ?_ ?_ ?_ ?_ ?_ hq hqodd hqint
    · exact (hXuniq _ (List.getElem_mem hLlt)).mpr (Or.inr hpL)
    · rw [path_adj_iff hp hLlt hk]; omega
    · rw [path_adj_iff hp hLlt hk']; omega
    · exact path_ne_of_ne_index hp hLlt hk (by omega)
    · exact path_ne_of_ne_index hp hLlt hk' (by omega)

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other. Let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` with `n ≥ 5` whose only `X`-complete vertices are
`p₁` and `pₙ`. Let `pᵢ-⋯-pⱼ` be a subpath of length at least two whose ends are `Y`-complete and
whose internal vertices are not. Then `j - i` is even. -/
theorem line_even_of_both_ends_YComplete [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < p.length)
    (hint : ∀ (k : ℕ) (hk : k < p.length), i < k → k < j →
       ¬ VertexComplete G (p[k]'hk) Y)
    (hci : VertexComplete G (p[i]'(by omega)) Y)
    (hcj : VertexComplete G (p[j]'hj) Y) :
    Even (j - i) := by
  classical
  have := Fintype.ofFinite V
  rcases Nat.even_or_odd (j - i) with hev | hodd
  · exact hev
  exfalso
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hG5
  have hij' : i < j := by omega
  have hilt : i < p.length := by omega
  have hSlen : ((p.drop i).take (j - i + 1)).length = j - i + 1 :=
    length_slice p (by omega) hj
  have hSpath : IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'hilt) (p[j]'hj) :=
    isPathFrom_slice hp hij' hj
  have hSpl : pathLength ((p.drop i).take (j - i + 1)) = j - i := by
    rw [pathLength.eq_1, hSlen]; omega
  have hoddS : Odd (pathLength ((p.drop i).take (j - i + 1))) := by rw [hSpl]; exact hodd
  have hYS : Y ⊆ {v : V | v ∈ (p.drop i).take (j - i + 1)}ᶜ := by
    intro y hy hyS
    obtain ⟨m, hm, -, -, rfl⟩ := (mem_slice_iff p (by omega) hj).mp hyS
    exact hpXY _ (List.getElem_mem hm) (Set.mem_union_right _ hy)
  rcases complete_edge_or_short_of_odd_path G hG5 _ _ _ hSpath hoddS
      Y hYS hYa hci hcj with hedge | hthree
  · obtain ⟨u, hu, v, hv, hadjuv, hcu, hcv⟩ := hedge
    obtain ⟨a, ha, hai, haj, rfl⟩ := (mem_slice_iff p (by omega) hj).mp hu
    obtain ⟨b, hb, hbi, hbj, rfl⟩ := (mem_slice_iff p (by omega) hj).mp hv
    have hEa : a = i ∨ a = j := by
      by_contra hcon; push Not at hcon; exact hint a ha (by omega) (by omega) hcu
    have hEb : b = i ∨ b = j := by
      by_contra hcon; push Not at hcon; exact hint b hb (by omega) (by omega) hcv
    have hidx := (path_adj_iff hp ha hb).mp hadjuv
    omega
  · obtain ⟨h3, c, d, hIeq, q, hq, hqodd, hqint⟩ := hthree
    have hji : j = i + 3 := by rw [hSpl] at h3; omega
    exact false_of_length_three_line hBerge hXY hXa hcompl hp hpXY hn hhead hlast hXuniq
      hji hj hIeq hq hqodd hqint

end PaperLib.PerfectGraph
