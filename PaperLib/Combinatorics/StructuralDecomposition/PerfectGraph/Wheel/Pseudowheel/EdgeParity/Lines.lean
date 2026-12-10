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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.EdgeIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.EvenLine
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.LineCounting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.OddLine
import Mathlib.Tactic.TypeStar

/-!
# The lines of the path and the edge count

This file gives the mirror form of the odd line result, for a line that starts at `p₁`, by reversing
the path. It then collects the three facts about lines by index and applies the counting step. The
result is that the number of `Y`-complete edges has the parity of the number of `Y`-complete ends.

## Main results

* `line_odd_of_first_end_not_YComplete`: the mirrored odd line
* `completeEdge_count_parity`: the parity of the complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ## `Y`-completeness as a predicate on indices -/

/-- Position `k` is in range on `p` and carries a `Y`-complete vertex. -/
private def YIdx (G : SimpleGraph V) (Y : Set V) (p : List V) (k : ℕ) : Prop :=
  ∃ h : k < p.length, VertexComplete G (p[k]'h) Y

/-- For an in-range index `k`, `YIdx` holds exactly when `p[k]` is `Y`-complete. -/
private theorem yIdx_iff {G : SimpleGraph V} {Y : Set V} {p : List V} {k : ℕ} (hk : k < p.length) :
    YIdx G Y p k ↔ VertexComplete G (p[k]'hk) Y :=
  ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩

/-! ## Symmetry between the ends of the path -/

/-- Indexing into `p.reverse` at `k` reads `p` at `p.length - 1 - k`. -/
private theorem getElem_rev (p : List V) (k : ℕ) (hk : k < p.reverse.length)
    (hk' : p.length - 1 - k < p.length) :
    (p.reverse[k]'hk) = p[p.length - 1 - k]'hk' := by
  simp only [List.getElem_reverse]

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint anticonnected sets complete to each
other. Let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` with `n ≥ 5` whose only `X`-complete vertices are
`p₁` and `pₙ`. Suppose `p₁` is not `Y`-complete, the first `Y`-complete vertex is at position `j ≥
2`, and some later vertex is `Y`-complete. Then `j` is odd. -/
theorem line_odd_of_first_end_not_YComplete [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (j : ℕ) (hj2 : 2 ≤ j) (hjlt : j + 1 < p.length)
    (hint : ∀ (k : ℕ) (hk : k < p.length), 0 < k → k < j →
       ¬ VertexComplete G (p[k]'hk) Y)
    (hcj : VertexComplete G (p[j]'(by omega)) Y)
    (hc0 : ¬ VertexComplete G p₁ Y)
    (hwit : ∃ (h : ℕ) (hh : h < p.length), j < h ∧ VertexComplete G (p[h]'hh) Y) :
    Odd j := by
  classical
  have := Fintype.ofFinite V
  have hrl : p.reverse.length = p.length := List.length_reverse
  have hFromR : IsPathFrom G p.reverse pₙ p₁ := isPathFrom_reverse ⟨hp, hhead, hlast⟩
  have hpXY' : ∀ w ∈ p.reverse, w ∉ X ∪ Y := fun w hw => hpXY w (List.mem_reverse.mp hw)
  have hn' : 5 ≤ p.reverse.length := by omega
  have hXuniq' : ∀ w ∈ p.reverse, (VertexComplete G w X ↔ (w = pₙ ∨ w = p₁)) := fun w hw => by
    rw [hXuniq w (List.mem_reverse.mp hw), or_comm]
  set a : ℕ := p.length - 1 - j with ha
  have halt : a < p.reverse.length := by omega
  have hodd := line_odd_of_last_end_not_YComplete G hG5 X Y hXY
    hXa hYa hcompl p.reverse pₙ p₁ hFromR.1 hn' hFromR.2.1 hFromR.2.2 hXuniq'
    a (by omega) (by omega)
    (by
      intro k hk hak hkl
      have hk' : p.length - 1 - k < p.length := by omega
      rw [getElem_rev p k hk hk']
      exact hint (p.length - 1 - k) hk' (by omega) (by omega))
    (by
      have hk' : p.length - 1 - a < p.length := by omega
      rw [getElem_rev p a _ hk']
      have : p.length - 1 - a = j := by omega
      simpa only [this] using hcj)
    hc0
    (by
      obtain ⟨m, hm, hjm, hmY⟩ := hwit
      refine ⟨p.length - 1 - m, by omega, by omega, ?_⟩
      have hk' : p.length - 1 - (p.length - 1 - m) < p.length := by omega
      rw [getElem_rev p (p.length - 1 - m) _ hk']
      have heq : p.length - 1 - (p.length - 1 - m) = m := by omega
      simpa only [heq] using hmY)
  have : p.reverse.length - 1 - a = j := by omega
  rwa [this] at hodd

/-! ## Existence of a second `Y`-complete vertex -/

/-- If every index below `N` satisfying `c` equals `m`, then `c` cannot hold at two indices. -/
private theorem second_witness {N : ℕ} {c : ℕ → Prop} [DecidablePred c]
    (h2 : 2 ≤ ((Finset.range N).filter c).card) {m : ℕ}
    (hall : ∀ k, k < N → c k → k = m) : False := by
  have hle : ((Finset.range N).filter c).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    rw [Finset.mem_filter, Finset.mem_range] at hx hy
    rw [hall x hx.1 hx.2, hall y hy.1 hy.2]
  omega

/-- At least two `Y`-complete vertices on `p` give at least two indices satisfying `YIdx`. -/
private theorem two_le_yIdx_card [Finite V] {G : SimpleGraph V} {Y : Set V}
    {p : List V} {p₁ : V} [DecidablePred (YIdx G Y p)]
    (h2 : 2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard) :
    2 ≤ ((Finset.range p.length).filter (YIdx G Y p)).card := by
  have := Fintype.ofFinite V
  have h1 : 1 < {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard := by omega
  obtain ⟨u, hu, -⟩ := Set.exists_ne_of_one_lt_ncard h1 p₁
  obtain ⟨v, hv, hvu⟩ := Set.exists_ne_of_one_lt_ncard h1 u
  obtain ⟨ku, hku, hkueq⟩ := List.getElem_of_mem hu.1
  obtain ⟨kv, hkv, hkveq⟩ := List.getElem_of_mem hv.1
  refine Nat.lt_iff_add_one_le.mp (Finset.one_lt_card.mpr ⟨kv, ?_, ku, ?_, ?_⟩)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkv, ⟨hkv, by rw [hkveq]; exact hv.2⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hku, ⟨hku, by rw [hkueq]; exact hu.2⟩⟩
  · rintro rfl; exact hvu (hkveq.symm.trans hkueq)

/-- Parity of consecutive `YIdx` pairs in terms of the two endpoints of `p`. -/
private theorem yIdx_pair_count_parity [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (hev : Even (pathLength p))
    [DecidablePred (YIdx G Y p)]
    (h2' : 2 ≤ ((Finset.range p.length).filter (YIdx G Y p)).card) :
    ((Finset.range (p.length - 1)).filter
        (fun k => YIdx G Y p k ∧ YIdx G Y p (k + 1))).card % 2 =
      ((if YIdx G Y p 0 then 1 else 0) + (if YIdx G Y p (p.length - 1) then 1 else 0)) % 2 := by
  have := Fintype.ofFinite V
  classical
  have h0lt : 0 < p.length := by omega
  have hLlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpL : p[p.length - 1]'hLlt = pₙ := getElem_last_of_getLast? hlast h0lt
  refine line_count_parity p.length hn (YIdx G Y p) (by rw [pathLength.eq_1] at hev; exact hev)
    h2' ?_ ?_ ?_
  · intro i j hij hjN hnone hci hcj
    refine line_even_of_both_ends_YComplete G hG5 X Y hXY hXa hYa hcompl
      p p₁ pₙ hp hpXY hn hhead hlast hXuniq i j hij (by omega)
      (fun k hk hik hkj hck => hnone k hik hkj ⟨hk, hck⟩) hci.2 hcj.2
  · intro j hj2 hjN hnone hc0 hcj
    by_cases hjE : j = p.length - 1
    · exfalso
      refine second_witness h2' (m := j) fun k hk hck => by
        by_contra hkj
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hc0 hck
        · exact hnone k hkpos (by omega) hck
    refine line_odd_of_first_end_not_YComplete G hG5 X Y hXY hXa hYa hcompl
      p p₁ pₙ hp hpXY hn hhead hlast hXuniq j hj2 (by omega)
      (fun k hk hk0 hkj hck => hnone k hk0 hkj ⟨hk, hck⟩) hcj.2
      (fun hcon => hc0 ⟨h0lt, hp0.symm ▸ hcon⟩) ?_
    by_contra hcon; push Not at hcon
    refine second_witness h2' (m := j) fun k hk hck => by
      by_contra hkj
      rcases Nat.lt_or_ge k j with hlt | hge
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hc0 hck
        · exact hnone k hkpos hlt hck
      · exact hcon k hk (by omega) hck.2
  · intro i hipos hiN hnone hci hcN
    refine line_odd_of_last_end_not_YComplete G hG5 X Y hXY
      hXa hYa hcompl p p₁ pₙ hp hn hhead hlast hXuniq i hipos hiN
      (fun k hk hik hkL hck => hnone k hik hkL ⟨hk, hck⟩) hci.2
      (fun hcon => hcN ⟨hLlt, hpL.symm ▸ hcon⟩) ?_
    by_contra hcon; push Not at hcon
    refine second_witness h2' (m := i) fun k hk hck => by
      by_contra hki
      rcases Nat.lt_or_ge k i with hlt | hge
      · exact hcon k hk hlt hck.2
      · rcases Nat.lt_or_ge k (p.length - 1) with hlt2 | hge2
        · exact hnone k (by omega) hlt2 hck
        · exact hcN ((by omega : k = p.length - 1) ▸ hck)

/-! ## Parity of the `Y`-complete edge count -/

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other. Let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` with `n ≥ 5` whose only `X`-complete vertices are
`p₁` and `pₙ`. Suppose `P` has even length and at least two `Y`-complete vertices. Then the number
of `Y`-complete edges of `P` has the same parity as the number of `Y`-complete vertices among `p₁`
and `pₙ`. -/
theorem completeEdge_count_parity [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X Y : Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ)))
    (hev : Even (pathLength p))
    (h2 : 2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard) :
    {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard % 2 =
      {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y}.ncard % 2 := by
  have := Fintype.ofFinite V
  classical
  have h0lt : 0 < p.length := by omega
  have hLlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpL : p[p.length - 1]'hLlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hne : p₁ ≠ pₙ := by
    rw [← hp0, ← hpL]; exact path_ne_of_ne_index hp h0lt hLlt (by omega)
  have key := yIdx_pair_count_parity G hG5 X Y hXY hXa hYa hcompl p p₁ pₙ hp hpXY hn
    hhead hlast hXuniq hev (two_le_yIdx_card (p₁ := p₁) h2)
  have hLHS : {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G Y u v}
      = yEdges G Y p := rfl
  have hidx : completeEdgeIndices G Y p
      = ↑((Finset.range (p.length - 1)).filter
          (fun k => YIdx G Y p k ∧ YIdx G Y p (k + 1))) := by
    ext k
    simp only [completeEdgeIndices, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    exact ⟨fun ⟨hk, hk1, hk2⟩ => ⟨by omega, ⟨by omega, hk1⟩, ⟨hk, hk2⟩⟩,
      fun ⟨_, ⟨_, hk1⟩, ⟨hk2, hk3⟩⟩ => ⟨hk2, hk1, hk3⟩⟩
  rw [hLHS, ncard_yEdges_eq_ncard_completeEdgeIndices hp, hidx, Set.ncard_coe_finset, key,
    ncard_complete_ends hne]
  have e0 : YIdx G Y p 0 ↔ VertexComplete G p₁ Y := by rw [yIdx_iff h0lt, hp0]
  have eL : YIdx G Y p (p.length - 1) ↔ VertexComplete G pₙ Y := by rw [yIdx_iff hLlt, hpL]
  by_cases hA : VertexComplete G p₁ Y <;> by_cases hB : VertexComplete G pₙ Y <;>
    simp [e0, eL, hA, hB]

end PaperLib.PerfectGraph
