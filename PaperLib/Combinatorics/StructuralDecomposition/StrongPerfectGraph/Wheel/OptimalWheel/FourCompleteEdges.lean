/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Segment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteRuns
import Mathlib.Tactic.TypeStar

/-!
# A rim with exactly four complete edges

For a hole `C`, the `m`-th cyclic edge joins the vertices at positions `m` and `m + 1` modulo `|C|`,
and `cycCount G Y C k` counts the `Y`-complete edges among the first `k` cyclic edges. Suppose the
rim of a wheel that is not an odd wheel has exactly four `Y`-complete edges. Every maximal run of
`Y`-complete positions has odd length, so it carries an even number of edges. This file shows that a
run through a `Y`-complete edge has three or five positions. With three positions there are two
separate runs, and with five there is one.

## Main results

* `run_length_eq_three_or_five`: three or five positions

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-! ### `CycEdge` only sees the position modulo the length -/

/-- `CycEdge` depends only on the cyclic position. -/
private theorem cycEdge_mod (m : ℕ) :
    CycEdge G Y C (m % C.length) ↔ CycEdge G Y C m := by
  have e1 : m % C.length % C.length = m % C.length := Nat.mod_mod_of_dvd _ dvd_rfl
  have e2 : (m % C.length + 1) % C.length = (m + 1) % C.length := Nat.mod_add_mod m C.length 1
  unfold CycEdge
  rw [e1, e2]

/-- Two positions congruent mod `C.length` carry the same `CycEdge` status. -/
theorem cycEdge_congr {a b : ℕ} (h : a % C.length = b % C.length) :
    CycEdge G Y C a ↔ CycEdge G Y C b := by
  rw [← cycEdge_mod a, ← cycEdge_mod b, h]

/-! ### Reading the count -/

/-- The `Y`-complete edge count of the rim, as the cardinality of a `Finset` of positions. -/
theorem yEdgeCount_eq_card (hC : IsHoleList G C) :
    yEdgeCount G Y C = cycCount G Y C C.length := by
  rw [yEdgeCount, ncard_yEdges_eq_cycCount hC]

/-- A rim carrying at least one `Y`-complete edge has one at an explicit position `< C.length`. -/
theorem exists_cycEdge (hC : IsHoleList G C)
    (hpos : 0 < yEdgeCount G Y C) :
    ∃ m : ℕ, m < C.length ∧ CycEdge G Y C m := by
  classical
  rw [yEdgeCount_eq_card hC, cycCount] at hpos
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_range] at hm
  exact ⟨m, hm.1, hm.2⟩

/-- If every position of the rim were `Y`-complete then every edge would be `Y`-complete, so
the count would be `C.length`.  Hence a rim of length `≥ 6` with exactly four `Y`-complete
edges has a position that is not `Y`-complete. -/
theorem exists_not_cycVert (hC : IsHoleList G C) (hlen : 6 ≤ C.length)
    (h4 : yEdgeCount G Y C = 4) :
    ∃ j : ℕ, ¬ CycVert G Y C j := by
  classical
  by_contra hcon
  push Not at hcon
  rw [yEdgeCount_eq_card hC, cycCount] at h4
  have hfilter : (Finset.range C.length).filter (fun m => CycEdge G Y C m)
      = Finset.range C.length := by
    refine Finset.filter_true_of_mem ?_
    intro m _
    exact (cycEdge_iff hC).mpr ⟨hcon m, hcon (m + 1)⟩
  rw [hfilter, Finset.card_range] at h4
  omega

/-! ### A run caps the count -/

/-- **A run of `L` `Y`-complete positions carries `L − 1` distinct `Y`-complete edges.**  Hence
its length is bounded by the total count. -/
private theorem run_edges_le (hC : IsHoleList G C) {k L : ℕ} (hL : L + 1 ≤ C.length)
    (hall : ∀ t < L, CycVert G Y C (k + t)) :
    L - 1 ≤ yEdgeCount G Y C := by
  classical
  have hn : 0 < C.length := by have := hC.1; omega
  rw [yEdgeCount_eq_card hC, cycCount]
  -- the `L - 1` positions `k, …, k + L - 2`, reduced mod `C.length`, are distinct and all
  -- carry a `Y`-complete edge
  have hsub : ((Finset.range (L - 1)).image (fun t => (k + t) % C.length))
      ⊆ (Finset.range C.length).filter (fun m => CycEdge G Y C m) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    refine (cycEdge_mod _).mpr ?_
    exact cycEdge_of_run hC hall (by omega)
  have hinj : Set.InjOn (fun t => (k + t) % C.length) (Finset.range (L - 1)) := by
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have h1 : (k + a) ≡ (k + b) [MOD C.length] := hab
    have h2 : a ≡ b [MOD C.length] := Nat.ModEq.add_left_cancel' k h1
    have ha' : a < C.length := by omega
    have hb' : b < C.length := by omega
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
  calc L - 1 = ((Finset.range (L - 1)).image (fun t => (k + t) % C.length)).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-! ### The run through a `Y`-complete edge -/

/-- The maximal run through a `Y`-complete edge has at least two positions, and therefore at least
three because its length is odd. -/
private theorem run_length_ge_three (hC : IsHoleList G C) {k L : ℕ}
    (hodd : L % 2 = 1) (hnext : ¬ CycVert G Y C (k + L))
    {t₀ : ℕ} (ht₀ : t₀ < L) (hedge : CycEdge G Y C (k + t₀)) :
    3 ≤ L := by
  have hsucc : CycVert G Y C (k + t₀ + 1) := cycVert_succ_of_cycEdge hC hedge
  have ht₀L : t₀ + 1 < L := by
    rcases Nat.lt_or_ge (t₀ + 1) L with h | h
    · exact h
    · exfalso
      have heq : t₀ + 1 = L := by omega
      exact hnext ((cycVert_congr (by rw [show k + t₀ + 1 = k + L by omega])).mp hsucc)
  omega

/-- If the rim has exactly four `Y`-complete edges, then a maximal run of `Y`-complete positions of
odd length `L`, with `L + 1 ≤ |C|`, that contains a `Y`-complete edge has `L = 3` or `L = 5`. -/
theorem run_length_eq_three_or_five (hC : IsHoleList G C)
    (h4 : yEdgeCount G Y C = 4)
    {k L : ℕ} (hL : L + 1 ≤ C.length) (hodd : L % 2 = 1)
    (hall : ∀ t < L, CycVert G Y C (k + t))
    (hnext : ¬ CycVert G Y C (k + L))
    {t₀ : ℕ} (ht₀ : t₀ < L) (hedge : CycEdge G Y C (k + t₀)) :
    L = 3 ∨ L = 5 := by
  have h3 := run_length_ge_three hC hodd hnext ht₀ hedge
  have hle := run_edges_le (Y := Y) hC hL hall
  rw [h4] at hle
  omega

end PaperLib.PerfectGraph
