/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Wheel parity

Let `C` be a hole with an even number of `Y`-complete edges, for example the rim of a wheel. Then
the vertices of `C` can be coloured with two colours so that the two ends of a rim edge have
different colours exactly when the edge is `Y`-complete: walk around the hole and change the colour
at every `Y`-complete edge. So the number of `Y`-complete edges of a path of the rim is even exactly
when its two ends have the same colour. In particular it does not matter which of the two paths
between two rim vertices is used to compare their wheel parity.

Several results on wheels start from a vertex off the wheel that has two rim neighbours of opposite
wheel parity. This file also gives a name to this situation.

## Main definitions

* `IsParityColouring`: a colouring with two colours that changes at the complete edges of a hole
* `SeesOppositeParity`: a vertex off the wheel with two rim neighbours of opposite wheel parity

## Main results

* `IsParityColouring.ne_iff_odd`: the colours of the two ends of a rim path
* `IsParityColouring.opposite_iff`: different colours mean opposite wheel parity
* `IsHoleList.exists_parity_colouring`: a hole with an even number of complete edges has a parity
  colouring
* `IsHoleList.oppositeWheelParity_iff_odd`: every path of the rim between two vertices tells their
  wheel parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C P : List V} {Y : Set V} {u v : V}

/-- Having the same wheel parity is symmetric. -/
theorem SameWheelParity.symm (h : SameWheelParity G C Y u v) : SameWheelParity G C Y v u := by
  obtain ⟨hne, hu, hv, P, hP, hPC, heven⟩ := h
  refine ⟨hne.symm, hv, hu, P.reverse, hP.reverse,
    fun x hx => hPC x (List.mem_reverse.mp hx), ?_⟩
  simpa only [listCompleteEdges, List.mem_reverse] using heven

/-- Having opposite wheel parity is symmetric. -/
theorem OppositeWheelParity.symm (h : OppositeWheelParity G C Y u v) :
    OppositeWheelParity G C Y v u :=
  ⟨h.ne.symm, h.right_mem, h.left_mem, fun hs => h.not_same hs.symm⟩

/-- A colouring `π` of the vertices with the colours `0` and `1` is a *parity colouring* of the hole
`C` for `Y` if the two ends of an edge of `C` have different colours exactly when the edge is
`Y`-complete. -/
structure IsParityColouring (G : SimpleGraph V) (C : List V) (Y : Set V) (π : V → ℕ) : Prop where
  /-- The colours are `0` and `1`. -/
  lt_two (x : V) : π x < 2
  /-- The colour changes exactly at the `Y`-complete edges. -/
  edge_iff : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (π x ≠ π y ↔ EdgeComplete G Y x y)

namespace IsParityColouring

variable {π : V → ℕ} (hπ : IsParityColouring G C Y π)
include hπ

/-- The two ends of a path in `C` have different colours in a parity colouring exactly when the path
has an odd number of `Y`-complete edges. -/
theorem ne_iff_odd (hP : IsPathFrom G P u v) (hPC : ∀ x ∈ P, x ∈ C) :
    π u ≠ π v ↔ Odd (listCompleteEdges G Y P).ncard := by
  induction P generalizing u with
  | nil => exact absurd rfl hP.ne_nil
  | cons a P ih =>
    obtain rfl : a = u := Option.some_injective _ hP.head?_eq
    rcases P with - | ⟨b, P⟩
    · obtain rfl : a = v := Option.some_injective _ hP.getLast?_eq
      simp [listCompleteEdges_eq_empty_of_unique (G := G) (X := Y) (l := [a]) (a := a) (by simp)]
    · have hab : G.Adj a b := hP.isPathList.adj_succ (i := 0) (by simp)
      have hQ : IsPathFrom G (b :: P) b v :=
        ⟨hP.isPathList.tail (by simp), rfl, by simpa using hP.getLast?_eq⟩
      have h1 := ih hQ fun x hx => hPC x (List.mem_cons_of_mem _ hx)
      have h2 := hP.isPathList.even_ncard_listCompleteEdges_cons_cons (X := Y)
      have := hπ.lt_two a; have := hπ.lt_two b; have := hπ.lt_two v
      rw [← hπ.edge_iff a (hPC a (by simp)) b (hPC b (by simp)) hab, Nat.even_iff,
        Nat.even_iff] at h2
      rw [Nat.odd_iff] at h1 ⊢
      omega

/-- Two vertices of a hole `C` have opposite wheel parity exactly when they have different colours
in a parity colouring. -/
theorem opposite_iff (hC : IsHoleList G C) (hu : u ∈ C) (hv : v ∈ C) :
    OppositeWheelParity G C Y u v ↔ π u ≠ π v := by
  refine ⟨fun h => ?_, fun h => ⟨fun he => h (he ▸ rfl), hu, hv, fun hs => ?_⟩⟩
  · obtain ⟨P, hP, hPC⟩ := hC.exists_path_of_mem hu hv
    exact (hπ.ne_iff_odd hP hPC).mpr (Nat.not_even_iff_odd.mp fun he =>
      h.not_same ⟨h.ne, hu, hv, P, hP, hPC, he⟩)
  · obtain ⟨P, hP, hPC, he⟩ := hs.exists_path
    exact Nat.not_odd_iff_even.mpr he ((hπ.ne_iff_odd hP hPC).mp h)

/-- Two vertices whose colours both differ from the colour of `z` have the same colour. -/
theorem eq_of_ne {z : V} (hu : π u ≠ π z) (hv : π v ≠ π z) : π u = π v := by
  have := hπ.lt_two u; have := hπ.lt_two v; have := hπ.lt_two z
  omega

end IsParityColouring

/-- The edge of the hole `C` from its `i`-th vertex to the next one is `Y`-complete. -/
private def IsCompleteStep (G : SimpleGraph V) (Y : Set V) (C : List V) (i : ℕ) : Prop :=
  ∃ h : i < C.length, EdgeComplete G Y C[i]
    (C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h)))

/-- Going once around a hole counts each of its `Y`-complete edges once. -/
private theorem count_isCompleteStep (hC : IsHoleList G C) [DecidablePred (IsCompleteStep G Y C)] :
    Nat.count (IsCompleteStep G Y C) C.length = (listCompleteEdges G Y C).ncard := by
  have h4 := hC.four_le_length
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
  have hmem : ∀ i, i ∈ ((Finset.range C.length).filter (IsCompleteStep G Y C) : Set ℕ) →
      IsCompleteStep G Y C i := fun i hi => (Finset.mem_filter.mp hi).2
  refine Set.ncard_congr (fun i hi => s(C[i]'(hmem i hi).1, C[(i + 1) % C.length]'(Nat.mod_lt _
    (by omega)))) (fun i hi => ?_) (fun i j hi hj hij => ?_) ?_
  · exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, rfl, (hmem i hi).2⟩
  · have hi' := (hmem i hi).1
    have hj' := (hmem j hj).1
    rcases Sym2.eq_iff.mp hij with ⟨h, -⟩ | ⟨h, h'⟩
    · exact hC.nodup.getElem_inj_iff.mp h
    · have h := hC.nodup.getElem_inj_iff.mp h
      have h' := hC.nodup.getElem_inj_iff.mp h'
      rw [succ_mod_eq hj'] at h
      rw [succ_mod_eq hi'] at h'
      split_ifs at h h' <;> omega
  · rintro _ ⟨x, hx, y, hy, rfl, hE⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rcases (hC.adj_iff hi hj).mp hE.1 with rfl | rfl
    · exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hE⟩), rfl⟩
    · exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hE.symm⟩),
        Sym2.eq_swap⟩

/-- A hole with an even number of `Y`-complete edges has a parity colouring for `Y`. -/
theorem IsHoleList.exists_parity_colouring (hC : IsHoleList G C)
    (heven : Even (listCompleteEdges G Y C).ncard) : ∃ π, IsParityColouring G C Y π := by
  classical
  refine ⟨fun x => Nat.count (IsCompleteStep G Y C) (C.idxOf x) % 2,
    fun x => Nat.mod_lt _ Nat.two_pos, fun x hx y hy hxy => ?_⟩
  -- a step to the next vertex changes the parity exactly at a `Y`-complete edge
  have hstep : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length), j = (i + 1) % C.length →
      (Nat.count (IsCompleteStep G Y C) i % 2 ≠ Nat.count (IsCompleteStep G Y C) j % 2 ↔
        EdgeComplete G Y C[i] C[j]) := by
    rintro i j hi hj rfl
    have hwrap : Nat.count (IsCompleteStep G Y C) ((i + 1) % C.length) % 2 =
        Nat.count (IsCompleteStep G Y C) (i + 1) % 2 := by
      rw [succ_mod_eq hi]
      split_ifs with h
      · rw [h, count_isCompleteStep hC, Nat.count_zero, Nat.even_iff.mp heven]
      · rfl
    have hiff : IsCompleteStep G Y C i ↔ EdgeComplete G Y C[i] (C[(i + 1) % C.length]'hj) :=
      ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    rw [hwrap, Nat.count_succ, ← hiff]
    split_ifs with h <;> simp only [h, iff_true, iff_false] <;> omega
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  simp only [hC.nodup.idxOf_getElem]
  rcases (hC.adj_iff hi hj).mp hxy with h | h
  · exact hstep hi hj h
  · exact ne_comm.trans ((hstep hj hi h).trans ⟨EdgeComplete.symm, EdgeComplete.symm⟩)

/-- Let `C` be a hole with an even number of `Y`-complete edges. Then two vertices of `C` have
opposite wheel parity exactly when some, equivalently every, path of the rim between them has an odd
number of `Y`-complete edges. -/
theorem IsHoleList.oppositeWheelParity_iff_odd (hC : IsHoleList G C)
    (heven : Even (listCompleteEdges G Y C).ncard) (hP : IsPathFrom G P u v)
    (hPC : ∀ x ∈ P, x ∈ C) :
    OppositeWheelParity G C Y u v ↔ Odd (listCompleteEdges G Y P).ncard := by
  obtain ⟨π, hπ⟩ := hC.exists_parity_colouring heven
  obtain ⟨hu, hv⟩ := hP.ends_mem
  exact (hπ.opposite_iff hC (hPC u hu) (hPC v hv)).trans (hπ.ne_iff_odd hP hPC)

/-- The vertex `v` is off the rim `C` and not in the hub `Y`, it is not `Y`-complete, and it is
adjacent to the rim vertices `a` and `b`, which have opposite wheel parity. -/
structure SeesOppositeParity (G : SimpleGraph V) (C : List V) (Y : Set V) (v a b : V) : Prop
    extends OppositeWheelParity G C Y a b where
  /-- The vertex `v` is not on the rim. -/
  notMem_rim : v ∉ C
  /-- The vertex `v` is not in the hub. -/
  notMem_hub : v ∉ Y
  /-- The vertex `v` is not `Y`-complete. -/
  not_vertexComplete : ¬ VertexComplete G v Y
  /-- The vertex `v` is adjacent to `a`. -/
  adj_left : G.Adj v a
  /-- The vertex `v` is adjacent to `b`. -/
  adj_right : G.Adj v b

/-! ### Examples -/

section Examples

/-- The hole `0, 1, 2, 3, 4, 5`, the vertex `6` adjacent to `0`, `1` and `2`, and the vertex `7`
adjacent to `0` and `1`. -/
private def parityWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 6 ∧ b.val < 6 ∧ b.val = (a.val + 1) % 6) ∨ (a = 6 ∧ b.val < 3) ∨ (a = 7 ∧ b.val < 2)

private instance : DecidableRel parityWitness.Adj := fun a b => by
  unfold parityWitness; infer_instance

private theorem isParityColouring_parityWitness : IsParityColouring parityWitness
    [0, 1, 2, 3, 4, 5] {6} (fun x => if x = 1 then 1 else 0) where
  lt_two := by decide
  edge_iff := by
    simp only [EdgeComplete, vertexComplete_singleton]
    decide

/-- The complete edges `01` and `12` meet in `1`. So the colouring in which only `1` has the colour
`1` is a parity colouring. -/
example : IsParityColouring parityWitness [0, 1, 2, 3, 4, 5] {6}
    (fun x => if x = 1 then 1 else 0) := isParityColouring_parityWitness

/-- The vertex `7` is adjacent to `0` and `1`, which have different colours. -/
example : SeesOppositeParity parityWitness [0, 1, 2, 3, 4, 5] {6} 7 0 1 where
  toOppositeWheelParity := by
    refine (isParityColouring_parityWitness.opposite_iff ⟨by decide, by decide, ?_⟩ (by decide)
      (by decide)).mpr (by decide)
    intro i j hi hj
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  notMem_rim := by decide
  notMem_hub := by decide
  not_vertexComplete := by
    rw [vertexComplete_singleton]
    decide
  adj_left := by decide
  adj_right := by decide

end Examples

end PaperLib.PerfectGraph
