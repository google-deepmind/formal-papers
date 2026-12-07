/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarReduce

import PaperLib.Topology.Path.Arc

/-!
# Outer Two-Cut Separating Sets and Subdivided Two-Cut Circuit Graphs

This module defines `(v, e)`-separating `2`-cuts on outer cycles of circuit graphs and proves
that subdividing the virtual edge of a `2`-cut preserves the circuit-graph structure:

* `PaperLib.PlanarHamiltonian.IsVESeparatingSet`: a `2`-vertex outer separator `{x, y} ⊆ C`
  splitting the outer cycle `C` into paths `pL` (containing `e`) and `pR` (containing `v`), with
  side `V₂` containing `pL` and complementary side `twoCutSideOne V₂ x y = V₂ᶜ ∪ {x, y}`
  containing at least one vertex besides `v, x, y`.
* `PaperLib.PlanarHamiltonian.twoCutSideOne`: the complementary side `V₂ᶜ ∪ {x, y}` of a
  `2`-vertex separation.
* `PaperLib.PlanarHamiltonian.exists_min_isVESeparatingSet`: extraction of a `(v, e)`-separating
  set minimizing `V₂.ncard`.
* `PaperLib.PlanarHamiltonian.subdivideTwoCutGraph` and
  `PaperLib.PlanarHamiltonian.twoCutSubdivide_circuit`: given a `(v, e)`-separating set with
  `v ∉ {x, y}`, subdividing the virtual edge `s(x, y)` of `G₂'` at `v ∈ pR \ {x, y}` yields a
  strictly smaller circuit graph on `insert v V₂ ⊆ V` whose outer cycle traces `cycleCurve ν γ C`.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007.
-/

public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

/-! ### 1. `(v, e)`-Separating Sets and Minimality -/

section VESeparatingSet

variable {V : Type*}

/-- A `(v, e)`-separating set of a circuit graph `(G, C)` relative to `v ∈ C` and
`e ∈ cycleEdgeSet C`: two distinct outer vertices `x, y ∈ C` splitting `C` into paths `pL`
(containing `e`) and `pR` (containing `v`), both of support length at least `3`, together with a
vertex set `V₂` containing `pL.support` and closed under `G`-adjacency outside `{x, y}` such that
the complementary side `twoCutSideOne V₂ x y = V₂ᶜ ∪ {x, y}` contains a vertex outside
`{v, x, y}`. -/
structure IsVESeparatingSet (G : SimpleGraph V) (C : List V) (v : V) (e : Sym2 V)
    (x y : V) (pL pR : G.Walk x y) (V₂ : Set V) : Prop where
  ne : x ≠ y
  left_mem_cycle : x ∈ C
  right_mem_cycle : y ∈ C
  isPath_left : pL.IsPath
  isPath_right : pR.IsPath
  inter_support_eq : ∀ z, z ∈ pL.support → z ∈ pR.support → z = x ∨ z = y
  mem_cycleEdgeSet_iff : ∀ e' : Sym2 V, e' ∈ cycleEdgeSet C ↔ e' ∈ pL.edges ∨ e' ∈ pR.edges
  disjoint_edges : ∀ e' : Sym2 V, e' ∈ pL.edges → e' ∉ pR.edges
  edge_mem_left : e ∈ pL.edges
  vertex_mem_right : v ∈ pR.support
  three_le_left_support_length : 3 ≤ pL.support.length
  three_le_right_support_length : 3 ≤ pR.support.length
  left_support_subset : ∀ z ∈ pL.support, z ∈ V₂
  right_support_inter : ∀ z ∈ pR.support, z ∈ V₂ → z = x ∨ z = y
  closed_of_ne : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂
  exists_notMem_ne : ∃ w : V, w ∉ V₂ ∧ w ≠ v

/-- The complementary side `V₁ = V₂ᶜ ∪ {x, y}` of a `2`-vertex separation with side `V₂` and
boundary `{x, y}`. -/
def twoCutSideOne (V₂ : Set V) (x y : V) : Set V :=
  V₂ᶜ ∪ ({x, y} : Set V)

/-- Membership in `twoCutSideOne V₂ x y` is equivalent to lying outside `V₂` or being `x` or
`y`. -/
@[simp, grind =]
lemma mem_twoCutSideOne_iff {V₂ : Set V} {x y z : V} :
    z ∈ twoCutSideOne V₂ x y ↔ z ∉ V₂ ∨ z = x ∨ z = y := Iff.rfl

/-- The first separator vertex `x` belongs to `twoCutSideOne V₂ x y`. -/
lemma left_mem_twoCutSideOne {V₂ : Set V} {x y : V} : x ∈ twoCutSideOne V₂ x y :=
  Or.inr (Or.inl rfl)

/-- The second separator vertex `y` belongs to `twoCutSideOne V₂ x y`. -/
lemma right_mem_twoCutSideOne {V₂ : Set V} {x y : V} : y ∈ twoCutSideOne V₂ x y :=
  Or.inr (Or.inr rfl)

/-- The first separator vertex `x` belongs to `V₂`. -/
lemma IsVESeparatingSet.left_mem_sideTwo {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : x ∈ V₂ :=
  h.left_support_subset x pL.start_mem_support

/-- The second separator vertex `y` belongs to `V₂`. -/
lemma IsVESeparatingSet.right_mem_sideTwo {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : y ∈ V₂ :=
  h.left_support_subset y pL.end_mem_support

/-- Every vertex lies in either `twoCutSideOne V₂ x y` or `V₂`. -/
lemma mem_twoCutSideOne_or_mem (V₂ : Set V) (x y z : V) :
    z ∈ twoCutSideOne V₂ x y ∨ z ∈ V₂ := by
  by_cases hz : z ∈ V₂
  · exact Or.inr hz
  · exact Or.inl (mem_twoCutSideOne_iff.mpr (Or.inl hz))

/-- Any vertex lying in both `twoCutSideOne V₂ x y` and `V₂` is either `x` or `y`. -/
lemma eq_left_or_eq_right_of_mem_twoCutSideOne {V₂ : Set V} {x y z : V}
    (hz1 : z ∈ twoCutSideOne V₂ x y) (hz2 : z ∈ V₂) : z = x ∨ z = y :=
  (mem_twoCutSideOne_iff.mp hz1).resolve_left (not_not.mpr hz2)

/-- The complementary side `twoCutSideOne V₂ x y` is closed under `G`-adjacency away from
`{x, y}`. -/
lemma IsVESeparatingSet.closed_sideOne_of_ne {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∀ z ∈ twoCutSideOne V₂ x y, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w →
      w ∈ twoCutSideOne V₂ x y := by
  intro z hz1 hzx hzy w hzw
  have hz_not2 : z ∉ V₂ := fun hz2 ↦ (eq_left_or_eq_right_of_mem_twoCutSideOne hz1 hz2).elim hzx hzy
  by_contra hw1
  have hw2 : w ∈ V₂ := (mem_twoCutSideOne_or_mem V₂ x y w).resolve_left hw1
  have hwx : w ≠ x := fun hEq ↦ hw1 (hEq ▸ left_mem_twoCutSideOne)
  have hwy : w ≠ y := fun hEq ↦ hw1 (hEq ▸ right_mem_twoCutSideOne)
  exact hz_not2 (h.closed_of_ne w hw2 hwx hwy z hzw.symm)

/-- The outer arc `pR` lies entirely in `twoCutSideOne V₂ x y`. -/
lemma IsVESeparatingSet.right_support_subset_sideOne {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∀ z ∈ pR.support, z ∈ twoCutSideOne V₂ x y := fun z hz ↦ by
  by_cases hz2 : z ∈ V₂
  · exact mem_twoCutSideOne_iff.mpr (Or.inr (h.right_support_inter z hz hz2))
  · exact mem_twoCutSideOne_iff.mpr (Or.inl hz2)

/-- The outer arc `pL` meets `twoCutSideOne V₂ x y` only at `{x, y}`. -/
lemma IsVESeparatingSet.left_support_inter_sideOne {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∀ z ∈ pL.support, z ∈ twoCutSideOne V₂ x y → z = x ∨ z = y := fun z hzL hz1 ↦
  eq_left_or_eq_right_of_mem_twoCutSideOne hz1 (h.left_support_subset z hzL)

/-- Every simple path of support length at least `3` has an internal vertex distinct from both
endpoints. -/
private lemma exists_internal_of_isPath_three_le {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hxy : x ≠ y) (hp : p.IsPath) (hlen : 3 ≤ p.support.length) :
    ∃ z ∈ p.support, z ≠ x ∧ z ≠ y := by
  cases hp0 : p with
  | nil => exact (hxy rfl).elim
  | @cons _ w _ _ q =>
    cases q with
    | nil => rw [hp0] at hlen; simp only [Walk.support_cons, Walk.support_nil, List.length_cons,
        List.length_nil] at hlen; omega
    | cons _ q' =>
      have hnd := hp.support_nodup
      rw [hp0, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
      obtain ⟨hx_not, hw_not, _⟩ := hnd
      refine ⟨w, List.mem_cons_of_mem _ List.mem_cons_self,
        fun hEq ↦ hx_not (hEq ▸ List.mem_cons_self),
        fun hEq ↦ hw_not (hEq ▸ q'.end_mem_support)⟩

/-- The outer arc `pL` contains an internal vertex distinct from `x` and `y`. -/
lemma IsVESeparatingSet.exists_internal_pL {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∃ z ∈ pL.support, z ≠ x ∧ z ≠ y :=
  exists_internal_of_isPath_three_le h.ne h.isPath_left h.three_le_left_support_length

/-- The outer arc `pR` contains an internal vertex distinct from `x` and `y`. -/
lemma IsVESeparatingSet.exists_internal_pR {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∃ z ∈ pR.support, z ≠ x ∧ z ≠ y :=
  exists_internal_of_isPath_three_le h.ne h.isPath_right h.three_le_right_support_length

/-- The complementary side `twoCutSideOne V₂ x y` is strictly smaller than `V`. -/
lemma IsVESeparatingSet.card_sideOne_lt [Finite V] {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    Nat.card (twoCutSideOne V₂ x y) < Nat.card V := by
  obtain ⟨z, hzL, hzx, hzy⟩ := h.exists_internal_pL
  have hsub : twoCutSideOne V₂ x y ⊂ (Set.univ : Set V) :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ by
      have hz1 : z ∈ twoCutSideOne V₂ x y := hEq.symm ▸ Set.mem_univ z
      exact (h.left_support_inter_sideOne z hzL hz1).elim hzx hzy⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

/-- The side `V₂` is strictly smaller than `V`. -/
lemma IsVESeparatingSet.card_V2_lt [Finite V] {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    Nat.card V₂ < Nat.card V := by
  obtain ⟨w, hw2, -⟩ := h.exists_notMem_ne
  have hsub : V₂ ⊂ (Set.univ : Set V) :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ hw2 (hEq.symm ▸ Set.mem_univ w)⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

/-- Inserting `v` into `V₂` still yields a strictly smaller vertex set than `V`. -/
lemma IsVESeparatingSet.card_insert_v_V2_lt [Finite V] {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    Nat.card (insert v V₂ : Set V) < Nat.card V := by
  obtain ⟨w, hw2, hwv⟩ := h.exists_notMem_ne
  have hw_not : w ∉ (insert v V₂ : Set V) := fun hm ↦ hm.elim hwv hw2
  have hsub : (insert v V₂ : Set V) ⊂ (Set.univ : Set V) :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ hw_not (hEq.symm ▸ Set.mem_univ w)⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

/-- Swapping `x` and `y` reverses `pL` and `pR` and preserves `IsVESeparatingSet` with the exact
same `V₂`. -/
lemma IsVESeparatingSet.swap {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    IsVESeparatingSet G C v e y x pL.reverse pR.reverse V₂ where
  ne := h.ne.symm
  left_mem_cycle := h.right_mem_cycle
  right_mem_cycle := h.left_mem_cycle
  isPath_left := h.isPath_left.reverse
  isPath_right := h.isPath_right.reverse
  inter_support_eq z hzL hzR := by
    rw [Walk.support_reverse, List.mem_reverse] at hzL hzR
    exact (h.inter_support_eq z hzL hzR).symm
  mem_cycleEdgeSet_iff e' := by
    simp only [Walk.edges_reverse, List.mem_reverse, h.mem_cycleEdgeSet_iff]
  disjoint_edges e' := by
    simp only [Walk.edges_reverse, List.mem_reverse]; exact h.disjoint_edges e'
  edge_mem_left := by rw [Walk.edges_reverse, List.mem_reverse]; exact h.edge_mem_left
  vertex_mem_right := by rw [Walk.support_reverse, List.mem_reverse]; exact h.vertex_mem_right
  three_le_left_support_length := by
    simpa only [Walk.support_reverse, List.length_reverse] using h.three_le_left_support_length
  three_le_right_support_length := by
    simpa only [Walk.support_reverse, List.length_reverse] using h.three_le_right_support_length
  left_support_subset z hz :=
    h.left_support_subset z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)
  right_support_inter z hz hz2 :=
    (h.right_support_inter z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)
      hz2).symm
  closed_of_ne z hz2 hzy hzx := h.closed_of_ne z hz2 hzx hzy
  exists_notMem_ne := h.exists_notMem_ne

/-- Because `pL` has support length at least `3`, the chord `s(x, y)` cannot belong to
`pL.edges`. -/
lemma IsVESeparatingSet.notMem_edges_xy_pL {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : s(x, y) ∉ pL.edges := by
  intro hm
  cases hpL0 : pL with
  | nil => exact h.ne rfl
  | @cons _ w _ hxw q =>
    have hnd := h.isPath_left.support_nodup
    rw [hpL0, Walk.support_cons, List.nodup_cons] at hnd
    obtain ⟨hx_not, hq_nd⟩ := hnd
    rw [hpL0, Walk.edges_cons, List.mem_cons] at hm
    have hwy : w = y := by
      rcases hm with hEq | hmq
      · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2.symm
        · exact (hxw.ne h1).elim
      · exact (hx_not (q.fst_mem_support_of_mem_edges hmq)).elim
    subst hwy
    cases q with
    | nil =>
      have hlen := h.three_le_left_support_length
      rw [hpL0] at hlen
      simp only [Walk.support_cons, Walk.support_nil, List.length_cons, List.length_nil] at hlen
      omega
    | cons _ q' =>
      rw [Walk.support_cons, List.nodup_cons] at hq_nd
      exact hq_nd.left q'.end_mem_support

/-- Every vertex of `C ∩ V₂` lies on the outer arc `pL`. -/
lemma IsVESeparatingSet.mem_pL_of_mem_C_of_mem_V2 {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hC : IsSimpleCycle G C) (h : IsVESeparatingSet G C v e x y pL pR V₂)
    {z : V} (hzC : z ∈ C) (hz2 : z ∈ V₂) : z ∈ pL.support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzC
  have heC : s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) ∈ cycleEdgeSet C :=
    ⟨i, hi, rfl⟩
  rcases (h.mem_cycleEdgeSet_iff _).mp heC with hL | hR
  · exact pL.fst_mem_support_of_mem_edges hL
  · rcases h.right_support_inter _ (pR.fst_mem_support_of_mem_edges hR) hz2 with h1 | h2
    · exact h1 ▸ pL.start_mem_support
    · exact h2 ▸ pL.end_mem_support

/-- Every vertex of `C ∩ twoCutSideOne V₂ x y` lies on the outer arc `pR`. -/
lemma IsVESeparatingSet.mem_pR_of_mem_C_of_mem_sideOne {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hC : IsSimpleCycle G C) (h : IsVESeparatingSet G C v e x y pL pR V₂)
    {z : V} (hzC : z ∈ C) (hz1 : z ∈ twoCutSideOne V₂ x y) : z ∈ pR.support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzC
  have heC : s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) ∈ cycleEdgeSet C :=
    ⟨i, hi, rfl⟩
  rcases (h.mem_cycleEdgeSet_iff _).mp heC with hL | hR
  · rcases h.left_support_inter_sideOne _ (pL.fst_mem_support_of_mem_edges hL) hz1 with h1 | h2
    · exact h1 ▸ pR.start_mem_support
    · exact h2 ▸ pR.end_mem_support
  · exact pR.fst_mem_support_of_mem_edges hR

/-- If a `(v, e)`-separating set exists, there exists one minimizing `V₂.ncard`. -/
theorem exists_min_isVESeparatingSet {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    (hex : ∃ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V), IsVESeparatingSet G C v e x y pL pR V₂) :
    ∃ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      IsVESeparatingSet G C v e x y pL pR V₂ ∧
      ∀ (x' y' : V) (pL' pR' : G.Walk x' y') (V₂' : Set V),
        IsVESeparatingSet G C v e x' y' pL' pR' V₂' → V₂.ncard ≤ V₂'.ncard := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      IsVESeparatingSet G C v e x y pL pR V₂ ∧ V₂.ncard = m
  have hexP : ∃ m, P m := by
    obtain ⟨x, y, pL, pR, V₂, h⟩ := hex
    exact ⟨V₂.ncard, x, y, pL, pR, V₂, h, rfl⟩
  obtain ⟨x, y, pL, pR, V₂, h, hcard⟩ := Nat.find_spec hexP
  refine ⟨x, y, pL, pR, V₂, h, fun x' y' pL' pR' V₂' h' ↦ ?_⟩
  rw [hcard]
  exact Nat.find_min' hexP ⟨x', y', pL', pR', V₂', h', rfl⟩

/-- Decidable adjacency relation for `veSepWitnessGraph`: `6`-cycle `[0, 1, 2, 3, 4, 5]` with
chord `0 -- 3`. -/
private def veSepWitnessAdj (a b : Fin 6) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
  (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨ (a = 5 ∧ b = 0) ∨ (a = 0 ∧ b = 5) ∨
  (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)

private instance : DecidableRel veSepWitnessAdj := fun a b ↦ by
  unfold veSepWitnessAdj; infer_instance

/-- Concrete planar `6`-cycle with chord `0 -- 3` witnessing `IsVESeparatingSet`. -/
private def veSepWitnessGraph : SimpleGraph (Fin 6) where
  Adj := veSepWitnessAdj
  symm := ⟨by intro a b; revert a b; decide⟩
  loopless := ⟨by intro a; revert a; decide⟩

private instance : DecidableRel veSepWitnessGraph.Adj :=
  inferInstanceAs (DecidableRel veSepWitnessAdj)

/-- Concrete intended-domain witness for `IsVESeparatingSet`: on the `6`-cycle with chord `0 -- 3`,
the `2`-cut `{0, 3}` splits `C = [0, 1, 2, 3, 4, 5]` into `pL = 0 -- 1 -- 2 -- 3` (containing
`s(0, 1)`) and `pR = 0 -- 5 -- 4 -- 3` (containing `4`), with `V₂ = {0, 1, 2, 3}` and extra vertex
`5 ∉ V₂ ∪ {4}`. -/
private theorem isVESeparatingSet_witness :
    let C : List (Fin 6) := [0, 1, 2, 3, 4, 5]
    let V₂ : Set (Fin 6) := {0, 1, 2, 3}
    ∃ (pL pR : veSepWitnessGraph.Walk 0 3),
      IsVESeparatingSet veSepWitnessGraph C 4 s(0, 1) 0 3 pL pR V₂ := by
  let pL : veSepWitnessGraph.Walk 0 3 :=
    Walk.cons (by decide : veSepWitnessGraph.Adj 0 1)
      (Walk.cons (by decide : veSepWitnessGraph.Adj 1 2)
        (Walk.cons (by decide : veSepWitnessGraph.Adj 2 3) Walk.nil))
  let pR : veSepWitnessGraph.Walk 0 3 :=
    Walk.cons (by decide : veSepWitnessGraph.Adj 0 5)
      (Walk.cons (by decide : veSepWitnessGraph.Adj 5 4)
        (Walk.cons (by decide : veSepWitnessGraph.Adj 4 3) Walk.nil))
  have hpLs : pL.support = [0, 1, 2, 3] := rfl
  have hpRs : pR.support = [0, 5, 4, 3] := rfl
  have hpLe : pL.edges = [s(0, 1), s(1, 2), s(2, 3)] := rfl
  have hpRe : pR.edges = [s(0, 5), s(5, 4), s(4, 3)] := rfl
  refine ⟨pL, pR, {
    ne := by decide
    left_mem_cycle := by decide
    right_mem_cycle := by decide
    isPath_left := by rw [Walk.isPath_def, hpLs]; decide
    isPath_right := by rw [Walk.isPath_def, hpRs]; decide
    inter_support_eq := fun z hzL hzR ↦ by
      rw [hpLs] at hzL; rw [hpRs] at hzR; revert z hzL hzR; decide
    mem_cycleEdgeSet_iff := fun e' ↦ by
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hpLe, hpRe]
        have hi6 : i < 6 := hi
        interval_cases i <;>
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
            List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
      · intro he
        rw [hpLe, hpRe] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨5, by decide, Sym2.eq_swap⟩
        · exact ⟨4, by decide, Sym2.eq_swap⟩
        · exact ⟨3, by decide, Sym2.eq_swap⟩
    disjoint_edges := fun e' heL heR ↦ by
      rw [hpLe] at heL; rw [hpRe] at heR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heL heR
      rcases heL with rfl | rfl | rfl <;> rcases heR with h | h | h <;> exact absurd h (by decide)
    edge_mem_left := by rw [hpLe]; decide
    vertex_mem_right := by rw [hpRs]; decide
    three_le_left_support_length := by rw [hpLs]; decide
    three_le_right_support_length := by rw [hpRs]; decide
    left_support_subset := fun z hz ↦ by
      rw [hpLs] at hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert z hz; decide
    right_support_inter := fun z hzR hz2 ↦ by
      rw [hpRs] at hzR
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2
      revert z hzR hz2; decide
    closed_of_ne := fun z hz2 hzx hzy w hzw ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2 ⊢
      revert z w hz2 hzx hzy hzw; decide
    exists_notMem_ne := ⟨5, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
      by decide⟩ }⟩

end VESeparatingSet

/-! ### 2. Subdivided Two-Cut Circuit Graph Construction -/

section SubdivideCircuit

variable {V : Type*}

private lemma image_Ioo_symm_eq {a b : ℂ} {p : _root_.Path a b} (hp : Injective p) :
    p.symm '' Ioo (0 : I) 1 = p '' Ioo (0 : I) 1 := by
  have h1 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo
    ((_root_.Path.injective_symm_iff p).mpr hp)
  have h2 := _root_.Path.range_sdiff_endpoints_eq_image_Ioo hp
  rw [← h1, ← h2, _root_.Path.symm_range, pair_comm]

/-- Subdivided graph on `insert w₀ V₂`: keeps all edges of `G.induce V₂` and connects the vertex
`w₀` exclusively to `x` and `y`. -/
def subdivideTwoCutGraph (G : SimpleGraph V) (V₂ : Set V) (x y w₀ : V) :
    SimpleGraph (insert w₀ V₂ : Set V) where
  Adj a b :=
    (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
    (a.val = w₀ ∧ b.val ≠ w₀ ∧ (b.val = x ∨ b.val = y)) ∨
    (b.val = w₀ ∧ a.val ≠ w₀ ∧ (a.val = x ∨ a.val = y))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, hG⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, hG.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨-, -, hG⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact hG.ne rfl
    · exact h2 h1
    · exact h2 h1⟩

/-- Adjacency characterization for `subdivideTwoCutGraph G V₂ x y w₀` when `x, y ∈ V₂` and
`w₀ ∉ V₂`. -/
@[simp]
lemma subdivideTwoCutGraph_adj_iff (G : SimpleGraph V) {V₂ : Set V} {x y w₀ : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hw0 : w₀ ∉ V₂) (a b : (insert w₀ V₂ : Set V)) :
    (subdivideTwoCutGraph G V₂ x y w₀).Adj a b ↔
      (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
      (a.val = w₀ ∧ (b.val = x ∨ b.val = y)) ∨
      (b.val = w₀ ∧ (a.val = x ∨ a.val = y)) := by
  constructor
  · rintro (h | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h3⟩)
  · rintro (h | ⟨h1, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, fun hb ↦ hw0 (hb ▸ h3.elim (· ▸ hx2) (· ▸ hy2)), h3⟩)
    · exact Or.inr (Or.inr ⟨h1, fun ha ↦ hw0 (ha ▸ h3.elim (· ▸ hx2) (· ▸ hy2)), h3⟩)

/-- For a simple path `p` split at an internal vertex `c`, any vertex `z ≠ c` in `p.takeUntil c`
cannot belong to `p.dropUntil c`. -/
lemma notMem_dropUntil_of_mem_takeUntil [DecidableEq V] {G : SimpleGraph V}
    {a b c z : V} {p : G.Walk a b} (hp : p.IsPath) (hcp : c ∈ p.support) (hzc : z ≠ c)
    (hz : z ∈ (p.takeUntil c hcp).support) : z ∉ (p.dropUntil c hcp).support := by
  intro hv_drop
  have hnd : ((p.takeUntil c hcp).append (p.dropUntil c hcp)).support.Nodup := by
    rw [p.take_spec hcp]; exact hp.support_nodup
  rw [Walk.support_append] at hnd
  have hlt : (p.takeUntil c hcp).support = (p.takeUntil c hcp).support.dropLast ++ [c] :=
    (List.dropLast_append_getLast _).symm.trans (by rw [Walk.getLast_support])
  have hmem_t : z ∈ (p.takeUntil c hcp).support.dropLast := by
    rw [hlt, List.mem_append, List.mem_singleton] at hz
    exact hz.resolve_right hzc
  have hdrop_tail : z ∈ (p.dropUntil c hcp).support.tail := by
    cases hd : (p.dropUntil c hcp).support with
    | nil => exact (Walk.support_ne_nil _ hd).elim
    | cons h0 t0 =>
      have hh0 : h0 = c := by
        simpa only [hd, List.head_cons] using Walk.head_support (p.dropUntil c hcp)
      rw [hd, List.mem_cons] at hv_drop
      exact hv_drop.resolve_left (hh0 ▸ hzc)
  obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd
  exact hdisj z (List.dropLast_subset _ hmem_t) z hdrop_tail rfl

/-- Edge-arc assignment for `subdivideTwoCutGraph G V₂ x y v`: keeps `γ` on `V₂`-edges and maps
the two new edges incident to `v` onto `α₁ = walkPath γ pR1` and `α₂ = walkPath γ pR2`. -/
private noncomputable def subdivideArc {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)) {V₂ : Set V} {x y v : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hv_not2 : v ∉ V₂)
    (α₁ : _root_.Path (ν x) (ν v)) (α₂ : _root_.Path (ν v) (ν y))
    ⦃a b : (insert v V₂ : Set V)⦄ (hab : (subdivideTwoCutGraph G V₂ x y v).Adj a b) :
    _root_.Path (ν a.val) (ν b.val) :=
  open Classical in
  if h2 : a.val ∈ V₂ ∧ b.val ∈ V₂ then
    γ (((subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2 a b).mp hab).elim
      (fun h ↦ h.right.right) fun h ↦
      h.elim (fun h1 ↦ (hv_not2 (h1.left ▸ h2.left)).elim)
        (fun h1 ↦ (hv_not2 (h1.left ▸ h2.right)).elim))
  else if hxv : a = ⟨x, Or.inr hx2⟩ ∧ b = ⟨v, Or.inl rfl⟩ then
    hxv.left.symm ▸ hxv.right.symm ▸ α₁
  else if hvx' : a = ⟨v, Or.inl rfl⟩ ∧ b = ⟨x, Or.inr hx2⟩ then
    hvx'.left.symm ▸ hvx'.right.symm ▸ α₁.symm
  else if hvy' : a = ⟨v, Or.inl rfl⟩ ∧ b = ⟨y, Or.inr hy2⟩ then
    hvy'.left.symm ▸ hvy'.right.symm ▸ α₂
  else
    have hyv : a = ⟨y, Or.inr hy2⟩ ∧ b = ⟨v, Or.inl rfl⟩ := by
      rcases (subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2 a b).mp hab with
          ⟨ha, hb, -⟩ | ⟨haw, hbx | hby⟩ | ⟨hbw, hax | hay⟩
      · exact (h2 ⟨ha, hb⟩).elim
      · exact (hvx' ⟨Subtype.ext haw, Subtype.ext hbx⟩).elim
      · exact (hvy' ⟨Subtype.ext haw, Subtype.ext hby⟩).elim
      · exact (hxv ⟨Subtype.ext hax, Subtype.ext hbw⟩).elim
      · exact ⟨Subtype.ext hay, Subtype.ext hbw⟩
    hyv.left.symm ▸ hyv.right.symm ▸ α₂.symm

/-- Classify every edge of `subdivideTwoCutGraph G V₂ x y v` into an old `V₂`-edge, the `x -- v`
edge, or the `v -- y` edge. -/
private lemma subdivide_adj_cases {G : SimpleGraph V} {V₂ : Set V} {x y v : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hv_not2 : v ∉ V₂) ⦃a b : (insert v V₂ : Set V)⦄
    (hab : (subdivideTwoCutGraph G V₂ x y v).Adj a b) :
    (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
    ((a = ⟨x, Or.inr hx2⟩ ∧ b = ⟨v, Or.inl rfl⟩) ∨
      (a = ⟨v, Or.inl rfl⟩ ∧ b = ⟨x, Or.inr hx2⟩)) ∨
    ((a = ⟨v, Or.inl rfl⟩ ∧ b = ⟨y, Or.inr hy2⟩) ∨
      (a = ⟨y, Or.inr hy2⟩ ∧ b = ⟨v, Or.inl rfl⟩)) := by
  rcases (subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2 a b).mp hab with
      h1 | ⟨haw, hbx | hby⟩ | ⟨hbw, hax | hay⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl (Or.inr ⟨Subtype.ext haw, Subtype.ext hbx⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext haw, Subtype.ext hby⟩))
  · exact Or.inr (Or.inl (Or.inl ⟨Subtype.ext hax, Subtype.ext hbw⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Subtype.ext hay, Subtype.ext hbw⟩))

/-- Evaluation, range, and open-arc identities for `subdivideArc`. -/
private lemma subdivideArc_specs {G : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)) {V₂ : Set V} {x y v : V}
    (hxy : x ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hv_not2 : v ∉ V₂)
    {α₁ : _root_.Path (ν x) (ν v)} {α₂ : _root_.Path (ν v) (ν y)}
    (hα₁ : Injective α₁) (hα₂ : Injective α₂) :
    let γ₂'' := subdivideArc γ hx2 hy2 hv_not2 α₁ α₂
    let v' : (insert v V₂ : Set V) := ⟨v, Or.inl rfl⟩
    let x' : (insert v V₂ : Set V) := ⟨x, Or.inr hx2⟩
    let y' : (insert v V₂ : Set V) := ⟨y, Or.inr hy2⟩
    (∀ ⦃a b : (insert v V₂ : Set V)⦄ (hab : (subdivideTwoCutGraph G V₂ x y v).Adj a b),
      a.val ∈ V₂ → b.val ∈ V₂ → ∀ hG : G.Adj a.val b.val, γ₂'' hab = γ hG) ∧
    (∀ ⦃a b : (insert v V₂ : Set V)⦄ (hab : (subdivideTwoCutGraph G V₂ x y v).Adj a b),
      (a = x' ∧ b = v') ∨ (a = v' ∧ b = x') →
        Injective (γ₂'' hab) ∧ range (γ₂'' hab) = range α₁ ∧
          γ₂'' hab '' Ioo (0 : I) 1 = α₁ '' Ioo (0 : I) 1) ∧
    (∀ ⦃a b : (insert v V₂ : Set V)⦄ (hab : (subdivideTwoCutGraph G V₂ x y v).Adj a b),
      (a = v' ∧ b = y') ∨ (a = y' ∧ b = v') →
        Injective (γ₂'' hab) ∧ range (γ₂'' hab) = range α₂ ∧
          γ₂'' hab '' Ioo (0 : I) 1 = α₂ '' Ioo (0 : I) 1) := by
  intro γ₂'' v' x' y'
  have hx'v' : (⟨v, Or.inl rfl⟩ : (insert v V₂ : Set V)) ≠ ⟨x, Or.inr hx2⟩ :=
    fun h ↦ hvx (congrArg Subtype.val h)
  have hy'v' : (⟨y, Or.inr hy2⟩ : (insert v V₂ : Set V)) ≠ ⟨v, Or.inl rfl⟩ :=
    fun h ↦ hvy (congrArg Subtype.val h).symm
  have hy'x' : (⟨y, Or.inr hy2⟩ : (insert v V₂ : Set V)) ≠ ⟨x, Or.inr hx2⟩ :=
    fun h ↦ hxy (congrArg Subtype.val h).symm
  refine ⟨fun a b hab ha hb _ ↦ by simp only [γ₂'', subdivideArc, ha, hb, and_self, ↓reduceDIte],
    fun a b hab hcase ↦ ?_, fun a b hab hcase ↦ ?_⟩
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hEq : γ₂'' hab = α₁ := by
        simp only [γ₂'', subdivideArc, x', v', hv_not2, and_false, ↓reduceDIte, and_self]
      rw [hEq]; exact ⟨hα₁, rfl, rfl⟩
    · have hEq : γ₂'' hab = α₁.symm := by
        simp only [γ₂'', subdivideArc, x', v', hv_not2, false_and, ↓reduceDIte, hx'v', and_self]
      rw [hEq]
      exact ⟨(_root_.Path.injective_symm_iff α₁).mpr hα₁, _root_.Path.symm_range α₁,
        image_Ioo_symm_eq hα₁⟩
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hEq : γ₂'' hab = α₂ := by
        simp only [γ₂'', subdivideArc, y', v', hv_not2, false_and, ↓reduceDIte, hx'v', hy'x',
          and_false, and_self]
      rw [hEq]; exact ⟨hα₂, rfl, rfl⟩
    · have hEq : γ₂'' hab = α₂.symm := by
        simp only [γ₂'', subdivideArc, y', v', hv_not2, and_false, ↓reduceDIte, hy'x', hy'v',
          false_and]
      rw [hEq]
      exact ⟨(_root_.Path.injective_symm_iff α₂).mpr hα₂, _root_.Path.symm_range α₂,
        image_Ioo_symm_eq hα₂⟩

/-- An edge in `V₂` has open arc disjoint from `walkPath γ q` whenever `q` uses no `V₂`-edges. -/
private lemma subdivide_disjoint_edge_walkPath {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} (hD : G.IsPlanarDrawing ν γ)
    {V₂ : Set V} {u w : V} {q : G.Walk u w} (hq : q.IsPath) (huw : u ≠ w)
    (hno_edge : ∀ a b : V, a ∈ V₂ → b ∈ V₂ → s(a, b) ∉ q.edges)
    {a b : V} (ha : a ∈ V₂) (hb : b ∈ V₂) (hG : G.Adj a b) :
    Disjoint (γ hG '' Ioo (0 : I) 1) (walkPath γ q '' Ioo (0 : I) 1) := by
  refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rw [hD.mem_walkPath_image_Ioo_iff hq huw] at hz2
  rcases hz2 with ⟨t, -, -, -, rfl⟩ | ⟨p, r, hpr, heq, hioo⟩
  · exact hD.vertex_notMem_image_Ioo hG t hz1
  · exact disjoint_left.mp (hD.disjoint_image_Ioo hG hpr
      fun hEq ↦ hno_edge a b ha hb (hEq ▸ heq)) hz1 hioo

/-- The open arcs of `pR1 = pR.takeUntil v` and `pR2 = pR.dropUntil v` are disjoint. -/
private lemma subdivide_disjoint_subpaths [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} (hD : G.IsPlanarDrawing ν γ)
    {x y v : V} {pR : G.Walk x y} (hpR : pR.IsPath) (hv : v ∈ pR.support)
    (hvx : v ≠ x) (hvy : v ≠ y) :
    Disjoint (walkPath γ (pR.takeUntil v hv) '' Ioo (0 : I) 1)
      (walkPath γ (pR.dropUntil v hv) '' Ioo (0 : I) 1) := by
  have hpR12_disj : ∀ e' : Sym2 V, e' ∈ (pR.takeUntil v hv).edges →
      e' ∉ (pR.dropUntil v hv).edges := fun e' he1 he2 ↦ by
    have hnd : ((pR.takeUntil v hv).append (pR.dropUntil v hv)).edges.Nodup := by
      rw [pR.take_spec hv]; exact hpR.edges_nodup
    rw [Walk.edges_append, List.nodup_append] at hnd
    exact hnd.right.right e' he1 e' he2 rfl
  refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rw [hD.mem_walkPath_image_Ioo_iff (hpR.takeUntil hv) hvx.symm] at hz1
  rw [hD.mem_walkPath_image_Ioo_iff (hpR.dropUntil hv) hvy] at hz2
  rcases hz1 with ⟨w1, hw1, -, hw1v, rfl⟩ | ⟨p1, q1, hpq1, he1, hioo1⟩
  · rcases hz2 with ⟨w2, hw2, -, -, hEq⟩ | ⟨p2, q2, hpq2, -, hioo2⟩
    · exact notMem_dropUntil_of_mem_takeUntil hpR hv hw1v hw1 (hD.injective_vertex hEq ▸ hw2)
    · exact hD.vertex_notMem_image_Ioo hpq2 w1 hioo2
  · rcases hz2 with ⟨w2, -, -, -, rfl⟩ | ⟨p2, q2, hpq2, he2, hioo2⟩
    · exact hD.vertex_notMem_image_Ioo hpq1 w2 hioo1
    · exact disjoint_left.mp (hD.disjoint_image_Ioo hpq1 hpq2
        fun hEq ↦ hpR12_disj _ he1 (hEq ▸ he2)) hioo1 hioo2

/-- Disjointness of open edge arcs in `subdivideTwoCutGraph G V₂ x y v`. -/
private lemma subdivide_disjoint_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} (hD : G.IsPlanarDrawing ν γ)
    {V₂ : Set V} {x y v : V} (hxy : x ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hv_not2 : v ∉ V₂)
    {α₁ : _root_.Path (ν x) (ν v)} {α₂ : _root_.Path (ν v) (ν y)}
    (hα₁ : Injective α₁) (hα₂ : Injective α₂)
    (hdisj1 : ∀ {a b : V}, a ∈ V₂ → b ∈ V₂ → ∀ hG : G.Adj a b,
      Disjoint (γ hG '' Ioo (0 : I) 1) (α₁ '' Ioo (0 : I) 1))
    (hdisj2 : ∀ {a b : V}, a ∈ V₂ → b ∈ V₂ → ∀ hG : G.Adj a b,
      Disjoint (γ hG '' Ioo (0 : I) 1) (α₂ '' Ioo (0 : I) 1))
    (hdisj12 : Disjoint (α₁ '' Ioo (0 : I) 1) (α₂ '' Ioo (0 : I) 1))
    ⦃a b c d : (insert v V₂ : Set V)⦄
    (hab : (subdivideTwoCutGraph G V₂ x y v).Adj a b)
    (hcd : (subdivideTwoCutGraph G V₂ x y v).Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    Disjoint (subdivideArc γ hx2 hy2 hv_not2 α₁ α₂ hab '' Ioo (0 : I) 1)
      (subdivideArc γ hx2 hy2 hv_not2 α₁ α₂ hcd '' Ioo (0 : I) 1) := by
  obtain ⟨hγ_old, hγ_vx, hγ_vy⟩ := subdivideArc_specs γ hxy hvx hvy hx2 hy2 hv_not2 hα₁ hα₂
  have hsym : ∀ {p q r s : (insert v V₂ : Set V)},
      ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) → s(p, q) = s(r, s) := by
    rintro p q r s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Sym2.eq_swap
  rcases subdivide_adj_cases hx2 hy2 hv_not2 hab with ⟨ha, hb, hG1⟩ | h1 | h2 <;>
    rcases subdivide_adj_cases hx2 hy2 hv_not2 hcd with ⟨hc, hd, hG2⟩ | h3 | h4
  · rw [hγ_old hab ha hb hG1, hγ_old hcd hc hd hG2]
    refine hD.disjoint_image_Ioo hG1 hG2 fun hEq ↦ hne ?_
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Subtype.ext h1, Subtype.ext h2]
    · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
  · rw [hγ_old hab ha hb hG1, (hγ_vx hcd h3).right.right]; exact hdisj1 ha hb hG1
  · rw [hγ_old hab ha hb hG1, (hγ_vy hcd h4).right.right]; exact hdisj2 ha hb hG1
  · rw [(hγ_vx hab h1).right.right, hγ_old hcd hc hd hG2]; exact (hdisj1 hc hd hG2).symm
  · exact (hne ((hsym h1).trans (hsym h3).symm)).elim
  · rw [(hγ_vx hab h1).right.right, (hγ_vy hcd h4).right.right]; exact hdisj12
  · rw [(hγ_vy hab h2).right.right, hγ_old hcd hc hd hG2]; exact (hdisj2 hc hd hG2).symm
  · rw [(hγ_vy hab h2).right.right, (hγ_vx hcd h3).right.right]; exact hdisj12.symm
  · exact (hne ((hsym h2).trans (hsym h4).symm)).elim

/-- `subdivideArc` defines a planar drawing of `subdivideTwoCutGraph G V₂ x y v`. -/
private lemma subdivide_isPlanarDrawing [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y}
    {V₂ : Set V} (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hvx : v ≠ x) (hvy : v ≠ y) (hv_not2 : v ∉ V₂) :
    (subdivideTwoCutGraph G V₂ x y v).IsPlanarDrawing (ν ∘ Subtype.val)
      (subdivideArc γ hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
        (walkPath γ (pR.takeUntil v hsep.vertex_mem_right))
        (walkPath γ (pR.dropUntil v hsep.vertex_mem_right))) := by
  let pR1 := pR.takeUntil v hsep.vertex_mem_right
  let pR2 := pR.dropUntil v hsep.vertex_mem_right
  have hpR1_inter : ∀ z ∈ pR1.support, z ∈ V₂ → z = x := fun z hz1 hz2 ↦
    (hsep.right_support_inter z (pR.support_takeUntil_subset_support hsep.vertex_mem_right hz1)
      hz2).resolve_right fun hEq ↦ by
      have hy1 : y ∈ pR1.support := hEq ▸ hz1
      exact notMem_dropUntil_of_mem_takeUntil hsep.isPath_right
        hsep.vertex_mem_right hvy.symm hy1 pR2.end_mem_support
  have hpR2_inter : ∀ z ∈ pR2.support, z ∈ V₂ → z = y := fun z hz1 hz2 ↦
    (hsep.right_support_inter z (pR.support_dropUntil_subset_support hsep.vertex_mem_right hz1)
      hz2).resolve_left fun hEq ↦ by
      have hx2' : x ∈ pR2.support := hEq ▸ hz1
      exact notMem_dropUntil_of_mem_takeUntil hsep.isPath_right
        hsep.vertex_mem_right hvx.symm pR1.start_mem_support hx2'
  have hα₁ := hCG.outer.drawing.injective_walkPath
    (hsep.isPath_right.takeUntil hsep.vertex_mem_right) hvx.symm
  have hα₂ := hCG.outer.drawing.injective_walkPath
    (hsep.isPath_right.dropUntil hsep.vertex_mem_right) hvy
  obtain ⟨hγ_old, hγ_vx, hγ_vy⟩ := subdivideArc_specs γ hsep.ne hvx hvy
    hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2 hα₁ hα₂
  rw [isPlanarDrawing_iff]
  refine ⟨hCG.outer.drawing.injective_vertex.comp Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rcases subdivide_adj_cases hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2 hab with
        ⟨ha, hb, hG⟩ | h1 | h2
    · rw [hγ_old hab ha hb hG]; exact hCG.outer.drawing.injective_arc hG
    · exact (hγ_vx hab h1).left
    · exact (hγ_vy hab h2).left
  · intro a b hab
    rcases subdivide_adj_cases hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2 hab with
        ⟨ha, hb, hG⟩ | h1 | h2
    · rw [hγ_old hab.symm hb ha hG.symm, hγ_old hab ha hb hG]
      exact hCG.outer.drawing.range_symm hG
    · rw [(hγ_vx hab.symm (h1.elim (fun h ↦ Or.inr ⟨h.right, h.left⟩)
        (fun h ↦ Or.inl ⟨h.right, h.left⟩))).right.left, (hγ_vx hab h1).right.left]
    · rw [(hγ_vy hab.symm (h2.elim (fun h ↦ Or.inr ⟨h.right, h.left⟩)
        (fun h ↦ Or.inl ⟨h.right, h.left⟩))).right.left, (hγ_vy hab h2).right.left]
  · intro a b hab w
    rcases subdivide_adj_cases hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2 hab with
        ⟨ha, hb, hG⟩ | h1 | h2
    · rw [hγ_old hab ha hb hG]; exact hCG.outer.drawing.vertex_notMem_image_Ioo hG w.val
    · rw [(hγ_vx hab h1).right.right,
        hCG.outer.drawing.mem_walkPath_image_Ioo_iff (hsep.isPath_right.takeUntil _) hvx.symm]
      rintro (⟨z, hz1, hzx, hzv, hEq⟩ | ⟨p, q, hpq, -, hioo⟩)
      · exact w.property.elim
          (fun hwv ↦ hzv ((hCG.outer.drawing.injective_vertex hEq).symm.trans hwv))
          (fun hw2 ↦ hzx (hpR1_inter z hz1 (hCG.outer.drawing.injective_vertex hEq ▸ hw2)))
      · exact hCG.outer.drawing.vertex_notMem_image_Ioo hpq w.val hioo
    · rw [(hγ_vy hab h2).right.right,
        hCG.outer.drawing.mem_walkPath_image_Ioo_iff (hsep.isPath_right.dropUntil _) hvy]
      rintro (⟨z, hz2, hzv, hzy, hEq⟩ | ⟨p, q, hpq, -, hioo⟩)
      · exact w.property.elim
          (fun hwv ↦ hzv ((hCG.outer.drawing.injective_vertex hEq).symm.trans hwv))
          (fun hw2 ↦ hzy (hpR2_inter z hz2 (hCG.outer.drawing.injective_vertex hEq ▸ hw2)))
      · exact hCG.outer.drawing.vertex_notMem_image_Ioo hpq w.val hioo
  · refine subdivide_disjoint_image_Ioo hCG.outer.drawing hsep.ne hvx hvy
      hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2 hα₁ hα₂ ?_ ?_
      (subdivide_disjoint_subpaths hCG.outer.drawing hsep.isPath_right
        hsep.vertex_mem_right hvx hvy)
    · exact fun ha hb hG ↦ subdivide_disjoint_edge_walkPath hCG.outer.drawing
        (hsep.isPath_right.takeUntil _) hvx.symm (fun a b ha' hb' hm ↦ (pR1.adj_of_mem_edges hm).ne
          ((hpR1_inter a (pR1.fst_mem_support_of_mem_edges hm) ha').trans
            (hpR1_inter b (pR1.snd_mem_support_of_mem_edges hm) hb').symm)) ha hb hG
    · exact fun ha hb hG ↦ subdivide_disjoint_edge_walkPath hCG.outer.drawing
        (hsep.isPath_right.dropUntil _) hvy (fun a b ha' hb' hm ↦ (pR2.adj_of_mem_edges hm).ne
          ((hpR2_inter a (pR2.fst_mem_support_of_mem_edges hm) ha').trans
            (hpR2_inter b (pR2.snd_mem_support_of_mem_edges hm) hb').symm)) ha hb hG

/-- The lifted outer cycle `C₂'' = v' :: pL.support` is a simple cycle in
`subdivideTwoCutGraph G V₂ x y v` containing every lifted edge of `pL`, `s(v', x')`, and
`s(y', v')`. -/
private lemma subdivideOuterCycle_specs {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hv_not2 : v ∉ V₂) :
    let V₂'' : Set V := insert v V₂
    let C₂'' : List V₂'' := ⟨v, Or.inl rfl⟩ ::
      pL.support.attach.map fun ⟨z, hz⟩ ↦ ⟨z, Or.inr (hsep.left_support_subset z hz)⟩
    C₂''.map Subtype.val = v :: pL.support ∧
    IsSimpleCycle (subdivideTwoCutGraph G V₂ x y v) C₂'' ∧
    (∀ a b : V₂'', s(a.val, b.val) ∈ pL.edges → s(a, b) ∈ cycleEdgeSet C₂'') ∧
    s((⟨v, Or.inl rfl⟩ : V₂''), ⟨x, Or.inr hsep.left_mem_sideTwo⟩) ∈ cycleEdgeSet C₂'' ∧
    s((⟨y, Or.inr hsep.right_mem_sideTwo⟩ : V₂''), ⟨v, Or.inl rfl⟩) ∈ cycleEdgeSet C₂'' := by
  intro V₂'' C₂''
  have hadj_iff :=
    subdivideTwoCutGraph_adj_iff G hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
  have hC_map : C₂''.map Subtype.val = v :: pL.support := by
    simp only [C₂'', List.map_cons, List.map_map]
    exact congrArg (v :: ·) ((List.attach_map_val (l := pL.support) (f := id)).trans
      (List.map_id pL.support))
  have hC_len : C₂''.length = pL.support.length + 1 := by
    have h := congrArg List.length hC_map
    simpa only [List.length_map, List.length_cons] using h
  have hlenL := hsep.three_le_left_support_length
  have hC_get : ∀ (i : ℕ) (hi : i < C₂''.length),
      (C₂''[i]'hi).val = (v :: pL.support)[i]'(by rw [List.length_cons, ← hC_len]; exact hi) :=
    fun i hi ↦ by
      have h1 := congrArg (fun M ↦ M[i]?) hC_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by rw [List.length_cons, ← hC_len]; exact hi :
          i < (v :: pL.support).length), Option.map_some, Option.some.injEq] at h1
      exact h1
  have hC_1 : C₂''[1]'(by omega) = ⟨x, Or.inr hsep.left_mem_sideTwo⟩ := Subtype.ext (by
    rw [hC_get 1 (by omega)]
    simp only [List.getElem_cons_succ, ← List.head_eq_getElem_zero (Walk.support_ne_nil pL),
      Walk.head_support])
  have hC_last : C₂''[C₂''.length - 1]'(by omega) = ⟨y, Or.inr hsep.right_mem_sideTwo⟩ :=
    Subtype.ext (by
      rw [hC_get (C₂''.length - 1) (by omega)]
      have hlen' : (v :: pL.support).length = C₂''.length := by
        rw [List.length_cons, hC_len]
      have hidx : (v :: pL.support)[C₂''.length - 1]'(by omega) =
          (v :: pL.support).getLast (List.cons_ne_nil v _) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hidx, List.getLast_cons (Walk.support_ne_nil pL), Walk.getLast_support])
  have hC_cyc : IsSimpleCycle (subdivideTwoCutGraph G V₂ x y v) C₂'' := by
    refine ⟨List.Nodup.of_map Subtype.val (by
      rw [hC_map, List.nodup_cons]
      exact ⟨fun hvL ↦ hv_not2 (hsep.left_support_subset v hvL), hsep.isPath_left.support_nodup⟩),
      by omega, fun i hi ↦ ?_⟩
    by_cases hi0 : i = 0
    · subst hi0; simp only [Nat.mod_eq_of_lt (by omega : 0 + 1 < C₂''.length), hC_1]
      exact (hadj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · by_cases hilast : i = C₂''.length - 1
      · subst hilast
        have hmod : (C₂''.length - 1 + 1) % C₂''.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod, hC_last]; exact (hadj_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
      · have hi1 : i + 1 < C₂''.length := by omega
        simp only [Nat.mod_eq_of_lt hi1]
        have h1 : (C₂''[i]'hi).val = pL.support[i - 1]'(by omega) := by
          rw [hC_get i hi]
          cases i with
          | zero => exact (hi0 rfl).elim
          | succ k => simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
        have h2 : (C₂''[i + 1]'hi1).val = pL.support[i]'(by omega) := by
          rw [hC_get (i + 1) hi1]; exact List.getElem_cons_succ _ _ _ _
        have hGadj : G.Adj (C₂''[i]'hi).val (C₂''[i + 1]'hi1).val := by
          rw [h1, h2]
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
            isAdjChain_support pL (i - 1) (by omega)
        exact (hadj_iff _ _).mpr (Or.inl ⟨hsep.left_support_subset _ (h1 ▸ List.getElem_mem _),
          hsep.left_support_subset _ (h2 ▸ List.getElem_mem _), hGadj⟩)
  refine ⟨hC_map, hC_cyc, fun a b heL ↦ ?_, ⟨0, by omega, by
      simp only [Nat.mod_eq_of_lt (by omega : 0 + 1 < C₂''.length), hC_1]; rfl⟩,
    ⟨C₂''.length - 1, by omega, by
      have hmod : (C₂''.length - 1 + 1) % C₂''.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod, hC_last]; rfl⟩⟩
  rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem] at heL
  obtain ⟨j, hj_zip, hj_eq⟩ := heL
  have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
      pL.support.length - 1 := by
    rw [List.length_zipWith, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]
  simp only [List.getElem_zipWith, List.getElem_tail] at hj_eq
  have hj1 : j + 1 < C₂''.length := by omega
  have hj2 : j + 1 + 1 < C₂''.length := by omega
  refine ⟨j + 1, hj1, ?_⟩
  simp only [Nat.mod_eq_of_lt hj2]
  have h1 : (C₂''[j + 1]'hj1).val = pL.support[j]'(by omega) := by
    rw [hC_get (j + 1) hj1]; exact List.getElem_cons_succ _ _ _ _
  have h2 : (C₂''[j + 1 + 1]'hj2).val = pL.support[j + 1]'(by omega) := by
    rw [hC_get (j + 1 + 1) hj2]; exact List.getElem_cons_succ _ _ _ _
  rw [← h1, ← h2] at hj_eq
  rcases Sym2.eq_iff.mp hj_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · rw [Subtype.ext h1'.symm, Subtype.ext h2'.symm]
  · rw [Subtype.ext h1'.symm, Subtype.ext h2'.symm, Sym2.eq_swap]

/-- Splitting a walk `pR` at `v` splits the range of `walkPath γ pR` into the union of the two
sub-walk ranges. -/
private lemma range_walkPath_split [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} (hD : G.IsPlanarDrawing ν γ)
    {x y v : V} (pR : G.Walk x y) (hv : v ∈ pR.support) :
    range (walkPath γ pR) =
      range (walkPath γ (pR.takeUntil v hv)) ∪ range (walkPath γ (pR.dropUntil v hv)) := by
  ext z
  rw [mem_union, mem_range_walkPath_iff_edges hD pR,
    mem_range_walkPath_iff_edges hD (pR.takeUntil v hv),
    mem_range_walkPath_iff_edges hD (pR.dropUntil v hv)]
  have hedges : ∀ e' : Sym2 V,
      e' ∈ pR.edges ↔ e' ∈ (pR.takeUntil v hv).edges ∨ e' ∈ (pR.dropUntil v hv).edges := fun e' ↦ by
    have hspec : (pR.takeUntil v hv).append (pR.dropUntil v hv) = pR := pR.take_spec hv
    have hmem : e' ∈ ((pR.takeUntil v hv).append (pR.dropUntil v hv)).edges ↔
        e' ∈ (pR.takeUntil v hv).edges ∨ e' ∈ (pR.dropUntil v hv).edges := by
      rw [Walk.edges_append, List.mem_append]
    rwa [hspec] at hmem
  constructor
  · rintro (rfl | ⟨a, b, hab, heR, hz⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases (hedges _).mp heR with h1 | h2
      · exact Or.inl (Or.inr ⟨a, b, hab, h1, hz⟩)
      · exact Or.inr (Or.inr ⟨a, b, hab, h2, hz⟩)
  · rintro ((rfl | ⟨a, b, hab, h1, hz⟩) | (rfl | ⟨a, b, hab, h2, hz⟩))
    · exact Or.inl rfl
    · exact Or.inr ⟨a, b, hab, (hedges _).mpr (Or.inl h1), hz⟩
    · exact (mem_range_walkPath_iff_edges hD pR).mp (vertex_mem_range_walkPath hD pR hv)
    · exact Or.inr ⟨a, b, hab, (hedges _).mpr (Or.inr h2), hz⟩

/-- Any edge of `C₂''` whose endpoints both lie in `V₂` maps to an edge of `pL`. -/
private lemma mem_edges_pL_of_mem_cycleEdgeSet_subdivide {V₂ : Set V} {G : SimpleGraph V}
    {x y v : V} {pL : G.Walk x y} (hv_not2 : v ∉ V₂) (hlenL : 3 ≤ pL.support.length)
    {C₂'' : List (insert v V₂ : Set V)} (hC_map : C₂''.map Subtype.val = v :: pL.support)
    {a b : (insert v V₂ : Set V)} (ha : a.val ∈ V₂) (hb : b.val ∈ V₂)
    (he : s(a, b) ∈ cycleEdgeSet C₂'') : s(a.val, b.val) ∈ pL.edges := by
  have hC_len : C₂''.length = pL.support.length + 1 := by
    have h := congrArg List.length hC_map
    simpa only [List.length_map, List.length_cons] using h
  have hC_get : ∀ (i : ℕ) (hi : i < C₂''.length),
      (C₂''[i]'hi).val = (v :: pL.support)[i]'(by rw [List.length_cons, ← hC_len]; exact hi) :=
    fun i hi ↦ by
      have h1 := congrArg (fun M ↦ M[i]?) hC_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by rw [List.length_cons, ← hC_len]; exact hi :
          i < (v :: pL.support).length), Option.map_some, Option.some.injEq] at h1
      exact h1
  obtain ⟨i, hi, heq⟩ := he
  have hi0 : i ≠ 0 := fun h0 ↦ by
    subst h0
    have h0val : (C₂''[0]'hi).val = v := hC_get 0 hi
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hv_not2 (h0val ▸ ha)
    · exact hv_not2 (h0val ▸ hb)
  have hilast : i ≠ C₂''.length - 1 := fun hl ↦ by
    subst hl
    have hmod : (C₂''.length - 1 + 1) % C₂''.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod] at heq
    have h0val : (C₂''[0]'(by omega)).val = v := hC_get 0 (by omega)
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hv_not2 (h0val ▸ hb)
    · exact hv_not2 (h0val ▸ ha)
  have hi1 : i + 1 < C₂''.length := by omega
  simp only [Nat.mod_eq_of_lt hi1] at heq
  have h1' : (C₂''[i]'hi).val = pL.support[i - 1]'(by omega) := by
    rw [hC_get i hi]
    cases i with
    | zero => exact (hi0 rfl).elim
    | succ k => simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
  have h2' : (C₂''[i + 1]'hi1).val = pL.support[i]'(by omega) := by
    rw [hC_get (i + 1) hi1]; exact List.getElem_cons_succ _ _ _ _
  have he_eq : s(a.val, b.val) = s(pL.support[i - 1]'(by omega), pL.support[i]'(by omega)) := by
    rw [← h1', ← h2']
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  rw [he_eq, Walk.edges_eq_zipWith_support, List.mem_iff_getElem]
  have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
      pL.support.length - 1 := by
    rw [List.length_zipWith, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]
  refine ⟨i - 1, by omega, ?_⟩
  simp only [List.getElem_zipWith, List.getElem_tail, Nat.sub_add_cancel (by omega : 1 ≤ i)]

/-- The subdivided outer cycle traces the exact same Jordan curve `cycleCurve ν γ C`. -/
private lemma subdivideOuterCycle_curve_eq [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y}
    {V₂ : Set V} (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hvx : v ≠ x) (hvy : v ≠ y) (hv_not2 : v ∉ V₂)
    {C₂'' : List (insert v V₂ : Set V)} (hC_map : C₂''.map Subtype.val = v :: pL.support)
    (hpL_in : ∀ a b : (insert v V₂ : Set V),
      s(a.val, b.val) ∈ pL.edges → s(a, b) ∈ cycleEdgeSet C₂'')
    (hvx_C : s((⟨v, Or.inl rfl⟩ : (insert v V₂ : Set V)),
      ⟨x, Or.inr hsep.left_mem_sideTwo⟩) ∈ cycleEdgeSet C₂'')
    (hvy_C : s((⟨y, Or.inr hsep.right_mem_sideTwo⟩ : (insert v V₂ : Set V)),
      ⟨v, Or.inl rfl⟩) ∈ cycleEdgeSet C₂'') :
    cycleCurve (ν ∘ Subtype.val)
      (subdivideArc γ hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
        (walkPath γ (pR.takeUntil v hsep.vertex_mem_right))
        (walkPath γ (pR.dropUntil v hsep.vertex_mem_right))) C₂'' =
    cycleCurve ν γ C := by
  let α₁ := walkPath γ (pR.takeUntil v hsep.vertex_mem_right)
  let α₂ := walkPath γ (pR.dropUntil v hsep.vertex_mem_right)
  have hadj_iff :=
    subdivideTwoCutGraph_adj_iff G hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
  obtain ⟨hγ_old, hγ_vx, hγ_vy⟩ := subdivideArc_specs γ hsep.ne hvx hvy hsep.left_mem_sideTwo
    hsep.right_mem_sideTwo hv_not2
    (hCG.outer.drawing.injective_walkPath (hsep.isPath_right.takeUntil hsep.vertex_mem_right)
      hvx.symm)
    (hCG.outer.drawing.injective_walkPath (hsep.isPath_right.dropUntil hsep.vertex_mem_right) hvy)
  rw [cycleCurve_eq_range_union hCG.outer.drawing hsep.ne hsep.mem_cycleEdgeSet_iff,
    range_walkPath_split hCG.outer.drawing pR hsep.vertex_mem_right]
  ext z
  simp only [mem_cycleCurve_iff, mem_union]
  constructor
  · rintro ⟨a, b, hab, heC, hz⟩
    rcases subdivide_adj_cases hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2 hab with
        ⟨ha, hb, hG⟩ | h1 | h2
    · rw [hγ_old hab ha hb hG] at hz
      have heL := mem_edges_pL_of_mem_cycleEdgeSet_subdivide hv_not2
        hsep.three_le_left_support_length hC_map ha hb heC
      exact Or.inl ((mem_range_walkPath_iff_edges hCG.outer.drawing pL).mpr
        (Or.inr ⟨a.val, b.val, hG, heL, hz⟩))
    · rw [(hγ_vx hab h1).right.left] at hz; exact Or.inr (Or.inl hz)
    · rw [(hγ_vy hab h2).right.left] at hz; exact Or.inr (Or.inr hz)
  · have hvx_adj : (subdivideTwoCutGraph G V₂ x y v).Adj ⟨v, Or.inl rfl⟩
        ⟨x, Or.inr hsep.left_mem_sideTwo⟩ := (hadj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have hyv_adj : (subdivideTwoCutGraph G V₂ x y v).Adj ⟨y, Or.inr hsep.right_mem_sideTwo⟩
        ⟨v, Or.inl rfl⟩ := (hadj_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
    rintro (hzL | hz1 | hz2)
    · rw [mem_range_walkPath_iff_edges hCG.outer.drawing pL] at hzL
      rcases hzL with rfl | ⟨a, b, hab, heL, hz⟩
      · exact ⟨_, _, hvx_adj, hvx_C,
          (hγ_vx hvx_adj (Or.inr ⟨rfl, rfl⟩)).right.left.symm ▸ α₁.source_mem_range⟩
      · have ha2 := hsep.left_support_subset a (pL.fst_mem_support_of_mem_edges heL)
        have hb2 := hsep.left_support_subset b (pL.snd_mem_support_of_mem_edges heL)
        have hab' : (subdivideTwoCutGraph G V₂ x y v).Adj ⟨a, Or.inr ha2⟩ ⟨b, Or.inr hb2⟩ :=
          (hadj_iff _ _).mpr (Or.inl ⟨ha2, hb2, hab⟩)
        exact ⟨_, _, hab', hpL_in _ _ heL, (hγ_old hab' ha2 hb2 hab).symm ▸ hz⟩
    · exact ⟨_, _, hvx_adj, hvx_C, (hγ_vx hvx_adj (Or.inr ⟨rfl, rfl⟩)).right.left.symm ▸ hz1⟩
    · exact ⟨_, _, hyv_adj, hvy_C, (hγ_vy hyv_adj (Or.inr ⟨rfl, rfl⟩)).right.left.symm ▸ hz2⟩

/-- Lift any walk in `addEdge (G.induce V₂) x y` to `subdivideTwoCutGraph G V₂ x y v`, replacing
each traversal of the virtual edge `s(x, y)` by the `2`-edge path `x' -- v' -- y'`. -/
private lemma subdivide_lift_walk_from_addEdge {G : SimpleGraph V} {V₂ : Set V} {x y v : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hv_not2 : v ∉ V₂) {a b : V₂}
    (q : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk a b) :
    ∃ r : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨a.val, Or.inr a.property⟩
        ⟨b.val, Or.inr b.property⟩,
      ∀ t ∈ r.support, t = ⟨v, Or.inl rfl⟩ ∨ ∃ s ∈ q.support, s.val = t.val := by
  have hadj_iff := subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2
  have hvx_adj : (subdivideTwoCutGraph G V₂ x y v).Adj ⟨x, Or.inr hx2⟩ ⟨v, Or.inl rfl⟩ :=
    (hadj_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
  have hvy_adj : (subdivideTwoCutGraph G V₂ x y v).Adj ⟨v, Or.inl rfl⟩ ⟨y, Or.inr hy2⟩ :=
    (hadj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have hstep : ∀ {a1 a2 : V₂} (w : (subdivideTwoCutGraph G V₂ x y v).Walk
      ⟨a1.val, Or.inr a1.property⟩ ⟨a2.val, Or.inr a2.property⟩)
      (_ : ∀ t ∈ w.support, t = ⟨v, Or.inl rfl⟩ ∨ t.val = a1.val ∨ t.val = a2.val)
      {b0 : V₂} {q' : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk a2 b0}
      {r' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨a2.val, Or.inr a2.property⟩
        ⟨b0.val, Or.inr b0.property⟩}
      (_ : ∀ t ∈ r'.support, t = ⟨v, Or.inl rfl⟩ ∨ ∃ s ∈ q'.support, s.val = t.val)
      {h12 : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Adj a1 a2},
      ∀ t ∈ (w.append r').support,
        t = ⟨v, Or.inl rfl⟩ ∨ ∃ s ∈ (Walk.cons h12 q').support, s.val = t.val := by
    intro a1 a2 w hw b0 q' r' hr' _ t ht
    rcases (Walk.mem_support_append_iff w r').mp ht with hwt | htr
    · rcases hw t hwt with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr ⟨a1, List.mem_cons_self, h1.symm⟩
      · exact Or.inr ⟨a2, List.mem_cons_of_mem a1 q'.start_mem_support, h2.symm⟩
    · exact (hr' t htr).elim Or.inl fun ⟨s, hs, hst⟩ ↦ Or.inr ⟨s, List.mem_cons_of_mem a1 hs, hst⟩
  induction q with
  | nil =>
    exact ⟨Walk.nil, fun t ht ↦ Or.inr ⟨_, Walk.nil.start_mem_support,
      congrArg Subtype.val (List.mem_singleton.mp ht).symm⟩⟩
  | @cons a1 a2 _ h12 q' ih =>
    obtain ⟨r', hr'⟩ := ih
    rcases addEdge_adj.mp h12 with hG12 | ⟨hEq, -⟩
    · have h12'' : (subdivideTwoCutGraph G V₂ x y v).Adj
          ⟨a1.val, Or.inr a1.property⟩ ⟨a2.val, Or.inr a2.property⟩ :=
        (hadj_iff _ _).mpr (Or.inl ⟨a1.property, a2.property, hG12⟩)
      refine ⟨Walk.cons h12'' r', fun t ht ↦ (List.mem_cons.mp ht).elim
        (fun h ↦ Or.inr ⟨a1, List.mem_cons_self, congrArg Subtype.val h.symm⟩)
        fun ht' ↦ (hr' t ht').elim Or.inl fun ⟨s, hs, hst⟩ ↦
          Or.inr ⟨s, List.mem_cons_of_mem a1 hs, hst⟩⟩
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha1 : (⟨a1.val, Or.inr a1.property⟩ : (insert v V₂ : Set V)) = ⟨x, Or.inr hx2⟩ :=
          Subtype.ext (congrArg (fun t : V₂ ↦ t.val) h1)
        have ha2 : (⟨a2.val, Or.inr a2.property⟩ : (insert v V₂ : Set V)) = ⟨y, Or.inr hy2⟩ :=
          Subtype.ext (congrArg (fun t : V₂ ↦ t.val) h2)
        let w : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨a1.val, Or.inr a1.property⟩
            ⟨a2.val, Or.inr a2.property⟩ :=
          (Walk.cons hvx_adj (Walk.cons hvy_adj Walk.nil)).copy ha1.symm ha2.symm
        refine ⟨w.append r', hstep w (fun t ht ↦ ?_) hr'⟩
        simp only [w, Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact Or.inr (Or.inl (congrArg (fun t : V₂ ↦ t.val) h1).symm)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (congrArg (fun t : V₂ ↦ t.val) h2).symm)
      · have ha1 : (⟨a1.val, Or.inr a1.property⟩ : (insert v V₂ : Set V)) = ⟨y, Or.inr hy2⟩ :=
          Subtype.ext (congrArg (fun t : V₂ ↦ t.val) h1)
        have ha2 : (⟨a2.val, Or.inr a2.property⟩ : (insert v V₂ : Set V)) = ⟨x, Or.inr hx2⟩ :=
          Subtype.ext (congrArg (fun t : V₂ ↦ t.val) h2)
        let w : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨a1.val, Or.inr a1.property⟩
            ⟨a2.val, Or.inr a2.property⟩ :=
          (Walk.cons hvy_adj.symm (Walk.cons hvx_adj.symm Walk.nil)).copy ha1.symm ha2.symm
        refine ⟨w.append r', hstep w (fun t ht ↦ ?_) hr'⟩
        simp only [w, Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact Or.inr (Or.inl (congrArg (fun t : V₂ ↦ t.val) h1).symm)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (congrArg (fun t : V₂ ↦ t.val) h2).symm)

/-- Lift any walk in `G` staying inside `V₂` up to `subdivideTwoCutGraph G V₂ x y v`. -/
private lemma subdivide_lift_walk_in_V2 {G : SimpleGraph V} {V₂ : Set V} {x y v : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hv_not2 : v ∉ V₂) {a b : V} (q : G.Walk a b)
    (hq : ∀ s ∈ q.support, s ∈ V₂) :
    ∃ r : (subdivideTwoCutGraph G V₂ x y v).Walk
        ⟨a, Or.inr (hq a q.start_mem_support)⟩ ⟨b, Or.inr (hq b q.end_mem_support)⟩,
      r.support.map Subtype.val = q.support := by
  have hadj_iff := subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2
  induction q with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a1 a2 _ h12 q' ih =>
    have ha1 := hq a1 List.mem_cons_self
    have ha2 := hq a2 (List.mem_cons_of_mem a1 q'.start_mem_support)
    obtain ⟨r', hr'⟩ := ih (fun s hs ↦ hq s (List.mem_cons_of_mem a1 hs))
    exact ⟨Walk.cons ((hadj_iff _ _).mpr (Or.inl ⟨ha1, ha2, h12⟩)) r',
      by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hr']⟩

/-- Any walk in `G` starting in `V₂` and avoiding `{x, y}` stays inside `V₂`. -/
private lemma walk_stay_in_V2 {G : SimpleGraph V} {V₂ : Set V} {x y : V}
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {a b : V} (q : G.Walk a b) (ha : a ∈ V₂) (hqx : x ∉ q.support) (hqy : y ∉ q.support) :
    ∀ s ∈ q.support, s ∈ V₂ := by
  induction q with
  | nil => intro s hs; simp only [Walk.support_nil, List.mem_singleton] at hs; exact hs ▸ ha
  | @cons a1 a2 _ h12 q' ih =>
    have ha2 := hcut2 a1 ha (fun h ↦ hqx (h ▸ List.mem_cons_self))
      (fun h ↦ hqy (h ▸ List.mem_cons_self)) a2 h12
    intro s hs
    exact (List.mem_cons.mp hs).elim (fun h ↦ h ▸ ha)
      (ih ha2 (fun hm ↦ hqx (List.mem_cons_of_mem a1 hm))
        (fun hm ↦ hqy (List.mem_cons_of_mem a1 hm)) s)

/-- Every vertex of `subdivideTwoCutGraph G V₂ x y v` other than `v'` reaches `x'` while avoiding
`v'`. -/
private lemma subdivide_walk_to_x_avoiding_v {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y}
    {V₂ : Set V} (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hv_not2 : v ∉ V₂)
    (a : (insert v V₂ : Set V)) (hav : a ≠ ⟨v, Or.inl rfl⟩) :
    ∃ r : (subdivideTwoCutGraph G V₂ x y v).Walk a ⟨x, Or.inr hsep.left_mem_sideTwo⟩,
      (⟨v, Or.inl rfl⟩ : (insert v V₂ : Set V)) ∉ r.support := by
  classical
  have hx2 := hsep.left_mem_sideTwo
  have hy2 := hsep.right_mem_sideTwo
  have ha2 : a.val ∈ V₂ := a.property.resolve_left (fun h ↦ hav (Subtype.ext h))
  by_cases hax : a.val = x
  · exact ⟨(Walk.nil : (subdivideTwoCutGraph G V₂ x y v).Walk _ _).copy (Subtype.ext hax).symm rfl,
      fun hm ↦ by
        simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hm
        have hvx : v = x := congrArg Subtype.val hm
        exact hv_not2 (hvx ▸ hx2)⟩
  · by_cases hay : a.val = y
    · obtain ⟨rpL, hrpLs⟩ := subdivide_lift_walk_in_V2 hx2 hy2 hv_not2 pL.reverse
        (fun s hs ↦ hsep.left_support_subset s
          (by simpa only [Walk.support_reverse, List.mem_reverse] using hs))
      refine ⟨rpL.copy (Subtype.ext hay).symm rfl, fun hv_mem ↦ ?_⟩
      rw [Walk.support_copy] at hv_mem
      have hvL : v ∈ pL.support := by
        have hv1 : v ∈ rpL.support.map Subtype.val := List.mem_map.mpr ⟨_, hv_mem, rfl⟩
        simpa only [hrpLs, Walk.support_reverse, List.mem_reverse] using hv1
      exact hv_not2 (hsep.left_support_subset v hvL)
    · obtain ⟨w, hwC, -, -, q, hqx, hqy⟩ := hCG.noInnerTwoCut x y a.val hax hay
      have hq2 := walk_stay_in_V2 hsep.closed_of_ne q ha2 hqx hqy
      have hwL := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hwC (hq2 w q.end_mem_support)
      let qtot : G.Walk a.val x := q.append (pL.takeUntil w hwL).reverse
      have hqtot2 : ∀ s ∈ qtot.support, s ∈ V₂ := fun s hs ↦ by
        rcases (Walk.mem_support_append_iff q _).mp hs with h1 | h2
        · exact hq2 s h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2
          exact hsep.left_support_subset s (pL.support_takeUntil_subset_support hwL h2)
      obtain ⟨r, hrs⟩ := subdivide_lift_walk_in_V2 hx2 hy2 hv_not2 qtot hqtot2
      refine ⟨r.copy (Subtype.ext rfl) (Subtype.ext rfl), fun hv_mem ↦ ?_⟩
      rw [Walk.support_copy] at hv_mem
      exact hv_not2 (hqtot2 v (hrs ▸ List.mem_map.mpr ⟨_, hv_mem, rfl⟩))

/-- `subdivideTwoCutGraph G V₂ x y v` is `2`-vertex-connected. -/
private lemma subdivide_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y}
    {V₂ : Set V} (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hv_not2 : v ∉ V₂)
    {C₂' : List V₂} {γ₂' : ∀ ⦃a b : V₂⦄, (addEdge (G.induce V₂) ⟨x, hsep.left_mem_sideTwo⟩
      ⟨y, hsep.right_mem_sideTwo⟩).Adj a b → _root_.Path (ν a.val) (ν b.val)}
    (hCG₂' : IsCircuitGraph (addEdge (G.induce V₂) ⟨x, hsep.left_mem_sideTwo⟩
      ⟨y, hsep.right_mem_sideTwo⟩) (ν ∘ Subtype.val) γ₂' C₂') :
    (subdivideTwoCutGraph G V₂ x y v).IsVertexConnected 2 := by
  classical
  let V₂'' : Set V := insert v V₂
  let G₂'' := subdivideTwoCutGraph G V₂ x y v
  have hx2 := hsep.left_mem_sideTwo
  have hy2 := hsep.right_mem_sideTwo
  have hadj_iff := subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2
  have hvx_adj : G₂''.Adj ⟨v, Or.inl rfl⟩ ⟨x, Or.inr hx2⟩ :=
    (hadj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have hvy_adj : G₂''.Adj ⟨v, Or.inl rfl⟩ ⟨y, Or.inr hy2⟩ :=
    (hadj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have hconn : G₂''.Connected := @SimpleGraph.Connected.mk V₂'' G₂'' (fun a b ↦ by
    have hto : ∀ c : V₂'', G₂''.Reachable c ⟨x, Or.inr hx2⟩ := fun c ↦ by
      by_cases hcv : c = ⟨v, Or.inl rfl⟩
      · exact hcv ▸ hvx_adj.reachable
      · obtain ⟨r, -⟩ := subdivide_walk_to_x_avoiding_v hCG hsep hv_not2 c hcv; exact ⟨r⟩
    exact (hto a).trans (hto b).symm) ⟨⟨x, Or.inr hx2⟩⟩
  have hcard3 : 3 ≤ Nat.card V₂'' := by
    have h3 : 3 ≤ Nat.card V₂ := hCG₂'.three_le_natCard
    rw [Nat.card_coe_set_eq] at h3 ⊢
    exact h3.trans (Set.ncard_le_ncard (Set.subset_insert v V₂) (Set.toFinite _))
  refine isVertexConnected_two_of_natCard hcard3 hconn fun z ↦ ?_
  by_cases hzv : z = ⟨v, Or.inl rfl⟩
  · subst hzv
    refine not_isCutVertex_of_forall_avoid fun a b hav hbv ↦ ?_
    obtain ⟨r1, hr1⟩ := subdivide_walk_to_x_avoiding_v hCG hsep hv_not2 a hav
    obtain ⟨r2, hr2⟩ := subdivide_walk_to_x_avoiding_v hCG hsep hv_not2 b hbv
    refine ⟨r1.append r2.reverse, fun hm ↦ ?_⟩
    rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hm with h1 | h2
    · exact hr1 h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
  · have hz2 : z.val ∈ V₂ := z.property.resolve_left (fun h ↦ hzv (Subtype.ext h))
    have hstep : ∀ c : V₂'', c ≠ z →
        ∃ (c2 : V₂) (r : G₂''.Walk c ⟨c2.val, Or.inr c2.property⟩),
          c2 ≠ ⟨z.val, hz2⟩ ∧ z ∉ r.support := fun c hcz ↦ by
      by_cases hcv : c = ⟨v, Or.inl rfl⟩
      · by_cases hzx : z.val = x
        · refine ⟨⟨y, hy2⟩, (Walk.cons hvy_adj Walk.nil).copy hcv.symm rfl,
            fun hEq ↦ hsep.ne (hzx.symm.trans (congrArg Subtype.val hEq).symm), fun hm ↦ ?_⟩
          simp only [Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hm
          exact hm.elim hzv fun h2 ↦ hsep.ne (hzx.symm.trans (congrArg Subtype.val h2))
        · refine ⟨⟨x, hx2⟩, (Walk.cons hvx_adj Walk.nil).copy hcv.symm rfl,
            fun hEq ↦ hzx (congrArg Subtype.val hEq).symm, fun hm ↦ ?_⟩
          simp only [Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hm
          exact hm.elim hzv fun h2 ↦ hzx (congrArg Subtype.val h2)
      · have hc2 : c.val ∈ V₂ := c.property.resolve_left (fun h ↦ hcv (Subtype.ext h))
        refine ⟨⟨c.val, hc2⟩, Walk.nil.copy (Subtype.ext rfl) rfl,
          fun hEq ↦ hcz (Subtype.ext (congrArg (fun t : V₂ ↦ t.val) hEq)), fun hm ↦ ?_⟩
        simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hm
        exact hcz hm.symm
    refine not_isCutVertex_of_forall_avoid fun a b haz hbz ↦ ?_
    obtain ⟨a2, ra, ha2z, hraz⟩ := hstep a haz
    obtain ⟨b2, rb, hb2z, hrbz⟩ := hstep b hbz
    obtain ⟨q, hqz⟩ := hCG₂'.exists_walk_notMem ha2z hb2z
    obtain ⟨rmid, hrmid⟩ := subdivide_lift_walk_from_addEdge hx2 hy2 hv_not2 q
    have hrmid_z : z ∉ rmid.support := fun hm ↦ (hrmid z hm).elim hzv fun ⟨s, hs, hsz⟩ ↦ by
      obtain rfl : (⟨z.val, hz2⟩ : V₂) = s := Subtype.ext hsz.symm; exact hqz hs
    refine ⟨(ra.append rmid).append rb.reverse, fun hm ↦ ?_⟩
    rcases (Walk.mem_support_append_iff (ra.append rmid) rb.reverse).mp hm with h1 | h2
    · exact ((Walk.mem_support_append_iff ra rmid).mp h1).elim hraz hrmid_z
    · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hrbz h2

/-- A walk starting in `V₂`, avoiding `x`, and leaving `V₂` must first exit through `y` along a
prefix staying inside `V₂`. -/
private lemma exists_prefix_to_y_in_V2 {G : SimpleGraph V} {V₂ : Set V} {x y : V} (hy2 : y ∈ V₂)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {u1 u2 : V} (g : G.Walk u1 u2) (hu1 : u1 ∈ V₂) (hgx : x ∉ g.support)
    (hleave : ∃ z ∈ g.support, z ∉ V₂) :
    ∃ g0 : G.Walk u1 y, (∀ d ∈ g0.support, d ∈ V₂) ∧ (∀ d ∈ g0.support, d ∈ g.support) := by
  induction g with
  | nil =>
    obtain ⟨z, hz, hz2⟩ := hleave
    exact (hz2 (List.mem_singleton.mp hz ▸ hu1)).elim
  | @cons d1 d2 _ hd12 g' ih =>
    by_cases hd1y : d1 = y
    · subst hd1y
      exact ⟨Walk.nil, fun d hd ↦ List.mem_singleton.mp hd ▸ hy2,
        fun d hd ↦ List.mem_singleton.mp hd ▸ List.mem_cons_self⟩
    · have hd2 := hcut2 d1 hu1 (fun h ↦ hgx (h ▸ List.mem_cons_self)) hd1y d2 hd12
      obtain ⟨z, hz, hz2⟩ := hleave
      have hz' : z ∈ g'.support := (List.mem_cons.mp hz).resolve_left fun h ↦ hz2 (h ▸ hu1)
      obtain ⟨g0, hg02, hg0s⟩ := ih hd2 (fun hm ↦ hgx (List.mem_cons_of_mem d1 hm)) ⟨z, hz', hz2⟩
      exact ⟨Walk.cons hd12 g0,
        fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hu1) (hg02 d),
        fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ List.mem_cons_self)
          fun hd' ↦ List.mem_cons_of_mem d1 (hg0s d hd')⟩

/-- Case of `noInnerTwoCut` for `subdivideTwoCutGraph G V₂ x y v` when at least one of `{a, b}`
equals `v'`. -/
private lemma subdivide_noInnerTwoCut_of_eq_v {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y}
    {V₂ : Set V} (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hv_not2 : v ∉ V₂)
    {C₂'' : List (insert v V₂ : Set V)}
    (hmem_C₂'' : ∀ z : (insert v V₂ : Set V), z.val ∈ pL.support → z ∈ C₂'')
    {a b t : (insert v V₂ : Set V)} (hta : t ≠ a) (htb : t ≠ b) (ht2 : t.val ∈ V₂)
    (htx : t.val ≠ x) (hab_v : ¬ (a ≠ ⟨v, Or.inl rfl⟩ ∧ b ≠ ⟨v, Or.inl rfl⟩)) :
    ∃ w ∈ C₂'', w ≠ a ∧ w ≠ b ∧
      ∃ r : (subdivideTwoCutGraph G V₂ x y v).Walk t w, a ∉ r.support ∧ b ∉ r.support := by
  let v' : (insert v V₂ : Set V) := ⟨v, Or.inl rfl⟩
  have hx2 := hsep.left_mem_sideTwo
  have hy2 := hsep.right_mem_sideTwo
  obtain ⟨c, hct, hcover_ab⟩ :
      ∃ c : V, c ≠ t.val ∧ ∀ s : (insert v V₂ : Set V), s = a ∨ s = b → s = v' ∨ s.val = c := by
    by_cases ha : a = v'
    · by_cases hb : b = v'
      · exact ⟨x, htx.symm, fun s hs ↦ Or.inl (hs.elim (·.trans ha) (·.trans hb))⟩
      · exact ⟨b.val, fun h ↦ htb (Subtype.ext h.symm), fun s hs ↦
          hs.elim (fun h ↦ Or.inl (h.trans ha)) (fun h ↦ Or.inr (congrArg Subtype.val h))⟩
    · have hb : b = v' := by tauto
      exact ⟨a.val, fun h ↦ hta (Subtype.ext h.symm), fun s hs ↦
        hs.elim (fun h ↦ Or.inr (congrArg Subtype.val h)) (fun h ↦ Or.inl (h.trans hb))⟩
  obtain ⟨w0, hw0C, -, hw0c, q, hqx, hqc⟩ := hCG.noInnerTwoCut x c t.val htx hct.symm
  have hfinish : ∀ {u0 : V} (hu0L : u0 ∈ pL.support) (hu0c : u0 ≠ c) (g : G.Walk t.val u0)
      (hg2 : ∀ s ∈ g.support, s ∈ V₂) (hgc : c ∉ g.support),
      ∃ w ∈ C₂'', w ≠ a ∧ w ≠ b ∧
        ∃ r : (subdivideTwoCutGraph G V₂ x y v).Walk t w, a ∉ r.support ∧ b ∉ r.support := by
    intro u0 hu0L hu0c g hg2 hgc
    obtain ⟨r, hrs⟩ := subdivide_lift_walk_in_V2 hx2 hy2 hv_not2 g hg2
    let w : (insert v V₂ : Set V) := ⟨u0, Or.inr (hg2 u0 g.end_mem_support)⟩
    have hnot_v : v' ∉ r.support := fun hm ↦ hv_not2 (hg2 v (hrs ▸ List.mem_map.mpr ⟨v', hm, rfl⟩))
    have hnot_c : ∀ s : (insert v V₂ : Set V), s.val = c → s ∉ r.support := fun s hsc hm ↦
      hgc (hsc ▸ hrs ▸ List.mem_map.mpr ⟨s, hm, rfl⟩)
    have hne : ∀ s, s = a ∨ s = b → w ≠ s := fun s hs hEq ↦ (hcover_ab s hs).elim
      (fun hsv ↦ by
        have huv : u0 = v := congrArg Subtype.val (hEq.trans hsv)
        exact hv_not2 (huv ▸ hg2 u0 g.end_mem_support))
      (fun hsc ↦ hu0c ((congrArg Subtype.val hEq).trans hsc))
    refine ⟨w, hmem_C₂'' w hu0L, hne a (Or.inl rfl), hne b (Or.inr rfl),
      r.copy (Subtype.ext rfl) rfl, fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rw [Walk.support_copy] at hm
      exact (hcover_ab a (Or.inl rfl)).elim (fun h ↦ hnot_v (h ▸ hm)) (fun h ↦ hnot_c a h hm)
    · rw [Walk.support_copy] at hm
      exact (hcover_ab b (Or.inr rfl)).elim (fun h ↦ hnot_v (h ▸ hm)) (fun h ↦ hnot_c b h hm)
  by_cases hq_in : ∀ s ∈ q.support, s ∈ V₂
  · exact hfinish (hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hw0C (hq_in w0 q.end_mem_support))
      hw0c q hq_in hqc
  · push Not at hq_in
    obtain ⟨g0, hg02, hg0s⟩ := exists_prefix_to_y_in_V2 hy2 hsep.closed_of_ne q ht2 hqx hq_in
    exact hfinish pL.end_mem_support (fun h ↦ hqc (h ▸ hg0s y g0.end_mem_support)) g0 hg02
      fun hc ↦ hqc (hg0s c hc)

/-- `noInnerTwoCut` holds for `subdivideTwoCutGraph G V₂ x y v` with outer cycle `C₂''`. -/
private lemma subdivide_noInnerTwoCut {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y}
    {V₂ : Set V} (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hv_not2 : v ∉ V₂)
    {C₂' : List V₂} {γ₂' : ∀ ⦃a b : V₂⦄, (addEdge (G.induce V₂) ⟨x, hsep.left_mem_sideTwo⟩
      ⟨y, hsep.right_mem_sideTwo⟩).Adj a b → _root_.Path (ν a.val) (ν b.val)}
    (hCG₂' : IsCircuitGraph (addEdge (G.induce V₂) ⟨x, hsep.left_mem_sideTwo⟩
      ⟨y, hsep.right_mem_sideTwo⟩) (ν ∘ Subtype.val) γ₂' C₂')
    (hC₂'_map : C₂'.map Subtype.val = pL.support) {C₂'' : List (insert v V₂ : Set V)}
    (hC_map : C₂''.map Subtype.val = v :: pL.support)
    (hv_C : (⟨v, Or.inl rfl⟩ : (insert v V₂ : Set V)) ∈ C₂'') :
    ∀ a b t : (insert v V₂ : Set V), t ≠ a → t ≠ b →
      ∃ w ∈ C₂'', w ≠ a ∧ w ≠ b ∧
        ∃ r : (subdivideTwoCutGraph G V₂ x y v).Walk t w, a ∉ r.support ∧ b ∉ r.support := by
  have hmem_C₂'' : ∀ z : (insert v V₂ : Set V), z.val ∈ pL.support → z ∈ C₂'' := fun z hz ↦ by
    have hm : z.val ∈ C₂''.map Subtype.val := hC_map ▸ List.mem_cons_of_mem v hz
    rw [List.mem_map] at hm
    obtain ⟨t, ht, htz⟩ := hm
    obtain rfl : z = t := Subtype.ext htz.symm; exact ht
  intro a b t hta htb
  by_cases htC : t ∈ C₂''
  · exact ⟨t, htC, hta, htb, Walk.nil, fun hm ↦ hta (List.mem_singleton.mp hm).symm,
      fun hm ↦ htb (List.mem_singleton.mp hm).symm⟩
  · have htv : t ≠ ⟨v, Or.inl rfl⟩ := fun h ↦ htC (h ▸ hv_C)
    have ht2 : t.val ∈ V₂ := t.property.resolve_left (fun h ↦ htv (Subtype.ext h))
    have htx : t.val ≠ x := fun h ↦ htC (hmem_C₂'' t (h ▸ pL.start_mem_support))
    by_cases hav : a ≠ ⟨v, Or.inl rfl⟩ ∧ b ≠ ⟨v, Or.inl rfl⟩
    · obtain ⟨hav1, hbv1⟩ := hav
      have ha2 : a.val ∈ V₂ := a.property.resolve_left (fun h ↦ hav1 (Subtype.ext h))
      have hb2 : b.val ∈ V₂ := b.property.resolve_left (fun h ↦ hbv1 (Subtype.ext h))
      obtain ⟨w2, hw2C, hw2a, hw2b, q, hqa, hqb⟩ := hCG₂'.noInnerTwoCut ⟨a.val, ha2⟩ ⟨b.val, hb2⟩
        ⟨t.val, ht2⟩ (fun hEq ↦ hta (Subtype.ext (congrArg (fun s : V₂ ↦ s.val) hEq)))
        (fun hEq ↦ htb (Subtype.ext (congrArg (fun s : V₂ ↦ s.val) hEq)))
      obtain ⟨r, hr⟩ := subdivide_lift_walk_from_addEdge hsep.left_mem_sideTwo
        hsep.right_mem_sideTwo hv_not2 q
      have hwL : w2.val ∈ pL.support := by rw [← hC₂'_map, List.mem_map]; exact ⟨w2, hw2C, rfl⟩
      refine ⟨⟨w2.val, Or.inr w2.property⟩, hmem_C₂'' _ hwL,
        fun hEq ↦ hw2a (Subtype.ext (congrArg (fun s : (insert v V₂ : Set V) ↦ s.val) hEq)),
        fun hEq ↦ hw2b (Subtype.ext (congrArg (fun s : (insert v V₂ : Set V) ↦ s.val) hEq)),
        r.copy (Subtype.ext rfl) rfl, fun hm ↦ ?_, fun hm ↦ ?_⟩
      · rw [Walk.support_copy] at hm
        exact (hr a hm).elim hav1 fun ⟨s, hs, hsa⟩ ↦ by
          obtain rfl : (⟨a.val, ha2⟩ : V₂) = s := Subtype.ext hsa.symm; exact hqa hs
      · rw [Walk.support_copy] at hm
        exact (hr b hm).elim hbv1 fun ⟨s, hs, hsb⟩ ↦ by
          obtain rfl : (⟨b.val, hb2⟩ : V₂) = s := Subtype.ext hsb.symm; exact hqb hs
    · exact subdivide_noInnerTwoCut_of_eq_v hCG hsep hv_not2 hmem_C₂'' hta htb ht2 htx hav

/-- **Subdivided two-cut circuit preservation**: given a circuit graph `(G, ν, γ, C)` and a
`(v, e)`-separating set `(x, y, pL, pR, V₂)` with `v ≠ x` and `v ≠ y`,
`subdivideTwoCutGraph G V₂ x y v` is a circuit graph on `insert v V₂` with outer cycle
`v :: pL.support` (mapped by `Subtype.val`) and strictly fewer vertices than `G`. -/
theorem twoCutSubdivide_circuit [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u w : V⦄, G.Adj u w → _root_.Path (ν u) (ν w)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hvx : v ≠ x) (hvy : v ≠ y) :
    let V₂'' : Set V := insert v V₂
    let G₂'' : SimpleGraph V₂'' := subdivideTwoCutGraph G V₂ x y v
    ∃ (C₂'' : List V₂'')
      (γ₂'' : ∀ ⦃a b : V₂''⦄, G₂''.Adj a b → _root_.Path (ν a.val) (ν b.val)),
      IsCircuitGraph G₂'' (ν ∘ Subtype.val) γ₂'' C₂'' ∧
      C₂''.map Subtype.val = v :: pL.support ∧
      (∀ (a b : V₂''), s(a.val, b.val) ∈ pL.edges → s(a, b) ∈ cycleEdgeSet C₂'') := by
  classical
  have hv_not2 : v ∉ V₂ :=
    fun hv2 ↦ (hsep.right_support_inter v hsep.vertex_mem_right hv2).elim hvx hvy
  let pR1 := pR.takeUntil v hsep.vertex_mem_right
  let pR2 := pR.dropUntil v hsep.vertex_mem_right
  let γ₂'' := subdivideArc γ hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
    (walkPath γ pR1) (walkPath γ pR2)
  let C₂'' : List (insert v V₂ : Set V) := ⟨v, Or.inl rfl⟩ ::
    pL.support.attach.map fun ⟨z, hz⟩ ↦ ⟨z, Or.inr (hsep.left_support_subset z hz)⟩
  obtain ⟨hC_map, hC_cyc, hpL_in, hvx_C, hvy_C⟩ := subdivideOuterCycle_specs hsep hv_not2
  have hdraw'' := subdivide_isPlanarDrawing hCG hsep hvx hvy hv_not2
  have hcurve_eq :=
    subdivideOuterCycle_curve_eq hCG hsep hvx hvy hv_not2 hC_map hpL_in hvx_C hvy_C
  obtain ⟨hγ_old, hγ_vx, hγ_vy⟩ := subdivideArc_specs γ hsep.ne hvx hvy
    hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
    (hCG.outer.drawing.injective_walkPath (hsep.isPath_right.takeUntil hsep.vertex_mem_right)
      hvx.symm)
    (hCG.outer.drawing.injective_walkPath (hsep.isPath_right.dropUntil hsep.vertex_mem_right) hvy)
  have hOCD'' :
      IsOuterCycleDrawing (subdivideTwoCutGraph G V₂ x y v) (ν ∘ Subtype.val) γ₂'' C₂'' := by
    refine ⟨hdraw'', hC_cyc, fun w ↦ hcurve_eq.symm ▸ hCG.outer.vertex_mem_filledHull w.val,
      fun a b hab ↦ ?_⟩
    rw [hcurve_eq]
    rcases subdivide_adj_cases hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2 hab with
        ⟨ha, hb, hG⟩ | h1 | h2
    · dsimp only [γ₂'']; rw [hγ_old hab ha hb hG]; exact hCG.outer.edge_subset_filledHull hG
    · dsimp only [γ₂'']; rw [(hγ_vx hab h1).right.left]
      exact hCG.outer.walkPath_range_subset_filledHull pR1
    · dsimp only [γ₂'']; rw [(hγ_vy hab h2).right.left]
      exact hCG.outer.walkPath_range_subset_filledHull pR2
  obtain ⟨C₂', γ₂', hCG₂', hC₂'_map, -⟩ := twoCutSplit_circuit hCG hsep.ne hsep.left_mem_sideTwo
    hsep.right_mem_sideTwo hsep.isPath_left hsep.isPath_right hsep.inter_support_eq
    hsep.mem_cycleEdgeSet_iff hsep.left_support_subset hsep.right_support_inter
    hsep.three_le_left_support_length hsep.closed_of_ne
  exact ⟨C₂'', γ₂'', ⟨hOCD'', subdivide_isVertexConnected_two hCG hsep hv_not2 hCG₂',
    subdivide_noInnerTwoCut hCG hsep hv_not2 hCG₂' hC₂'_map hC_map List.mem_cons_self⟩,
    hC_map, hpL_in⟩

end SubdivideCircuit

end PaperLib.PlanarHamiltonian
