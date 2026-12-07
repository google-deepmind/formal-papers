module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSurgery

import PaperLib.Topology.Path.Arc

/-!
# Outer Two-Cut Separating Sets, Subdivision Circuit Graphs, and Part 1 of Thomassen's Proof

This module implements Part 1 (existence of a `(v, e)`-separating `2`-cut) of the inductive proof
of Thomassen's circuit-graph Tutte-path theorem:

* `PaperLib.PlanarHamiltonian.IsVESeparatingSet`: a `2`-vertex outer separator `{x, y} ⊆ C`
  splitting the outer cycle `C` into `pL` (containing `e`) and `pR` (containing `v`), with side
  `V₂` containing `pL` and complementary side `V₁ = V₂ᶜ ∪ {x, y}` containing at least one vertex
  besides `v, x, y`.
* `exists_min_isVESeparatingSet`: extraction of a `(v, e)`-separating set minimizing `V₂.ncard`.
* `subdivideTwoCutGraph` and `twoCutSubdivide_circuit`: given a `(v, e)`-separating set with
  `v ∉ {x, y}`, subdividing the virtual edge `s(x, y)` of `G₂'` at the vertex `v ∈ pR \ {x, y}`
  yields a strictly smaller circuit graph on `insert v V₂ ⊆ V` whose outer cycle traces the exact
  same Jordan curve `cycleCurve ν γ C`.
* `mem_support_of_min_isVESeparatingSet`: minimality of `V₂.ncard` (together with `u ∉ e`) forces
  the Tutte path in the subdivided graph to cover the other cut vertex `x`.
* `exists_tuttePath_of_veSep`: full Part 1 induction step covering Subcases 1.1, 1.2, and 1.3.
-/

@[expose] public section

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
the complementary side `V₁ = V₂ᶜ ∪ {x, y}` contains a vertex outside `{v, x, y}`. -/
structure IsVESeparatingSet (G : SimpleGraph V) (C : List V) (v : V) (e : Sym2 V)
    (x y : V) (pL pR : G.Walk x y) (V₂ : Set V) : Prop where
  hxy : x ≠ y
  hxC : x ∈ C
  hyC : y ∈ C
  hpL : pL.IsPath
  hpR : pR.IsPath
  hinter_path : ∀ z, z ∈ pL.support → z ∈ pR.support → z = x ∨ z = y
  hC_edges : ∀ e' : Sym2 V, e' ∈ cycleEdgeSet C ↔ e' ∈ pL.edges ∨ e' ∈ pR.edges
  hdisj_edges : ∀ e' : Sym2 V, e' ∈ pL.edges → e' ∉ pR.edges
  he_pL : e ∈ pL.edges
  hv_pR : v ∈ pR.support
  hpL_len : 3 ≤ pL.support.length
  hpR_len : 3 ≤ pR.support.length
  hpL_sub : ∀ z ∈ pL.support, z ∈ V₂
  hpR_inter : ∀ z ∈ pR.support, z ∈ V₂ → z = x ∨ z = y
  hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂
  hV1_extra : ∃ w : V, w ∉ V₂ ∧ w ≠ v

/-- The complementary side `V₁ = V₂ᶜ ∪ {x, y}` of a `(v, e)`-separating set. -/
def IsVESeparatingSet.sideOne {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (_ : IsVESeparatingSet G C v e x y pL pR V₂) : Set V :=
  V₂ᶜ ∪ ({x, y} : Set V)

lemma IsVESeparatingSet.hx2 {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : x ∈ V₂ :=
  h.hpL_sub x pL.start_mem_support

lemma IsVESeparatingSet.hy2 {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : y ∈ V₂ :=
  h.hpL_sub y pL.end_mem_support

lemma IsVESeparatingSet.hx1 {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : x ∈ h.sideOne :=
  Or.inr (Or.inl rfl)

lemma IsVESeparatingSet.hy1 {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : y ∈ h.sideOne :=
  Or.inr (Or.inr rfl)

lemma IsVESeparatingSet.hcov {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) (z : V) : z ∈ h.sideOne ∨ z ∈ V₂ := by
  by_cases hz : z ∈ V₂
  · exact Or.inr hz
  · exact Or.inl (Or.inl hz)

lemma IsVESeparatingSet.hinter {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) {z : V} (hz1 : z ∈ h.sideOne) (hz2 : z ∈ V₂) :
    z = x ∨ z = y := by
  rcases hz1 with hnot | hpair
  · exact (hnot hz2).elim
  · exact hpair

lemma IsVESeparatingSet.hcut1 {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∀ z ∈ h.sideOne, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ h.sideOne := by
  intro z hz1 hzx hzy w hzw
  have hz_not2 : z ∉ V₂ := fun hz2 ↦ (h.hinter hz1 hz2).elim hzx hzy
  by_contra hw1
  have hw2 : w ∈ V₂ := (h.hcov w).resolve_left hw1
  have hwx : w ≠ x := fun hEq ↦ hw1 (hEq ▸ h.hx1)
  have hwy : w ≠ y := fun hEq ↦ hw1 (hEq ▸ h.hy1)
  exact hz_not2 (h.hcut2 w hw2 hwx hwy z hzw.symm)

lemma IsVESeparatingSet.hpR_sub1 {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∀ z ∈ pR.support, z ∈ h.sideOne := fun z hz ↦ by
  by_cases hz2 : z ∈ V₂
  · exact Or.inr (h.hpR_inter z hz hz2)
  · exact Or.inl hz2

lemma IsVESeparatingSet.hpL_inter1 {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∀ z ∈ pL.support, z ∈ h.sideOne → z = x ∨ z = y := fun z hzL hz1 ↦
  h.hinter hz1 (h.hpL_sub z hzL)

lemma IsVESeparatingSet.exists_internal_pL {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∃ z ∈ pL.support, z ≠ x ∧ z ≠ y := by
  cases hpL0 : pL with
  | nil => exact (h.hxy rfl).elim
  | @cons _ w _ hxw q =>
    cases q with
    | nil =>
      have := h.hpL_len
      rw [hpL0] at this
      simp at this
    | cons _ q' =>
      have hnd := h.hpL.support_nodup
      rw [hpL0, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
      refine ⟨w, by simp, fun hEq ↦ hnd.1 (by simp [hEq]),
        fun hEq ↦ hnd.2.1 (hEq ▸ q'.end_mem_support)⟩

lemma IsVESeparatingSet.exists_internal_pR {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    ∃ z ∈ pR.support, z ≠ x ∧ z ≠ y := by
  cases hpR0 : pR with
  | nil => exact (h.hxy rfl).elim
  | @cons _ w _ hxw q =>
    cases q with
    | nil =>
      have := h.hpR_len
      rw [hpR0] at this
      simp at this
    | cons _ q' =>
      have hnd := h.hpR.support_nodup
      rw [hpR0, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
      refine ⟨w, by simp, fun hEq ↦ hnd.1 (by simp [hEq]),
        fun hEq ↦ hnd.2.1 (hEq ▸ q'.end_mem_support)⟩

lemma IsVESeparatingSet.card_sideOne_lt [Finite V] {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    Nat.card h.sideOne < Nat.card V := by
  obtain ⟨z, hzL, hzx, hzy⟩ := h.exists_internal_pL
  have hsub : h.sideOne ⊂ (Set.univ : Set V) :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ by
      have hz1 : z ∈ h.sideOne := hEq.symm ▸ Set.mem_univ z
      exact (h.hpL_inter1 z hzL hz1).elim hzx hzy⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

lemma IsVESeparatingSet.card_V2_lt [Finite V] {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    Nat.card V₂ < Nat.card V := by
  obtain ⟨w, hw2, -⟩ := h.hV1_extra
  have hsub : V₂ ⊂ (Set.univ : Set V) :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ hw2 (hEq.symm ▸ Set.mem_univ w)⟩
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

lemma IsVESeparatingSet.card_insert_v_V2_lt [Finite V] {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) :
    Nat.card (insert v V₂ : Set V) < Nat.card V := by
  obtain ⟨w, hw2, hwv⟩ := h.hV1_extra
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
  hxy := h.hxy.symm
  hxC := h.hyC
  hyC := h.hxC
  hpL := h.hpL.reverse
  hpR := h.hpR.reverse
  hinter_path z hzL hzR := by
    rw [Walk.support_reverse, List.mem_reverse] at hzL hzR
    exact (h.hinter_path z hzL hzR).symm
  hC_edges e' := by simp only [Walk.edges_reverse, List.mem_reverse, h.hC_edges]
  hdisj_edges e' := by simp only [Walk.edges_reverse, List.mem_reverse]; exact h.hdisj_edges e'
  he_pL := by rw [Walk.edges_reverse, List.mem_reverse]; exact h.he_pL
  hv_pR := by rw [Walk.support_reverse, List.mem_reverse]; exact h.hv_pR
  hpL_len := by simpa [Walk.support_reverse] using h.hpL_len
  hpR_len := by simpa [Walk.support_reverse] using h.hpR_len
  hpL_sub z hz := h.hpL_sub z (by simpa [Walk.support_reverse] using hz)
  hpR_inter z hz hz2 := (h.hpR_inter z (by simpa [Walk.support_reverse] using hz) hz2).symm
  hcut2 z hz2 hzy hzx := h.hcut2 z hz2 hzx hzy
  hV1_extra := h.hV1_extra

lemma IsVESeparatingSet.notMem_edges_xy_pL {G : SimpleGraph V} {C : List V} {v : V} {e : Sym2 V}
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (h : IsVESeparatingSet G C v e x y pL pR V₂) : s(x, y) ∉ pL.edges := by
  intro hm
  cases hpL0 : pL with
  | nil => exact h.hxy rfl
  | @cons _ w _ hxw q =>
    have hnd := h.hpL.support_nodup
    rw [hpL0, Walk.support_cons, List.nodup_cons] at hnd
    rw [hpL0, Walk.edges_cons, List.mem_cons] at hm
    have hwy : w = y := by
      rcases hm with hEq | hmq
      · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2.symm
        · exact (hxw.ne h1).elim
      · exact (hnd.1 (q.fst_mem_support_of_mem_edges hmq)).elim
    subst hwy
    cases q with
    | nil =>
      have := h.hpL_len
      rw [hpL0] at this; simp at this
    | cons _ q' =>
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.2.1 q'.end_mem_support

lemma IsVESeparatingSet.mem_pL_of_mem_C_of_mem_V2 {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hC : IsSimpleCycle G C) (h : IsVESeparatingSet G C v e x y pL pR V₂)
    {z : V} (hzC : z ∈ C) (hz2 : z ∈ V₂) : z ∈ pL.support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzC
  have heC : s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) ∈ cycleEdgeSet C :=
    ⟨i, hi, rfl⟩
  rcases (h.hC_edges _).mp heC with hL | hR
  · exact pL.fst_mem_support_of_mem_edges hL
  · rcases h.hpR_inter _ (pR.fst_mem_support_of_mem_edges hR) hz2 with h1 | h2
    · exact h1 ▸ pL.start_mem_support
    · exact h2 ▸ pL.end_mem_support

lemma IsVESeparatingSet.mem_pR_of_mem_C_of_mem_sideOne {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hC : IsSimpleCycle G C) (h : IsVESeparatingSet G C v e x y pL pR V₂)
    {z : V} (hzC : z ∈ C) (hz1 : z ∈ h.sideOne) : z ∈ pR.support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzC
  have heC : s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) ∈ cycleEdgeSet C :=
    ⟨i, hi, rfl⟩
  rcases (h.hC_edges _).mp heC with hL | hR
  · rcases h.hpL_inter1 _ (pL.fst_mem_support_of_mem_edges hL) hz1 with h1 | h2
    · exact h1 ▸ pR.start_mem_support
    · exact h2 ▸ pR.end_mem_support
  · exact pR.fst_mem_support_of_mem_edges hR

/-- If a `(v, e)`-separating set exists, there exists one minimizing `V₂.ncard`. -/
theorem exists_min_isVESeparatingSet {G : SimpleGraph V} {C : List V} {v : V}
    {e : Sym2 V}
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
  let m₀ := Nat.find hexP
  obtain ⟨x, y, pL, pR, V₂, h, hcard⟩ := Nat.find_spec hexP
  refine ⟨x, y, pL, pR, V₂, h, fun x' y' pL' pR' V₂' h' ↦ ?_⟩
  rw [hcard]
  exact Nat.find_min' hexP ⟨x', y', pL', pR', V₂', h', rfl⟩

end VESeparatingSet

/-! ### 2. Subdivided Two-Cut Circuit Graph (Subcase 1.3 Construction) -/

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
    (a.1 ∈ V₂ ∧ b.1 ∈ V₂ ∧ G.Adj a.1 b.1) ∨
    (a.1 = w₀ ∧ b.1 ≠ w₀ ∧ (b.1 = x ∨ b.1 = y)) ∨
    (b.1 = w₀ ∧ a.1 ≠ w₀ ∧ (a.1 = x ∨ a.1 = y))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, hG⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, hG.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨-, -, hG⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact hG.ne rfl
    · exact h2 h1
    · exact h2 h1⟩

lemma subdivideTwoCutGraph_adj_iff (G : SimpleGraph V) {V₂ : Set V} {x y w₀ : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hw0 : w₀ ∉ V₂)
    (a b : (insert w₀ V₂ : Set V)) :
    (subdivideTwoCutGraph G V₂ x y w₀).Adj a b ↔
      (a.1 ∈ V₂ ∧ b.1 ∈ V₂ ∧ G.Adj a.1 b.1) ∨
      (a.1 = w₀ ∧ (b.1 = x ∨ b.1 = y)) ∨
      (b.1 = w₀ ∧ (a.1 = x ∨ a.1 = y)) := by
  change ((a.1 ∈ V₂ ∧ b.1 ∈ V₂ ∧ G.Adj a.1 b.1) ∨
      (a.1 = w₀ ∧ b.1 ≠ w₀ ∧ (b.1 = x ∨ b.1 = y)) ∨
      (b.1 = w₀ ∧ a.1 ≠ w₀ ∧ (a.1 = x ∨ a.1 = y))) ↔ _
  constructor
  · rintro (h | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h3⟩)
  · rintro (h | ⟨h1, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, fun hb ↦ hw0 (hb ▸ h3.elim (· ▸ hx2) (· ▸ hy2)), h3⟩)
    · exact Or.inr (Or.inr ⟨h1, fun ha ↦ hw0 (ha ▸ h3.elim (· ▸ hx2) (· ▸ hy2)), h3⟩)

lemma notMem_dropUntil_of_mem_takeUntil [DecidableEq V] {G : SimpleGraph V}
    {a b c z : V} {p : G.Walk a b} (hp : p.IsPath) (hcp : c ∈ p.support) (hzc : z ≠ c)
    (hz : z ∈ (p.takeUntil c hcp).support) : z ∉ (p.dropUntil c hcp).support := by
  intro hv_drop
  have hnd : ((p.takeUntil c hcp).append (p.dropUntil c hcp)).support.Nodup := by
    rw [p.take_spec hcp]; exact hp.support_nodup
  rw [Walk.support_append] at hnd
  have hlt : (p.takeUntil c hcp).support = (p.takeUntil c hcp).support.dropLast ++ [c] := by
    have hlast := Walk.getLast_support (p.takeUntil c hcp)
    exact (List.dropLast_append_getLast _).symm.trans (by rw [hlast])
  have hmem_t : z ∈ (p.takeUntil c hcp).support.dropLast := by
    rw [hlt, List.mem_append, List.mem_singleton] at hz
    exact hz.resolve_right hzc
  have hdrop_tail : z ∈ (p.dropUntil c hcp).support.tail := by
    cases hd : (p.dropUntil c hcp).support with
    | nil => exact (Walk.support_ne_nil _ hd).elim
    | cons h0 t0 =>
      have hh0 : h0 = c := by simpa [hd] using Walk.head_support (p.dropUntil c hcp)
      rw [hd, List.mem_cons] at hv_drop
      exact hv_drop.resolve_left (hh0 ▸ hzc)
  exact (List.nodup_append.mp hnd).2.2 z (List.dropLast_subset _ hmem_t) z hdrop_tail rfl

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
      (γ₂'' : ∀ ⦃a b : V₂''⦄, G₂''.Adj a b → _root_.Path (ν a.1) (ν b.1)),
      IsCircuitGraph G₂'' (ν ∘ Subtype.val) γ₂'' C₂'' ∧
      C₂''.map Subtype.val = v :: pL.support ∧
      (∀ (a b : V₂''), s(a.1, b.1) ∈ pL.edges → s(a, b) ∈ cycleEdgeSet C₂'') := by
  classical
  let V₂'' : Set V := insert v V₂
  let G₂'' : SimpleGraph V₂'' := subdivideTwoCutGraph G V₂ x y v
  have hv_not2 : v ∉ V₂ := fun hv2 ↦ (hsep.hpR_inter v hsep.hv_pR hv2).elim hvx hvy
  have hx2 : x ∈ V₂ := hsep.hx2
  have hy2 : y ∈ V₂ := hsep.hy2
  let v' : V₂'' := ⟨v, Or.inl rfl⟩
  let x' : V₂'' := ⟨x, Or.inr hx2⟩
  let y' : V₂'' := ⟨y, Or.inr hy2⟩
  have hadj_iff := subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2
  -- Split `pR : x -> y` at `v` into `pR1 : x -> v` and `pR2 : v -> y`.
  let pR1 : G.Walk x v := pR.takeUntil v hsep.hv_pR
  let pR2 : G.Walk v y := pR.dropUntil v hsep.hv_pR
  have hpR_spec : pR1.append pR2 = pR := pR.take_spec hsep.hv_pR
  have hpR1_path : pR1.IsPath := hsep.hpR.takeUntil hsep.hv_pR
  have hpR2_path : pR2.IsPath := hsep.hpR.dropUntil hsep.hv_pR
  have hpR1_sub : ∀ z ∈ pR1.support, z ∈ pR.support := fun z hz ↦
    pR.support_takeUntil_subset_support hsep.hv_pR hz
  have hpR2_sub : ∀ z ∈ pR2.support, z ∈ pR.support := fun z hz ↦
    pR.support_dropUntil_subset_support hsep.hv_pR hz
  have hpR1_not_y : y ∉ pR1.support := fun hy1 ↦
    notMem_dropUntil_of_mem_takeUntil hsep.hpR hsep.hv_pR hvy.symm hy1 pR2.end_mem_support
  have hpR2_not_x : x ∉ pR2.support := fun hx2' ↦
    notMem_dropUntil_of_mem_takeUntil hsep.hpR hsep.hv_pR hvx.symm pR1.start_mem_support hx2'
  have hpR1_inter_V2 : ∀ z ∈ pR1.support, z ∈ V₂ → z = x := fun z hz1 hz2 ↦
    (hsep.hpR_inter z (hpR1_sub z hz1) hz2).resolve_right (fun hEq ↦ hpR1_not_y (hEq ▸ hz1))
  have hpR2_inter_V2 : ∀ z ∈ pR2.support, z ∈ V₂ → z = y := fun z hz1 hz2 ↦
    (hsep.hpR_inter z (hpR2_sub z hz1) hz2).resolve_left (fun hEq ↦ hpR2_not_x (hEq ▸ hz1))
  have hpR1_not_edge_V2 : ∀ a b : V, a ∈ V₂ → b ∈ V₂ → s(a, b) ∉ pR1.edges := fun a b ha hb hm ↦ by
    have h1 := hpR1_inter_V2 a (pR1.fst_mem_support_of_mem_edges hm) ha
    have h2 := hpR1_inter_V2 b (pR1.snd_mem_support_of_mem_edges hm) hb
    exact (pR1.adj_of_mem_edges hm).ne (h1.trans h2.symm)
  have hpR2_not_edge_V2 : ∀ a b : V, a ∈ V₂ → b ∈ V₂ → s(a, b) ∉ pR2.edges := fun a b ha hb hm ↦ by
    have h1 := hpR2_inter_V2 a (pR2.fst_mem_support_of_mem_edges hm) ha
    have h2 := hpR2_inter_V2 b (pR2.snd_mem_support_of_mem_edges hm) hb
    exact (pR2.adj_of_mem_edges hm).ne (h1.trans h2.symm)
  have hpR12_disj_edges : ∀ e' : Sym2 V, e' ∈ pR1.edges → e' ∉ pR2.edges := fun e' he1 he2 ↦ by
    have hnd : (pR1.append pR2).edges.Nodup := hpR_spec ▸ hsep.hpR.edges_nodup
    rw [Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 e' he1 e' he2 rfl
  -- Define the edge arcs `α₁ : ν x → ν v` and `α₂ : ν v → ν y`.
  let α₁ : _root_.Path (ν x) (ν v) := walkPath γ pR1
  let α₂ : _root_.Path (ν v) (ν y) := walkPath γ pR2
  have hα₁_inj : Injective α₁ := hCG.outer.drawing.injective_walkPath hpR1_path hvx.symm
  have hα₂_inj : Injective α₂ := hCG.outer.drawing.injective_walkPath hpR2_path hvy
  let γ₂'' : ∀ ⦃a b : V₂''⦄, G₂''.Adj a b → _root_.Path (ν a.1) (ν b.1) := fun a b hab ↦
    if h2 : a.1 ∈ V₂ ∧ b.1 ∈ V₂ then
      γ ((hadj_iff a b).mp hab |>.elim (fun h ↦ h.2.2) (fun h ↦
        h.elim (fun h1 ↦ (hv_not2 (h1.1 ▸ h2.1)).elim) (fun h1 ↦ (hv_not2 (h1.1 ▸ h2.2)).elim)))
    else if hxv : a = x' ∧ b = v' then hxv.1.symm ▸ hxv.2.symm ▸ α₁
    else if hvx' : a = v' ∧ b = x' then hvx'.1.symm ▸ hvx'.2.symm ▸ α₁.symm
    else if hvy' : a = v' ∧ b = y' then hvy'.1.symm ▸ hvy'.2.symm ▸ α₂
    else
      have hyv : a = y' ∧ b = v' := by
        rcases (hadj_iff a b).mp hab with ⟨ha, hb, -⟩ | ⟨haw, hbx | hby⟩ | ⟨hbw, hax | hay⟩
        · exact (h2 ⟨ha, hb⟩).elim
        · exact (hvx' ⟨Subtype.ext haw, Subtype.ext hbx⟩).elim
        · exact (hvy' ⟨Subtype.ext haw, Subtype.ext hby⟩).elim
        · exact (hxv ⟨Subtype.ext hax, Subtype.ext hbw⟩).elim
        · exact ⟨Subtype.ext hay, Subtype.ext hbw⟩
      hyv.1.symm ▸ hyv.2.symm ▸ α₂.symm
  have hγ_old : ∀ ⦃a b : V₂''⦄ (hab : G₂''.Adj a b) (ha : a.1 ∈ V₂) (hb : b.1 ∈ V₂)
      (hG : G.Adj a.1 b.1), γ₂'' hab = γ hG := fun a b hab ha hb _ ↦ by
    simp only [γ₂'', ha, hb, and_self, ↓reduceDIte]
  have hx'v' : x' ≠ v' := fun h ↦ hvx (congrArg Subtype.val h).symm
  have hy'v' : y' ≠ v' := fun h ↦ hvy (congrArg Subtype.val h).symm
  have hx'y' : x' ≠ y' := fun h ↦ hsep.hxy (congrArg Subtype.val h)
  have hv'_not2 : v'.1 ∉ V₂ := hv_not2
  have hγ_vx_range : ∀ ⦃a b : V₂''⦄ (hab : G₂''.Adj a b),
      (a = x' ∧ b = v') ∨ (a = v' ∧ b = x') → range (γ₂'' hab) = range α₁ := by
    intro a b hab hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [γ₂'', hv'_not2, and_false, ↓reduceDIte, and_self]
    · simp only [γ₂'', hv'_not2, false_and, ↓reduceDIte, hx'v'.symm, and_self]
      exact _root_.Path.symm_range α₁
  have hγ_vy_range : ∀ ⦃a b : V₂''⦄ (hab : G₂''.Adj a b),
      (a = v' ∧ b = y') ∨ (a = y' ∧ b = v') → range (γ₂'' hab) = range α₂ := by
    intro a b hab hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [γ₂'', hv'_not2, false_and, ↓reduceDIte, hx'v'.symm, hx'y'.symm, and_false,
        and_self]
    · simp only [γ₂'', hv'_not2, and_false, ↓reduceDIte, hx'y'.symm, hy'v', false_and]
      exact _root_.Path.symm_range α₂
  have hγ_vx_ioo : ∀ ⦃a b : V₂''⦄ (hab : G₂''.Adj a b),
      (a = x' ∧ b = v') ∨ (a = v' ∧ b = x') →
      γ₂'' hab '' Ioo (0 : I) 1 = α₁ '' Ioo (0 : I) 1 := by
    intro a b hab hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [γ₂'', hv'_not2, and_false, ↓reduceDIte, and_self]
    · simp only [γ₂'', hv'_not2, false_and, ↓reduceDIte, hx'v'.symm, and_self]
      exact image_Ioo_symm_eq hα₁_inj
  have hγ_vy_ioo : ∀ ⦃a b : V₂''⦄ (hab : G₂''.Adj a b),
      (a = v' ∧ b = y') ∨ (a = y' ∧ b = v') →
      γ₂'' hab '' Ioo (0 : I) 1 = α₂ '' Ioo (0 : I) 1 := by
    intro a b hab hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [γ₂'', hv'_not2, false_and, ↓reduceDIte, hx'v'.symm, hx'y'.symm, and_false,
        and_self]
    · simp only [γ₂'', hv'_not2, and_false, ↓reduceDIte, hx'y'.symm, hy'v', false_and]
      exact image_Ioo_symm_eq hα₂_inj
  -- Classify every edge of `G₂''` into: old (`V₂`), `vx`, or `vy`.
  have hclass : ∀ ⦃a b : V₂''⦄, G₂''.Adj a b →
      (a.1 ∈ V₂ ∧ b.1 ∈ V₂ ∧ G.Adj a.1 b.1) ∨
      ((a = x' ∧ b = v') ∨ (a = v' ∧ b = x')) ∨
      ((a = v' ∧ b = y') ∨ (a = y' ∧ b = v')) := fun a b hab ↦ by
    rcases (hadj_iff a b).mp hab with h1 | ⟨haw, hbx | hby⟩ | ⟨hbw, hax | hay⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Or.inr ⟨Subtype.ext haw, Subtype.ext hbx⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext haw, Subtype.ext hby⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨Subtype.ext hax, Subtype.ext hbw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Subtype.ext hay, Subtype.ext hbw⟩))
  -- Verify `IsPlanarDrawing` for `G₂''`.
  have hdisj_G_α1 : ∀ {a b : V} (ha : a ∈ V₂) (hb : b ∈ V₂) (hG : G.Adj a b),
      Disjoint (γ hG '' Ioo (0 : I) 1) (α₁ '' Ioo (0 : I) 1) := by
    intro a b ha hb hG
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rw [hCG.outer.drawing.mem_walkPath_image_Ioo_iff hpR1_path hvx.symm] at hz2
    rcases hz2 with ⟨w, -, -, -, rfl⟩ | ⟨p, q, hpq, he1, hioo⟩
    · exact hCG.outer.drawing.vertex_notMem_image_Ioo hG w hz1
    · have hne : s(a, b) ≠ s(p, q) := fun hEq ↦ hpR1_not_edge_V2 a b ha hb (hEq ▸ he1)
      exact disjoint_left.mp (hCG.outer.drawing.disjoint_image_Ioo hG hpq hne) hz1 hioo
  have hdisj_G_α2 : ∀ {a b : V} (ha : a ∈ V₂) (hb : b ∈ V₂) (hG : G.Adj a b),
      Disjoint (γ hG '' Ioo (0 : I) 1) (α₂ '' Ioo (0 : I) 1) := by
    intro a b ha hb hG
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rw [hCG.outer.drawing.mem_walkPath_image_Ioo_iff hpR2_path hvy] at hz2
    rcases hz2 with ⟨w, -, -, -, rfl⟩ | ⟨p, q, hpq, he2, hioo⟩
    · exact hCG.outer.drawing.vertex_notMem_image_Ioo hG w hz1
    · have hne : s(a, b) ≠ s(p, q) := fun hEq ↦ hpR2_not_edge_V2 a b ha hb (hEq ▸ he2)
      exact disjoint_left.mp (hCG.outer.drawing.disjoint_image_Ioo hG hpq hne) hz1 hioo
  have hdisj_α1_α2 : Disjoint (α₁ '' Ioo (0 : I) 1) (α₂ '' Ioo (0 : I) 1) := by
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rw [hCG.outer.drawing.mem_walkPath_image_Ioo_iff hpR1_path hvx.symm] at hz1
    rw [hCG.outer.drawing.mem_walkPath_image_Ioo_iff hpR2_path hvy] at hz2
    rcases hz1 with ⟨w1, hw1, -, hw1v, rfl⟩ | ⟨p1, q1, hpq1, he1, hioo1⟩
    · rcases hz2 with ⟨w2, hw2, -, -, hEq⟩ | ⟨p2, q2, hpq2, -, hioo2⟩
      · have hw12 : w1 = w2 := hCG.outer.drawing.injective_vertex hEq
        exact notMem_dropUntil_of_mem_takeUntil hsep.hpR hsep.hv_pR hw1v hw1 (hw12 ▸ hw2)
      · exact hCG.outer.drawing.vertex_notMem_image_Ioo hpq2 w1 hioo2
    · rcases hz2 with ⟨w2, -, -, -, rfl⟩ | ⟨p2, q2, hpq2, he2, hioo2⟩
      · exact hCG.outer.drawing.vertex_notMem_image_Ioo hpq1 w2 hioo1
      · have hne : s(p1, q1) ≠ s(p2, q2) := fun hEq ↦ hpR12_disj_edges _ he1 (hEq ▸ he2)
        exact disjoint_left.mp (hCG.outer.drawing.disjoint_image_Ioo hpq1 hpq2 hne) hioo1 hioo2
  have hdraw'' : G₂''.IsPlanarDrawing (ν ∘ Subtype.val) γ₂'' := by
    rw [isPlanarDrawing_iff]
    refine ⟨hCG.outer.drawing.injective_vertex.comp Subtype.val_injective, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rcases hclass hab with ⟨ha, hb, hG⟩ | h1 | h2
      · rw [hγ_old hab ha hb hG]; exact hCG.outer.drawing.injective_arc hG
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [γ₂'', hv'_not2, and_false, ↓reduceDIte, and_self]; exact hα₁_inj
        · simp only [γ₂'', hv'_not2, false_and, ↓reduceDIte, hx'v'.symm, and_self]
          exact (_root_.Path.injective_symm_iff α₁).mpr hα₁_inj
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [γ₂'', hv'_not2, false_and, ↓reduceDIte, hx'v'.symm, hx'y'.symm, and_false,
            and_self]
          exact hα₂_inj
        · simp only [γ₂'', hv'_not2, and_false, ↓reduceDIte, hx'y'.symm, hy'v', false_and]
          exact (_root_.Path.injective_symm_iff α₂).mpr hα₂_inj
    · intro a b hab
      rcases hclass hab with ⟨ha, hb, hG⟩ | h1 | h2
      · rw [hγ_old hab.symm hb ha hG.symm, hγ_old hab ha hb hG]
        exact hCG.outer.drawing.range_symm hG
      · rw [hγ_vx_range hab.symm (h1.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)),
          hγ_vx_range hab h1]
      · rw [hγ_vy_range hab.symm (h2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)),
          hγ_vy_range hab h2]
    · intro a b hab w
      rcases hclass hab with ⟨ha, hb, hG⟩ | h1 | h2
      · rw [hγ_old hab ha hb hG]; exact hCG.outer.drawing.vertex_notMem_image_Ioo hG w.1
      · rw [hγ_vx_ioo hab h1, hCG.outer.drawing.mem_walkPath_image_Ioo_iff hpR1_path hvx.symm]
        rintro (⟨z, hz1, hzx, hzv, hEq⟩ | ⟨p, q, hpq, -, hioo⟩)
        · have hzw : w.1 = z := hCG.outer.drawing.injective_vertex hEq
          rcases w.2 with hwv | hw2
          · exact hzv (hzw.symm.trans hwv)
          · exact hzx (hpR1_inter_V2 z hz1 (hzw ▸ hw2))
        · exact hCG.outer.drawing.vertex_notMem_image_Ioo hpq w.1 hioo
      · rw [hγ_vy_ioo hab h2, hCG.outer.drawing.mem_walkPath_image_Ioo_iff hpR2_path hvy]
        rintro (⟨z, hz2, hzv, hzy, hEq⟩ | ⟨p, q, hpq, -, hioo⟩)
        · have hzw : w.1 = z := hCG.outer.drawing.injective_vertex hEq
          rcases w.2 with hwv | hw2
          · exact hzv (hzw.symm.trans hwv)
          · exact hzy (hpR2_inter_V2 z hz2 (hzw ▸ hw2))
        · exact hCG.outer.drawing.vertex_notMem_image_Ioo hpq w.1 hioo
    · intro a b c d hab hcd hne
      rcases hclass hab with ⟨ha, hb, hG1⟩ | h1 | h2 <;>
        rcases hclass hcd with ⟨hc, hd, hG2⟩ | h3 | h4
      · rw [hγ_old hab ha hb hG1, hγ_old hcd hc hd hG2]
        refine hCG.outer.drawing.disjoint_image_Ioo hG1 hG2 fun hEq ↦ hne ?_
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Subtype.ext h1, Subtype.ext h2]
        · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
      · rw [hγ_old hab ha hb hG1, hγ_vx_ioo hcd h3]; exact hdisj_G_α1 ha hb hG1
      · rw [hγ_old hab ha hb hG1, hγ_vy_ioo hcd h4]; exact hdisj_G_α2 ha hb hG1
      · rw [hγ_vx_ioo hab h1, hγ_old hcd hc hd hG2]; exact (hdisj_G_α1 hc hd hG2).symm
      · exfalso
        have hEq1 : s(a, b) = s(x', v') := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hEq2 : s(c, d) = s(x', v') := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        exact hne (hEq1.trans hEq2.symm)
      · rw [hγ_vx_ioo hab h1, hγ_vy_ioo hcd h4]; exact hdisj_α1_α2
      · rw [hγ_vy_ioo hab h2, hγ_old hcd hc hd hG2]; exact (hdisj_G_α2 hc hd hG2).symm
      · rw [hγ_vy_ioo hab h2, hγ_vx_ioo hcd h3]; exact hdisj_α1_α2.symm
      · exfalso
        have hEq1 : s(a, b) = s(v', y') := by
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hEq2 : s(c, d) = s(v', y') := by
          rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        exact hne (hEq1.trans hEq2.symm)
  -- Build outer cycle `C₂'' = v' :: pL.support`.
  let C_pL : List V₂'' := pL.support.attach.map fun ⟨z, hz⟩ ↦ ⟨z, Or.inr (hsep.hpL_sub z hz)⟩
  let C₂'' : List V₂'' := v' :: C_pL
  have hC_map : C₂''.map Subtype.val = v :: pL.support := by simp [C₂'', C_pL, v']
  have hC_len : C₂''.length = pL.support.length + 1 := by
    have := congrArg List.length hC_map; simpa using this
  have hC_get : ∀ (i : ℕ) (hi : i < C₂''.length),
      (C₂''[i]'hi).1 = (v :: pL.support)[i]'(by simpa [hC_len] using hi) := fun i hi ↦ by
    have h1 := congrArg (fun M ↦ M[i]?) hC_map
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by simpa [hC_len] using hi : i < (v :: pL.support).length),
      Option.map_some, Option.some.injEq] at h1
    exact h1
  have hC_0 : C₂''[0]'(by omega) = v' := rfl
  have hC_1 : C₂''[1]'(by have := hsep.hpL_len; omega) = x' := Subtype.ext (by
    rw [hC_get 1 (by have := hsep.hpL_len; omega)]
    simp only [List.getElem_cons_succ, ← List.head_eq_getElem_zero (Walk.support_ne_nil pL),
      Walk.head_support]
    rfl)
  have hC_last : C₂''[C₂''.length - 1]'(by have := hsep.hpL_len; omega) = y' := Subtype.ext (by
    rw [hC_get (C₂''.length - 1) (by have := hsep.hpL_len; omega)]
    have hne : pL.support ≠ [] := Walk.support_ne_nil pL
    have hne' : v :: pL.support ≠ [] := List.cons_ne_nil v _
    have hlen' : (v :: pL.support).length = C₂''.length := by simp [hC_len]
    have hidx : (v :: pL.support)[C₂''.length - 1]'(by have := hsep.hpL_len; omega) =
        (v :: pL.support).getLast hne' := by
      rw [List.getLast_eq_getElem hne']; congr 1; omega
    rw [hidx, List.getLast_cons hne, Walk.getLast_support])
  have hC_nodup : C₂''.Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [hC_map, List.nodup_cons]
    exact ⟨fun hvL ↦ hv_not2 (hsep.hpL_sub v hvL), hsep.hpL.support_nodup⟩
  have hC_cyc : IsSimpleCycle G₂'' C₂'' := by
    have hlenL := hsep.hpL_len
    refine ⟨hC_nodup, by omega, fun i hi ↦ ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C₂''.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hC_0, hC_1]
      exact (hadj_iff v' x').mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · by_cases hilast : i = C₂''.length - 1
      · subst hilast
        have hmod : (C₂''.length - 1 + 1) % C₂''.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod, hC_last, hC_0]
        exact (hadj_iff y' v').mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
      · have hi1 : i + 1 < C₂''.length := by omega
        have hmod : (i + 1) % C₂''.length = i + 1 := Nat.mod_eq_of_lt hi1
        simp only [hmod]
        have h1 : (C₂''[i]'hi).1 = pL.support[i - 1]'(by omega) := by
          rw [hC_get i hi]
          cases i with
          | zero => exact (hi0 rfl).elim
          | succ k => simp
        have h2 : (C₂''[i + 1]'hi1).1 = pL.support[i]'(by omega) := by
          rw [hC_get (i + 1) hi1]; simp
        have hGadj : G.Adj (C₂''[i]'hi).1 (C₂''[i + 1]'hi1).1 := by
          rw [h1, h2]
          have hch := isAdjChain_support pL (i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          simpa only [hidx] using hch
        exact (hadj_iff _ _).mpr (Or.inl ⟨hsep.hpL_sub _ (h1 ▸ List.getElem_mem _),
          hsep.hpL_sub _ (h2 ▸ List.getElem_mem _), hGadj⟩)
  have hpL_edges_in_C₂'' : ∀ a b : V₂'', s(a.1, b.1) ∈ pL.edges → s(a, b) ∈ cycleEdgeSet C₂'' := by
    intro a b heL
    rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem] at heL
    obtain ⟨j, hj_zip, hj_eq⟩ := heL
    have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
        pL.support.length - 1 := by simp
    simp only [List.getElem_zipWith, List.getElem_tail] at hj_eq
    have hj1 : j + 1 < C₂''.length := by omega
    have hj2 : j + 1 + 1 < C₂''.length := by omega
    have hmod : (j + 1 + 1) % C₂''.length = j + 1 + 1 := Nat.mod_eq_of_lt hj2
    refine ⟨j + 1, hj1, ?_⟩
    simp only [hmod]
    have h1 : (C₂''[j + 1]'hj1).1 = pL.support[j]'(by omega) := by rw [hC_get (j + 1) hj1]; simp
    have h2 : (C₂''[j + 1 + 1]'hj2).1 = pL.support[j + 1]'(by omega) := by
      rw [hC_get (j + 1 + 1) hj2]; simp
    rw [← h1, ← h2] at hj_eq
    rcases Sym2.eq_iff.mp hj_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [Subtype.ext h1'.symm, Subtype.ext h2'.symm]
    · rw [Subtype.ext h1'.symm, Subtype.ext h2'.symm, Sym2.eq_swap]
  have hvx_mem_C : s(v', x') ∈ cycleEdgeSet C₂'' := by
    have hlenL := hsep.hpL_len
    refine ⟨0, by omega, ?_⟩
    have hmod : (0 + 1) % C₂''.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod, hC_0, hC_1]
  have hvy_mem_C : s(y', v') ∈ cycleEdgeSet C₂'' := by
    have hlenL := hsep.hpL_len
    refine ⟨C₂''.length - 1, by omega, ?_⟩
    have hmod : (C₂''.length - 1 + 1) % C₂''.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod, hC_last, hC_0]
  -- Show `cycleCurve (ν ∘ Subtype.val) γ₂'' C₂'' = cycleCurve ν γ C`.
  have hcurve_eq : cycleCurve (ν ∘ Subtype.val) γ₂'' C₂'' = cycleCurve ν γ C := by
    have hC_curve : cycleCurve ν γ C = range (walkPath γ pL) ∪ range (walkPath γ pR) :=
      cycleCurve_eq_range_union hCG.outer.drawing hsep.hxy hsep.hC_edges
    have hpR_union : range (walkPath γ pR) = range α₁ ∪ range α₂ := by
      ext z
      rw [mem_union, mem_range_walkPath_iff_edges hCG.outer.drawing pR,
        mem_range_walkPath_iff_edges hCG.outer.drawing pR1,
        mem_range_walkPath_iff_edges hCG.outer.drawing pR2]
      have hedges : ∀ e' : Sym2 V, e' ∈ pR.edges ↔ e' ∈ pR1.edges ∨ e' ∈ pR2.edges := fun e' ↦ by
        rw [← hpR_spec, Walk.edges_append, List.mem_append]
      constructor
      · rintro (rfl | ⟨a, b, hab, heR, hz⟩)
        · exact Or.inl (Or.inl rfl)
        · rcases (hedges _).mp heR with h1 | h2
          · exact Or.inl (Or.inr ⟨a, b, hab, h1, hz⟩)
          · exact Or.inr (Or.inr ⟨a, b, hab, h2, hz⟩)
      · rintro ((rfl | ⟨a, b, hab, h1, hz⟩) | (rfl | ⟨a, b, hab, h2, hz⟩))
        · exact Or.inl rfl
        · exact Or.inr ⟨a, b, hab, (hedges _).mpr (Or.inl h1), hz⟩
        · have hv_mem : ν v ∈ range (walkPath γ pR) :=
            vertex_mem_range_walkPath hCG.outer.drawing pR hsep.hv_pR
          exact (mem_range_walkPath_iff_edges hCG.outer.drawing pR).mp hv_mem
        · exact Or.inr ⟨a, b, hab, (hedges _).mpr (Or.inr h2), hz⟩
    rw [hC_curve, hpR_union]
    ext z
    simp only [mem_cycleCurve_iff, mem_union]
    constructor
    · rintro ⟨a, b, hab, ⟨i, hi, heq⟩, hz⟩
      rcases hclass hab with ⟨ha, hb, hG⟩ | h1 | h2
      · rw [hγ_old hab ha hb hG] at hz
        have hlenL := hsep.hpL_len
        have hi0 : i ≠ 0 := fun h0 ↦ by
          subst h0
          have hmod : (0 + 1) % C₂''.length = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, hC_0, hC_1] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv_not2 ha
          · exact hv_not2 hb
        have hilast : i ≠ C₂''.length - 1 := fun hl ↦ by
          subst hl
          have hmod : (C₂''.length - 1 + 1) % C₂''.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [hmod, hC_last, hC_0] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv_not2 hb
          · exact hv_not2 ha
        have hi1 : i + 1 < C₂''.length := by omega
        have hmod : (i + 1) % C₂''.length = i + 1 := Nat.mod_eq_of_lt hi1
        simp only [hmod] at heq
        have h1' : (C₂''[i]'hi).1 = pL.support[i - 1]'(by omega) := by
          rw [hC_get i hi]; cases i with | zero => exact (hi0 rfl).elim | succ k => simp
        have h2' : (C₂''[i + 1]'hi1).1 = pL.support[i]'(by omega) := by
          rw [hC_get (i + 1) hi1]; simp
        have he_pL : s(a.1, b.1) ∈ pL.edges := by
          have he_eq : s(a.1, b.1) = s(pL.support[i - 1]'(by omega), pL.support[i]'(by omega)) := by
            rw [← h1', ← h2']
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          rw [he_eq, Walk.edges_eq_zipWith_support, List.mem_iff_getElem]
          have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
              pL.support.length - 1 := by simp
          refine ⟨i - 1, by omega, ?_⟩
          simp only [List.getElem_zipWith, List.getElem_tail]
          have hidx : i - 1 + 1 = i := by omega
          simp only [hidx]
        exact Or.inl ((mem_range_walkPath_iff_edges hCG.outer.drawing pL).mpr
          (Or.inr ⟨a.1, b.1, hG, he_pL, hz⟩))
      · rw [hγ_vx_range hab h1] at hz; exact Or.inr (Or.inl hz)
      · rw [hγ_vy_range hab h2] at hz; exact Or.inr (Or.inr hz)
    · rintro (hzL | hz1 | hz2)
      · rw [mem_range_walkPath_iff_edges hCG.outer.drawing pL] at hzL
        rcases hzL with rfl | ⟨a, b, hab, heL, hz⟩
        · have hvx_adj : G₂''.Adj v' x' := (hadj_iff v' x').mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
          refine ⟨v', x', hvx_adj, hvx_mem_C, ?_⟩
          rw [hγ_vx_range hvx_adj (Or.inr ⟨rfl, rfl⟩)]
          exact α₁.source_mem_range
        · have ha2 : a ∈ V₂ := hsep.hpL_sub a (pL.fst_mem_support_of_mem_edges heL)
          have hb2 : b ∈ V₂ := hsep.hpL_sub b (pL.snd_mem_support_of_mem_edges heL)
          let a' : V₂'' := ⟨a, Or.inr ha2⟩
          let b' : V₂'' := ⟨b, Or.inr hb2⟩
          have hab' : G₂''.Adj a' b' := (hadj_iff a' b').mpr (Or.inl ⟨ha2, hb2, hab⟩)
          refine ⟨a', b', hab', hpL_edges_in_C₂'' a' b' heL, ?_⟩
          rw [hγ_old hab' ha2 hb2 hab]
          exact hz
      · have hvx_adj : G₂''.Adj v' x' := (hadj_iff v' x').mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        refine ⟨v', x', hvx_adj, hvx_mem_C, ?_⟩
        rw [hγ_vx_range hvx_adj (Or.inr ⟨rfl, rfl⟩)]
        exact hz1
      · have hyv_adj : G₂''.Adj y' v' := (hadj_iff y' v').mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
        refine ⟨y', v', hyv_adj, hvy_mem_C, ?_⟩
        rw [hγ_vy_range hyv_adj (Or.inr ⟨rfl, rfl⟩)]
        exact hz2
  have hOCD'' : IsOuterCycleDrawing G₂'' (ν ∘ Subtype.val) γ₂'' C₂'' := by
    refine ⟨hdraw'', hC_cyc, fun w ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [hcurve_eq]; exact hCG.outer.vertex_mem_filledHull w.1
    · rw [hcurve_eq]
      rcases hclass hab with ⟨ha, hb, hG⟩ | h1 | h2
      · rw [hγ_old hab ha hb hG]; exact hCG.outer.edge_subset_filledHull hG
      · rw [hγ_vx_range hab h1]; exact hCG.outer.walkPath_range_subset_filledHull pR1
      · rw [hγ_vy_range hab h2]; exact hCG.outer.walkPath_range_subset_filledHull pR2
  -- Prove `conn2` and `noInnerTwoCut` for `G₂''` using `twoCutSplit_circuit` on `G₂'`.
  obtain ⟨C₂', γ₂', hCG₂', hC₂'_map, -⟩ :=
    twoCutSplit_circuit hCG hsep.hxy hx2 hy2 hsep.hpL hsep.hpR hsep.hinter_path hsep.hC_edges
      hsep.hpL_sub hsep.hpR_inter hsep.hpL_len hsep.hcut2
  let G₂' : SimpleGraph V₂ := addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩
  -- Helper: lift any walk in `G₂'` to a walk in `G₂''` replacing `s(x, y)` by `x' - v' - y'`.
  have lift_G2' : ∀ {a b : V₂} (q : G₂'.Walk a b),
      ∃ r : G₂''.Walk ⟨a.1, Or.inr a.2⟩ ⟨b.1, Or.inr b.2⟩,
        ∀ t ∈ r.support, t = v' ∨ ∃ s ∈ q.support, s.1 = t.1 := by
    intro a b q
    induction q with
    | nil => exact ⟨Walk.nil, fun t ht ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at ht
        exact Or.inr ⟨_, by simp, congrArg Subtype.val ht.symm⟩⟩
    | @cons a1 a2 b0 h12 q' ih =>
      obtain ⟨r', hr'⟩ := ih
      have hvx_adj : G₂''.Adj x' v' := (hadj_iff x' v').mpr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
      have hvy_adj : G₂''.Adj v' y' := (hadj_iff v' y').mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
      rcases addEdge_adj.mp h12 with hG12 | ⟨hEq, -⟩
      · have h12'' : G₂''.Adj ⟨a1.1, Or.inr a1.2⟩ ⟨a2.1, Or.inr a2.2⟩ :=
          (hadj_iff _ _).mpr (Or.inl ⟨a1.2, a2.2, hG12⟩)
        refine ⟨Walk.cons h12'' r', fun t ht ↦ ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inr ⟨a1, by simp, rfl⟩
        · rcases hr' t ht' with hv | ⟨s, hs, hst⟩
          · exact Or.inl hv
          · exact Or.inr ⟨s, List.mem_cons_of_mem a1 hs, hst⟩
      · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha1x : (⟨a1.1, Or.inr a1.2⟩ : V₂'') = x' :=
            Subtype.ext (congrArg (fun t : V₂ ↦ t.1) h1)
          have ha2y : (⟨a2.1, Or.inr a2.2⟩ : V₂'') = y' :=
            Subtype.ext (congrArg (fun t : V₂ ↦ t.1) h2)
          let step : G₂''.Walk ⟨a1.1, Or.inr a1.2⟩ ⟨a2.1, Or.inr a2.2⟩ :=
            (Walk.cons hvx_adj (Walk.cons hvy_adj Walk.nil)).copy ha1x.symm ha2y.symm
          refine ⟨step.append r', fun t ht ↦ ?_⟩
          rcases (Walk.mem_support_append_iff step r').mp ht with hst | htr
          · simp only [step, Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl | rfl
            · exact Or.inr ⟨a1, by simp, congrArg (fun t : V₂ ↦ t.1) h1⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨a2, List.mem_cons_of_mem a1 q'.start_mem_support,
                congrArg (fun t : V₂ ↦ t.1) h2⟩
          · rcases hr' t htr with hv | ⟨s, hs, hst⟩
            · exact Or.inl hv
            · exact Or.inr ⟨s, List.mem_cons_of_mem a1 hs, hst⟩
        · have ha1y : (⟨a1.1, Or.inr a1.2⟩ : V₂'') = y' :=
            Subtype.ext (congrArg (fun t : V₂ ↦ t.1) h1)
          have ha2x : (⟨a2.1, Or.inr a2.2⟩ : V₂'') = x' :=
            Subtype.ext (congrArg (fun t : V₂ ↦ t.1) h2)
          let step : G₂''.Walk ⟨a1.1, Or.inr a1.2⟩ ⟨a2.1, Or.inr a2.2⟩ :=
            (Walk.cons hvy_adj.symm (Walk.cons hvx_adj.symm Walk.nil)).copy ha1y.symm ha2x.symm
          refine ⟨step.append r', fun t ht ↦ ?_⟩
          rcases (Walk.mem_support_append_iff step r').mp ht with hst | htr
          · simp only [step, Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hst
            rcases hst with rfl | rfl | rfl
            · exact Or.inr ⟨a1, by simp, congrArg (fun t : V₂ ↦ t.1) h1⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨a2, List.mem_cons_of_mem a1 q'.start_mem_support,
                congrArg (fun t : V₂ ↦ t.1) h2⟩
          · rcases hr' t htr with hv | ⟨s, hs, hst⟩
            · exact Or.inl hv
            · exact Or.inr ⟨s, List.mem_cons_of_mem a1 hs, hst⟩
  -- Helper: lift any walk in `G` staying in `V₂` to a walk in `G₂''` avoiding `v'`.
  have lift_in_V2 : ∀ {a b : V} (q : G.Walk a b) (hq : ∀ s ∈ q.support, s ∈ V₂),
      ∃ r : G₂''.Walk ⟨a, Or.inr (hq a q.start_mem_support)⟩
        ⟨b, Or.inr (hq b q.end_mem_support)⟩,
        r.support.map Subtype.val = q.support := by
    intro a b q hq
    induction q with
    | nil => exact ⟨Walk.nil, rfl⟩
    | @cons a1 a2 _ h12 q' ih =>
      have ha1 := hq a1 (by simp)
      have ha2 := hq a2 (by simp)
      obtain ⟨r', hr'⟩ := ih (fun s hs ↦ hq s (List.mem_cons_of_mem a1 hs))
      exact ⟨Walk.cons ((hadj_iff _ _).mpr (Or.inl ⟨ha1, ha2, h12⟩)) r', by simp [hr']⟩
  have hmem_C₂'' : ∀ z : V₂'', z.1 ∈ pL.support → z ∈ C₂'' := fun z hz ↦ by
    have hm : z.1 ∈ C₂''.map Subtype.val := hC_map ▸ List.mem_cons_of_mem v hz
    rw [List.mem_map] at hm
    obtain ⟨t, ht, htz⟩ := hm
    exact (show z = t from Subtype.ext htz.symm) ▸ ht
  have hvx_adj : G₂''.Adj v' x' := (hadj_iff v' x').mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have hvy_adj : G₂''.Adj v' y' := (hadj_iff v' y').mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  -- Prove `G₂''.Connected` and `¬ G₂''.IsCutVertex`.
  have hstay_V2 : ∀ {a b : V} (q : G.Walk a b), a ∈ V₂ → x ∉ q.support → y ∉ q.support →
      ∀ s ∈ q.support, s ∈ V₂ := fun q ha hqx hqy ↦ by
    induction q with
    | nil => intro s hs; simp only [Walk.support_nil, List.mem_singleton] at hs; exact hs ▸ ha
    | @cons a1 a2 _ h12 q' ih =>
      have ha1x : a1 ≠ x := fun h ↦ hqx (by simp [h])
      have ha1y : a1 ≠ y := fun h ↦ hqy (by simp [h])
      have ha2 := hsep.hcut2 a1 ha ha1x ha1y a2 h12
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ha
      · exact ih ha2 (fun hm ↦ hqx (List.mem_cons_of_mem a1 hm))
          (fun hm ↦ hqy (List.mem_cons_of_mem a1 hm)) s hs'
  have hV2_to_x : ∀ a : V₂'', a ≠ v' → ∃ r : G₂''.Walk a x', v' ∉ r.support := by
    intro a hav
    have ha2 : a.1 ∈ V₂ := a.2.resolve_left (fun h ↦ hav (Subtype.ext h))
    by_cases hax : a.1 = x
    · exact ⟨(Walk.nil : G₂''.Walk x' x').copy (Subtype.ext hax).symm rfl, by
        simp [Walk.support_copy, hx'v'.symm]⟩
    · by_cases hay : a.1 = y
      · obtain ⟨rpL, hrpLs⟩ := lift_in_V2 pL.reverse (fun s hs ↦
          hsep.hpL_sub s (by simpa [Walk.support_reverse] using hs))
        refine ⟨rpL.copy (Subtype.ext hay).symm rfl, fun hv_mem ↦ ?_⟩
        rw [Walk.support_copy] at hv_mem
        have hvL : v ∈ pL.support := by
          have : v ∈ rpL.support.map Subtype.val := List.mem_map.mpr ⟨v', hv_mem, rfl⟩
          rw [hrpLs, Walk.support_reverse, List.mem_reverse] at this
          exact this
        exact hv_not2 (hsep.hpL_sub v hvL)
      · obtain ⟨w, hwC, hwx, hwy, q, hqx, hqy⟩ := hCG.noInnerTwoCut x y a.1 hax hay
        have hq2 := hstay_V2 q ha2 hqx hqy
        have hwL : w ∈ pL.support :=
          hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hwC (hq2 w q.end_mem_support)
        let qtot : G.Walk a.1 x := q.append (pL.takeUntil w hwL).reverse
        have hqtot2 : ∀ s ∈ qtot.support, s ∈ V₂ := fun s hs ↦ by
          rcases (Walk.mem_support_append_iff q _).mp hs with h1 | h2
          · exact hq2 s h1
          · rw [Walk.support_reverse, List.mem_reverse] at h2
            exact hsep.hpL_sub s (pL.support_takeUntil_subset_support hwL h2)
        obtain ⟨r, hrs⟩ := lift_in_V2 qtot hqtot2
        refine ⟨r.copy (Subtype.ext rfl) (Subtype.ext rfl), fun hv_mem ↦ ?_⟩
        rw [Walk.support_copy] at hv_mem
        have hv2 : v ∈ V₂ := hqtot2 v (hrs ▸ List.mem_map.mpr ⟨v', hv_mem, rfl⟩)
        exact hv_not2 hv2
  have hG2''_conn : G₂''.Connected := by
    refine @SimpleGraph.Connected.mk V₂'' G₂'' (fun a b ↦ ?_) ⟨x'⟩
    have hto : ∀ c : V₂'', G₂''.Reachable c x' := fun c ↦ by
      by_cases hcv : c = v'
      · exact hcv ▸ hvx_adj.reachable
      · obtain ⟨r, -⟩ := hV2_to_x c hcv; exact ⟨r⟩
    exact (hto a).trans (hto b).symm
  have hG2''_ncut : ∀ z : V₂'', ¬ G₂''.IsCutVertex z := by
    intro z
    by_cases hzv : z = v'
    · subst hzv
      refine not_isCutVertex_of_forall_avoid fun a b hav hbv ↦ ?_
      obtain ⟨r1, hr1⟩ := hV2_to_x a hav
      obtain ⟨r2, hr2⟩ := hV2_to_x b hbv
      refine ⟨r1.append r2.reverse, fun hm ↦ ?_⟩
      rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hm with h1 | h2
      · exact hr1 h1
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
    · have hz2 : z.1 ∈ V₂ := z.2.resolve_left (fun h ↦ hzv (Subtype.ext h))
      let z2 : V₂ := ⟨z.1, hz2⟩
      refine not_isCutVertex_of_forall_avoid fun a b haz hbz ↦ ?_
      -- Step `a` and `b` into `V₂ \ {z}` if either is `v'`.
      have hstep_to_V2 : ∀ c : V₂'', c ≠ z →
          ∃ (c2 : V₂) (r : G₂''.Walk c ⟨c2.1, Or.inr c2.2⟩), c2 ≠ z2 ∧ z ∉ r.support := by
        intro c hcz
        by_cases hcv : c = v'
        · by_cases hzx : z.1 = x
          · refine ⟨⟨y, hy2⟩, (Walk.cons hvy_adj Walk.nil).copy hcv.symm rfl,
              fun hEq ↦ hsep.hxy (hzx.symm.trans (congrArg Subtype.val hEq).symm), fun hm ↦ ?_⟩
            simp only [Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hm
            rcases hm with h1 | h2
            · exact hzv h1
            · exact hsep.hxy (hzx.symm.trans (congrArg Subtype.val h2))
          · refine ⟨⟨x, hx2⟩, (Walk.cons hvx_adj Walk.nil).copy hcv.symm rfl,
              fun hEq ↦ hzx (congrArg Subtype.val hEq).symm, fun hm ↦ ?_⟩
            simp only [Walk.support_copy, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hm
            rcases hm with h1 | h2
            · exact hzv h1
            · exact hzx (congrArg Subtype.val h2)
        · have hc2 : c.1 ∈ V₂ := c.2.resolve_left (fun h ↦ hcv (Subtype.ext h))
          refine ⟨⟨c.1, hc2⟩, Walk.nil.copy (Subtype.ext rfl) rfl,
            fun hEq ↦ hcz (Subtype.ext (congrArg (fun t : V₂ ↦ t.1) hEq)), fun hm ↦ ?_⟩
          simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hm
          exact hcz hm.symm
      obtain ⟨a2, ra, ha2z, hraz⟩ := hstep_to_V2 a haz
      obtain ⟨b2, rb, hb2z, hrbz⟩ := hstep_to_V2 b hbz
      obtain ⟨q, hqz⟩ := hCG₂'.exists_walk_notMem ha2z hb2z
      obtain ⟨rmid, hrmid⟩ := lift_G2' q
      have hrmid_z : z ∉ rmid.support := fun hm ↦ by
        rcases hrmid z hm with h1 | ⟨s, hs, hsz⟩
        · exact hzv h1
        · exact hqz ((show z2 = s from Subtype.ext hsz.symm) ▸ hs)
      refine ⟨(ra.append rmid).append rb.reverse, fun hm ↦ ?_⟩
      rcases (Walk.mem_support_append_iff (ra.append rmid) rb.reverse).mp hm with h1 | h2
      · rcases (Walk.mem_support_append_iff ra rmid).mp h1 with h1a | h1b
        · exact hraz h1a
        · exact hrmid_z h1b
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hrbz h2
  have hcard3 : 3 ≤ Nat.card V₂'' := by
    have h3 : 3 ≤ Nat.card V₂ := hCG₂'.three_le_natCard
    rw [Nat.card_coe_set_eq] at h3 ⊢
    exact h3.trans (Set.ncard_le_ncard (Set.subset_insert v V₂) (Set.toFinite _))
  have hconn2'' : G₂''.IsVertexConnected 2 :=
    isVertexConnected_two_of_natCard hcard3 hG2''_conn hG2''_ncut
  -- Prove `noInnerTwoCut` for `G₂''`.
  have hnoInner'' : ∀ (a b t : V₂''), t ≠ a → t ≠ b →
      ∃ w ∈ C₂'', w ≠ a ∧ w ≠ b ∧ ∃ r : G₂''.Walk t w, a ∉ r.support ∧ b ∉ r.support := by
    intro a b t hta htb
    by_cases htC : t ∈ C₂''
    · exact ⟨t, htC, hta, htb, Walk.nil, fun hm ↦ hta (List.mem_singleton.mp hm).symm,
        fun hm ↦ htb (List.mem_singleton.mp hm).symm⟩
    · have htv : t ≠ v' := fun h ↦ htC (h ▸ List.mem_cons_self)
      have ht2 : t.1 ∈ V₂ := t.2.resolve_left (fun h ↦ htv (Subtype.ext h))
      have ht_notL : t.1 ∉ pL.support := fun h ↦ htC (hmem_C₂'' t h)
      have htx : t.1 ≠ x := fun h ↦ ht_notL (h ▸ pL.start_mem_support)
      have hty : t.1 ≠ y := fun h ↦ ht_notL (h ▸ pL.end_mem_support)
      -- Case 1: neither `a` nor `b` is `v'`.
      by_cases hav : a ≠ v' ∧ b ≠ v'
      · have ha2 : a.1 ∈ V₂ := a.2.resolve_left (fun h ↦ hav.1 (Subtype.ext h))
        have hb2 : b.1 ∈ V₂ := b.2.resolve_left (fun h ↦ hav.2 (Subtype.ext h))
        obtain ⟨w2, hw2C, hw2a, hw2b, q, hqa, hqb⟩ :=
          hCG₂'.noInnerTwoCut ⟨a.1, ha2⟩ ⟨b.1, hb2⟩ ⟨t.1, ht2⟩
            (fun hEq ↦ hta (Subtype.ext (congrArg (fun s : V₂ ↦ s.1) hEq)))
            (fun hEq ↦ htb (Subtype.ext (congrArg (fun s : V₂ ↦ s.1) hEq)))
        obtain ⟨r, hr⟩ := lift_G2' q
        have hwL : w2.1 ∈ pL.support := by
          rw [← hC₂'_map, List.mem_map]; exact ⟨w2, hw2C, rfl⟩
        let w : V₂'' := ⟨w2.1, Or.inr w2.2⟩
        refine ⟨w, hmem_C₂'' w hwL,
          fun hEq ↦ hw2a (Subtype.ext (congrArg (fun s : V₂'' ↦ s.1) hEq)),
          fun hEq ↦ hw2b (Subtype.ext (congrArg (fun s : V₂'' ↦ s.1) hEq)),
          r.copy (Subtype.ext rfl) rfl, fun hm ↦ ?_, fun hm ↦ ?_⟩
        · rw [Walk.support_copy] at hm
          rcases hr a hm with h1 | ⟨s, hs, hsa⟩
          · exact hav.1 h1
          · exact hqa ((show (⟨a.1, ha2⟩ : V₂) = s from Subtype.ext hsa.symm) ▸ hs)
        · rw [Walk.support_copy] at hm
          rcases hr b hm with h1 | ⟨s, hs, hsb⟩
          · exact hav.2 h1
          · exact hqb ((show (⟨b.1, hb2⟩ : V₂) = s from Subtype.ext hsb.symm) ▸ hs)
      · -- Case 2: at least one of `a, b` is `v'`. Handle uniformly by picking a vertex `c ∈ V₂`
        -- (equal to the non-`v'` one if it exists, else `x`) and using `hCG.noInnerTwoCut x c t.1`.
        have hex_one : ∃ c : V, c ≠ t.1 ∧ (∀ s : V₂'', s = a ∨ s = b → s = v' ∨ s.1 = c) := by
          by_cases ha : a = v'
          · by_cases hb : b = v'
            · exact ⟨x, htx.symm, fun s hs ↦ Or.inl (hs.elim (·.trans ha) (·.trans hb))⟩
            · exact ⟨b.1, fun h ↦ htb (Subtype.ext h.symm), fun s hs ↦
                hs.elim (fun h ↦ Or.inl (h.trans ha)) (fun h ↦ Or.inr (congrArg Subtype.val h))⟩
          · have hb : b = v' := by tauto
            exact ⟨a.1, fun h ↦ hta (Subtype.ext h.symm), fun s hs ↦
              hs.elim (fun h ↦ Or.inr (congrArg Subtype.val h)) (fun h ↦ Or.inl (h.trans hb))⟩
        obtain ⟨c, hct, hcover_ab⟩ := hex_one
        obtain ⟨w0, hw0C, hw0x, hw0c, q, hqx, hqc⟩ := hCG.noInnerTwoCut x c t.1 htx hct.symm
        -- Either `q` stays in `V₂`, or `q` exits `V₂` through `y` (since `x ∉ q.support`).
        by_cases hq_in : ∀ s ∈ q.support, s ∈ V₂
        · obtain ⟨r, hrs⟩ := lift_in_V2 q hq_in
          have hw0_2 : w0 ∈ V₂ := hq_in w0 q.end_mem_support
          let w : V₂'' := ⟨w0, Or.inr hw0_2⟩
          have hwL : w0 ∈ pL.support := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hw0C hw0_2
          have hnot_v : v' ∉ r.support := fun hm ↦
            hv_not2 (hq_in v (hrs ▸ List.mem_map.mpr ⟨v', hm, rfl⟩))
          have hnot_c : ∀ s : V₂'', s.1 = c → s ∉ r.support := fun s hsc hm ↦
            hqc (hsc ▸ hrs ▸ List.mem_map.mpr ⟨s, hm, rfl⟩)
          have hwa : w ≠ a := fun hEq ↦ by
            rcases hcover_ab a (Or.inl rfl) with hav' | hac
            · have hEq' : w0 = v := congrArg Subtype.val (hEq.trans hav')
              exact hv_not2 (hEq' ▸ hw0_2)
            · exact hw0c ((congrArg Subtype.val hEq).trans hac)
          have hwb : w ≠ b := fun hEq ↦ by
            rcases hcover_ab b (Or.inr rfl) with hbv' | hbc
            · have hEq' : w0 = v := congrArg Subtype.val (hEq.trans hbv')
              exact hv_not2 (hEq' ▸ hw0_2)
            · exact hw0c ((congrArg Subtype.val hEq).trans hbc)
          refine ⟨w, hmem_C₂'' w hwL, hwa, hwb, r.copy (Subtype.ext rfl) rfl,
            fun hm ↦ ?_, fun hm ↦ ?_⟩
          · rw [Walk.support_copy] at hm
            rcases hcover_ab a (Or.inl rfl) with hav' | hac
            · exact hnot_v (hav' ▸ hm)
            · exact hnot_c a hac hm
          · rw [Walk.support_copy] at hm
            rcases hcover_ab b (Or.inr rfl) with hbv' | hbc
            · exact hnot_v (hbv' ▸ hm)
            · exact hnot_c b hbc hm
        · -- `q` leaves `V₂`: find a prefix of `q` ending at `y` and staying inside `V₂`.
          have hpref : ∀ {u1 u2 : V} (g : G.Walk u1 u2), u1 ∈ V₂ →
              x ∉ g.support → (∃ z ∈ g.support, z ∉ V₂) →
              ∃ g0 : G.Walk u1 y, (∀ d ∈ g0.support, d ∈ V₂) ∧
                (∀ d ∈ g0.support, d ∈ g.support) := by
            intro u1 u2 g
            induction g with
            | nil =>
              intro hu1 _ ⟨z, hz, hz2⟩
              simp only [Walk.support_nil, List.mem_singleton] at hz
              exact (hz2 (hz ▸ hu1)).elim
            | @cons d1 d2 _ hd12 g' ih =>
              intro hd1 hgx ⟨z, hz, hz2⟩
              by_cases hd1y : d1 = y
              · subst hd1y
                exact ⟨Walk.nil,
                  fun d hd ↦ by
                    simp only [Walk.support_nil, List.mem_singleton] at hd
                    exact hd ▸ hy2,
                  fun d hd ↦ by
                    simp only [Walk.support_nil, List.mem_singleton] at hd
                    exact hd ▸ List.mem_cons_self⟩
              · have hd1x : d1 ≠ x := fun h ↦ hgx (by simp [h])
                have hd2 : d2 ∈ V₂ := hsep.hcut2 d1 hd1 hd1x hd1y d2 hd12
                have hz' : z ∈ g'.support := (List.mem_cons.mp hz).resolve_left
                  (fun h ↦ hz2 (h ▸ hd1))
                obtain ⟨g0, hg02, hg0s⟩ := ih hd2 (fun hm ↦ hgx (List.mem_cons_of_mem d1 hm))
                  ⟨z, hz', hz2⟩
                refine ⟨Walk.cons hd12 g0, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
                · rcases List.mem_cons.mp hd with rfl | hd'
                  · exact hd1
                  · exact hg02 d hd'
                · rcases List.mem_cons.mp hd with rfl | hd'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem d1 (hg0s d hd')
          push Not at hq_in
          obtain ⟨g0, hg02, hg0s⟩ := hpref q ht2 hqx hq_in
          obtain ⟨r, hrs⟩ := lift_in_V2 g0 hg02
          have hyc : y ≠ c := fun h ↦ hqc (hg0s y g0.end_mem_support |> (h ▸ ·))
          have hnot_v : v' ∉ r.support := fun hm ↦
            hv_not2 (hg02 v (hrs ▸ List.mem_map.mpr ⟨v', hm, rfl⟩))
          have hnot_c : ∀ s : V₂'', s.1 = c → s ∉ r.support := fun s hsc hm ↦
            hqc (hg0s c (hsc ▸ hrs ▸ List.mem_map.mpr ⟨s, hm, rfl⟩))
          have hya : y' ≠ a := fun hEq ↦ by
            rcases hcover_ab a (Or.inl rfl) with hav' | hac
            · have hEq' : y = v := congrArg Subtype.val (hEq.trans hav')
              exact hv_not2 (hEq' ▸ hy2)
            · exact hyc ((congrArg Subtype.val hEq).trans hac)
          have hyb : y' ≠ b := fun hEq ↦ by
            rcases hcover_ab b (Or.inr rfl) with hbv' | hbc
            · have hEq' : y = v := congrArg Subtype.val (hEq.trans hbv')
              exact hv_not2 (hEq' ▸ hy2)
            · exact hyc ((congrArg Subtype.val hEq).trans hbc)
          refine ⟨y', hmem_C₂'' y' pL.end_mem_support, hya, hyb,
            r.copy (Subtype.ext rfl) (Subtype.ext rfl), fun hm ↦ ?_, fun hm ↦ ?_⟩
          · rw [Walk.support_copy] at hm
            rcases hcover_ab a (Or.inl rfl) with hav' | hac
            · exact hnot_v (hav' ▸ hm)
            · exact hnot_c a hac hm
          · rw [Walk.support_copy] at hm
            rcases hcover_ab b (Or.inr rfl) with hbv' | hbc
            · exact hnot_v (hbv' ▸ hm)
            · exact hnot_c b hbc hm
  exact ⟨C₂'', γ₂'', ⟨hOCD'', hconn2'', hnoInner''⟩, hC_map, hpL_edges_in_C₂''⟩

end SubdivideCircuit

end PaperLib.PlanarHamiltonian
