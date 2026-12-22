module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarReduce
public import PaperLib.Combinatorics.StructuralDecomposition.CyPlanarContract

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut

/-!
# Triangle and Star-Block Circuit Reductions

This module proves the two triangle/star-block circuit-graph reductions used in the Chen--Yu
induction:

* `emptyTriangleReduce_circuit`: deleting an outer degree-$3$ vertex incident to an empty boundary
  triangle `[a, z, v]` and adding the edge `s(u, z)` yields a circuit graph with `s(u, z)` on its
  outer cycle.
* `starBlock_circuit`: attaching an exterior apex `none` to a $2$-cut block `H` along its exterior
  attachments on `P` and deleting `some v` yields a circuit graph with `s(none, some a)` on its
  outer cycle.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Metric Real Set SimpleGraph TauCeti
open scoped unitInterval

/-! ### 1. Empty boundary triangle reduction (`emptyTriangleReduce_circuit`) -/

section EmptyTriangleReduce

variable {V : Type*}

private lemma range_subset_closure_image_Ioo {a b : ℂ} (f : _root_.Path a b) :
    range f ⊆ closure (f '' Ioo (0 : I) 1) := by
  have hcl : closure (Ioo (0 : I) 1) = univ := by
    refine eq_univ_iff_forall.mpr fun t ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine ⟨⟨(t : ℝ) + δ / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩,
        ⟨show (0 : ℝ) < (t : ℝ) + δ / 2 by linarith [t.property.1],
         show (t : ℝ) + δ / 2 < 1 by linarith⟩, ?_⟩
      change dist (t : ℝ) ((t : ℝ) + δ / 2) < ε
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    · refine ⟨⟨(t : ℝ) - δ / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩,
        ⟨show (0 : ℝ) < (t : ℝ) - δ / 2 by linarith,
         show (t : ℝ) - δ / 2 < 1 by linarith [t.property.2]⟩, ?_⟩
      change dist (t : ℝ) ((t : ℝ) - δ / 2) < ε
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  calc range f = f '' univ := (image_univ).symm
    _ = f '' closure (Ioo (0 : I) 1) := by rw [hcl]
    _ ⊆ closure (f '' Ioo (0 : I) 1) := image_closure_subset_closure_image f.continuous

/-- **Empty boundary triangle reduction**: if an outer vertex `v` in a circuit graph with
`4 ≤ Nat.card V` has degree $3$ with neighbors `u, a, z`, where `s(a, v)` is an outer edge,
`z ∉ C`, `G.Adj a z`, and every other vertex lies outside the triangle `[a, z, v]`, then deleting
`v` and adding `s(u, z)` yields a circuit graph with `s(u, z)` on its outer cycle. -/
theorem emptyTriangleReduce_circuit [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) (h4 : 4 ≤ Nat.card V)
    {u v a z : V} (hzC : z ∉ C) (hvu : G.Adj v u) (hvz : G.Adj v z) (haz : G.Adj a z)
    (hdeg : ∀ y : V, G.Adj v y → y = u ∨ y = a ∨ y = z)
    (hs_av : s(a, v) ∈ cycleEdgeSet C)
    (hempty : ∀ x : V, x ≠ a → x ≠ z → x ≠ v →
      ν x ∈ jordanOutside (cycleCurve ν γ [a, z, v])) :
    ∃ (C' : List ({w : V | w ≠ v} : Set V))
      (γ' : ∀ ⦃x y : ({w : V | w ≠ v} : Set V)⦄,
        (addEdge (G.induce ({w : V | w ≠ v} : Set V))
          ⟨u, hvu.ne.symm⟩ ⟨z, hvz.ne.symm⟩).Adj x y → _root_.Path (ν x.val) (ν y.val)),
      IsCircuitGraph (addEdge (G.induce ({w : V | w ≠ v} : Set V))
        ⟨u, hvu.ne.symm⟩ ⟨z, hvz.ne.symm⟩) (ν ∘ Subtype.val) γ' C' ∧
      s((⟨u, hvu.ne.symm⟩ : ({w : V | w ≠ v} : Set V)),
        ⟨z, hvz.ne.symm⟩) ∈ cycleEdgeSet C' := by
  classical
  have hva : G.Adj v a := (h.outer.cycle.adj_of_mem_cycleEdgeSet hs_av).symm
  obtain ⟨C1, ⟨k, hk⟩, hC1_ne, hC1_head, hC1_last⟩ := exists_rotate_edge h.outer.cycle hs_av
  have hrot : IsCircuitGraph G ν γ C1 := by
    rcases hk with rfl | rfl
    · exact h.rotate k
    · exact (h.reverse).rotate k
  have hmem_C1 : ∀ x : V, x ∈ C1 ↔ x ∈ C := fun x ↦ by
    rcases hk with rfl | rfl
    · exact List.mem_rotate
    · rw [List.mem_rotate, List.mem_reverse]
  have hzC1 : z ∉ C1 := fun hm ↦ hzC ((hmem_C1 z).mp hm)
  have hC1_len : 3 ≤ C1.length := hrot.outer.cycle.2.1
  have hC1_0 : C1[0]'(by omega) = a := by rw [← List.head_eq_getElem_zero hC1_ne, hC1_head]
  have hC1_end : C1[C1.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem hC1_ne, hC1_last]
  have hu_eq : C1[C1.length - 2]'(by omega) = u := by
    have hadj := hrot.outer.cycle.2.2 (C1.length - 2) (by omega)
    have hmod : (C1.length - 2 + 1) % C1.length = C1.length - 1 := by
      rw [show C1.length - 2 + 1 = C1.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, hC1_end] at hadj
    have hne_a : C1[C1.length - 2]'(by omega) ≠ a := by
      intro hEq
      have hinj := List.nodup_iff_injective_getElem.mp hrot.outer.cycle.1
      have hfin : (⟨C1.length - 2, by omega⟩ : Fin C1.length) = ⟨0, by omega⟩ :=
        hinj (hEq.trans hC1_0.symm)
      simp only [Fin.mk.injEq] at hfin; omega
    have hne_z : C1[C1.length - 2]'(by omega) ≠ z := fun hEq ↦
      hzC1 (hEq ▸ List.getElem_mem (l := C1) (n := C1.length - 2) (by omega))
    rcases hdeg _ hadj.symm with h1 | h2 | h3
    · exact h1
    · exact (hne_a h2).elim
    · exact (hne_z h3).elim
  have huC1 : u ∈ C1 := hu_eq ▸ List.getElem_mem (by omega)
  have huz : u ≠ z := fun hEq ↦ hzC1 (hEq ▸ huC1)
  have hau : a ≠ u := by
    intro hEq
    have hinj := List.nodup_iff_injective_getElem.mp hrot.outer.cycle.1
    have hfin : (⟨0, by omega⟩ : Fin C1.length) = ⟨C1.length - 2, by omega⟩ :=
      hinj ((hC1_0.trans hEq).trans hu_eq.symm)
    simp only [Fin.mk.injEq] at hfin; omega
  have hC1_ch : IsAdjChain G C1 := fun i hi ↦ by
    have hadj := hrot.outer.cycle.2.2 i (by omega)
    have hmod : (i + 1) % C1.length = i + 1 := Nat.mod_eq_of_lt hi
    simpa only [hmod] using hadj
  let pOut : G.Walk a v := (walkOfAdjChain C1 hC1_ne hC1_ch).copy hC1_head hC1_last
  have hpOut_supp : pOut.support = C1 := by
    rw [Walk.support_copy, walkOfAdjChain_support]
  have hpOut_path : pOut.IsPath := by
    rw [Walk.isPath_def, hpOut_supp]; exact hrot.outer.cycle.1
  have hpOut_edges : ∀ e : Sym2 V, e ∈ pOut.edges ↔
      ∃ i : ℕ, ∃ hi : i + 1 < C1.length, e = s(C1[i]'(by omega), C1[i + 1]'hi) := fun e ↦ by
    rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff]
  have hpOut_not_av : s(a, v) ∉ pOut.edges := by
    intro hm
    rw [hpOut_edges] at hm
    obtain ⟨i, hi, heq⟩ := hm
    have hinj := List.nodup_iff_injective_getElem.mp hrot.outer.cycle.1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hf1 : (⟨0, by omega⟩ : Fin C1.length) = ⟨i, by omega⟩ := hinj (hC1_0.trans h1)
      have hf2 : (⟨C1.length - 1, by omega⟩ : Fin C1.length) = ⟨i + 1, hi⟩ :=
        hinj (hC1_end.trans h2)
      simp only [Fin.mk.injEq] at hf1 hf2; omega
    · have hf1 : (⟨0, by omega⟩ : Fin C1.length) = ⟨i + 1, hi⟩ := hinj (hC1_0.trans h1)
      simp only [Fin.mk.injEq] at hf1; omega
  let pMid : G.Walk a v := Walk.cons haz (Walk.cons hvz.symm Walk.nil)
  have hpMid_path : pMid.IsPath := by
    rw [Walk.isPath_def]; simp [pMid, haz.ne, hvz.ne.symm, hva.ne.symm]
  have hpMid_supp : pMid.support = [a, z, v] := rfl
  have hpMid_edges : pMid.edges = [s(a, z), s(z, v)] := rfl
  let pEdge : G.Walk a v := Walk.cons hva.symm Walk.nil
  have hpEdge_path : pEdge.IsPath := by
    rw [Walk.isPath_def]; simp [pEdge, hva.ne.symm]
  have hpEdge_supp : pEdge.support = [a, v] := rfl
  have hpEdge_edges : pEdge.edges = [s(a, v)] := rfl
  let G0 : SimpleGraph V := G.deleteEdges {s(a, v)}
  have hle : G0 ≤ G := G.deleteEdges_le _
  let γ0 : ∀ ⦃x y : V⦄, G0.Adj x y → _root_.Path (ν x) (ν y) := fun _ _ hxy ↦ γ (hle hxy)
  let C0 : List V := z :: C1
  have hG0_adj : ∀ {x y : V}, G0.Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(a, v) := by
    intro x y; simp only [G0, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  have hC1_covE : ∀ e : Sym2 V, e ∈ cycleEdgeSet C1 ↔ e ∈ pOut.edges ∨ e ∈ pEdge.edges := by
    intro e
    rw [hpOut_edges, hpEdge_edges, List.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hil : i = C1.length - 1
      · subst hil
        right
        have hmod : (C1.length - 1 + 1) % C1.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod, hC1_0, hC1_end, Sym2.eq_swap]
      · left
        have hi1 : i + 1 < C1.length := by omega
        have hmod : (i + 1) % C1.length = i + 1 := Nat.mod_eq_of_lt hi1
        exact ⟨i, hi1, by simp only [hmod]⟩
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · refine ⟨i, by omega, ?_⟩
        have hmod : (i + 1) % C1.length = i + 1 := Nat.mod_eq_of_lt hi
        simp only [hmod]
      · refine ⟨C1.length - 1, by omega, ?_⟩
        have hmod : (C1.length - 1 + 1) % C1.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod, hC1_0, hC1_end, Sym2.eq_swap]
  have hC0_last : C0[C1.length]'(by simp [C0]) = v := by
    change (z :: C1)[C1.length]'(by simp) = v
    rw [List.getElem_cons]
    simp [show C1.length ≠ 0 by omega, hC1_end]
  have hC0_covE : ∀ e : Sym2 V, e ∈ cycleEdgeSet C0 ↔ e ∈ pOut.edges ∨ e ∈ pMid.edges := by
    intro e
    rw [hpOut_edges, hpMid_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        right; left
        have hmod : (0 + 1) % C0.length = 1 := Nat.mod_eq_of_lt (by simp [C0]; omega)
        simp only [hmod, C0, List.getElem_cons_zero, List.getElem_cons_succ, hC1_0, Sym2.eq_swap]
      · by_cases hil : i = C1.length
        · subst hil
          right; right
          have hmod : (C1.length + 1) % C0.length = 0 := by
            simp only [C0, List.length_cons, Nat.mod_self]
          simp only [hmod, hC0_last, C0, List.getElem_cons_zero, Sym2.eq_swap]
        · left
          have hi' : i - 1 + 1 < C1.length := by simp [C0] at hi; omega
          have hmod : (i + 1) % C0.length = i + 1 :=
            Nat.mod_eq_of_lt (by simp [C0] at hi ⊢; omega)
          refine ⟨i - 1, hi', ?_⟩
          simp only [hmod]
          cases i with
          | zero => exact (hi0 rfl).elim
          | succ j => simp [C0]
    · rintro (⟨j, hj, rfl⟩ | rfl | rfl)
      · refine ⟨j + 1, by simp [C0]; omega, ?_⟩
        have hmod : (j + 1 + 1) % C0.length = j + 2 := Nat.mod_eq_of_lt (by simp [C0]; omega)
        simp only [hmod, C0, List.getElem_cons_succ]
      · refine ⟨0, by simp [C0], ?_⟩
        have hmod : (0 + 1) % C0.length = 1 := Nat.mod_eq_of_lt (by simp [C0]; omega)
        simp only [hmod, C0, List.getElem_cons_zero, List.getElem_cons_succ, hC1_0, Sym2.eq_swap]
      · refine ⟨C1.length, by simp [C0], ?_⟩
        have hmod : (C1.length + 1) % C0.length = 0 := by
          simp only [C0, List.length_cons, Nat.mod_self]
        simp only [hmod, hC0_last, C0, List.getElem_cons_zero, Sym2.eq_swap]
  have hTri_covE : ∀ e : Sym2 V,
      e ∈ cycleEdgeSet [a, z, v] ↔ e ∈ pMid.edges ∨ e ∈ pEdge.edges := by
    intro e
    rw [hpMid_edges, hpEdge_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
      rcases hi3 with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (by simp [Sym2.eq_swap])
    · rintro ((rfl | rfl) | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, by simp [Sym2.eq_swap]⟩
  have hTri_cyc : IsSimpleCycle G [a, z, v] := by
    refine ⟨by simp [haz.ne, hvz.ne.symm, hva.ne.symm], by simp, fun i hi ↦ ?_⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · exact haz
    · exact hvz.symm
    · simpa using hva
  have hC0_cyc_G : IsSimpleCycle G C0 := by
    refine ⟨List.nodup_cons.mpr ⟨hzC1, hrot.outer.cycle.1⟩, by simp [C0]; omega, fun i hi ↦ ?_⟩
    have he : s(C0[i]'hi, C0[(i + 1) % C0.length]'(Nat.mod_lt _ (by simp [C0]))) ∈
        cycleEdgeSet C0 := ⟨i, hi, rfl⟩
    rcases (hC0_covE _).mp he with h1 | h2
    · exact pOut.adj_of_mem_edges h1
    · exact pMid.adj_of_mem_edges h2
  have hC0_not_av : s(a, v) ∉ cycleEdgeSet C0 := by
    rw [hC0_covE, hpMid_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨hpOut_not_av, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
    · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hvz.ne h2
      · exact haz.ne h1
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact haz.ne h1
      · exact hvz.ne h2
  have hC0_cyc_G0 : IsSimpleCycle G0 C0 := by
    refine ⟨hC0_cyc_G.1, hC0_cyc_G.2.1, fun i hi ↦ ?_⟩
    exact hG0_adj.mpr ⟨hC0_cyc_G.2.2 i hi, fun hEq ↦ hC0_not_av (hEq ▸ ⟨i, hi, rfl⟩)⟩
  have htriad : IsThetaTriad (walkPath γ pOut) (walkPath γ pMid) (walkPath γ pEdge) := by
    refine IsPlanarDrawing.isThetaTriad_of_paths hrot.outer.drawing hva.ne.symm
      hpOut_path hpMid_path hpEdge_path ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx1 hx2
      rw [hpOut_supp] at hx1; rw [hpMid_supp] at hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hzC1 hx1).elim
      · exact Or.inr rfl
    · intro x _ hx3
      rw [hpEdge_supp] at hx3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3; exact hx3
    · intro x _ hx3
      rw [hpEdge_supp] at hx3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3; exact hx3
    · intro e he1 he2
      rw [hpMid_edges] at he2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with rfl | rfl
      · exact hzC1 (hpOut_supp ▸ pOut.snd_mem_support_of_mem_edges he1)
      · exact hzC1 (hpOut_supp ▸ pOut.fst_mem_support_of_mem_edges he1)
    · intro e he2 he3
      rw [hpEdge_edges, List.mem_singleton] at he3; subst he3
      rw [hpMid_edges] at he2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hvz.ne h2
        · exact haz.ne h1
      · rcases Sym2.eq_iff.mp h2 with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact haz.ne h1
        · exact hvz.ne h2
    · intro e he1 he3
      rw [hpEdge_edges, List.mem_singleton] at he3; subst he3
      exact hpOut_not_av he1
  have hC1_curve : cycleCurve ν γ C1 = range (walkPath γ pOut) ∪ range (walkPath γ pEdge) :=
    cycleCurve_eq_range_union hrot.outer.drawing hva.ne.symm hC1_covE
  have hC0_curve : cycleCurve ν γ C0 = range (walkPath γ pOut) ∪ range (walkPath γ pMid) :=
    cycleCurve_eq_range_union hrot.outer.drawing hva.ne.symm hC0_covE
  have hTri_curve : cycleCurve ν γ [a, z, v] =
      range (walkPath γ pEdge) ∪ range (walkPath γ pMid) := by
    rw [union_comm]
    exact cycleCurve_eq_range_union hrot.outer.drawing hva.ne.symm hTri_covE
  have hcross : walkPath γ pMid '' Ioo (0 : I) 1 ⊆
      filledHull (range (walkPath γ pOut) ∪ range (walkPath γ pEdge)) \
        (range (walkPath γ pOut) ∪ range (walkPath γ pEdge)) := by
    rintro pt ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hC1_curve]
      exact hrot.outer.walkPath_range_subset_filledHull pMid (mem_range_self t)
    · exact disjoint_left.mp htriad.disjoint_image_Ioo_mid_union ⟨t, ht, rfl⟩
  have hfh_union : filledHull (cycleCurve ν γ C1) =
      filledHull (cycleCurve ν γ C0) ∪ filledHull (cycleCurve ν γ [a, z, v]) := by
    rw [hC1_curve, hC0_curve, hTri_curve]
    exact htriad.filledHull_eq_union_of_crosscut hcross
  have hC0_curve_eq : cycleCurve ν γ0 C0 = cycleCurve ν γ C0 := by
    ext pt; simp only [mem_cycleCurve_iff]
    constructor
    · rintro ⟨x, y, hxy, he, hpt⟩; exact ⟨x, y, hle hxy, he, hpt⟩
    · rintro ⟨x, y, _, he, hpt⟩
      exact ⟨x, y, hC0_cyc_G0.adj_of_mem_cycleEdgeSet he, he, hpt⟩
  have hJC_tri := IsPlanarDrawing.isJordanCurve_cycleCurve hrot.outer.drawing hTri_cyc
  have hJC_C0 := IsPlanarDrawing.isJordanCurve_cycleCurve hrot.outer.drawing hC0_cyc_G
  have hOCD_G0 : IsOuterCycleDrawing G0 ν γ0 C0 := by
    refine ⟨hrot.outer.drawing.mono hle, hC0_cyc_G0, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [hC0_curve_eq]
      by_cases hx : x = a ∨ x = z ∨ x = v
      · have hxC0 : x ∈ C0 := by
          rcases hx with rfl | rfl | rfl
          · exact List.mem_cons_of_mem z (hC1_0 ▸ List.getElem_mem (by omega))
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem z (hC1_end ▸ List.getElem_mem (by omega))
        exact subset_filledHull (hC0_cyc_G.vertex_mem_cycleCurve hxC0)
      · push Not at hx
        have hfh : ν x ∈ filledHull (cycleCurve ν γ C1) := hrot.outer.vertex_mem_filledHull x
        rw [hfh_union] at hfh
        exact hfh.resolve_right (mem_jordanOutside_iff.mp (hempty x hx.1 hx.2.1 hx.2.2))
    · rw [hC0_curve_eq]
      by_cases he : s(x, y) ∈ cycleEdgeSet C0
      · exact (fun pt hpt ↦ subset_filledHull
          (mem_cycleCurve_iff.mpr ⟨x, y, hle hxy, he, hpt⟩))
      · have hnot_tri : s(x, y) ∉ cycleEdgeSet [a, z, v] := by
          intro hmt
          rcases (hTri_covE _).mp hmt with hmid | hedge
          · exact he ((hC0_covE _).mpr (Or.inr hmid))
          · rw [hpEdge_edges, List.mem_singleton] at hedge
            exact (hG0_adj.mp hxy).2 hedge
        have hout_end : ν x ∈ jordanOutside (cycleCurve ν γ [a, z, v]) ∨
            ν y ∈ jordanOutside (cycleCurve ν γ [a, z, v]) := by
          by_cases hx : x ≠ a ∧ x ≠ z ∧ x ≠ v
          · exact Or.inl (hempty x hx.1 hx.2.1 hx.2.2)
          · by_cases hy : y ≠ a ∧ y ≠ z ∧ y ≠ v
            · exact Or.inr (hempty y hy.1 hy.2.1 hy.2.2)
            · exfalso
              push Not at hx hy
              have hx3 : x = a ∨ x = z ∨ x = v := by
                by_cases h1 : x = a
                · exact Or.inl h1
                · by_cases h2 : x = z
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (hx h1 h2))
              have hy3 : y = a ∨ y = z ∨ y = v := by
                by_cases h1 : y = a
                · exact Or.inl h1
                · by_cases h2 : y = z
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (hy h1 h2))
              have hxy_ne : x ≠ y := hxy.ne
              apply hnot_tri; rw [hTri_covE, hpMid_edges, hpEdge_edges]
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
              · exact (hxy_ne rfl).elim
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr rfl
              · exact Or.inl (Or.inl Sym2.eq_swap)
              · exact (hxy_ne rfl).elim
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr Sym2.eq_swap
              · exact Or.inl (Or.inr Sym2.eq_swap)
              · exact (hxy_ne rfl).elim
        have hdisj := IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hrot.outer.drawing
          (hle hxy) hnot_tri
        have hconn : IsPreconnected (γ (hle hxy) '' Ioo (0 : I) 1) :=
          (isConnected_Ioo (by norm_num : (0 : I) < 1)).isPreconnected.image _
            (γ (hle hxy)).continuous.continuousOn
        have hioo_out : γ (hle hxy) '' Ioo (0 : I) 1 ⊆
            jordanOutside (cycleCurve ν γ [a, z, v]) := by
          rcases hJC_tri.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
          · exfalso
            have hcl := range_subset_closure_image_Ioo (γ (hle hxy))
            have hsub_fh : range (γ (hle hxy)) ⊆ filledHull (cycleCurve ν γ [a, z, v]) := by
              rw [← hJC_tri.closure_jordanInside]
              exact hcl.trans (closure_mono hin)
            rcases hout_end with hx_out | hy_out
            · exact mem_jordanOutside_iff.mp hx_out (hsub_fh (γ (hle hxy)).source_mem_range)
            · exact mem_jordanOutside_iff.mp hy_out (hsub_fh (γ (hle hxy)).target_mem_range)
          · exact hout
        have hioo_C0 : γ (hle hxy) '' Ioo (0 : I) 1 ⊆ filledHull (cycleCurve ν γ C0) := by
          intro pt hpt
          have h1 : pt ∈ filledHull (cycleCurve ν γ C1) :=
            hrot.outer.edge_subset_filledHull (hle hxy) (image_subset_range _ _ hpt)
          rw [hfh_union] at h1
          exact h1.resolve_right (mem_jordanOutside_iff.mp (hioo_out hpt))
        calc range (γ0 hxy) ⊆ closure (γ (hle hxy) '' Ioo (0 : I) 1) :=
              range_subset_closure_image_Ioo (γ (hle hxy))
          _ ⊆ closure (filledHull (cycleCurve ν γ C0)) := closure_mono hioo_C0
          _ = filledHull (cycleCurve ν γ C0) := hJC_C0.isClosed.isClosed_filledHull.closure_eq
  have haz0 : G0.Adj a z := hG0_adj.mpr ⟨haz, fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hvz.ne h2.symm
    · exact hva.ne h1.symm⟩
  have hvz0 : G0.Adj v z := hG0_adj.mpr ⟨hvz, fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hva.ne h1
    · exact haz.ne h2.symm⟩
  have hvu0 : G0.Adj v u := hG0_adj.mpr ⟨hvu, fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hva.ne h1
    · exact hau h2.symm⟩
  have hrep : ∀ {x y : V} (p : G.Walk x y), ∀ w : V, w ≠ z → w ∉ p.support →
      ∃ q : G0.Walk x y, w ∉ q.support := by
    intro x y p w hwz hwp
    induction p with
    | nil => exact ⟨Walk.nil, hwp⟩
    | @cons x1 x2 y0 hx12 p' ih =>
      have hx1w : x1 ≠ w := fun hEq ↦ hwp (hEq ▸ List.mem_cons_self)
      obtain ⟨q', hq'⟩ := ih (fun hm ↦ hwp (List.mem_cons_of_mem x1 hm))
      by_cases heq : s(x1, x2) = s(a, v)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨Walk.cons haz0 (Walk.cons hvz0.symm q'), fun hm ↦ ?_⟩
          rcases List.mem_cons.mp hm with h1 | hm1
          · exact hx1w h1.symm
          · rcases List.mem_cons.mp hm1 with h2 | h3
            · exact hwz h2
            · exact hq' h3
        · refine ⟨Walk.cons hvz0 (Walk.cons haz0.symm q'), fun hm ↦ ?_⟩
          rcases List.mem_cons.mp hm with h1 | hm1
          · exact hx1w h1.symm
          · rcases List.mem_cons.mp hm1 with h2 | h3
            · exact hwz h2
            · exact hq' h3
      · refine ⟨Walk.cons (hG0_adj.mpr ⟨hx12, heq⟩) q', fun hm ↦ ?_⟩
        rcases List.mem_cons.mp hm with h1 | h2
        · exact hx1w h1.symm
        · exact hq' h2
  have hG0_conn : G0.Connected := by
    refine @SimpleGraph.Connected.mk V G0 (fun x y ↦ ?_) ⟨a⟩
    obtain ⟨p⟩ := (isVertexConnected_two_iff.mp hrot.conn2).2.1 x y
    have hlift : ∀ {u1 u2 : V} (q : G.Walk u1 u2), G0.Reachable u1 u2 := by
      intro u1 u2 q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x1 x2 _ hx12 _ ih =>
        by_cases heq : s(x1, x2) = s(a, v)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (haz0.reachable.trans hvz0.symm.reachable).trans ih
          · exact (hvz0.reachable.trans haz0.symm.reachable).trans ih
        · exact (hG0_adj.mpr ⟨hx12, heq⟩).reachable.trans ih
    exact hlift p
  have hG0_ncut : ∀ w : V, ¬ G0.IsCutVertex w := by
    intro w
    by_cases hwz : w = z
    · subst w
      have hC1_to_u : ∀ c ∈ C1, c ≠ v → ∃ q : G0.Walk c u, z ∉ q.support := by
        intro c hc _
        have hc_pOut : c ∈ pOut.support := hpOut_supp ▸ hc
        have hu_pOut : u ∈ pOut.support := hpOut_supp ▸ huC1
        have hlift_pOut : ∀ {x1 x2 : V} (q : G.Walk x1 x2),
            (∀ e ∈ q.edges, e ≠ s(a, v)) → z ∉ q.support →
            ∃ r : G0.Walk x1 x2, z ∉ r.support := by
          intro x1 x2 q hne hzq
          induction q with
          | nil => exact ⟨Walk.nil, hzq⟩
          | @cons y1 y2 _ hy12 q' ih =>
            obtain ⟨r', hr'⟩ := ih (fun e he ↦ hne e (List.mem_cons_of_mem _ he))
              (fun hm ↦ hzq (List.mem_cons_of_mem y1 hm))
            refine ⟨Walk.cons (hG0_adj.mpr ⟨hy12, hne _ List.mem_cons_self⟩) r', fun hm ↦ ?_⟩
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hzq (h1 ▸ List.mem_cons_self)
            · exact hr' h2
        have hq_edge : ∀ {x1 x2 : V} (q : G.Walk x1 x2),
            (∀ e ∈ q.edges, e ∈ pOut.edges) → ∀ e ∈ q.edges, e ≠ s(a, v) :=
          fun _ hsub e he hEq ↦ hpOut_not_av (hEq ▸ hsub e he)
        have h1 : ∃ r : G0.Walk c a, z ∉ r.support :=
          hlift_pOut (pOut.takeUntil c hc_pOut).reverse
            (hq_edge _ fun e he ↦ by
              rw [Walk.edges_reverse, List.mem_reverse] at he
              exact pOut.edges_takeUntil_subset_edges hc_pOut he)
            (fun hm ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hm
              exact hzC1 (hpOut_supp ▸ pOut.support_takeUntil_subset_support hc_pOut hm))
        have h2 : ∃ r : G0.Walk a u, z ∉ r.support :=
          hlift_pOut (pOut.takeUntil u hu_pOut)
            (hq_edge _ fun e he ↦ pOut.edges_takeUntil_subset_edges hu_pOut he)
            (fun hm ↦ hzC1 (hpOut_supp ▸ pOut.support_takeUntil_subset_support hu_pOut hm))
        obtain ⟨r1, hr1⟩ := h1
        obtain ⟨r2, hr2⟩ := h2
        refine ⟨r1.append r2, fun hm ↦ ?_⟩
        rcases (Walk.mem_support_append_iff r1 r2).mp hm with h1' | h2'
        · exact hr1 h1'
        · exact hr2 h2'
      have hto_u : ∀ x : V, x ≠ z → ∃ q : G0.Walk x u, z ∉ q.support := by
        intro x hxz
        by_cases hxv : x = v
        · subst hxv
          refine ⟨Walk.cons hvu0 Walk.nil, fun hm ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hm
          rcases hm with h1 | h2
          · exact hxz h1.symm
          · exact huz h2.symm
        · obtain ⟨c, hcC1, hcv, _, q, hqv, hqz⟩ := hrot.noInnerTwoCut v z x hxv hxz
          have hq_G0 : ∀ {x1 x2 : V} (r : G.Walk x1 x2), v ∉ r.support → z ∉ r.support →
              ∃ t : G0.Walk x1 x2, z ∉ t.support := by
            intro x1 x2 r hrv hrz
            induction r with
            | nil => exact ⟨Walk.nil, hrz⟩
            | @cons y1 y2 _ hy12 r' ih =>
              have hy1v : y1 ≠ v := fun hEq ↦ hrv (hEq ▸ List.mem_cons_self)
              have hy2v : y2 ≠ v := fun hEq ↦ hrv (List.mem_cons_of_mem y1
                (hEq ▸ Walk.start_mem_support _))
              have hne : s(y1, y2) ≠ s(a, v) := fun hEq ↦ by
                rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
                · exact hy2v h2
                · exact hy1v h1
              obtain ⟨t', ht'⟩ := ih (fun hm ↦ hrv (List.mem_cons_of_mem y1 hm))
                (fun hm ↦ hrz (List.mem_cons_of_mem y1 hm))
              refine ⟨Walk.cons (hG0_adj.mpr ⟨hy12, hne⟩) t', fun hm ↦ ?_⟩
              rcases List.mem_cons.mp hm with h1 | h2
              · exact hrz (h1 ▸ List.mem_cons_self)
              · exact ht' h2
          obtain ⟨t1, ht1⟩ := hq_G0 q hqv hqz
          obtain ⟨t2, ht2⟩ := hC1_to_u c hcC1 hcv
          refine ⟨t1.append t2, fun hm ↦ ?_⟩
          rcases (Walk.mem_support_append_iff t1 t2).mp hm with h1 | h2
          · exact ht1 h1
          · exact ht2 h2
      refine not_isCutVertex_of_forall_avoid fun x y hxz hyz ↦ ?_
      obtain ⟨r1, hr1⟩ := hto_u x hxz
      obtain ⟨r2, hr2⟩ := hto_u y hyz
      refine ⟨r1.append r2.reverse, fun hm ↦ ?_⟩
      rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hm with h1 | h2
      · exact hr1 h1
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
    · refine not_isCutVertex_of_forall_avoid fun x y hxw hyw ↦ ?_
      obtain ⟨p, hpw⟩ := hrot.exists_walk_notMem hxw hyw
      exact hrep p w hwz hpw
  have hG0_conn2 : G0.IsVertexConnected 2 :=
    isVertexConnected_two_of_natCard (by omega) hG0_conn hG0_ncut
  have hG0_no2 : ∀ x y w : V, w ≠ x → w ≠ y →
      ∃ c ∈ C0, c ≠ x ∧ c ≠ y ∧ ∃ q : G0.Walk w c, x ∉ q.support ∧ y ∉ q.support := by
    intro x y w hwx hwy
    obtain ⟨c0, hc0C1, _, _, p, hpx, hpy⟩ := hrot.noInnerTwoCut x y w hwx hwy
    have hstop : ∀ {u1 u2 : V} (r : G.Walk u1 u2), u2 ∈ C1 →
        x ∉ r.support → y ∉ r.support →
        ∃ c ∈ C0, c ≠ x ∧ c ≠ y ∧ ∃ q : G0.Walk u1 c, x ∉ q.support ∧ y ∉ q.support := by
      intro u1 u2 r hu2C1 hrx hry
      induction r with
      | @nil u0 =>
        have hu0x : u0 ≠ x := fun hEq ↦ hrx (hEq ▸ List.mem_cons_self)
        have hu0y : u0 ≠ y := fun hEq ↦ hry (hEq ▸ List.mem_cons_self)
        exact ⟨u0, List.mem_cons_of_mem z hu2C1, hu0x, hu0y, Walk.nil, hrx, hry⟩
      | @cons y1 y2 _ hy12 r' ih =>
        have hy1x : y1 ≠ x := fun hEq ↦ hrx (hEq ▸ List.mem_cons_self)
        have hy1y : y1 ≠ y := fun hEq ↦ hry (hEq ▸ List.mem_cons_self)
        by_cases heq : s(y1, y2) = s(a, v)
        · have hy1C0 : y1 ∈ C0 := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact List.mem_cons_of_mem z (hC1_0 ▸ List.getElem_mem (by omega))
            · exact List.mem_cons_of_mem z (hC1_end ▸ List.getElem_mem (by omega))
          exact ⟨y1, hy1C0, hy1x, hy1y, Walk.nil,
            fun hm ↦ hy1x (List.mem_singleton.mp hm).symm,
            fun hm ↦ hy1y (List.mem_singleton.mp hm).symm⟩
        · obtain ⟨c, hcC0, hcx, hcy, q', hq'x, hq'y⟩ := ih hu2C1
            (fun hm ↦ hrx (List.mem_cons_of_mem y1 hm))
            (fun hm ↦ hry (List.mem_cons_of_mem y1 hm))
          refine ⟨c, hcC0, hcx, hcy, Walk.cons (hG0_adj.mpr ⟨hy12, heq⟩) q', ?_, ?_⟩
          · intro hm; rcases List.mem_cons.mp hm with h1 | h2
            · exact hy1x h1.symm
            · exact hq'x h2
          · intro hm; rcases List.mem_cons.mp hm with h1 | h2
            · exact hy1y h1.symm
            · exact hq'y h2
    exact hstop p hc0C1 hpx hpy
  have hG0_circ : IsCircuitGraph G0 ν γ0 C0 := ⟨hOCD_G0, hG0_conn2, hG0_no2⟩
  have hvC0 : v ∈ C0 := List.mem_cons_of_mem z (hC1_end ▸ List.getElem_mem (by omega))
  have hdeg0 : ∀ y : V, G0.Adj v y → y = u ∨ y = z := fun y hvy ↦ by
    rcases hdeg y (hle hvy) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact ((hG0_adj.mp hvy).2 Sym2.eq_swap).elim
    · exact Or.inr rfl
  obtain ⟨C', γ', hcirc', huz_mem⟩ :=
    degTwoReduce_circuit hG0_circ h4 hvC0 huz hvu0 hvz0 hdeg0
  have hInd_eq : G0.induce ({w : V | w ≠ v} : Set V) = G.induce ({w : V | w ≠ v} : Set V) := by
    ext x y
    simp only [comap_adj, Function.Embedding.coe_subtype, hG0_adj, and_iff_left_iff_imp]
    intro _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact y.property h2
    · exact x.property h1
  rw [← hInd_eq]
  exact ⟨C', γ', hcirc', huz_mem⟩

end EmptyTriangleReduce

/-! ### 2. Star-extension block reduction (`starBlock_circuit`) -/

section StarBlock

variable {V : Type*}

/-- **Star-extension block circuit preservation**: given a $2$-cut block
`H = addEdge (G.induce L) a v` inside a circuit graph `(G, ν, γ, C)` whose interior `L \ {a, v}`
is disjoint from `C` and has no edges into `B \ L`, attaching an exterior apex `none` adjacent to
`{a, v}` and all exterior attachments of `L` (lying on `P`) and then deleting `some v` yields a
circuit graph with `s(none, some a)` on its outer cycle. -/
theorem starBlock_circuit [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (hG : IsCircuitGraph G ν γ C) {B L : Set V} {a v : V}
    (haL : a ∈ L) (hvL : v ∈ L) (hav : a ≠ v)
    (hL_disj_C : ∀ x ∈ L, x ≠ a → x ≠ v → x ∉ C)
    (hL_no_B : ∀ x ∈ L, x ≠ a → x ≠ v → ∀ y ∈ B, G.Adj x y → y ∈ L)
    {νH : L → ℂ}
    {γH : ∀ ⦃x y : L⦄,
      (addEdge (G.induce L) ⟨a, haL⟩ ⟨v, hvL⟩).Adj x y → _root_.Path (νH x) (νH y)}
    {C_H : List L}
    (hH : IsCircuitGraph (addEdge (G.induce L) ⟨a, haL⟩ ⟨v, hvL⟩) νH γH C_H)
    {P : (addEdge (G.induce L) ⟨a, haL⟩ ⟨v, hvL⟩).Walk ⟨a, haL⟩ ⟨v, hvL⟩}
    (hP : P.IsPath) (hP_len : 3 ≤ P.support.length)
    (hCH_edges : ∀ e : Sym2 L, e ∈ cycleEdgeSet C_H ↔
      e ∈ P.edges ∨ e = s((⟨a, haL⟩ : L), ⟨v, hvL⟩))
    (hS_sub : ∀ x : L, (∃ y : V, y ∉ B ∧ G.Adj x.val y) → x ∈ P.support) :
    let H : SimpleGraph L := addEdge (G.induce L) ⟨a, haL⟩ ⟨v, hvL⟩
    let S : Set L := {x : L | x = ⟨a, haL⟩ ∨ x = ⟨v, hvL⟩ ∨ ∃ y : V, y ∉ B ∧ G.Adj x.val y}
    let Va : Set (Option L) := {w : Option L | w ≠ some ⟨v, hvL⟩}
    let Hstar : SimpleGraph Va := (starVertexGraph H S).induce Va
    ∃ (νs : Va → ℂ) (γs : ∀ ⦃x y : Va⦄, Hstar.Adj x y → _root_.Path (νs x) (νs y))
      (Cs : List Va),
      IsCircuitGraph Hstar νs γs Cs ∧
      s((⟨none, fun h ↦ by cases h⟩ : Va),
        ⟨some ⟨a, haL⟩, fun hEq ↦ hav (congrArg Subtype.val (Option.some.inj hEq))⟩) ∈
          cycleEdgeSet Cs := by
  intro H S Va Hstar
  let a' : L := ⟨a, haL⟩
  let v' : L := ⟨v, hvL⟩
  have hav' : a' ≠ v' := fun hEq ↦ hav (congrArg Subtype.val hEq)
  have hav_H : H.Adj a' v' := Or.inr ⟨rfl, hav'⟩
  let Q : H.Walk a' v' := Walk.cons hav_H Walk.nil
  have hQ : Q.IsPath := by rw [Walk.isPath_def]; simp [Q, hav']
  have hQ_supp : Q.support = [a', v'] := rfl
  have hQ_edges : Q.edges = [s(a', v')] := rfl
  have hdisjE : ∀ e ∈ P.edges, e ∉ Q.edges := by
    intro e heP heQ
    rw [hQ_edges, List.mem_singleton] at heQ; subst heQ
    cases hP_eq : P with
    | nil => exact hav' rfl
    | @cons _ w _ haw p' =>
      have hnd := hP.support_nodup
      rw [hP_eq, Walk.support_cons, List.nodup_cons] at hnd
      rw [hP_eq, Walk.edges_cons, List.mem_cons] at heP
      rcases heP with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨-, rfl⟩ | ⟨h1a, -⟩
        · have hp'_nil : p' = Walk.nil := by
            cases p' with
            | nil => rfl
            | cons _ p'' =>
              have hnd2 := hnd.2
              rw [Walk.support_cons, List.nodup_cons] at hnd2
              exact (hnd2.1 p''.end_mem_support).elim
          rw [hP_eq, hp'_nil] at hP_len; simp at hP_len
        · exact haw.ne h1a
      · exact hnd.1 (p'.fst_mem_support_of_mem_edges h2)
  obtain ⟨νp, γp, Cp, hOCD_p, hCp_eq⟩ := addStarVertex_outerCycle hH.outer (S := S) hav'
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hP hQ
    (fun x _ hxQ ↦ by rw [hQ_supp] at hxQ; simpa using hxQ)
    (fun e ↦ by rw [hCH_edges, hQ_edges, List.mem_singleton])
    hdisjE
    (fun x hxS ↦ by
      rcases hxS with rfl | rfl | hx
      · exact P.start_mem_support
      · exact P.end_mem_support
      · exact hS_sub x hx)
  have hCp_tri : Cp = [none, some a', some v'] := hCp_eq
  let liftS : H →g starVertexGraph H S := ⟨some, fun huv ↦ huv⟩
  have hnone_not_map : ∀ {u w : L} (p : H.Walk u w), none ∉ (p.map liftS).support := by
    intro u w p hm
    rw [Walk.support_map, List.mem_map] at hm
    obtain ⟨_, _, hEq⟩ := hm
    cases hEq
  have hsome_not_map : ∀ {u w z : L} (p : H.Walk u w), z ∉ p.support →
      some z ∉ (p.map liftS).support := by
    intro u w z p hz hm
    rw [Walk.support_map, List.mem_map] at hm
    obtain ⟨u0, hu0, hEq⟩ := hm
    exact hz (Option.some.inj hEq ▸ hu0)
  have hHp_conn : (starVertexGraph H S).Connected := by
    refine @SimpleGraph.Connected.mk (Option L) (starVertexGraph H S) (fun x y ↦ ?_) ⟨none⟩
    have hto_none : ∀ x : Option L, (starVertexGraph H S).Reachable x none := by
      rintro (_ | x)
      · exact Reachable.refl _
      · obtain ⟨p⟩ := (isVertexConnected_two_iff.mp hH.conn2).2.1 x a'
        exact Reachable.trans ⟨p.map liftS⟩
          (show (starVertexGraph H S).Adj (some a') none from Or.inl rfl).reachable
    exact (hto_none x).trans (hto_none y).symm
  have hHp_ncut : ∀ z : Option L, ¬ (starVertexGraph H S).IsCutVertex z := by
    intro z
    refine not_isCutVertex_of_forall_avoid fun x y hxz hyz ↦ ?_
    cases z with
    | none =>
      cases x with
      | none => exact (hxz rfl).elim
      | some x0 =>
        cases y with
        | none => exact (hyz rfl).elim
        | some y0 =>
          obtain ⟨p⟩ := (isVertexConnected_two_iff.mp hH.conn2).2.1 x0 y0
          exact ⟨p.map liftS, hnone_not_map p⟩
    | some z0 =>
      have hto_none : ∀ w : Option L, w ≠ some z0 →
          ∃ r : (starVertexGraph H S).Walk w none, some z0 ∉ r.support := by
        intro w hwz
        cases w with
        | none => exact ⟨Walk.nil, fun hm ↦ hwz (List.mem_singleton.mp hm).symm⟩
        | some w0 =>
          have hw0z : w0 ≠ z0 := fun hEq ↦ hwz (congrArg some hEq)
          have hex_c : ∃ c : L, c ∈ S ∧ c ≠ z0 := by
            by_cases haz : a' = z0
            · exact ⟨v', Or.inr (Or.inl rfl), fun hEq ↦ hav' (haz.trans hEq.symm)⟩
            · exact ⟨a', Or.inl rfl, haz⟩
          obtain ⟨c, hcS, hcz⟩ := hex_c
          obtain ⟨p, hpz⟩ := hH.exists_walk_notMem hw0z hcz
          refine ⟨(p.map liftS).append (Walk.cons
            (show (starVertexGraph H S).Adj (some c) none from hcS) Walk.nil), fun hm ↦ ?_⟩
          rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
          · exact hsome_not_map p hpz h1
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h2
            rcases h2 with h2a | h2b
            · exact hcz (Option.some.inj h2a).symm
            · cases h2b
      obtain ⟨r1, hr1⟩ := hto_none x hxz
      obtain ⟨r2, hr2⟩ := hto_none y hyz
      refine ⟨r1.append r2.reverse, fun hm ↦ ?_⟩
      rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hm with h1 | h2
      · exact hr1 h1
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
  have h4_opt : 4 ≤ Nat.card (Option L) := by
    have h3L : 3 ≤ Nat.card L := hH.three_le_natCard
    have heq : Option L ≃ L ⊕ Unit := Equiv.optionEquivSumPUnit L
    rw [Nat.card_congr heq, Nat.card_sum, Nat.card_unique (α := Unit)]
    omega
  have hHp_conn2 : (starVertexGraph H S).IsVertexConnected 2 :=
    isVertexConnected_two_of_natCard (by omega) hHp_conn hHp_ncut
  have hHp_no2 : ∀ x y z : Option L, z ≠ x → z ≠ y →
      ∃ c ∈ Cp, c ≠ x ∧ c ≠ y ∧
        ∃ q : (starVertexGraph H S).Walk z c, x ∉ q.support ∧ y ∉ q.support := by
    intro x y z hzx hzy
    cases x with
    | none =>
      cases z with
      | none => exact (hzx rfl).elim
      | some z0 =>
        have hex_c : ∃ c : L, (c = a' ∨ c = v') ∧ some c ≠ y := by
          by_cases hy : some a' = y
          · exact ⟨v', Or.inr rfl, fun hEq ↦ hav' (Option.some.inj (hy.trans hEq.symm))⟩
          · exact ⟨a', Or.inl rfl, hy⟩
        obtain ⟨c, hc_av, hcy⟩ := hex_c
        have hc_Cp : some c ∈ Cp := by
          rw [hCp_tri]; rcases hc_av with rfl | rfl <;> simp
        cases y with
        | none =>
          obtain ⟨p⟩ := (isVertexConnected_two_iff.mp hH.conn2).2.1 z0 c
          exact ⟨some c, hc_Cp, by simp, by simp, p.map liftS, hnone_not_map p, hnone_not_map p⟩
        | some y0 =>
          obtain ⟨p, hpy⟩ := hH.exists_walk_notMem
            (fun hEq ↦ hzy (congrArg some hEq)) (fun hEq ↦ hcy (congrArg some hEq))
          exact ⟨some c, hc_Cp, by simp, hcy, p.map liftS, hnone_not_map p, hsome_not_map p hpy⟩
    | some x0 =>
      cases y with
      | none =>
        cases z with
        | none => exact (hzy rfl).elim
        | some z0 =>
          have hex_c : ∃ c : L, (c = a' ∨ c = v') ∧ c ≠ x0 := by
            by_cases hx : a' = x0
            · exact ⟨v', Or.inr rfl, fun hEq ↦ hav' (hx.trans hEq.symm)⟩
            · exact ⟨a', Or.inl rfl, hx⟩
          obtain ⟨c, hc_av, hcx⟩ := hex_c
          have hc_Cp : some c ∈ Cp := by
            rw [hCp_tri]; rcases hc_av with rfl | rfl <;> simp
          obtain ⟨p, hpx⟩ := hH.exists_walk_notMem
            (fun hEq ↦ hzx (congrArg some hEq)) hcx
          exact ⟨some c, hc_Cp, fun hEq ↦ hcx (Option.some.inj hEq), by simp,
            p.map liftS, hsome_not_map p hpx, hnone_not_map p⟩
      | some y0 =>
        cases z with
        | none =>
          exact ⟨none, by rw [hCp_tri]; simp, by simp, by simp, Walk.nil, by simp, by simp⟩
        | some z0 =>
          obtain ⟨c0, hc0C, -, -, q, hqx, hqy⟩ := hG.noInnerTwoCut x0.val y0.val z0.val
            (fun hEq ↦ hzx (congrArg some (Subtype.ext hEq)))
            (fun hEq ↦ hzy (congrArg some (Subtype.ext hEq)))
          have haux : ∀ {u1 u2 : V} (r : G.Walk u1 u2) (hu1 : u1 ∈ L), u2 ∈ C →
              x0.val ∉ r.support → y0.val ∉ r.support →
              ∃ c ∈ Cp, c ≠ some x0 ∧ c ≠ some y0 ∧
                ∃ t : (starVertexGraph H S).Walk (some ⟨u1, hu1⟩) c,
                  some x0 ∉ t.support ∧ some y0 ∉ t.support := by
            intro u1 u2 r hu1 hu2C hrx hry
            induction r with
            | @nil u0 =>
              have hu0_av : u0 = a ∨ u0 = v := by
                by_contra hnot; push Not at hnot
                exact hL_disj_C u0 hu1 hnot.1 hnot.2 hu2C
              have hu0_Cp : some (⟨u0, hu1⟩ : L) ∈ Cp := by
                rw [hCp_tri]
                rcases hu0_av with rfl | rfl <;> simp [a', v']
              have hxne : some (⟨u0, hu1⟩ : L) ≠ some x0 := fun hEq ↦
                hrx (congrArg Subtype.val (Option.some.inj hEq) ▸ List.mem_cons_self)
              have hyne : some (⟨u0, hu1⟩ : L) ≠ some y0 := fun hEq ↦
                hry (congrArg Subtype.val (Option.some.inj hEq) ▸ List.mem_cons_self)
              exact ⟨some ⟨u0, hu1⟩, hu0_Cp, hxne, hyne, Walk.nil,
                fun hm ↦ hxne (List.mem_singleton.mp hm).symm,
                fun hm ↦ hyne (List.mem_singleton.mp hm).symm⟩
            | @cons w1 w2 _ hw12 r' ih =>
              have hw1x : some (⟨w1, hu1⟩ : L) ≠ some x0 := fun hEq ↦
                hrx (congrArg Subtype.val (Option.some.inj hEq) ▸ List.mem_cons_self)
              have hw1y : some (⟨w1, hu1⟩ : L) ≠ some y0 := fun hEq ↦
                hry (congrArg Subtype.val (Option.some.inj hEq) ▸ List.mem_cons_self)
              by_cases hw1_av : w1 = a ∨ w1 = v
              · have hw1_Cp : some (⟨w1, hu1⟩ : L) ∈ Cp := by
                  rw [hCp_tri]
                  rcases hw1_av with rfl | rfl <;> simp [a', v']
                exact ⟨some ⟨w1, hu1⟩, hw1_Cp, hw1x, hw1y, Walk.nil,
                  fun hm ↦ hw1x (List.mem_singleton.mp hm).symm,
                  fun hm ↦ hw1y (List.mem_singleton.mp hm).symm⟩
              · push Not at hw1_av
                by_cases hw2L : w2 ∈ L
                · obtain ⟨c, hcCp, hcx, hcy, t', ht'x, ht'y⟩ := ih hw2L hu2C
                    (fun hm ↦ hrx (List.mem_cons_of_mem w1 hm))
                    (fun hm ↦ hry (List.mem_cons_of_mem w1 hm))
                  have hadj_st : (starVertexGraph H S).Adj (some ⟨w1, hu1⟩) (some ⟨w2, hw2L⟩) :=
                    Or.inl hw12
                  refine ⟨c, hcCp, hcx, hcy, Walk.cons hadj_st t', ?_, ?_⟩
                  · intro hm; rcases List.mem_cons.mp hm with h1 | h2
                    · exact hw1x h1.symm
                    · exact ht'x h2
                  · intro hm; rcases List.mem_cons.mp hm with h1 | h2
                    · exact hw1y h1.symm
                    · exact ht'y h2
                · have hw2_notB : w2 ∉ B := fun hw2B ↦
                    hw2L (hL_no_B w1 hu1 hw1_av.1 hw1_av.2 w2 hw2B hw12)
                  have hw1S : (⟨w1, hu1⟩ : L) ∈ S := Or.inr (Or.inr ⟨w2, hw2_notB, hw12⟩)
                  refine ⟨none, by rw [hCp_tri]; simp, by simp, by simp,
                    Walk.cons (show (starVertexGraph H S).Adj (some ⟨w1, hu1⟩) none from hw1S)
                      Walk.nil, ?_, ?_⟩
                  · intro hm
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    rcases hm with h1 | h2
                    · exact hw1x h1.symm
                    · cases h2
                  · intro hm
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    rcases hm with h1 | h2
                    · exact hw1y h1.symm
                    · cases h2
          exact haux q z0.property hc0C hqx hqy
  have hHp_circ : IsCircuitGraph (starVertexGraph H S) νp γp Cp :=
    ⟨hOCD_p, hHp_conn2, hHp_no2⟩
  have hHp_rot : IsCircuitGraph (starVertexGraph H S) νp γp [some v', none, some a'] := by
    have hrot := hHp_circ.rotate 2
    simpa [hCp_tri] using hrot
  have hVa_conn2 : Hstar.IsVertexConnected 2 :=
    hHp_rot.induce_compl_singleton_isVertexConnected_two_of_triangle rfl h4_opt
  have hVa_reach : ∀ x : Option L, x ∉ Va →
      ∃ p : (starVertexGraph H S).Walk (some v') x, ∀ w ∈ p.support, w ∉ Va := by
    intro x hxVa
    have hx : x = some v' := not_not.mp hxVa
    subst hx
    exact ⟨Walk.nil, fun w hw ↦ by simp [Va, v', List.mem_singleton.mp hw]⟩
  obtain ⟨Cs, hCs_circ, -, hCs_edge, -, -⟩ := hHp_rot.of_outerDeleted_block (a := some v')
    (by simp) (by simp [Va, v']) hVa_conn2 hVa_reach
  have hna_edge : s((none : Option L), some a') ∈ cycleEdgeSet [some v', none, some a'] :=
    ⟨1, by simp, rfl⟩
  exact ⟨νp ∘ Subtype.val, fun _ _ hxy ↦ γp hxy, Cs, hCs_circ,
    hCs_edge ⟨none, fun h ↦ by cases h⟩
      ⟨some a', fun hEq ↦ hav (congrArg Subtype.val (Option.some.inj hEq))⟩ hna_edge⟩

end StarBlock

end ChenYuPlanar
