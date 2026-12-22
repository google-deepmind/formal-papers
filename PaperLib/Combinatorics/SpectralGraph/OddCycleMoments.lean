/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Unoriented Cycle Counts, Odd-Girth Moments, and Triangle Traces

This module bridges unoriented simple cycles (`SimpleGraph.SimpleCycle`), odd girth
(`SimpleGraph.eoddGirth`, `SimpleGraph.oddGirth`), triangle counts (`SimpleGraph.triangleCount`),
and adjacency spectral moments `tr(A(G)^k) = ∑ i, λ_i(G)^k` on finite simple graphs.

## Main declarations

- **Unoriented $k$-cycle finsets, counts, and triangle bridge**:
  `SimpleGraph.cyclesOfLength`, `SimpleGraph.cyclesOfLength_def`, `SimpleGraph.mem_cyclesOfLength`,
  `SimpleGraph.cycleCount`, `SimpleGraph.cycleCount_def`,
  `SimpleGraph.cyclesOfLength_eq_empty_of_lt_three`,
  `SimpleGraph.cycleCount_eq_zero_of_lt_three`,
  `SimpleGraph.cyclesOfLength_eq_empty_of_card_lt`,
  `SimpleGraph.cycleCount_eq_zero_of_isBipartite_of_odd`,
  `SimpleGraph.cycleCount_eq_zero_of_odd_lt_eoddGirth`,
  `SimpleGraph.cycleCount_eq_zero_of_odd_lt_oddGirth`, `SimpleGraph.cycleCount_oddGirth_pos`,
  `SimpleGraph.Iso.cycleCount_eq`, `SimpleGraph.cycleCount_three_eq_card_cliqueFinset_three`,
  `SimpleGraph.cycleCount_three_eq_triangleCount`.
- **Spectral moment and closed-walk trace formulas**:
  `SimpleGraph.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow`,
  `SimpleGraph.trace_adjMatrix_pow_eq_card_closedWalks`,
  `SimpleGraph.trace_adjMatrix_pow_eq_zero_of_odd_of_isBipartite`,
  `SimpleGraph.sum_adjEigenvalues_pow_eq_zero_of_odd_of_isBipartite`,
  `SimpleGraph.trace_adjMatrix_pow_eq_zero_of_odd_lt_eoddGirth`,
  `SimpleGraph.sum_adjEigenvalues_pow_eq_zero_of_odd_lt_eoddGirth`,
  `SimpleGraph.trace_adjMatrix_pow_eq_zero_of_odd_lt_oddGirth`,
  `SimpleGraph.sum_adjEigenvalues_pow_eq_zero_of_odd_lt_oddGirth`.
- **Shortest odd closed walks, dihedral fibers, odd-girth moments, and triangle trace `(P1)`**:
  `SimpleGraph.Walk.isCycle_of_odd_length_eq_eoddGirth`,
  `SimpleGraph.Walk.isCycle_of_odd_length_eq_oddGirth`,
  `SimpleGraph.Walk.isCycle_of_length_eq_three`,
  `SimpleGraph.card_cycleWalkFiber`, `SimpleGraph.card_isCycle_closedWalks_eq_two_mul`,
  `SimpleGraph.sum_card_closedWalks_eq_two_mul_cycleCount_of_forall_isCycle`,
  `SimpleGraph.sum_card_closedWalks_oddGirth`, `SimpleGraph.trace_adjMatrix_pow_oddGirth`,
  `SimpleGraph.sum_adjEigenvalues_pow_oddGirth`,
  `SimpleGraph.sum_card_closedWalks_three_eq_six_mul_triangleCount`,
  `SimpleGraph.trace_adjMatrix_cube_eq_six_mul_cycleCount`,
  `SimpleGraph.trace_adjMatrix_cube_eq_six_mul_triangleCount`,
  `SimpleGraph.sum_adjEigenvalues_cube_eq_six_mul_triangleCount`.
- **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.triangleCount_completeGraph_fin_three`,
  `SimpleGraph.cycleCount_three_completeGraph_fin_three`,
  `SimpleGraph.trace_adjMatrix_cube_completeGraph_fin_three`,
  `SimpleGraph.cycleCount_three_cycleGraph_five`,
  `SimpleGraph.triangleCount_cycleGraph_five`,
  `SimpleGraph.cycleCount_five_cycleGraph_five`,
  `SimpleGraph.trace_adjMatrix_cube_cycleGraph_five`,
  `SimpleGraph.trace_adjMatrix_pow_five_cycleGraph_five`,
  `SimpleGraph.triangleCount_cycleGraph_four`,
  `SimpleGraph.trace_adjMatrix_cube_cycleGraph_four`,
  `SimpleGraph.trace_adjMatrix_pow_odd_cycleGraph_four`.

## References

* Sona Pavlikova, Daniel Sevcovic, *On the Moore-Penrose pseudo-inversion of block symmetric
  matrices and its application in the graph theory*, arXiv:2207.11563 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Unoriented $k$-Cycle Finsets, Counts, and Triangle Bridge -/

section CycleCounts

variable {V : Type*}

/-- The finite set of unoriented simple cycles of length `k` in a finite simple graph `G`. -/
noncomputable def cyclesOfLength (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    Finset (SimpleCycle G) :=
  G.allSimpleCycles.filter fun γ ↦ γ.length = k

/-- Definitional unfolding of `SimpleGraph.cyclesOfLength`. -/
lemma cyclesOfLength_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.cyclesOfLength k = G.allSimpleCycles.filter fun γ ↦ γ.length = k := rfl

@[simp, grind =]
lemma mem_cyclesOfLength (G : SimpleGraph V) [Fintype V] (k : ℕ) (γ : SimpleCycle G) :
    γ ∈ G.cyclesOfLength k ↔ γ.length = k := by
  simp [cyclesOfLength_def]

/-- The number of unoriented simple cycles of length `k` in a finite simple graph `G`. -/
noncomputable def cycleCount (G : SimpleGraph V) [Fintype V] (k : ℕ) : ℕ :=
  (G.cyclesOfLength k).card

/-- Definitional unfolding of `SimpleGraph.cycleCount`. -/
lemma cycleCount_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.cycleCount k = (G.cyclesOfLength k).card := rfl

/-- No unoriented simple cycle has length strictly less than `3`. -/
lemma cyclesOfLength_eq_empty_of_lt_three (G : SimpleGraph V) [Fintype V] {k : ℕ} (hk : k < 3) :
    G.cyclesOfLength k = ∅ := by
  ext γ
  simp only [mem_cyclesOfLength, Finset.notMem_empty, iff_false]
  have h3 := γ.three_le_length
  omega

/-- For `k < 3`, a finite simple graph has zero simple cycles of length `k`. -/
lemma cycleCount_eq_zero_of_lt_three (G : SimpleGraph V) [Fintype V] {k : ℕ} (hk : k < 3) :
    G.cycleCount k = 0 := by
  rw [cycleCount_def, cyclesOfLength_eq_empty_of_lt_three G hk, Finset.card_empty]

/-- No unoriented simple cycle in a finite simple graph has length exceeding `Fintype.card V`. -/
lemma cyclesOfLength_eq_empty_of_card_lt (G : SimpleGraph V) [Fintype V] {k : ℕ}
    (hk : Fintype.card V < k) :
    G.cyclesOfLength k = ∅ := by
  ext γ
  simp only [mem_cyclesOfLength, Finset.notMem_empty, iff_false]
  have hle := γ.length_le_card
  omega

/-- A bipartite finite simple graph has zero simple cycles of any odd length `k`. -/
theorem cycleCount_eq_zero_of_isBipartite_of_odd {G : SimpleGraph V} [Fintype V]
    (hG : G.IsBipartite) {k : ℕ} (hk : Odd k) :
    G.cycleCount k = 0 := by
  rw [cycleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro γ hγ
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [mem_cyclesOfLength, SimpleCycle.length_ofWalk] at hγ
  exact (isBipartite_iff_not_exists_odd_isCycle.mp hG) ⟨u, c, hc, hγ ▸ hk⟩

/-- If `k` is odd and `(k : ℕ∞) < G.eoddGirth`, then `G` has zero simple cycles of length `k`. -/
theorem cycleCount_eq_zero_of_odd_lt_eoddGirth {G : SimpleGraph V} [Fintype V] {k : ℕ}
    (hk : Odd k) (hlt : (k : ℕ∞) < G.eoddGirth) :
    G.cycleCount k = 0 := by
  rw [cycleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro γ hγ
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [mem_cyclesOfLength, SimpleCycle.length_ofWalk] at hγ
  have hle := hc.eoddGirth_le_length (hγ ▸ hk)
  rw [hγ] at hle
  exact not_lt_of_ge hle hlt

/-- If `k` is odd and `k < G.oddGirth`, then `G` has zero simple cycles of length `k`. -/
theorem cycleCount_eq_zero_of_odd_lt_oddGirth {G : SimpleGraph V} [Fintype V] {k : ℕ}
    (hk : Odd k) (hlt : k < G.oddGirth) :
    G.cycleCount k = 0 :=
  cycleCount_eq_zero_of_odd_lt_eoddGirth hk
    ((ENat.natCast_lt_natCast.mpr hlt).trans_le natCast_oddGirth_le_eoddGirth)

/-- Every nonbipartite finite simple graph has at least one simple cycle of length `G.oddGirth`. -/
theorem cycleCount_oddGirth_pos {G : SimpleGraph V} [Fintype V] (hG : ¬ G.IsBipartite) :
    0 < G.cycleCount G.oddGirth := by
  rw [cycleCount_def, Finset.card_pos]
  obtain ⟨u, w, hw, _, hlen⟩ := exists_oddGirth_eq_length hG
  refine ⟨SimpleCycle.ofWalk w hw, ?_⟩
  rw [mem_cyclesOfLength, SimpleCycle.length_ofWalk, hlen]

private lemma isSimpleCycleEdgeSet_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {s : Finset (Sym2 V)} (hs : G.IsSimpleCycleEdgeSet s) :
    H.IsSimpleCycleEdgeSet (s.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩) := by
  obtain ⟨u, c, hc, hmem⟩ := hs
  refine ⟨e u, c.map e.toHom, hc.map e.injective, fun x ↦ ?_⟩
  rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (hmem y).mp hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (hmem y).mpr hy, rfl⟩

/-- Graph isomorphisms preserve the `k`-cycle count `SimpleGraph.cycleCount`. -/
theorem Iso.cycleCount_eq {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.cycleCount k = H.cycleCount k := by
  classical
  let f : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  let g : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
  have hgf : ∀ s : Finset (Sym2 V), (s.map f).map g = s := fun s ↦ by
    ext x
    simp only [Finset.mem_map, f, g, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hz
    · intro hx
      exact ⟨Sym2.map e x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
  let mapCycle : SimpleCycle G → SimpleCycle H :=
    fun γ ↦ ⟨γ.edges.map f, isSimpleCycleEdgeSet_map_iso e γ.isSimpleCycleEdgeSet⟩
  rw [cycleCount_def, cycleCount_def]
  refine Finset.card_bij (fun γ _ ↦ mapCycle γ) ?_ ?_ ?_
  · intro γ hγ
    rw [mem_cyclesOfLength] at hγ ⊢
    rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ]
  · intro γ₁ _ γ₂ _ heq
    apply SimpleCycle.ext
    have h1 : (γ₁.edges.map f).map g = (γ₂.edges.map f).map g :=
      congrArg (Finset.map g) (congrArg SimpleCycle.edges heq)
    simpa [hgf] using h1
  · intro γ' hγ'
    rw [mem_cyclesOfLength] at hγ'
    let γ : SimpleCycle G :=
      ⟨γ'.edges.map g, isSimpleCycleEdgeSet_map_iso e.symm γ'.isSimpleCycleEdgeSet⟩
    refine ⟨γ, ?_, ?_⟩
    · rw [mem_cyclesOfLength, SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def,
        hγ']
    · apply SimpleCycle.ext
      ext x
      simp only [mapCycle, γ, SimpleCycle.edges_mk, Finset.mem_map, f, g,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa [Sym2.map_map] using hz
      · intro hx
        exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩

private lemma sym2_mem_edges_three_walk {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))).edges =
      [s(a, b), s(b, c), s(c, a)] := rfl

private lemma biUnion_toFinset_three_cycle {G : SimpleGraph V} [DecidableEq V]
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hw : (Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))).IsCycle) :
    (SimpleCycle.ofWalk (Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil)))
        hw).edges.biUnion Sym2.toFinset = {a, b, c} := by
  ext x
  simp only [Finset.mem_biUnion, SimpleCycle.mem_edges_ofWalk_iff, sym2_mem_edges_three_walk,
    List.mem_cons, List.not_mem_nil, or_false, Sym2.mem_toFinset, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨e, rfl | rfl | rfl, hx⟩ <;> simp only [Sym2.mem_iff] at hx <;> tauto
  · rintro (hx | hx | hx)
    · subst hx; exact ⟨s(x, b), Or.inl rfl, Sym2.mem_mk_left x b⟩
    · subst hx; exact ⟨s(x, c), Or.inr (Or.inl rfl), Sym2.mem_mk_left x c⟩
    · subst hx; exact ⟨s(x, a), Or.inr (Or.inr rfl), Sym2.mem_mk_left x a⟩

/-- The number of unoriented `3`-cycles in a finite simple graph equals the cardinality of
`G.cliqueFinset 3`. -/
theorem cycleCount_three_eq_card_cliqueFinset_three (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.cycleCount 3 = (G.cliqueFinset 3).card := by
  rw [cycleCount_def]
  refine Finset.card_bij (fun γ _ ↦ γ.edges.biUnion Sym2.toFinset) ?_ ?_ ?_
  · intro γ hγ
    rw [mem_cyclesOfLength] at hγ
    obtain ⟨a, w, hw, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hγ
    rcases w with _ | ⟨hab, w₁⟩; · simp at hγ
    rcases w₁ with _ | ⟨hbc, w₂⟩; · simp at hγ
    rcases w₂ with _ | ⟨hca, w₃⟩; · simp at hγ
    rcases w₃ with _ | ⟨_, _⟩
    · rw [biUnion_toFinset_three_cycle hab hbc hca hw, mem_cliqueFinset_iff]
      exact is3Clique_iff.mpr ⟨a, _, _, hab, hca.symm, hbc, rfl⟩
    · simp at hγ
  · intro γ₁ hγ₁ γ₂ hγ₂ heq
    rw [mem_cyclesOfLength] at hγ₁ hγ₂
    have heq_edges : ∀ γ ∈ G.cyclesOfLength 3,
        γ.edges = (γ.edges.biUnion Sym2.toFinset).sym2.filter (fun e ↦ ¬ e.IsDiag) := by
      intro γ hγ
      rw [mem_cyclesOfLength] at hγ
      obtain ⟨a, w, hw, rfl⟩ := γ.exists_ofWalk_eq
      rw [SimpleCycle.length_ofWalk] at hγ
      rcases w with _ | ⟨hab, w₁⟩; · simp at hγ
      rcases w₁ with _ | ⟨hbc, w₂⟩; · simp at hγ
      rcases w₂ with _ | ⟨hca, w₃⟩; · simp at hγ
      rcases w₃ with _ | ⟨_, _⟩
      · rw [biUnion_toFinset_three_cycle hab hbc hca hw]
        ext e
        induction e using Sym2.ind with | _ x y =>
        simp only [SimpleCycle.mem_edges_ofWalk_iff, sym2_mem_edges_three_walk, List.mem_cons,
          List.not_mem_nil, or_false, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff,
          Sym2.mk_isDiag_iff]
        constructor
        · rintro (he | he | he)
          · have hx : x ∈ s(a, _) := he ▸ Sym2.mem_mk_left x y
            have hy : y ∈ s(a, _) := he ▸ Sym2.mem_mk_right x y
            simp only [Sym2.mem_iff] at hx hy
            refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hz with rfl | rfl <;> tauto
            · rw [hxy] at he
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hab.ne (h1.symm.trans h2)
              · exact hab.ne (h2.symm.trans h1)
          · have hx : x ∈ s(_, _) := he ▸ Sym2.mem_mk_left x y
            have hy : y ∈ s(_, _) := he ▸ Sym2.mem_mk_right x y
            simp only [Sym2.mem_iff] at hx hy
            refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hz with rfl | rfl <;> tauto
            · rw [hxy] at he
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hbc.ne (h1.symm.trans h2)
              · exact hbc.ne (h2.symm.trans h1)
          · have hx : x ∈ s(_, a) := he ▸ Sym2.mem_mk_left x y
            have hy : y ∈ s(_, a) := he ▸ Sym2.mem_mk_right x y
            simp only [Sym2.mem_iff] at hx hy
            refine ⟨fun z hz ↦ ?_, fun hxy ↦ ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hz with rfl | rfl <;> tauto
            · rw [hxy] at he
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hca.ne (h1.symm.trans h2)
              · exact hca.ne (h2.symm.trans h1)
        · rintro ⟨hmem, hxy⟩
          have hx := hmem x (Or.inl rfl)
          have hy := hmem y (Or.inr rfl)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact absurd rfl hxy
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact absurd rfl hxy
      · simp at hγ
    apply SimpleCycle.ext
    rw [heq_edges γ₁ (mem_cyclesOfLength G 3 γ₁ |>.mpr hγ₁),
      heq_edges γ₂ (mem_cyclesOfLength G 3 γ₂ |>.mpr hγ₂), heq]
  · intro s hs
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm .nil))
    have hw : w.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨Walk.IsPath.mk' ?_, ?_⟩
      · simp [hbc.ne, hab.ne.symm, hac.ne.symm]
      · simp [Walk.edges_cons, hab.ne, hbc.ne, hac.ne]
    refine ⟨SimpleCycle.ofWalk w hw, ?_, ?_⟩
    · rw [mem_cyclesOfLength, SimpleCycle.length_ofWalk]
      rfl
    · exact biUnion_toFinset_three_cycle hab hbc hac.symm hw

/-- The number of unoriented `3`-cycles in a finite simple graph equals `G.triangleCount`. -/
theorem cycleCount_three_eq_triangleCount (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.cycleCount 3 = G.triangleCount := by
  rw [cycleCount_three_eq_card_cliqueFinset_three, triangleCount_def]

end CycleCounts

/-! ### 2. Spectral Moment and Closed-Walk Trace Formulas -/

section TraceMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The trace of the `k`-th power of the real adjacency matrix equals the sum of the `k`-th powers
of its real adjacency eigenvalues. -/
theorem trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k).trace = ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ k := by
  rw [G.isHermitian_adjMatrix_real.trace_pow_eq_sum_eigenvalues_pow k, adjEigenvalues_def]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvalues]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The trace of the `k`-th power of the real adjacency matrix equals the total number of closed
walks of length `k` in `G`. -/
theorem trace_adjMatrix_pow_eq_card_closedWalks (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ((G.adjMatrix ℝ) ^ k).trace =
      ((∑ u : V, Fintype.card {w : G.Walk u u // w.length = k} : ℕ) : ℝ) := by
  rw [Matrix.trace, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, adjMatrix_pow_apply_eq_card_walk]
  rfl

/-- If `G` is bipartite and `k` is odd, then `tr(A(G)^k) = 0`. -/
theorem trace_adjMatrix_pow_eq_zero_of_odd_of_isBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) {k : ℕ} (hk : Odd k) :
    ((G.adjMatrix ℝ) ^ k).trace = 0 := by
  rw [trace_adjMatrix_pow_eq_card_closedWalks, Nat.cast_eq_zero, Finset.sum_eq_zero]
  intro u _
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨w, hlen⟩ ↦
    (Nat.not_even_iff_odd.mpr (hlen ▸ hk)) (isBipartite_iff_forall_walk_even.mp hG u w)⟩

/-- If `G` is bipartite and `k` is odd, then the `k`-th spectral moment
`∑ i, (G.adjEigenvalues i) ^ k` vanishes. -/
theorem sum_adjEigenvalues_pow_eq_zero_of_odd_of_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) {k : ℕ} (hk : Odd k) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ k = 0 := by
  rw [← trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow,
    trace_adjMatrix_pow_eq_zero_of_odd_of_isBipartite hG hk]

/-- If `k` is odd and `(k : ℕ∞) < G.eoddGirth`, then `tr(A(G)^k) = 0`. -/
theorem trace_adjMatrix_pow_eq_zero_of_odd_lt_eoddGirth {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : Odd k) (hlt : (k : ℕ∞) < G.eoddGirth) :
    ((G.adjMatrix ℝ) ^ k).trace = 0 := by
  rw [trace_adjMatrix_pow_eq_card_closedWalks, Nat.cast_eq_zero, Finset.sum_eq_zero]
  intro u _
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, hlen⟩ ↦ ?_⟩
  have hle := w.eoddGirth_le_length_of_odd (hlen ▸ hk)
  rw [hlen] at hle
  exact not_lt_of_ge hle hlt

/-- If `k` is odd and `(k : ℕ∞) < G.eoddGirth`, then `∑ i, (G.adjEigenvalues i) ^ k = 0`. -/
theorem sum_adjEigenvalues_pow_eq_zero_of_odd_lt_eoddGirth {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : Odd k) (hlt : (k : ℕ∞) < G.eoddGirth) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ k = 0 := by
  rw [← trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow,
    trace_adjMatrix_pow_eq_zero_of_odd_lt_eoddGirth hk hlt]

/-- If `k` is odd and `k < G.oddGirth`, then `tr(A(G)^k) = 0`. -/
theorem trace_adjMatrix_pow_eq_zero_of_odd_lt_oddGirth {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : Odd k) (hlt : k < G.oddGirth) :
    ((G.adjMatrix ℝ) ^ k).trace = 0 :=
  trace_adjMatrix_pow_eq_zero_of_odd_lt_eoddGirth hk
    ((ENat.natCast_lt_natCast.mpr hlt).trans_le natCast_oddGirth_le_eoddGirth)

/-- If `k` is odd and `k < G.oddGirth`, then `∑ i, (G.adjEigenvalues i) ^ k = 0`. -/
theorem sum_adjEigenvalues_pow_eq_zero_of_odd_lt_oddGirth {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : Odd k) (hlt : k < G.oddGirth) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ k = 0 := by
  rw [← trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow,
    trace_adjMatrix_pow_eq_zero_of_odd_lt_oddGirth hk hlt]

end TraceMoments

/-! ### 3. Shortest Odd Closed Walks, Dihedral Fibers, and Odd-Girth / Triangle Moments -/

section OddGirthAndTriangleMoments

private lemma isCycle_of_odd_length_of_nodup_tail {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have hnodup' : (Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h
              exact h.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private lemma exists_closed_subwalk_of_not_nodup_support {V : Type*} {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · refine ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
      simp
    · have hrnot : ¬ r.support.Nodup := fun hr ↦ hnodup ⟨hxr, hr⟩
      obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih hrnot
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

/-- Every closed walk of odd length equal to `G.eoddGirth` is a simple cycle. -/
theorem Walk.isCycle_of_odd_length_eq_eoddGirth {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hodd : Odd w.length) (hlen : (w.length : ℕ∞) = G.eoddGirth) :
    w.IsCycle := by
  by_cases hnodup : w.support.tail.Nodup
  · exact isCycle_of_odd_length_of_nodup_tail hodd hnodup
  · exfalso
    cases w with
    | nil => simp at hodd
    | @cons _ x _ h₁ q =>
      have hqnot : ¬ q.support.Nodup := by simpa using hnodup
      obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup_support q hqnot
      let w' : G.Walk u u := Walk.cons h₁ (q₁.append q₃)
      have hsum : w'.length + q₂.length = (Walk.cons h₁ (q₁.append (q₂.append q₃))).length := by
        simp only [w', Walk.length_cons, Walk.length_append]
        omega
      have hw'pos : 0 < w'.length := by simp [w']
      have hlt₁ : w'.length < (Walk.cons h₁ (q₁.append (q₂.append q₃))).length := by omega
      have hlt₂ : q₂.length < (Walk.cons h₁ (q₁.append (q₂.append q₃))).length := by omega
      have hodd_or : Odd w'.length ∨ Odd q₂.length := by
        by_contra! hneven
        exact (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ hneven.1.add hneven.2)
      rcases hodd_or with hoddw' | hoddq₂
      · have hle := w'.eoddGirth_le_length_of_odd hoddw'
        rw [← hlen] at hle
        exact not_lt_of_ge (ENat.natCast_le_natCast.mp hle) hlt₁
      · have hle := q₂.eoddGirth_le_length_of_odd hoddq₂
        rw [← hlen] at hle
        exact not_lt_of_ge (ENat.natCast_le_natCast.mp hle) hlt₂

/-- Every closed walk of odd length equal to `G.oddGirth` is a simple cycle. -/
theorem Walk.isCycle_of_odd_length_eq_oddGirth {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hodd : Odd w.length) (hlen : w.length = G.oddGirth) :
    w.IsCycle := by
  have hpos : 0 < G.oddGirth := by
    rw [← hlen]
    exact hodd.pos
  have hnb : ¬ G.IsBipartite := oddGirth_pos.mp hpos
  exact Walk.isCycle_of_odd_length_eq_eoddGirth hodd
    (by rw [hlen, natCast_oddGirth_eq_eoddGirth hnb])

/-- Every closed walk of length `3` in a simple graph is a simple cycle. -/
theorem Walk.isCycle_of_length_eq_three {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hlen : w.length = 3) :
    w.IsCycle := by
  rcases w with _ | ⟨hab, w₁⟩; · simp at hlen
  rcases w₁ with _ | ⟨hbc, w₂⟩; · simp at hlen
  rcases w₂ with _ | ⟨hca, w₃⟩; · simp at hlen
  rcases w₃ with _ | ⟨_, _⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨Walk.IsPath.mk' ?_, ?_⟩
    · simp [hbc.ne, hca.ne, hab.ne.symm]
    · simp [Walk.edges_cons, hab.ne, hbc.ne, hca.ne']
  · simp at hlen

private lemma isCycle_ne_reverse {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : c ≠ c.reverse := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ v₁ _ h₁ q =>
    have hq : q.IsPath := ((Walk.cons_isCycle_iff q h₁).mp hc).1
    have h3 := hc.three_le_length
    rw [Walk.length_cons] at h3
    have hqrev_len : 2 ≤ q.reverse.length := by simpa using h3
    cases hqr : q.reverse with
    | nil => simp [hqr] at hqrev_len
    | @cons _ v₂ _ h₂ r =>
      have hrlen : 1 ≤ r.length := by
        have := congrArg Walk.length hqr
        simp only [Walk.length_reverse, Walk.length_cons] at this
        omega
      intro heq
      have hrev_eq :
          (Walk.cons h₁ q).reverse = Walk.cons h₂ (r.append (Walk.cons h₁.symm .nil)) := by
        rw [Walk.reverse_cons, hqr, Walk.cons_append]
      rw [hrev_eq] at heq
      have hv : v₁ = v₂ := by simpa using congrArg Walk.snd heq
      subst hv
      have hnodup := hq.reverse.support_nodup
      rw [hqr, Walk.support_cons, List.nodup_cons] at hnodup
      cases r with
      | nil => simp at hrlen
      | @cons _ w _ h₃ r' =>
        have hnd := hnodup.2
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 r'.end_mem_support

private lemma card_cycleWalkFiber_of_length_eq {V : Type*} {G : SimpleGraph V}
    (γ : SimpleCycle G) {k : ℕ} (hk : γ.length = k) :
    Nat.card {x : Σ u : V, {w : G.Walk u u // w.length = k} //
      ∃ hc : x.2.val.IsCycle, SimpleCycle.ofWalk x.2.val hc = γ} = 2 * k := by
  classical
  obtain ⟨u₀, c₀, hc₀, hγ⟩ := γ.exists_ofWalk_eq
  have hc₀_len : c₀.length = k := by
    rw [← SimpleCycle.length_ofWalk c₀ hc₀, hγ, hk]
  let T := {x : Σ u : V, {w : G.Walk u u // w.length = k} //
    ∃ hc : x.2.val.IsCycle, SimpleCycle.ofWalk x.2.val hc = γ}
  let ψ : {u : V // u ∈ c₀.support} × Bool → T := fun p ↦
    match p.2 with
    | false =>
      ⟨⟨p.1.val, ⟨c₀.rotate p.1.val p.1.property,
          (c₀.length_rotate p.1.val p.1.property).trans hc₀_len⟩⟩,
        ⟨hc₀.rotate p.1.property, by rw [SimpleCycle.ofWalk_rotate c₀ hc₀ p.1.property, hγ]⟩⟩
    | true =>
      ⟨⟨p.1.val, ⟨(c₀.rotate p.1.val p.1.property).reverse,
          by rw [Walk.length_reverse, c₀.length_rotate, hc₀_len]⟩⟩,
        ⟨(hc₀.rotate p.1.property).reverse, by
          rw [SimpleCycle.ofWalk_reverse (c₀.rotate p.1.val p.1.property) (hc₀.rotate p.1.property),
            SimpleCycle.ofWalk_rotate c₀ hc₀ p.1.property, hγ]⟩⟩
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u₁, hu₁⟩, b₁⟩ ⟨⟨u₂, hu₂⟩, b₂⟩ heq
      have hu : u₁ = u₂ := by
        have h1 : (ψ (⟨u₁, hu₁⟩, b₁)).val.1 = (ψ (⟨u₂, hu₂⟩, b₂)).val.1 :=
          congrArg (fun z : T ↦ z.val.1) heq
        cases b₁ <;> cases b₂ <;> exact h1
      subst hu
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h1 := (Sigma.ext_iff.mp (Subtype.ext_iff.mp heq)).2
        simp only [ψ, heq_eq_eq, Subtype.ext_iff] at h1
        exact isCycle_ne_reverse (hc₀.rotate hu₁) h1
      · exfalso
        have h1 := (Sigma.ext_iff.mp (Subtype.ext_iff.mp heq)).2
        simp only [ψ, heq_eq_eq, Subtype.ext_iff] at h1
        exact isCycle_ne_reverse (hc₀.rotate hu₁) h1.symm
      · rfl
    · rintro ⟨⟨u, ⟨w, hlen⟩⟩, ⟨hw, hof⟩⟩
      have heq_of : SimpleCycle.ofWalk c₀ hc₀ = SimpleCycle.ofWalk w hw := hγ.trans hof.symm
      obtain ⟨hu, hrot | hrot⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₀ hc₀ w hw).mp heq_of
      · refine ⟨(⟨u, hu⟩, false), ?_⟩
        apply Subtype.ext
        dsimp [ψ]
        congr 1
        exact Subtype.ext hrot.symm
      · refine ⟨(⟨u, hu⟩, true), ?_⟩
        apply Subtype.ext
        dsimp [ψ]
        congr 1
        exact Subtype.ext hrot.symm
  have hcard_supp : Nat.card {u : V // u ∈ c₀.support} = k := by
    have hset : ∀ u : V, u ∈ c₀.support ↔ u ∈ c₀.support.tail := by
      cases hc₀_eq : c₀ with
      | nil => exact (hc₀.ne_nil hc₀_eq).elim
      | @cons _ v _ h₁ q =>
        intro u
        simp only [Walk.support_cons, List.mem_cons, List.tail_cons]
        exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ q.end_mem_support) id, Or.inr⟩
    calc Nat.card {u : V // u ∈ c₀.support}
        = Nat.card {u : V // u ∈ c₀.support.tail} :=
          Nat.card_congr (Equiv.subtypeEquivRight hset)
      _ = Nat.card {u : V // u ∈ c₀.support.tail.toFinset} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm)
      _ = Fintype.card {u : V // u ∈ c₀.support.tail.toFinset} := Nat.card_eq_fintype_card
      _ = c₀.support.tail.toFinset.card := Fintype.card_coe _
      _ = c₀.support.tail.length := List.toFinset_card_of_nodup hc₀.support_nodup
      _ = c₀.length := by rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
      _ = k := hc₀_len
  rw [← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_prod, hcard_supp,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- For every unoriented simple cycle `γ` of `G`, there are exactly `2 * γ.length` rooted
oriented simple cycle walks representing `γ`. -/
theorem card_cycleWalkFiber {V : Type*} {G : SimpleGraph V} (γ : SimpleCycle G) :
    Nat.card {x : Σ u : V, {w : G.Walk u u // w.length = γ.length} //
      ∃ hc : x.2.val.IsCycle, SimpleCycle.ofWalk x.2.val hc = γ} = 2 * γ.length :=
  card_cycleWalkFiber_of_length_eq γ rfl

/-- For every `k : ℕ`, the number of rooted oriented simple cycle walks of length `k` in a finite
simple graph `G` equals `2 * k * G.cycleCount k`. -/
theorem card_isCycle_closedWalks_eq_two_mul {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Nat.card {x : Σ u : V, {w : G.Walk u u // w.length = k} // x.2.val.IsCycle} =
      2 * k * G.cycleCount k := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let S := {x : Σ u : V, {w : G.Walk u u // w.length = k} // x.2.val.IsCycle}
  let f : S → {γ : SimpleCycle G // γ ∈ G.cyclesOfLength k} :=
    fun x ↦ ⟨SimpleCycle.ofWalk x.val.2.val x.property,
      (mem_cyclesOfLength G k _).mpr (by rw [SimpleCycle.length_ofWalk, x.val.2.property])⟩
  have : Finite S := Finite.of_injective (fun x : S ↦ x.val) Subtype.coe_injective
  have : ∀ γ : {γ : SimpleCycle G // γ ∈ G.cyclesOfLength k}, Finite {x : S // f x = γ} :=
    fun _ ↦ Subtype.finite
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  have hfib : ∀ γ : {γ : SimpleCycle G // γ ∈ G.cyclesOfLength k},
      Nat.card {x : S // f x = γ} = 2 * k := fun ⟨γ, hγ⟩ ↦ by
    have heq : Nat.card {x : S // f x = ⟨γ, hγ⟩} =
        Nat.card {x : Σ u : V, {w : G.Walk u u // w.length = k} //
          ∃ hc : x.2.val.IsCycle, SimpleCycle.ofWalk x.2.val hc = γ} := by
      refine Nat.card_congr ?_
      exact
        { toFun := fun ⟨⟨x, hx⟩, hfx⟩ ↦ ⟨x, hx, congrArg Subtype.val hfx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [heq]
    exact card_cycleWalkFiber_of_length_eq γ ((mem_cyclesOfLength G k γ).mp hγ)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    cycleCount_def, mul_comm]

/-- Whenever every closed walk of length `k` in `G` is a simple cycle, the total number of closed
walks of length `k` equals `2 * k * G.cycleCount k`. -/
theorem sum_card_closedWalks_eq_two_mul_cycleCount_of_forall_isCycle {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : ∀ (u : V) (w : G.Walk u u), w.length = k → w.IsCycle) :
    ∑ u : V, Fintype.card {w : G.Walk u u // w.length = k} = 2 * k * G.cycleCount k := by
  rw [← Fintype.card_sigma, ← Nat.card_eq_fintype_card]
  have heq : Nat.card (Σ u : V, {w : G.Walk u u // w.length = k}) =
      Nat.card {x : Σ u : V, {w : G.Walk u u // w.length = k} // x.2.val.IsCycle} :=
    Nat.card_congr
      (Equiv.subtypeUnivEquiv fun x : Σ u : V, {w : G.Walk u u // w.length = k} ↦
        hk x.1 x.2.val x.2.property).symm
  rw [heq, card_isCycle_closedWalks_eq_two_mul]

/-- For a nonbipartite finite simple graph `G`, the number of closed walks of length `G.oddGirth`
equals `2 * G.oddGirth * G.cycleCount G.oddGirth`. -/
theorem sum_card_closedWalks_oddGirth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ G.IsBipartite) :
    ∑ u : V, Fintype.card {w : G.Walk u u // w.length = G.oddGirth} =
      2 * G.oddGirth * G.cycleCount G.oddGirth :=
  sum_card_closedWalks_eq_two_mul_cycleCount_of_forall_isCycle G fun _ _ hlen ↦
    Walk.isCycle_of_odd_length_eq_oddGirth (hlen ▸ odd_oddGirth hG) hlen

/-- For a nonbipartite finite simple graph `G` with odd girth `g = G.oddGirth`,
`tr(A(G)^g) = 2 * g * G.cycleCount g`. -/
theorem trace_adjMatrix_pow_oddGirth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ G.IsBipartite) :
    ((G.adjMatrix ℝ) ^ G.oddGirth).trace =
      2 * (G.oddGirth : ℝ) * (G.cycleCount G.oddGirth : ℝ) := by
  rw [trace_adjMatrix_pow_eq_card_closedWalks, sum_card_closedWalks_oddGirth hG]
  push_cast
  ring

/-- For a nonbipartite finite simple graph `G` with odd girth `g = G.oddGirth`,
`∑ i, (G.adjEigenvalues i) ^ g = 2 * g * G.cycleCount g`. -/
theorem sum_adjEigenvalues_pow_oddGirth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ G.IsBipartite) :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ G.oddGirth =
      2 * (G.oddGirth : ℝ) * (G.cycleCount G.oddGirth : ℝ) := by
  rw [← trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow, trace_adjMatrix_pow_oddGirth hG]

/-- For every finite simple graph `G`, the number of closed walks of length `3` equals
`6 * G.triangleCount`. -/
theorem sum_card_closedWalks_three_eq_six_mul_triangleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, Fintype.card {w : G.Walk u u // w.length = 3} = 6 * G.triangleCount := by
  rw [sum_card_closedWalks_eq_two_mul_cycleCount_of_forall_isCycle G
    (fun _ _ hlen ↦ Walk.isCycle_of_length_eq_three hlen), cycleCount_three_eq_triangleCount]

/-- For every finite simple graph `G`, `tr(A(G)^3) = 6 * G.cycleCount 3`. -/
theorem trace_adjMatrix_cube_eq_six_mul_cycleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 3).trace = 6 * (G.cycleCount 3 : ℝ) := by
  rw [trace_adjMatrix_pow_eq_card_closedWalks,
    sum_card_closedWalks_eq_two_mul_cycleCount_of_forall_isCycle G
      (fun _ _ hlen ↦ Walk.isCycle_of_length_eq_three hlen)]
  push_cast
  ring

/-- For every finite simple graph `G`, `tr(A(G)^3) = 6 * G.triangleCount`. -/
theorem trace_adjMatrix_cube_eq_six_mul_triangleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 3).trace = 6 * (G.triangleCount : ℝ) := by
  rw [trace_adjMatrix_cube_eq_six_mul_cycleCount, cycleCount_three_eq_triangleCount]

/-- For every finite simple graph `G`, `∑ i, (G.adjEigenvalues i) ^ 3 = 6 * G.triangleCount`. -/
theorem sum_adjEigenvalues_cube_eq_six_mul_triangleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ 3 = 6 * (G.triangleCount : ℝ) := by
  rw [← trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow,
    trace_adjMatrix_cube_eq_six_mul_triangleCount]

end OddGirthAndTriangleMoments

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The complete graph `K_3` on `Fin 3` has `triangleCount = 1`. -/
theorem triangleCount_completeGraph_fin_three :
    (completeGraph (Fin 3)).triangleCount = 1 := by
  rw [triangleCount_def]
  have hcl : (completeGraph (Fin 3)).cliqueFinset 3 = {Finset.univ} := by
    ext s
    rw [mem_cliqueFinset_iff, Finset.mem_singleton]
    constructor
    · intro hs
      exact Finset.eq_univ_of_card s (by simpa using hs.card_eq)
    · rintro rfl
      refine ⟨?_, by simp⟩
      intro x _ y _ hxy
      exact hxy
  rw [hcl, Finset.card_singleton]

/-- The complete graph `K_3` on `Fin 3` has `cycleCount 3 = 1`. -/
theorem cycleCount_three_completeGraph_fin_three :
    (completeGraph (Fin 3)).cycleCount 3 = 1 := by
  rw [cycleCount_three_eq_triangleCount, triangleCount_completeGraph_fin_three]

/-- The complete graph `K_3` on `Fin 3` satisfies `tr(A(K_3)^3) = 6`. -/
theorem trace_adjMatrix_cube_completeGraph_fin_three :
    ((completeGraph (Fin 3)).adjMatrix ℝ ^ 3).trace = 6 := by
  rw [trace_adjMatrix_cube_eq_six_mul_triangleCount, triangleCount_completeGraph_fin_three]
  norm_num

/-- The `5`-cycle `cycleGraph 5` has `cycleCount 3 = 0`. -/
theorem cycleCount_three_cycleGraph_five : (cycleGraph 5).cycleCount 3 = 0 :=
  cycleCount_eq_zero_of_odd_lt_oddGirth (by decide : Odd 3)
    (by rw [oddGirth_cycleGraph_five]; decide)

/-- The `5`-cycle `cycleGraph 5` has `triangleCount = 0`. -/
theorem triangleCount_cycleGraph_five : (cycleGraph 5).triangleCount = 0 := by
  rw [← cycleCount_three_eq_triangleCount, cycleCount_three_cycleGraph_five]

/-- The `5`-cycle `cycleGraph 5` has `cycleCount 5 = 1`. -/
theorem cycleCount_five_cycleGraph_five : (cycleGraph 5).cycleCount 5 = 1 := by
  have hnb : ¬ (cycleGraph 5).IsBipartite := by
    rw [← oddGirth_pos, oddGirth_cycleGraph_five]
    decide
  have hpos : 0 < (cycleGraph 5).cycleCount 5 := by
    simpa [oddGirth_cycleGraph_five] using cycleCount_oddGirth_pos hnb
  have hle : (cycleGraph 5).cycleCount 5 ≤ 1 := by
    rw [cycleCount_def, Finset.card_le_one]
    intro γ₁ h₁ γ₂ h₂
    rw [mem_cyclesOfLength] at h₁ h₂
    have heq_edgeFinset : ∀ γ : SimpleCycle (cycleGraph 5), γ.length = 5 →
        γ.edges = (cycleGraph 5).edgeFinset := fun γ hlen ↦ by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro e he
        exact (cycleGraph 5).mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
      · have hcard : (cycleGraph 5).edgeFinset.card = 5 := by decide
        rw [hcard, ← SimpleCycle.length_def, hlen]
    exact SimpleCycle.ext ((heq_edgeFinset γ₁ h₁).trans (heq_edgeFinset γ₂ h₂).symm)
  omega

/-- The `5`-cycle `cycleGraph 5` satisfies `tr(A(C_5)^3) = 0`. -/
theorem trace_adjMatrix_cube_cycleGraph_five :
    ((cycleGraph 5).adjMatrix ℝ ^ 3).trace = 0 :=
  trace_adjMatrix_pow_eq_zero_of_odd_lt_oddGirth (by decide : Odd 3)
    (by rw [oddGirth_cycleGraph_five]; decide)

/-- The `5`-cycle `cycleGraph 5` satisfies `tr(A(C_5)^5) = 10`. -/
theorem trace_adjMatrix_pow_five_cycleGraph_five :
    ((cycleGraph 5).adjMatrix ℝ ^ 5).trace = 10 := by
  have hnb : ¬ (cycleGraph 5).IsBipartite := by
    rw [← oddGirth_pos, oddGirth_cycleGraph_five]
    decide
  have h := trace_adjMatrix_pow_oddGirth hnb
  rw [oddGirth_cycleGraph_five, cycleCount_five_cycleGraph_five] at h
  rw [h]
  norm_num

/-- The bipartite `4`-cycle `cycleGraph 4` has `triangleCount = 0`. -/
theorem triangleCount_cycleGraph_four : (cycleGraph 4).triangleCount = 0 := by
  have hbip : (cycleGraph 4).IsBipartite := eoddGirth_eq_top.mp eoddGirth_cycleGraph_four
  rw [← cycleCount_three_eq_triangleCount]
  exact cycleCount_eq_zero_of_isBipartite_of_odd hbip (by decide : Odd 3)

/-- The bipartite `4`-cycle `cycleGraph 4` satisfies `tr(A(C_4)^3) = 0`. -/
theorem trace_adjMatrix_cube_cycleGraph_four :
    ((cycleGraph 4).adjMatrix ℝ ^ 3).trace = 0 := by
  have hbip : (cycleGraph 4).IsBipartite := eoddGirth_eq_top.mp eoddGirth_cycleGraph_four
  exact trace_adjMatrix_pow_eq_zero_of_odd_of_isBipartite hbip (by decide : Odd 3)

/-- The bipartite `4`-cycle `cycleGraph 4` has `tr(A(C_4)^k) = 0` for every odd `k`. -/
theorem trace_adjMatrix_pow_odd_cycleGraph_four {k : ℕ} (hk : Odd k) :
    ((cycleGraph 4).adjMatrix ℝ ^ k).trace = 0 := by
  have hbip : (cycleGraph 4).IsBipartite := eoddGirth_eq_top.mp eoddGirth_cycleGraph_four
  exact trace_adjMatrix_pow_eq_zero_of_odd_of_isBipartite hbip hk

end Witnesses

end SimpleGraph
