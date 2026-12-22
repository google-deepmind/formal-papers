module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Edge Expanders, Partial Matchings, and Anti-Diagonal Routing Decompositions

This module develops the standard Lean axioms combinatorial foundations for edge-expander routing on
canonical
finite `SimpleGraph V` carriers:

1. **Edge expansion (`SimpleGraph.IsEdgeExpander`)**: defines $\beta$-edge-expansion via
   `SimpleGraph.edgeBoundaryFinset` ($|\partial_G S| \ge \beta |S|$ for all $S \subseteq V$ with
   $0 < |S|$ and $2 |S| \le |V|$), proves equivalence with the real half-volume condition
   $|S| \le |V| / 2$, monotonicity in $\beta$, graph-isomorphism invariance, the singleton boundary
   formula $|\partial_G \{v\}| = d_G(v)$, connectivity of $\beta$-edge-expanders with $\beta > 0$,
   degree and cardinality upper bounds $\beta \le \Delta(G) < |V|$ (and $\beta \le d$ for
   $d$-regular graphs), edge-set nonemptiness, and sharp base-case and counterexample witnesses on
   complete graphs, edgeless graphs, and $1$-regular graphs of order $|V| \ge 3$.
2. **Partial matchings and anti-diagonal decomposition**: defines `SimpleGraph.IsPartialMatching`
   for sets of ordered pairs $M \subseteq V \times V$ in which each vertex participates as an
   endpoint at most once, proves equivalence with pairwise endpoint disjointness of non-loop pairs,
   subset closure, empty and singleton constructors, the cardinality bound $2 |M| \le |V|$, and the
   $2n$-slice anti-diagonal partition `SimpleGraph.finAntiDiagMatching` (pairwise disjointness,
   exact off-diagonal `biUnion` partition identity, and `ℕ` / nonnegative `ℝ` sum-covering bounds).
3. **Endpoint participation and the Broder--Frieze--Upfal congestion profile**: defines
   `SimpleGraph.vertexPairParticipation` with its double-counting identity
   $\sum_{v \in V} \mathrm{part}(a, b, v) = 2 |\iota|$ and upper bounds $2 |\iota| \le |V| s$,
   establishes elementary natural-logarithm bounds (`SimpleGraph.half_le_log_two`,
   `SimpleGraph.one_lt_log_of_three_le`, `SimpleGraph.natCeil_log_two`), and defines both
   `SimpleGraph.bfuEdgeCongestionBound` (`s : ℕ`) and `SimpleGraph.bfuRealCongestionBound`
   (`s : ℝ`) together with strict positivity, $s + 1/2$ and $s$ lower bounds, `s`-monotonicity, and
   the all-pairs $4 n \ln n$ upper bound for $n \ge 3$.

## Main declarations

- **Edge expansion**: `SimpleGraph.IsEdgeExpander`, `SimpleGraph.isEdgeExpander_def`,
  `SimpleGraph.isEdgeExpander_iff`, `SimpleGraph.isEdgeExpander_iff_real_div`,
  `SimpleGraph.IsEdgeExpander.mono`, `SimpleGraph.Iso.card_edgeBoundaryFinset_map`,
  `SimpleGraph.Iso.isEdgeExpander`, `SimpleGraph.Iso.isEdgeExpander_iff`,
  `SimpleGraph.card_edgeBoundaryFinset_singleton`, `SimpleGraph.IsEdgeExpander.connected`,
  `SimpleGraph.IsEdgeExpander.le_maxDegree`, `SimpleGraph.IsEdgeExpander.lt_card`,
  `SimpleGraph.IsEdgeExpander.le_of_isRegularOfDegree`,
  `SimpleGraph.IsEdgeExpander.card_edgeFinset_pos`, `SimpleGraph.isEdgeExpander_top`,
  `SimpleGraph.isEdgeExpander_top_one`, `SimpleGraph.not_isEdgeExpander_bot`,
  `SimpleGraph.not_isEdgeExpander_of_isRegularOfDegree_one`.
- **Partial matchings and anti-diagonal slices**: `SimpleGraph.IsPartialMatching`,
  `SimpleGraph.isPartialMatching_def`, `SimpleGraph.isPartialMatching_iff`,
  `SimpleGraph.isPartialMatching_iff_pairwise_disjoint`, `SimpleGraph.IsPartialMatching.subset`,
  `SimpleGraph.isPartialMatching_empty`, `SimpleGraph.isPartialMatching_singleton`,
  `SimpleGraph.IsPartialMatching.two_mul_card_le`, `SimpleGraph.finAntiDiagMatching`,
  `SimpleGraph.finAntiDiagMatching_def`, `SimpleGraph.mem_finAntiDiagMatching`,
  `SimpleGraph.isPartialMatching_finAntiDiagMatching`,
  `SimpleGraph.mem_finAntiDiagMatching_of_ne`, `SimpleGraph.disjoint_finAntiDiagMatching`,
  `SimpleGraph.biUnion_finAntiDiagMatching_eq_offDiag`,
  `SimpleGraph.sum_offDiag_finAntiDiagMatching_nat_le`,
  `SimpleGraph.sum_offDiag_finAntiDiagMatching_real_le`.
- **Endpoint participation and BFU profile**: `SimpleGraph.vertexPairParticipation`,
  `SimpleGraph.vertexPairParticipation_def`, `SimpleGraph.sum_vertexPairParticipation`,
  `SimpleGraph.two_mul_card_le_card_mul_of_vertexPairParticipation_le`,
  `SimpleGraph.two_mul_card_le_card_mul_of_vertexPairParticipation_le_real`,
  `SimpleGraph.bfuEdgeCongestionBound`, `SimpleGraph.bfuEdgeCongestionBound_def`,
  `SimpleGraph.bfuRealCongestionBound`, `SimpleGraph.bfuRealCongestionBound_def`,
  `SimpleGraph.bfuRealCongestionBound_natCast`, `SimpleGraph.bfuRealCongestionBound_eq_add_zero`,
  `SimpleGraph.bfuRealCongestionBound_mono_right`, `SimpleGraph.half_le_log_two`,
  `SimpleGraph.one_lt_log_of_three_le`, `SimpleGraph.natCeil_log_two`,
  `SimpleGraph.bfuEdgeCongestionBound_ge_add_half`, `SimpleGraph.bfuEdgeCongestionBound_pos`,
  `SimpleGraph.bfuEdgeCongestionBound_ge_s`, `SimpleGraph.bfuRealCongestionBound_ge_add_half`,
  `SimpleGraph.bfuRealCongestionBound_ge_s`, `SimpleGraph.bfuRealCongestionBound_pos`,
  `SimpleGraph.bfuEdgeCongestionBound_allPairs_le`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Edge Expansion via Finite Edge Boundaries -/

section EdgeExpansion

/-- A finite simple graph `G` on vertex set `V` is a *`β`-edge-expander* if every nonempty vertex
subset `S` of size `2 * #S ≤ Fintype.card V` has at least `β * #S` edges in its edge boundary
`G.edgeBoundaryFinset S`. -/
def IsEdgeExpander {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) : Prop :=
  ∀ S : Finset V, 0 < #S → 2 * #S ≤ Fintype.card V →
    β * (#S : ℝ) ≤ (#(G.edgeBoundaryFinset S) : ℝ)

/-- Definitional expansion of `SimpleGraph.IsEdgeExpander`. -/
theorem isEdgeExpander_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) :
    G.IsEdgeExpander β =
      ∀ S : Finset V, 0 < #S → 2 * #S ≤ Fintype.card V →
        β * (#S : ℝ) ≤ (#(G.edgeBoundaryFinset S) : ℝ) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsEdgeExpander`. -/
@[simp, grind =]
theorem isEdgeExpander_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {β : ℝ} :
    G.IsEdgeExpander β ↔
      ∀ S : Finset V, 0 < #S → 2 * #S ≤ Fintype.card V →
        β * (#S : ℝ) ≤ (#(G.edgeBoundaryFinset S) : ℝ) :=
  Iff.rfl

/-- Equivalent formulation of `SimpleGraph.IsEdgeExpander` expressing the balanced-set condition as
`(#S : ℝ) ≤ (Fintype.card V : ℝ) / 2`. -/
theorem isEdgeExpander_iff_real_div {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {β : ℝ} :
    G.IsEdgeExpander β ↔
      ∀ S : Finset V, 0 < #S → (#S : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        β * (#S : ℝ) ≤ (#(G.edgeBoundaryFinset S) : ℝ) := by
  rw [isEdgeExpander_iff]
  refine forall_congr' fun S ↦ imp_congr Iff.rfl (imp_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ Iff.rfl)
  · have h2 : 2 * (#S : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h
    linarith
  · exact_mod_cast (by linarith : 2 * (#S : ℝ) ≤ (Fintype.card V : ℝ))

/-- Edge expansion is antitone in the expansion parameter: if `β₁ ≤ β₂` and `G` is a
`β₂`-edge-expander, then `G` is a `β₁`-edge-expander. -/
theorem IsEdgeExpander.mono {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (h : G.IsEdgeExpander β₂) :
    G.IsEdgeExpander β₁ :=
  fun S hS1 hS2 ↦ (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg #S)).trans (h S hS1 hS2)

/-- Graph isomorphisms preserve the cardinality of `SimpleGraph.edgeBoundaryFinset` on mapped
vertex subsets. -/
theorem Iso.card_edgeBoundaryFinset_map {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (φ : G ≃g G') (S : Finset V) :
    #(G'.edgeBoundaryFinset (S.map φ.toEquiv.toEmbedding)) = #(G.edgeBoundaryFinset S) := by
  have hmem : ∀ x : V, φ x ∈ S.map φ.toEquiv.toEmbedding ↔ x ∈ S := fun x ↦
    @Finset.mem_map' _ _ φ.toEquiv.toEmbedding x S
  symm
  refine Finset.card_bij (fun e _ ↦ e.map φ) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective φ.injective h) ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, hcross⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      rw [Sym2.map_mk, sym2_mem_edgeBoundaryFinset_iff]
      refine ⟨φ.map_adj_iff.mpr huv, ?_⟩
      simpa only [hmem] using hcross
  · intro e' he'
    induction e' using Sym2.inductionOn with
    | _ u' v' =>
      obtain ⟨huv', hcross'⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he'
      refine ⟨s(φ.symm u', φ.symm v'), ?_, by simp⟩
      rw [sym2_mem_edgeBoundaryFinset_iff]
      refine ⟨φ.symm.map_adj_iff.mpr huv', ?_⟩
      have hu' : (u' ∈ S.map φ.toEquiv.toEmbedding) ↔ φ.symm u' ∈ S := by
        conv_lhs => rw [← φ.apply_symm_apply u']
        exact hmem (φ.symm u')
      have hv' : (v' ∈ S.map φ.toEquiv.toEmbedding) ↔ φ.symm v' ∈ S := by
        conv_lhs => rw [← φ.apply_symm_apply v']
        exact hmem (φ.symm v')
      simpa only [hu', hv'] using hcross'

/-- Transport of `SimpleGraph.IsEdgeExpander` along a graph isomorphism. -/
theorem Iso.isEdgeExpander {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (φ : G ≃g G') {β : ℝ}
    (h : G.IsEdgeExpander β) : G'.IsEdgeExpander β := by
  intro S hS1 hS2
  let S' := S.map φ.symm.toEquiv.toEmbedding
  have hcard : #S' = #S := Finset.card_map _
  have hV : Fintype.card W = Fintype.card V := Fintype.card_congr φ.symm.toEquiv
  have hcut : #(G.edgeBoundaryFinset S') = #(G'.edgeBoundaryFinset S) :=
    φ.symm.card_edgeBoundaryFinset_map S
  rw [← hcard, ← hcut]
  exact h S' (hcard ▸ hS1) (by omega)

/-- Graph isomorphisms preserve and reflect `β`-edge-expansion. -/
theorem Iso.isEdgeExpander_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] (φ : G ≃g G') {β : ℝ} :
    G.IsEdgeExpander β ↔ G'.IsEdgeExpander β :=
  ⟨φ.isEdgeExpander, φ.symm.isEdgeExpander⟩

/-- The edge boundary of a singleton `{v}` has cardinality equal to the degree `G.degree v`. -/
theorem card_edgeBoundaryFinset_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.edgeBoundaryFinset {v}) = G.degree v := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton,
    Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree]

/-- Every finite `β`-edge-expander with `0 < β` on a nonempty vertex set is connected. -/
theorem IsEdgeExpander.connected {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) :
    G.Connected := by
  have hno_cut : ∀ T : Finset V, 0 < #T → 2 * #T ≤ Fintype.card V →
      (∀ a ∈ T, ∀ b ∉ T, ¬ G.Adj a b) → False := fun T hT1 hT2 hno ↦ by
    have hcut := (isEdgeExpander_iff.mp hexp) T hT1 hT2
    have hempty : G.edgeBoundaryFinset T = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨hab, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
        · exact hno a ha b hb hab
        · exact hno b hb a ha hab.symm
    rw [hempty, card_empty, Nat.cast_zero] at hcut
    have hTpos : (0 : ℝ) < (#T : ℝ) := by exact_mod_cast hT1
    nlinarith
  refine Connected.mk fun u v ↦ ?_
  by_contra hnr
  classical
  let S : Finset V := univ.filter fun w ↦ G.Reachable u w
  have hS_pos : 0 < #S := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, Reachable.refl u⟩⟩
  have hSc_pos : 0 < #Sᶜ := card_pos.mpr ⟨v, mem_compl.mpr fun hv ↦ hnr (mem_filter.mp hv).2⟩
  have hsum : #S + #Sᶜ = Fintype.card V := card_add_card_compl S
  by_cases hle : 2 * #S ≤ Fintype.card V
  · exact hno_cut S hS_pos hle fun a ha b hb hadj ↦
      hb (mem_filter.mpr ⟨mem_univ b, (mem_filter.mp ha).2.trans hadj.reachable⟩)
  · exact hno_cut Sᶜ hSc_pos (by omega) fun a ha b hb hadj ↦ by
      rw [mem_compl] at ha hb
      push Not at hb
      exact ha (mem_filter.mpr ⟨mem_univ a, (mem_filter.mp hb).2.trans hadj.symm.reachable⟩)

/-- In any finite `β`-edge-expander on at least `2` vertices, `β ≤ G.maxDegree`. -/
theorem IsEdgeExpander.le_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hn : 2 ≤ Fintype.card V) : β ≤ (G.maxDegree : ℝ) := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hcut := (isEdgeExpander_iff.mp hexp) {v} (by simp) (by simpa using hn)
  rw [card_singleton, Nat.cast_one, mul_one, card_edgeBoundaryFinset_singleton] at hcut
  exact hcut.trans (by exact_mod_cast G.degree_le_maxDegree v)

/-- In any finite `β`-edge-expander on at least `2` vertices, `β < Fintype.card V`. -/
theorem IsEdgeExpander.lt_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hn : 2 ≤ Fintype.card V) : β < (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hlt : G.maxDegree < Fintype.card V := hv ▸ G.degree_lt_card_verts v
  exact (hexp.le_maxDegree hn).trans_lt (by exact_mod_cast hlt)

/-- In any finite `d`-regular `β`-edge-expander on at least `2` vertices, `β ≤ d`. -/
theorem IsEdgeExpander.le_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hreg : G.IsRegularOfDegree d) (hn : 2 ≤ Fintype.card V) : β ≤ (d : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  simpa [hreg.maxDegree_eq] using hexp.le_maxDegree hn

/-- Every finite `β`-edge-expander with `0 < β` on at least `2` vertices has at least one edge. -/
theorem IsEdgeExpander.card_edgeFinset_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β)
    (hn : 2 ≤ Fintype.card V) : 0 < #G.edgeFinset := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hcut := (isEdgeExpander_iff.mp hexp) {v} (by simp) (by simpa using hn)
  rw [card_singleton, Nat.cast_one, mul_one] at hcut
  have hbd_pos : 0 < #(G.edgeBoundaryFinset {v}) := by exact_mod_cast hβ.trans_le hcut
  exact hbd_pos.trans_le (card_le_card (filter_subset _ _))

private lemma card_edgeBoundaryFinset_top {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    #((⊤ : SimpleGraph V).edgeBoundaryFinset S) = #S * (Fintype.card V - #S) := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  have hterm : ∀ v ∈ S,
      #((⊤ : SimpleGraph V).neighborFinset v \ S) = Fintype.card V - #S := fun v hv ↦ by
    have hEq : (⊤ : SimpleGraph V).neighborFinset v \ S = Sᶜ := by
      ext w
      simp only [Finset.mem_sdiff, mem_neighborFinset, top_adj, Finset.mem_compl]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun hvw ↦ hw (hvw ▸ hv), hw⟩⟩
    rw [hEq, Finset.card_compl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Base-case witness: on at least `2` vertices, the complete graph `⊤` is a
`((Fintype.card V : ℝ) / 2)`-edge-expander. -/
theorem isEdgeExpander_top {V : Type*} [Fintype V] [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsEdgeExpander ((Fintype.card V : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hn)
  intro S hS1 hS2
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS1
  have hSle : #S ≤ Fintype.card V := Finset.card_le_univ S
  have hratio : (#S : ℝ) / (Fintype.card V : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h2 : 2 * (#S : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hS2
    linarith
  have hcompl : (1 : ℝ) / 2 ≤ 1 - (#S : ℝ) / (Fintype.card V : ℝ) := by linarith
  rw [card_edgeBoundaryFinset_top, Nat.cast_mul, Nat.cast_sub hSle]
  calc
    (Fintype.card V : ℝ) / 2 * (#S : ℝ)
      = (Fintype.card V : ℝ) * (#S : ℝ) * (1 / 2) := by ring
    _ ≤ (Fintype.card V : ℝ) * (#S : ℝ) * (1 - (#S : ℝ) / (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left hcompl (mul_pos hn_pos hS_pos).le
    _ = (#S : ℝ) * ((Fintype.card V : ℝ) - (#S : ℝ)) := by
        field_simp [ne_of_gt hn_pos]

/-- Base-case witness: on at least `2` vertices, the complete graph `⊤` is a `1`-edge-expander. -/
theorem isEdgeExpander_top_one {V : Type*} [Fintype V] [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsEdgeExpander 1 := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  exact (isEdgeExpander_top hn).mono (by linarith)

/-- Sharpness witness: on at least `2` vertices, the edgeless graph `⊥` is not a `β`-edge-expander
for any `0 < β`. -/
theorem not_isEdgeExpander_bot {V : Type*} [Fintype V] [DecidableEq V] {β : ℝ}
    (hn : 2 ≤ Fintype.card V) (hβ : 0 < β) :
    ¬ (⊥ : SimpleGraph V).IsEdgeExpander β := fun hexp ↦ by
  have hpos := hexp.card_edgeFinset_pos hβ hn
  simp at hpos

/-- Sharpness witness for degree `1`: on at least `3` vertices, no `1`-regular graph is a
`β`-edge-expander for any `0 < β` (whereas on `2` vertices `K_2` is `1`-regular and a
`1`-edge-expander). -/
theorem not_isEdgeExpander_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hn : 3 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree 1) (hβ : 0 < β) :
    ¬ G.IsEdgeExpander β := fun hexp ↦ by
  have hhand : Fintype.card V = 2 * #G.edgeFinset := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : V, G.degree v = Fintype.card V := by
      simp_rw [show ∀ v : V, G.degree v = 1 from hreg, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one]
    omega
  have hn4 : 4 ≤ Fintype.card V := by omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hu_card : #(G.neighborFinset u) = 1 := by
    rw [G.card_neighborFinset_eq_degree, hreg u]
  obtain ⟨v, hvu_eq⟩ := Finset.card_eq_one.mp hu_card
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (hvu_eq ▸ Finset.mem_singleton_self v)
  have hne : u ≠ v := G.ne_of_adj huv
  have hv_eq : G.neighborFinset v = {u} := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v u).mpr huv.symm)) ?_).symm
    rw [G.card_neighborFinset_eq_degree, hreg v, Finset.card_singleton]
  have hS_card : #({u, v} : Finset V) = 2 := Finset.card_pair hne
  have hbd_zero : #(G.edgeBoundaryFinset {u, v}) = 0 := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_pair hne,
      hvu_eq, hv_eq]
    simp
  have hcut := (isEdgeExpander_iff.mp hexp) {u, v} (by omega) (by omega)
  rw [hS_card, hbd_zero, Nat.cast_ofNat, Nat.cast_zero] at hcut
  linarith

end EdgeExpansion

/-! ### 2. Partial Matchings and Anti-Diagonal Slice Decomposition -/

section PartialMatchings

private lemma sum_card_filter_eq_card {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α)
    (f : α → β) : ∑ b : β, #(s.filter fun a ↦ f a = b) = #s := by
  calc
    ∑ b : β, #(s.filter fun a ↦ f a = b)
      = ∑ b : β, ∑ a ∈ s, if f a = b then 1 else 0 :=
        Finset.sum_congr rfl fun b _ ↦ Finset.card_filter _ _
    _ = ∑ a ∈ s, ∑ b : β, if f a = b then 1 else 0 := Finset.sum_comm
    _ = #s := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun a _ ↦ by simp

/-- A finite set of ordered vertex pairs `M ⊆ V × V` is a *partial matching* on `V` if every vertex
`v : V` occurs at most once across all first and second coordinates of pairs in `M`. -/
def IsPartialMatching {V : Type*} [DecidableEq V] (M : Finset (V × V)) : Prop :=
  ∀ v : V, #(M.filter fun p ↦ p.1 = v) + #(M.filter fun p ↦ p.2 = v) ≤ 1

/-- Definitional expansion of `SimpleGraph.IsPartialMatching`. -/
theorem isPartialMatching_def {V : Type*} [DecidableEq V] (M : Finset (V × V)) :
    IsPartialMatching M =
      ∀ v : V, #(M.filter fun p ↦ p.1 = v) + #(M.filter fun p ↦ p.2 = v) ≤ 1 :=
  rfl

/-- Logical characterization of `SimpleGraph.IsPartialMatching`. -/
@[simp, grind =]
theorem isPartialMatching_iff {V : Type*} [DecidableEq V] (M : Finset (V × V)) :
    IsPartialMatching M ↔
      ∀ v : V, #(M.filter fun p ↦ p.1 = v) + #(M.filter fun p ↦ p.2 = v) ≤ 1 :=
  Iff.rfl

/-- Pairwise endpoint-disjointness characterization of `SimpleGraph.IsPartialMatching`: every pair
in `M` has distinct endpoints, and any two distinct pairs in `M` share no endpoints. -/
theorem isPartialMatching_iff_pairwise_disjoint {V : Type*} [DecidableEq V]
    (M : Finset (V × V)) :
    IsPartialMatching M ↔
      (∀ p ∈ M, p.1 ≠ p.2) ∧
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rw [isPartialMatching_iff]
  constructor
  · intro hM
    have hdisj12 : ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2 := fun p hp q hq hEq ↦ by
      have h1 : 1 ≤ #(M.filter fun r ↦ r.1 = p.1) := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      have h2 : 1 ≤ #(M.filter fun r ↦ r.2 = p.1) :=
        card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hEq.symm⟩⟩
      have hle := hM p.1
      omega
    refine ⟨fun p hp ↦ hdisj12 p hp p hp, fun p hp q hq hne ↦
      ⟨fun h11 ↦ ?_, hdisj12 p hp q hq, (hdisj12 q hq p hp).symm, fun h22 ↦ ?_⟩⟩
    · have h2 : 2 ≤ #(M.filter fun r ↦ r.1 = p.1) :=
        one_lt_card.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩, q, mem_filter.mpr ⟨hq, h11.symm⟩, hne⟩
      have hle := hM p.1
      omega
    · have h2 : 2 ≤ #(M.filter fun r ↦ r.2 = p.2) :=
        one_lt_card.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩, q, mem_filter.mpr ⟨hq, h22.symm⟩, hne⟩
      have hle := hM p.2
      omega
  · rintro ⟨hdiag, hdisj⟩ v
    have h1 : #(M.filter fun p ↦ p.1 = v) ≤ 1 := card_le_one.mpr fun p hp q hq ↦ by
      rw [mem_filter] at hp hq
      by_contra hne
      exact (hdisj p hp.1 q hq.1 hne).1 (hp.2.trans hq.2.symm)
    have h2 : #(M.filter fun p ↦ p.2 = v) ≤ 1 := card_le_one.mpr fun p hp q hq ↦ by
      rw [mem_filter] at hp hq
      by_contra hne
      exact (hdisj p hp.1 q hq.1 hne).2.2.2 (hp.2.trans hq.2.symm)
    by_cases hne1 : (M.filter fun p ↦ p.1 = v).Nonempty
    · obtain ⟨p, hp⟩ := hne1
      rw [mem_filter] at hp
      have hempty : M.filter (fun q ↦ q.2 = v) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
          rw [mem_filter] at hq
          by_cases hpq : p = q
          · subst hpq
            exact hdiag p hp.1 (hp.2.trans hq.2.symm)
          · exact (hdisj p hp.1 q hq.1 hpq).2.1 (hp.2.trans hq.2.symm)
      rw [hempty, card_empty, add_zero]
      exact h1
    · rw [not_nonempty_iff_eq_empty.mp hne1, card_empty, zero_add]
      exact h2

/-- Subsets of partial matchings are partial matchings. -/
theorem IsPartialMatching.subset {V : Type*} [DecidableEq V] {M₁ M₂ : Finset (V × V)}
    (hM : IsPartialMatching M₂) (hsub : M₁ ⊆ M₂) : IsPartialMatching M₁ := fun v ↦
  (Nat.add_le_add (card_le_card (filter_subset_filter _ hsub))
    (card_le_card (filter_subset_filter _ hsub))).trans (hM v)

/-- The empty finset of ordered pairs is a partial matching. -/
@[simp high]
theorem isPartialMatching_empty {V : Type*} [DecidableEq V] :
    IsPartialMatching (∅ : Finset (V × V)) := fun _ ↦ by simp

/-- A singleton `{((u, v))}` with distinct endpoints `u ≠ v` is a partial matching. -/
theorem isPartialMatching_singleton {V : Type*} [DecidableEq V] {u v : V} (hne : u ≠ v) :
    IsPartialMatching ({(u, v)} : Finset (V × V)) := by
  rw [isPartialMatching_iff_pairwise_disjoint]
  simp [hne]

/-- Every partial matching on a finite vertex set `V` has size at most `Fintype.card V / 2`, i.e.,
`2 * #M ≤ Fintype.card V`. -/
theorem IsPartialMatching.two_mul_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {M : Finset (V × V)} (hM : IsPartialMatching M) :
    2 * #M ≤ Fintype.card V := by
  calc
    2 * #M
      = #M + #M := two_mul #M
    _ = (∑ v : V, #(M.filter fun p ↦ p.1 = v)) + ∑ v : V, #(M.filter fun p ↦ p.2 = v) := by
        rw [sum_card_filter_eq_card M Prod.fst, sum_card_filter_eq_card M Prod.snd]
    _ = ∑ v : V, (#(M.filter fun p ↦ p.1 = v) + #(M.filter fun p ↦ p.2 = v)) :=
        Finset.sum_add_distrib.symm
    _ ≤ Fintype.card V := (Finset.sum_le_sum fun v _ ↦ hM v).trans_eq (by simp)

/-- For an equivalence `eV : V ≃ Fin n`, direction bit `b : Bool`, and modular sum `c : Fin n`,
`finAntiDiagMatching eV b c` collects all ordered pairs `(u, w)` with `eV u + eV w = c` and
`eV u < eV w` (when `b = true`) or `eV w < eV u` (when `b = false`). Together, these `2n` slices
partition all off-diagonal pairs of `V × V` into partial matchings. -/
def finAntiDiagMatching {V : Type*} [Fintype V] {n : ℕ} (eV : V ≃ Fin n) (b : Bool)
    (c : Fin n) : Finset (V × V) :=
  univ.filter fun p : V × V ↦
    eV p.1 + eV p.2 = c ∧ if b then eV p.1 < eV p.2 else eV p.2 < eV p.1

/-- Definitional expansion of `SimpleGraph.finAntiDiagMatching`. -/
theorem finAntiDiagMatching_def {V : Type*} [Fintype V] {n : ℕ} (eV : V ≃ Fin n) (b : Bool)
    (c : Fin n) :
    finAntiDiagMatching eV b c =
      univ.filter fun p : V × V ↦
        eV p.1 + eV p.2 = c ∧ if b then eV p.1 < eV p.2 else eV p.2 < eV p.1 :=
  rfl

/-- Membership characterization for `SimpleGraph.finAntiDiagMatching`. -/
@[simp, grind =]
theorem mem_finAntiDiagMatching {V : Type*} [Fintype V] {n : ℕ} (eV : V ≃ Fin n) (b : Bool)
    (c : Fin n) (p : V × V) :
    p ∈ finAntiDiagMatching eV b c ↔
      eV p.1 + eV p.2 = c ∧ if b then eV p.1 < eV p.2 else eV p.2 < eV p.1 := by
  simp [finAntiDiagMatching_def]

/-- Every anti-diagonal slice `finAntiDiagMatching eV b c` is a partial matching on `V`. -/
theorem isPartialMatching_finAntiDiagMatching {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (eV : V ≃ Fin n) (b : Bool) (c : Fin n) :
    IsPartialMatching (finAntiDiagMatching eV b c) := by
  rw [isPartialMatching_iff_pairwise_disjoint]
  refine ⟨fun p hp hEq ↦ ?_, fun p hp q hq hne ↦ ?_⟩
  · rw [mem_finAntiDiagMatching] at hp
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hEq] at hp <;> exact lt_irrefl _ hp.2
  · rw [mem_finAntiDiagMatching] at hp hq
    refine ⟨fun h11 ↦ hne (Prod.ext h11 (eV.injective (add_left_cancel (by
        rw [hp.1, ← hq.1, h11])))),
      fun h12 ↦ ?_, fun h21 ↦ ?_,
      fun h22 ↦ hne (Prod.ext (eV.injective (add_right_cancel (by
        rw [hp.1, ← hq.1, h22]))) h22)⟩
    · have h21 : eV p.2 = eV q.1 := add_left_cancel (a := eV p.1) (by
        rw [hp.1, ← hq.1, ← h12, add_comm])
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hq <;>
        exact lt_asymm hp.2 (by rw [h12, h21]; exact hq.2)
    · have h12 : eV p.1 = eV q.2 := add_right_cancel (b := eV p.2) (by
        rw [hp.1, ← hq.1, ← h21, add_comm])
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hq <;>
        exact lt_asymm hp.2 (by rw [h12, h21]; exact hq.2)

/-- Every off-diagonal pair `(u, w)` (`u ≠ w`) belongs to its canonical anti-diagonal slice
`finAntiDiagMatching eV (decide (eV u < eV w)) (eV u + eV w)`. -/
theorem mem_finAntiDiagMatching_of_ne {V : Type*} [Fintype V] {n : ℕ} (eV : V ≃ Fin n)
    {u w : V} (hne : u ≠ w) :
    (u, w) ∈ finAntiDiagMatching eV (decide (eV u < eV w)) (eV u + eV w) := by
  rw [mem_finAntiDiagMatching]
  refine ⟨rfl, ?_⟩
  by_cases hlt : eV u < eV w
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (eV.injective h.symm)

/-- Distinct anti-diagonal slices `finAntiDiagMatching eV b₁ c₁` and `finAntiDiagMatching eV b₂ c₂`
are disjoint whenever `(b₁, c₁) ≠ (b₂, c₂)`. -/
theorem disjoint_finAntiDiagMatching {V : Type*} [Fintype V] {n : ℕ} (eV : V ≃ Fin n)
    {b₁ b₂ : Bool} {c₁ c₂ : Fin n} (hne : (b₁, c₁) ≠ (b₂, c₂)) :
    Disjoint (finAntiDiagMatching eV b₁ c₁) (finAntiDiagMatching eV b₂ c₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_finAntiDiagMatching] at hp₁ hp₂
  have hc : c₁ = c₂ := hp₁.1.symm.trans hp₂.1
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂
      exact (lt_asymm hp₁.2 hp₂.2).elim
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂
      exact (lt_asymm hp₁.2 hp₂.2).elim
    · rfl
  exact hne (Prod.ext hb hc)

/-- Exact anti-diagonal partition identity: the `2n` slices `finAntiDiagMatching eV b c` cover
precisely the off-diagonal ordered vertex pairs `{(u, w) ∈ V × V | u ≠ w}`. -/
theorem biUnion_finAntiDiagMatching_eq_offDiag {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (eV : V ≃ Fin n) :
    (univ : Finset (Bool × Fin n)).biUnion (fun bc ↦ finAntiDiagMatching eV bc.1 bc.2) =
      univ.filter (fun p : V × V ↦ p.1 ≠ p.2) := by
  ext ⟨u, w⟩
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨⟨b, c⟩, hmem⟩ rfl
    rw [mem_finAntiDiagMatching] at hmem
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem <;> exact lt_irrefl _ hmem.2
  · intro hne
    exact ⟨(decide (eV u < eV w), eV u + eV w), mem_finAntiDiagMatching_of_ne eV hne⟩

private lemma sum_offDiag_finAntiDiagMatching_le_of_nonneg {V M : Type*} [Fintype V]
    [DecidableEq V] [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {n : ℕ}
    (eV : V ≃ Fin n) (w : (b : Bool) → (c : Fin n) → finAntiDiagMatching eV b c → M)
    (hw : ∀ b c p, 0 ≤ w b c p) :
    (∑ x : V × V, if h : x.1 = x.2 then (0 : M)
      else w (decide (eV x.1 < eV x.2)) (eV x.1 + eV x.2)
        ⟨x, mem_finAntiDiagMatching_of_ne eV h⟩) ≤
      ∑ b : Bool, ∑ c : Fin n, ∑ p : finAntiDiagMatching eV b c, w b c p := by
  have hnonneg_ite : ∀ (b : Bool) (c : Fin n) (p : finAntiDiagMatching eV b c) (x : V × V),
      0 ≤ (if p.val = x then w b c p else 0) := fun b c p x ↦ by
    split_ifs
    · exact hw b c p
    · exact le_rfl
  have hpair_le : ∀ x : V × V, (if h : x.1 = x.2 then (0 : M)
      else w (decide (eV x.1 < eV x.2)) (eV x.1 + eV x.2)
        ⟨x, mem_finAntiDiagMatching_of_ne eV h⟩) ≤
      ∑ b : Bool, ∑ c : Fin n, ∑ p : finAntiDiagMatching eV b c,
        if p.val = x then w b c p else 0 := fun ⟨u, v⟩ ↦ by
    split_ifs with h
    · exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦
        Finset.sum_nonneg fun p _ ↦ hnonneg_ite b c p (u, v)
    · let b₀ := decide (eV u < eV v)
      let c₀ := eV u + eV v
      let p₀ : finAntiDiagMatching eV b₀ c₀ := ⟨(u, v), mem_finAntiDiagMatching_of_ne eV h⟩
      calc
        w b₀ c₀ p₀ = if p₀.val = (u, v) then w b₀ c₀ p₀ else 0 := by simp [p₀]
        _ ≤ ∑ p : finAntiDiagMatching eV b₀ c₀, if p.val = (u, v) then w b₀ c₀ p else 0 :=
            single_le_sum (f := fun p : finAntiDiagMatching eV b₀ c₀ ↦
              if p.val = (u, v) then w b₀ c₀ p else 0)
              (fun p _ ↦ hnonneg_ite b₀ c₀ p (u, v)) (mem_univ p₀)
        _ ≤ ∑ c : Fin n, ∑ p : finAntiDiagMatching eV b₀ c,
              if p.val = (u, v) then w b₀ c p else 0 :=
            single_le_sum (f := fun c : Fin n ↦ ∑ p : finAntiDiagMatching eV b₀ c,
              if p.val = (u, v) then w b₀ c p else 0)
              (fun c _ ↦ Finset.sum_nonneg fun p _ ↦ hnonneg_ite b₀ c p (u, v)) (mem_univ c₀)
        _ ≤ _ :=
            single_le_sum (f := fun b : Bool ↦ ∑ c : Fin n,
              ∑ p : finAntiDiagMatching eV b c, if p.val = (u, v) then w b c p else 0)
              (fun b _ ↦ Finset.sum_nonneg fun c _ ↦
                Finset.sum_nonneg fun p _ ↦ hnonneg_ite b c p (u, v)) (mem_univ b₀)
  refine (Finset.sum_le_sum fun x _ ↦ hpair_le x).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- Covering sum bound in `ℕ` for off-diagonal vertex pairs indexed via `finAntiDiagMatching`. -/
theorem sum_offDiag_finAntiDiagMatching_nat_le {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (eV : V ≃ Fin n) (w : (b : Bool) → (c : Fin n) → finAntiDiagMatching eV b c → ℕ) :
    (∑ x : V × V, if h : x.1 = x.2 then 0
      else w (decide (eV x.1 < eV x.2)) (eV x.1 + eV x.2)
        ⟨x, mem_finAntiDiagMatching_of_ne eV h⟩) ≤
      ∑ b : Bool, ∑ c : Fin n, ∑ p : finAntiDiagMatching eV b c, w b c p :=
  sum_offDiag_finAntiDiagMatching_le_of_nonneg eV w fun _ _ _ ↦ Nat.zero_le _

/-- Covering sum bound in `ℝ` for nonnegative weights on off-diagonal vertex pairs indexed via
`finAntiDiagMatching`. -/
theorem sum_offDiag_finAntiDiagMatching_real_le {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (eV : V ≃ Fin n) (w : (b : Bool) → (c : Fin n) → finAntiDiagMatching eV b c → ℝ)
    (hw : ∀ b c p, 0 ≤ w b c p) :
    (∑ x : V × V, if h : x.1 = x.2 then (0 : ℝ)
      else w (decide (eV x.1 < eV x.2)) (eV x.1 + eV x.2)
        ⟨x, mem_finAntiDiagMatching_of_ne eV h⟩) ≤
      ∑ b : Bool, ∑ c : Fin n, ∑ p : finAntiDiagMatching eV b c, w b c p :=
  sum_offDiag_finAntiDiagMatching_le_of_nonneg eV w hw

/-! ### 3. Endpoint Participation and Broder--Frieze--Upfal Congestion Profile -/

/-- The number of endpoint participations of vertex `v : V` across an indexed family of ordered
pairs `(a i, b i)` (`i : ι`), summing first-coordinate and second-coordinate occurrences. -/
def vertexPairParticipation {V ι : Type*} [Fintype ι] [DecidableEq V]
    (a b : ι → V) (v : V) : ℕ :=
  #(univ.filter fun i : ι ↦ a i = v) + #(univ.filter fun i : ι ↦ b i = v)

/-- Definitional expansion of `SimpleGraph.vertexPairParticipation`. -/
theorem vertexPairParticipation_def {V ι : Type*} [Fintype ι] [DecidableEq V]
    (a b : ι → V) (v : V) :
    vertexPairParticipation a b v =
      #(univ.filter fun i : ι ↦ a i = v) + #(univ.filter fun i : ι ↦ b i = v) :=
  rfl

/-- Double-counting identity: summing `vertexPairParticipation a b v` over all `v : V` equals twice
the number of indexed pairs `2 * Fintype.card ι`. -/
theorem sum_vertexPairParticipation {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (a b : ι → V) :
    ∑ v : V, vertexPairParticipation a b v = 2 * Fintype.card ι := by
  simp only [vertexPairParticipation_def]
  rw [Finset.sum_add_distrib, sum_card_filter_eq_card univ a, sum_card_filter_eq_card univ b,
    Finset.card_univ, two_mul]

/-- If every vertex `v : V` has `vertexPairParticipation a b v ≤ s` (`s : ℕ`), then
`2 * Fintype.card ι ≤ Fintype.card V * s`. -/
theorem two_mul_card_le_card_mul_of_vertexPairParticipation_le {V ι : Type*} [Fintype V]
    [Fintype ι] [DecidableEq V] {a b : ι → V} {s : ℕ}
    (hs : ∀ v : V, vertexPairParticipation a b v ≤ s) :
    2 * Fintype.card ι ≤ Fintype.card V * s := by
  calc
    2 * Fintype.card ι = ∑ v : V, vertexPairParticipation a b v :=
      (sum_vertexPairParticipation a b).symm
    _ ≤ ∑ _v : V, s := Finset.sum_le_sum fun v _ ↦ hs v
    _ = Fintype.card V * s := by simp

/-- Real-parameter participation bound: if every vertex `v : V` satisfies
`(vertexPairParticipation a b v : ℝ) ≤ s` (`s : ℝ`), then
`2 * (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) * s`. -/
theorem two_mul_card_le_card_mul_of_vertexPairParticipation_le_real {V ι : Type*} [Fintype V]
    [Fintype ι] [DecidableEq V] {a b : ι → V} {s : ℝ}
    (hs : ∀ v : V, (vertexPairParticipation a b v : ℝ) ≤ s) :
    2 * (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) * s := by
  have hsum : (∑ v : V, (vertexPairParticipation a b v : ℝ)) = 2 * (Fintype.card ι : ℝ) := by
    exact_mod_cast sum_vertexPairParticipation a b
  calc
    2 * (Fintype.card ι : ℝ) = ∑ v : V, (vertexPairParticipation a b v : ℝ) := hsum.symm
    _ ≤ ∑ _v : V, s := Finset.sum_le_sum fun v _ ↦ hs v
    _ = (Fintype.card V : ℝ) * s := by simp

/-- The piecewise Broder--Frieze--Upfal edge-congestion profile (without leading constant) for
routing `K ≤ α n / ln n` pairs with natural-number maximum vertex participation `s : ℕ` on an
`n`-vertex regular expander. -/
noncomputable def bfuEdgeCongestionBound (n : ℕ) (α : ℝ) (s : ℕ) : ℝ :=
  if α < 1 / 2 then
    (s : ℝ) + (⌈Real.log (Real.log (n : ℝ)) /
      Real.log (1 / min α (1 / Real.log (Real.log (n : ℝ))))⌉₊ : ℝ)
  else
    (s : ℝ) + α + Real.log (Real.log (n : ℝ))

/-- Definitional expansion of `SimpleGraph.bfuEdgeCongestionBound`. -/
theorem bfuEdgeCongestionBound_def (n : ℕ) (α : ℝ) (s : ℕ) :
    bfuEdgeCongestionBound n α s =
      if α < 1 / 2 then
        (s : ℝ) + (⌈Real.log (Real.log (n : ℝ)) /
          Real.log (1 / min α (1 / Real.log (Real.log (n : ℝ))))⌉₊ : ℝ)
      else
        (s : ℝ) + α + Real.log (Real.log (n : ℝ)) :=
  rfl

/-- Real-participation Broder--Frieze--Upfal edge-congestion profile `B(n, α, s)` accepting an
arbitrary real participation parameter `s : ℝ`. -/
noncomputable def bfuRealCongestionBound (n : ℕ) (α s : ℝ) : ℝ :=
  if α < 1 / 2 then
    s + (⌈Real.log (Real.log (n : ℝ)) /
      Real.log (1 / min α (1 / Real.log (Real.log (n : ℝ))))⌉₊ : ℝ)
  else
    s + α + Real.log (Real.log (n : ℝ))

/-- Definitional expansion of `SimpleGraph.bfuRealCongestionBound`. -/
theorem bfuRealCongestionBound_def (n : ℕ) (α s : ℝ) :
    bfuRealCongestionBound n α s =
      if α < 1 / 2 then
        s + (⌈Real.log (Real.log (n : ℝ)) /
          Real.log (1 / min α (1 / Real.log (Real.log (n : ℝ))))⌉₊ : ℝ)
      else
        s + α + Real.log (Real.log (n : ℝ)) :=
  rfl

/-- Evaluating `bfuRealCongestionBound` at `(s : ℝ)` for `s : ℕ` coincides with
`bfuEdgeCongestionBound`. -/
@[simp]
theorem bfuRealCongestionBound_natCast (n : ℕ) (α : ℝ) (s : ℕ) :
    bfuRealCongestionBound n α (s : ℝ) = bfuEdgeCongestionBound n α s :=
  rfl

/-- Additive shift decomposition
`bfuRealCongestionBound n α s = s + bfuEdgeCongestionBound n α 0`. -/
theorem bfuRealCongestionBound_eq_add_zero (n : ℕ) (α s : ℝ) :
    bfuRealCongestionBound n α s = s + bfuEdgeCongestionBound n α 0 := by
  simp only [bfuRealCongestionBound_def, bfuEdgeCongestionBound_def, Nat.cast_zero, zero_add]
  split_ifs <;> ring

/-- Monotonicity of `bfuRealCongestionBound` in the participation parameter `s`. -/
theorem bfuRealCongestionBound_mono_right (n : ℕ) (α : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    bfuRealCongestionBound n α s₁ ≤ bfuRealCongestionBound n α s₂ := by
  rw [bfuRealCongestionBound_eq_add_zero n α s₁, bfuRealCongestionBound_eq_add_zero n α s₂]
  linarith

/-- Elementary lower bound `1 / 2 ≤ log 2` on the natural logarithm of `2`. -/
theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- For every natural number `n ≥ 3`, `1 < log n`. -/
theorem one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) :=
  lt_of_lt_of_le
    ((Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr (by linarith [Real.exp_one_lt_d9]))
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-- The natural ceiling of `log 2` equals `1`. -/
theorem natCeil_log_two : ⌈Real.log 2⌉₊ = 1 := by
  have hlt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have hle : ⌈Real.log 2⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hlt.le)
  have hge : 1 ≤ ⌈Real.log 2⌉₊ := Nat.ceil_pos.mpr (by linarith [half_le_log_two])
  omega

/-- For `n ≥ 3` and `0 < α`, `bfuRealCongestionBound n α s` is at least `s + 1 / 2`. -/
theorem bfuRealCongestionBound_ge_add_half {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    s + 1 / 2 ≤ bfuRealCongestionBound n α s := by
  have hL : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (one_lt_log_of_three_le hn)
  rw [bfuRealCongestionBound_def]
  split_ifs with hlt
  · have hm_pos : 0 < min α (1 / Real.log (Real.log (n : ℝ))) := lt_min hα (one_div_pos.mpr hL)
    have hm_lt_one : min α (1 / Real.log (Real.log (n : ℝ))) < 1 :=
      (min_le_left _ _).trans_lt (hlt.trans (by norm_num))
    have hone_lt : 1 < 1 / min α (1 / Real.log (Real.log (n : ℝ))) :=
      (one_lt_div hm_pos).mpr hm_lt_one
    have hceil_pos : 1 ≤ ⌈Real.log (Real.log (n : ℝ)) /
        Real.log (1 / min α (1 / Real.log (Real.log (n : ℝ))))⌉₊ :=
      Nat.ceil_pos.mpr (div_pos hL (Real.log_pos hone_lt))
    have hceil_real : (1 : ℝ) ≤ (⌈Real.log (Real.log (n : ℝ)) /
        Real.log (1 / min α (1 / Real.log (Real.log (n : ℝ))))⌉₊ : ℝ) := by
      exact_mod_cast hceil_pos
    linarith
  · linarith

/-- For `n ≥ 3` and `0 < α`, `bfuEdgeCongestionBound n α s` is at least `(s : ℝ) + 1 / 2`. -/
theorem bfuEdgeCongestionBound_ge_add_half {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) (s : ℕ) :
    (s : ℝ) + 1 / 2 ≤ bfuEdgeCongestionBound n α s :=
  bfuRealCongestionBound_ge_add_half hn hα (s : ℝ)

/-- For `n ≥ 3` and `0 < α`, `bfuEdgeCongestionBound n α s` is strictly positive for every `s : ℕ`
(including `s = 0`). -/
theorem bfuEdgeCongestionBound_pos {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) (s : ℕ) :
    0 < bfuEdgeCongestionBound n α s := by
  linarith [bfuEdgeCongestionBound_ge_add_half hn hα s, Nat.cast_nonneg (α := ℝ) s]

/-- For `n ≥ 3` and `0 < α`, `bfuEdgeCongestionBound n α s` is at least the participation bound
`s`. -/
theorem bfuEdgeCongestionBound_ge_s {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) (s : ℕ) :
    (s : ℝ) ≤ bfuEdgeCongestionBound n α s := by
  linarith [bfuEdgeCongestionBound_ge_add_half hn hα s]

/-- For `n ≥ 3` and `0 < α`, `bfuRealCongestionBound n α s` is at least `s`. -/
theorem bfuRealCongestionBound_ge_s {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    s ≤ bfuRealCongestionBound n α s := by
  linarith [bfuRealCongestionBound_ge_add_half hn hα s]

/-- For `n ≥ 3`, `0 < α`, and `0 ≤ s`, `bfuRealCongestionBound n α s` is strictly positive. -/
theorem bfuRealCongestionBound_pos {n : ℕ} (hn : 3 ≤ n) {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    0 < bfuRealCongestionBound n α s := by
  linarith [bfuRealCongestionBound_ge_add_half hn hα s]

/-- All-pairs regime bound for `bfuEdgeCongestionBound`: for `n ≥ 3`, evaluating at
`α = n * log n` and `s = 2 * n` is bounded above by `4 * n * log n`. -/
theorem bfuEdgeCongestionBound_allPairs_le {n : ℕ} (hn : 3 ≤ n) :
    bfuEdgeCongestionBound n ((n : ℝ) * Real.log (n : ℝ)) (2 * n) ≤
      4 * (n : ℝ) * Real.log (n : ℝ) := by
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnot_lt : ¬ ((n : ℝ) * Real.log (n : ℝ) < 1 / 2) := by nlinarith
  rw [bfuEdgeCongestionBound_def, ite_eq_right_iff.mpr fun h ↦ (hnot_lt h).elim,
    Nat.cast_mul, Nat.cast_ofNat]
  have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  nlinarith

end PartialMatchings

end SimpleGraph
