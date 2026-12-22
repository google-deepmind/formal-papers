module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import PaperLib.Combinatorics.SpectralGraph.TricklingDown

import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.Cheeger

/-!
# Restricted Cheeger Constants, Cut-Edge Bridges, and Connected Subgraphs

Foundational structural inequalities on finite simple graphs `SimpleGraph V` built on the
canonical carriers `SimpleGraph.edgeIsoperimetric`, `SimpleGraph.cutEdgeCount`,
`SimpleGraph.edgeCutCount`, `SimpleGraph.vertexBoundaryFinset`, and `SimpleGraph.extBoundarySet`:

1. **Cut-edge bridges (`SimpleGraph.cutEdgeCount_*`, `SimpleGraph.sum_degree_*`)**: compatibility
   identities linking `SimpleGraph.cutEdgeCount` to `SimpleGraph.edgeCutCount` and
   `SimpleGraph.toDigraph.outCutArcCount`, monotonicity in the right argument, degree-sum and
   maximum-degree upper bounds, and the induced degree-sum identity
   `∑ v ∈ R, G.degree v = 2 * #(G.induce (R : Set V)).edgeFinset + G.cutEdgeCount R Rᶜ`.
2. **Restricted and unrestricted Cheeger constants (`SimpleGraph.restrictedEdgeIsoperimetric`)**:
   the size-restricted edge-isoperimetric constant $h_k(G)$ (for $k \ge 1$; totalized to $0$ via
   `Real.sInf_empty` whenever no nonempty subset satisfies $|S| \le \min(k, |V| / 2)$, in
   particular for $k < 1$ or $|V| \le 1$), unconditional comparison
   `G.edgeIsoperimetric ≤ G.restrictedEdgeIsoperimetric k` (`1 ≤ k`), equality for $|V| / 2 \le k$,
   nonnegativity, connectedness and cardinality lower bounds from positive Cheeger constant, vertex
   degree upper bounds, cut-ratio bounds, and induced-subgraph maximum-degree bounds.
3. **Vertex-boundary bridges and connected subsets (`SimpleGraph.vertexBoundaryFinset_*`,
   `SimpleGraph.exists_connected_subset_card_eq`)**: identification with
   `SimpleGraph.extBoundarySet`, cut-edge reduction to `SimpleGraph.vertexBoundaryFinset`,
   induced-subgraph inclusion, singleton degree identity, connected subset existence of every
   cardinality `1 ≤ ℓ ≤ Fintype.card V`, spanning-tree edge lower bounds, and edge-bridged
   connected unions.
4. **Concrete separation witnesses**: exact evaluation
   `(⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric = 2` and
   `(⊥ : SimpleGraph (Fin 3)).edgeIsoperimetric = 0`.

## Main declarations

- `SimpleGraph.cutEdgeCount_compl_eq_edgeCutCount`,
  `SimpleGraph.cutEdgeCount_compl_eq_outCutArcCount_toDigraph`,
  `SimpleGraph.cutEdgeCount_mono_right`, `SimpleGraph.cutEdgeCount_le_sum_degree`,
  `SimpleGraph.cutEdgeCount_le_card_mul_maxDegree_left`,
  `SimpleGraph.cutEdgeCount_le_card_mul_maxDegree_right`,
  `SimpleGraph.sum_degree_eq_two_mul_induce_add_cutEdgeCount_compl`.
- `SimpleGraph.edgeIsoperimetric_nonneg`, `SimpleGraph.restrictedEdgeIsoperimetric`,
  `SimpleGraph.restrictedEdgeIsoperimetric_def`, `SimpleGraph.restrictedEdgeIsoperimetric_le_div`,
  `SimpleGraph.restrictedEdgeIsoperimetric_nonneg`,
  `SimpleGraph.edgeIsoperimetric_le_restrictedEdgeIsoperimetric`,
  `SimpleGraph.restrictedEdgeIsoperimetric_eq_edgeIsoperimetric_of_le`,
  `SimpleGraph.two_le_card_of_edgeIsoperimetric_pos`,
  `SimpleGraph.connected_of_edgeIsoperimetric_pos`, `SimpleGraph.edgeIsoperimetric_le_degree`,
  `SimpleGraph.edgeIsoperimetric_mul_card_le_cutEdgeCount_compl`,
  `SimpleGraph.edgeIsoperimetric_induce_le_maxDegree`.
- `SimpleGraph.coe_vertexBoundaryFinset`,
  `SimpleGraph.cutEdgeCount_compl_le_card_vertexBoundaryFinset_mul_maxDegree`,
  `SimpleGraph.vertexBoundaryFinset_induce_subset`, `SimpleGraph.vertexBoundaryFinset_singleton`,
  `SimpleGraph.card_vertexBoundaryFinset_singleton`, `SimpleGraph.connected_union_of_edge`,
  `SimpleGraph.exists_connected_subset_card_eq`,
  `SimpleGraph.card_sub_one_le_card_edgeFinset_of_connected`.
- `SimpleGraph.edgeIsoperimetric_top_fin_three`, `SimpleGraph.edgeIsoperimetric_bot_fin_three`.

## References

* Chengli Li, Leyou Xu, Bo Zhou, *Large Complete Minors from a Cheeger Condition*,
  arXiv:2609.15414 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Cut-Edge Bridges and Degree-Sum Partition -/

section CutEdgeBridges

/-- Compatibility between `SimpleGraph.cutEdgeCount` and `SimpleGraph.edgeCutCount`:
`G.cutEdgeCount S Sᶜ = G.edgeCutCount S`. -/
theorem cutEdgeCount_compl_eq_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.cutEdgeCount S Sᶜ = G.edgeCutCount S :=
  rfl

/-- Compatibility between `SimpleGraph.cutEdgeCount` and `SimpleGraph.toDigraph.outCutArcCount`:
`G.cutEdgeCount S Sᶜ = G.toDigraph.outCutArcCount S`. -/
theorem cutEdgeCount_compl_eq_outCutArcCount_toDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.cutEdgeCount S Sᶜ = G.toDigraph.outCutArcCount S := by
  rw [G.cutEdgeCount_compl_eq_edgeCutCount S,
    PaperLib.SimpleGraph.outCutArcCount_toDigraph_eq_edgeCutCount G S]

/-- Monotonicity of `SimpleGraph.cutEdgeCount` in its second argument. -/
theorem cutEdgeCount_mono_right {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B₁ B₂ : Finset V} (hsub : B₁ ⊆ B₂) :
    G.cutEdgeCount A B₁ ≤ G.cutEdgeCount A B₂ := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left A B₁, G.cutEdgeCount_eq_sum_degreeIn_left A B₂]
  exact Finset.sum_le_sum fun v _ ↦ G.degreeIn_mono_set hsub v

/-- Upper bound `G.cutEdgeCount A B ≤ ∑ u ∈ A, G.degree u` on finite simple graphs. -/
theorem cutEdgeCount_le_sum_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    G.cutEdgeCount A B ≤ ∑ u ∈ A, G.degree u := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left A B]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [G.degreeIn_def, G.neighborFinsetIn_def, ← G.card_neighborFinset_eq_degree u]
  exact Finset.card_le_card fun w hw ↦ (G.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2

/-- Upper bound `G.cutEdgeCount A B ≤ A.card * G.maxDegree`. -/
theorem cutEdgeCount_le_card_mul_maxDegree_left {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    G.cutEdgeCount A B ≤ A.card * G.maxDegree := by
  calc
    G.cutEdgeCount A B ≤ ∑ u ∈ A, G.degree u := G.cutEdgeCount_le_sum_degree A B
    _ ≤ ∑ _u ∈ A, G.maxDegree := Finset.sum_le_sum fun u _ ↦ G.degree_le_maxDegree u
    _ = A.card * G.maxDegree := by rw [Finset.sum_const, smul_eq_mul]

/-- Upper bound `G.cutEdgeCount A B ≤ B.card * G.maxDegree`. -/
theorem cutEdgeCount_le_card_mul_maxDegree_right {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    G.cutEdgeCount A B ≤ B.card * G.maxDegree := by
  rw [G.cutEdgeCount_comm A B]
  exact G.cutEdgeCount_le_card_mul_maxDegree_left B A

/-- Induced degree-sum partition identity: for any subset `R : Finset V`,
`∑ v ∈ R, G.degree v = 2 * #(G.induce (R : Set V)).edgeFinset + G.cutEdgeCount R Rᶜ`. -/
theorem sum_degree_eq_two_mul_induce_add_cutEdgeCount_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    ∑ v ∈ R, G.degree v = 2 * #(G.induce (R : Set V)).edgeFinset + G.cutEdgeCount R Rᶜ := by
  have hsplit : ∑ v ∈ R, G.degree v =
      (∑ v ∈ R, G.degreeIn R v) + ∑ v ∈ R, G.degreeIn Rᶜ v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ ((isBipartition_compl R).degreeIn_add_degreeIn v).symm
  rw [hsplit, G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce R,
    ← G.cutEdgeCount_eq_sum_degreeIn_left R Rᶜ]

end CutEdgeBridges

/-! ### 2. Restricted and Unrestricted Edge-Isoperimetric Inequalities -/

section RestrictedCheeger

/-- Unconditional nonnegativity of `SimpleGraph.edgeIsoperimetric`. -/
theorem edgeIsoperimetric_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.edgeIsoperimetric := by
  rw [edgeIsoperimetric_def]
  exact Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; positivity)

/-- The size-restricted edge-isoperimetric (restricted Cheeger) constant $h_k(G)$ of a finite
simple graph `G`: the infimum of `|∂_E S| / |S|` over nonempty vertex subsets `S` satisfying
`|S| ≤ min k (|V| / 2)`. Defined for `k ≥ 1`; totalized to `0` (`Real.sInf ∅`) whenever no such
subset `S` exists (in particular for `k < 1` or `Fintype.card V ≤ 1`). -/
noncomputable def restrictedEdgeIsoperimetric {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℝ) : ℝ :=
  sInf ((fun S : Finset V ↦ (G.toDigraph.outCutArcCount S : ℝ) / S.card) ''
    {S : Finset V | 0 < S.card ∧ (S.card : ℝ) ≤ min k ((Fintype.card V : ℝ) / 2)})

/-- Definitional expansion of `SimpleGraph.restrictedEdgeIsoperimetric`. -/
theorem restrictedEdgeIsoperimetric_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℝ) :
    G.restrictedEdgeIsoperimetric k =
      sInf ((fun S : Finset V ↦ (G.toDigraph.outCutArcCount S : ℝ) / S.card) ''
        {S : Finset V | 0 < S.card ∧ (S.card : ℝ) ≤ min k ((Fintype.card V : ℝ) / 2)}) := by
  rw [restrictedEdgeIsoperimetric]

/-- Every valid subset `S` with `0 < S.card` and `(S.card : ℝ) ≤ min k ((Fintype.card V : ℝ) / 2)`
gives an upper bound on `G.restrictedEdgeIsoperimetric k`. -/
theorem restrictedEdgeIsoperimetric_le_div {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℝ}
    {S : Finset V} (hpos : 0 < S.card)
    (hle : (S.card : ℝ) ≤ min k ((Fintype.card V : ℝ) / 2)) :
    G.restrictedEdgeIsoperimetric k ≤ (G.toDigraph.outCutArcCount S : ℝ) / S.card := by
  rw [restrictedEdgeIsoperimetric_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨S, ⟨hpos, hle⟩, rfl⟩

/-- Nonnegativity of `SimpleGraph.restrictedEdgeIsoperimetric`. -/
theorem restrictedEdgeIsoperimetric_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℝ) :
    0 ≤ G.restrictedEdgeIsoperimetric k := by
  rw [restrictedEdgeIsoperimetric_def]
  exact Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

/-- For every `1 ≤ k` and every finite simple graph `G`, the unrestricted Cheeger constant
`G.edgeIsoperimetric` is bounded above by `G.restrictedEdgeIsoperimetric k`. -/
theorem edgeIsoperimetric_le_restrictedEdgeIsoperimetric {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℝ} (hk : 1 ≤ k) :
    G.edgeIsoperimetric ≤ G.restrictedEdgeIsoperimetric k := by
  by_cases hcard : 2 ≤ Fintype.card V
  · rw [edgeIsoperimetric_def, restrictedEdgeIsoperimetric_def]
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have h1half : (1 : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      rw [one_le_div (by norm_num)]
      exact_mod_cast hcard
    have hne : ((fun S : Finset V ↦ (G.toDigraph.outCutArcCount S : ℝ) / S.card) ''
        {S : Finset V | 0 < S.card ∧ (S.card : ℝ) ≤ min k ((Fintype.card V : ℝ) / 2)}).Nonempty :=
      ⟨_, ⟨{v}, ⟨by simp, by simpa using le_min hk h1half⟩, rfl⟩⟩
    refine csInf_le_csInf ⟨0, by rintro _ ⟨_, _, _, rfl⟩; positivity⟩ hne ?_
    rintro _ ⟨S, ⟨hpos, hle⟩, rfl⟩
    have hhalf : 2 * S.card ≤ Fintype.card V := by
      have hle' : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := hle.trans (min_le_right _ _)
      rw [le_div_iff₀ (by norm_num)] at hle'
      have hmul : S.card * 2 ≤ Fintype.card V := by exact_mod_cast hle'
      omega
    exact ⟨S, hpos, hhalf, rfl⟩
  · have _hlt : Fintype.card V < 2 := Nat.lt_of_not_le hcard
    have hempty₁ : {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
        r = (G.toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    have hempty₂ : ((fun S : Finset V ↦ (G.toDigraph.outCutArcCount S : ℝ) / S.card) ''
        {S : Finset V | 0 < S.card ∧ (S.card : ℝ) ≤ min k ((Fintype.card V : ℝ) / 2)}) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨S, ⟨h1, h2⟩, _⟩ ↦ ?_
      have hle' : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := h2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by norm_num)] at hle'
      have hmul : S.card * 2 ≤ Fintype.card V := by exact_mod_cast hle'
      omega
    rw [edgeIsoperimetric_def, restrictedEdgeIsoperimetric_def, hempty₁, hempty₂, Real.sInf_empty]

/-- When `(Fintype.card V : ℝ) / 2 ≤ k`, `G.restrictedEdgeIsoperimetric k` coincides with
`G.edgeIsoperimetric`. -/
theorem restrictedEdgeIsoperimetric_eq_edgeIsoperimetric_of_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℝ} (hk : (Fintype.card V : ℝ) / 2 ≤ k) :
    G.restrictedEdgeIsoperimetric k = G.edgeIsoperimetric := by
  rw [restrictedEdgeIsoperimetric_def, edgeIsoperimetric_def, min_eq_right hk]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hiff : ∀ S : Finset V, (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 ↔
      2 * S.card ≤ Fintype.card V := fun S ↦ by
    rw [le_div_iff₀ (by norm_num)]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul : S.card * 2 ≤ Fintype.card V := by exact_mod_cast h
      omega
    · exact_mod_cast (by omega : S.card * 2 ≤ Fintype.card V)
  exact ⟨fun ⟨S, ⟨h1, h2⟩, hr⟩ ↦ ⟨S, h1, (hiff S).mp h2, hr.symm⟩,
    fun ⟨S, h1, h2, hr⟩ ↦ ⟨S, ⟨h1, (hiff S).mpr h2⟩, hr.symm⟩⟩

/-- If `0 < G.edgeIsoperimetric`, then `G` has at least `2` vertices. -/
theorem two_le_card_of_edgeIsoperimetric_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : 0 < G.edgeIsoperimetric) : 2 ≤ Fintype.card V := by
  by_contra! hlt
  have hempty : {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      r = (G.toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
  rw [edgeIsoperimetric_def, hempty, Real.sInf_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Every finite simple graph with strictly positive edge-isoperimetric constant is connected. -/
theorem connected_of_edgeIsoperimetric_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : 0 < G.edgeIsoperimetric) : G.Connected := by
  classical
  have hcard : 2 ≤ Fintype.card V := G.two_le_card_of_edgeIsoperimetric_pos hpos
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨u⟩ }
  by_contra hnreach
  have hx_or : ¬ G.Reachable u x ∨ ¬ G.Reachable u y := by
    by_contra hboth
    push Not at hboth
    exact hnreach (hboth.1.symm.trans hboth.2)
  obtain ⟨w, hnw⟩ : ∃ w : V, ¬ G.Reachable u w :=
    hx_or.elim (fun h ↦ ⟨x, h⟩) (fun h ↦ ⟨y, h⟩)
  let C₁ : Finset V := Finset.univ.filter fun z ↦ G.Reachable u z
  let C₂ : Finset V := C₁ᶜ
  have hC₁_pos : 0 < C₁.card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr
    ⟨Finset.mem_univ u, Reachable.refl u⟩⟩
  have hC₂_pos : 0 < C₂.card := Finset.card_pos.mpr ⟨w, Finset.mem_compl.mpr
    (by simp [C₁, hnw])⟩
  have hsum : C₁.card + C₂.card = Fintype.card V := Finset.card_add_card_compl C₁
  have hcut₁ : G.toDigraph.outCutArcCount C₁ = 0 := by
    rw [← G.cutEdgeCount_compl_eq_outCutArcCount_toDigraph C₁, G.cutEdgeCount_def,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [G.mem_interedges_iff] at hp
    simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp
    exact hp.2.1 (hp.1.trans hp.2.2.reachable)
  have hcut₂ : G.toDigraph.outCutArcCount C₂ = 0 := by
    rw [← G.cutEdgeCount_compl_eq_outCutArcCount_toDigraph C₂, G.cutEdgeCount_def,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [G.mem_interedges_iff] at hp
    simp only [C₂, C₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hp
    exact hp.1 (hp.2.1.trans hp.2.2.symm.reachable)
  rcases Nat.le_or_le C₁.card C₂.card with hle | hle
  · have hdiv := G.edgeIsoperimetric_le_div hC₁_pos (by omega)
    rw [hcut₁, Nat.cast_zero, zero_div] at hdiv
    linarith
  · have hdiv := G.edgeIsoperimetric_le_div hC₂_pos (by omega)
    rw [hcut₂, Nat.cast_zero, zero_div] at hdiv
    linarith

/-- On any finite graph with `2 ≤ Fintype.card V`, `G.edgeIsoperimetric ≤ (G.degree v : ℝ)` for
every vertex `v`. -/
theorem edgeIsoperimetric_le_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (v : V) :
    G.edgeIsoperimetric ≤ (G.degree v : ℝ) := by
  classical
  have hdiv := G.edgeIsoperimetric_le_div (A := {v}) (by simp) (by simpa using hcard)
  rw [← G.cutEdgeCount_compl_eq_outCutArcCount_toDigraph {v}, G.cutEdgeCount_eq_sum_degreeIn_left,
    Finset.sum_singleton, G.degreeIn_def, G.neighborFinsetIn_def] at hdiv
  have hinter : ({v} : Finset V)ᶜ.filter (G.Adj v) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, G.mem_neighborFinset]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hadj.ne', hadj⟩⟩
  rw [hinter, G.card_neighborFinset_eq_degree v] at hdiv
  simpa using hdiv

/-- Cleared-denominator cut-edge bound from `SimpleGraph.edgeIsoperimetric`: if `0 < S.card` and
`2 * S.card ≤ Fintype.card V`, then `G.edgeIsoperimetric * S.card ≤ G.cutEdgeCount S Sᶜ`. -/
theorem edgeIsoperimetric_mul_card_le_cutEdgeCount_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hpos : 0 < S.card)
    (hhalf : 2 * S.card ≤ Fintype.card V) :
    G.edgeIsoperimetric * (S.card : ℝ) ≤ (G.cutEdgeCount S Sᶜ : ℝ) := by
  have hScard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hdiv := G.edgeIsoperimetric_le_div hpos hhalf
  rw [← G.cutEdgeCount_compl_eq_outCutArcCount_toDigraph S] at hdiv
  exact (le_div_iff₀ hScard).mp hdiv

/-- For any induced subgraph `G.induce (U : Set V)` on `U : Finset V`, its edge-isoperimetric
constant is bounded above by `G.maxDegree`. -/
theorem edgeIsoperimetric_induce_le_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (G.induce (U : Set V)).edgeIsoperimetric ≤ (G.maxDegree : ℝ) := by
  classical
  by_cases hcard : 2 ≤ Fintype.card (U : Set V)
  · obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (U : Set V))
    have hdeg_le : (G.induce (U : Set V)).degree u ≤ G.degree u.val := by
      rw [← (G.induce (U : Set V)).card_neighborFinset_eq_degree u,
        ← G.card_neighborFinset_eq_degree u.val]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun w hw ↦ (G.mem_neighborFinset u.val w.val).mpr
          (((G.induce (U : Set V)).mem_neighborFinset u w).mp hw))
        (fun _ _ _ _ h ↦ Subtype.ext h)
    have h1 := (G.induce (U : Set V)).edgeIsoperimetric_le_degree hcard u
    have h2 : ((G.induce (U : Set V)).degree u : ℝ) ≤ (G.maxDegree : ℝ) := by
      exact_mod_cast hdeg_le.trans (G.degree_le_maxDegree u.val)
    exact h1.trans h2
  · have hempty : {r : ℝ | ∃ A : Finset (U : Set V), 0 < A.card ∧
        2 * A.card ≤ Fintype.card (U : Set V) ∧
        r = ((G.induce (U : Set V)).toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    rw [edgeIsoperimetric_def, hempty, Real.sInf_empty]
    exact Nat.cast_nonneg _

end RestrictedCheeger

/-! ### 3. Vertex-Boundary Bridges and Connected Subgraphs -/

section VertexBoundaryAndConnected

/-- Coercion of `G.vertexBoundaryFinset A` to `Set V` equals `G.extBoundarySet (A : Set V)`. -/
@[simp, grind =]
theorem coe_vertexBoundaryFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    (G.vertexBoundaryFinset A : Set V) = G.extBoundarySet (A : Set V) := by
  ext v
  simp [and_comm]

/-- Upper bound `G.cutEdgeCount A Aᶜ ≤ (G.vertexBoundaryFinset A).card * G.maxDegree`. -/
theorem cutEdgeCount_compl_le_card_vertexBoundaryFinset_mul_maxDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    G.cutEdgeCount A Aᶜ ≤ (G.vertexBoundaryFinset A).card * G.maxDegree := by
  calc
    G.cutEdgeCount A Aᶜ = (G.interedges A Aᶜ).card := rfl
    _ ≤ G.maxDegree * (G.vertexBoundaryFinset A).card :=
      G.card_interedges_compl_le_mul_card_vertexBoundaryFinset (fun v ↦ G.degree_le_maxDegree v) A
    _ = (G.vertexBoundaryFinset A).card * G.maxDegree := Nat.mul_comm _ _

/-- The vertex boundary of `A` inside an induced subgraph `G.induce (U : Set V)` embeds into the
vertex boundary of `A` in `G`. -/
theorem vertexBoundaryFinset_induce_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Finset V) (A : Finset (U : Set V)) :
    ((G.induce (U : Set V)).vertexBoundaryFinset A).map (Function.Embedding.subtype _) ⊆
      G.vertexBoundaryFinset (A.map (Function.Embedding.subtype _)) := by
  intro x hx
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, G.mem_vertexBoundaryFinset_iff,
    (G.induce (U : Set V)).mem_vertexBoundaryFinset_iff, induce_adj] at hx ⊢
  rcases hx with ⟨v, ⟨hvA, u, huA, huv⟩, rfl⟩
  exact ⟨fun ⟨w, hwA, hwu⟩ ↦ hvA (Subtype.ext hwu ▸ hwA), ⟨u.val, ⟨u, huA, rfl⟩, huv⟩⟩

/-- The exterior vertex boundary of a singleton `{v}` coincides with `G.neighborFinset v`. -/
@[simp]
theorem vertexBoundaryFinset_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.vertexBoundaryFinset {v} = G.neighborFinset v := by
  classical
  ext w
  simp only [G.mem_vertexBoundaryFinset_iff, Finset.mem_singleton, exists_eq_left,
    G.mem_neighborFinset]
  exact ⟨fun ⟨_, hvw⟩ ↦ hvw, fun hvw ↦ ⟨hvw.ne', hvw⟩⟩

/-- The exterior vertex boundary of a singleton `{v}` has cardinality `G.degree v`. -/
theorem card_vertexBoundaryFinset_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.vertexBoundaryFinset {v}).card = G.degree v := by
  rw [G.vertexBoundaryFinset_singleton, G.card_neighborFinset_eq_degree]

/-- If `A` and `B` induce connected subgraphs of `G` and some edge of `G` connects `A` to `B`,
then `A ∪ B` induces a connected subgraph of `G`. -/
theorem connected_union_of_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hA : (G.induce (A : Set V)).Connected)
    (hB : (G.induce (B : Set V)).Connected) (hedge : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Connected := by
  obtain ⟨x, hx, y, hy, hadj⟩ := hedge
  rw [Finset.coe_union]
  exact connected_induce_union hA.preconnected hB.preconnected hx hy hadj

/-- Every finite connected simple graph admits a connected induced subgraph of cardinality `ℓ`
for every integer `1 ≤ ℓ ≤ Fintype.card V`. -/
theorem exists_connected_subset_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ Fintype.card V) :
    ∃ R : Finset V, R.card = ℓ ∧ (G.induce (R : Set V)).Connected := by
  classical
  induction ℓ with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      exact ⟨{v₀}, Finset.card_singleton v₀, by rw [Finset.coe_singleton]; simp⟩
    · obtain ⟨R, hRcard, hRconn⟩ := ih hkpos (Nat.le_of_succ_le h2)
      obtain ⟨⟨u, huR⟩⟩ := hRconn.nonempty
      have hw : ∃ w : V, w ∉ R := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card V ≤ R.card := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card fun x _ ↦ hall x
        omega
      obtain ⟨w, hwR⟩ := hw
      obtain ⟨p⟩ := hG.preconnected u w
      obtain ⟨d, -, huR', hvR'⟩ :=
        p.exists_boundary_dart (R : Set V) (Finset.mem_coe.mpr huR) (Finset.mem_coe.not.mpr hwR)
      have hvR : d.snd ∉ R := Finset.mem_coe.not.mp hvR'
      have hsing : (G.induce (({d.snd} : Finset V) : Set V)).Connected := by
        rw [Finset.coe_singleton]
        simp
      refine ⟨insert d.snd R, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvR, hRcard]
      · rw [← Finset.union_singleton]
        exact connected_union_of_edge hRconn hsing ⟨d.fst, huR', d.snd,
          Finset.mem_singleton_self _, d.adj⟩

/-- Every connected induced subgraph `G.induce (R : Set V)` satisfies
`R.card - 1 ≤ #(G.induce (R : Set V)).edgeFinset`. -/
theorem card_sub_one_le_card_edgeFinset_of_connected {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Finset V}
    (hR : (G.induce (R : Set V)).Connected) :
    R.card - 1 ≤ #(G.induce (R : Set V)).edgeFinset := by
  have hle := hR.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    ← edgeFinset_card] at hle
  omega

end VertexBoundaryAndConnected

/-! ### 4. Concrete Edge-Isoperimetric Witnesses -/

section Witnesses

/-- Exact Cheeger constant of $K_3$: `(⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric = 2`. -/
theorem edgeIsoperimetric_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric = 2 := by
  obtain ⟨S, hSpos, hShalf, hSeq⟩ :=
    (⊤ : SimpleGraph (Fin 3)).exists_finset_edgeIsoperimetric_eq (by decide)
  rw [hSeq, ← (⊤ : SimpleGraph (Fin 3)).cutEdgeCount_compl_eq_outCutArcCount_toDigraph S]
  have hScard : S.card = 1 := by simp only [Fintype.card_fin] at hShalf; omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
  have hcut : (⊤ : SimpleGraph (Fin 3)).cutEdgeCount {v} {v}ᶜ = 2 := by
    fin_cases v <;> decide
  rw [hcut, Finset.card_singleton, Nat.cast_one, div_one, Nat.cast_ofNat]

/-- Exact Cheeger constant of $\overline{K_3}$:
`(⊥ : SimpleGraph (Fin 3)).edgeIsoperimetric = 0`. -/
theorem edgeIsoperimetric_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).edgeIsoperimetric = 0 := by
  have hle := (⊥ : SimpleGraph (Fin 3)).edgeIsoperimetric_le_degree (by decide) (0 : Fin 3)
  have hdeg0 : (⊥ : SimpleGraph (Fin 3)).degree (0 : Fin 3) = 0 := by decide
  rw [hdeg0, Nat.cast_zero] at hle
  exact le_antisymm hle (⊥ : SimpleGraph (Fin 3)).edgeIsoperimetric_nonneg

end Witnesses

end SimpleGraph
