/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Nosal's Spectral Theorem and Nosal Graphs

This module establishes spectral monotonicity under injective graph homomorphisms and induced
subgraphs, proves Nosal's (1970) spectral bound `ρ(G)^2 ≤ |E(G)|` for triangle-free finite simple
graphs, and introduces the `SimpleGraph.IsNosal` predicate (`√|E(G)| < ρ(G)`) with its full API
and `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main declarations

- **Injective homomorphism & induced subgraph monotonicity**:
  `SimpleGraph.Hom.adjSpectralRadius_le_of_injective`,
  `SimpleGraph.adjSpectralRadius_induce_le`,
  `SimpleGraph.two_le_adjSpectralRadius_of_not_cliqueFree_three`,
  `SimpleGraph.three_le_card_of_not_cliqueFree_three`,
  `SimpleGraph.three_le_card_edgeFinset_of_not_cliqueFree_three`.
- **Nosal's spectral theorem**:
  `SimpleGraph.CliqueFree.adjSpectralRadius_sq_le_card_edgeFinset`,
  `SimpleGraph.CliqueFree.adjSpectralRadius_le_sqrt_card_edgeFinset`.
- **Nosal graphs (`SimpleGraph.IsNosal`) & witnesses**:
  `SimpleGraph.IsNosal`, `SimpleGraph.isNosal_def`, `SimpleGraph.isNosal_congr`,
  `SimpleGraph.isNosal_iff_card_edgeFinset_lt_sq`, `SimpleGraph.Iso.isNosal_iff`,
  `SimpleGraph.IsNosal.not_cliqueFree_three`, `SimpleGraph.IsNosal.two_le_adjSpectralRadius`,
  `SimpleGraph.IsNosal.three_le_card`, `SimpleGraph.IsNosal.three_le_card_edgeFinset`,
  `SimpleGraph.IsNosal.nonempty`, `SimpleGraph.not_isNosal_bot`,
  `SimpleGraph.not_isNosal_of_cliqueFree_three`,
  `SimpleGraph.not_isNosal_completeBipartiteGraph`,
  `SimpleGraph.isNosal_completeGraph_fin_three`,
  `SimpleGraph.not_isNosal_pathGraph_three`,
  `SimpleGraph.not_isNosal_completeBipartiteGraph_fin_one`.

## References

* Arthur Braida, Simon Martiel, Ioan Todinca, *Anti-crossings occurrence as exponentially
  closing gaps in Quantum Annealing*, arXiv:2304.12872 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Injective Homomorphism & Induced Subgraph Spectral Radius Monotonicity -/

section InjectiveHomMono

/-- Spectral radius monotonicity under injective graph homomorphisms: if `f : H →g G` is injective
between finite simple graphs, then `H.adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem Hom.adjSpectralRadius_le_of_injective {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H →g G) (hf : Function.Injective f) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    exact adjSpectralRadius_nonneg G
  · obtain ⟨v, hv_nn, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
    let w : W → ℝ := Function.extend f v (fun _ ↦ 0)
    have hw_apply : ∀ u : V, w (f u) = v u := fun u ↦ hf.extend_apply v (fun _ ↦ 0) u
    have hw_notMem : ∀ y : W, y ∉ Set.range f → w y = 0 :=
      fun y hy ↦ Function.extend_apply' v (fun _ ↦ 0) y hy
    have hw_dot : w ⬝ᵥ w = 1 := by
      rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ y ∈ Set.range f)]
      have houtside : ∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ Set.range f), w y * w y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [hw_notMem y (Finset.mem_filter.mp hy).2, mul_zero]
      have hinside :
          ∑ y ∈ Finset.univ.filter (fun y ↦ y ∈ Set.range f), w y * w y =
            ∑ u : V, v u * v u := by
        refine Finset.sum_nbij'
          (fun y ↦ if h : y ∈ Set.range f then h.choose else Classical.arbitrary V)
          (fun u ↦ f u) ?_ ?_ ?_ ?_ ?_
        · intro y _
          exact Finset.mem_univ _
        · intro u _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
        · intro y hy
          have hy' : y ∈ Set.range f := (Finset.mem_filter.mp hy).2
          simpa [hy'] using hy'.choose_spec
        · intro u _
          have hu : f u ∈ Set.range f := ⟨u, rfl⟩
          simpa [hu] using hf hu.choose_spec
        · intro y hy
          have hy' : y ∈ Set.range f := (Finset.mem_filter.mp hy).2
          have hy_eq : f hy'.choose = y := hy'.choose_spec
          simp only [hy', ↓reduceDIte]
          conv_lhs => rw [← hy_eq, hw_apply]
      rw [houtside, add_zero, hinside]
      exact hv1
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_dot
    have hH_ray : H.adjSpectralRadius = v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hle_ray : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
      rw [dotProduct, dotProduct]
      calc
        ∑ u : V, v u * (H.adjMatrix ℝ *ᵥ v) u
            = ∑ u : V, w (f u) * ∑ u' : V, (if H.Adj u u' then 1 else 0) * w (f u') := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [hw_apply, adjMatrix_mulVec_apply, neighborFinset_eq_filter, Finset.sum_filter]
              congr 1
              refine Finset.sum_congr rfl fun u' _ ↦ ?_
              rw [hw_apply]
              split_ifs <;> simp
        _ ≤ ∑ u : V, w (f u) * ∑ y : W, (if G.Adj (f u) y then 1 else 0) * w y := by
              refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
              · calc
                  ∑ u' : V, (if H.Adj u u' then 1 else 0) * w (f u')
                      ≤ ∑ u' : V, (if G.Adj (f u) (f u') then 1 else 0) * w (f u') := by
                        refine Finset.sum_le_sum fun u' _ ↦ ?_
                        have hw_nn : 0 ≤ w (f u') := by rw [hw_apply]; exact hv_nn u'
                        split_ifs with h1 h2
                        · exact le_rfl
                        · exact absurd (f.map_rel h1) h2
                        · rw [zero_mul, one_mul]; exact hw_nn
                        · exact le_rfl
                  _ = ∑ y ∈ Finset.univ.image f, (if G.Adj (f u) y then 1 else 0) * w y := by
                        rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
                  _ ≤ ∑ y : W, (if G.Adj (f u) y then 1 else 0) * w y := by
                        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
                        intro y _ _
                        refine mul_nonneg (by split_ifs <;> norm_num) ?_
                        by_cases hy : y ∈ Set.range f
                        · obtain ⟨u', rfl⟩ := hy
                          rw [hw_apply]
                          exact hv_nn u'
                        · rw [hw_notMem y hy]
              · rw [hw_apply]; exact hv_nn u
        _ = ∑ y ∈ Finset.univ.image f, w y * (G.adjMatrix ℝ *ᵥ w) y := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              congr 1
        _ ≤ ∑ y : W, w y * (G.adjMatrix ℝ *ᵥ w) y := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
              intro y _ hy_not
              have hy_notRange : y ∉ Set.range f := fun ⟨u, hu⟩ ↦
                hy_not (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
              rw [hw_notMem y hy_notRange, zero_mul]
    have hG_le : H.adjSpectralRadius * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
      rw [hw_dot, mul_one, hH_ray]
      exact hle_ray
    exact G.le_adjSpectralRadius_of_dotProduct_mulVec hw_ne hG_le

/-- Spectral radius monotonicity under passing to an induced subgraph on `S : Set V`. -/
theorem adjSpectralRadius_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).adjSpectralRadius ≤ G.adjSpectralRadius :=
  (Embedding.induce S).toHom.adjSpectralRadius_le_of_injective Subtype.val_injective

/-- Any finite simple graph containing a triangle (`¬ G.CliqueFree 3`) satisfies
`2 ≤ G.adjSpectralRadius`. -/
theorem two_le_adjSpectralRadius_of_not_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : ¬ G.CliqueFree 3) :
    2 ≤ G.adjSpectralRadius := by
  classical
  let e : (⊤ : SimpleGraph (Fin 3)) ↪g G := topEmbeddingOfNotCliqueFree h
  have h2 : ((⊤ : SimpleGraph (Fin 3))).adjSpectralRadius = 2 :=
    adjSpectralRadius_completeGraph_fin_three
  exact h2 ▸ e.toHom.adjSpectralRadius_le_of_injective e.injective

/-- Any finite simple graph containing a triangle (`¬ G.CliqueFree 3`) has at least `3` vertices. -/
theorem three_le_card_of_not_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ¬ G.CliqueFree 3) :
    3 ≤ Fintype.card V := by
  by_contra! hlt
  exact h (cliqueFree_of_card_lt hlt)

/-- Any finite simple graph containing a triangle (`¬ G.CliqueFree 3`) has at least `3` edges. -/
theorem three_le_card_edgeFinset_of_not_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : ¬ G.CliqueFree 3) :
    3 ≤ G.edgeFinset.card := by
  classical
  let e : (⊤ : SimpleGraph (Fin 3)) ↪g G := topEmbeddingOfNotCliqueFree h
  have hcard_top : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [← hcard_top, edgeFinset_card, edgeFinset_card]
  exact Fintype.card_le_of_embedding e.mapEdgeSet

end InjectiveHomMono

/-! ### 2. Nosal's Spectral Theorem (1970) -/

section NosalTheorem

private lemma disjoint_neighborFinset_of_adj_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_neighborFinset] at hwu hwv
  exact hG {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, hwu, hwv⟩)

/-- **Nosal's Spectral Theorem (1970)**: if a finite simple graph `G` is triangle-free
(`G.CliqueFree 3`), then `G.adjSpectralRadius ^ 2 ≤ G.edgeFinset.card`. -/
theorem CliqueFree.adjSpectralRadius_sq_le_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    G.adjSpectralRadius ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    norm_num
  · obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    set ρ : ℝ := G.adjSpectralRadius
    set S : ℝ := ∑ w : V, x w
    have hS_pos : 0 < S := by
      have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hx_ne
      have hw₀_pos : 0 < x w₀ := (hx_nn w₀).lt_of_ne' hw₀
      exact lt_of_lt_of_le hw₀_pos
        (Finset.single_le_sum (fun w _ ↦ hx_nn w) (Finset.mem_univ w₀))
    have hrow : ∀ u : V, ∑ v ∈ G.neighborFinset u, x v = ρ * x u := fun u ↦ by
      have hu := congrFun heig u
      simpa [adjMatrix_mulVec_apply] using hu
    have hsum1 : ∑ u : V, ∑ v ∈ G.neighborFinset u, (ρ * x v) = ρ ^ 2 * S := by
      calc
        ∑ u : V, ∑ v ∈ G.neighborFinset u, (ρ * x v)
            = ∑ u : V, ρ * ∑ v ∈ G.neighborFinset u, x v := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← Finset.mul_sum]
        _ = ∑ u : V, ρ * (ρ * x u) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [hrow u]
        _ = ρ ^ 2 * S := by
              simp_rw [← mul_assoc, ← sq, ← Finset.mul_sum, S]
    have hsum2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, (ρ * x u) = ρ ^ 2 * S := by
      have hswap :
          ∑ u : V, ∑ v ∈ G.neighborFinset u, (ρ * x u) =
            ∑ v : V, ∑ u ∈ G.neighborFinset v, (ρ * x u) := by
        simp_rw [neighborFinset_eq_filter, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [adj_comm]
      rw [hswap]
      exact hsum1
    have hdouble :
        2 * ρ ^ 2 * S = ∑ u : V, ∑ v ∈ G.neighborFinset u, (ρ * x u + ρ * x v) := by
      have hadd := congrArg₂ (· + ·) hsum2 hsum1
      simp_rw [← Finset.sum_add_distrib] at hadd
      linarith
    have hpair : ∀ u : V, ∀ v ∈ G.neighborFinset u, ρ * x u + ρ * x v ≤ S := by
      intro u v hv
      rw [mem_neighborFinset] at hv
      have hdisj := disjoint_neighborFinset_of_adj_of_cliqueFree_three hG hv
      calc
        ρ * x u + ρ * x v
            = (∑ w ∈ G.neighborFinset u, x w) + (∑ w ∈ G.neighborFinset v, x w) := by
              rw [hrow u, hrow v]
        _ = ∑ w ∈ G.neighborFinset u ∪ G.neighborFinset v, x w :=
              (Finset.sum_union hdisj).symm
        _ ≤ ∑ w : V, x w :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ ↦ hx_nn w
    have hbound : 2 * ρ ^ 2 * S ≤ (2 * G.edgeFinset.card : ℝ) * S := by
      calc
        2 * ρ ^ 2 * S
            = ∑ u : V, ∑ v ∈ G.neighborFinset u, (ρ * x u + ρ * x v) := hdouble
        _ ≤ ∑ u : V, ∑ _v ∈ G.neighborFinset u, S :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ hpair u v hv
        _ = ∑ u : V, (G.degree u : ℝ) * S := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ = (∑ u : V, (G.degree u : ℝ)) * S := (Finset.sum_mul _ _ _).symm
        _ = (2 * G.edgeFinset.card : ℝ) * S := by
              have hdeg : (∑ u : V, (G.degree u : ℝ)) = (2 * G.edgeFinset.card : ℝ) := by
                exact_mod_cast G.sum_degrees_eq_twice_card_edges
              rw [hdeg]
    have h2S_pos : 0 < 2 * S := by linarith
    have hmul : ρ ^ 2 * (2 * S) ≤ (G.edgeFinset.card : ℝ) * (2 * S) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul h2S_pos

/-- Square-root form of Nosal's theorem: if `G` is triangle-free (`G.CliqueFree 3`), then
`G.adjSpectralRadius ≤ Real.sqrt (G.edgeFinset.card : ℝ)`. -/
theorem CliqueFree.adjSpectralRadius_le_sqrt_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    G.adjSpectralRadius ≤ Real.sqrt (G.edgeFinset.card : ℝ) :=
  Real.le_sqrt_of_sq_le hG.adjSpectralRadius_sq_le_card_edgeFinset

end NosalTheorem

/-! ### 3. Nosal Graphs (`SimpleGraph.IsNosal`) and Complete API + Witnesses -/

section IsNosal

/-- A finite simple graph `G` is a **Nosal graph** if its real adjacency spectral radius
strictly exceeds the square root of its number of edges: `√|E(G)| < ρ(G)`. -/
def IsNosal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Real.sqrt (G.edgeFinset.card : ℝ) < G.adjSpectralRadius

/-- Definitional expansion of `SimpleGraph.IsNosal`. -/
theorem isNosal_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNosal ↔ Real.sqrt (G.edgeFinset.card : ℝ) < G.adjSpectralRadius :=
  Iff.rfl

/-- `SimpleGraph.IsNosal` is independent of the choice of `DecidableRel` instance. -/
theorem isNosal_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) :
    @IsNosal V _ G d₁ ↔ @IsNosal V _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- Equivalent squared characterization of `SimpleGraph.IsNosal`:
`G.IsNosal ↔ (G.edgeFinset.card : ℝ) < G.adjSpectralRadius ^ 2`. -/
theorem isNosal_iff_card_edgeFinset_lt_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsNosal ↔ (G.edgeFinset.card : ℝ) < G.adjSpectralRadius ^ 2 := by
  rw [isNosal_def]
  constructor
  · intro h
    have hρ_pos : 0 < G.adjSpectralRadius :=
      lt_of_le_of_lt (Real.sqrt_nonneg (G.edgeFinset.card : ℝ)) h
    exact (Real.sqrt_lt' hρ_pos).mp h
  · intro h
    have hρ_pos : 0 < G.adjSpectralRadius := by
      nlinarith [G.adjSpectralRadius_nonneg, (Nat.cast_nonneg (α := ℝ) G.edgeFinset.card)]
    exact (Real.sqrt_lt' hρ_pos).mpr h

/-- Graph isomorphisms preserve `SimpleGraph.IsNosal`. -/
theorem Iso.isNosal_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.IsNosal ↔ H.IsNosal := by
  rw [isNosal_def, isNosal_def, e.card_edgeFinset_eq, e.adjSpectralRadius_eq]

/-- Every Nosal graph contains a triangle (`¬ G.CliqueFree 3`). -/
theorem IsNosal.not_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNosal) :
    ¬ G.CliqueFree 3 :=
  fun hcf ↦ not_lt_of_ge hcf.adjSpectralRadius_le_sqrt_card_edgeFinset hG

/-- Every Nosal graph has adjacency spectral radius at least `2`. -/
theorem IsNosal.two_le_adjSpectralRadius {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNosal) :
    2 ≤ G.adjSpectralRadius :=
  two_le_adjSpectralRadius_of_not_cliqueFree_three hG.not_cliqueFree_three

/-- Every Nosal graph has at least `3` vertices. -/
theorem IsNosal.three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNosal) :
    3 ≤ Fintype.card V :=
  three_le_card_of_not_cliqueFree_three hG.not_cliqueFree_three

/-- Every Nosal graph has at least `3` edges. -/
theorem IsNosal.three_le_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNosal) :
    3 ≤ G.edgeFinset.card :=
  three_le_card_edgeFinset_of_not_cliqueFree_three hG.not_cliqueFree_three

/-- Every Nosal graph has a nonempty vertex set. -/
theorem IsNosal.nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsNosal) :
    Nonempty V :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) hG.three_le_card)

/-- The edgeless graph `⊥` is never a Nosal graph. -/
theorem not_isNosal_bot {V : Type*} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    ¬ (⊥ : SimpleGraph V).IsNosal := by
  rw [isNosal_def, adjSpectralRadius_bot]
  exact not_lt_of_ge (Real.sqrt_nonneg _)

/-- No triangle-free finite simple graph is a Nosal graph. -/
theorem not_isNosal_of_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    ¬ G.IsNosal :=
  fun hG ↦ hG.not_cliqueFree_three hcf

/-- No complete bipartite graph is a Nosal graph. -/
theorem not_isNosal_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] :
    ¬ (completeBipartiteGraph α β).IsNosal := by
  classical
  refine not_isNosal_of_cliqueFree_three ?_
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨hclique, hcard⟩ := ht
  have hle : (t.filter fun x : α ⊕ β ↦ x.isLeft).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_filter] at hx hy
    by_contra hne
    have hadj := hclique hx.1 hy.1 hne
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> simp at hx hy hadj
  have hre : (t.filter fun x : α ⊕ β ↦ ¬ x.isLeft).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_filter] at hx hy
    by_contra hne
    have hadj := hclique hx.1 hy.1 hne
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> simp at hx hy hadj
  have hsum := Finset.card_filter_add_card_filter_not (s := t) (p := fun x : α ⊕ β ↦ x.isLeft)
  omega

/-- Positive `[Nontrivial]` non-vacuity witness: `K₃` (`⊤ : SimpleGraph (Fin 3)`) is a Nosal
graph, since `√3 < 2`. -/
theorem isNosal_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsNosal := by
  rw [isNosal_iff_card_edgeFinset_lt_sq, adjSpectralRadius_completeGraph_fin_three,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  norm_num

/-- Negative `[Nontrivial]` witness: the `3`-vertex path `pathGraph 3` is not a Nosal graph
(`ρ(P₃) = √2 = √|E(P₃)|`). -/
theorem not_isNosal_pathGraph_three :
    ¬ (pathGraph 3).IsNosal := by
  refine not_isNosal_of_cliqueFree_three ?_
  exact (isTree_pathGraph.mpr (by decide : 3 ≠ 0)).isAcyclic.cliqueFree_three

/-- Negative `[Nontrivial]` witness family: the star graph `K_{1, m}` (`completeBipartiteGraph
(Fin 1) (Fin m)`) is never a Nosal graph (`ρ(K_{1, m}) = √m = √|E(K_{1, m})|`). -/
theorem not_isNosal_completeBipartiteGraph_fin_one (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin m)).Adj] :
    ¬ (completeBipartiteGraph (Fin 1) (Fin m)).IsNosal :=
  not_isNosal_completeBipartiteGraph

end IsNosal

end SimpleGraph
