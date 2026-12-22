/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge-Weighted Subgraph Copy Sums and Cycle Weight Optimization

Develops normalized probability edge weights on finite simple graphs, edge-product sums
`SimpleGraph.weightedCopySum` over isomorphic subgraph copies, and the extremal cycle functional
`SimpleGraph.cycleWeightSup` ($\beta(k)$) together with normalization, universe-polymorphic scaling
bounds, and the canonical $C_k$ lower bound $k^{-k} \le \beta(k)$.

## Main declarations

* `SimpleGraph.totalEdgeWeight`, `SimpleGraph.IsProbabilityEdgeWeight`,
  `SimpleGraph.subgraphEdgeProd`, `SimpleGraph.weightedCopySum`,
  `SimpleGraph.cycleWeightSup`: edge-weighted subgraph copy sums and the cycle supremum
  $\beta(k)$, with `@[simp]` lemmas and universe-polymorphic scaling upper bounds.
* `SimpleGraph.weightedCopySum_cycleGraph_le_pow`,
  `SimpleGraph.weightedCopySum_cycleGraph_le_one`,
  `SimpleGraph.cycleWeightSup_nonneg`, `SimpleGraph.cycleWeightSup_le_one`,
  `SimpleGraph.le_cycleWeightSup`, `SimpleGraph.cycleWeightSup_le_of_forall`,
  `SimpleGraph.weightedCopySum_cycleGraph_le_cycleWeightSup`,
  `SimpleGraph.weightedCopySum_cycleGraph_le_cycleWeightSup_mul_pow`,
  `SimpleGraph.inv_pow_le_cycleWeightSup`: normalization bounds, scaling, and the canonical $C_k$
  lower bound $k^{-k} \le \beta(k)$.

## References

* Zequn Lv, Ervin Győri, Zhen He, Nika Salia, Casey Tompkins, et al., *The maximum number of
  copies of an even cycle in a planar graph*, arXiv:2205.15810 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### Edge Weights and Subgraph Copy Products -/

section WeightedCopies

variable {V W : Type*}

/-- Sum of an unordered-pair weight function `w : Sym2 V → ℝ` over the edges of a finite simple
graph `G`. -/
noncomputable def totalEdgeWeight [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, w e

/-- Definitional unfolding of `SimpleGraph.totalEdgeWeight`. -/
theorem totalEdgeWeight_def [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    totalEdgeWeight G w = ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, w e := rfl

@[simp]
theorem totalEdgeWeight_bot [Finite V] (w : Sym2 V → ℝ) :
    totalEdgeWeight (⊥ : SimpleGraph V) w = 0 := by
  simp [totalEdgeWeight]

@[simp]
theorem totalEdgeWeight_zero [Finite V] (G : SimpleGraph V) :
    totalEdgeWeight G (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [totalEdgeWeight]

/-- `totalEdgeWeight G w` coincides with summing `w` over `G.edgeFinset` when `G` is decidable. -/
theorem totalEdgeWeight_eq_sum_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    totalEdgeWeight G w = ∑ e ∈ G.edgeFinset, w e := by
  classical
  rw [totalEdgeWeight_def, edgeFinset, Set.toFinite_toFinset]

/-- Predicate expressing that `w : Sym2 V → ℝ` is nonnegative on `G.edgeSet` and sums to `1`. -/
def IsProbabilityEdgeWeight [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeSet, 0 ≤ w e) ∧ totalEdgeWeight G w = 1

/-- Definitional unfolding of `SimpleGraph.IsProbabilityEdgeWeight`. -/
theorem isProbabilityEdgeWeight_def [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    IsProbabilityEdgeWeight G w = ((∀ e ∈ G.edgeSet, 0 ≤ w e) ∧ totalEdgeWeight G w = 1) := rfl

@[simp, grind =]
theorem isProbabilityEdgeWeight_iff [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ} :
    IsProbabilityEdgeWeight G w ↔ (∀ e ∈ G.edgeSet, 0 ≤ w e) ∧ totalEdgeWeight G w = 1 :=
  Iff.rfl

/-- Product of `w` over the edges of a subgraph `H' : G.Subgraph`. -/
noncomputable def subgraphEdgeProd [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (H' : G.Subgraph) : ℝ :=
  ∏ e ∈ (Set.toFinite H'.edgeSet).toFinset, w e

/-- Definitional unfolding of `SimpleGraph.subgraphEdgeProd`. -/
theorem subgraphEdgeProd_def [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ) (H' : G.Subgraph) :
    subgraphEdgeProd w H' = ∏ e ∈ (Set.toFinite H'.edgeSet).toFinset, w e := rfl

@[simp]
theorem subgraphEdgeProd_bot [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ) :
    subgraphEdgeProd w (⊥ : G.Subgraph) = 1 := by
  simp [subgraphEdgeProd]

@[simp]
theorem subgraphEdgeProd_one [Finite V] {G : SimpleGraph V} (H' : G.Subgraph) :
    subgraphEdgeProd (fun _ ↦ (1 : ℝ)) H' = 1 := by
  simp [subgraphEdgeProd]

/-- Sum of `subgraphEdgeProd w H'` over all subgraphs `H'` of `G` isomorphic to `H`. -/
noncomputable def weightedCopySum [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (H : SimpleGraph W) : ℝ :=
  ∑ H' ∈ (Set.toFinite {G' : G.Subgraph | Nonempty (H ≃g G'.coe)}).toFinset,
    subgraphEdgeProd w H'

/-- Definitional unfolding of `SimpleGraph.weightedCopySum`. -/
theorem weightedCopySum_def [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (H : SimpleGraph W) :
    weightedCopySum G w H =
      ∑ H' ∈ (Set.toFinite {G' : G.Subgraph | Nonempty (H ≃g G'.coe)}).toFinset,
        subgraphEdgeProd w H' := rfl

@[simp]
theorem weightedCopySum_one [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) :
    weightedCopySum G (fun _ ↦ (1 : ℝ)) H = (G.copyCount H : ℝ) := by
  classical
  rw [weightedCopySum_def, copyCount]
  simp only [subgraphEdgeProd_one, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  rw [Set.toFinite_toFinset, Set.toFinset_card]
  exact Fintype.card_congr (Equiv.refl _)

@[simp]
theorem weightedCopySum_bot_of_ne_bot [Finite V] {H : SimpleGraph W} (hH : H ≠ ⊥)
    (w : Sym2 V → ℝ) :
    weightedCopySum (⊥ : SimpleGraph V) w H = 0 := by
  rw [weightedCopySum_def]
  have hempty : {G' : (⊥ : SimpleGraph V).Subgraph | Nonempty (H ≃g G'.coe)} = ∅ := by
    ext G'
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_nonempty_iff]
    refine ⟨fun e ↦ ?_⟩
    have hcon : H ⊑ (⊥ : SimpleGraph V) := G'.coe_isContained.trans' ⟨e.toCopy⟩
    exact free_bot hH hcon
  simp [hempty]

/-- Nonnegativity of `weightedCopySum` when `w` is nonnegative on `G.edgeSet`. -/
theorem weightedCopySum_nonneg [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (H : SimpleGraph W) :
    0 ≤ weightedCopySum G w H := by
  rw [weightedCopySum_def]
  refine Finset.sum_nonneg fun H' _ ↦ Finset.prod_nonneg fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset] at he
  exact hw e (H'.edgeSet_subset he)

/-- Extremal cycle weight supremum $\beta(k) = \sup_w \beta(w, C_k)$ over all finite orders `n`
and probability edge weightings `w` on `K_n`. -/
noncomputable def cycleWeightSup (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (w : Sym2 (Fin n) → ℝ),
    IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w ∧
      weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) = r}

/-- Definitional unfolding of `SimpleGraph.cycleWeightSup`. -/
theorem cycleWeightSup_def (k : ℕ) :
    cycleWeightSup k =
      sSup {r : ℝ | ∃ (n : ℕ) (w : Sym2 (Fin n) → ℝ),
        IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w ∧
          weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) = r} := rfl

private lemma cycleGraph_card_edgeFinset {k : ℕ} (hk : 3 ≤ k) :
    (Set.toFinite (cycleGraph k).edgeSet).toFinset.card = k := by
  classical
  rw [Set.toFinite_toFinset, Set.toFinset_card, (cycleGraph k).card_edgeSet]
  have hsum := (cycleGraph k).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin k, (cycleGraph k).degree v = 2 := by
    intro v
    obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    subst hm
    exact cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma subgraph_iso_cycleGraph_card_edges [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) {H' : G.Subgraph} (hiso : Nonempty (cycleGraph k ≃g H'.coe)) :
    (Set.toFinite H'.edgeSet).toFinset.card = k := by
  classical
  obtain ⟨e⟩ := hiso
  have heq : (Set.toFinite H'.edgeSet).toFinset.card =
      (Set.toFinite (cycleGraph k).edgeSet).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card, ← Set.ncard_eq_toFinset_card, Set.ncard_def, Set.ncard_def]
    symm
    let f : (cycleGraph k).edgeSet ≃ H'.edgeSet :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map Subtype.val (e.mapEdgeSet ⟨x, hx⟩).val, by
          rw [← H'.image_coe_edgeSet_coe]
          exact ⟨_, (e.mapEdgeSet ⟨x, hx⟩).property, rfl⟩⟩
        invFun := fun ⟨y, hy⟩ ↦ by
          have hy' : y ∈ Sym2.map Subtype.val '' H'.coe.edgeSet := by
            rwa [H'.image_coe_edgeSet_coe]
          let x' : H'.coe.edgeSet := ⟨Classical.choose hy', (Classical.choose_spec hy').1⟩
          exact ⟨(e.mapEdgeSet.symm x').val, (e.mapEdgeSet.symm x').property⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext
          have hy' : Sym2.map Subtype.val (e.mapEdgeSet ⟨x, hx⟩).val ∈
              Sym2.map Subtype.val '' H'.coe.edgeSet :=
            ⟨_, (e.mapEdgeSet ⟨x, hx⟩).property, rfl⟩
          have hspec := Classical.choose_spec hy'
          have hinj : Sym2.map (Subtype.val : H'.verts → V) (Classical.choose hy') =
              Sym2.map Subtype.val (e.mapEdgeSet ⟨x, hx⟩).val := hspec.2
          have hceq : (⟨Classical.choose hy', hspec.1⟩ : H'.coe.edgeSet) = e.mapEdgeSet ⟨x, hx⟩ :=
            Subtype.ext (Sym2.map.injective Subtype.val_injective hinj)
          change (e.mapEdgeSet.symm ⟨Classical.choose hy', hspec.1⟩).val = x
          rw [hceq]
          exact congrArg Subtype.val (e.mapEdgeSet.symm_apply_apply ⟨x, hx⟩)
        right_inv := fun ⟨y, hy⟩ ↦ by
          apply Subtype.ext
          have hy' : y ∈ Sym2.map Subtype.val '' H'.coe.edgeSet := by
            rwa [H'.image_coe_edgeSet_coe]
          let x' : H'.coe.edgeSet := ⟨Classical.choose hy', (Classical.choose_spec hy').1⟩
          have hspec := Classical.choose_spec hy'
          have hmap_eq : e.mapEdgeSet ⟨(e.mapEdgeSet.symm x').val,
            (e.mapEdgeSet.symm x').property⟩ =
            x' :=
            e.mapEdgeSet.apply_symm_apply x'
          change Sym2.map Subtype.val
            (e.mapEdgeSet ⟨(e.mapEdgeSet.symm x').val, (e.mapEdgeSet.symm x').property⟩).val = y
          rw [hmap_eq]
          exact hspec.2 }
    exact Nat.card_congr f
  rw [heq, cycleGraph_card_edgeFinset hk]

private lemma mem_verts_iff_exists_mem_edgeSet_of_iso_cycleGraph {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) {H' : G.Subgraph} (hiso : Nonempty (cycleGraph k ≃g H'.coe)) (v : V) :
    v ∈ H'.verts ↔ ∃ e ∈ H'.edgeSet, v ∈ e := by
  refine ⟨fun hv ↦ ?_, fun ⟨e, he, hve⟩ ↦ ?_⟩
  · have : NeZero k := ⟨by omega⟩
    obtain ⟨e⟩ := hiso
    let i : Fin k := e.symm ⟨v, hv⟩
    have hadj : (cycleGraph k).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hk i
    have hadj' : H'.coe.Adj ⟨v, hv⟩ (e (i + 1)) := by
      have hmap := e.map_rel_iff.mpr hadj
      simpa [i] using hmap
    exact ⟨s(v, (e (i + 1)).val), hadj', Sym2.mem_mk_left _ _⟩
  · induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact H'.edge_vert he
    · exact H'.edge_vert he.symm

private lemma subgraph_edgeSet_injOn_cycleGraph [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) :
    Set.InjOn (fun H' : G.Subgraph ↦ (Set.toFinite H'.edgeSet).toFinset)
      {G' : G.Subgraph | Nonempty (cycleGraph k ≃g G'.coe)} := by
  intro H₁ h₁ H₂ h₂ hEq
  have hedge : H₁.edgeSet = H₂.edgeSet := Set.Finite.toFinset_inj.mp hEq
  refine Subgraph.ext (Set.ext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ propext ?_)
  · rw [mem_verts_iff_exists_mem_edgeSet_of_iso_cycleGraph hk h₁,
      mem_verts_iff_exists_mem_edgeSet_of_iso_cycleGraph hk h₂, hedge]
  · change s(u, v) ∈ H₁.edgeSet ↔ s(u, v) ∈ H₂.edgeSet
    rw [hedge]

private lemma sum_powersetCard_prod_le_pow {α : Type*} (E : Finset α)
    (w : α → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e) (k : ℕ) :
    ∑ T ∈ E.powersetCard k, ∏ e ∈ T, w e ≤ (∑ e ∈ E, w e) ^ k := by
  classical
  let P := Fintype.piFinset fun _ : Fin k ↦ E
  have hpow : (∑ e ∈ E, w e) ^ k = ∑ g ∈ P, ∏ i : Fin k, w (g i) := by
    rw [Finset.sum_pow']
  let φ : {T : Finset α // T ∈ E.powersetCard k} → (Fin k → α) := fun T i ↦
    ((T.val.equivFinOfCardEq (Finset.mem_powersetCard.mp T.property).2).symm i).val
  have hinj : Injective φ := by
    rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ h
    apply Subtype.ext
    ext x
    let h1 := (Finset.mem_powersetCard.mp hT₁).2
    let h2 := (Finset.mem_powersetCard.mp hT₂).2
    constructor
    · intro hx
      let i := T₁.equivFinOfCardEq h1 ⟨x, hx⟩
      have hi : φ ⟨T₁, hT₁⟩ i = x := by simp [φ, i]
      have hi2 := congrFun h i
      rw [hi] at hi2
      rw [hi2]
      exact ((T₂.equivFinOfCardEq h2).symm i).property
    · intro hx
      let i := T₂.equivFinOfCardEq h2 ⟨x, hx⟩
      have hi : φ ⟨T₂, hT₂⟩ i = x := by simp [φ, i]
      have hi1 := congrFun h i
      rw [hi] at hi1
      rw [← hi1]
      exact ((T₁.equivFinOfCardEq h1).symm i).property
  have hmemP : ∀ T : {T : Finset α // T ∈ E.powersetCard k}, φ T ∈ P := by
    rintro ⟨T, hT⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact (Finset.mem_powersetCard.mp hT).1 ((T.equivFinOfCardEq _).symm i).property
  have hprod : ∀ T : {T : Finset α // T ∈ E.powersetCard k},
      ∏ i : Fin k, w (φ T i) = ∏ e ∈ T.val, w e := by
    rintro ⟨T, hT⟩
    let hcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    refine Finset.prod_bij (fun i _ ↦ ((T.equivFinOfCardEq hcard).symm i).val)
      (fun i _ ↦ ((T.equivFinOfCardEq hcard).symm i).property)
      (fun _ _ _ _ h ↦ (T.equivFinOfCardEq hcard).symm.injective (Subtype.ext h))
      (fun e he ↦ ⟨T.equivFinOfCardEq hcard ⟨e, he⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  have hlhs : ∑ T ∈ E.powersetCard k, ∏ e ∈ T, w e =
      ∑ T : {T : Finset α // T ∈ E.powersetCard k}, ∏ i : Fin k, w (φ T i) := by
    rw [← Finset.sum_attach (E.powersetCard k) (fun T ↦ ∏ e ∈ T, w e)]
    exact Finset.sum_congr rfl fun T _ ↦ (hprod T).symm
  rw [hpow, hlhs]
  calc
    ∑ T : {T : Finset α // T ∈ E.powersetCard k}, ∏ i : Fin k, w (φ T i)
      = ∑ g ∈ (Finset.univ : Finset {T : Finset α // T ∈ E.powersetCard k}).image φ,
          ∏ i : Fin k, w (g i) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    _ ≤ ∑ g ∈ P, ∏ i : Fin k, w (g i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g hg ↦ by
            rcases Finset.mem_image.mp hg with ⟨T, _, rfl⟩; exact hmemP T)
            fun g hg _ ↦ Finset.prod_nonneg fun i _ ↦
              hw _ ((Fintype.mem_piFinset.mp hg) i)

/-- Upper bound `weightedCopySum G w (cycleGraph k) ≤ (totalEdgeWeight G w) ^ k` for nonnegative `w`
and `3 ≤ k`. -/
theorem weightedCopySum_cycleGraph_le_pow [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {k : ℕ} (hk : 3 ≤ k) :
    weightedCopySum G w (cycleGraph k) ≤ (totalEdgeWeight G w) ^ k := by
  classical
  rw [weightedCopySum_def, totalEdgeWeight_def]
  let S := (Set.toFinite {G' : G.Subgraph | Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
  let E := (Set.toFinite G.edgeSet).toFinset
  have hinj : Set.InjOn (fun H' : G.Subgraph ↦ (Set.toFinite H'.edgeSet).toFinset) S := by
    intro H₁ h₁ H₂ h₂
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at h₁ h₂
    exact subgraph_edgeSet_injOn_cycleGraph hk h₁ h₂
  have himg : S.image (fun H' : G.Subgraph ↦ (Set.toFinite H'.edgeSet).toFinset) ⊆
      E.powersetCard k := by
    intro T hT
    rw [Finset.mem_image] at hT
    rcases hT with ⟨H', hH', rfl⟩
    rw [Set.Finite.mem_toFinset] at hH'
    rw [Finset.mem_powersetCard]
    refine ⟨?_, subgraph_iso_cycleGraph_card_edges hk hH'⟩
    intro e he
    rw [Set.Finite.mem_toFinset] at he ⊢
    exact H'.edgeSet_subset he
  calc
    ∑ H' ∈ S, subgraphEdgeProd w H'
      = ∑ T ∈ S.image (fun H' : G.Subgraph ↦ (Set.toFinite H'.edgeSet).toFinset),
          ∏ e ∈ T, w e := by
          rw [Finset.sum_image (fun H₁ h₁ H₂ h₂ ↦ hinj h₁ h₂)]
          rfl
    _ ≤ ∑ T ∈ E.powersetCard k, ∏ e ∈ T, w e :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun T hT _ ↦
            Finset.prod_nonneg fun e he ↦ hw e (by
              have heE := (Finset.mem_powersetCard.mp hT).1 he
              rwa [Set.Finite.mem_toFinset] at heE)
    _ ≤ (∑ e ∈ E, w e) ^ k := sum_powersetCard_prod_le_pow E w (fun e he ↦ by
          rw [Set.Finite.mem_toFinset] at he; exact hw e he) k

/-- For any probability edge weighting `w` on `G` and `k ≥ 3`,
`weightedCopySum G w (cycleGraph k) ≤ 1`. -/
theorem weightedCopySum_cycleGraph_le_one [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : IsProbabilityEdgeWeight G w) {k : ℕ} (hk : 3 ≤ k) :
    weightedCopySum G w (cycleGraph k) ≤ 1 := by
  have h := weightedCopySum_cycleGraph_le_pow hw.1 hk
  rwa [hw.2, one_pow] at h

private lemma exists_isProbabilityEdgeWeight_fin_two :
    ∃ w : Sym2 (Fin 2) → ℝ, IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin 2)) w := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, ?_⟩
  rw [totalEdgeWeight_eq_sum_edgeFinset, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  norm_num

private lemma bddAbove_cycleWeightSupSet {k : ℕ} (hk : 3 ≤ k) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (w : Sym2 (Fin n) → ℝ),
      IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w ∧
        weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) = r} :=
  ⟨1, by rintro _ ⟨_, _, hw, rfl⟩; exact weightedCopySum_cycleGraph_le_one hw hk⟩

/-- For `k ≥ 3`, `0 ≤ cycleWeightSup k`. -/
theorem cycleWeightSup_nonneg {k : ℕ} (hk : 3 ≤ k) : 0 ≤ cycleWeightSup k := by
  obtain ⟨w, hw⟩ := exists_isProbabilityEdgeWeight_fin_two
  have hle : weightedCopySum (⊤ : SimpleGraph (Fin 2)) w (cycleGraph k) ≤ cycleWeightSup k :=
    le_csSup (bddAbove_cycleWeightSupSet hk) ⟨2, w, hw, rfl⟩
  exact (weightedCopySum_nonneg hw.1 _).trans hle

/-- For `k ≥ 3`, `cycleWeightSup k ≤ 1`. -/
theorem cycleWeightSup_le_one {k : ℕ} (hk : 3 ≤ k) : cycleWeightSup k ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_isProbabilityEdgeWeight_fin_two
  refine csSup_le ⟨_, 2, w, hw, rfl⟩ ?_
  rintro _ ⟨_, _, hw', rfl⟩
  exact weightedCopySum_cycleGraph_le_one hw' hk

/-- Every probability edge weighting `w` on `K_n` satisfies
`weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) ≤ cycleWeightSup k` (`3 ≤ k`). -/
theorem le_cycleWeightSup {k n : ℕ} (hk : 3 ≤ k) {w : Sym2 (Fin n) → ℝ}
    (hw : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w) :
    weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) ≤ cycleWeightSup k :=
  le_csSup (bddAbove_cycleWeightSupSet hk) ⟨n, w, hw, rfl⟩

/-- Upper-bound principle for `cycleWeightSup k`: if every probability edge weighting `w` on
every `K_n` has `weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) ≤ b`, then
`cycleWeightSup k ≤ b`. -/
theorem cycleWeightSup_le_of_forall {k : ℕ} {b : ℝ}
    (hb : ∀ (n : ℕ) (w : Sym2 (Fin n) → ℝ),
      IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w →
        weightedCopySum (⊤ : SimpleGraph (Fin n)) w (cycleGraph k) ≤ b) :
    cycleWeightSup k ≤ b := by
  obtain ⟨w, hw⟩ := exists_isProbabilityEdgeWeight_fin_two
  refine csSup_le ⟨_, 2, w, hw, rfl⟩ ?_
  rintro _ ⟨n, w', hw', rfl⟩
  exact hb n w' hw'

/-- Universal upper bound: for any finite graph `G` on an arbitrary vertex type `V`, any
probability edge weight `w` on `G`, and `k ≥ 3`,
`weightedCopySum G w (cycleGraph k) ≤ cycleWeightSup k`. -/
theorem weightedCopySum_cycleGraph_le_cycleWeightSup [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : IsProbabilityEdgeWeight G w) {k : ℕ} (hk : 3 ≤ k) :
    weightedCopySum G w (cycleGraph k) ≤ cycleWeightSup k := by
  classical
  let n := Nat.card V
  let e : V ≃ Fin n := Finite.equivFin V
  let w' : Sym2 (Fin n) → ℝ :=
    fun s ↦ if Sym2.map e.symm s ∈ G.edgeSet then w (Sym2.map e.symm s) else 0
  have hw'_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w' := by
    refine ⟨fun s _ ↦ ?_, ?_⟩
    · dsimp [w']; split_ifs with hs
      · exact hw.1 _ hs
      · exact le_rfl
    · rw [totalEdgeWeight_def]
      have hsub : (Set.toFinite (G.map e.toEmbedding).edgeSet).toFinset ⊆
          (Set.toFinite (⊤ : SimpleGraph (Fin n)).edgeSet).toFinset := by
        intro s hs
        rw [Set.Finite.mem_toFinset] at hs ⊢
        exact edgeSet_mono le_top hs
      rw [← Finset.sum_subset hsub (fun s _ hns ↦ by
        dsimp [w']
        have hnot : Sym2.map e.symm s ∉ G.edgeSet := fun hmem ↦ hns <| by
          rw [Set.Finite.mem_toFinset, edgeSet_map]
          refine ⟨Sym2.map e.symm s, hmem, ?_⟩
          rw [Embedding.sym2Map_apply, Sym2.map_map]
          simp
        simp [hnot])]
      rw [← hw.2, totalEdgeWeight_def]
      symm
      refine Finset.sum_bij (fun x _ ↦ Sym2.map e x)
        (fun x hx ↦ by
          rw [Set.Finite.mem_toFinset] at hx ⊢
          rw [edgeSet_map]
          exact ⟨x, hx, rfl⟩)
        (fun x₁ x₂ _ _ h ↦ Sym2.map.injective e.injective h)
        (fun y hy ↦ by
          rw [Set.Finite.mem_toFinset, edgeSet_map] at hy
          rcases hy with ⟨x, hx, rfl⟩
          exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx, rfl⟩)
        (fun x hx ↦ by
          rw [Set.Finite.mem_toFinset] at hx
          have hback : Sym2.map e.symm (Sym2.map e x) = x := by rw [Sym2.map_map]; simp
          simp [w', hback, hx])
  let fTop : G →g (⊤ : SimpleGraph (Fin n)) :=
    { toFun := e
      map_rel' := fun {_ _} h ↦ e.injective.ne (G.ne_of_adj h) }
  have hfTop_inj : Injective fTop := e.injective
  let mapSG : G.Subgraph → (⊤ : SimpleGraph (Fin n)).Subgraph := Subgraph.map fTop
  let SG_G := (Set.toFinite {G' : G.Subgraph | Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
  let SG_top := (Set.toFinite
    {G' : (⊤ : SimpleGraph (Fin n)).Subgraph | Nonempty (cycleGraph k ≃g G'.coe)}).toFinset
  have hmemSG : ∀ H' ∈ SG_G, mapSG H' ∈ SG_top := fun H' hH' ↦ by
    rw [Set.Finite.mem_toFinset] at hH' ⊢
    obtain ⟨φ⟩ := hH'
    let isoMap : H'.coe ≃g (H'.map fTop).coe :=
      { toEquiv := Equiv.Set.image fTop H'.verts hfTop_inj
        map_rel_iff' := fun {a b} ↦ by
          simp only [Subgraph.coe_adj, Subgraph.map_adj]
          constructor
          · rintro ⟨x, y, hxy, hx, hy⟩
            have hax : x = a.val := hfTop_inj hx
            have hby : y = b.val := hfTop_inj hy
            rwa [← hax, ← hby]
          · intro hxy; exact ⟨a.val, b.val, hxy, rfl, rfl⟩ }
    exact ⟨isoMap.comp φ⟩
  have hinjSG : Set.InjOn mapSG SG_G := by
    intro H₁ _ H₂ _ hEq
    refine Subgraph.ext (Set.ext fun v ↦ ?_) (funext fun u ↦ funext fun v ↦ propext ?_)
    · have := congrArg Subgraph.verts hEq
      have h1 : fTop v ∈ (H₁.map fTop).verts ↔ v ∈ H₁.verts := by
        simp [Subgraph.map_verts, hfTop_inj.mem_set_image]
      have h2 : fTop v ∈ (H₂.map fTop).verts ↔ v ∈ H₂.verts := by
        simp [Subgraph.map_verts, hfTop_inj.mem_set_image]
      rw [← h1, ← h2, this]
    · have := congrArg
        (fun H' : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ H'.Adj (fTop u) (fTop v)) hEq
      have h1 : (H₁.map fTop).Adj (fTop u) (fTop v) ↔ H₁.Adj u v := by
        simp [Subgraph.map_adj, Relation.Map, hfTop_inj.eq_iff]
      have h2 : (H₂.map fTop).Adj (fTop u) (fTop v) ↔ H₂.Adj u v := by
        simp [Subgraph.map_adj, Relation.Map, hfTop_inj.eq_iff]
      rw [← h1, ← h2, this]
  have hprodSG : ∀ H' : G.Subgraph, subgraphEdgeProd w H' = subgraphEdgeProd w' (mapSG H') := by
    intro H'
    rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
    refine Finset.prod_bij (fun x _ ↦ Sym2.map e x)
      (fun x hx ↦ by
        rw [Set.Finite.mem_toFinset] at hx ⊢
        dsimp [mapSG]
        rw [Subgraph.edgeSet_map]
        exact ⟨x, hx, rfl⟩)
      (fun x₁ x₂ _ _ h ↦ Sym2.map.injective e.injective h)
      (fun y hy ↦ by
        rw [Set.Finite.mem_toFinset] at hy
        dsimp [mapSG] at hy
        rw [Subgraph.edgeSet_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx, rfl⟩)
      (fun x hx ↦ by
        rw [Set.Finite.mem_toFinset] at hx
        have hback : Sym2.map e.symm (Sym2.map e x) = x := by rw [Sym2.map_map]; simp
        simp [w', hback, H'.edgeSet_subset hx])
  have hle_top : weightedCopySum G w (cycleGraph k) ≤
      weightedCopySum (⊤ : SimpleGraph (Fin n)) w' (cycleGraph k) := by
    rw [weightedCopySum_def, weightedCopySum_def]
    calc
      ∑ H' ∈ SG_G, subgraphEdgeProd w H'
        = ∑ H'' ∈ SG_G.image mapSG, subgraphEdgeProd w' H'' := by
          rw [Finset.sum_image (fun H₁ h₁ H₂ h₂ ↦ hinjSG h₁ h₂)]
          refine Finset.sum_congr rfl fun H' _ ↦ hprodSG H'
      _ ≤ ∑ H'' ∈ SG_top, subgraphEdgeProd w' H'' :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun H'' hH'' ↦ by
            rcases Finset.mem_image.mp hH'' with ⟨H', _, rfl⟩; exact hmemSG H' ‹_›)
            fun H'' _ _ ↦ Finset.prod_nonneg fun s hs ↦ by
              rw [Set.Finite.mem_toFinset] at hs
              exact hw'_prob.1 s (H''.edgeSet_subset hs)
  exact hle_top.trans (le_csSup (bddAbove_cycleWeightSupSet hk) ⟨n, w', hw'_prob, rfl⟩)

/-- Scaling upper bound for arbitrary nonnegative edge weights `w` and `k ≥ 3`:
`weightedCopySum G w (cycleGraph k) ≤ cycleWeightSup k * (totalEdgeWeight G w) ^ k`. -/
theorem weightedCopySum_cycleGraph_le_cycleWeightSup_mul_pow [Finite V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {k : ℕ} (hk : 3 ≤ k) :
    weightedCopySum G w (cycleGraph k) ≤ cycleWeightSup k * (totalEdgeWeight G w) ^ k := by
  set S := totalEdgeWeight G w
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun e he ↦ by
    rw [Set.Finite.mem_toFinset] at he; exact hw e he
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hzero : ∀ e ∈ G.edgeSet, w e = 0 := fun e he ↦ by
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' ↦ by
        rw [Set.Finite.mem_toFinset] at he'; exact hw e' he').mp hS0.symm
      exact hsum e ((Set.Finite.mem_toFinset _).mpr he)
    have hsum0 : weightedCopySum G w (cycleGraph k) = 0 := by
      rw [weightedCopySum_def]
      refine Finset.sum_eq_zero fun H' hH' ↦ ?_
      rw [Set.Finite.mem_toFinset] at hH'
      have hcard := subgraph_iso_cycleGraph_card_edges hk hH'
      obtain ⟨e₀, he₀⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Set.toFinite H'.edgeSet).toFinset.card)
      rw [subgraphEdgeProd_def]
      refine Finset.prod_eq_zero he₀ (hzero e₀ ?_)
      rw [Set.Finite.mem_toFinset] at he₀
      exact H'.edgeSet_subset he₀
    rw [hsum0, ← hS0, zero_pow (by omega), mul_zero]
  · let w₁ : Sym2 V → ℝ := fun e ↦ w e / S
    have hw₁ : IsProbabilityEdgeWeight G w₁ := by
      refine ⟨fun e he ↦ div_nonneg (hw e he) hS_nonneg, ?_⟩
      rw [totalEdgeWeight_def]
      simp only [w₁, ← Finset.sum_div, ← totalEdgeWeight_def]
      exact div_self hS_pos.ne'
    have hscale : weightedCopySum G w (cycleGraph k) =
        S ^ k * weightedCopySum G w₁ (cycleGraph k) := by
      rw [weightedCopySum_def, weightedCopySum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H' hH' ↦ ?_
      rw [Set.Finite.mem_toFinset] at hH'
      have hcard := subgraph_iso_cycleGraph_card_edges hk hH'
      rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
      have heq : ∏ e ∈ (Set.toFinite H'.edgeSet).toFinset, w e =
          ∏ e ∈ (Set.toFinite H'.edgeSet).toFinset, (S * w₁ e) :=
        Finset.prod_congr rfl fun e _ ↦ (mul_div_cancel₀ (w e) hS_pos.ne').symm
      rw [heq, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hscale, mul_comm (cycleWeightSup k)]
    exact mul_le_mul_of_nonneg_left (weightedCopySum_cycleGraph_le_cycleWeightSup hw₁ hk)
      (pow_nonneg hS_nonneg k)

/-- Lower bound $k^{-k} \le \beta(k)$ (`3 ≤ k`), attained by placing weight `1 / k` on each edge
of a single `k`-cycle inside `K_k`. -/
theorem inv_pow_le_cycleWeightSup {k : ℕ} (hk : 3 ≤ k) :
    1 / (k : ℝ) ^ k ≤ cycleWeightSup k := by
  classical
  let C : SimpleGraph (Fin k) := cycleGraph k
  let w : Sym2 (Fin k) → ℝ := fun e ↦ if e ∈ C.edgeSet then 1 / (k : ℝ) else 0
  have hkpos : (0 : ℝ) < k := by positivity
  have hcard : (Set.toFinite C.edgeSet).toFinset.card = k := cycleGraph_card_edgeFinset hk
  have hw_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin k)) w := by
    refine ⟨fun e _ ↦ by dsimp [w]; split_ifs <;> positivity, ?_⟩
    rw [totalEdgeWeight_def]
    have hsub : (Set.toFinite C.edgeSet).toFinset ⊆
        (Set.toFinite (⊤ : SimpleGraph (Fin k)).edgeSet).toFinset := by
      intro e he; rw [Set.Finite.mem_toFinset] at he ⊢; exact edgeSet_mono le_top he
    rw [← Finset.sum_subset hsub (fun e _ hne ↦ by
      rw [Set.Finite.mem_toFinset] at hne; simp [w, hne])]
    have hconst : ∑ e ∈ (Set.toFinite C.edgeSet).toFinset, w e =
        ∑ _e ∈ (Set.toFinite C.edgeSet).toFinset, (1 / (k : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [Set.Finite.mem_toFinset] at he; simp [w, he]
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div_cancel hkpos.ne']
  let H₀ : (⊤ : SimpleGraph (Fin k)).Subgraph :=
    { verts := Set.univ
      Adj := C.Adj
      adj_sub := fun h ↦ C.ne_of_adj h
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := C.symm }
  have hiso : C ≃g H₀.coe :=
    { toEquiv := (Equiv.Set.univ (Fin k)).symm
      map_rel_iff' := Iff.rfl }
  have hmem : H₀ ∈ (Set.toFinite
      {G' : (⊤ : SimpleGraph (Fin k)).Subgraph | Nonempty (C ≃g G'.coe)}).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hiso⟩
  have hedgeH₀ : H₀.edgeSet = C.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v => rfl
  have hprod : subgraphEdgeProd w H₀ = 1 / (k : ℝ) ^ k := by
    rw [subgraphEdgeProd_def]
    have hfin_eq : (Set.toFinite H₀.edgeSet).toFinset = (Set.toFinite C.edgeSet).toFinset :=
      Set.Finite.toFinset_inj.mpr hedgeH₀
    rw [hfin_eq]
    have hconst : ∏ e ∈ (Set.toFinite C.edgeSet).toFinset, w e =
        ∏ _e ∈ (Set.toFinite C.edgeSet).toFinset, (1 / (k : ℝ)) :=
      Finset.prod_congr rfl fun e he ↦ by
        rw [Set.Finite.mem_toFinset] at he; simp [w, he]
    rw [hconst, Finset.prod_const, hcard, one_div_pow]
  have hsingle : subgraphEdgeProd w H₀ ≤
      weightedCopySum (⊤ : SimpleGraph (Fin k)) w C := by
    rw [weightedCopySum_def]
    exact Finset.single_le_sum (fun G' _ ↦ Finset.prod_nonneg fun e _ ↦ by
      dsimp [w]; split_ifs <;> positivity) hmem
  have hsup : weightedCopySum (⊤ : SimpleGraph (Fin k)) w C ≤ cycleWeightSup k :=
    le_csSup (bddAbove_cycleWeightSupSet hk) ⟨k, w, hw_prob, rfl⟩
  exact hprod ▸ hsingle.trans hsup

end WeightedCopies

end SimpleGraph
