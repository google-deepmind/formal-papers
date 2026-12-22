/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Total Matching Counts and the Square-Root Degree Bound

Sum, component, and edge/vertex-deletion recurrences for `SimpleGraph.hosoyaIndex` (total matching
counts `M(G) = #G.matchingFinsets`), the square-root degree potential
(`SimpleGraph.matchingPotential`), the scalar edge-branching inequality
(`SimpleGraph.two_rpow_neg_matchingBranchAlpha_add_le_one`), and the sharp upper bound
`M(G) ≤ 2 ^ ((1 / 2) * ∑ z, √(G.degree z))`
(`SimpleGraph.hosoyaIndex_le_two_rpow_matchingPotential`,
`SimpleGraph.logb_two_hosoyaIndex_le_matchingPotential`), together with exact sharpness on
`1`-regular graphs (including `K_2`) and strictness on `C_3`.

## Main declarations

- `SimpleGraph.hosoyaIndex_eq_sum_edgeMatchingCount`, `SimpleGraph.hosoyaIndex_bot`,
  `SimpleGraph.hosoyaIndex_mono`, `SimpleGraph.hosoyaIndex_sum`,
  `SimpleGraph.hosoyaIndex_eq_prod_connectedComponent`,
  `SimpleGraph.hosoyaIndex_eq_deleteEdges_add_induce`,
  `SimpleGraph.hosoyaIndex_eq_induce_add_sum_neighbors`
- `SimpleGraph.matchingPotential`, `SimpleGraph.matchingBranchAlpha`,
  `SimpleGraph.matchingBranchBeta`, `SimpleGraph.two_rpow_neg_matchingBranchAlpha_add_le_one`
- `SimpleGraph.hosoyaIndex_le_two_rpow_matchingPotential`,
  `SimpleGraph.logb_two_hosoyaIndex_le_matchingPotential`
- `SimpleGraph.matchingPotential_top_fin_two`,
  `SimpleGraph.hosoyaIndex_eq_two_rpow_matchingPotential_of_isRegularOfDegree_one`,
  `SimpleGraph.hosoyaIndex_cycleGraph_three`,
  `SimpleGraph.hosoyaIndex_lt_two_rpow_matchingPotential_cycleGraph_three`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Total Matching Set, Count, and Recurrences -/

section TotalMatchingCount

variable {V W : Type*}

/-- The total matching count equals the sum of `ℓ`-edge matching counts over
`ℓ ∈ range (Fintype.card V / 2 + 1)`. -/
theorem hosoyaIndex_eq_sum_edgeMatchingCount [Fintype V] (G : SimpleGraph V) :
    G.hosoyaIndex =
      ∑ ℓ ∈ Finset.range (Fintype.card V / 2 + 1), G.edgeMatchingCount ℓ := by
  classical
  rw [hosoyaIndex_def]
  have hmaps : ∀ M ∈ G.matchingFinsets, #M ∈ Finset.range (Fintype.card V / 2 + 1) := by
    intro M hM; rw [Finset.mem_range]; by_contra hge
    have h0 := G.edgeMatchingCount_eq_zero_of_gt (by omega : Fintype.card V < 2 * #M)
    rw [edgeMatchingCount_eq_card_edgeMatchings, Finset.card_eq_zero] at h0
    exact Finset.notMem_empty M
      (h0 ▸ mem_edgeMatchings_iff.mpr ⟨(mem_matchingFinsets _ _).mp hM, rfl⟩)
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) hmaps]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [edgeMatchingCount_eq_card_edgeMatchings]; congr 1; ext M
  simp [mem_edgeMatchings_iff, isEdgeMatching_iff_isMatchingSet, mem_matchingFinsets]

private lemma hosoyaIndex_eq_sum_range_of_gt [Fintype V] (G : SimpleGraph V) {N : ℕ}
    (hN : Fintype.card V / 2 < N) :
    G.hosoyaIndex = ∑ ℓ ∈ Finset.range N, G.edgeMatchingCount ℓ := by
  rw [G.hosoyaIndex_eq_sum_edgeMatchingCount]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hℓ ↦
    G.edgeMatchingCount_eq_zero_of_gt (by simp only [Finset.mem_range] at hℓ; omega)

/-- An edgeless finite graph has exactly `1` matching (the empty matching). -/
@[simp]
theorem hosoyaIndex_bot [Fintype V] : (⊥ : SimpleGraph V).hosoyaIndex = 1 := by
  classical
  rw [hosoyaIndex_def,
    show (⊥ : SimpleGraph V).matchingFinsets = {∅} by
      ext M; simp only [mem_matchingFinsets, isMatchingSet_iff, edgeSet_bot, Set.subset_empty_iff,
        Finset.coe_eq_empty, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ by subst h; simp⟩, Finset.card_singleton]

/-- Monotonicity of `hosoyaIndex` under spanning subgraph inclusion. -/
theorem hosoyaIndex_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    G.hosoyaIndex ≤ H.hosoyaIndex := by
  classical
  simp only [hosoyaIndex_def]
  exact Finset.card_le_card fun _ hM ↦
    (mem_matchingFinsets _ _).mpr (((mem_matchingFinsets _ _).mp hM).of_le h)

private lemma isMatchingSet_map_emb {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    H.IsMatchingSet ((M.map f.sym2Map : Finset (Sym2 W)) : Set (Sym2 W)) := by
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
    have hadj := hM.1 (Finset.mem_coe.mpr ha)
    induction a using Sym2.ind with | _ x y => exact hf x y hadj
  · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
    exact Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hw₁; obtain ⟨u₂, hu₂, heq⟩ := Sym2.mem_map.mp hw₂
      exact Set.disjoint_left.mp (hM.2 ha₁ ha₂ fun h ↦ hne (congrArg _ h)) hu₁
        (f.injective heq ▸ hu₂)

private lemma isMatchingSet_preimage_emb {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ u v, H.Adj (f u) (f v) → G.Adj u v) {M : Finset (Sym2 W)}
    (hM : H.IsMatchingSet (M : Set (Sym2 W))) :
    G.IsMatchingSet ((M.preimage f.sym2Map f.sym2Map.injective.injOn : Finset (Sym2 V)) :
      Set (Sym2 V)) := by
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
  · have hadj := hM.1 (Finset.mem_coe.mpr (Finset.mem_preimage.mp (Finset.mem_coe.mp he)))
    induction e using Sym2.ind with | _ a b => exact hf a b hadj
  · exact Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
      Set.disjoint_left.mp (hM.2 (Finset.mem_preimage.mp (Finset.mem_coe.mp h₁))
        (Finset.mem_preimage.mp (Finset.mem_coe.mp h₂)) fun h ↦ hne (f.sym2Map.injective h))
        (Sym2.mem_map.mpr ⟨u, hu₁, rfl⟩) (Sym2.mem_map.mpr ⟨u, hu₂, rfl⟩)

private lemma map_preimage_subtype_sym2 {P : V → Prop} {M : Finset (Sym2 V)}
    (hP : ∀ e ∈ M, ∀ x ∈ e, P x) :
    (M.preimage (Function.Embedding.subtype P).sym2Map
        (Function.Embedding.subtype P).sym2Map.injective.injOn).map
      (Function.Embedding.subtype P).sym2Map = M := by
  classical
  ext e; simp only [Finset.mem_map, Finset.mem_preimage]
  refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun he ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
    exact ⟨s(⟨a, hP _ he a (Sym2.mem_mk_left a b)⟩, ⟨b, hP _ he b (Sym2.mem_mk_right a b)⟩),
      he, rfl⟩

/-- Multiplicativity of `hosoyaIndex` under disjoint union `G ⊕g H`. -/
theorem hosoyaIndex_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).hosoyaIndex = G.hosoyaIndex * H.hosoyaIndex := by
  let N := Fintype.card V + Fintype.card W + 1
  have hN : Fintype.card (V ⊕ W) / 2 < N := by rw [Fintype.card_sum]; omega
  rw [hosoyaIndex_eq_sum_range_of_gt (G ⊕g H) hN,
    hosoyaIndex_eq_sum_range_of_gt G (N := N) (by dsimp [N]; omega),
    hosoyaIndex_eq_sum_range_of_gt H (N := N) (by dsimp [N]; omega),
    Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [edgeMatchingCount_sum]
  calc ∑ ℓ ∈ Finset.range N, ∑ i ∈ Finset.range (ℓ + 1),
        G.edgeMatchingCount i * H.edgeMatchingCount (ℓ - i)
      = ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.1 + p.2 < N),
          G.edgeMatchingCount p.1 * H.edgeMatchingCount p.2 := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2))
          (fun p hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
            obtain ⟨h1, h2⟩ := Prod.mk.inj heq
            exact Sigma.ext (by omega) (heq_of_eq h1))
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
            exact ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
              Prod.ext rfl (by simp)⟩)
          (fun _ _ ↦ rfl)
    _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          G.edgeMatchingCount p.1 * H.edgeMatchingCount p.2 := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnf ↦ ?_
        simp only [Finset.mem_filter, not_and, not_lt] at hnf
        have hge : N ≤ p.1 + p.2 := hnf hp
        rcases (by dsimp [N] at hge; omega : Fintype.card V < 2 * p.1 ∨ Fintype.card W < 2 * p.2)
          with h1 | h2
        · rw [G.edgeMatchingCount_eq_zero_of_gt h1, zero_mul]
        · rw [H.edgeMatchingCount_eq_zero_of_gt h2, mul_zero]

/-- Connected-component factorization of `hosoyaIndex`: the total number of matchings of
a finite simple graph equals the product of the total matching counts of its connected
components. -/
theorem hosoyaIndex_eq_prod_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.hosoyaIndex = ∏ c : G.ConnectedComponent, (G.induce c.supp).hosoyaIndex := by
  classical
  simp_rw [hosoyaIndex_def]; rw [← Fintype.card_piFinset]
  let subE (c : G.ConnectedComponent) : Sym2 c.supp ↪ Sym2 V :=
    (Function.Embedding.subtype (· ∈ c.supp)).sym2Map
  refine Finset.card_bij (fun M _ c ↦ M.preimage (subE c) (subE c).injective.injOn) ?_ ?_ ?_
  · exact fun M hM ↦ Fintype.mem_piFinset.mpr fun c ↦ (mem_matchingFinsets _ _).mpr
      (isMatchingSet_preimage_emb (.subtype (· ∈ c.supp)) (fun _ _ h ↦ h)
        ((mem_matchingFinsets _ _).mp hM))
  · intro M₁ hM₁ M₂ hM₂ heq; ext e
    induction e using Sym2.ind with | _ a b =>
      have hdir : ∀ N₁ N₂ : Finset (Sym2 V), G.IsMatchingSet (N₁ : Set (Sym2 V)) →
          (∀ c, N₁.preimage (subE c) (subE c).injective.injOn =
            N₂.preimage (subE c) (subE c).injective.injOn) → s(a, b) ∈ N₁ → s(a, b) ∈ N₂ := by
        intro N₁ N₂ hN₁ hEq hme; let c := G.connectedComponentMk a
        have ha : a ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
        have hb : b ∈ c.supp := (c.mem_supp_congr_adj (hN₁.1 (Finset.mem_coe.mpr hme))).mp ha
        have hpre : s((⟨a, ha⟩ : c.supp), ⟨b, hb⟩) ∈
            N₁.preimage (subE c) (subE c).injective.injOn := Finset.mem_preimage.mpr hme
        rw [hEq c] at hpre; exact (Finset.mem_preimage (f := subE c)).mp hpre
      exact ⟨hdir M₁ M₂ ((mem_matchingFinsets _ _).mp hM₁) (congrFun heq),
        hdir M₂ M₁ ((mem_matchingFinsets _ _).mp hM₂) fun c ↦ (congrFun heq c).symm⟩
  · intro f hf; have hfc := Fintype.mem_piFinset.mp hf
    let M : Finset (Sym2 V) := Finset.univ.biUnion fun c : G.ConnectedComponent ↦ (f c).map (subE c)
    refine ⟨M, (mem_matchingFinsets _ _).mpr ⟨fun _ he ↦ ?_, fun _ h₁ _ h₂ hne ↦ ?_⟩, ?_⟩
    · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
      exact (isMatchingSet_map_emb (.subtype (· ∈ c.supp)) (fun _ _ h ↦ h)
        ((mem_matchingFinsets _ _).mp (hfc c))).1 hc
    · obtain ⟨c₁, _, hc₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h₁)
      obtain ⟨c₂, _, hc₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp h₂)
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hc₁; obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp hc₂
      refine Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
      obtain ⟨y₁, hy₁, rfl⟩ := Sym2.mem_map.mp hx₁; obtain ⟨y₂, hy₂, hxy⟩ := Sym2.mem_map.mp hx₂
      have hxy' : y₂.val = y₁.val := hxy
      obtain rfl : c₁ = c₂ := by
        rw [← (c₁.mem_supp_iff y₁.val).mp y₁.property, ←
            (c₂.mem_supp_iff y₂.val).mp y₂.property, hxy']
      exact Set.disjoint_left.mp (((mem_matchingFinsets _ _).mp (hfc c₁)).2 ha₁ ha₂
        fun h ↦ hne (congrArg _ h)) hy₁ (Subtype.ext hxy' ▸ hy₂)
    · funext c; ext e
      simp only [M, Finset.mem_preimage, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map]
      refine ⟨fun ⟨c', e', he', heq⟩ ↦ ?_, fun he ↦ ⟨c, e, he, rfl⟩⟩
      induction e using Sym2.ind with | _ a b =>
      induction e' using Sym2.ind with | _ a' b' =>
        have heq' : s(a'.val, b'.val) = s(a.val, b.val) := heq
        obtain rfl : c' = c := by
          rcases Sym2.eq_iff.mp heq' with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [← (c'.mem_supp_iff a'.val).mp a'.property, ←
              (c.mem_supp_iff a.val).mp a.property, ha]
          · rw [← (c'.mem_supp_iff a'.val).mp a'.property, ←
              (c.mem_supp_iff b.val).mp b.property, ha]
        exact ((subE c').injective heq) ▸ he'

private lemma card_filter_notMem_matchingFinsets [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e₀ : Sym2 V) :
    #(G.matchingFinsets.filter fun M ↦ e₀ ∉ M) = (G.deleteEdges {e₀}).hosoyaIndex := by
  classical rw [hosoyaIndex_def]; congr 1; ext M
  simp only [Finset.mem_filter, mem_matchingFinsets, isMatchingSet_iff, edgeSet_deleteEdges,
    Set.subset_sdiff, Set.disjoint_singleton_right, Finset.mem_coe]; tauto

private lemma card_split_mem_matchingFinsets [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e₀ : Sym2 V) :
    G.hosoyaIndex =
      #(G.matchingFinsets.filter fun M ↦ e₀ ∉ M) + #(G.matchingFinsets.filter fun M ↦ e₀ ∈ M) := by
  classical
  rw [hosoyaIndex_def, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
  congr 1; ext M; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- Edge-deletion recurrence for `hosoyaIndex`: for any adjacent vertices `u` and `v`,
`M(G) = M(G - uv) + M(G - u - v)`. -/
theorem hosoyaIndex_eq_deleteEdges_add_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    G.hosoyaIndex =
      (G.deleteEdges {s(u, v)}).hosoyaIndex +
        (G.induce {w : V | w ≠ u ∧ w ≠ v}).hosoyaIndex := by
  classical
  let e₀ : Sym2 V := s(u, v)
  rw [card_split_mem_matchingFinsets G e₀, card_filter_notMem_matchingFinsets G e₀]; congr 1
  rw [hosoyaIndex_def]
  let inc : {w : V | w ≠ u ∧ w ≠ v} ↪ V := Function.Embedding.subtype _
  have hdisj : ∀ e', Disjoint (e₀ : Set V) (inc.sym2Map e' : Set V) := fun e' ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨y, _, rfl⟩ :=
          Sym2.mem_map.mp hx₂; exact (Sym2.mem_iff.mp hx₁).elim y.property.1 y.property.2
  refine (Finset.card_bij (fun N _ ↦ insert e₀ (N.map inc.sym2Map)) ?_ ?_ ?_).symm
  · intro N hN
    have hmap := isMatchingSet_map_emb inc (fun _ _ h ↦ h) ((mem_matchingFinsets _ _).mp hN)
    refine Finset.mem_filter.mpr ⟨(mem_matchingFinsets _ _).mpr ⟨fun _ he ↦
        (Finset.mem_insert.mp (Finset.mem_coe.mp he)).elim (· ▸ huv) (hmap.1 ·),
      fun _ he₁ _ he₂ hne ↦ ?_⟩, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | h₁ <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | h₂
    · exact (hne rfl).elim
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h₂; exact hdisj e'
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h₁; exact (hdisj e').symm
    · exact hmap.2 h₁ h₂ hne
  · intro N₁ _ N₂ _ heq
    have hnm : ∀ N : Finset (Sym2 {w : V | w ≠ u ∧ w ≠ v}), e₀ ∉ N.map inc.sym2Map :=
      fun N hm ↦ by
        obtain ⟨e', _, he'⟩ := Finset.mem_map.mp hm
        exact Set.disjoint_left.mp (hdisj e') (Sym2.mem_mk_left u v) (he' ▸ Sym2.mem_mk_left u v)
    exact Finset.map_injective inc.sym2Map (by
      simpa [Finset.erase_insert (hnm N₁), Finset.erase_insert (hnm N₂)] using
        congrArg (fun S ↦ S.erase e₀) heq)
  · intro M hM; obtain ⟨hM_mem, he₀⟩ := Finset.mem_filter.mp hM
    have hM' := (mem_matchingFinsets _ _).mp hM_mem
    refine ⟨(M.erase e₀).preimage inc.sym2Map inc.sym2Map.injective.injOn,
      (mem_matchingFinsets _ _).mpr (isMatchingSet_preimage_emb inc (fun _ _ h ↦ h)
        (hM'.mono (Finset.coe_subset.mpr (Finset.erase_subset e₀ M)))), ?_⟩
    rw [map_preimage_subtype_sym2 fun e he x hx ↦ by
      have hd := Set.disjoint_left.mp (hM'.2 (Finset.mem_erase.mp he).2 he₀
        (Finset.mem_erase.mp he).1) hx
      exact ⟨fun h ↦ hd (h ▸ Sym2.mem_mk_left u v), fun h ↦ hd (h ▸ Sym2.mem_mk_right u v)⟩,
      Finset.insert_erase he₀]

/-- Vertex-deletion recurrence for `hosoyaIndex`: for any vertex `v`,
`M(G) = M(G - v) + ∑ u ∈ G.neighborFinset v, M(G - v - u)`. -/
theorem hosoyaIndex_eq_induce_add_sum_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.hosoyaIndex =
      (G.induce {w : V | w ≠ v}).hosoyaIndex +
        ∑ u ∈ G.neighborFinset v, (G.induce {w : V | w ≠ v ∧ w ≠ u}).hosoyaIndex := by
  classical
  let A := G.matchingFinsets.filter fun M ↦ ∀ e ∈ M, v ∉ e
  let B (u : V) := G.matchingFinsets.filter fun M ↦ s(v, u) ∈ M
  have hcov : G.matchingFinsets = A ∪ (G.neighborFinset v).biUnion B := by
    ext M; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      mem_neighborFinset]
    refine ⟨fun hM ↦ ?_, fun h ↦ h.elim And.left fun ⟨_, _, hM, _⟩ ↦ hM⟩
    by_cases hv : ∀ e ∈ M, v ∉ e
    · exact Or.inl ⟨hM, hv⟩
    · right; push Not at hv; obtain ⟨e, heM, hve⟩ := hv
      have hadj := ((mem_matchingFinsets _ _).mp hM).1 (Finset.mem_coe.mpr heM)
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, hadj, hM, heM⟩
        · exact ⟨a, hadj.symm, hM, by rwa [Sym2.eq_swap]⟩
  have hdisjA : Disjoint A ((G.neighborFinset v).biUnion B) :=
    Finset.disjoint_left.mpr fun _ hA hB ↦ by
      obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hB
      exact (Finset.mem_filter.mp hA).2 s(v, u) (Finset.mem_filter.mp hBu).2 (Sym2.mem_mk_left v u)
  have hdisjB : (G.neighborFinset v : Set V).PairwiseDisjoint B := by
    intro u₁ hu₁ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro M h₁ h₂
    have hene : s(v, u₁) ≠ s(v, u₂) := fun h ↦ (Sym2.eq_iff.mp h).elim
      (fun ⟨_, h2⟩ ↦ hne h2) (fun ⟨_, h2⟩ ↦ ((G.mem_neighborFinset v u₁).mp hu₁).ne h2.symm)
    exact Set.disjoint_left.mp (((mem_matchingFinsets _ _).mp (Finset.mem_filter.mp h₁).1).2
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hene)
      (Sym2.mem_mk_left v u₁) (Sym2.mem_mk_left v u₂)
  have hA : #A = (G.induce {w : V | w ≠ v}).hosoyaIndex := by
    rw [hosoyaIndex_def]
    let inc : {w : V | w ≠ v} ↪ V := Function.Embedding.subtype _
    refine (Finset.card_bij (fun N _ ↦ N.map inc.sym2Map)
      (fun N hN ↦ Finset.mem_filter.mpr ⟨(mem_matchingFinsets _ _).mpr
          (isMatchingSet_map_emb inc (fun _ _ h ↦ h) ((mem_matchingFinsets _ _).mp hN)),
        fun _ he hv ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he; obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hv
          exact y.property hy⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective _ h)
      (fun M hM ↦ by
        obtain ⟨hM_mem, hno⟩ := Finset.mem_filter.mp hM
        exact ⟨M.preimage inc.sym2Map inc.sym2Map.injective.injOn,
          (mem_matchingFinsets _ _).mpr (isMatchingSet_preimage_emb inc (fun _ _ h ↦ h)
            ((mem_matchingFinsets _ _).mp hM_mem)),
          map_preimage_subtype_sym2 fun e he x hx h ↦ hno e he (h ▸ hx)⟩)).symm
  have hB : ∀ u ∈ G.neighborFinset v,
      #(B u) = (G.induce {w : V | w ≠ v ∧ w ≠ u}).hosoyaIndex := fun u hu ↦ by
    have hdel := G.hosoyaIndex_eq_deleteEdges_add_induce ((G.mem_neighborFinset v u).mp hu)
    have hsp := card_split_mem_matchingFinsets G s(v, u)
    rw [card_filter_notMem_matchingFinsets] at hsp
    change #(G.matchingFinsets.filter fun M ↦ s(v, u) ∈ M) = _; omega
  rw [hosoyaIndex_def, hcov, Finset.card_union_of_disjoint hdisjA,
    Finset.card_biUnion hdisjB, hA]
  exact congrArg _ (Finset.sum_congr rfl hB)

end TotalMatchingCount

/-! ### 2. Matching Potential -/

section MatchingPotential

variable {V W : Type*}

/-- The square-root degree potential `Ψ(G) = (1 / 2) * ∑ z, √(G.degree z)` of a finite simple
graph `G`. -/
noncomputable def matchingPotential [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ z : V, Real.sqrt (Nat.card (G.neighborSet z) : ℝ)

theorem matchingPotential_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.matchingPotential = (1 / 2 : ℝ) * ∑ z : V, Real.sqrt (G.degree z : ℝ) := by
  simp only [matchingPotential]; congr 1
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

/-- The matching potential is always nonnegative. -/
theorem matchingPotential_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.matchingPotential := by
  classical rw [matchingPotential_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- An edgeless graph has matching potential `0`. -/
@[simp]
theorem matchingPotential_bot [Fintype V] : (⊥ : SimpleGraph V).matchingPotential = 0 := by
  classical rw [matchingPotential_def]; simp

/-- Isomorphic finite graphs have equal matching potentials. -/
theorem Iso.matchingPotential_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.matchingPotential = H.matchingPotential := by
  classical simp only [matchingPotential]; congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun z ↦ by
    congr 1; exact_mod_cast Nat.card_congr (e.mapNeighborSet z)

/-- Additivity of `matchingPotential` under disjoint union `G ⊕g H`. -/
theorem matchingPotential_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).matchingPotential = G.matchingPotential + H.matchingPotential := by
  classical
  simp only [matchingPotential, Fintype.sum_sum_type, mul_add]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 1
    exact_mod_cast (Nat.card_congr
      ({ toFun := fun x ↦ ⟨Sum.inl x.val, (sum_adj_inl (H := H)).mpr x.property⟩
         invFun := fun
           | ⟨Sum.inl a, hy⟩ => ⟨a, (sum_adj_inl (H := H)).mp hy⟩
           | ⟨Sum.inr _, hy⟩ => absurd hy (by simp)
         left_inv := fun _ ↦ rfl
         right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hy⟩ => absurd hy (by simp) } :
        G.neighborSet v ≃ (G ⊕g H).neighborSet (Sum.inl v))).symm
  · congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 1
    exact_mod_cast (Nat.card_congr
      ({ toFun := fun x ↦ ⟨Sum.inr x.val, (sum_adj_inr (G := G)).mpr x.property⟩
         invFun := fun
           | ⟨Sum.inr b, hy⟩ => ⟨b, (sum_adj_inr (G := G)).mp hy⟩
           | ⟨Sum.inl _, hy⟩ => absurd hy (by simp)
         left_inv := fun _ ↦ rfl
         right_inv := fun | ⟨Sum.inr _, _⟩ => rfl | ⟨Sum.inl _, hy⟩ => absurd hy (by simp) } :
        H.neighborSet w ≃ (G ⊕g H).neighborSet (Sum.inr w))).symm

/-- Connected-component additivity of `matchingPotential`: `Ψ(G) = ∑ c, Ψ(G[c])`. -/
theorem matchingPotential_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.matchingPotential = ∑ c : G.ConnectedComponent, (G.induce c.supp).matchingPotential := by
  classical simp only [matchingPotential, ← Finset.mul_sum]; congr 1
  let e : (Σ c : G.ConnectedComponent, c.supp) ≃ V :=
    { toFun := fun p ↦ p.2.val
      invFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩
      left_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
        obtain rfl : G.connectedComponentMk v = c := (c.mem_supp_iff v).mp hv; rfl
      right_inv := fun _ ↦ rfl }
  let g : (Σ c : G.ConnectedComponent, c.supp) → ℝ :=
    fun p ↦ Real.sqrt (Nat.card ((G.induce p.1.supp).neighborSet p.2) : ℝ)
  rw [← Fintype.sum_sigma g]
  refine Fintype.sum_equiv e.symm _ g fun v ↦ ?_
  dsimp [g, e]; congr 1; let c := G.connectedComponentMk v
  exact_mod_cast Nat.card_congr
    ({ toFun := fun w ↦ ⟨⟨w.val, (c.mem_supp_congr_adj w.property).mp
          ConnectedComponent.connectedComponentMk_mem⟩, w.property⟩
       invFun := fun w ↦ ⟨w.val.val, w.property⟩, left_inv := fun _ ↦ rfl, right_inv :=
           fun _ ↦ rfl } :
      G.neighborSet v ≃ (G.induce c.supp).neighborSet
        ⟨v, ConnectedComponent.connectedComponentMk_mem⟩)

end MatchingPotential

/-! ### 3. Scalar Edge-Branching Inequality -/

section ScalarBranching

/-- First edge-branching exponent `α(d, s) = (√d - √(d - 1) + √s - √(s - 1)) / 2`. -/
noncomputable def matchingBranchAlpha (d s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt d - Real.sqrt (d - 1) + Real.sqrt s - Real.sqrt (s - 1))

theorem matchingBranchAlpha_def (d s : ℝ) :
    matchingBranchAlpha d s =
      (1 / 2 : ℝ) * (Real.sqrt d - Real.sqrt (d - 1) + Real.sqrt s - Real.sqrt (s - 1)) := rfl

/-- Second edge-branching exponent
`β(d, s) = (√d + √s + (d - 1)(√s - √(s - 1)) + (s - 1)(√d - √(d - 1))) / 2`. -/
noncomputable def matchingBranchBeta (d s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.sqrt d + Real.sqrt s + (d - 1) * (Real.sqrt s - Real.sqrt (s - 1)) +
      (s - 1) * (Real.sqrt d - Real.sqrt (d - 1)))

theorem matchingBranchBeta_def (d s : ℝ) :
    matchingBranchBeta d s =
      (1 / 2 : ℝ) *
        (Real.sqrt d + Real.sqrt s + (d - 1) * (Real.sqrt s - Real.sqrt (s - 1)) +
          (s - 1) * (Real.sqrt d - Real.sqrt (d - 1))) := rfl

private lemma sqrt_sub_sqrt_pred_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Real.sqrt x - Real.sqrt (x - 1) :=
  sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))

private lemma sqrt_sub_sqrt_pred_anti {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.sqrt y - Real.sqrt (y - 1) ≤ Real.sqrt x - Real.sqrt (x - 1) := by
  have hinv : ∀ {z : ℝ}, 1 ≤ z →
      Real.sqrt z - Real.sqrt (z - 1) = 1 / (Real.sqrt z + Real.sqrt (z - 1)) := fun {z} hz ↦ by
    have hpos : 0 < Real.sqrt z + Real.sqrt (z - 1) :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
    rw [eq_div_iff hpos.ne']
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ z), Real.sq_sqrt (by linarith : 0 ≤ z - 1)]
  rw [hinv hx, hinv (hx.trans hxy)]
  exact one_div_le_one_div_of_le
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _))
    (add_le_add (Real.sqrt_le_sqrt hxy) (Real.sqrt_le_sqrt (by linarith)))

private lemma sqrt_two_bounds :
    (7071 / 5000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (14143 / 10000 : ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma sqrt_three_bounds :
    (1732 / 1000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (17321 / 10000 : ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private noncomputable def taylor7 (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720

private lemma taylor7_le_two_rpow {x c : ℝ} (hc : 0 ≤ c) (hcx : c ≤ x) :
    taylor7 (c * (693147 / 1000000 : ℝ)) ≤ (2 : ℝ) ^ x := by
  have hlog : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have htc : 0 ≤ c * (693147 / 1000000 : ℝ) := mul_nonneg hc (by norm_num)
  have hsum := Real.sum_le_exp_of_nonneg htc 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hteq : taylor7 (c * (693147 / 1000000 : ℝ)) ≤
      Real.exp (c * (693147 / 1000000 : ℝ)) := by
    unfold taylor7; norm_num at hsum ⊢; linarith
  refine hteq.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])

private lemma two_rpow_neg_add_lt_one_of_taylor7 {x y cx cy : ℝ} (hcx0 : 0 ≤ cx) (hcx : cx ≤ x)
    (hcy0 : 0 ≤ cy) (hcy : cy ≤ y)
    (hb : (taylor7 (cx * (693147 / 1000000 : ℝ)))⁻¹ +
      (taylor7 (cy * (693147 / 1000000 : ℝ)))⁻¹ < 1) :
    (2 : ℝ) ^ (-x) + (2 : ℝ) ^ (-y) < 1 := by
  have hpos : ∀ {t : ℝ}, 0 ≤ t → 0 < taylor7 t := fun {t} ht ↦ by unfold taylor7; positivity
  have hle : ∀ {z c : ℝ}, 0 ≤ c → c ≤ z →
      (2 : ℝ) ^ (-z) ≤ (taylor7 (c * (693147 / 1000000 : ℝ)))⁻¹ := fun hc hcz ↦ by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (hpos (mul_nonneg hc (by norm_num))) (taylor7_le_two_rpow hc hcz)
  exact (add_le_add (hle hcx0 hcx) (hle hcy0 hcy)).trans_lt hb

private lemma scalar_branch_lt_one_2_1 :
    (2 : ℝ) ^ (-matchingBranchAlpha 2 1) + (2 : ℝ) ^ (-matchingBranchBeta 2 1) < 1 := by
  have ⟨hs2l, _⟩ := sqrt_two_bounds
  exact two_rpow_neg_add_lt_one_of_taylor7 (cx := 7071 / 10000) (cy := 17071 / 10000)
    (by norm_num) (by rw [matchingBranchAlpha_def]; norm_num; linarith)
    (by norm_num) (by rw [matchingBranchBeta_def]; norm_num; linarith) (by norm_num [taylor7])

private lemma scalar_branch_lt_one_4_2 :
    (2 : ℝ) ^ (-matchingBranchAlpha 4 2) + (2 : ℝ) ^ (-matchingBranchBeta 4 2) < 1 := by
  have ⟨hs2l, _⟩ := sqrt_two_bounds; have ⟨_, hs3u⟩ := sqrt_three_bounds
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact two_rpow_neg_add_lt_one_of_taylor7 (cx := 34105 / 100000) (cy := 246235 / 100000)
    (by norm_num) (by rw [matchingBranchAlpha_def, show (4 : ℝ) - 1 = 3 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, hs4, Real.sqrt_one]; linarith)
    (by norm_num) (by rw [matchingBranchBeta_def, show (4 : ℝ) - 1 = 3 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, hs4, Real.sqrt_one]; linarith) (by norm_num [taylor7])

private lemma scalar_branch_lt_one_3_3 :
    (2 : ℝ) ^ (-matchingBranchAlpha 3 3) + (2 : ℝ) ^ (-matchingBranchBeta 3 3) < 1 := by
  have ⟨_, hs2u⟩ := sqrt_two_bounds; have ⟨hs3l, _⟩ := sqrt_three_bounds
  exact two_rpow_neg_add_lt_one_of_taylor7 (cx := 3177 / 10000) (cy := 23674 / 10000)
    (by norm_num) (by rw [matchingBranchAlpha_def, show (3 : ℝ) - 1 = 2 by norm_num]; linarith)
    (by norm_num) (by rw [matchingBranchBeta_def, show (3 : ℝ) - 1 = 2 by norm_num]; linarith)
    (by norm_num [taylor7])

private lemma scalar_branch_lt_one_case1a :
    (2 : ℝ) ^ (-((Real.sqrt 3 - 1) / 2)) +
      (2 : ℝ) ^ (-((Real.sqrt 3 + 4 * Real.sqrt 2 - 3) / 2)) < 1 := by
  have ⟨hs2l, _⟩ := sqrt_two_bounds; have ⟨hs3l, _⟩ := sqrt_three_bounds
  exact two_rpow_neg_add_lt_one_of_taylor7 (cx := 366 / 1000) (cy := 21944 / 10000)
    (by norm_num) (by linarith) (by norm_num) (by linarith) (by norm_num [taylor7])

private lemma scalar_branch_lt_one_path :
    (2 : ℝ) ^ (-(1 / Real.sqrt 2)) + (2 : ℝ) ^ (-Real.sqrt 2) < 1 := by
  have ⟨hs2l, _⟩ := sqrt_two_bounds
  have h1 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num : (2 : ℝ) ≠ 0)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact two_rpow_neg_add_lt_one_of_taylor7 (cx := 7071 / 10000) (cy := 7071 / 5000)
    (by norm_num) (by rw [h1]; linarith) (by norm_num) (by linarith) (by norm_num [taylor7])

private noncomputable def branchLogRatio (d s : ℝ) : ℝ :=
  -(matchingBranchBeta d s) * Real.log 2 -
    Real.log (1 - Real.exp (-(matchingBranchAlpha d s) * Real.log 2))

private lemma branchLogRatio_neg_iff {d s : ℝ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    branchLogRatio d s < 0 ↔
      (2 : ℝ) ^ (-matchingBranchAlpha d s) + (2 : ℝ) ^ (-matchingBranchBeta d s) < 1 := by
  have hα : 0 < matchingBranchAlpha d s := by
    rw [matchingBranchAlpha_def]; linarith [sqrt_sub_sqrt_pred_pos hd, sqrt_sub_sqrt_pred_pos hs]
  have h1 : 0 < 1 - Real.exp (-(matchingBranchAlpha d s) * Real.log 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hpow : ∀ x : ℝ, (2 : ℝ) ^ (-x) = Real.exp (-x * Real.log 2) := fun x ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [branchLogRatio, sub_lt_zero, ← Real.exp_lt_exp, Real.exp_log h1, ← hpow, ← hpow]
  constructor <;> intro h <;> linarith

private lemma hasDerivAt_sqrt_sub_one {x : ℝ} (hx : x - 1 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t - 1)) (1 / (2 * Real.sqrt (x - 1))) x := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_sqrt hx).comp x ((hasDerivAt_id x).sub_const 1)

private lemma hasDerivAt_log_one_sub_exp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h1 : 0 < 1 - Real.exp (-(f x) * Real.log 2)) :
    HasDerivAt (fun t ↦ Real.log (1 - Real.exp (-(f t) * Real.log 2)))
      (((f' * Real.log 2) * Real.exp (-(f x) * Real.log 2)) /
        (1 - Real.exp (-(f x) * Real.log 2))) x := by
  have hneg : HasDerivAt (fun t ↦ -(f t) * Real.log 2) (-(f' * Real.log 2)) x := by
    simpa [neg_mul] using (hf.neg).mul_const (Real.log 2)
  have hsub : HasDerivAt (fun t ↦ 1 - Real.exp (-(f t) * Real.log 2))
      ((f' * Real.log 2) * Real.exp (-(f x) * Real.log 2)) x := by
    convert (hneg.exp).const_sub (1 : ℝ) using 1; ring
  exact hsub.log h1.ne'

private lemma hasDerivAt_matchingBranchAlpha {d s : ℝ} (hd : 1 < d) :
    HasDerivAt (fun x ↦ matchingBranchAlpha x s)
      (-(Real.sqrt d - Real.sqrt (d - 1)) / (4 * Real.sqrt (d * (d - 1)))) d := by
  have hcomb : HasDerivAt (fun x ↦ matchingBranchAlpha x s)
      ((1 / 2 : ℝ) * (1 / (2 * Real.sqrt d) - 1 / (2 * Real.sqrt (d - 1)) + 0 - 0)) d := by
    unfold matchingBranchAlpha
    exact ((((Real.hasDerivAt_sqrt (by linarith)).sub (hasDerivAt_sqrt_sub_one (by linarith))).add
      (hasDerivAt_const d _)).sub (hasDerivAt_const d _)).const_mul _
  convert hcomb using 1
  have := Real.sqrt_pos.mpr (by linarith : 0 < d)
  have := Real.sqrt_pos.mpr (by linarith : 0 < d - 1)
  rw [Real.sqrt_mul (by linarith : 0 ≤ d)]; field_simp; ring

private lemma hasDerivAt_matchingBranchBeta {d s : ℝ} (hd : 1 < d) :
    HasDerivAt (fun x ↦ matchingBranchBeta x s)
      ((Real.sqrt s - Real.sqrt (s - 1)) / 2 +
        (Real.sqrt d - Real.sqrt (d - 1)) / 4 * (1 + (d - s) / Real.sqrt (d * (d - 1)))) d := by
  have hsq1 := Real.hasDerivAt_sqrt (by linarith : d ≠ 0)
  have hsq2 := hasDerivAt_sqrt_sub_one (by linarith : d - 1 ≠ 0)
  have hcomb : HasDerivAt (fun x ↦ matchingBranchBeta x s)
      ((1 / 2 : ℝ) * ((1 / (2 * Real.sqrt d) + 0) +
        1 * (Real.sqrt s - Real.sqrt (s - 1)) +
        (s - 1) * (1 / (2 * Real.sqrt d) - 1 / (2 * Real.sqrt (d - 1))))) d := by
    unfold matchingBranchBeta
    exact ((((hsq1.add (hasDerivAt_const d _)).add
      (((hasDerivAt_id d).sub_const 1).mul_const _)).add
      ((hsq1.sub hsq2).const_mul (s - 1))).const_mul _)
  convert hcomb using 1
  have := Real.sqrt_pos.mpr (by linarith : 0 < d)
  have := Real.sqrt_pos.mpr (by linarith : 0 < d - 1)
  rw [Real.sqrt_mul (by linarith : 0 ≤ d)]; field_simp
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ d), Real.sq_sqrt (by linarith : 0 ≤ d - 1)]

private lemma branchLogRatio_deriv_neg {d s : ℝ} (hs : 1 ≤ s) (hd2 : 2 ≤ d) (hds : s ≤ d) :
    ∃ D < 0, HasDerivAt (fun x ↦ branchLogRatio x s) D d := by
  have hd1 : 1 < d := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set η := Real.sqrt d - Real.sqrt (d - 1)
  have hη : 0 < η := sqrt_sub_sqrt_pred_pos (by linarith)
  have hη_le_s : η ≤ Real.sqrt s - Real.sqrt (s - 1) := sqrt_sub_sqrt_pred_anti hs hds
  have hα_ge : η ≤ matchingBranchAlpha d s := by rw [matchingBranchAlpha_def]; linarith
  have h1pos : 0 < 1 - Real.exp (-(matchingBranchAlpha d s) * Real.log 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
  let α' := -η / (4 * Real.sqrt (d * (d - 1)))
  let β' := (Real.sqrt s - Real.sqrt (s - 1)) / 2 +
    η / 4 * (1 + (d - s) / Real.sqrt (d * (d - 1)))
  refine ⟨-(β') * Real.log 2 - ((α' * Real.log 2) * Real.exp (-(matchingBranchAlpha d s) *
    Real.log 2)) / (1 - Real.exp (-(matchingBranchAlpha d s) * Real.log 2)), ?_, ?_⟩
  · have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    have hsd1 : 0 < Real.sqrt (d - 1) := Real.sqrt_pos.mpr (by linarith)
    have hprod : Real.sqrt (d * (d - 1)) = Real.sqrt d * Real.sqrt (d - 1) :=
      Real.sqrt_mul (by linarith) _
    have hprod_pos : 0 < Real.sqrt (d * (d - 1)) := by rw [hprod]; positivity
    have hβ'_ge : 3 / 4 * η ≤ β' := by
      have : 0 ≤ (d - s) / Real.sqrt (d * (d - 1)) := div_nonneg (by linarith) hprod_pos.le
      dsimp only [β']; nlinarith
    have hexp_pos : 0 < Real.exp (matchingBranchAlpha d s * Real.log 2) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; nlinarith
    have hexp_lb : η * Real.log 2 ≤ Real.exp (matchingBranchAlpha d s * Real.log 2) - 1 := by
      nlinarith [Real.add_one_le_exp (matchingBranchAlpha d s * Real.log 2)]
    rw [show ((α' * Real.log 2) * Real.exp (-(matchingBranchAlpha d s) * Real.log 2)) /
        (1 - Real.exp (-(matchingBranchAlpha d s) * Real.log 2)) =
        (α' * Real.log 2) / (Real.exp (matchingBranchAlpha d s * Real.log 2) - 1) by
      have hene : Real.exp (matchingBranchAlpha d s * Real.log 2) ≠ 0 := (Real.exp_pos _).ne'
      rw [show Real.exp (-(matchingBranchAlpha d s) * Real.log 2) =
        (Real.exp (matchingBranchAlpha d s * Real.log 2))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      field_simp [hene, hexp_pos.ne']]
    have hα'_le : -α' / (Real.exp (matchingBranchAlpha d s * Real.log 2) - 1) ≤
        1 / (4 * Real.log 2 * Real.sqrt (d * (d - 1))) := by
      rw [show -α' = η / (4 * Real.sqrt (d * (d - 1))) by dsimp only [α']; ring,
        div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hm := mul_le_mul_of_nonneg_left hexp_lb (by positivity : 0 ≤ 4 * Real.sqrt (d * (d - 1)))
      nlinarith
    have hinv_prod : 1 / Real.sqrt (d * (d - 1)) =
        η * (1 / Real.sqrt d + 1 / Real.sqrt (d - 1)) := by
      rw [hprod]; dsimp only [η]; field_simp
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ d), Real.sq_sqrt (by linarith : 0 ≤ d - 1)]
    have hsum_inv_lt : 1 / Real.sqrt d + 1 / Real.sqrt (d - 1) < 2 := by
      have h1 : 1 / Real.sqrt d ≤ 1 / Real.sqrt 2 :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hd2)
      have h2 : 1 / Real.sqrt (d - 1) ≤ 1 := by
        rw [div_le_one hsd1]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ d - 1)
      have ⟨hs2l, _⟩ := sqrt_two_bounds
      have h3 : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]; linarith
      linarith
    have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hkey : 1 / (4 * Real.log 2 * Real.sqrt (d * (d - 1))) < 3 / 4 * η := by
      rw [show 1 / (4 * Real.log 2 * Real.sqrt (d * (d - 1))) =
        (1 / (4 * Real.log 2)) * (1 / Real.sqrt (d * (d - 1))) by ring, hinv_prod,
        show (1 / (4 * Real.log 2)) * (η * (1 / Real.sqrt d + 1 / Real.sqrt (d - 1))) =
          (η / (4 * Real.log 2)) * (1 / Real.sqrt d + 1 / Real.sqrt (d - 1)) by ring]
      refine (mul_lt_mul_of_pos_left hsum_inv_lt (by positivity)).trans ?_
      rw [show (η / (4 * Real.log 2)) * 2 = η / (2 * Real.log 2) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith
    have hpos : 0 < β' + α' / (Real.exp (matchingBranchAlpha d s * Real.log 2) - 1) := by
      linarith [show α' / (Real.exp (matchingBranchAlpha d s * Real.log 2) - 1) =
        -(-α' / (Real.exp (matchingBranchAlpha d s * Real.log 2) - 1)) by ring]
    nlinarith [show -(β') * Real.log 2 -
      α' * Real.log 2 / (Real.exp (matchingBranchAlpha d s * Real.log 2) - 1) =
      -(Real.log 2) * (β' + α' / (Real.exp (matchingBranchAlpha d s * Real.log 2) - 1)) by ring]
  · unfold branchLogRatio
    exact (((hasDerivAt_matchingBranchBeta hd1).neg).mul_const (Real.log 2)).sub
      (hasDerivAt_log_one_sub_exp (hasDerivAt_matchingBranchAlpha hd1) h1pos)

private lemma antitoneOn_Ici_of_exists_neg_deriv {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ≥ a, ∃ D < 0, HasDerivAt f D x) : AntitoneOn f (Set.Ici a) :=
  antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun x hx ↦ (hf x hx).choose_spec.2.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by obtain ⟨D, hD, hd⟩ := hf x (interior_subset hx); rw [hd.deriv]; exact hD.le)

private lemma branchLogRatio_anti_left {s d₁ d₂ : ℝ} (hs : 1 ≤ s) (hd1 : max 2 s ≤ d₁)
    (h12 : d₁ ≤ d₂) : branchLogRatio d₂ s ≤ branchLogRatio d₁ s :=
  antitoneOn_Ici_of_exists_neg_deriv (f := fun x ↦ branchLogRatio x s) (fun _ hx ↦
    branchLogRatio_deriv_neg hs ((le_max_left 2 s).trans hx) ((le_max_right 2 s).trans hx))
    hd1 (hd1.trans h12) h12

private lemma branchLogRatio_diag_anti {x₁ x₂ : ℝ} (hx1 : 2 ≤ x₁) (h12 : x₁ ≤ x₂) :
    branchLogRatio x₂ x₂ ≤ branchLogRatio x₁ x₁ := by
  refine antitoneOn_Ici_of_exists_neg_deriv (f := fun t ↦ branchLogRatio t t) (fun x hx2 ↦ ?_)
    hx1 (hx1.trans h12) h12
  have hx1' : 1 < x := by linarith
  have h1pos : 0 < 1 - Real.exp (-(matchingBranchAlpha x x) * Real.log 2) := by
    rw [sub_pos, Real.exp_lt_one_iff, matchingBranchAlpha_def]
    nlinarith [sqrt_sub_sqrt_pred_pos (by linarith : 1 ≤ x),
      Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hsq1 := Real.hasDerivAt_sqrt (by linarith : x ≠ 0)
  have hsq2 := hasDerivAt_sqrt_sub_one (by linarith : x - 1 ≠ 0)
  let α1' := -(Real.sqrt x - Real.sqrt (x - 1)) / (4 * Real.sqrt (x * (x - 1)))
  let β1' := (Real.sqrt x - Real.sqrt (x - 1)) / 2 +
    (Real.sqrt x - Real.sqrt (x - 1)) / 4 * (1 + (x - x) / Real.sqrt (x * (x - 1)))
  have hαd : HasDerivAt (fun t ↦ matchingBranchAlpha t t) (2 * α1') x := by
    rw [show (fun t ↦ matchingBranchAlpha t t) = fun t ↦ Real.sqrt t - Real.sqrt (t - 1) by
      ext t; rw [matchingBranchAlpha_def]; ring]
    convert hsq1.sub hsq2 using 1
    have := Real.sqrt_pos.mpr (by linarith : 0 < x)
    have := Real.sqrt_pos.mpr (by linarith : 0 < x - 1)
    dsimp only [α1']; rw [Real.sqrt_mul (by linarith : 0 ≤ x)]; field_simp; ring
  have hβd : HasDerivAt (fun t ↦ matchingBranchBeta t t) (2 * β1') x := by
    rw [show (fun t ↦ matchingBranchBeta t t) =
        fun t ↦ Real.sqrt t + (t - 1) * (Real.sqrt t - Real.sqrt (t - 1)) by
      ext t; rw [matchingBranchBeta_def]; ring]
    convert hsq1.add (((hasDerivAt_id x).sub_const 1).mul (hsq1.sub hsq2)) using 1
    · ext t; rfl
    have := Real.sqrt_pos.mpr (by linarith : 0 < x)
    have := Real.sqrt_pos.mpr (by linarith : 0 < x - 1)
    dsimp only [β1']; simp only [Pi.sub_apply, id_eq, sub_self, zero_div, add_zero]; field_simp
    have hsq_x : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    have hsq_x1 : Real.sqrt (x - 1) ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
    set a := Real.sqrt x; set b := Real.sqrt (x - 1)
    rw [hsq_x1.symm]; linear_combination 4 * b * (by linarith : a ^ 2 - b ^ 2 = 1)
  obtain ⟨D1, hD1, h1⟩ := branchLogRatio_deriv_neg (d := x) (s := x) (by linarith) hx2 le_rfl
  have h1_d : HasDerivAt (fun t ↦ branchLogRatio t x)
      (-(β1') * Real.log 2 - ((α1' * Real.log 2) * Real.exp (-(matchingBranchAlpha x x) *
        Real.log 2)) / (1 - Real.exp (-(matchingBranchAlpha x x) * Real.log 2))) x :=
    (((hasDerivAt_matchingBranchBeta (s := x) hx1').neg).mul_const _).sub
      (hasDerivAt_log_one_sub_exp (hasDerivAt_matchingBranchAlpha (s := x) hx1') h1pos)
  refine ⟨2 * D1, by linarith, ?_⟩
  have hfull : HasDerivAt (fun t ↦ branchLogRatio t t)
      (-(2 * β1') * Real.log 2 - (((2 * α1') * Real.log 2) * Real.exp (-(matchingBranchAlpha x x) *
        Real.log 2)) / (1 - Real.exp (-(matchingBranchAlpha x x) * Real.log 2))) x := by
    unfold branchLogRatio
    exact ((hβd.neg).mul_const (Real.log 2)).sub (hasDerivAt_log_one_sub_exp hαd h1pos)
  convert hfull using 1; rw [h1.unique h1_d]; ring

/-- Scalar edge-branching inequality: for all integers `1 ≤ s ≤ d` with `(d, s) ∉ {(2, 2), (3, 2)}`,
`2 ^ (-α(d, s)) + 2 ^ (-β(d, s)) ≤ 1`. -/
theorem two_rpow_neg_matchingBranchAlpha_add_le_one {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d)
    (hne22 : (d, s) ≠ (2, 2)) (hne32 : (d, s) ≠ (3, 2)) :
    (2 : ℝ) ^ (-matchingBranchAlpha d s) + (2 : ℝ) ^ (-matchingBranchBeta d s) ≤ 1 := by
  by_cases h11 : d = 1 ∧ s = 1
  · rcases h11 with ⟨rfl, rfl⟩; rw [matchingBranchAlpha_def, matchingBranchBeta_def]; norm_num
  · refine le_of_lt ((branchLogRatio_neg_iff (by exact_mod_cast (hs.trans hsd))
      (by exact_mod_cast hs)).mp ?_)
    rcases (by omega : s = 1 ∨ s = 2 ∨ 3 ≤ s) with rfl | rfl | hs3
    · have h21 := (branchLogRatio_neg_iff (by norm_num) (by norm_num)).mpr scalar_branch_lt_one_2_1
      simpa using (branchLogRatio_anti_left (by norm_num) (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ d) : (2 : ℝ) ≤ d)).trans_lt h21
    · have hd4 : 4 ≤ d := by
        by_contra hlt
        rcases (by omega : d = 2 ∨ d = 3) with rfl | rfl
        · exact hne22 rfl
        · exact hne32 rfl
      have h42 := (branchLogRatio_neg_iff (by norm_num) (by norm_num)).mpr scalar_branch_lt_one_4_2
      simpa using (branchLogRatio_anti_left (by norm_num) (by norm_num)
        (by exact_mod_cast hd4 : (4 : ℝ) ≤ d)).trans_lt h42
    · have h33 := (branchLogRatio_neg_iff (by norm_num) (by norm_num)).mpr scalar_branch_lt_one_3_3
      exact ((branchLogRatio_anti_left (by exact_mod_cast hs)
        (max_le (by exact_mod_cast (by omega : 2 ≤ s)) le_rfl) (by exact_mod_cast hsd)).trans
        (branchLogRatio_diag_anti (by norm_num) (by exact_mod_cast hs3))).trans_lt h33

end ScalarBranching

/-! ### 4. Main Degree Bound Theorem -/

section DegreeBound

universe u
variable {V : Type*}

private lemma pos_degree_of_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma edgeCount_deleteEdges_lt [Finite V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).edgeSet.ncard < G.edgeSet.ncard :=
  Set.ncard_lt_ncard (by
    rw [edgeSet_deleteEdges]
    exact ⟨Set.sdiff_subset, fun h ↦ (h (show s(u, v) ∈ G.edgeSet from huv)).2 rfl⟩)
    (Set.toFinite _)

private lemma edgeCount_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).edgeSet.ncard ≤ G.edgeSet.ncard := by
  let emb : Sym2 s ↪ Sym2 V := (Function.Embedding.subtype (· ∈ s)).sym2Map
  rw [← Set.ncard_image_of_injective _ emb.injective]
  exact Set.ncard_le_ncard (fun _ ⟨e, he, h⟩ ↦ h ▸ by
    induction e using Sym2.ind with | _ a b => exact he) (Set.toFinite _)

private lemma edgeCount_induce_lt_of_adj [Finite V] (G : SimpleGraph V) {s : Set V} {u v : V}
    (huv : G.Adj u v) (hu : u ∉ s) :
    (G.induce s).edgeSet.ncard < G.edgeSet.ncard := by
  let emb : Sym2 s ↪ Sym2 V := (Function.Embedding.subtype (· ∈ s)).sym2Map
  rw [← Set.ncard_image_of_injective _ emb.injective]
  refine Set.ncard_lt_ncard ⟨fun _ ⟨e, he, h⟩ ↦ h ▸ by
      induction e using Sym2.ind with | _ a b => exact he, fun h ↦ ?_⟩ (Set.toFinite _)
  obtain ⟨e, _, he⟩ := h (show s(u, v) ∈ G.edgeSet from huv)
  obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp (he ▸ Sym2.mem_mk_left u v : u ∈ (emb e : Set V))
  exact hu (hy ▸ y.property)

private lemma degree_deleteEdges_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (z : V) :
    (G.deleteEdges {s(u, v)}).degree z =
      if z = u ∨ z = v then G.degree z - 1 else G.degree z := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hzu : z = u
  · subst hzu; simp only [true_or, ↓reduceIte]
    rw [show (G.deleteEdges {s(z, v)}).neighborFinset z = (G.neighborFinset z).erase v by
      ext w; simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        Finset.mem_erase, ne_eq]
      exact ⟨fun ⟨hzw, hne⟩ ↦ ⟨fun h ↦ hne (Or.inl ⟨trivial, h⟩), hzw⟩,
        fun ⟨hwv, hzw⟩ ↦ ⟨hzw, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hwv h2) (fun ⟨h1, _⟩ ↦ huv.ne h1)⟩⟩,
      Finset.card_erase_of_mem ((G.mem_neighborFinset z v).mpr huv)]
  · by_cases hzv : z = v
    · subst hzv; simp only [or_true, ↓reduceIte]
      rw [show (G.deleteEdges {s(u, z)}).neighborFinset z = (G.neighborFinset z).erase u by
        ext w; simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Finset.mem_erase, ne_eq]
        exact ⟨fun ⟨hzw, hne⟩ ↦ ⟨fun h ↦ hne (Or.inr ⟨trivial, h⟩), hzw⟩,
          fun ⟨hwu, hzw⟩ ↦ ⟨hzw, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ huv.ne h1.symm)
            (fun ⟨_, h2⟩ ↦ hwu h2)⟩⟩,
        Finset.card_erase_of_mem ((G.mem_neighborFinset z u).mpr huv.symm)]
    · simp only [hzu, hzv, or_self, ↓reduceIte]; congr 1; ext w
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨And.left, fun hzw ↦ ⟨hzw, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hzu h1)
        (fun ⟨h1, _⟩ ↦ hzv h1)⟩⟩

private lemma matchingPotential_sub_deleteEdges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    G.matchingPotential - (G.deleteEdges {s(u, v)}).matchingPotential =
      matchingBranchAlpha (G.degree u : ℝ) (G.degree v : ℝ) := by
  classical
  have hdu := pos_degree_of_adj G huv; have hdv := pos_degree_of_adj G huv.symm
  rw [matchingPotential_def, matchingPotential_def, matchingBranchAlpha_def, ← mul_sub,
    ← Finset.sum_sub_distrib]; congr 1
  have hterm : ∀ z : V,
      Real.sqrt (G.degree z : ℝ) - Real.sqrt ((G.deleteEdges {s(u, v)}).degree z : ℝ) =
        (if z = u then Real.sqrt (G.degree u : ℝ) - Real.sqrt ((G.degree u : ℝ) - 1) else 0) +
        (if z = v then Real.sqrt (G.degree v : ℝ) - Real.sqrt ((G.degree v : ℝ) - 1) else 0) := by
    intro z; rw [degree_deleteEdges_singleton G huv z]
    by_cases hzu : z = u
    · subst hzu; simp [huv.ne, Nat.cast_sub hdu]
    · by_cases hzv : z = v
      · subst hzv; simp [huv.ne.symm, Nat.cast_sub hdv]
      · simp [hzu, hzv]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma degree_induce_erase_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (z : {w : V | w ≠ v}) :
    (G.induce {w : V | w ≠ v}).degree z =
      if G.Adj v z.val then G.degree z.val - 1 else G.degree z.val := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    show #((G.induce {w : V | w ≠ v}).neighborFinset z) = #((G.neighborFinset z.val).erase v) from
      Finset.card_bij (fun w _ ↦ w.val)
        (fun w hw ↦ Finset.mem_erase.mpr ⟨w.property, (G.mem_neighborFinset z.val w.val).mpr
          (((G.induce _).mem_neighborFinset z w).mp hw)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩,
          ((G.induce _).mem_neighborFinset z _).mpr
            ((G.mem_neighborFinset z.val w).mp (Finset.mem_erase.mp hw).2), rfl⟩)]
  by_cases hadj : G.Adj v z.val
  · simp only [hadj, ↓reduceIte]
    exact Finset.card_erase_of_mem ((G.mem_neighborFinset z.val v).mpr hadj.symm)
  · simp only [hadj, ↓reduceIte]
    rw [Finset.erase_eq_of_notMem (by simp [mem_neighborFinset, hadj, adj_comm])]

private lemma matchingPotential_sub_induce_erase_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.matchingPotential - (G.induce {w : V | w ≠ v}).matchingPotential =
      (1 / 2 : ℝ) * (Real.sqrt (G.degree v : ℝ) +
        ∑ z ∈ G.neighborFinset v,
          (Real.sqrt (G.degree z : ℝ) - Real.sqrt ((G.degree z : ℝ) - 1))) := by
  classical
  rw [matchingPotential_def, matchingPotential_def, ← mul_sub]; congr 1
  have hsum_v := (Finset.add_sum_erase Finset.univ (fun z ↦ Real.sqrt (G.degree z : ℝ))
    (Finset.mem_univ v)).symm
  have hsum_ind : ∑ z : {w : V | w ≠ v}, Real.sqrt ((G.induce {w : V | w ≠ v}).degree z : ℝ) =
      ∑ z ∈ Finset.univ.erase v,
        Real.sqrt ((if G.Adj v z then G.degree z - 1 else G.degree z : ℕ) : ℝ) :=
    Finset.sum_bij (fun z _ ↦ z.val)
        (fun z _ ↦ Finset.mem_erase.mpr ⟨z.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
      (fun z _ ↦ by rw [degree_induce_erase_one G v z])
  rw [hsum_v, hsum_ind, add_sub_assoc, ← Finset.sum_sub_distrib]; congr 1
  rw [← Finset.sum_subset (fun z hz ↦ Finset.mem_erase.mpr
    ⟨((G.mem_neighborFinset v z).mp hz).ne.symm, Finset.mem_univ _⟩)]
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hvz := (G.mem_neighborFinset v z).mp hz
    simp [hvz, Nat.cast_sub (pos_degree_of_adj G hvz.symm)]
  · intro z _ hnz; simp [show ¬ G.Adj v z from fun h ↦ hnz ((G.mem_neighborFinset v z).mpr h)]

private def induceErasePairIso (G : SimpleGraph V) (u v : V) (hvu : v ≠ u) :
    (G.induce {w : V | w ≠ u}).induce {w : {w : V | w ≠ u} | w ≠ ⟨v, hvu⟩} ≃g
      G.induce {w : V | w ≠ u ∧ w ≠ v} where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.val.property, fun h ↦ x.property (Subtype.ext h)⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma matchingPotential_sub_induce_pair_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    {Su Sv : ℕ} (hdeg_u : ∀ w ∈ (G.neighborFinset u).erase v, G.degree w ≤ Su)
    (hdeg_v : ∀ w ∈ (G.neighborFinset v).erase u, G.degree w ≤ Sv) :
    (1 / 2 : ℝ) *
      (Real.sqrt (G.degree u : ℝ) + Real.sqrt (G.degree v : ℝ) +
        ((G.degree u : ℝ) - 1) * (Real.sqrt (Su : ℝ) - Real.sqrt ((Su : ℝ) - 1)) +
        ((G.degree v : ℝ) - 1) * (Real.sqrt (Sv : ℝ) - Real.sqrt ((Sv : ℝ) - 1))) ≤
      G.matchingPotential - (G.induce {w : V | w ≠ u ∧ w ≠ v}).matchingPotential := by
  classical
  let Gu := G.induce {w : V | w ≠ u}; let v' : {w : V | w ≠ u} := ⟨v, huv.ne.symm⟩
  have hsplit : G.matchingPotential - (G.induce {w : V | w ≠ u ∧ w ≠ v}).matchingPotential =
      (G.matchingPotential - Gu.matchingPotential) +
      (Gu.matchingPotential - (Gu.induce {w : {w : V | w ≠ u} | w ≠ v'}).matchingPotential) := by
    rw [(induceErasePairIso G u v huv.ne.symm).matchingPotential_eq]; ring
  rw [hsplit, matchingPotential_sub_induce_erase_one G u,
    matchingPotential_sub_induce_erase_one Gu v']
  have hdv' : Gu.degree v' = G.degree v - 1 := by
    rw [degree_induce_erase_one G u v']; dsimp [v']; simp [huv]
  have hdu1 := pos_degree_of_adj G huv; have hdv1 := pos_degree_of_adj G huv.symm
  have hsum_u :
      (Real.sqrt (G.degree v : ℝ) - Real.sqrt ((G.degree v : ℝ) - 1)) +
        ((G.degree u : ℝ) - 1) * (Real.sqrt (Su : ℝ) - Real.sqrt ((Su : ℝ) - 1)) ≤
        ∑ z ∈ G.neighborFinset u,
          (Real.sqrt (G.degree z : ℝ) - Real.sqrt ((G.degree z : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ ((G.mem_neighborFinset u v).mpr huv)]
    refine add_le_add le_rfl ?_
    calc ((G.degree u : ℝ) - 1) * (Real.sqrt (Su : ℝ) - Real.sqrt ((Su : ℝ) - 1))
        = ∑ _z ∈ (G.neighborFinset u).erase v,
            (Real.sqrt (Su : ℝ) - Real.sqrt ((Su : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
            G.card_neighborFinset_eq_degree u, Nat.cast_sub hdu1, Nat.cast_one]
      _ ≤ _ := Finset.sum_le_sum fun z hz ↦ by
          have hdz1 := pos_degree_of_adj G
            ((G.mem_neighborFinset u z).mp (Finset.mem_erase.mp hz).2).symm
          exact sqrt_sub_sqrt_pred_anti (by exact_mod_cast hdz1) (by exact_mod_cast hdeg_u z hz)
  have hsum_v :
      ((G.degree v : ℝ) - 1) * (Real.sqrt (Sv : ℝ) - Real.sqrt ((Sv : ℝ) - 1)) ≤
        ∑ z ∈ Gu.neighborFinset v',
          (Real.sqrt (Gu.degree z : ℝ) - Real.sqrt ((Gu.degree z : ℝ) - 1)) :=
    calc ((G.degree v : ℝ) - 1) * (Real.sqrt (Sv : ℝ) - Real.sqrt ((Sv : ℝ) - 1))
        = ∑ _z ∈ Gu.neighborFinset v', (Real.sqrt (Sv : ℝ) - Real.sqrt ((Sv : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Gu.card_neighborFinset_eq_degree v', hdv',
            Nat.cast_sub hdv1, Nat.cast_one]
      _ ≤ _ := Finset.sum_le_sum fun z hz ↦ by
          have hdz1 := pos_degree_of_adj Gu ((Gu.mem_neighborFinset v' z).mp hz).symm
          have hdz_le : Gu.degree z ≤ Sv :=
            (show Gu.degree z ≤ G.degree z.val by
              rw [degree_induce_erase_one G u z]; split_ifs <;> omega).trans
            (hdeg_v z.val (Finset.mem_erase.mpr
              ⟨z.property, (G.mem_neighborFinset v z.val).mpr
                  ((Gu.mem_neighborFinset v' z).mp hz)⟩))
          exact sqrt_sub_sqrt_pred_anti (by exact_mod_cast hdz1) (by exact_mod_cast hdz_le)
  rw [show (Gu.degree v' : ℝ) = (G.degree v : ℝ) - 1 by rw [hdv', Nat.cast_sub hdv1, Nat.cast_one]]
  linarith

private lemma hosoyaIndex_le_of_branch {M M₁ M₂ : ℕ} {ψ ψ₁ ψ₂ a b : ℝ}
    (hrec : M ≤ M₁ + M₂) (h1 : (M₁ : ℝ) ≤ (2 : ℝ) ^ ψ₁) (h2 : (M₂ : ℝ) ≤ (2 : ℝ) ^ ψ₂)
    (ha : a ≤ ψ - ψ₁) (hb : b ≤ ψ - ψ₂) (hsum : (2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b) ≤ 1) :
    (M : ℝ) ≤ (2 : ℝ) ^ ψ := by
  have hle : ∀ {x c : ℝ}, c ≤ ψ - x → (2 : ℝ) ^ x ≤ (2 : ℝ) ^ ψ * (2 : ℝ) ^ (-c) := fun h ↦ by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (M : ℝ) ≤ (M₁ : ℝ) + (M₂ : ℝ) := by exact_mod_cast hrec
    _ ≤ (2 : ℝ) ^ ψ₁ + (2 : ℝ) ^ ψ₂ := add_le_add h1 h2
    _ ≤ (2 : ℝ) ^ ψ * ((2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b)) := by linarith [hle ha, hle hb]
    _ ≤ (2 : ℝ) ^ ψ * 1 := mul_le_mul_of_nonneg_left hsum (Real.rpow_pos_of_pos (by norm_num) _).le
    _ = (2 : ℝ) ^ ψ := mul_one _

private lemma hosoyaIndex_pathGraph_one : (pathGraph 1).hosoyaIndex = 1 := by
  rw [Subsingleton.elim (pathGraph 1) ⊥, hosoyaIndex_bot]

private lemma hosoyaIndex_pathGraph_two : (pathGraph 2).hosoyaIndex = 2 := by
  rw [pathGraph_two_eq_top, hosoyaIndex_top_fin_two]

private def pathGraphDeleteFirstEdgeIso {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)} ≃g
      (⊥ : SimpleGraph Unit) ⊕g pathGraph (n - 1) where
  toEquiv :=
    { toFun := fun i ↦ if h : i.val = 0 then Sum.inl () else Sum.inr ⟨i.val - 1, by omega⟩
      invFun := fun | Sum.inl () => ⟨0, by omega⟩ | Sum.inr j => ⟨j.val + 1, by omega⟩
      left_inv := fun i ↦ by
        by_cases h : i.val = 0
        · simp [h, Fin.ext_iff]
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
      right_inv := fun x ↦ by
        rcases x with ⟨⟩ | j
        · rfl
        · simp }
  map_rel_iff' := by
    intro a b; dsimp only [Equiv.coe_fn_mk]
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
      simp only [ha, hb, ↓reduceDIte, sum_adj, bot_adj, deleteEdges_adj, pathGraph_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, false_iff]
    · intro h; omega
    · rintro ⟨h1, h2⟩; exact h2 (Or.inl ⟨trivial, by omega⟩)
    · rintro ⟨h1, h2⟩; exact h2 (Or.inr ⟨by omega, trivial⟩)
    · exact ⟨fun h ↦ ⟨by omega, fun h' ↦ by rcases h' with ⟨h0, _⟩ | ⟨_, h0⟩ <;> omega⟩,
        fun ⟨h, _⟩ ↦ by omega⟩

private def pathGraphInduceDropTwoIso {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).induce {w : Fin n | w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨1, by omega⟩} ≃g
      pathGraph (n - 2) where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.val.val - 2, by
        have := Fin.val_ne_of_ne w.property.1; have :=
            Fin.val_ne_of_ne w.property.2; dsimp at *; omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 2, by omega⟩, ⟨by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩⟩
      left_inv := fun w ↦ by
        have := Fin.val_ne_of_ne w.property.1; have :=
            Fin.val_ne_of_ne w.property.2; ext; dsimp at *; omega
      right_inv := fun _ ↦ by ext; dsimp; omega }
  map_rel_iff' := fun {a b} ↦ by
    change (pathGraph (n - 2)).Adj _ _ ↔ (pathGraph n).Adj a.val b.val
    have := Fin.val_ne_of_ne a.property.1; have := Fin.val_ne_of_ne a.property.2
    have := Fin.val_ne_of_ne b.property.1; have := Fin.val_ne_of_ne b.property.2
    simp only [pathGraph_adj] at *; dsimp at *; omega

private lemma hosoyaIndex_pathGraph_rec {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).hosoyaIndex =
      (pathGraph (n - 1)).hosoyaIndex + (pathGraph (n - 2)).hosoyaIndex := by
  have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
  rw [(pathGraph n).hosoyaIndex_eq_deleteEdges_add_induce hadj,
    (pathGraphDeleteFirstEdgeIso hn).hosoyaIndex_eq, hosoyaIndex_sum,
    hosoyaIndex_bot, one_mul, (pathGraphInduceDropTwoIso hn).hosoyaIndex_eq]

private lemma cycleGraph_adj_iff_val_aux {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin n,
      (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
    intro a b; have := a.isLt; have := b.isLt
    rcases le_or_gt b a with hba | hab
    · rw [Fin.sub_val_of_le hba]; omega
    · rw [Fin.coe_sub_iff_lt.mpr hab]; omega
  rw [hsub u v, hsub v u]; tauto

private def cycleGraphDeleteEdgeIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).deleteEdges {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} ≃g pathGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.refl_apply, deleteEdges_adj, Set.mem_singleton_iff, pathGraph_adj,
      cycleGraph_adj_iff_val_aux hn, Sym2.eq_iff, Fin.ext_iff]
    have := a.isLt; have := b.isLt; omega

private def cycleGraphInduceDropEdgeIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).induce {w : Fin n | w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨n - 1, by omega⟩} ≃g
      pathGraph (n - 2) where
  toEquiv :=
    { toFun := fun w ↦ ⟨w.val.val - 1, by
        have := Fin.val_ne_of_ne w.property.1; have :=
            Fin.val_ne_of_ne w.property.2; dsimp at *; omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩,
        ⟨by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega⟩⟩
      left_inv := fun w ↦ by have := Fin.val_ne_of_ne w.property.1; ext; dsimp at *; omega
      right_inv := fun _ ↦ by ext; dsimp }
  map_rel_iff' := fun {a b} ↦ by
    change (pathGraph (n - 2)).Adj _ _ ↔ (cycleGraph n).Adj a.val b.val
    rw [pathGraph_adj, cycleGraph_adj_iff_val_aux hn]
    have := Fin.val_ne_of_ne a.property.1; have := Fin.val_ne_of_ne a.property.2
    have := Fin.val_ne_of_ne b.property.1; have := Fin.val_ne_of_ne b.property.2
    dsimp at *; omega

private lemma hosoyaIndex_cycleGraph_eq_path {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).hosoyaIndex =
      (pathGraph n).hosoyaIndex + (pathGraph (n - 2)).hosoyaIndex := by
  have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    (cycleGraph_adj_iff_val_aux hn _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [(cycleGraph n).hosoyaIndex_eq_deleteEdges_add_induce hadj,
    (cycleGraphDeleteEdgeIso hn).hosoyaIndex_eq,
    (cycleGraphInduceDropEdgeIso hn).hosoyaIndex_eq]

private lemma hosoyaIndex_cycleGraph_rec {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph n).hosoyaIndex =
      (cycleGraph (n - 1)).hosoyaIndex + (cycleGraph (n - 2)).hosoyaIndex := by
  rw [hosoyaIndex_cycleGraph_eq_path (by omega),
    hosoyaIndex_cycleGraph_eq_path (by omega),
    hosoyaIndex_cycleGraph_eq_path (by omega),
    hosoyaIndex_pathGraph_rec (n := n) (by omega),
    hosoyaIndex_pathGraph_rec (n := n - 2) (by omega),
    show n - 2 - 1 = n - 1 - 2 by omega]; omega

private lemma matchingPotential_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).matchingPotential = (n : ℝ) / Real.sqrt 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [matchingPotential_def]
  simp_rw [cycleGraph_degree_three_le, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The 3-cycle `cycleGraph 3` has `4` matchings (the empty matching and each of its `3` edges). -/
theorem hosoyaIndex_cycleGraph_three : (cycleGraph 3).hosoyaIndex = 4 := by
  rw [hosoyaIndex_cycleGraph_eq_path (le_refl 3),
    hosoyaIndex_pathGraph_rec (n := 3) (by omega),
    hosoyaIndex_pathGraph_two, hosoyaIndex_pathGraph_one]

private lemma hosoyaIndex_cycleGraph_four : (cycleGraph 4).hosoyaIndex = 7 := by
  rw [hosoyaIndex_cycleGraph_eq_path (by omega),
    hosoyaIndex_pathGraph_rec (n := 4) (by omega),
    hosoyaIndex_pathGraph_rec (n := 3) (by omega),
    hosoyaIndex_pathGraph_two, hosoyaIndex_pathGraph_one]

private lemma four_lt_two_rpow_cycleGraph_three :
    (4 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / Real.sqrt 2) := by
  have ⟨hs2l, _⟩ := sqrt_two_bounds
  have hrew : (3 : ℝ) / Real.sqrt 2 = 3 * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num : (2 : ℝ) ≠ 0)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact (by norm_num [taylor7] :
      (4 : ℝ) < taylor7 ((21213 / 10000 : ℝ) * (693147 / 1000000))).trans_le
    (taylor7_le_two_rpow (by norm_num) (by rw [hrew]; linarith))

private lemma seven_lt_two_rpow_cycleGraph_four :
    (7 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / Real.sqrt 2) := by
  have ⟨hs2l, _⟩ := sqrt_two_bounds
  have hrew : (4 : ℝ) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact (by norm_num [taylor7] :
      (7 : ℝ) < taylor7 ((28284 / 10000 : ℝ) * (693147 / 1000000))).trans_le
    (taylor7_le_two_rpow (by norm_num) (by rw [hrew]; linarith))

private lemma hosoyaIndex_le_two_rpow_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    ((cycleGraph n).hosoyaIndex : ℝ) ≤ (2 : ℝ) ^ (cycleGraph n).matchingPotential := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [matchingPotential_cycleGraph hn]
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | hn5
    · rw [hosoyaIndex_cycleGraph_three]; simpa using four_lt_two_rpow_cycleGraph_three.le
    · rw [hosoyaIndex_cycleGraph_four]; simpa using seven_lt_two_rpow_cycleGraph_four.le
    · have h1 := ih (n - 1) (by omega) (by omega); have h2 := ih (n - 2) (by omega) (by omega)
      rw [matchingPotential_cycleGraph (by omega)] at h1 h2
      have hdiff1 : 1 / Real.sqrt 2 ≤ (n : ℝ) / Real.sqrt 2 - ((n - 1 : ℕ) : ℝ) / Real.sqrt 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring_nf; exact le_rfl
      have hdiff2 : Real.sqrt 2 ≤ (n : ℝ) / Real.sqrt 2 - ((n - 2 : ℕ) : ℝ) / Real.sqrt 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
          show (n : ℝ) / Real.sqrt 2 - ((n : ℝ) - 2) / Real.sqrt 2 = 2 / Real.sqrt 2 by ring,
          le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hosoyaIndex_le_of_branch (hosoyaIndex_cycleGraph_rec hn5).le h1 h2
        hdiff1 hdiff2 scalar_branch_lt_one_path.le

private lemma hosoyaIndex_le_two_rpow_case32 {W : Type u} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {m : ℕ} (hm : G.edgeSet.ncard ≤ m)
    (ih : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U),
      H.edgeSet.ncard < m → (H.hosoyaIndex : ℝ) ≤ (2 : ℝ) ^ H.matchingPotential)
    {u v : W} (huv : G.Adj u v) (hu_max : ∀ z : W, G.degree z ≤ G.degree u)
    (hv_max : ∀ z ∈ G.neighborFinset u, G.degree z ≤ G.degree v)
    (hd3 : G.degree u = 3) (hs2 : G.degree v = 2) :
    (G.hosoyaIndex : ℝ) ≤ (2 : ℝ) ^ G.matchingPotential := by
  classical
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
      G.card_neighborFinset_eq_degree, hs2] : #((G.neighborFinset v).erase u) = 1)
  have hwm : w ∈ (G.neighborFinset v).erase u := hw_eq ▸ Finset.mem_singleton_self w
  have hwu : w ≠ u := (Finset.mem_erase.mp hwm).1
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hwm).2
  have hdw_le3 : G.degree w ≤ 3 := hd3 ▸ hu_max w
  by_cases hdw2 : G.degree w ≤ 2
  · have hih_del := ih (G.deleteEdges {s(u, v)}) ((edgeCount_deleteEdges_lt G huv).trans_le hm)
    have hih_ind := ih (G.induce {x : W | x ≠ u ∧ x ≠ v})
      ((edgeCount_induce_lt_of_adj G huv (s := {x : W | x ≠ u ∧ x ≠ v})
        (fun h ↦ h.1 rfl)).trans_le hm)
    have hloss_del : (Real.sqrt 3 - 1) / 2 ≤
        G.matchingPotential - (G.deleteEdges {s(u, v)}).matchingPotential := by
      rw [matchingPotential_sub_deleteEdges G huv, matchingBranchAlpha_def, hd3, hs2]
      norm_num; linarith
    have hloss_ind : (Real.sqrt 3 + 4 * Real.sqrt 2 - 3) / 2 ≤
        G.matchingPotential - (G.induce {x : W | x ≠ u ∧ x ≠ v}).matchingPotential := by
      have hge := matchingPotential_sub_induce_pair_ge G huv (Su := 2) (Sv := 2)
        (fun z hz ↦ hs2 ▸ hv_max z (Finset.mem_erase.mp hz).2)
        (fun z hz ↦ (Finset.mem_singleton.mp (hw_eq ▸ hz)) ▸ hdw2)
      rw [hd3, hs2] at hge; norm_num at hge ⊢; linarith
    exact hosoyaIndex_le_of_branch (G.hosoyaIndex_eq_deleteEdges_add_induce huv).le
      hih_del hih_ind hloss_del hloss_ind scalar_branch_lt_one_case1a.le
  · have hdw3 : G.degree w = 3 := by omega
    have hnv : G.neighborFinset v = {u, w} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxu : x = u
      · subst hxu; simp [(G.mem_neighborFinset v x).mpr huv.symm]
      · simpa [Finset.mem_erase, hxu] using
          (by rw [hw_eq]; simp : x ∈ (G.neighborFinset v).erase u ↔ x = w)
    have hrec_v := G.hosoyaIndex_eq_induce_add_sum_neighbors v
    rw [hnv, Finset.sum_pair hwu.symm] at hrec_v
    have hih_v := ih (G.induce {x : W | x ≠ v})
      ((edgeCount_induce_lt_of_adj G huv.symm (s := {x : W | x ≠ v}) (fun h ↦ h rfl)).trans_le hm)
    have hih_vu := ih (G.induce {x : W | x ≠ v ∧ x ≠ u})
      ((edgeCount_induce_lt_of_adj G huv.symm (s := {x : W | x ≠ v ∧ x ≠ u})
        (fun h ↦ h.1 rfl)).trans_le hm)
    have hih_vw := ih (G.induce {x : W | x ≠ v ∧ x ≠ w})
      ((edgeCount_induce_lt_of_adj G huv.symm (s := {x : W | x ≠ v ∧ x ≠ w})
        (fun h ↦ h.1 rfl)).trans_le hm)
    have hsqrt_gap : (1 : ℝ) < Real.sqrt 3 - Real.sqrt 2 / 2 := by
      have ⟨_, hs2u⟩ := sqrt_two_bounds; have ⟨hs3l, _⟩ := sqrt_three_bounds; linarith
    have hdrop_v : (1 : ℝ) ≤
        G.matchingPotential - (G.induce {x : W | x ≠ v}).matchingPotential := by
      rw [matchingPotential_sub_induce_erase_one G v, hnv, Finset.sum_pair hwu.symm, hs2, hd3, hdw3]
      norm_num; linarith
    have hdrop_x : ∀ x : W, x ≠ v → G.Adj v x → G.degree x = 3 →
        (2 : ℝ) ≤ G.matchingPotential - (G.induce {z : W | z ≠ v ∧ z ≠ x}).matchingPotential := by
      intro x hxv hvx hdx3
      let Gv := G.induce {z : W | z ≠ v}; let x' : {z : W | z ≠ v} := ⟨x, hxv⟩
      have hdx' : Gv.degree x' = 2 := by
        rw [degree_induce_erase_one G v x']; dsimp [x']; simp [hvx, hdx3]
      have hdrop2 : (1 : ℝ) ≤ Gv.matchingPotential -
          (Gv.induce {z : {z : W | z ≠ v} | z ≠ x'}).matchingPotential := by
        rw [matchingPotential_sub_induce_erase_one Gv x', hdx']
        have hsum_ge : 2 * (Real.sqrt 3 - Real.sqrt 2) ≤
            ∑ z ∈ Gv.neighborFinset x',
              (Real.sqrt (Gv.degree z : ℝ) - Real.sqrt ((Gv.degree z : ℝ) - 1)) :=
          calc (2 : ℝ) * (Real.sqrt 3 - Real.sqrt 2)
              = ∑ _z ∈ Gv.neighborFinset x', (Real.sqrt 3 - Real.sqrt 2) := by
                rw [Finset.sum_const, nsmul_eq_mul, Gv.card_neighborFinset_eq_degree, hdx']
                norm_num
            _ ≤ _ := Finset.sum_le_sum fun z hz ↦ by
                have hdz3 : Gv.degree z ≤ 3 :=
                  (show Gv.degree z ≤ G.degree z.val by
                    rw [degree_induce_erase_one G v z]; split_ifs <;> omega).trans
                    (hd3 ▸ hu_max z.val)
                have hdz1 := pos_degree_of_adj Gv ((Gv.mem_neighborFinset x' z).mp hz).symm
                simpa [show (3 : ℝ) - 1 = 2 by norm_num] using sqrt_sub_sqrt_pred_anti
                  (by exact_mod_cast hdz1) (by exact_mod_cast hdz3 : (Gv.degree z : ℝ) ≤ 3)
        norm_num at hsum_ge ⊢; linarith
      rw [← (induceErasePairIso G v x hxv).matchingPotential_eq]; linarith
    have hpow_le : ∀ (ψ' c : ℝ), c ≤ G.matchingPotential - ψ' →
        (2 : ℝ) ^ ψ' ≤ (2 : ℝ) ^ G.matchingPotential * (2 : ℝ) ^ (-c) := fun ψ' c hc ↦ by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hb_v := hpow_le _ 1 hdrop_v
    have hb_vu := hpow_le _ 2 (hdrop_x u huv.ne huv.symm hd3)
    have hb_vw := hpow_le _ 2 (hdrop_x w hvw.ne.symm hvw hdw3)
    norm_num at hb_v hb_vu hb_vw
    have hcast : (G.hosoyaIndex : ℝ) =
        ((G.induce {x : W | x ≠ v}).hosoyaIndex : ℝ) +
        ((G.induce {x : W | x ≠ v ∧ x ≠ u}).hosoyaIndex : ℝ) +
        ((G.induce {x : W | x ≠ v ∧ x ≠ w}).hosoyaIndex : ℝ) := by
      exact_mod_cast (by omega : G.hosoyaIndex =
        (G.induce {x : W | x ≠ v}).hosoyaIndex +
        (G.induce {x : W | x ≠ v ∧ x ≠ u}).hosoyaIndex +
        (G.induce {x : W | x ≠ v ∧ x ≠ w}).hosoyaIndex)
    linarith

private lemma hosoyaIndex_le_two_rpow_conn_step {W : Type u} [Fintype W] (G : SimpleGraph W)
    {m : ℕ} (hm : G.edgeSet.ncard ≤ m) (hconn : G.Connected)
    (ih : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U),
      H.edgeSet.ncard < m → (H.hosoyaIndex : ℝ) ≤ (2 : ℝ) ^ H.matchingPotential) :
    (G.hosoyaIndex : ℝ) ≤ (2 : ℝ) ^ G.matchingPotential := by
  classical
  by_cases h0 : G.edgeSet.ncard = 0
  · obtain rfl : G = ⊥ := by
      ext a b; simp only [bot_adj, iff_false]; intro hab
      have := (Set.ncard_pos (Set.toFinite G.edgeSet)).mpr ⟨s(a, b), hab⟩; omega
    simp
  · have : Nonempty W := hconn.nonempty
    obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset W)
      (fun z ↦ G.degree z) Finset.univ_nonempty
    have hdu_pos : 0 < G.degree u := by
      obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero h0)
      induction e using Sym2.ind with | _ a b =>
        exact lt_of_lt_of_le (pos_degree_of_adj G he) (hu_max a (Finset.mem_univ a))
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (G.neighborFinset u)
      (fun z ↦ G.degree z)
      (by rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]; exact hdu_pos)
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv_mem
    set d := G.degree u; set s := G.degree v
    have hs1 : 1 ≤ s := pos_degree_of_adj G huv.symm
    have hsd : s ≤ d := hu_max v (Finset.mem_univ v)
    by_cases hspec : (d, s) = (3, 2) ∨ (d, s) = (2, 2)
    · rcases hspec with h32 | h22
      · exact hosoyaIndex_le_two_rpow_case32 G hm ih huv
          (fun z ↦ hu_max z (Finset.mem_univ z)) hv_max
          (congrArg Prod.fst h32) (congrArg Prod.snd h32)
      · have hd2 : G.degree u = 2 := congrArg Prod.fst h22
        have hdeg_le2 : ∀ z : W, G.degree z ≤ 2 := fun z ↦ hd2 ▸ hu_max z (Finset.mem_univ z)
        rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg_le2 with
          hpath | ⟨hcard3, hcyc⟩
        · obtain ⟨e⟩ := hpath; set n := Fintype.card W
          have hn3 : 3 ≤ n := by
            have h2le : 2 ≤ (pathGraph n).degree (e u) := by rw [e.degree_eq u, hd2]
            have hlt : (pathGraph n).degree (e u) < n := by
              simpa using (pathGraph n).degree_lt_card_verts (e u)
            omega
          let x := e.symm ⟨1, by omega⟩; let y := e.symm ⟨0, by omega⟩
          have hxy : G.Adj x y := by
            rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
            exact pathGraph_adj.mpr (Or.inr rfl)
          have hdy : G.degree y = 1 := by
            rw [← e.degree_eq y, e.apply_symm_apply, ← card_neighborFinset_eq_degree,
              show (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} by
                ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton,
                  Fin.ext_iff]; dsimp; omega, Finset.card_singleton]
          have hdx : G.degree x = 2 := by
            rw [← e.degree_eq x, e.apply_symm_apply, ← card_neighborFinset_eq_degree,
              show (pathGraph n).neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩, ⟨2, by omega⟩} by
                ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]; dsimp; omega,
              Finset.card_pair (by simp [Fin.ext_iff])]
          have hloss1 : 1 / Real.sqrt 2 ≤
              G.matchingPotential - (G.deleteEdges {s(x, y)}).matchingPotential := by
            rw [matchingPotential_sub_deleteEdges G hxy, matchingBranchAlpha_def, hdx, hdy,
              show 1 / Real.sqrt 2 = Real.sqrt 2 / 2 by
                rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)]
                nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
            norm_num; linarith
          have hloss2 : Real.sqrt 2 ≤
              G.matchingPotential - (G.induce {z : W | z ≠ x ∧ z ≠ y}).matchingPotential := by
            have hge := matchingPotential_sub_induce_pair_ge G hxy (Su := 2) (Sv := 2)
              (fun z _ ↦ hdeg_le2 z) (fun z _ ↦ hdeg_le2 z)
            rw [hdx, hdy] at hge; norm_num at hge; linarith
          exact hosoyaIndex_le_of_branch
            (G.hosoyaIndex_eq_deleteEdges_add_induce hxy).le
            (ih (G.deleteEdges {s(x, y)}) ((edgeCount_deleteEdges_lt G hxy).trans_le hm))
            (ih (G.induce {z : W | z ≠ x ∧ z ≠ y})
              ((edgeCount_induce_lt_of_adj G hxy (s := {z : W | z ≠ x ∧ z ≠ y})
                (fun h ↦ h.1 rfl)).trans_le hm))
            hloss1 hloss2 scalar_branch_lt_one_path.le
        · obtain ⟨e⟩ := hcyc; rw [e.hosoyaIndex_eq, e.matchingPotential_eq]
          exact hosoyaIndex_le_two_rpow_cycleGraph (Fintype.card W) hcard3
    · push Not at hspec
      have hloss_del : matchingBranchAlpha (d : ℝ) (s : ℝ) ≤
          G.matchingPotential - (G.deleteEdges {s(u, v)}).matchingPotential := by
        rw [matchingPotential_sub_deleteEdges G huv]
      have hloss_ind : matchingBranchBeta (d : ℝ) (s : ℝ) ≤
          G.matchingPotential - (G.induce {w : W | w ≠ u ∧ w ≠ v}).matchingPotential := by
        rw [matchingBranchBeta_def]
        exact matchingPotential_sub_induce_pair_ge G huv
          (fun w hw ↦ hv_max w (Finset.mem_erase.mp hw).2)
          (fun w _ ↦ hu_max w (Finset.mem_univ w))
      exact hosoyaIndex_le_of_branch
        (G.hosoyaIndex_eq_deleteEdges_add_induce huv).le
        (ih (G.deleteEdges {s(u, v)}) ((edgeCount_deleteEdges_lt G huv).trans_le hm))
        (ih (G.induce {w : W | w ≠ u ∧ w ≠ v})
          ((edgeCount_induce_lt_of_adj G huv (s := {w : W | w ≠ u ∧ w ≠ v})
            (fun h ↦ h.1 rfl)).trans_le hm))
        hloss_del hloss_ind
        (two_rpow_neg_matchingBranchAlpha_add_le_one hs1 hsd hspec.2 hspec.1)

private lemma hosoyaIndex_le_two_rpow_aux :
    ∀ m : ℕ, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W),
      G.edgeSet.ncard ≤ m → (G.hosoyaIndex : ℝ) ≤ (2 : ℝ) ^ G.matchingPotential := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W _ G hm; classical
    rw [G.hosoyaIndex_eq_prod_connectedComponent,
      G.matchingPotential_eq_sum_connectedComponent, Nat.cast_prod,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun c _ ↦
      hosoyaIndex_le_two_rpow_conn_step (G.induce c.supp)
        ((edgeCount_induce_le G c.supp).trans hm) c.connected_toSimpleGraph
        (fun H hlt ↦ ih H.edgeSet.ncard hlt H le_rfl)

/-- **Square-root degree bound for total matchings**: for every finite simple graph `G`,
`M(G) ≤ 2 ^ ((1 / 2) * ∑ z, √(G.degree z))`. -/
theorem hosoyaIndex_le_two_rpow_matchingPotential [Fintype V] (G : SimpleGraph V) :
    (G.hosoyaIndex : ℝ) ≤ (2 : ℝ) ^ G.matchingPotential :=
  hosoyaIndex_le_two_rpow_aux G.edgeSet.ncard G le_rfl

/-- **Logarithmic square-root degree bound for total matchings**: for every finite simple graph
`G`, `log₂ M(G) ≤ (1 / 2) * ∑ z, √(G.degree z)`. -/
theorem logb_two_hosoyaIndex_le_matchingPotential [Fintype V] (G : SimpleGraph V) :
    Real.logb 2 (G.hosoyaIndex : ℝ) ≤ G.matchingPotential := by
  have hpos : (0 : ℝ) < (G.hosoyaIndex : ℝ) := by
    exact_mod_cast (by have := G.one_le_hosoyaIndex; omega : 0 < G.hosoyaIndex)
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
  exact G.hosoyaIndex_le_two_rpow_matchingPotential

end DegreeBound

/-! ### 5. Sharpness and Concrete Witnesses -/

section Witnesses

/-- The complete graph `K_2` has matching potential `1`. -/
theorem matchingPotential_top_fin_two : (⊤ : SimpleGraph (Fin 2)).matchingPotential = 1 := by
  classical rw [matchingPotential_def]; simp

/-- Exact sharpness on `1`-regular graphs (perfect matchings): if every vertex of `G` has degree
`1`, then `M(G) = 2 ^ Ψ(G)`. -/
theorem hosoyaIndex_eq_two_rpow_matchingPotential_of_isRegularOfDegree_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 1) :
    (G.hosoyaIndex : ℝ) = (2 : ℝ) ^ G.matchingPotential := by
  classical
  rw [G.hosoyaIndex_eq_prod_connectedComponent,
    G.matchingPotential_eq_sum_connectedComponent, Nat.cast_prod,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  obtain ⟨u, hu⟩ := c.nonempty_supp
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hreg u]; omega :
    0 < #(G.neighborFinset u))
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
  have hwc : w ∈ c.supp := (c.mem_supp_congr_adj huw).mp hu
  have huniq : ∀ {a b x : V}, G.Adj a b → G.Adj a x → b = x := fun {a b x} hab hax ↦ by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hreg a])
    have hb : b = y := Finset.mem_singleton.mp (hy ▸ (G.mem_neighborFinset a b).mpr hab)
    have hx : x = y := Finset.mem_singleton.mp (hy ▸ (G.mem_neighborFinset a x).mpr hax)
    exact hb.trans hx.symm
  have hmem_uw : ∀ x : c.supp, x.val = u ∨ x.val = w := fun x ↦ by
    rcases c.reachable_of_mem_supp hu x.property with ⟨p⟩
    suffices ∀ {a b : V} (q : G.Walk a b), a = u ∨ a = w → b = u ∨ b = w from this p (Or.inl rfl)
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons _ _ _ hxy _ ih =>
      exact ih (ha.elim (fun h ↦ Or.inr (huniq huw (h ▸ hxy)).symm)
        (fun h ↦ Or.inl (huniq huw.symm (h ▸ hxy)).symm))
  let e : G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv :=
        { toFun := fun x ↦ if x.val = u then 0 else 1
          invFun := fun i ↦ if i = 0 then ⟨u, hu⟩ else ⟨w, hwc⟩
          left_inv := fun x ↦ (hmem_uw x).elim (fun h ↦ by simp [h, Subtype.ext_iff])
            (fun h ↦ by simp [h, huw.ne.symm, Subtype.ext_iff])
          right_inv := fun i ↦ by fin_cases i <;> simp [huw.ne.symm] }
      map_rel_iff' := fun {a b} ↦ by
        rcases hmem_uw a with ha | ha <;> rcases hmem_uw b with hb | hb <;>
          simp [ha, hb, huw, huw.symm, huw.ne.symm] }
  rw [e.hosoyaIndex_eq, e.matchingPotential_eq,
    hosoyaIndex_top_fin_two, matchingPotential_top_fin_two]; norm_num

/-- Strict inequality witness: `C_3` satisfies `M(C_3) = 4 < 2 ^ (3 / √2) = 2 ^ Ψ(C_3)`. -/
theorem hosoyaIndex_lt_two_rpow_matchingPotential_cycleGraph_three :
    ((cycleGraph 3).hosoyaIndex : ℝ) < (2 : ℝ) ^ (cycleGraph 3).matchingPotential := by
  rw [hosoyaIndex_cycleGraph_three, matchingPotential_cycleGraph (le_refl 3)]
  simpa using four_lt_two_rpow_cycleGraph_three

end Witnesses

end SimpleGraph
