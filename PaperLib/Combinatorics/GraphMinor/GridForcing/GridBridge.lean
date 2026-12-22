/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.GridForcing.GridAbsorb

/-!
# Cluster-Partition Direct-Edge and One-Step Bridge Dichotomy

This module develops domain-restricted inter-cluster edge weights and minor-based degree and cut
dichotomies for finite cluster partitions in `K_t`-minor-free graphs under standard Lean axioms:

1. **Domain-restricted inter-cluster weights** (`restrictedWtBetween`): counts `H`-edges from a
   cluster `x` into `(D i) ∩ (active x)` for a target-domain restriction `active`.
2. **Cluster-partition cut algebra and minor degree bounds**:
   - `sum_cutM_eq_sum_wtBetween_add_cutM_sdiff`: decomposes `∑ i ∈ I, cutM H (D i)` into ordered
     inter-family edge weights plus `cutM H (π \ I.biUnion D)`.
   - `card_activePairs_le_of_not_isMinor_completeGraph`: bounds the number of active ordered pairs
     between disjoint connected cluster families by `2 * 2 ^ t * ∑ i ∈ I, #(clusterComps H (D i))`.
   - `exists_heavy_direct_edge_of_not_isMinor_completeGraph`: extracts a heavy direct pair
     `b ≤ 4 * 2 ^ t * wtBetween H (D i₁) (D i₂)` when internal inter-family edges carry at least
     half of `∑ i ∈ I, cutM H (D i)`.
   - `card_highDegree_clusters_le_of_not_isMinor_completeGraph`: bipartite minor degree bound
     `(k - 2 ^ t) * #R ≤ 2 ^ t * ∑ i ∈ I, #(clusterComps H (D i))` for exterior clusters adjacent
     to at least `k` families `D i`.
3. **Direct-edge vs. one-step bridge dichotomy** (`exists_merge_bridge`): given parameterized
   sparsity, absorption, interior-weight, and degree bounds in the feasible regime, either there
   is a heavy direct pair `(i₁, i₂)` or a pair `(i₁, i₂)` bridged by exterior clusters `X`
   carrying large restricted flow `∑ x ∈ X, min (restrictedWtBetween ...) ...`.

## Main definitions

* `restrictedWtBetween`

## Main results

* `restrictedWtBetween_def`, `restrictedWtBetween_empty_target`,
  `restrictedWtBetween_eq_wtBetween_of_subset`, `restrictedWtBetween_le`,
  `restrictedWtBetween_pos_iff_nonempty`
* `sum_cutM_eq_sum_wtBetween_add_cutM_sdiff`
* `card_activePairs_le_of_not_isMinor_completeGraph`
* `exists_heavy_direct_edge_of_not_isMinor_completeGraph`
* `card_highDegree_clusters_le_of_not_isMinor_completeGraph`
* `exists_merge_bridge`

## References

* C. Chekuri and J. Chuzhoy, *Polynomial Bounds for the Grid-Minor Theorem*, J. ACM **63** (2016),
  no. 5, Art. 40, doi:10.1145/2820609.
* R. Diestel, T. R. Jensen, K. Yu. Gorbunov, and C. Thomassen, *Highly Connected Sets and the
  Excluded Grid Theorem*, J. Combin. Theory Ser. B **75** (1999), no. 1, 61–73,
  doi:10.1006/jctb.1998.1862.
* R. Diestel, *Graph Theory*, Springer, 2025, doi:10.1007/978-3-662-70107-2.
-/

open scoped Finset

public section

namespace PaperLib.Combinatorics.GraphMinor.GridForcing

open _root_.SimpleGraph

section RestrictedWeight

variable {V ι : Type*}

/-- Edge weight from cluster `x` to cluster family `D i` restricted to the target domain
`active x`. -/
@[expose] def restrictedWtBetween [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (active : Finset V → Finset (Finset V))
    (D : ι → Finset (Finset V)) (x : Finset V) (i : ι) : ℕ :=
  wtBetween H {x} (D i ∩ active x)

/-- Unfolding formula for `restrictedWtBetween`. -/
theorem restrictedWtBetween_def [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (active : Finset V → Finset (Finset V))
    (D : ι → Finset (Finset V)) (x : Finset V) (i : ι) :
    restrictedWtBetween H active D x i = wtBetween H {x} (D i ∩ active x) := rfl

/-- When the target domain vanishes at `x`, `restrictedWtBetween` vanishes. -/
@[simp]
theorem restrictedWtBetween_empty_target [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {active : Finset V → Finset (Finset V)}
    {D : ι → Finset (Finset V)} {x : Finset V} (hx : active x = ∅) (i : ι) :
    restrictedWtBetween H active D x i = 0 := by
  simp [restrictedWtBetween, hx]

/-- When `D i ⊆ active x`, `restrictedWtBetween` agrees with the unrestricted weight
`wtBetween H {x} (D i)`. -/
theorem restrictedWtBetween_eq_wtBetween_of_subset [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {active : Finset V → Finset (Finset V)}
    {D : ι → Finset (Finset V)} {x : Finset V} {i : ι} (hsub : D i ⊆ active x) :
    restrictedWtBetween H active D x i = wtBetween H {x} (D i) := by
  rw [restrictedWtBetween, Finset.inter_eq_left.mpr hsub]

/-- Restricting the target domain can only decrease the inter-cluster edge weight. -/
theorem restrictedWtBetween_le [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π : Finset (Finset V)} (hpart : IsClusterPartition π)
    (active : Finset V → Finset (Finset V)) {D : ι → Finset (Finset V)}
    {x : Finset V} {i : ι} (hxπ : x ∈ π) (hDi : D i ⊆ π) (hxDi : x ∉ D i) :
    restrictedWtBetween H active D x i ≤ wtBetween H {x} (D i) := by
  rw [restrictedWtBetween,
    wtBetween_singleton_left H hpart hxπ (Finset.inter_subset_left.trans hDi)
      (fun h ↦ hxDi (Finset.mem_inter.mp h).1),
    wtBetween_singleton_left H hpart hxπ hDi hxDi]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_left

/-- Positive `restrictedWtBetween` implies that `D i ∩ active x` is nonempty (and equals
nonemptiness when every cluster in `active x` sends at least one edge to `x`). -/
theorem restrictedWtBetween_pos_iff_nonempty [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {π : Finset (Finset V)} (hpart : IsClusterPartition π)
    {active : Finset V → Finset (Finset V)} {D : ι → Finset (Finset V)}
    {x : Finset V} {i : ι} (hxπ : x ∈ π) (hDi : D i ⊆ π) (hxDi : x ∉ D i)
    (hpos : ∀ C ∈ active x, 0 < #(edgeBetween H x C)) :
    0 < restrictedWtBetween H active D x i ↔ (D i ∩ active x).Nonempty := by
  rw [restrictedWtBetween,
    wtBetween_singleton_left H hpart hxπ (Finset.inter_subset_left.trans hDi)
      (fun h ↦ hxDi (Finset.mem_inter.mp h).1)]
  constructor
  · intro hsum
    obtain ⟨C, hC, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact (hpos C (Finset.mem_inter.mp hC).2).trans_le
      (Finset.single_le_sum (f := fun B ↦ #(edgeBetween H x B))
        (fun _ _ ↦ Nat.zero_le _) hC)

end RestrictedWeight

section CutAndMinorBounds

variable {V ι : Type*}

/-- Cut decomposition for a family of pairwise-disjoint cluster subsets `(D i)_{i ∈ I}` of a
cluster partition `π`: the sum of their boundary cuts equals the sum of ordered inter-family
edge weights plus the boundary cut of the exterior `π \ I.biUnion D`. -/
theorem sum_cutM_eq_sum_wtBetween_add_cutM_sdiff [Fintype V] [DecidableEq V] [DecidableEq ι]
    (H : SimpleGraph V) [DecidableRel H.Adj] {π : Finset (Finset V)}
    (hpart : IsClusterPartition π) {I : Finset ι} {D : ι → Finset (Finset V)}
    (hD_sub : ∀ i ∈ I, D i ⊆ π) (hD_disj : (I : Set ι).PairwiseDisjoint D) :
    ∑ i ∈ I, cutM H (D i) =
      (∑ i ∈ I, ∑ j ∈ I.erase i, wtBetween H (D i) (D j)) + cutM H (π \ I.biUnion D) := by
  let U_all : Finset (Finset V) := I.biUnion D
  let S_clean : Finset (Finset V) := π \ U_all
  have hU_sub : U_all ⊆ π := Finset.biUnion_subset.mpr hD_sub
  have hS_sub : S_clean ⊆ π := Finset.sdiff_subset
  have hper (i : ι) (hi : i ∈ I) :
      cutM H (D i) =
        (∑ j ∈ I.erase i, wtBetween H (D i) (D j)) + wtBetween H (D i) S_clean := by
    rw [cutM_eq_wtBetween_sdiff H hpart (hD_sub i hi),
      wtBetween_eq_sum H hpart (hD_sub i hi) Finset.sdiff_subset Finset.disjoint_sdiff]
    have hsp : π \ D i = ((I.erase i).biUnion D) ∪ S_clean := by
      ext C
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase,
        S_clean, U_all]
      constructor
      · rintro ⟨hCπ, hCnDi⟩
        by_cases hCU : ∃ j ∈ I, C ∈ D j
        · rcases hCU with ⟨j, hjI, hCDj⟩
          exact Or.inl ⟨j, ⟨fun h ↦ hCnDi (h ▸ hCDj), hjI⟩, hCDj⟩
        · exact Or.inr ⟨hCπ, hCU⟩
      · rintro (⟨j, ⟨hne, hjI⟩, hCDj⟩ | ⟨hCπ, hCnU⟩)
        · exact ⟨hD_sub j hjI hCDj, Finset.disjoint_right.mp (hD_disj hi hjI hne.symm) hCDj⟩
        · exact ⟨hCπ, fun hCDi ↦ hCnU ⟨i, hi, hCDi⟩⟩
    have hdisj_sp : Disjoint ((I.erase i).biUnion D) S_clean :=
      Finset.disjoint_left.mpr fun C h1 h2 ↦ by
        rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, hCDj⟩
        exact (Finset.mem_sdiff.mp h2).2
          (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_erase.mp hj).2, hCDj⟩)
    rw [hsp, Finset.sum_congr rfl fun C _ ↦ Finset.sum_union hdisj_sp, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_congr rfl fun C _ ↦
          Finset.sum_biUnion (hD_disj.subset (by exact_mod_cast Finset.erase_subset i I)),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_erase.mp hj with ⟨hne, hjI⟩
      exact (wtBetween_eq_sum H hpart (hD_sub i hi) (hD_sub j hjI)
        (hD_disj hi hjI hne.symm)).symm
    · exact (wtBetween_eq_sum H hpart (hD_sub i hi) hS_sub
        (Finset.disjoint_sdiff.mono_left (Finset.subset_biUnion_of_mem D hi))).symm
  have hcutS : cutM H S_clean = ∑ i ∈ I, wtBetween H (D i) S_clean := by
    rw [cutM_sdiff H hpart hU_sub, cutM_eq_wtBetween_sdiff H hpart hU_sub,
      wtBetween_eq_sum H hpart hU_sub hS_sub Finset.disjoint_sdiff,
      Finset.sum_biUnion hD_disj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (wtBetween_eq_sum H hpart (hD_sub i hi) hS_sub
      (Finset.disjoint_sdiff.mono_left (Finset.subset_biUnion_of_mem D hi))).symm
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, hcutS]

/-- Disjointness and connectedness helper for the connected components of `D i` (`i ∈ I`). -/
private lemma compAll_props [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {π : Finset (Finset V)} (hpart : IsClusterPartition π)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    {I : Finset ι} {D : ι → Finset (Finset V)}
    (hD_sub : ∀ i ∈ I, D i ⊆ π) (hD_disj : (I : Set ι).PairwiseDisjoint D) :
    let CompAll := I.sigma fun i ↦ clusterComps H (D i)
    let compVerts : (Σ _ : ι, Finset (Finset V)) → Finset V := fun p ↦ p.2.biUnion id
    (∀ p ∈ CompAll, (compVerts p).Nonempty) ∧
    (∀ p ∈ CompAll, (H.induce (compVerts p : Set V)).Connected) ∧
    (CompAll : Set (Σ _ : ι, Finset (Finset V))).PairwiseDisjoint compVerts := by
  intro CompAll compVerts
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hi, hK⟩
    have hc := clusterComps_props hpart (hD_sub p.1 hi) hC_conn
    obtain ⟨C, hCK⟩ := (hc.1 p.2 hK).1
    obtain ⟨v, hv⟩ := hpart.1 C (hD_sub p.1 hi ((hc.1 p.2 hK).2 hCK))
    exact ⟨v, Finset.mem_biUnion.mpr ⟨C, hCK, hv⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hi, hK⟩
    exact (clusterComps_props hpart (hD_sub p.1 hi) hC_conn).2.2.2.2.1 p.2 hK
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁) with ⟨hi₁, hK₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂) with ⟨hi₂, hK₂⟩
    have hc₁ := clusterComps_props hpart (hD_sub p₁.1 hi₁) hC_conn
    have hc₂ := clusterComps_props hpart (hD_sub p₂.1 hi₂) hC_conn
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv1 with ⟨C₁, hC₁, hvC₁⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨C₂, hC₂, hvC₂⟩
    have hCne : C₁ ≠ C₂ := by
      intro heq; subst heq
      by_cases hi : p₁.1 = p₂.1
      · rcases p₁ with ⟨i₁, K₁⟩; rcases p₂ with ⟨i₂, K₂⟩
        dsimp only at hi; subst hi
        have hKne : K₁ ≠ K₂ := fun h ↦ hne (by subst h; rfl)
        exact Finset.disjoint_left.mp (hc₁.2.1 hK₁ hK₂ hKne) hC₁ hC₂
      · exact Finset.disjoint_left.mp (hD_disj hi₁ hi₂ hi)
          ((hc₁.1 p₁.2 hK₁).2 hC₁) ((hc₂.1 p₂.2 hK₂).2 hC₂)
    exact Finset.disjoint_left.mp (hpart.2.1 (hD_sub p₁.1 hi₁ ((hc₁.1 p₁.2 hK₁).2 hC₁))
      (hD_sub p₂.1 hi₂ ((hc₂.1 p₂.2 hK₂).2 hC₂)) hCne) hvC₁ hvC₂

/-- In a `K_t`-minor-free graph (`1 ≤ t`), the number of ordered distinct pairs `(i, j) ∈ I ×ˢ I`
with `0 < wtBetween H (D i) (D j)` is at most
`2 * 2 ^ t * ∑ i ∈ I, #(clusterComps H (D i))`. -/
theorem card_activePairs_le_of_not_isMinor_completeGraph [Fintype V] [DecidableEq V]
    [DecidableEq ι] {H : SimpleGraph V} [DecidableRel H.Adj] {π : Finset (Finset V)} {t : ℕ}
    (ht : 1 ≤ t) (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    {I : Finset ι} {D : ι → Finset (Finset V)}
    (hD_sub : ∀ i ∈ I, D i ⊆ π) (hD_disj : (I : Set ι).PairwiseDisjoint D) :
    #((I ×ˢ I).filter fun p : ι × ι ↦ p.1 ≠ p.2 ∧ 0 < wtBetween H (D p.1) (D p.2)) ≤
      2 * 2 ^ t * ∑ i ∈ I, #(clusterComps H (D i)) := by
  classical
  let CompAll : Finset (Σ _ : ι, Finset (Finset V)) :=
    I.sigma fun i ↦ clusterComps H (D i)
  let compVerts : (Σ _ : ι, Finset (Finset V)) → Finset V := fun p ↦ p.2.biUnion id
  obtain ⟨hCV_ne, hCV_conn, hCV_disj⟩ := compAll_props hpart hC_conn hD_sub hD_disj
  let Gc : SimpleGraph CompAll :=
    { Adj := fun p q ↦ p ≠ q ∧ (edgeBetween H (compVerts p.val) (compVerts q.val)).Nonempty
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeBetween_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hGc_minor : IsMinor Gc H := by
    refine ⟨fun p ↦ (compVerts p.val : Set V), ?_, ?_, ?_, ?_⟩
    · intro p; exact Finset.coe_nonempty.mpr (hCV_ne p.val p.property)
    · intro p; exact hCV_conn p.val p.property
    · intro p q hne
      exact Finset.disjoint_coe.mpr (hCV_disj p.property q.property (fun h ↦ hne (Subtype.ext h)))
    · intro p q hadj
      obtain ⟨e, he⟩ := hadj.2
      rcases e with ⟨u, v⟩
      rw [mem_edgeBetween] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, hu, v, hv, he.1⟩
      · exact ⟨v, hv, u, hu, he.1.symm⟩
  have hGc_free : ¬ IsMinor (completeGraph (Fin t)) Gc := fun hm ↦ hfree (hm.trans hGc_minor)
  have hGc_edges := card_ordered_adj_le_of_not_isMinor_completeGraph ht hGc_free
  let P_act := (I ×ˢ I).filter fun p : ι × ι ↦
    p.1 ≠ p.2 ∧ 0 < wtBetween H (D p.1) (D p.2)
  let adjPairs := (Finset.univ ×ˢ Finset.univ).filter fun pq : CompAll × CompAll ↦
    Gc.Adj pq.1 pq.2
  have hsurj : P_act ⊆ adjPairs.image fun pq ↦ (pq.1.val.1, pq.2.val.1) := by
    intro ⟨i, j⟩ hij
    rcases Finset.mem_filter.mp hij with ⟨hIJ, hne, hwt⟩
    rcases Finset.mem_product.mp hIJ with ⟨hi, hj⟩
    have hci := clusterComps_props hpart (hD_sub i hi) hC_conn
    have hcj := clusterComps_props hpart (hD_sub j hj) hC_conn
    rw [wtBetween_eq_sum H hpart (hD_sub i hi) (hD_sub j hj) (hD_disj hi hj hne),
      ← hci.2.2.1, Finset.sum_biUnion hci.2.1] at hwt
    simp only [id_eq] at hwt
    have hex1 : ∃ K₁ ∈ clusterComps H (D i),
        0 < ∑ C ∈ K₁, ∑ D' ∈ D j, #(edgeBetween H C D') := by
      by_contra hall; push Not at hall
      have hz : ∑ K₁ ∈ clusterComps H (D i),
          ∑ C ∈ K₁, ∑ D' ∈ D j, #(edgeBetween H C D') = 0 :=
        Finset.sum_eq_zero fun K₁ hK₁ ↦ Nat.eq_zero_of_le_zero (hall K₁ hK₁)
      omega
    obtain ⟨K₁, hK₁, hpos1⟩ := hex1
    rw [← hcj.2.2.1, Finset.sum_congr rfl fun C _ ↦ Finset.sum_biUnion hcj.2.1,
      Finset.sum_comm] at hpos1
    simp only [id_eq] at hpos1
    have hex2 : ∃ K₂ ∈ clusterComps H (D j),
        0 < ∑ C ∈ K₁, ∑ D' ∈ K₂, #(edgeBetween H C D') := by
      by_contra hall; push Not at hall
      have hz : ∑ K₂ ∈ clusterComps H (D j),
          ∑ C ∈ K₁, ∑ D' ∈ K₂, #(edgeBetween H C D') = 0 :=
        Finset.sum_eq_zero fun K₂ hK₂ ↦ Nat.eq_zero_of_le_zero (hall K₂ hK₂)
      omega
    obtain ⟨K₂, hK₂, hpos2⟩ := hex2
    have hK₁sub := (hci.1 K₁ hK₁).2.trans (hD_sub i hi)
    have hK₂sub := (hcj.1 K₂ hK₂).2.trans (hD_sub j hj)
    have hKdisj : Disjoint K₁ K₂ :=
      (hD_disj hi hj hne).mono (hci.1 K₁ hK₁).2 (hcj.1 K₂ hK₂).2
    rw [← wtBetween_eq_sum H hpart hK₁sub hK₂sub hKdisj] at hpos2
    let p₁ : CompAll := ⟨⟨i, K₁⟩, Finset.mem_sigma.mpr ⟨hi, hK₁⟩⟩
    let p₂ : CompAll := ⟨⟨j, K₂⟩, Finset.mem_sigma.mpr ⟨hj, hK₂⟩⟩
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (fun z : CompAll ↦ z.val.1) h)
    refine Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hpne, Finset.card_pos.mp hpos2⟩, rfl⟩
  calc #P_act ≤ #(adjPairs.image fun pq ↦ (pq.1.val.1, pq.2.val.1)) := Finset.card_le_card hsurj
    _ ≤ #adjPairs := Finset.card_image_le
    _ ≤ 2 * 2 ^ t * Fintype.card CompAll := hGc_edges
    _ = 2 * 2 ^ t * #CompAll := by rw [Fintype.card_coe]
    _ = 2 * 2 ^ t * ∑ i ∈ I, #(clusterComps H (D i)) := by rw [Finset.card_sigma]

/-- Direct-edge dichotomy step: if `(D i)_{i ∈ I}` is a nonempty family of pairwise-disjoint
nonempty cluster subsets of `π` in a `K_t`-minor-free graph (`1 ≤ t`) whose connected components
each have boundary cut at least `b > 0`, and internal inter-family edge weight carries at least
half of `∑ i ∈ I, cutM H (D i)`, then some distinct pair `i₁, i₂ ∈ I` satisfies
`b ≤ 4 * 2 ^ t * wtBetween H (D i₁) (D i₂)`. -/
theorem exists_heavy_direct_edge_of_not_isMinor_completeGraph [Fintype V] [DecidableEq V]
    [DecidableEq ι] {H : SimpleGraph V} [DecidableRel H.Adj] {π : Finset (Finset V)} {t b : ℕ}
    (ht : 1 ≤ t) (hb : 0 < b) (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    {I : Finset ι} {D : ι → Finset (Finset V)}
    (hI_ne : I.Nonempty) (hD_sub : ∀ i ∈ I, D i ⊆ π)
    (hD_disj : (I : Set ι).PairwiseDisjoint D) (hD_ne : ∀ i ∈ I, (D i).Nonempty)
    (hcomp_bd : ∀ i ∈ I, ∀ K ∈ clusterComps H (D i), b ≤ cutM H K)
    (hdir : ∑ i ∈ I, cutM H (D i) ≤
      2 * ∑ i ∈ I, ∑ j ∈ I.erase i, wtBetween H (D i) (D j)) :
    ∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧ b ≤ 4 * 2 ^ t * wtBetween H (D i₁) (D i₂) := by
  classical
  let C_tot : ℕ := ∑ i ∈ I, #(clusterComps H (D i))
  have hComp_pos : 0 < C_tot := by
    obtain ⟨i₀, hi₀⟩ := hI_ne
    have hc_props := clusterComps_props hpart (hD_sub i₀ hi₀) hC_conn
    obtain ⟨C₀, hC₀⟩ := hD_ne i₀ hi₀
    have hmem : C₀ ∈ (clusterComps H (D i₀)).biUnion id := hc_props.2.2.1.symm ▸ hC₀
    rcases Finset.mem_biUnion.mp hmem with ⟨K₀, hK₀, -⟩
    have hpos_i₀ : 0 < #(clusterComps H (D i₀)) := Finset.card_pos.mpr ⟨K₀, hK₀⟩
    exact hpos_i₀.trans_le
      (Finset.single_le_sum (f := fun i ↦ #(clusterComps H (D i))) (fun _ _ ↦ Nat.zero_le _) hi₀)
  have hEtot_ge : C_tot * b ≤ ∑ i ∈ I, cutM H (D i) := by
    dsimp only [C_tot]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hc := clusterComps_props hpart (hD_sub i hi) hC_conn
    rw [hc.2.2.2.2.2]
    calc #(clusterComps H (D i)) * b
        = ∑ _K ∈ clusterComps H (D i), b := by simp
      _ ≤ ∑ K ∈ clusterComps H (D i), cutM H K :=
          Finset.sum_le_sum fun K hK ↦ hcomp_bd i hi K hK
  let E_dir : ℕ := ∑ i ∈ I, ∑ j ∈ I.erase i, wtBetween H (D i) (D j)
  let P_act := (I ×ˢ I).filter fun p : ι × ι ↦
    p.1 ≠ p.2 ∧ 0 < wtBetween H (D p.1) (D p.2)
  have hP_card : #P_act ≤ 2 * 2 ^ t * C_tot :=
    card_activePairs_le_of_not_isMinor_completeGraph ht hpart hfree hC_conn hD_sub hD_disj
  have hEdir_sum : E_dir = ∑ p ∈ P_act, wtBetween H (D p.1) (D p.2) := by
    have h1 : E_dir = ∑ p ∈ (I ×ˢ I).filter (fun p : ι × ι ↦ p.1 ≠ p.2),
        wtBetween H (D p.1) (D p.2) := by
      dsimp only [E_dir]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hne, hj⟩ ↦ ⟨hj, hne.symm⟩, fun ⟨hj, hne⟩ ↦ ⟨hne.symm, hj⟩⟩
    rw [h1]
    symm
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hIJ, hne, _⟩
      exact Finset.mem_filter.mpr ⟨hIJ, hne⟩
    · rcases Finset.mem_filter.mp hp with ⟨hIJ, hne⟩
      by_contra hnz
      exact hnot (Finset.mem_filter.mpr ⟨hIJ, hne, Nat.pos_of_ne_zero hnz⟩)
  have hEdir_pos : 0 < E_dir := by
    have : 0 < C_tot * b := Nat.mul_pos hComp_pos hb
    omega
  have hP_ne : P_act.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hEdir_sum
    omega
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image P_act
    (fun p ↦ wtBetween H (D p.1) (D p.2)) hP_ne
  have hsum_le : E_dir ≤ #P_act * wtBetween H (D p₀.1) (D p₀.2) := by
    rw [hEdir_sum]
    calc ∑ p ∈ P_act, wtBetween H (D p.1) (D p.2)
        ≤ ∑ _p ∈ P_act, wtBetween H (D p₀.1) (D p₀.2) := Finset.sum_le_sum hmax
      _ = #P_act * wtBetween H (D p₀.1) (D p₀.2) := by simp
  have hle1 : E_dir ≤ 2 * 2 ^ t * C_tot * wtBetween H (D p₀.1) (D p₀.2) :=
    hsum_le.trans (Nat.mul_le_mul_right _ hP_card)
  have hmul : C_tot * b ≤ C_tot * (4 * 2 ^ t * wtBetween H (D p₀.1) (D p₀.2)) := by
    have h1 : C_tot * b ≤ 2 * E_dir := hEtot_ge.trans hdir
    have h2 : 2 * E_dir ≤ C_tot * (4 * 2 ^ t * wtBetween H (D p₀.1) (D p₀.2)) := by
      have := Nat.mul_le_mul_left 2 hle1
      linarith
    exact h1.trans h2
  rcases Finset.mem_filter.mp hp₀ with ⟨hIJ, hne, _⟩
  rcases Finset.mem_product.mp hIJ with ⟨hi₁, hi₂⟩
  exact ⟨p₀.1, hi₁, p₀.2, hi₂, hne, Nat.le_of_mul_le_mul_left hmul hComp_pos⟩

/-- Bipartite minor degree bound for exterior clusters: in a `K_t`-minor-free graph (`1 ≤ t`), if
every cluster `x ∈ R ⊆ π \ I.biUnion D` sends edges to at least `k` distinct families `D i`
(`i ∈ I`), then `(k - 2 ^ t) * #R ≤ 2 ^ t * ∑ i ∈ I, #(clusterComps H (D i))`. -/
theorem card_highDegree_clusters_le_of_not_isMinor_completeGraph [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {π : Finset (Finset V)} {t k : ℕ}
    (ht : 1 ≤ t) (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    {I : Finset ι} {D : ι → Finset (Finset V)}
    (hD_sub : ∀ i ∈ I, D i ⊆ π) (hD_disj : (I : Set ι).PairwiseDisjoint D)
    {R : Finset (Finset V)} (hR_sub : R ⊆ π \ I.biUnion D)
    (hdeg : ∀ x ∈ R, k ≤ #(I.filter fun i ↦ 0 < wtBetween H {x} (D i))) :
    (k - 2 ^ t) * #R ≤ 2 ^ t * ∑ i ∈ I, #(clusterComps H (D i)) := by
  classical
  let d : ℕ := 2 ^ t
  by_cases hk : k ≤ d
  · have hz : k - d = 0 := Nat.sub_eq_zero_of_le hk
    rw [hz, zero_mul]
    exact Nat.zero_le _
  let U_all : Finset (Finset V) := I.biUnion D
  have hU_sub : U_all ⊆ π := Finset.biUnion_subset.mpr hD_sub
  have hRS_sub : R ⊆ π := hR_sub.trans Finset.sdiff_subset
  let CompAll : Finset (Σ _ : ι, Finset (Finset V)) :=
    I.sigma fun i ↦ clusterComps H (D i)
  let C_tot : ℕ := #CompAll
  have hComp_card : C_tot = ∑ i ∈ I, #(clusterComps H (D i)) :=
    Finset.card_sigma I (fun i ↦ clusterComps H (D i))
  let compVerts : (Σ _ : ι, Finset (Finset V)) → Finset V := fun p ↦ p.2.biUnion id
  obtain ⟨hCV_ne, hCV_conn, hCV_disj⟩ := compAll_props hpart hC_conn hD_sub hD_disj
  let GB : SimpleGraph (CompAll ⊕ R) :=
    { Adj := fun a b ↦ match a, b with
        | Sum.inl p, Sum.inr x => (edgeBetween H (compVerts p.val) x.val).Nonempty
        | Sum.inr x, Sum.inl p => (edgeBetween H x.val (compVerts p.val)).Nonempty
        | _, _ => False
      symm := ⟨fun a b h ↦ by
        rcases a with p | x <;> rcases b with q | y <;>
          first | exact h | (dsimp only at h ⊢; rw [edgeBetween_comm]; exact h)⟩
      loopless := ⟨fun a ↦ by cases a <;> simp⟩ }
  have hGB_minor : IsMinor GB H := by
    refine ⟨fun a ↦ match a with
      | Sum.inl p => (compVerts p.val : Set V)
      | Sum.inr x => (x.val : Set V), ?_, ?_, ?_, ?_⟩
    · rintro (p | x)
      · exact Finset.coe_nonempty.mpr (hCV_ne p.val p.property)
      · exact Finset.coe_nonempty.mpr (hpart.1 x.val (hRS_sub x.property))
    · rintro (p | x)
      · exact hCV_conn p.val p.property
      · exact hC_conn x.val (hRS_sub x.property)
    · rintro (p₁ | x₁) (p₂ | x₂) hne
      · exact Finset.disjoint_coe.mpr (hCV_disj p₁.property p₂.property
          (fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))))
      · refine Finset.disjoint_coe.mpr (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_)
        rcases Finset.mem_biUnion.mp hv1 with ⟨C, hC, hvC⟩
        rcases Finset.mem_sigma.mp p₁.property with ⟨hi, hK⟩
        have hc := clusterComps_props hpart (hD_sub p₁.val.1 hi) hC_conn
        have hCU : C ∈ U_all :=
          Finset.mem_biUnion.mpr ⟨p₁.val.1, hi, (hc.1 p₁.val.2 hK).2 hC⟩
        have hxS := hR_sub x₂.property
        have hCne : C ≠ x₂.val := fun h ↦ (Finset.mem_sdiff.mp hxS).2 (h ▸ hCU)
        exact Finset.disjoint_left.mp (hpart.2.1 (hU_sub hCU) (hRS_sub x₂.property) hCne) hvC hv2
      · refine Finset.disjoint_coe.mpr (Finset.disjoint_right.mpr fun v hv2 hv1 ↦ ?_)
        rcases Finset.mem_biUnion.mp hv2 with ⟨C, hC, hvC⟩
        rcases Finset.mem_sigma.mp p₂.property with ⟨hi, hK⟩
        have hc := clusterComps_props hpart (hD_sub p₂.val.1 hi) hC_conn
        have hCU : C ∈ U_all :=
          Finset.mem_biUnion.mpr ⟨p₂.val.1, hi, (hc.1 p₂.val.2 hK).2 hC⟩
        have hxS := hR_sub x₁.property
        have hCne : x₁.val ≠ C := fun h ↦ (Finset.mem_sdiff.mp hxS).2 (h ▸ hCU)
        exact Finset.disjoint_left.mp (hpart.2.1 (hRS_sub x₁.property) (hU_sub hCU) hCne) hv1 hvC
      · exact Finset.disjoint_coe.mpr (hpart.2.1 (hRS_sub x₁.property) (hRS_sub x₂.property)
          (fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))))
    · rintro (p₁ | x₁) (p₂ | x₂) hadj
      · exact False.elim hadj
      · obtain ⟨e, he⟩ := hadj
        rcases e with ⟨u, v⟩
        rw [mem_edgeBetween] at he
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨u, hu, v, hv, he.1⟩
        · exact ⟨v, hv, u, hu, he.1.symm⟩
      · obtain ⟨e, he⟩ := hadj
        rcases e with ⟨u, v⟩
        rw [mem_edgeBetween] at he
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨u, hu, v, hv, he.1⟩
        · exact ⟨v, hv, u, hu, he.1.symm⟩
      · exact False.elim hadj
  have hGB_free : ¬ IsMinor (completeGraph (Fin t)) GB := fun hm ↦ hfree (hm.trans hGB_minor)
  have hGB_edges := card_ordered_adj_le_of_not_isMinor_completeGraph ht hGB_free
  have hdeg_R : ∀ x : R,
      k ≤ #(Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)) := by
    intro x
    refine (hdeg x.val x.property).trans ?_
    have hsurj : (I.filter fun i ↦ 0 < wtBetween H {x.val} (D i)) ⊆
        (Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)).image
          fun p ↦ p.val.1 := by
      intro i hi_f
      rcases Finset.mem_filter.mp hi_f with ⟨hiI, hwt⟩
      have hc := clusterComps_props hpart (hD_sub i hiI) hC_conn
      have hxS := hR_sub x.property
      have hxnDi : x.val ∉ D i := fun h ↦
        (Finset.mem_sdiff.mp hxS).2 (Finset.mem_biUnion.mpr ⟨i, hiI, h⟩)
      rw [wtBetween_singleton_left H hpart (hRS_sub x.property) (hD_sub i hiI) hxnDi,
        ← hc.2.2.1, Finset.sum_biUnion hc.2.1] at hwt
      simp only [id_eq] at hwt
      have hex : ∃ K ∈ clusterComps H (D i), 0 < ∑ C ∈ K, #(edgeBetween H x.val C) := by
        by_contra hall; push Not at hall
        have hz : ∑ K ∈ clusterComps H (D i), ∑ C ∈ K, #(edgeBetween H x.val C) = 0 :=
          Finset.sum_eq_zero fun K hK ↦ Nat.eq_zero_of_le_zero (hall K hK)
        omega
      obtain ⟨K, hK, hpos⟩ := hex
      have hKsub : K ⊆ D i := (hc.1 K hK).2
      rw [← wtBetween_singleton_left H hpart (hRS_sub x.property) (hKsub.trans (hD_sub i hiI))
        (fun h ↦ hxnDi (hKsub h))] at hpos
      let p : CompAll := ⟨⟨i, K⟩, Finset.mem_sigma.mpr ⟨hiI, hK⟩⟩
      refine Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      refine Finset.card_pos.mp ?_
      rw [wtBetween_def] at hpos
      simpa [compVerts, Finset.biUnion_singleton] using hpos
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  have hcard_ge : 2 * k * #R ≤
      #((Finset.univ ×ˢ Finset.univ).filter
        fun ab : (CompAll ⊕ R) × (CompAll ⊕ R) ↦ GB.Adj ab.1 ab.2) := by
    let S1 := (Finset.univ : Finset R).biUnion fun x ↦
      (Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)).image
        fun p ↦ ((Sum.inr x : CompAll ⊕ R), (Sum.inl p : CompAll ⊕ R))
    let S2 := (Finset.univ : Finset R).biUnion fun x ↦
      (Finset.univ.filter fun p : CompAll ↦ GB.Adj (Sum.inr x) (Sum.inl p)).image
        fun p ↦ ((Sum.inl p : CompAll ⊕ R), (Sum.inr x : CompAll ⊕ R))
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨x, -, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨p, -, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨y, -, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨q, -, heq⟩
      cases heq
    have hsub : S1 ∪ S2 ⊆
        (Finset.univ ×ˢ Finset.univ).filter fun ab ↦ GB.Adj ab.1 ab.2 := by
      intro ab hab
      rcases Finset.mem_union.mp hab with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨x, -, h1'⟩
        rcases Finset.mem_image.mp h1' with ⟨p, hp, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (Finset.mem_filter.mp hp).2⟩
      · rcases Finset.mem_biUnion.mp h2 with ⟨x, -, h2'⟩
        rcases Finset.mem_image.mp h2' with ⟨p, hp, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (Finset.mem_filter.mp hp).2.symm⟩
    have hS1_card : k * #R ≤ #S1 := by
      rw [Finset.card_biUnion]
      · calc k * #R = ∑ _x : R, k := by simp [mul_comm]
          _ ≤ ∑ x : R, #(Finset.univ.filter fun p : CompAll ↦
                GB.Adj (Sum.inr x) (Sum.inl p)) := Finset.sum_le_sum fun x _ ↦ hdeg_R x
          _ = ∑ x : R, #((Finset.univ.filter fun p : CompAll ↦
                GB.Adj (Sum.inr x) (Sum.inl p)).image
                fun p ↦ ((Sum.inr x : CompAll ⊕ R), (Sum.inl p : CompAll ⊕ R))) :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.card_image_of_injective _
              (fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).2)).symm
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab h1 h2
        rcases Finset.mem_image.mp h1 with ⟨p, -, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨q, -, heq⟩
        exact hxy (Sum.inr.inj (Prod.mk.inj heq).1.symm)
    have hS2_card : k * #R ≤ #S2 := by
      rw [Finset.card_biUnion]
      · calc k * #R = ∑ _x : R, k := by simp [mul_comm]
          _ ≤ ∑ x : R, #(Finset.univ.filter fun p : CompAll ↦
                GB.Adj (Sum.inr x) (Sum.inl p)) := Finset.sum_le_sum fun x _ ↦ hdeg_R x
          _ = ∑ x : R, #((Finset.univ.filter fun p : CompAll ↦
                GB.Adj (Sum.inr x) (Sum.inl p)).image
                fun p ↦ ((Sum.inl p : CompAll ⊕ R), (Sum.inr x : CompAll ⊕ R))) :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.card_image_of_injective _
              (fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj h).1)).symm
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab h1 h2
        rcases Finset.mem_image.mp h1 with ⟨p, -, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨q, -, heq⟩
        exact hxy (Sum.inr.inj (Prod.mk.inj heq).2.symm)
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj12] at hu
    have hsum2 : 2 * k * #R = k * #R + k * #R := by ring
    omega
  have hcard_sum : Fintype.card (CompAll ⊕ R) = C_tot + #R := by simp [C_tot]
  rw [hcard_sum] at hGB_edges
  have hgb : 2 * k * #R ≤ 2 * d * (C_tot + #R) := hcard_ge.trans hGB_edges
  have hdiff : 2 * ((k - d) * #R) ≤ 2 * (d * C_tot) := by
    have hk_eq : k = (k - d) + d := (Nat.sub_add_cancel (le_of_not_ge hk)).symm
    nlinarith
  rw [← hComp_card]
  exact Nat.le_of_mul_le_mul_left hdiff (by decide)

end CutAndMinorBounds

section BridgeDichotomy

variable {V ι : Type*}

/-- **Direct-Edge and One-Step Bridge Dichotomy**: given a nonempty family `(D i)_{i ∈ I}` of
pairwise-disjoint nonempty subsets of a connected cluster partition `π` in a `K_t`-minor-free
graph `H` (`1 ≤ t`) such that:
* every exterior cluster `x ∈ π \ I.biUnion D` has boundary degree at most `w`, satisfies
  `absorbDen * wtBetween H {x} (D i) < absorbNum * degM H x` for all `i ∈ I`, and either uses
  full target domain `active x = I.biUnion D` or a restricted subdomain `active x ⊆ I.biUnion D`
  carrying at least `(cInt - 1) / cInt` of `degM H x` across fewer than `mDeg * 2 ^ t` families;
* `π \ I.biUnion D` satisfies `cSparsity * #(internalCutEdges H (π \ I.biUnion D)) ≤ cutM ...`;
* every connected component `K` of every `D i` has boundary cut at least `b`;
* `cInt * absorbNum < (cInt - 1) * absorbDen` and
  `2 * cInt * b * (mDeg - 1) + 2 * cSparsity * w < cSparsity * b * (mDeg - 1)`;

then either there exist distinct `i₁, i₂ ∈ I` with `b ≤ 4 * 2 ^ t * wtBetween H (D i₁) (D i₂)`,
or there exist distinct `i₁, i₂ ∈ I` and a subset `X ⊆ π \ I.biUnion D` of exterior clusters
each satisfying the `(cInt - 1) / cInt` exterior-weight lower bound, the `< mDeg * 2 ^ t` active
family degree bound, and positive restricted weight to both `D i₁` and `D i₂`, such that
`((cInt - 1) * absorbDen - cInt * absorbNum) *`
`(cSparsity * b * (mDeg - 1) - (2 * cInt * b * (mDeg - 1) + 2 * cSparsity * w))`
is at most `4 * 2 ^ t * cSparsity * (mDeg - 1) * cInt * absorbDen` times
`∑ x ∈ X, min (restrictedWtBetween H active D x i₁) (restrictedWtBetween H active D x i₂)`. -/
theorem exists_merge_bridge [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {π : Finset (Finset V)} {t cSparsity cInt mDeg absorbNum absorbDen b w : ℕ}
    (ht : 1 ≤ t) (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    (hc_abs : cInt * absorbNum < (cInt - 1) * absorbDen)
    (hregime : 2 * cInt * b * (mDeg - 1) + 2 * cSparsity * w < cSparsity * b * (mDeg - 1))
    {I : Finset ι} {D : ι → Finset (Finset V)}
    (hI_ne : I.Nonempty)
    (hD_sub : ∀ i ∈ I, D i ⊆ π)
    (hD_disj : (I : Set ι).PairwiseDisjoint D)
    (hD_ne : ∀ i ∈ I, (D i).Nonempty)
    (hS_deg : ∀ x ∈ π \ I.biUnion D, degM H x ≤ w)
    (hS_sparse : cSparsity * #(internalCutEdges H (π \ I.biUnion D)) ≤ cutM H (π \ I.biUnion D))
    (hcomp_bd : ∀ i ∈ I, ∀ K ∈ clusterComps H (D i), b ≤ cutM H K)
    (h_unabsorbed : ∀ i ∈ I, ∀ x ∈ π \ I.biUnion D,
      absorbDen * wtBetween H {x} (D i) < absorbNum * degM H x)
    (active : Finset V → Finset (Finset V))
    (hactive_sub : ∀ x ∈ π \ I.biUnion D, active x ⊆ I.biUnion D)
    (hactive_spec : ∀ x ∈ π \ I.biUnion D,
      active x = I.biUnion D ∨
        ((cInt - 1) * degM H x ≤ cInt * wtBetween H {x} (active x) ∧
          #(I.filter fun i ↦ 0 < restrictedWtBetween H active D x i) < mDeg * 2 ^ t)) :
    (∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧
      b ≤ 4 * 2 ^ t * wtBetween H (D i₁) (D i₂)) ∨
    (∃ i₁ ∈ I, ∃ i₂ ∈ I, ∃ X ⊆ π \ I.biUnion D, i₁ ≠ i₂ ∧
      (∀ x ∈ X,
        (cInt - 1) * degM H x ≤ cInt * wtBetween H {x} (active x) ∧
        #(I.filter fun i ↦ 0 < restrictedWtBetween H active D x i) < mDeg * 2 ^ t ∧
        0 < restrictedWtBetween H active D x i₁ ∧
        0 < restrictedWtBetween H active D x i₂) ∧
      ((cInt - 1) * absorbDen - cInt * absorbNum) *
          (cSparsity * b * (mDeg - 1) -
            (2 * cInt * b * (mDeg - 1) + 2 * cSparsity * w)) ≤
        4 * 2 ^ t * cSparsity * (mDeg - 1) * cInt * absorbDen *
          ∑ x ∈ X, min (restrictedWtBetween H active D x i₁)
            (restrictedWtBetween H active D x i₂)) := by
  classical
  let d : ℕ := 2 ^ t
  let U_all : Finset (Finset V) := I.biUnion D
  let S_clean : Finset (Finset V) := π \ U_all
  have hd_pos : 0 < d := by positivity
  have hb_pos : 0 < b := by
    by_contra hb0
    have hb_eq : b = 0 := Nat.eq_zero_of_not_pos hb0
    rw [hb_eq] at hregime
    simp at hregime
  have hm_ge2 : 2 ≤ mDeg := by
    by_contra hm
    have hm1 : mDeg - 1 = 0 := by omega
    rw [hm1] at hregime
    simp at hregime
  have hc_ge2 : 2 ≤ cInt := by
    by_contra hc
    have hc1 : cInt - 1 = 0 := by omega
    rw [hc1, zero_mul] at hc_abs
    omega
  have hU_sub : U_all ⊆ π := Finset.biUnion_subset.mpr hD_sub
  have hS_sub : S_clean ⊆ π := Finset.sdiff_subset
  let CompAll : Finset (Σ _ : ι, Finset (Finset V)) :=
    I.sigma fun i ↦ clusterComps H (D i)
  let C_tot : ℕ := #CompAll
  have hComp_card : C_tot = ∑ i ∈ I, #(clusterComps H (D i)) :=
    Finset.card_sigma I (fun i ↦ clusterComps H (D i))
  have hComp_pos : 0 < C_tot := by
    obtain ⟨i₀, hi₀⟩ := hI_ne
    have hc_props := clusterComps_props hpart (hD_sub i₀ hi₀) hC_conn
    obtain ⟨C₀, hC₀⟩ := hD_ne i₀ hi₀
    have hmem : C₀ ∈ (clusterComps H (D i₀)).biUnion id := hc_props.2.2.1.symm ▸ hC₀
    rcases Finset.mem_biUnion.mp hmem with ⟨K₀, hK₀, -⟩
    exact Finset.card_pos.mpr ⟨⟨i₀, K₀⟩, Finset.mem_sigma.mpr ⟨hi₀, hK₀⟩⟩
  let compVerts : (Σ _ : ι, Finset (Finset V)) → Finset V := fun p ↦ p.2.biUnion id
  obtain ⟨hCV_ne, hCV_conn, hCV_disj⟩ := compAll_props hpart hC_conn hD_sub hD_disj
  let E_tot : ℕ := ∑ i ∈ I, cutM H (D i)
  have hEtot_ge : C_tot * b ≤ E_tot := by
    rw [hComp_card, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hc := clusterComps_props hpart (hD_sub i hi) hC_conn
    rw [hc.2.2.2.2.2]
    calc #(clusterComps H (D i)) * b
        = ∑ _K ∈ clusterComps H (D i), b := by simp
      _ ≤ ∑ K ∈ clusterComps H (D i), cutM H K :=
          Finset.sum_le_sum fun K hK ↦ hcomp_bd i hi K hK
  let E_dir : ℕ := ∑ i ∈ I, ∑ j ∈ I.erase i, wtBetween H (D i) (D j)
  have hEtot_eq : E_tot = E_dir + cutM H S_clean :=
    sum_cutM_eq_sum_wtBetween_add_cutM_sdiff H hpart hD_sub hD_disj
  by_cases hdir : E_tot ≤ 2 * E_dir
  · exact Or.inl (exists_heavy_direct_edge_of_not_isMinor_completeGraph ht hb_pos hpart hfree
      hC_conn hI_ne hD_sub hD_disj hD_ne hcomp_bd hdir)
  · right
    have hcutS_ge_Etot : E_tot ≤ 2 * cutM H S_clean := by omega
    have hCb_cut : C_tot * b ≤ 2 * cutM H S_clean := hEtot_ge.trans hcutS_ge_Etot
    let extW : Finset V → ℕ := fun x ↦ wtBetween H {x} U_all
    let intW : Finset V → ℕ := fun x ↦ wtBetween H {x} (S_clean.erase x)
    have hdeg_split (x : Finset V) (hx : x ∈ S_clean) : degM H x = extW x + intW x := by
      have hxπ : x ∈ π := hS_sub hx
      have hxnU : x ∉ U_all := (Finset.mem_sdiff.mp hx).2
      rw [degM_eq_sum_sdiff H hpart hxπ]
      have hsp : π.erase x = U_all ∪ S_clean.erase x := by
        ext C
        simp only [Finset.mem_erase, Finset.mem_union, S_clean, U_all, Finset.mem_sdiff]
        by_cases hCU : C ∈ I.biUnion D
        · have hne : C ≠ x := fun h ↦ hxnU (h ▸ hCU)
          simp [hCU, hne, hU_sub hCU]
        · by_cases hxC : C = x <;> simp_all [Finset.mem_biUnion]
      have hdisj_sp : Disjoint U_all (S_clean.erase x) :=
        Finset.disjoint_left.mpr fun C h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp h2).2).2 h1
      rw [hsp, Finset.sum_union hdisj_sp,
        ← wtBetween_singleton_left H hpart hxπ hU_sub hxnU,
        ← wtBetween_singleton_left H hpart hxπ ((Finset.erase_subset x S_clean).trans hS_sub)
          (Finset.notMem_erase x S_clean)]
    have hsum_ext : ∑ x ∈ S_clean, extW x = cutM H S_clean := by
      rw [cutM_eq_wtBetween_sdiff H hpart hS_sub, Finset.sdiff_sdiff_eq_self hU_sub,
        wtBetween_eq_sum H hpart hS_sub hU_sub
          (Finset.disjoint_left.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact wtBetween_singleton_left H hpart (hS_sub hx) hU_sub (Finset.mem_sdiff.mp hx).2
    have hsum_int : ∑ x ∈ S_clean, intW x = 2 * #(internalCutEdges H S_clean) := by
      have hSdisj : (S_clean : Set (Finset V)).PairwiseDisjoint id :=
        hpart.2.1.subset (by exact_mod_cast hS_sub)
      have hhand := sum_card_edgeCut_eq H hSdisj
      have hsum_deg : ∑ x ∈ S_clean, degM H x =
          (∑ x ∈ S_clean, extW x) + ∑ x ∈ S_clean, intW x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hdeg_split
      have hhand' : ∑ x ∈ S_clean, degM H x =
          2 * #(internalCutEdges H S_clean) + cutM H S_clean := hhand
      omega
    let S_bad := S_clean.filter fun x ↦ active x = U_all ∧ degM H x < cInt * intW x
    let R_high := (S_clean \ S_bad).filter fun x ↦
      active x = U_all ∧ mDeg * d ≤ #(I.filter fun i ↦ 0 < wtBetween H {x} (D i))
    let S_low := (S_clean \ S_bad) \ R_high
    have hbad_sum : cSparsity * ∑ x ∈ S_bad, extW x ≤ 2 * cInt * cutM H S_clean := by
      have h1 : ∑ x ∈ S_bad, extW x ≤ cInt * ∑ x ∈ S_clean, intW x := by
        calc ∑ x ∈ S_bad, extW x
            ≤ ∑ x ∈ S_bad, cInt * intW x := Finset.sum_le_sum fun x hx ↦ by
              have hlt := (Finset.mem_filter.mp hx).2.2
              have hds := hdeg_split x (Finset.mem_filter.mp hx).1
              omega
          _ = cInt * ∑ x ∈ S_bad, intW x := (Finset.mul_sum ..).symm
          _ ≤ cInt * ∑ x ∈ S_clean, intW x := Nat.mul_le_mul_left cInt
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have h2 : ∑ x ∈ S_bad, extW x ≤ 2 * cInt * #(internalCutEdges H S_clean) := by
        rw [hsum_int] at h1
        linarith
      calc cSparsity * ∑ x ∈ S_bad, extW x
          ≤ cSparsity * (2 * cInt * #(internalCutEdges H S_clean)) :=
            Nat.mul_le_mul_left cSparsity h2
        _ = 2 * cInt * (cSparsity * #(internalCutEdges H S_clean)) := by ring
        _ ≤ 2 * cInt * cutM H S_clean := Nat.mul_le_mul_left _ hS_sparse
    have hR_card : (mDeg - 1) * #R_high ≤ C_tot := by
      have hdeg_R : ∀ x ∈ R_high,
          mDeg * d ≤ #(I.filter fun i ↦ 0 < wtBetween H {x} (D i)) :=
        fun x hx ↦ (Finset.mem_filter.mp hx).2.2
      have hR_sub_clean : R_high ⊆ S_clean :=
        (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hbound := card_highDegree_clusters_le_of_not_isMinor_completeGraph ht hpart hfree hC_conn
        hD_sub hD_disj hR_sub_clean hdeg_R
      rw [← hComp_card] at hbound
      have hsub_eq : mDeg * d - d = d * (mDeg - 1) := by
        calc mDeg * d - d = ((mDeg - 1) + 1) * d - d := by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ mDeg)]
          _ = (mDeg - 1) * d + d - d := by rw [add_mul, one_mul]
          _ = (mDeg - 1) * d := Nat.add_sub_cancel _ _
          _ = d * (mDeg - 1) := mul_comm _ _
      rw [hsub_eq, mul_assoc] at hbound
      exact Nat.le_of_mul_le_mul_left hbound hd_pos
    have hR_sum : b * (mDeg - 1) * ∑ x ∈ R_high, extW x ≤ 2 * w * cutM H S_clean := by
      have h1 : ∑ x ∈ R_high, extW x ≤ #R_high * w := by
        calc ∑ x ∈ R_high, extW x
            ≤ ∑ _x ∈ R_high, w := Finset.sum_le_sum fun x hx ↦ by
              have hxS : x ∈ S_clean := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
              have hdw : degM H x ≤ w := hS_deg x hxS
              have hds := hdeg_split x hxS
              omega
          _ = #R_high * w := by simp
      calc b * (mDeg - 1) * ∑ x ∈ R_high, extW x
          ≤ b * (mDeg - 1) * (#R_high * w) := Nat.mul_le_mul_left _ h1
        _ = b * ((mDeg - 1) * #R_high) * w := by ring
        _ ≤ b * C_tot * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left b hR_card)
        _ = C_tot * b * w := by ring
        _ ≤ 2 * cutM H S_clean * w := Nat.mul_le_mul_right w hCb_cut
        _ = 2 * w * cutM H S_clean := by ring
    let rem : ℕ := cSparsity * b * (mDeg - 1) - (2 * cInt * b * (mDeg - 1) + 2 * cSparsity * w)
    have hrem_pos : 0 < rem := by dsimp only [rem]; omega
    have hSlow_sum : rem * cutM H S_clean ≤ cSparsity * b * (mDeg - 1) * ∑ x ∈ S_low, extW x := by
      have hpart_S : cutM H S_clean =
          (∑ x ∈ S_bad, extW x) + (∑ x ∈ R_high, extW x) + ∑ x ∈ S_low, extW x := by
        have h1 : S_bad ⊆ S_clean := Finset.filter_subset _ _
        have h2 : R_high ⊆ S_clean \ S_bad := Finset.filter_subset _ _
        have heq1 := (Finset.sum_sdiff h1 (f := extW)).symm
        have heq2 := (Finset.sum_sdiff h2 (f := extW)).symm
        dsimp only [S_low]
        omega
      have hbad' : cSparsity * b * (mDeg - 1) * ∑ x ∈ S_bad, extW x ≤
          (2 * cInt * b * (mDeg - 1)) * cutM H S_clean := by
        calc cSparsity * b * (mDeg - 1) * ∑ x ∈ S_bad, extW x
            = b * (mDeg - 1) * (cSparsity * ∑ x ∈ S_bad, extW x) := by ring
          _ ≤ b * (mDeg - 1) * (2 * cInt * cutM H S_clean) :=
              Nat.mul_le_mul_left _ hbad_sum
          _ = (2 * cInt * b * (mDeg - 1)) * cutM H S_clean := by ring
      have hR' : cSparsity * b * (mDeg - 1) * ∑ x ∈ R_high, extW x ≤
          (2 * cSparsity * w) * cutM H S_clean := by
        calc cSparsity * b * (mDeg - 1) * ∑ x ∈ R_high, extW x
            = cSparsity * (b * (mDeg - 1) * ∑ x ∈ R_high, extW x) := by ring
          _ ≤ cSparsity * (2 * w * cutM H S_clean) := Nat.mul_le_mul_left _ hR_sum
          _ = (2 * cSparsity * w) * cutM H S_clean := by ring
      have hmul_part :
          cSparsity * b * (mDeg - 1) * cutM H S_clean =
            cSparsity * b * (mDeg - 1) * ∑ x ∈ S_bad, extW x +
              cSparsity * b * (mDeg - 1) * ∑ x ∈ R_high, extW x +
              cSparsity * b * (mDeg - 1) * ∑ x ∈ S_low, extW x := by
        rw [hpart_S]; ring
      have hrem_eq :
          rem * cutM H S_clean + (2 * cInt * b * (mDeg - 1) + 2 * cSparsity * w) * cutM H S_clean =
            cSparsity * b * (mDeg - 1) * cutM H S_clean := by
        rw [← add_mul, Nat.sub_add_cancel hregime.le]
      nlinarith
    have hrem_C : rem * C_tot ≤ 2 * cSparsity * (mDeg - 1) * ∑ x ∈ S_low, extW x := by
      have h1 : b * (rem * C_tot) ≤ b * (2 * cSparsity * (mDeg - 1) * ∑ x ∈ S_low, extW x) := by
        calc b * (rem * C_tot) = rem * (C_tot * b) := by ring
          _ ≤ rem * (2 * cutM H S_clean) := Nat.mul_le_mul_left rem hCb_cut
          _ = 2 * (rem * cutM H S_clean) := by ring
          _ ≤ 2 * (cSparsity * b * (mDeg - 1) * ∑ x ∈ S_low, extW x) :=
              Nat.mul_le_mul_left 2 hSlow_sum
          _ = b * (2 * cSparsity * (mDeg - 1) * ∑ x ∈ S_low, extW x) := by ring
      exact Nat.le_of_mul_le_mul_left h1 hb_pos
    let extEff : Finset V → ℕ := fun x ↦ ∑ i ∈ I, restrictedWtBetween H active D x i
    have hextEff_eq (x : Finset V) (hx : x ∈ S_clean) :
        extEff x = wtBetween H {x} (active x) := by
      have hxπ : x ∈ π := hS_sub hx
      have hxnU : x ∉ U_all := (Finset.mem_sdiff.mp hx).2
      have hAsub := hactive_sub x hx
      have hbi : active x = I.biUnion fun i ↦ D i ∩ active x := by
        ext C
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hC
          rcases Finset.mem_biUnion.mp (hAsub hC) with ⟨i, hi, hCDi⟩
          exact ⟨i, hi, hCDi, hC⟩
        · rintro ⟨_, _, _, hC⟩; exact hC
      have hdisjA : (I : Set ι).PairwiseDisjoint fun i ↦ D i ∩ active x :=
        fun i hi j hj hne ↦
          (hD_disj hi hj hne).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsum_bi := Finset.sum_biUnion (s := I) (t := fun i ↦ D i ∩ active x) hdisjA
        (f := fun C ↦ #(edgeBetween H x C))
      rw [← hbi] at hsum_bi
      dsimp only [extEff, restrictedWtBetween]
      rw [wtBetween_singleton_left H hpart hxπ (hAsub.trans hU_sub)
        (fun h ↦ hxnU (hAsub h)), hsum_bi]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsub' : D i ∩ active x ⊆ π := Finset.inter_subset_left.trans (hD_sub i hi)
      exact wtBetween_singleton_left H hpart hxπ hsub'
        (fun h ↦ hxnU (Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_inter.mp h).1⟩))
    have hSlow_props : ∀ x ∈ S_low, x ∈ S_clean ∧
        (cInt - 1) * degM H x ≤ cInt * extEff x ∧
        (∀ i ∈ I, absorbDen * restrictedWtBetween H active D x i < absorbNum * degM H x) ∧
        (∀ i ∈ I, restrictedWtBetween H active D x i ≤ wtBetween H {x} (D i)) ∧
        #(I.filter fun i ↦ 0 < restrictedWtBetween H active D x i) < mDeg * d := by
      intro x hx
      have hx1 : x ∈ S_clean \ S_bad := (Finset.mem_sdiff.mp hx).1
      have hxnR : x ∉ R_high := (Finset.mem_sdiff.mp hx).2
      have hxS : x ∈ S_clean := (Finset.mem_sdiff.mp hx1).1
      have hxnB : x ∉ S_bad := (Finset.mem_sdiff.mp hx1).2
      have hxπ : x ∈ π := hS_sub hxS
      have hxnU : x ∉ U_all := (Finset.mem_sdiff.mp hxS).2
      have hle_wt : ∀ i ∈ I, restrictedWtBetween H active D x i ≤ wtBetween H {x} (D i) :=
        fun i hi ↦ restrictedWtBetween_le H hpart active hxπ (hD_sub i hi)
          (fun h ↦ hxnU (Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
      have hunabs : ∀ i ∈ I,
          absorbDen * restrictedWtBetween H active D x i < absorbNum * degM H x := by
        intro i hi
        have h1 := Nat.mul_le_mul_left absorbDen (hle_wt i hi)
        have h2 := h_unabsorbed i hi x hxS
        omega
      have hext_bd : (cInt - 1) * degM H x ≤ cInt * extEff x := by
        rcases hactive_spec x hxS with hfull | hspec
        · have hnot_bad : cInt * intW x ≤ degM H x := by
            by_contra hlt; push Not at hlt
            exact hxnB (Finset.mem_filter.mpr ⟨hxS, hfull, hlt⟩)
          have hds := hdeg_split x hxS
          have heq : extEff x = extW x := by rw [hextEff_eq x hxS, hfull]
          have hmul1 : (cInt - 1) * degM H x + degM H x = cInt * degM H x := by
            calc (cInt - 1) * degM H x + degM H x
                = (cInt - 1) * degM H x + 1 * degM H x := by rw [one_mul]
              _ = ((cInt - 1) + 1) * degM H x := (add_mul _ _ _).symm
              _ = cInt * degM H x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ cInt)]
          have hmul_ds : cInt * degM H x = cInt * extEff x + cInt * intW x := by
            rw [hds, heq, mul_add]
          omega
        · rw [hextEff_eq x hxS]
          exact hspec.1
      have hdeg_lt : #(I.filter fun i ↦ 0 < restrictedWtBetween H active D x i) < mDeg * d := by
        rcases hactive_spec x hxS with hfull | hspec
        · have hlt_orig : #(I.filter fun i ↦ 0 < wtBetween H {x} (D i)) < mDeg * d := by
            by_contra hge; push Not at hge
            exact hxnR (Finset.mem_filter.mpr ⟨hx1, hfull, hge⟩)
          have hcongr :
              (I.filter fun i ↦ 0 < restrictedWtBetween H active D x i) =
                (I.filter fun i ↦ 0 < wtBetween H {x} (D i)) := by
            refine Finset.filter_congr fun i hi ↦ ?_
            rw [restrictedWtBetween_eq_wtBetween_of_subset H
              (hfull ▸ Finset.subset_biUnion_of_mem D hi)]
          rwa [hcongr]
        · exact hspec.2
      exact ⟨hxS, hext_bd, hunabs, hle_wt, hdeg_lt⟩
    let sStar : Finset V → ι := fun x ↦
      (Finset.exists_max_image I (fun i ↦ restrictedWtBetween H active D x i) hI_ne).choose
    have hsStar_mem (x : Finset V) : sStar x ∈ I :=
      (Finset.exists_max_image I
        (fun i ↦ restrictedWtBetween H active D x i) hI_ne).choose_spec.1
    have hsStar_max (x : Finset V) :
        ∀ i ∈ I,
          restrictedWtBetween H active D x i ≤ restrictedWtBetween H active D x (sStar x) :=
      (Finset.exists_max_image I
        (fun i ↦ restrictedWtBetween H active D x i) hI_ne).choose_spec.2
    let S_act := S_low.filter fun x ↦ 0 < extEff x
    have hSact_pos (x : Finset V) (hx : x ∈ S_act) :
        0 < restrictedWtBetween H active D x (sStar x) := by
      have hpos : 0 < extEff x := (Finset.mem_filter.mp hx).2
      by_contra h0; push Not at h0
      have hz : extEff x = 0 := Finset.sum_eq_zero fun i hi ↦
        Nat.eq_zero_of_le_zero ((hsStar_max x i hi).trans h0)
      omega
    have hex_comp (x : Finset V) (hx : x ∈ S_act) :
        ∃ p : CompAll, p.val.1 = sStar x ∧ (edgeBetween H (compVerts p.val) x).Nonempty := by
      have hxL := (Finset.mem_filter.mp hx).1
      have hpr := hSlow_props x hxL
      have hpos : 0 < wtBetween H {x} (D (sStar x)) :=
        (hSact_pos x hx).trans_le (hpr.2.2.2.1 (sStar x) (hsStar_mem x))
      have hi := hsStar_mem x
      have hc := clusterComps_props hpart (hD_sub (sStar x) hi) hC_conn
      have hxnD : x ∉ D (sStar x) := fun h ↦
        (Finset.mem_sdiff.mp hpr.1).2 (Finset.mem_biUnion.mpr ⟨sStar x, hi, h⟩)
      rw [wtBetween_singleton_left H hpart (hS_sub hpr.1) (hD_sub (sStar x) hi) hxnD,
        ← hc.2.2.1, Finset.sum_biUnion hc.2.1] at hpos
      simp only [id_eq] at hpos
      have hex : ∃ K ∈ clusterComps H (D (sStar x)), 0 < ∑ C ∈ K, #(edgeBetween H x C) := by
        by_contra hall; push Not at hall
        have hz : ∑ K ∈ clusterComps H (D (sStar x)), ∑ C ∈ K, #(edgeBetween H x C) = 0 :=
          Finset.sum_eq_zero fun K hK ↦ Nat.eq_zero_of_le_zero (hall K hK)
        omega
      obtain ⟨K, hK, hKpos⟩ := hex
      have hKsub : K ⊆ D (sStar x) := (hc.1 K hK).2
      rw [← wtBetween_singleton_left H hpart (hS_sub hpr.1) (hKsub.trans (hD_sub (sStar x) hi))
        (fun h ↦ hxnD (hKsub h)), wtBetween_symm] at hKpos
      exact ⟨⟨⟨sStar x, K⟩, Finset.mem_sigma.mpr ⟨hi, hK⟩⟩, rfl,
        Finset.card_pos.mp (by
          rw [wtBetween_def] at hKpos
          simpa [compVerts, Finset.biUnion_singleton] using hKpos)⟩
    let compOfX (x : Finset V) (hx : x ∈ S_act) : CompAll := (hex_comp x hx).choose
    let expCluster (p : CompAll) : Finset V :=
      compVerts p.val ∪ (S_act.attach.filter fun x ↦ compOfX x.val x.property =
          p).biUnion fun x ↦ x.val
    have hexp_ne (p : CompAll) : (expCluster p).Nonempty :=
      (hCV_ne p.val p.property).mono Finset.subset_union_left
    have hexp_conn (p : CompAll) : (H.induce (expCluster p : Set V)).Connected := by
      let S_star : Finset (Finset V) :=
        insert (compVerts p.val)
          ((S_act.attach.filter fun x ↦ compOfX x.val x.property = p).image fun x ↦ x.val)
      have heq_bi : S_star.biUnion id = expCluster p := by
        ext v
        simp only [S_star, expCluster, Finset.biUnion_insert, Finset.mem_union, id_eq,
          Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro (h | ⟨C, ⟨x, hx, rfl⟩, hv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, hx, hv⟩
        · rintro (h | ⟨x, hx, hv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x.val, ⟨x, hx, rfl⟩, hv⟩
      rw [← heq_bi]
      refine connected_induce_biUnion_of_star_pub (Finset.mem_insert_self _ _) ?_ ?_ ?_
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact hCV_ne p.val p.property
        · rcases Finset.mem_image.mp hC' with ⟨x, _, rfl⟩
          exact hpart.1 x.val (hS_sub (hSlow_props x.val (Finset.mem_filter.mp x.property).1).1)
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact hCV_conn p.val p.property
        · rcases Finset.mem_image.mp hC' with ⟨x, _, rfl⟩
          exact hC_conn x.val (hS_sub (hSlow_props x.val (Finset.mem_filter.mp x.property).1).1)
      · intro C hC hne
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact (hne rfl).elim
        · rcases Finset.mem_image.mp hC' with ⟨x, hx, rfl⟩
          have hp_eq : compOfX x.val x.property = p := (Finset.mem_filter.mp hx).2
          have hspec := (hex_comp x.val x.property).choose_spec.2
          rw [← hp_eq, edgeBetween_comm]
          exact hspec
    have hexp_disj (p₁ p₂ : CompAll) (hne : p₁ ≠ p₂) :
        Disjoint (expCluster p₁) (expCluster p₂) := by
      have hCV_x (p : CompAll) (x : {z // z ∈ S_act}) : Disjoint (compVerts p.val) x.val := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨C, hC, hvC⟩
        rcases Finset.mem_sigma.mp p.property with ⟨hi, hK⟩
        have hc := clusterComps_props hpart (hD_sub p.val.1 hi) hC_conn
        have hCU : C ∈ U_all := Finset.mem_biUnion.mpr ⟨p.val.1, hi, (hc.1 p.val.2 hK).2 hC⟩
        have hxS := (hSlow_props x.val (Finset.mem_filter.mp x.property).1).1
        have hCne : C ≠ x.val := fun h ↦ (Finset.mem_sdiff.mp hxS).2 (h ▸ hCU)
        exact Finset.disjoint_left.mp (hpart.2.1 (hU_sub hCU) (hS_sub hxS) hCne) hvC hv2
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_union.mp hv1 with hv1c | hv1b <;>
      rcases Finset.mem_union.mp hv2 with hv2c | hv2b
      · exact Finset.disjoint_left.mp
          (hCV_disj p₁.property p₂.property (fun h ↦ hne (Subtype.ext h))) hv1c hv2c
      · rcases Finset.mem_biUnion.mp hv2b with ⟨x, -, hvx⟩
        exact Finset.disjoint_left.mp (hCV_x p₁ x) hv1c hvx
      · rcases Finset.mem_biUnion.mp hv1b with ⟨x, -, hvx⟩
        exact Finset.disjoint_left.mp (hCV_x p₂ x) hv2c hvx
      · rcases Finset.mem_biUnion.mp hv1b with ⟨x, hx, hvx⟩
        rcases Finset.mem_biUnion.mp hv2b with ⟨y, hy, hvy⟩
        have hxy : x.val ≠ y.val := fun heq ↦ by
          have hx' : x = y := Subtype.ext heq
          subst hx'
          exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
        exact Finset.disjoint_left.mp
          (hpart.2.1 (hS_sub (hSlow_props x.val (Finset.mem_filter.mp x.property).1).1)
            (hS_sub (hSlow_props y.val (Finset.mem_filter.mp y.property).1).1) hxy) hvx hvy
    let Gexp : SimpleGraph CompAll :=
      { Adj := fun p q ↦ p ≠ q ∧ (edgeBetween H (expCluster p) (expCluster q)).Nonempty
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeBetween_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hGexp_minor : IsMinor Gexp H := by
      refine ⟨fun p ↦ (expCluster p : Set V), fun p ↦ Finset.coe_nonempty.mpr (hexp_ne p),
        fun p ↦ hexp_conn p, fun p q hne ↦ Finset.disjoint_coe.mpr (hexp_disj p q hne), ?_⟩
      intro p q hadj
      obtain ⟨e, he⟩ := hadj.2
      rcases e with ⟨u, v⟩
      rw [mem_edgeBetween] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, hu, v, hv, he.1⟩
      · exact ⟨v, hv, u, hu, he.1.symm⟩
    have hGexp_free : ¬ IsMinor (completeGraph (Fin t)) Gexp :=
      fun hm ↦ hfree (hm.trans hGexp_minor)
    have hGexp_edges := card_ordered_adj_le_of_not_isMinor_completeGraph ht hGexp_free
    let Xpair : ι → ι → Finset (Finset V) := fun i₁ i₂ ↦
      S_act.filter fun x ↦ sStar x = i₁ ∧ 0 < restrictedWtBetween H active D x i₂
    let Fpair : ι → ι → ℕ := fun i₁ i₂ ↦
      ∑ x ∈ Xpair i₁ i₂,
        min (restrictedWtBetween H active D x i₁) (restrictedWtBetween H active D x i₂)
    let P_act := (I ×ˢ I).filter fun p : ι × ι ↦ p.1 ≠ p.2 ∧ (Xpair p.1 p.2).Nonempty
    have hP_card : #P_act ≤ 2 * d * C_tot := by
      let adjPairs := (Finset.univ ×ˢ Finset.univ).filter fun pq : CompAll × CompAll ↦
        Gexp.Adj pq.1 pq.2
      have hsurj : P_act ⊆ adjPairs.image fun pq ↦ (pq.1.val.1, pq.2.val.1) := by
        intro ⟨i₁, i₂⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hIJ, hne, ⟨x, hxX⟩⟩
        rcases Finset.mem_product.mp hIJ with ⟨hi₁, hi₂⟩
        rcases Finset.mem_filter.mp hxX with ⟨hxA, hsx, hwt2⟩
        have hpr := hSlow_props x (Finset.mem_filter.mp hxA).1
        have hpos2 : 0 < wtBetween H {x} (D i₂) := hwt2.trans_le (hpr.2.2.2.1 i₂ hi₂)
        have hc₂ := clusterComps_props hpart (hD_sub i₂ hi₂) hC_conn
        have hxnD2 : x ∉ D i₂ := fun h ↦
          (Finset.mem_sdiff.mp hpr.1).2 (Finset.mem_biUnion.mpr ⟨i₂, hi₂, h⟩)
        rw [wtBetween_singleton_left H hpart (hS_sub hpr.1) (hD_sub i₂ hi₂) hxnD2,
          ← hc₂.2.2.1, Finset.sum_biUnion hc₂.2.1] at hpos2
        simp only [id_eq] at hpos2
        have hex2 : ∃ K₂ ∈ clusterComps H (D i₂),
            0 < ∑ C ∈ K₂, #(edgeBetween H x C) := by
          by_contra hall; push Not at hall
          have hz : ∑ K₂ ∈ clusterComps H (D i₂),
              ∑ C ∈ K₂, #(edgeBetween H x C) = 0 :=
            Finset.sum_eq_zero fun K₂ hK₂ ↦ Nat.eq_zero_of_le_zero (hall K₂ hK₂)
          omega
        obtain ⟨K₂, hK₂, hK₂pos⟩ := hex2
        have hK₂sub : K₂ ⊆ D i₂ := (hc₂.1 K₂ hK₂).2
        rw [← wtBetween_singleton_left H hpart (hS_sub hpr.1) (hK₂sub.trans (hD_sub i₂ hi₂))
          (fun h ↦ hxnD2 (hK₂sub h))] at hK₂pos
        obtain ⟨e, he⟩ := Finset.card_pos.mp hK₂pos
        let p₁ : CompAll := compOfX x hxA
        let p₂ : CompAll := ⟨⟨i₂, K₂⟩, Finset.mem_sigma.mpr ⟨hi₂, hK₂⟩⟩
        have hp₁_id : p₁.val.1 = i₁ := ((hex_comp x hxA).choose_spec.1).trans hsx
        have hpne : p₁ ≠ p₂ := fun h ↦
          hne (hp₁_id.symm.trans (congrArg (fun z : CompAll ↦ z.val.1) h))
        have hx_sub : x ⊆ expCluster p₁ := fun v hv ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hv⟩)
        have hK₂_sub : K₂.biUnion id ⊆ expCluster p₂ := Finset.subset_union_left
        have he_exp : e ∈ edgeBetween H (expCluster p₁) (expCluster p₂) := by
          rcases e with ⟨u, v⟩
          simp only [Finset.singleton_biUnion, id_eq] at he
          rw [mem_edgeBetween] at he ⊢
          exact ⟨he.1, he.2.imp (fun h ↦ ⟨hx_sub h.1, hK₂_sub h.2⟩)
            (fun h ↦ ⟨hK₂_sub h.1, hx_sub h.2⟩)⟩
        refine Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hpne, ⟨e, he_exp⟩⟩, ?_⟩
        exact Prod.ext hp₁_id rfl
      calc #P_act ≤ #(adjPairs.image fun pq ↦ (pq.1.val.1, pq.2.val.1)) := Finset.card_le_card hsurj
        _ ≤ #adjPairs := Finset.card_image_le
        _ ≤ 2 * d * Fintype.card CompAll := hGexp_edges
        _ = 2 * d * C_tot := by rw [Fintype.card_coe]
    have hsum_F_eq : ∑ p ∈ P_act, Fpair p.1 p.2 =
        ∑ x ∈ S_act, (extEff x - restrictedWtBetween H active D x (sStar x)) := by
      have h1 : ∑ p ∈ P_act, Fpair p.1 p.2 =
          ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁, Fpair i₁ i₂ := by
        have hP_sub : P_act ⊆ (I ×ˢ I).filter fun p : ι × ι ↦ p.1 ≠ p.2 := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hIJ, hne, _⟩
          exact Finset.mem_filter.mpr ⟨hIJ, hne⟩
        have hzero : ∀ p ∈ (I ×ˢ I).filter (fun p : ι × ι ↦ p.1 ≠ p.2), p ∉ P_act →
            Fpair p.1 p.2 = 0 := by
          intro p hp hnot
          rcases Finset.mem_filter.mp hp with ⟨hIJ, hne⟩
          have hemp : Xpair p.1 p.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hneX ↦
            hnot (Finset.mem_filter.mpr ⟨hIJ, hne, hneX⟩)
          simp [Fpair, hemp]
        rw [Finset.sum_subset hP_sub hzero, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i₂
        simp only [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨hi₂, hne⟩ ↦ ⟨hne.symm, hi₂⟩, fun ⟨hne, hi₂⟩ ↦ ⟨hi₂, hne.symm⟩⟩
      rw [h1]
      have hmin_eq (i₁ i₂ : ι) (hi₂ : i₂ ∈ I) :
          Fpair i₁ i₂ =
            ∑ x ∈ S_act,
              if sStar x = i₁ then restrictedWtBetween H active D x i₂ else 0 := by
        dsimp only [Fpair, Xpair]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hs : sStar x = i₁
        · subst hs
          have hle :
              restrictedWtBetween H active D x i₂ ≤
                restrictedWtBetween H active D x (sStar x) := hsStar_max x i₂ hi₂
          rw [min_eq_right hle]
          by_cases hpos : 0 < restrictedWtBetween H active D x i₂
          · simp [hpos]
          · have h0 : restrictedWtBetween H active D x i₂ = 0 := by omega
            simp [h0]
        · simp [hs]
      have hswap : ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁, Fpair i₁ i₂ =
          ∑ x ∈ S_act, ∑ i₂ ∈ I.erase (sStar x), restrictedWtBetween H active D x i₂ := by
        calc ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁, Fpair i₁ i₂
            = ∑ i₁ ∈ I, ∑ i₂ ∈ I.erase i₁,
                ∑ x ∈ S_act,
                  if sStar x = i₁ then restrictedWtBetween H active D x i₂ else 0 :=
              Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦
                hmin_eq i₁ i₂ (Finset.mem_erase.mp hi₂).2
          _ = ∑ i₁ ∈ I, ∑ x ∈ S_act,
                if sStar x = i₁
                then ∑ i₂ ∈ I.erase i₁, restrictedWtBetween H active D x i₂
                else 0 := by
              refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              split_ifs <;> simp
          _ = ∑ x ∈ S_act, ∑ i₁ ∈ I,
                if sStar x = i₁
                then ∑ i₂ ∈ I.erase i₁, restrictedWtBetween H active D x i₂
                else 0 := Finset.sum_comm
          _ = ∑ x ∈ S_act,
                ∑ i₂ ∈ I.erase (sStar x), restrictedWtBetween H active D x i₂ := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_eq_single (sStar x)]
              · simp
              · intro i₁ _ hne; simp [Ne.symm hne]
              · intro hnot; exact (hnot (hsStar_mem x)).elim
      rw [hswap]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hadd :=
        Finset.add_sum_erase I (fun i ↦ restrictedWtBetween H active D x i) (hsStar_mem x)
      dsimp only [extEff]
      omega
    let gap : ℕ := (cInt - 1) * absorbDen - cInt * absorbNum
    have hgap_pos : 0 < gap := by dsimp only [gap]; omega
    have hsum_F_ge :
        gap * rem * C_tot ≤
          2 * cSparsity * (mDeg - 1) * cInt * absorbDen * ∑ p ∈ P_act, Fpair p.1 p.2 := by
      rw [hsum_F_eq]
      have hper (x : Finset V) (hx : x ∈ S_low) :
          gap * extW x ≤
            cInt * absorbDen * (extEff x - restrictedWtBetween H active D x (sStar x)) := by
        have hpr := hSlow_props x hx
        have hds := hdeg_split x hpr.1
        have h1 : extW x ≤ degM H x := by omega
        have h2 : (cInt - 1) * degM H x ≤ cInt * extEff x := hpr.2.1
        have h3 :
            absorbDen * restrictedWtBetween H active D x (sStar x) ≤ absorbNum * degM H x :=
          (hpr.2.2.1 (sStar x) (hsStar_mem x)).le
        have h4 : restrictedWtBetween H active D x (sStar x) ≤ extEff x :=
          Finset.single_le_sum (f := fun i ↦ restrictedWtBetween H active D x i)
            (fun _ _ ↦ Nat.zero_le _) (hsStar_mem x)
        have hgap_eq : gap + cInt * absorbNum = (cInt - 1) * absorbDen :=
          Nat.sub_add_cancel hc_abs.le
        have hmul_ext : gap * extW x ≤ gap * degM H x := Nat.mul_le_mul_left gap h1
        have hmul_eff :
            (cInt - 1) * absorbDen * degM H x ≤ cInt * absorbDen * extEff x := by
          calc (cInt - 1) * absorbDen * degM H x
              = absorbDen * ((cInt - 1) * degM H x) := by ring
            _ ≤ absorbDen * (cInt * extEff x) := Nat.mul_le_mul_left absorbDen h2
            _ = cInt * absorbDen * extEff x := by ring
        have hmul_star :
            cInt * absorbDen * restrictedWtBetween H active D x (sStar x) ≤
              cInt * absorbNum * degM H x := by
          calc cInt * absorbDen * restrictedWtBetween H active D x (sStar x)
              = cInt * (absorbDen * restrictedWtBetween H active D x (sStar x)) := by ring
            _ ≤ cInt * (absorbNum * degM H x) := Nat.mul_le_mul_left cInt h3
            _ = cInt * absorbNum * degM H x := by ring
        have hsplit_eff :
            cInt * absorbDen * (extEff x - restrictedWtBetween H active D x (sStar x)) +
              cInt * absorbDen * restrictedWtBetween H active D x (sStar x) =
            cInt * absorbDen * extEff x := by
          rw [← mul_add, Nat.sub_add_cancel h4]
        have hsplit_deg :
            gap * degM H x + cInt * absorbNum * degM H x =
              (cInt - 1) * absorbDen * degM H x := by
          rw [← add_mul, hgap_eq]
        omega
      have hlow_eq : ∑ x ∈ S_low, (extEff x - restrictedWtBetween H active D x (sStar x)) =
          ∑ x ∈ S_act, (extEff x - restrictedWtBetween H active D x (sStar x)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
        have h0 : extEff x = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨hx, Nat.pos_of_ne_zero hnz⟩)
        have h4 : restrictedWtBetween H active D x (sStar x) ≤ extEff x :=
          Finset.single_le_sum (f := fun i ↦ restrictedWtBetween H active D x i)
            (fun _ _ ↦ Nat.zero_le _) (hsStar_mem x)
        omega
      have hsum_low_le :
          gap * ∑ x ∈ S_low, extW x ≤
            cInt * absorbDen *
              ∑ x ∈ S_act, (extEff x - restrictedWtBetween H active D x (sStar x)) := by
        rw [← hlow_eq, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum hper
      calc gap * rem * C_tot = gap * (rem * C_tot) := by ring
        _ ≤ gap * (2 * cSparsity * (mDeg - 1) * ∑ x ∈ S_low, extW x) :=
            Nat.mul_le_mul_left gap hrem_C
        _ = 2 * cSparsity * (mDeg - 1) * (gap * ∑ x ∈ S_low, extW x) := by ring
        _ ≤ 2 * cSparsity * (mDeg - 1) *
              (cInt * absorbDen *
                ∑ x ∈ S_act, (extEff x - restrictedWtBetween H active D x (sStar x))) :=
            Nat.mul_le_mul_left _ hsum_low_le
        _ = 2 * cSparsity * (mDeg - 1) * cInt * absorbDen *
              ∑ x ∈ S_act, (extEff x - restrictedWtBetween H active D x (sStar x)) := by ring
    have hP_ne : P_act.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty, mul_zero] at hsum_F_ge
      have hpos_lhs : 0 < gap * rem * C_tot :=
        Nat.mul_pos (Nat.mul_pos hgap_pos hrem_pos) hComp_pos
      omega
    obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image P_act (fun p ↦ Fpair p.1 p.2) hP_ne
    have hsum_le : ∑ p ∈ P_act, Fpair p.1 p.2 ≤ 2 * d * C_tot * Fpair p₀.1 p₀.2 := by
      calc ∑ p ∈ P_act, Fpair p.1 p.2
          ≤ ∑ _p ∈ P_act, Fpair p₀.1 p₀.2 := Finset.sum_le_sum hmax
        _ = #P_act * Fpair p₀.1 p₀.2 := by simp
        _ ≤ 2 * d * C_tot * Fpair p₀.1 p₀.2 := Nat.mul_le_mul_right _ hP_card
    have hmul :
        C_tot * (gap * rem) ≤
          C_tot * (4 * d * cSparsity * (mDeg - 1) * cInt * absorbDen * Fpair p₀.1 p₀.2) := by
      have h1 :
          gap * rem * C_tot ≤
            2 * cSparsity * (mDeg - 1) * cInt * absorbDen * (2 * d * C_tot * Fpair p₀.1 p₀.2) :=
        hsum_F_ge.trans (Nat.mul_le_mul_left _ hsum_le)
      linarith
    have hfinal :
        gap * rem ≤ 4 * d * cSparsity * (mDeg - 1) * cInt * absorbDen * Fpair p₀.1 p₀.2 :=
      Nat.le_of_mul_le_mul_left hmul hComp_pos
    rcases Finset.mem_filter.mp hp₀ with ⟨hIJ, hne, _⟩
    rcases Finset.mem_product.mp hIJ with ⟨hi₁, hi₂⟩
    refine ⟨p₀.1, hi₁, p₀.2, hi₂, Xpair p₀.1 p₀.2, ?_, hne, ?_, ?_⟩
    · intro x hx
      exact (hSlow_props x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hsx, hwt2⟩
      have hxL := (Finset.mem_filter.mp hxA).1
      have hpr := hSlow_props x hxL
      have hwt1 : 0 < restrictedWtBetween H active D x p₀.1 := hsx ▸ hSact_pos x hxA
      rw [hextEff_eq x hpr.1] at hpr
      exact ⟨hpr.2.1, hpr.2.2.2.2, hwt1, hwt2⟩
    · exact hfinal

end BridgeDichotomy

end PaperLib.Combinatorics.GraphMinor.GridForcing
