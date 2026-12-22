module

public import PaperLib.Combinatorics.HypergraphRegularity.WeightedHypergraph
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

import PaperLib.Combinatorics.HypergraphRegularity.ContainerScythe

/-!
# Weighted Hypergraph Containers and Disjoint-Increment Container Trees

Derives the weighted hypergraph container theorem (`exists_weightedContainer`), the unweighted
simple hypergraph container theorem (`exists_uniformHypergraph_container`), and the
disjoint-increment container tree (`exists_disjointContainerTree`) from the canonical weighted
scythe container theorem (`exists_weighted_hypergraph_container`) in
`PaperLib.Combinatorics.HypergraphRegularity.ContainerScythe`.
-/

open Finset
open scoped BigOperators

namespace TauCeti.UniformHypergraph

public section

/-- Weighted hypergraph container theorem (Balogh--Morris--Samotij). -/
theorem exists_weightedContainer.{u} {r : ℕ} (hr : 1 ≤ r) :
    ∀ {K ε : ℝ}, 0 < K → 0 < ε → ε < 1 →
      ∃ (D : ℕ) (C : ℝ), 0 < C ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (w : Finset V → ℕ) {τ : ℝ},
          0 < τ → 0 < totalWeight w → IsWeightBounded r w K τ →
          ∃ (S : Finset V → Fin D → Finset V) (g : (Fin D → Finset V) → Finset V),
            ∀ I : Finset V, IsWeightIndep w I →
              (∀ j : Fin D, S I j ⊆ I) ∧
              (∀ j : Fin D, (#(S I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
              I ⊆ g (S I) ∧
              (totalWeight (restrictWeight w (g (S I))) : ℝ) ≤ ε * (totalWeight w : ℝ) := by
  intro K ε hK hε _
  obtain ⟨C, hC, hcont⟩ := exists_weighted_hypergraph_container.{u} hr hK hε
  refine ⟨1, C, hC, fun {V} _ _ w {τ} hτ _ hb ↦ ?_⟩
  let wh : WeightedHypergraph r V :=
    { weight := fun e ↦ (w e : ℝ)
      weight_nonneg := fun e ↦ Nat.cast_nonneg _
      weight_eq_zero_of_card_ne := fun e he ↦ by
        simp only [Nat.cast_eq_zero]
        by_contra hne
        exact he (hb.isUniformWeight.card_eq (Nat.pos_of_ne_zero hne)) }
  have htw : wh.totalWeight = (totalWeight w : ℝ) := by
    simp [WeightedHypergraph.totalWeight, totalWeight_def, wh]
  have hcd (T : Finset V) : wh.codegree T = (weightCodegree w T : ℝ) := by
    simp [WeightedHypergraph.codegree, weightCodegree_def, sum_filter, wh]
  have hwb : wh.IsCodegreeBounded K τ := fun ℓ h1 h2 T hT ↦ by
    rw [hcd T, htw]
    exact hb.codegree_le h1 h2 hT
  obtain ⟨f, g, hfg⟩ := hcont wh hτ hwb
  refine ⟨fun I _ ↦ f I, fun T ↦ g (T 0), fun I hI ↦ ?_⟩
  have hIs : wh.IsStrongIndep I := fun e he ↦ hI.not_subset (by simpa [wh] using he)
  obtain ⟨h1, h2, h3, h4⟩ := hfg I hIs
  have hind : (wh.induce (g (f I))).totalWeight =
      (totalWeight (restrictWeight w (g (f I))) : ℝ) := by
    simp only [WeightedHypergraph.totalWeight, WeightedHypergraph.induce, totalWeight_def,
      restrictWeight_apply, Nat.cast_sum, wh]
    refine sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  exact ⟨fun _ ↦ h1, fun _ ↦ h2, h3, hind ▸ htw ▸ h4⟩

/-- Simple hypergraph container theorem for `(K, τ)`-codegree-bounded `r`-uniform hypergraphs. -/
theorem exists_uniformHypergraph_container.{u} {r : ℕ} (hr : 1 ≤ r) {K ε : ℝ}
    (hK : 0 < K) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → H.edges.Nonempty → H.IsCodegreeBounded K τ →
        ∃ (S : Finset V → Fin D → Finset V) (g : (Fin D → Finset V) → Finset V),
          ∀ I : Finset V, H.IsWeakIndep I →
            (∀ j : Fin D, S I j ⊆ I) ∧
            (∀ j : Fin D, (#(S I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
            I ⊆ g (S I) ∧
            (#(H.induce (g (S I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
  obtain ⟨D, C, hC, h⟩ := exists_weightedContainer.{u} hr hK hε0 hε1
  refine ⟨D, C, hC, fun {V} _ _ H τ hτ hne hb ↦ ?_⟩
  obtain ⟨S, g, hSg⟩ := h (indicatorWeight H) hτ
    (by rw [totalWeight_indicatorWeight]; exact card_pos.mpr hne)
    (isWeightBounded_indicatorWeight hb)
  exact ⟨S, g, fun I hI ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hSg I ((isWeightIndep_indicatorWeight_iff H I).mpr hI)
    exact ⟨h1, h2, h3, by
      simpa only [totalWeight_restrictWeight_indicatorWeight,
        totalWeight_indicatorWeight] using h4⟩⟩

/-- Disjoint-increment container tree matching `ContainerTransference`. -/
theorem exists_disjointContainerTree.{u} {r : ℕ} (hr : 1 ≤ r) {K ε : ℝ}
    (hK : 0 < K) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → H.edges.Nonempty → H.IsCodegreeBounded K τ →
        let rStar := ⌊C * τ * (Fintype.card V : ℝ)⌋₊
        ∃ (Φ : Finset V → Fin D → Finset V)
          (M : (Fin D → Finset V) → Finset (Fin D → Finset V))
          (cont : (Fin D → Finset V) → (Fin D → Finset V) → Finset V),
          (∀ R, IsDisjointIncrementTuple D rStar R →
            #(M R) ≤ 2 ^ (D * ∑ i, #(R i)) ∧
            ∀ μ ∈ M R, (#(H.induce (cont R μ)).edges : ℝ) ≤ ε * (#H.edges : ℝ)) ∧
          (∀ I : Finset V, H.IsWeakIndep I →
            IsDisjointIncrementTuple D rStar (Φ I) ∧
            ∃ μ ∈ M (Φ I), univ.biUnion (Φ I) ⊆ I ∧ I ⊆ cont (Φ I) μ) := by
  classical
  obtain ⟨D, C, hC, hcont⟩ := exists_uniformHypergraph_container.{u} hr hK hε0 hε1
  refine ⟨D, C, hC, fun {V} _ _ H τ hτ hne hb ↦ ?_⟩
  obtain ⟨S, g, hSg⟩ := hcont H hτ hne hb
  let Φ (I : Finset V) (i : Fin D) := S I i \ (univ.filter (· < i)).biUnion (S I)
  let cont (R μ : Fin D → Finset V) := g fun i ↦ R i ∪ μ i
  let M (R : Fin D → Finset V) :=
    (Fintype.piFinset fun i ↦ ((univ.filter (· < i)).biUnion R).powerset).filter
      fun μ ↦ (#(H.induce (cont R μ)).edges : ℝ) ≤ ε * #H.edges
  refine ⟨Φ, M, cont, fun R _ ↦ ⟨?_, fun _ h ↦ (mem_filter.mp h).2⟩, fun I hI ↦ ?_⟩
  · refine (card_filter_le _ _).trans ((Fintype.card_piFinset _).trans_le ?_)
    simp only [card_powerset, Finset.prod_pow_eq_pow_sum]
    refine Nat.pow_le_pow_right (by omega) <| (sum_le_sum fun _ _ ↦
      (card_le_card (biUnion_subset_biUnion_of_subset_left R (filter_subset _ _))).trans
        card_biUnion_le).trans_eq (by simp)
  · obtain ⟨h1, h2, h3, h4⟩ := hSg I hI
    have hlt {i j : Fin D} (h : i < j) : Disjoint (Φ I i) (Φ I j) :=
      disjoint_left.mpr fun _ hxi hxj ↦ (mem_sdiff.mp hxj).2
        (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, (mem_sdiff.mp hxi).1⟩)
    let μ (i : Fin D) := S I i ∩ (univ.filter (· < i)).biUnion (Φ I)
    have hbu i : (univ.filter (· < i)).biUnion (Φ I) = (univ.filter (· < i)).biUnion (S I) := by
      ext x; simp only [Φ, mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff]
      refine ⟨fun ⟨j, h1, h2, _⟩ ↦ ⟨j, h1, h2⟩, fun ⟨j, h1, h2⟩ ↦ ?_⟩
      let T := univ.filter fun k ↦ x ∈ S I k
      have hn : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
      exact ⟨T.min' hn, (min'_le T j (mem_filter.mpr ⟨mem_univ _, h2⟩)).trans_lt h1,
        (mem_filter.mp (min'_mem T hn)).2, fun ⟨k, hk, hxk⟩ ↦
          not_lt.mpr (min'_le T k (mem_filter.mpr ⟨mem_univ _, hxk⟩)) hk⟩
    have hce : cont (Φ I) μ = g (S I) := congrArg g (by ext i x; simp [Φ, μ, hbu])
    exact ⟨isDisjointIncrementTuple_iff.mpr
        ⟨fun _ _ h ↦ (lt_or_gt_of_ne h).elim hlt fun h ↦ (hlt h).symm,
         fun i ↦ (card_le_card sdiff_subset).trans (Nat.le_floor (h2 i))⟩,
      μ, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ mem_powerset.mpr inter_subset_right,
        hce ▸ h4⟩,
      biUnion_subset.mpr fun i _ ↦ sdiff_subset.trans (h1 i), hce ▸ h3⟩

end

end TauCeti.UniformHypergraph
