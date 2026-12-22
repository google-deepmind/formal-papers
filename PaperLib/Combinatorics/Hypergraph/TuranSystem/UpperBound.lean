module

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import PaperLib.Combinatorics.Hypergraph.CoveringSystemBounds
import PaperLib.Combinatorics.Hypergraph.CoveringSystemGraph

/-!
# Pikhurko's Upper Bounds on Turán System Densities `t(r + 1, r)`

Formalization under standard Lean axioms of Pikhurko's (2025) recursive construction and explicit
asymptotic upper bounds on the Turán system densities `turanSystemDensity (r + 1) r`
(`t(r + 1, r)`), building on `PaperLib.Combinatorics.Hypergraph.CoveringSystem`:

1. **Probabilistic recursive construction**: `turanSystemDensity_succ_le_recurrence`.
2. **Explicit upper bounds**: `turanSystemDensity_succ_le_4911`,
   `turanSystemDensity_succ_le_6239`, and `eventually_turanSystemDensity_succ_le_4911`.

## Main declarations

- `TauCeti.UniformHypergraph.turanSystemDensity_succ_le_recurrence`
- `TauCeti.UniformHypergraph.turanSystemDensity_succ_le_4911`
- `TauCeti.UniformHypergraph.turanSystemDensity_succ_le_6239`
- `TauCeti.UniformHypergraph.eventually_turanSystemDensity_succ_le_4911`

## References

* Oleg Pikhurko, Oleg Verbitsky, Maksim Zhukovskii, *New Bounds for the Optimal Density of
  Covering Single-Insertion Codes via the Turán Density*, arXiv:2409.06425 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Filter
open PaperLib.UniformHypergraph

namespace TauCeti.UniformHypergraph

/-! ### Finite Bernoulli subset averaging helpers -/

section BernoulliExpectation

private lemma exists_mem_powerset_le_of_sum_bernoulliWeight_le {α : Type*} [DecidableEq α]
    {p c : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (F : Finset α) {φ : Finset α → ℝ}
    (hle : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A ≤ c) :
    ∃ A ∈ F.powerset, φ A ≤ c := by
  by_contra! hgt
  have hex_pos : ∃ A ∈ F.powerset, 0 < Finset.bernoulliWeight p F A := by
    by_contra! hnonpos
    have hzero : ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A = 0 :=
      sum_eq_zero fun A hA ↦
        le_antisymm (hnonpos A hA) (Finset.bernoulliWeight_nonneg hp₀ hp₁ F A)
    rw [Finset.sum_bernoulliWeight_powerset] at hzero; linarith
  rcases hex_pos with ⟨A₁, hA₁, hpos⟩
  have hstrict : c < ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A := calc
    c = ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * c := by
      rw [← sum_mul, Finset.sum_bernoulliWeight_powerset, one_mul]
    _ < ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * φ A :=
      sum_lt_sum (fun A hA ↦ mul_le_mul_of_nonneg_left (hgt A hA).le
        (Finset.bernoulliWeight_nonneg hp₀ hp₁ F A))
        ⟨A₁, hA₁, mul_lt_mul_of_pos_left (hgt A₁ hA₁) hpos⟩
  linarith

private lemma sum_bernoulliWeight_mul_card_powerset {α : Type*} [DecidableEq α]
    (p : ℝ) (U : Finset α) :
    ∑ C ∈ U.powerset, Finset.bernoulliWeight p U C * (#C : ℝ) = (#U : ℝ) * p := by
  have hcard : ∀ C ∈ U.powerset,
      (#C : ℝ) = ∑ G ∈ U, if ({G} : Finset α) ⊆ C then (1 : ℝ) else 0 := fun C hC ↦ by
    have hCU : C ⊆ U := mem_powerset.mp hC
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
    congr 1; ext G; simp only [mem_filter, singleton_subset_iff]
    exact ⟨fun hGC ↦ ⟨hCU hGC, hGC⟩, fun h ↦ h.2⟩
  calc ∑ C ∈ U.powerset, Finset.bernoulliWeight p U C * (#C : ℝ)
      = ∑ C ∈ U.powerset, Finset.bernoulliWeight p U C *
          ∑ G ∈ U, if ({G} : Finset α) ⊆ C then (1 : ℝ) else 0 :=
          sum_congr rfl fun C hC ↦ by rw [hcard C hC]
    _ = ∑ C ∈ U.powerset, ∑ G ∈ U,
          if ({G} : Finset α) ⊆ C then Finset.bernoulliWeight p U C else 0 :=
          sum_congr rfl fun C _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun G _ ↦ by split_ifs <;> ring
    _ = ∑ G ∈ U, ∑ C ∈ U.powerset,
          if ({G} : Finset α) ⊆ C then Finset.bernoulliWeight p U C else 0 := sum_comm
    _ = ∑ _G ∈ U, p := sum_congr rfl fun G hG ↦ by
          rw [← sum_filter,
            Finset.sum_bernoulliWeight_filter_subset p (singleton_subset_iff.mpr hG),
            card_singleton, pow_one]
    _ = (#U : ℝ) * p := by rw [sum_const, nsmul_eq_mul]

private def badSubsets {V : Type*} [Fintype V] [DecidableEq V] (b : ℕ)
    (C : Finset (Finset V)) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard b).filter fun F ↦ ∀ G ∈ F.powersetCard (b - 1), G ∉ C

private lemma mem_badSubsets_iff {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}
    {C : Finset (Finset V)} {F : Finset V} :
    F ∈ badSubsets b C ↔
      F ⊆ univ ∧ #F = b ∧ ∀ G ∈ F.powersetCard (b - 1), G ∉ C := by
  simp [badSubsets, mem_powersetCard]

private lemma card_badSubsets_one {V : Type*} [Fintype V] [DecidableEq V] :
    #(badSubsets 1 (∅ : Finset (Finset V))) = Fintype.card V := by
  have hEq : badSubsets 1 (∅ : Finset (Finset V)) = (univ : Finset V).powersetCard 1 := by
    ext F
    simp only [badSubsets, mem_filter, mem_powersetCard, subset_univ, true_and,
      and_iff_left_iff_imp]
    intro _ _ _; exact notMem_empty _
  rw [hEq, card_powersetCard, card_univ, Nat.choose_one_right]

private lemma sum_bernoulliWeight_mul_card_badSubsets (n₁ b : ℕ) (p : ℝ) :
    ∑ C ∈ ((univ : Finset (Fin n₁)).powersetCard b).powerset,
        Finset.bernoulliWeight p ((univ : Finset (Fin n₁)).powersetCard b) C *
          (#(badSubsets (b + 1) C) : ℝ) =
      (n₁.choose (b + 1) : ℝ) * (1 - p) ^ (b + 1) := by
  let U := (univ : Finset (Fin n₁)).powersetCard b
  let U' := (univ : Finset (Fin n₁)).powersetCard (b + 1)
  have hcard : ∀ C : Finset (Finset (Fin n₁)),
      (#(badSubsets (b + 1) C) : ℝ) =
        ∑ F ∈ U', if Disjoint (F.powersetCard b) C then (1 : ℝ) else 0 := fun C ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
    congr 1; ext F
    simp only [badSubsets, U', mem_filter, mem_powersetCard, subset_univ, true_and,
      Nat.add_sub_cancel, disjoint_left]
  calc ∑ C ∈ U.powerset, Finset.bernoulliWeight p U C * (#(badSubsets (b + 1) C) : ℝ)
      = ∑ C ∈ U.powerset, Finset.bernoulliWeight p U C *
          ∑ F ∈ U', if Disjoint (F.powersetCard b) C then (1 : ℝ) else 0 :=
          sum_congr rfl fun C _ ↦ by rw [hcard C]
    _ = ∑ C ∈ U.powerset, ∑ F ∈ U',
          if Disjoint (F.powersetCard b) C then Finset.bernoulliWeight p U C else 0 :=
          sum_congr rfl fun C _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun F _ ↦ by split_ifs <;> ring
    _ = ∑ F ∈ U', ∑ C ∈ U.powerset,
          if Disjoint (F.powersetCard b) C then Finset.bernoulliWeight p U C else 0 := sum_comm
    _ = ∑ _F ∈ U', (1 - p) ^ (b + 1) := sum_congr rfl fun F hF ↦ by
          have hsub : F.powersetCard b ⊆ U := fun G hG ↦
            mem_powersetCard.mpr ⟨subset_univ G, (mem_powersetCard.mp hG).2⟩
          have hFcard : #(F.powersetCard b) = b + 1 := by
            rw [card_powersetCard, (mem_powersetCard.mp hF).2, Nat.choose_succ_self_right]
          rw [← sum_filter, Finset.sum_bernoulliWeight_filter_disjoint p hsub, hFcard]
    _ = (n₁.choose (b + 1) : ℝ) * (1 - p) ^ (b + 1) := by
          rw [sum_const, nsmul_eq_mul, show #U' = n₁.choose (b + 1) by
            rw [card_powersetCard, card_univ, Fintype.card_fin]]

private lemma exists_good_slice_family (n₁ b : ℕ) {p c₁ c₂ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∃ C ⊆ (univ : Finset (Fin n₁)).powersetCard b,
      c₁ * (#C : ℝ) + c₂ * (#(badSubsets (b + 1) C) : ℝ) ≤
        c₁ * (n₁.choose b : ℝ) * p + c₂ * (n₁.choose (b + 1) : ℝ) * (1 - p) ^ (b + 1) := by
  let U := (univ : Finset (Fin n₁)).powersetCard b
  have hUcard : (#U : ℝ) = (n₁.choose b : ℝ) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hexp :
      ∑ C ∈ U.powerset, Finset.bernoulliWeight p U C *
          (c₁ * (#C : ℝ) + c₂ * (#(badSubsets (b + 1) C) : ℝ)) =
        c₁ * (n₁.choose b : ℝ) * p + c₂ * (n₁.choose (b + 1) : ℝ) * (1 - p) ^ (b + 1) := by
    have hsplit : ∀ C : Finset (Finset (Fin n₁)),
        Finset.bernoulliWeight p U C * (c₁ * (#C : ℝ) + c₂ * (#(badSubsets (b + 1) C) : ℝ)) =
          c₁ * (Finset.bernoulliWeight p U C * (#C : ℝ)) +
            c₂ * (Finset.bernoulliWeight p U C * (#(badSubsets (b + 1) C) : ℝ)) :=
      fun _ ↦ by ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum, sum_bernoulliWeight_mul_card_powerset]
    dsimp only [U]
    rw [sum_bernoulliWeight_mul_card_badSubsets, ← hUcard]
    simp only [U]
    rw [hUcard]; ring
  rcases exists_mem_powerset_le_of_sum_bernoulliWeight_le hp₀ hp₁ U hexp.le with ⟨C, hC, hCle⟩
  exact ⟨C, mem_powerset.mp hC, hCle⟩

end BernoulliExpectation

/-! ### Recursive construction on `Fin n₀ ⊕ Fin n₁` -/

section SplitConstruction

private lemma disjoint_map_inl_inr {α β : Type*} (A : Finset α) (F : Finset β) :
    Disjoint (A.map Function.Embedding.inl) (F.map Function.Embedding.inr) := by
  rw [disjoint_left]; intro x hxA hxF
  rcases mem_map.mp hxA with ⟨_, _, rfl⟩; rcases mem_map.mp hxF with ⟨_, _, h⟩; cases h

private lemma preimage_union_map_inl_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : Finset (α ⊕ β)) :
    (K.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl ∪
      (K.preimage Sum.inr Sum.inr_injective.injOn).map Function.Embedding.inr = K := by
  ext x; cases x with
  | inl a => simp [Function.Embedding.inl_apply]
  | inr b => simp [Function.Embedding.inr_apply]

private abbrev inlEmb (n₀ n₁ : ℕ) : Fin n₀ ↪ Fin n₀ ⊕ Fin n₁ := Function.Embedding.inl

private abbrev inrEmb (n₀ n₁ : ℕ) : Fin n₁ ↪ Fin n₀ ⊕ Fin n₁ := Function.Embedding.inr

private def splitTuranGraph {n₀ n₁ r : ℕ} (hr : 2 ≤ r)
    (Tr : UniformHypergraph r (Fin n₀)) (T' : UniformHypergraph r (Fin n₁))
    (T : ∀ i : ℕ, UniformHypergraph i (Fin n₀)) (C : ℕ → Finset (Finset (Fin n₁)))
    (hC : ∀ b ∈ Icc 1 (r - 1), C b ⊆ (univ : Finset (Fin n₁)).powersetCard b) :
    UniformHypergraph r (Fin n₀ ⊕ Fin n₁) where
  edges :=
    Tr.edges.image (Finset.map (inlEmb n₀ n₁)) ∪
      (T'.edges ∪ badSubsets r (C (r - 1))).image (Finset.map (inrEmb n₀ n₁)) ∪
      (Icc 1 (r - 1)).biUnion (fun i ↦
        ((univ : Finset (Fin n₀)).powersetCard i ×ˢ C (r - i)).image fun p ↦
          p.1.map (inlEmb n₀ n₁) ∪ p.2.map (inrEmb n₀ n₁)) ∪
      (Icc 1 (r - 1)).biUnion (fun i ↦
        ((T i).edges ×ˢ badSubsets (r - i) (C (r - i - 1))).image fun p ↦
          p.1.map (inlEmb n₀ n₁) ∪ p.2.map (inrEmb n₀ n₁))
  edge_card e he := by
    simp only [mem_union, mem_image, mem_biUnion, mem_Icc, mem_product] at he
    rcases he with ((⟨A, hA, rfl⟩ | ⟨F, hF | hF, rfl⟩) | ⟨i, hi, ⟨A, F⟩, ⟨hA, hF⟩, rfl⟩) |
        ⟨i, hi, ⟨A, F⟩, ⟨hA, hF⟩, rfl⟩
    · rw [card_map, Tr.edge_card A hA]
    · rw [card_map, T'.edge_card F hF]
    · rw [card_map, (mem_badSubsets_iff.mp hF).2.1]
    · have hFcard : #F = r - i :=
        (mem_powersetCard.mp (hC (r - i) (mem_Icc.mpr ⟨by omega, by omega⟩) hF)).2
      dsimp only; rw [card_union_of_disjoint (disjoint_map_inl_inr A F), card_map, card_map,
        (mem_powersetCard.mp hA).2, hFcard]; omega
    · dsimp only; rw [card_union_of_disjoint (disjoint_map_inl_inr A F), card_map, card_map,
        (T i).edge_card A hA, (mem_badSubsets_iff.mp hF).2.1]; omega

private lemma isTuranSystem_splitTuranGraph {n₀ n₁ r : ℕ} (hr : 2 ≤ r)
    {Tr : UniformHypergraph r (Fin n₀)} (hTr : IsTuranSystem Tr (r + 1))
    {T' : UniformHypergraph r (Fin n₁)} (hT' : IsTuranSystem T' (r + 1))
    {T : ∀ i : ℕ, UniformHypergraph i (Fin n₀)}
    (hT : ∀ i ∈ Icc 1 (r - 1), IsTuranSystem (T i) (i + 1))
    {C : ℕ → Finset (Finset (Fin n₁))} (hC0 : C 0 = ∅)
    (hC : ∀ b ∈ Icc 1 (r - 1), C b ⊆ (univ : Finset (Fin n₁)).powersetCard b) :
    IsTuranSystem (splitTuranGraph hr Tr T' T C hC) (r + 1) := by
  rw [isTuranSystem_iff]; intro K hK
  let K₀ : Finset (Fin n₀) := K.preimage Sum.inl Sum.inl_injective.injOn
  let K₁ : Finset (Fin n₁) := K.preimage Sum.inr Sum.inr_injective.injOn
  have hKeq : K₀.map (inlEmb n₀ n₁) ∪ K₁.map (inrEmb n₀ n₁) = K :=
    preimage_union_map_inl_inr K
  have hK0_sub : K₀.map (inlEmb n₀ n₁) ⊆ K := hKeq ▸ subset_union_left
  have hK1_sub : K₁.map (inrEmb n₀ n₁) ⊆ K := hKeq ▸ subset_union_right
  have hcard_sum : #K₀ + #K₁ = r + 1 := by
    have h := congrArg Finset.card hKeq
    rw [card_union_of_disjoint (disjoint_map_inl_inr K₀ K₁), card_map, card_map, hK] at h; exact h
  by_cases hj_top : #K₀ = r + 1
  · rcases (isTuranSystem_iff.mp hTr) K₀ hj_top with ⟨A, hA, hAK₀⟩
    exact ⟨A.map (inlEmb n₀ n₁),
      mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hA))),
      (map_subset_map.mpr hAK₀).trans hK0_sub⟩
  · by_cases hj_zero : #K₀ = 0
    · rcases (isTuranSystem_iff.mp hT') K₁ (by omega) with ⟨F, hF, hFK₁⟩
      exact ⟨F.map (inrEmb n₀ n₁), mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_union_left _ hF)))), (map_subset_map.mpr hFK₁).trans hK1_sub⟩
    · let b : ℕ := r + 1 - #K₀
      by_cases hGex : ∃ G ∈ K₁.powersetCard (b - 1), G ∈ C (b - 1)
      · rcases hGex with ⟨G, hGK₁, hGC⟩
        have hb_ge_two : 2 ≤ b := by
          by_contra hb1; rw [show b - 1 = 0 by omega, hC0] at hGC; exact notMem_empty G hGC
        refine ⟨K₀.map (inlEmb n₀ n₁) ∪ G.map (inrEmb n₀ n₁),
          mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨#K₀, mem_Icc.mpr ⟨by omega, by omega⟩,
              mem_image.mpr ⟨(K₀, G), mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ K₀, rfl⟩,
                (show r - #K₀ = b - 1 by omega) ▸ hGC⟩, rfl⟩⟩)),
          union_subset hK0_sub ((map_subset_map.mpr (mem_powersetCard.mp hGK₁).1).trans hK1_sub)⟩
      · push Not at hGex
        have hK₁bad : K₁ ∈ badSubsets b (C (b - 1)) :=
          mem_badSubsets_iff.mpr ⟨subset_univ K₁, by omega, hGex⟩
        by_cases hj1 : #K₀ = 1
        · exact ⟨K₁.map (inrEmb n₀ n₁), mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_image_of_mem _ (mem_union_right _ ((show b = r by omega) ▸ hK₁bad))))), hK1_sub⟩
        · let i : ℕ := #K₀ - 1
          have hi_mem : i ∈ Icc 1 (r - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
          rcases (isTuranSystem_iff.mp (hT i hi_mem)) K₀ (by omega) with ⟨A, hA, hAK₀⟩
          exact ⟨A.map (inlEmb n₀ n₁) ∪ K₁.map (inrEmb n₀ n₁),
            mem_union_right _ (mem_biUnion.mpr ⟨i, hi_mem, mem_image.mpr
              ⟨(A, K₁), mem_product.mpr ⟨hA, (show r - i = b by omega) ▸ hK₁bad⟩, rfl⟩⟩),
            union_subset ((map_subset_map.mpr hAK₀).trans hK0_sub) hK1_sub⟩

private lemma card_edges_splitTuranGraph_le {n₀ n₁ r : ℕ} (hr : 2 ≤ r)
    (Tr : UniformHypergraph r (Fin n₀)) (T' : UniformHypergraph r (Fin n₁))
    (T : ∀ i : ℕ, UniformHypergraph i (Fin n₀)) (C : ℕ → Finset (Finset (Fin n₁)))
    (hC : ∀ b ∈ Icc 1 (r - 1), C b ⊆ (univ : Finset (Fin n₁)).powersetCard b) :
    #(splitTuranGraph hr Tr T' T C hC).edges ≤
      #Tr.edges + #T'.edges + #(badSubsets r (C (r - 1))) +
        ∑ i ∈ Icc 1 (r - 1),
          (n₀.choose i * #(C (r - i)) + #(T i).edges * #(badSubsets (r - i) (C (r - i - 1)))) := by
  change #(Tr.edges.image (Finset.map (inlEmb n₀ n₁)) ∪
      (T'.edges ∪ badSubsets r (C (r - 1))).image (Finset.map (inrEmb n₀ n₁)) ∪
      (Icc 1 (r - 1)).biUnion (fun i ↦
        ((univ : Finset (Fin n₀)).powersetCard i ×ˢ C (r - i)).image fun p ↦
          p.1.map (inlEmb n₀ n₁) ∪ p.2.map (inrEmb n₀ n₁)) ∪
      (Icc 1 (r - 1)).biUnion (fun i ↦
        ((T i).edges ×ˢ badSubsets (r - i) (C (r - i - 1))).image fun p ↦
          p.1.map (inlEmb n₀ n₁) ∪ p.2.map (inrEmb n₀ n₁))) ≤ _
  have h1 : #(Tr.edges.image (Finset.map (inlEmb n₀ n₁))) ≤ #Tr.edges := card_image_le
  have h2 : #((T'.edges ∪ badSubsets r (C (r - 1))).image (Finset.map (inrEmb n₀ n₁))) ≤
      #T'.edges + #(badSubsets r (C (r - 1))) := card_image_le.trans (card_union_le _ _)
  have h3 : #((Icc 1 (r - 1)).biUnion (fun i ↦
        ((univ : Finset (Fin n₀)).powersetCard i ×ˢ C (r - i)).image fun p ↦
          p.1.map (inlEmb n₀ n₁) ∪ p.2.map (inrEmb n₀ n₁))) ≤
        ∑ i ∈ Icc 1 (r - 1), n₀.choose i * #(C (r - i)) :=
    card_biUnion_le.trans (sum_le_sum fun i _ ↦ card_image_le.trans (by
      rw [card_product, card_powersetCard, card_univ, Fintype.card_fin]))
  have h4 : #((Icc 1 (r - 1)).biUnion (fun i ↦
        ((T i).edges ×ˢ badSubsets (r - i) (C (r - i - 1))).image fun p ↦
          p.1.map (inlEmb n₀ n₁) ∪ p.2.map (inrEmb n₀ n₁))) ≤
        ∑ i ∈ Icc 1 (r - 1), #(T i).edges * #(badSubsets (r - i) (C (r - i - 1))) :=
    card_biUnion_le.trans (sum_le_sum fun i _ ↦ card_image_le.trans (by rw [card_product]))
  have hu := (card_union_le _ _).trans (add_le_add
    ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add h1 h2)) h3)) h4)
  rw [add_assoc _ (∑ i ∈ Icc 1 (r - 1), _) (∑ i ∈ Icc 1 (r - 1), _), ← sum_add_distrib] at hu
  linarith

private lemma sum_Icc_rev (r : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 (r - 1), f (r - i) = ∑ b ∈ Icc 1 (r - 1), f b :=
  sum_bij (fun i _ ↦ r - i)
    (fun i hi ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hi; omega, by have := mem_Icc.mp hi; omega⟩)
    (fun i₁ hi₁ i₂ hi₂ hEq ↦ by have := mem_Icc.mp hi₁; have := mem_Icc.mp hi₂; omega)
    (fun b hb ↦ ⟨r - b, mem_Icc.mpr ⟨by have := mem_Icc.mp hb; omega,
      by have := mem_Icc.mp hb; omega⟩, by have := mem_Icc.mp hb; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_shift_sub (r : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 (r - 2), f (i + 1) = ∑ b ∈ Icc 1 (r - 2), f (r - b) :=
  sum_bij (fun i _ ↦ r - i - 1)
    (fun i hi ↦ mem_Icc.mpr ⟨by have := mem_Icc.mp hi; omega, by have := mem_Icc.mp hi; omega⟩)
    (fun i₁ hi₁ i₂ hi₂ hEq ↦ by have := mem_Icc.mp hi₁; have := mem_Icc.mp hi₂; omega)
    (fun b hb ↦ ⟨r - b - 1, mem_Icc.mpr ⟨by have := mem_Icc.mp hb; omega,
      by have := mem_Icc.mp hb; omega⟩, by have := mem_Icc.mp hb; omega⟩)
    (fun i hi ↦ by have := mem_Icc.mp hi; rw [show r - (r - i - 1) = i + 1 by omega])

private lemma splitTuran_rearrange_lhs {n₀ n₁ r : ℕ} (hr : 2 ≤ r)
    (C : ℕ → Finset (Finset (Fin n₁))) (hC0 : C 0 = ∅) (q : ℕ → ℝ) (hq0 : q 0 = 0) :
    (#(badSubsets r (C (r - 1))) : ℝ) +
        ∑ i ∈ Icc 1 (r - 1),
          ((n₀.choose i : ℝ) * (#(C (r - i)) : ℝ) +
            (turanSystemNumber (i + 1) i n₀ : ℝ) *
              (#(badSubsets (r - i) (C (r - i - 1))) : ℝ)) =
      (turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
        ∑ b ∈ Icc 1 (r - 1),
          ((n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) +
            (if b = r - 1 then (1 : ℝ) else (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ)) *
              (#(badSubsets (b + 1) (C b)) : ℝ)) := by
  let c₂ : ℕ → ℝ := fun b ↦
    if b = r - 1 then 1 else (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ)
  have hsum_C : ∑ i ∈ Icc 1 (r - 1), (n₀.choose i : ℝ) * (#(C (r - i)) : ℝ) =
      ∑ b ∈ Icc 1 (r - 1), (n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) := by
    have h := sum_Icc_rev r (fun k ↦ (n₀.choose (r - k) : ℝ) * (#(C k) : ℝ))
    refine (sum_congr rfl fun i hi ↦ ?_).trans h
    have := mem_Icc.mp hi; rw [show r - (r - i) = i by omega]
  have hIcc_split : Icc 1 (r - 1) = insert (r - 1) (Icc 1 (r - 2)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hnot_mem : r - 1 ∉ Icc 1 (r - 2) := by simp [mem_Icc]; omega
  have hsum_B :
      ∑ i ∈ Icc 1 (r - 1),
          (turanSystemNumber (i + 1) i n₀ : ℝ) * (#(badSubsets (r - i) (C (r - i - 1))) : ℝ) =
        (turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
          ∑ b ∈ Icc 1 (r - 2),
            (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ) * (#(badSubsets (b + 1) (C b)) : ℝ) := by
    rw [hIcc_split, sum_insert hnot_mem]
    have hlast : (turanSystemNumber (r - 1 + 1) (r - 1) n₀ : ℝ) *
          (#(badSubsets (r - (r - 1)) (C (r - (r - 1) - 1))) : ℝ) =
        (turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 := by
      rw [show r - 1 + 1 = r by omega, show r - (r - 1) = 1 by omega, Nat.sub_self, hC0,
        card_badSubsets_one, Fintype.card_fin, Nat.choose_one_right, hq0]; ring
    rw [hlast]; congr 1
    have hsh := sum_Icc_shift_sub r (fun k ↦
      (turanSystemNumber k (k - 1) n₀ : ℝ) * (#(badSubsets (r - k + 1) (C (r - k))) : ℝ))
    refine (sum_congr rfl fun i hi ↦ ?_).trans (hsh.trans (sum_congr rfl fun b hb ↦ ?_))
    · have := mem_Icc.mp hi
      rw [Nat.add_sub_cancel, show r - (i + 1) = r - i - 1 by omega,
        show r - i - 1 + 1 = r - i by omega]
    · have := mem_Icc.mp hb
      rw [show r - (r - b) = b by omega, show b + 1 = r - (r - b) + 1 by omega]
  change _ = (turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
    ∑ b ∈ Icc 1 (r - 1), ((n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) +
      c₂ b * (#(badSubsets (b + 1) (C b)) : ℝ))
  rw [sum_add_distrib, hsum_C, hsum_B]
  have hsplitC : ∑ b ∈ Icc 1 (r - 1), (n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) =
      (n₀.choose (r - (r - 1)) : ℝ) * (#(C (r - 1)) : ℝ) +
        ∑ b ∈ Icc 1 (r - 2), (n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) := by
    rw [hIcc_split, sum_insert hnot_mem]
  have hc2_last : c₂ (r - 1) = 1 := by simp [c₂]
  have hsum_rest : ∑ b ∈ Icc 1 (r - 2),
        ((n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) + c₂ b * (#(badSubsets (b + 1) (C b)) : ℝ)) =
      ∑ b ∈ Icc 1 (r - 2), (n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) +
        ∑ b ∈ Icc 1 (r - 2),
          (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ) * (#(badSubsets (b + 1) (C b)) : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b hb ↦ by
      have hne : b ≠ r - 1 := by have := (mem_Icc.mp hb).2; omega
      simp [c₂, hne]
  conv_rhs => rw [hIcc_split, sum_insert hnot_mem]
  rw [hsplitC, hsum_rest, hc2_last, one_mul, show r - 1 + 1 = r by omega]; ring

private lemma splitTuran_rearrange_rhs {n₀ n₁ r : ℕ} (hr : 2 ≤ r) (q : ℕ → ℝ) :
    (turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
        ∑ b ∈ Icc 1 (r - 1),
          ((n₀.choose (r - b) : ℝ) * (n₁.choose b : ℝ) * q b +
            (if b = r - 1 then (1 : ℝ) else (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ)) *
              (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1)) =
      (n₁.choose r : ℝ) * (1 - q (r - 1)) ^ r +
        ∑ i ∈ Icc 1 (r - 1),
          ((n₀.choose i : ℝ) * (n₁.choose (r - i) : ℝ) * q (r - i) +
            (turanSystemNumber (i + 1) i n₀ : ℝ) * (n₁.choose (r - i) : ℝ) *
              (1 - q (r - i - 1)) ^ (r - i)) := by
  let c₂ : ℕ → ℝ := fun b ↦
    if b = r - 1 then 1 else (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ)
  change (turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
      ∑ b ∈ Icc 1 (r - 1), ((n₀.choose (r - b) : ℝ) * (n₁.choose b : ℝ) * q b +
        c₂ b * (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1)) = _
  rw [sum_add_distrib, sum_add_distrib]
  have hleft : ∑ b ∈ Icc 1 (r - 1), (n₀.choose (r - b) : ℝ) * (n₁.choose b : ℝ) * q b =
      ∑ i ∈ Icc 1 (r - 1), (n₀.choose i : ℝ) * (n₁.choose (r - i) : ℝ) * q (r - i) := by
    have h := sum_Icc_rev r (fun k ↦ (n₀.choose (r - k) : ℝ) * (n₁.choose k : ℝ) * q k)
    refine Eq.trans h.symm (sum_congr rfl fun i hi ↦ ?_)
    have := mem_Icc.mp hi; rw [show r - (r - i) = i by omega]
  have hIcc_split : Icc 1 (r - 1) = insert (r - 1) (Icc 1 (r - 2)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hnot_mem : r - 1 ∉ Icc 1 (r - 2) := by simp [mem_Icc]; omega
  have hright_lhs :
      ∑ b ∈ Icc 1 (r - 1), c₂ b * (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1) =
        (n₁.choose r : ℝ) * (1 - q (r - 1)) ^ r +
          ∑ b ∈ Icc 1 (r - 2),
            (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ) *
              (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1) := by
    rw [hIcc_split, sum_insert hnot_mem]
    have hc : c₂ (r - 1) = 1 := by simp [c₂]
    rw [hc, one_mul, show r - 1 + 1 = r by omega]; congr 1
    refine sum_congr rfl fun b hb ↦ ?_
    have hne : b ≠ r - 1 := by have := (mem_Icc.mp hb).2; omega
    simp [c₂, hne]
  have hright_rhs :
      ∑ i ∈ Icc 1 (r - 1),
          (turanSystemNumber (i + 1) i n₀ : ℝ) * (n₁.choose (r - i) : ℝ) *
            (1 - q (r - i - 1)) ^ (r - i) =
        (turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
          ∑ b ∈ Icc 1 (r - 2),
            (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ) *
              (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1) := by
    rw [hIcc_split, sum_insert hnot_mem, show r - 1 + 1 = r by omega,
      show r - (r - 1) = 1 by omega, Nat.sub_self]; congr 1
    have hsh := sum_Icc_shift_sub r (fun k ↦ (turanSystemNumber k (k - 1) n₀ : ℝ) *
      (n₁.choose (r - k + 1) : ℝ) * (1 - q (r - k)) ^ (r - k + 1))
    refine (sum_congr rfl fun i hi ↦ ?_).trans (hsh.trans (sum_congr rfl fun b hb ↦ ?_))
    · have := mem_Icc.mp hi
      rw [Nat.add_sub_cancel, show r - (i + 1) = r - i - 1 by omega,
        show r - i - 1 + 1 = r - i by omega]
    · have := mem_Icc.mp hb
      rw [show r - (r - b) = b by omega, show b + 1 = r - (r - b) + 1 by omega]
  rw [hleft, hright_lhs, hright_rhs]; ring

private lemma turanSystemNumber_add_le_recurrence_Icc {r : ℕ} (hr : 2 ≤ r) (n₀ n₁ : ℕ)
    {q : ℕ → ℝ} (hq0_nonneg : ∀ b < r, 0 ≤ q b) (hq1 : ∀ b < r, q b ≤ 1) (hq0 : q 0 = 0) :
    (turanSystemNumber (r + 1) r (n₀ + n₁) : ℝ) ≤
      (turanSystemNumber (r + 1) r n₀ : ℝ) + (turanSystemNumber (r + 1) r n₁ : ℝ) +
        (n₁.choose r : ℝ) * (1 - q (r - 1)) ^ r +
        ∑ i ∈ Icc 1 (r - 1),
          ((n₀.choose i : ℝ) * (n₁.choose (r - i) : ℝ) * q (r - i) +
            (turanSystemNumber (i + 1) i n₀ : ℝ) * (n₁.choose (r - i) : ℝ) *
              (1 - q (r - i - 1)) ^ (r - i)) := by
  classical
  obtain ⟨Tr, hTr_sys, hTr_card⟩ := exists_isTuranSystem_card_edges_eq_turanSystemNumber
    (k := r + 1) (r := r) (n := n₀) (Or.inl (by omega))
  obtain ⟨T', hT'_sys, hT'_card⟩ := exists_isTuranSystem_card_edges_eq_turanSystemNumber
    (k := r + 1) (r := r) (n := n₁) (Or.inl (by omega))
  have hT_ex : ∀ i : ℕ, ∃ Ti : UniformHypergraph i (Fin n₀),
      IsTuranSystem Ti (i + 1) ∧ #Ti.edges = turanSystemNumber (i + 1) i n₀ := fun i ↦
    exists_isTuranSystem_card_edges_eq_turanSystemNumber
      (k := i + 1) (r := i) (n := n₀) (Or.inl (by omega))
  let T : ∀ i : ℕ, UniformHypergraph i (Fin n₀) := fun i ↦ (hT_ex i).choose
  have hT_sys : ∀ i ∈ Icc 1 (r - 1), IsTuranSystem (T i) (i + 1) :=
    fun i _ ↦ (hT_ex i).choose_spec.1
  have hT_card : ∀ i : ℕ, #(T i).edges = turanSystemNumber (i + 1) i n₀ :=
    fun i ↦ (hT_ex i).choose_spec.2
  let c₂ : ℕ → ℝ := fun b ↦
    if b = r - 1 then 1 else (turanSystemNumber (r - b) (r - b - 1) n₀ : ℝ)
  have hC_ex : ∀ b ∈ Icc 1 (r - 1), ∃ Cb ⊆ (univ : Finset (Fin n₁)).powersetCard b,
      (n₀.choose (r - b) : ℝ) * (#Cb : ℝ) + c₂ b * (#(badSubsets (b + 1) Cb) : ℝ) ≤
        (n₀.choose (r - b) : ℝ) * (n₁.choose b : ℝ) * q b +
          c₂ b * (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1) := fun b hb ↦ by
    have hb_lt : b < r := by have := (mem_Icc.mp hb).2; omega
    exact exists_good_slice_family n₁ b (hq0_nonneg b hb_lt) (hq1 b hb_lt)
  let C : ℕ → Finset (Finset (Fin n₁)) := fun b ↦
    if hb : b ∈ Icc 1 (r - 1) then (hC_ex b hb).choose else ∅
  have hC0 : C 0 = ∅ := by
    dsimp only [C]; split_ifs with h
    · exact absurd (mem_Icc.mp h).1 (by omega)
    · rfl
  have hCsub : ∀ b ∈ Icc 1 (r - 1), C b ⊆ (univ : Finset (Fin n₁)).powersetCard b := fun b hb ↦ by
    dsimp only [C]; split_ifs; exact (hC_ex b hb).choose_spec.1
  have hCbound : ∀ b ∈ Icc 1 (r - 1),
      (n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) + c₂ b * (#(badSubsets (b + 1) (C b)) : ℝ) ≤
        (n₀.choose (r - b) : ℝ) * (n₁.choose b : ℝ) * q b +
          c₂ b * (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1) := fun b hb ↦ by
    dsimp only [C]; split_ifs; exact (hC_ex b hb).choose_spec.2
  let H := splitTuranGraph hr Tr T' T C hCsub
  have hT_le : (turanSystemNumber (r + 1) r (n₀ + n₁) : ℝ) ≤ (#H.edges : ℝ) := by
    have hle := turanSystemNumber_le_card_edges_of_fintype
      (isTuranSystem_splitTuranGraph hr hTr_sys hT'_sys hT_sys hC0 hCsub)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; exact_mod_cast hle
  have hH_le : (#H.edges : ℝ) ≤ (turanSystemNumber (r + 1) r n₀ : ℝ) +
      (turanSystemNumber (r + 1) r n₁ : ℝ) + #(badSubsets r (C (r - 1))) +
      ∑ i ∈ Icc 1 (r - 1), ((n₀.choose i : ℝ) * (#(C (r - i)) : ℝ) +
        (turanSystemNumber (i + 1) i n₀ : ℝ) * (#(badSubsets (r - i) (C (r - i - 1))) : ℝ)) := by
    have hcast : (#H.edges : ℝ) ≤ (#Tr.edges : ℝ) + (#T'.edges : ℝ) +
        (#(badSubsets r (C (r - 1))) : ℝ) + ∑ i ∈ Icc 1 (r - 1),
          ((n₀.choose i : ℝ) * (#(C (r - i)) : ℝ) +
            (#(T i).edges : ℝ) * (#(badSubsets (r - i) (C (r - i - 1))) : ℝ)) := by
      exact_mod_cast card_edges_splitTuranGraph_le hr Tr T' T C hCsub
    simpa only [hTr_card, hT'_card, hT_card] using hcast
  have hsum := sum_le_sum fun b hb ↦ hCbound b hb
  calc (turanSystemNumber (r + 1) r (n₀ + n₁) : ℝ)
      ≤ (#H.edges : ℝ) := hT_le
    _ ≤ (turanSystemNumber (r + 1) r n₀ : ℝ) + (turanSystemNumber (r + 1) r n₁ : ℝ) +
          ((turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
            ∑ b ∈ Icc 1 (r - 1), ((n₀.choose (r - b) : ℝ) * (#(C b) : ℝ) +
              c₂ b * (#(badSubsets (b + 1) (C b)) : ℝ))) := by
          rw [← splitTuran_rearrange_lhs hr C hC0 q hq0]; linarith
    _ ≤ (turanSystemNumber (r + 1) r n₀ : ℝ) + (turanSystemNumber (r + 1) r n₁ : ℝ) +
          ((turanSystemNumber r (r - 1) n₀ : ℝ) * (n₁.choose 1 : ℝ) * (1 - q 0) ^ 1 +
            ∑ b ∈ Icc 1 (r - 1), ((n₀.choose (r - b) : ℝ) * (n₁.choose b : ℝ) * q b +
              c₂ b * (n₁.choose (b + 1) : ℝ) * (1 - q b) ^ (b + 1))) := by linarith
    _ = _ := by rw [splitTuran_rearrange_rhs hr q]; ring

end SplitConstruction

/-! ### Asymptotic blowup limit for the recursive construction -/

section AsymptoticLimit

private lemma split_floor_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    ⌊α * (n : ℝ)⌋₊ ≤ n := by
  have hle : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
    (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hα1.le)
  exact_mod_cast hle

private lemma tendsto_floor_div_nat {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun n : ℕ ↦ (⌊α * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (nhds α) := by
  have hlo : Tendsto (fun n : ℕ ↦ α - 1 / (n : ℝ)) atTop (nhds α) := by
    simpa using tendsto_const_nhds (x := α).sub
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt := Nat.lt_floor_add_one (α * (n : ℝ))
    rw [le_div_iff₀ hn0]
    have hmul : (α - 1 / (n : ℝ)) * (n : ℝ) = α * (n : ℝ) - 1 := by field_simp [hn0.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    exact (div_le_iff₀ hn0).mpr (Nat.floor_le (by positivity))

private lemma tendsto_sub_floor_div_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ((n - ⌊α * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 - α)) := by
  refine (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_floor_div_nat hα0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (split_floor_le hα0 hα1 n), sub_div, div_self hn0]

private lemma tendsto_atTop_of_tendsto_div_nat {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hdiv : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (nhds c)) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv.eventually (le_mem_nhds (show c / 2 < c by linarith)))
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) * (b : ℝ) / c)
  refine ⟨max (max N M) 1, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left N M).trans ((le_max_left _ 1).trans hn)
  have hMn : M ≤ n := (le_max_right N M).trans ((le_max_left _ 1).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : c / 2 * (n : ℝ) ≤ (f n : ℝ) := (le_div_iff₀ hn0).mp (hN n hNn)
  have h2 : (2 : ℝ) * (b : ℝ) / c < (n : ℝ) := hM.trans_le (by exact_mod_cast hMn)
  have h3 : (b : ℝ) < c / 2 * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < c / 2 by positivity)
    have heq : c / 2 * ((2 : ℝ) * (b : ℝ) / c) = (b : ℝ) := by field_simp [hc.ne']
    linarith
  exact_mod_cast h3.le.trans h1

private lemma tendsto_factorial_mul_choose_div_pow_split {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    {β : ℝ} (hdiv : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (nhds β)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (k.factorial : ℝ) * ((f n).choose k : ℝ) / (n : ℝ) ^ k)
      atTop (nhds (β ^ k)) := by
  have hprod := ((tendsto_factorial_mul_choose_div_pow k).comp hf).mul (hdiv.pow k)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hf.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hfn hn
  have hf0 : (f n : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]; rw [div_pow]; field_simp [hf0, hn0]

private lemma tendsto_factorial_mul_turanSystemNumber_div_pow_split {f : ℕ → ℕ}
    (hf : Tendsto f atTop atTop)
    {β : ℝ} (hdiv : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (nhds β))
    (k r : ℕ) :
    Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (turanSystemNumber k r (f n) : ℝ) / (n : ℝ) ^ r)
      atTop (nhds (turanSystemDensity k r * β ^ r)) := by
  have hprod := ((tendsto_factorial_mul_turanSystemNumber_div_pow k r).comp hf).mul (hdiv.pow r)
  refine hprod.congr' ?_
  filter_upwards [hf.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hfn hn
  have hf0 : (f n : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]; rw [div_pow]; field_simp [hf0, hn0]

private lemma tendsto_split_prod_cross {α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r i : ℕ} (hir : i ≤ r) {g : ℕ → ℕ}
    (hg : Tendsto (fun n : ℕ ↦ (i.factorial : ℝ) * (g n : ℝ) / (n : ℝ) ^ i) atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (g n : ℝ) *
        ((n - ⌊α * (n : ℝ)⌋₊).choose (r - i) : ℝ) / (n : ℝ) ^ r)
      atTop (nhds ((r.choose i : ℝ) * (L * (1 - α) ^ (r - i)))) := by
  have hd1 := tendsto_sub_floor_div_nat hα0 hα1
  have hprod := (tendsto_const_nhds (x := (r.choose i : ℝ))).mul
    (hg.mul (tendsto_factorial_mul_choose_div_pow_split
      (tendsto_atTop_of_tendsto_div_nat (sub_pos.mpr hα1) hd1) hd1 (r - i)))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hfac : (r.factorial : ℝ) = (r.choose i : ℝ) * (i.factorial : ℝ) *
      ((r - i).factorial : ℝ) := by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hir).symm
  have hi_fac : (i.factorial : ℝ) ≠ 0 := by positivity
  have hri_fac : ((r - i).factorial : ℝ) ≠ 0 := by positivity
  rw [hfac, show (n : ℝ) ^ r = (n : ℝ) ^ i * (n : ℝ) ^ (r - i) by
    rw [← pow_add, Nat.add_sub_of_le hir]]; field_simp [hn0, hi_fac, hri_fac]

/-- **Pikhurko's recursive construction inequality**: for every `r ≥ 2`, `α ∈ (0, 1)`, and
probability tuple `p : Fin r → [0, 1]` with `p ⟨0, _⟩ = 0`,
`(1 - α ^ r - (1 - α) ^ r) * t(r + 1, r) ≤ (1 - α) ^ r * (1 - p_{r - 1}) ^ r +
  ∑ i, r.choose (i + 1) * α ^ (i + 1) * (1 - α) ^ (r - (i + 1)) *
    (p_{r - (i + 1)} + t(i + 2, i + 1) * (1 - p_{r - (i + 2)}) ^ (r - (i + 1)))`. -/
theorem turanSystemDensity_succ_le_recurrence {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {p : Fin r → ℝ}
    (hp0 : ∀ b : Fin r, 0 ≤ p b) (hp1 : ∀ b : Fin r, p b ≤ 1)
    (hp_zero : p ⟨0, by omega⟩ = 0) :
    (1 - α ^ r - (1 - α) ^ r) * turanSystemDensity (r + 1) r ≤
      (1 - α) ^ r * (1 - p ⟨r - 1, by omega⟩) ^ r +
        ∑ i : Fin (r - 1),
          (r.choose (i.val + 1) : ℝ) * α ^ (i.val + 1) * (1 - α) ^ (r - (i.val + 1)) *
            (p ⟨r - (i.val + 1), by omega⟩ +
              turanSystemDensity (i.val + 2) (i.val + 1) *
                (1 - p ⟨r - (i.val + 2), by omega⟩) ^ (r - (i.val + 1))) := by
  let q : ℕ → ℝ := fun b ↦ if hb : b < r then p ⟨b, hb⟩ else 0
  have hq_eq : ∀ b (hb : b < r), q b = p ⟨b, hb⟩ := fun b hb ↦ by dsimp only [q]; split_ifs; rfl
  have hq0_nonneg : ∀ b < r, 0 ≤ q b := fun b hb ↦ by rw [hq_eq b hb]; exact hp0 _
  have hq1 : ∀ b < r, q b ≤ 1 := fun b hb ↦ by rw [hq_eq b hb]; exact hp1 _
  have hq0 : q 0 = 0 := by rw [hq_eq 0 (by omega)]; exact hp_zero
  let n₀ : ℕ → ℕ := fun n ↦ ⌊α * (n : ℝ)⌋₊
  let n₁ : ℕ → ℕ := fun n ↦ n - n₀ n
  have hd0 := tendsto_floor_div_nat hα0
  have hd1 := tendsto_sub_floor_div_nat hα0 hα1
  have hleft := tendsto_factorial_mul_turanSystemNumber_div_pow (r + 1) r
  have ht1 := tendsto_factorial_mul_turanSystemNumber_div_pow_split
    (tendsto_atTop_of_tendsto_div_nat hα0 hd0) hd0 (r + 1) r
  have ht2 := tendsto_factorial_mul_turanSystemNumber_div_pow_split
    (tendsto_atTop_of_tendsto_div_nat (sub_pos.mpr hα1) hd1) hd1 (r + 1) r
  have ht3 := (tendsto_factorial_mul_choose_div_pow_split
    (tendsto_atTop_of_tendsto_div_nat (sub_pos.mpr hα1) hd1) hd1 r).mul_const ((1 - q (r - 1)) ^ r)
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Icc 1 (r - 1),
      ((r.factorial : ℝ) * ((n₀ n).choose i : ℝ) * ((n₁ n).choose (r - i) : ℝ) / (n : ℝ) ^ r *
          q (r - i) +
        (r.factorial : ℝ) * (turanSystemNumber (i + 1) i (n₀ n) : ℝ) *
          ((n₁ n).choose (r - i) : ℝ) / (n : ℝ) ^ r * (1 - q (r - i - 1)) ^ (r - i))) atTop
      (nhds (∑ i ∈ Icc 1 (r - 1),
        ((r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * q (r - i) +
          (r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * turanSystemDensity (i + 1) i *
            (1 - q (r - i - 1)) ^ (r - i)))) :=
    tendsto_finsetSum _ fun i hi ↦ by
      have hir : i ≤ r := by have := (mem_Icc.mp hi).2; omega
      have hA := (tendsto_split_prod_cross hα0 hα1 hir
        (tendsto_factorial_mul_choose_div_pow_split
          (tendsto_atTop_of_tendsto_div_nat hα0 hd0) hd0 i)).mul_const (q (r - i))
      have hB := (tendsto_split_prod_cross hα0 hα1 hir
        (tendsto_factorial_mul_turanSystemNumber_div_pow_split
          (tendsto_atTop_of_tendsto_div_nat hα0 hd0) hd0 (i + 1) i)).mul_const
          ((1 - q (r - i - 1)) ^ (r - i))
      rw [show (r.choose i : ℝ) * (α ^ i * (1 - α) ^ (r - i)) * q (r - i) =
          (r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * q (r - i) by ring] at hA
      rw [show (r.choose i : ℝ) * (turanSystemDensity (i + 1) i * α ^ i * (1 - α) ^ (r - i)) *
          (1 - q (r - i - 1)) ^ (r - i) =
          (r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * turanSystemDensity (i + 1) i *
            (1 - q (r - i - 1)) ^ (r - i) by ring] at hB
      exact hA.add hB
  have hbound : turanSystemDensity (r + 1) r ≤
      turanSystemDensity (r + 1) r * α ^ r + turanSystemDensity (r + 1) r * (1 - α) ^ r +
        (1 - α) ^ r * (1 - q (r - 1)) ^ r + ∑ i ∈ Icc 1 (r - 1),
          ((r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * q (r - i) +
            (r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * turanSystemDensity (i + 1) i *
              (1 - q (r - i - 1)) ^ (r - i)) := by
    refine le_of_tendsto_of_tendsto hleft (((ht1.add ht2).add ht3).add hsum) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hrec := turanSystemNumber_add_le_recurrence_Icc hr (n₀ n) (n₁ n) hq0_nonneg hq1 hq0
    rw [Nat.add_sub_of_le (split_floor_le hα0 hα1 n)] at hrec
    have hmul := mul_le_mul_of_nonneg_left hrec (show (0 : ℝ) ≤ (r.factorial : ℝ) / (n : ℝ) ^ r by
      positivity)
    have hRHS : (r.factorial : ℝ) / (n : ℝ) ^ r * ((turanSystemNumber (r + 1) r (n₀ n) : ℝ) +
          (turanSystemNumber (r + 1) r (n₁ n) : ℝ) +
          ((n₁ n).choose r : ℝ) * (1 - q (r - 1)) ^ r +
          ∑ i ∈ Icc 1 (r - 1), (((n₀ n).choose i : ℝ) * ((n₁ n).choose (r - i) : ℝ) * q (r - i) +
            (turanSystemNumber (i + 1) i (n₀ n) : ℝ) * ((n₁ n).choose (r - i) : ℝ) *
              (1 - q (r - i - 1)) ^ (r - i))) =
        (r.factorial : ℝ) * (turanSystemNumber (r + 1) r (n₀ n) : ℝ) / (n : ℝ) ^ r +
          (r.factorial : ℝ) * (turanSystemNumber (r + 1) r (n₁ n) : ℝ) / (n : ℝ) ^ r +
          (r.factorial : ℝ) * ((n₁ n).choose r : ℝ) / (n : ℝ) ^ r * (1 - q (r - 1)) ^ r +
          ∑ i ∈ Icc 1 (r - 1),
            ((r.factorial : ℝ) * ((n₀ n).choose i : ℝ) * ((n₁ n).choose (r - i) : ℝ) /
                (n : ℝ) ^ r * q (r - i) +
              (r.factorial : ℝ) * (turanSystemNumber (i + 1) i (n₀ n) : ℝ) *
                ((n₁ n).choose (r - i) : ℝ) / (n : ℝ) ^ r * (1 - q (r - i - 1)) ^ (r - i)) := by
      simp_rw [mul_add, mul_sum]
      refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun _ _ ↦ by ring); ring
    linarith [show (r.factorial : ℝ) / (n : ℝ) ^ r * (turanSystemNumber (r + 1) r n : ℝ) =
      (r.factorial : ℝ) * (turanSystemNumber (r + 1) r n : ℝ) / (n : ℝ) ^ r by ring]
  have hsum_fin :
      ∑ i ∈ Icc 1 (r - 1),
          ((r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * q (r - i) +
            (r.choose i : ℝ) * α ^ i * (1 - α) ^ (r - i) * turanSystemDensity (i + 1) i *
              (1 - q (r - i - 1)) ^ (r - i)) =
        ∑ i : Fin (r - 1),
          (r.choose (i.val + 1) : ℝ) * α ^ (i.val + 1) * (1 - α) ^ (r - (i.val + 1)) *
            (p ⟨r - (i.val + 1), by omega⟩ +
              turanSystemDensity (i.val + 2) (i.val + 1) *
                (1 - p ⟨r - (i.val + 2), by omega⟩) ^ (r - (i.val + 1))) := by
    refine sum_bij (fun j _ ↦ ⟨j - 1, by have := (mem_Icc.mp ‹_›).2; omega⟩)
      (fun _ _ ↦ mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
        have := (mem_Icc.mp hj₁).1; have := (mem_Icc.mp hj₂).1
        have := congrArg Fin.val hEq; dsimp at this; omega)
      (fun i _ ↦ ⟨i.val + 1, mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩,
        Fin.ext (by dsimp)⟩)
      (fun j hj ↦ by
        have hj1 := (mem_Icc.mp hj).1; have hj2 := (mem_Icc.mp hj).2
        have h1 : (⟨j - 1, by omega⟩ : Fin (r - 1)).val + 1 = j := by dsimp; omega
        have h2 : (⟨j - 1, by omega⟩ : Fin (r - 1)).val + 2 = j + 1 := by dsimp; omega
        have hqA' : (⟨r - ((⟨j - 1, by omega⟩ : Fin (r - 1)).val + 1), by omega⟩ : Fin r) =
            ⟨r - j, by omega⟩ := Fin.ext (by dsimp; omega)
        have hqB' : (⟨r - ((⟨j - 1, by omega⟩ : Fin (r - 1)).val + 2), by omega⟩ : Fin r) =
            ⟨r - j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hqA', hqB', h1, h2, hq_eq (r - j) (by omega), hq_eq (r - j - 1) (by omega)]; ring)
  rw [hsum_fin, hq_eq (r - 1) (by omega)] at hbound
  linarith

end AsymptoticLimit

/-! ### Explicit upper bounds `4.911 / (r + 1)` and `6.239 / (r + 1)` -/

section PikhurkoBounds

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.one_sub_le_exp_neg x]

private lemma exp_neg_2512_bounds :
    (811 : ℝ) / 10000 ≤ Real.exp (-(2512 / 1000 : ℝ)) ∧
      Real.exp (-(2512 / 1000 : ℝ)) ≤ (8111 : ℝ) / 100000 := by
  have hb := Real.exp_bound (x := -(628 / 1000 : ℝ)) (by norm_num) (n := 8) (by decide)
  have hs : ∑ m ∈ range 8, (-(628 / 1000 : ℝ)) ^ m / (m.factorial : ℝ) =
      1 - (628 / 1000 : ℝ) + (628 / 1000 : ℝ) ^ 2 / 2 - (628 / 1000 : ℝ) ^ 3 / 6 +
        (628 / 1000 : ℝ) ^ 4 / 24 - (628 / 1000 : ℝ) ^ 5 / 120 +
        (628 / 1000 : ℝ) ^ 6 / 720 - (628 / 1000 : ℝ) ^ 7 / 5040 := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]; norm_num [Nat.factorial]
  rw [hs] at hb
  have hlo_q : (53365 : ℝ) / 100000 ≤ Real.exp (-(628 / 1000 : ℝ)) := by
    have h1 := (abs_sub_le_iff.mp hb).2; norm_num at h1; linarith
  have hhi_q : Real.exp (-(628 / 1000 : ℝ)) ≤ (533659 : ℝ) / 1000000 := by
    have h1 := (abs_sub_le_iff.mp hb).1; norm_num at h1; linarith
  rw [show Real.exp (-(2512 / 1000 : ℝ)) = Real.exp (-(628 / 1000 : ℝ)) ^ 4 by
    rw [← Real.exp_natCast_mul]; congr 1; norm_num]
  refine ⟨?_, ?_⟩
  · have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 53365 / 100000) hlo_q 4
    linarith [show (811 : ℝ) / 10000 ≤ (53365 / 100000 : ℝ) ^ 4 by norm_num]
  · have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hhi_q 4
    linarith [show (533659 / 1000000 : ℝ) ^ 4 ≤ (8111 : ℝ) / 100000 by norm_num]

private noncomputable def pikhurkoProbVal (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1 - Real.exp (-(2512 / 1000 : ℝ) / ((k : ℝ) + 1))

private lemma pikhurkoProbVal_nonneg (k : ℕ) : 0 ≤ pikhurkoProbVal k := by
  dsimp only [pikhurkoProbVal]; split_ifs
  · exact le_rfl
  · have hle : -(2512 / 1000 : ℝ) / ((k : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith [Real.exp_le_one_iff.mpr hle]

private lemma pikhurkoProbVal_le_one (k : ℕ) : pikhurkoProbVal k ≤ 1 := by
  dsimp only [pikhurkoProbVal]; split_ifs; · norm_num
  · linarith [Real.exp_pos (-(2512 / 1000 : ℝ) / ((k : ℝ) + 1))]

private lemma pikhurkoProbVal_zero : pikhurkoProbVal 0 = 0 := by simp [pikhurkoProbVal]

private lemma pikhurkoProbVal_le_div (k : ℕ) :
    pikhurkoProbVal k ≤ (2512 / 1000 : ℝ) / ((k : ℝ) + 1) := by
  dsimp only [pikhurkoProbVal]; split_ifs; · positivity
  · rw [neg_div]; exact one_sub_exp_neg_le _

private lemma one_sub_pikhurkoProbVal_pow {k : ℕ} (hk : 1 ≤ k) :
    (1 - pikhurkoProbVal k) ^ (k + 1) = Real.exp (-(2512 / 1000 : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  dsimp only [pikhurkoProbVal]; split_ifs with h
  · exact absurd h hk0
  · rw [sub_sub_cancel, ← Real.exp_natCast_mul]; congr 1
    have hden : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hden]

private lemma pikhurko_recurrence_apply {r : ℕ} (hr : 3 ≤ r) :
    (1 - (285 / 1000 : ℝ) ^ r - (715 / 1000 : ℝ) ^ r) * turanSystemDensity (r + 1) r ≤
      (715 / 1000 : ℝ) ^ r * Real.exp (-(2512 / 1000 : ℝ)) +
        ∑ i ∈ Icc 1 (r - 1),
          (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r - i) *
            (pikhurkoProbVal (r - i) +
              turanSystemDensity (i + 1) i * (1 - pikhurkoProbVal (r - i - 1)) ^ (r - i)) := by
  let p : Fin r → ℝ := fun b ↦ pikhurkoProbVal b.val
  have hrec := turanSystemDensity_succ_le_recurrence (by omega : 2 ≤ r) (α := 285 / 1000)
    (by norm_num) (by norm_num) (fun b ↦ pikhurkoProbVal_nonneg b.val)
    (fun b ↦ pikhurkoProbVal_le_one b.val) pikhurkoProbVal_zero
  rw [show (1 : ℝ) - 285 / 1000 = 715 / 1000 by norm_num] at hrec
  have hpow_top : (1 - p ⟨r - 1, by omega⟩) ^ r = Real.exp (-(2512 / 1000 : ℝ)) := by
    simpa [p, show (r - 1) + 1 = r by omega] using
      one_sub_pikhurkoProbVal_pow (k := r - 1) (by omega)
  have hsum_eq :
      ∑ i : Fin (r - 1), (r.choose (i.val + 1) : ℝ) * (285 / 1000 : ℝ) ^ (i.val + 1) *
          (715 / 1000 : ℝ) ^ (r - (i.val + 1)) * (p ⟨r - (i.val + 1), by omega⟩ +
            turanSystemDensity (i.val + 2) (i.val + 1) *
              (1 - p ⟨r - (i.val + 2), by omega⟩) ^ (r - (i.val + 1))) =
        ∑ i ∈ Icc 1 (r - 1),
          (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r - i) *
            (pikhurkoProbVal (r - i) +
              turanSystemDensity (i + 1) i * (1 - pikhurkoProbVal (r - i - 1)) ^ (r - i)) :=
    sum_bij (fun i _ ↦ i.val + 1)
      (fun i _ ↦ mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩)
      (fun i₁ _ i₂ _ hEq ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega⟩,
        mem_univ _, by have := (mem_Icc.mp hj).1; dsimp; omega⟩)
      (fun i _ ↦ by simp only [p, show i.val + 2 = i.val + 1 + 1 by omega,
        show r - (i.val + 1 + 1) = r - (i.val + 1) - 1 by omega])
  rw [hpow_top, hsum_eq] at hrec; exact hrec

private lemma turanSystemDensity_one_right {k : ℕ} (hk : 1 ≤ k) :
    turanSystemDensity k 1 = 1 := by
  refine le_antisymm (turanSystemDensity_le_one k 1) ?_
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 - k : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((k : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (k : ℝ) - 1).div_atTop tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    field_simp [hn0]
    ring
  refine le_of_tendsto_of_tendsto hlim (tendsto_turanSystemNumber_div_choose k 1) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [turanSystemNumber_one_right hk hn, Nat.choose_one_right]

private lemma turanSystemDensity_five_four_le :
    turanSystemDensity 5 4 ≤ (4.911 : ℝ) / ((4 : ℝ) + 1) := by
  have hrec := pikhurko_recurrence_apply (r := 4) (by omega)
  have heu := exp_neg_2512_bounds.2
  rw [show (4 : ℕ) - 1 = 3 by rfl, show (Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide] at hrec
  simp only [mem_insert, mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
    sum_insert, sum_singleton] at hrec
  have hc4 : (4 : ℕ).choose 1 = 4 ∧ (4 : ℕ).choose 2 = 6 ∧ (4 : ℕ).choose 3 = 4 := by decide
  have hp1 := pikhurkoProbVal_le_div 1; norm_num at hp1
  have hp2 := pikhurkoProbVal_le_div 2; norm_num at hp2
  have hp3 := pikhurkoProbVal_le_div 3; norm_num at hp3
  have hb3 := one_sub_pikhurkoProbVal_pow (k := 2) (by omega)
  have hb2 := one_sub_pikhurkoProbVal_pow (k := 1) (by omega)
  have hb1 : (1 - pikhurkoProbVal 0) ^ 1 = 1 := by simp [pikhurkoProbVal_zero]
  rw [hc4.1, hc4.2.1, hc4.2.2, turanSystemDensity_one_right (by omega),
    turanSystemDensity_two_three, hb3, hb2, hb1] at hrec
  simp only [Nat.reduceSub, pow_one] at hrec; push_cast at hrec
  have ht3 : turanSystemDensity 4 3 ≤ 4 / 9 := turanSystemDensity_three_four_le
  have hbound :
      (1 - (285 / 1000 : ℝ) ^ 4 - (715 / 1000 : ℝ) ^ 4) * turanSystemDensity 5 4 ≤
        (1 - (285 / 1000 : ℝ) ^ 4 - (715 / 1000 : ℝ) ^ 4) * ((4.911 : ℝ) / ((4 : ℝ) + 1)) := by
    calc (1 - (285 / 1000 : ℝ) ^ 4 - (715 / 1000 : ℝ) ^ 4) * turanSystemDensity 5 4
        ≤ _ := hrec
      _ ≤ (715 / 1000 : ℝ) ^ 4 * (8111 / 100000) +
            (4 * (285 / 1000) * (715 / 1000) ^ 3 * ((157 : ℝ) / 250 + 1 * (8111 / 100000)) +
              (6 * (285 / 1000) ^ 2 * (715 / 1000) ^ 2 *
                  ((314 : ℝ) / 375 + 1 / 2 * (8111 / 100000)) +
                4 * (285 / 1000) ^ 3 * (715 / 1000) * ((157 : ℝ) / 125 + (4 / 9) * 1))) := by
            gcongr
      _ ≤ _ := by norm_num
  exact le_of_mul_le_mul_left hbound (by norm_num)

private lemma turanSystemDensity_six_five_le :
    turanSystemDensity 6 5 ≤ (4.911 : ℝ) / ((5 : ℝ) + 1) := by
  have hrec := pikhurko_recurrence_apply (r := 5) (by omega)
  have heu := exp_neg_2512_bounds.2
  rw [show (5 : ℕ) - 1 = 4 by rfl, show (Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide] at hrec
  simp only [mem_insert, mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
    sum_insert, sum_singleton] at hrec
  have hc5 : (5 : ℕ).choose 1 = 5 ∧ (5 : ℕ).choose 2 = 10 ∧
      (5 : ℕ).choose 3 = 10 ∧ (5 : ℕ).choose 4 = 5 := by decide
  have ht3 : turanSystemDensity 4 3 ≤ 4 / 9 := turanSystemDensity_three_four_le
  have ht4 := turanSystemDensity_five_four_le; norm_num at ht4
  have hp1 := pikhurkoProbVal_le_div 1; norm_num at hp1
  have hp2 := pikhurkoProbVal_le_div 2; norm_num at hp2
  have hp3 := pikhurkoProbVal_le_div 3; norm_num at hp3
  have hp4 := pikhurkoProbVal_le_div 4; norm_num at hp4
  have hb4 := one_sub_pikhurkoProbVal_pow (k := 3) (by omega)
  have hb3 := one_sub_pikhurkoProbVal_pow (k := 2) (by omega)
  have hb2 := one_sub_pikhurkoProbVal_pow (k := 1) (by omega)
  have hb1 : (1 - pikhurkoProbVal 0) ^ 1 = 1 := by simp [pikhurkoProbVal_zero]
  rw [hc5.1, hc5.2.1, hc5.2.2.1, hc5.2.2.2, turanSystemDensity_one_right (by omega),
    turanSystemDensity_two_three, hb4, hb3, hb2, hb1] at hrec
  simp only [Nat.reduceSub, pow_one] at hrec; push_cast at hrec
  have hbound :
      (1 - (285 / 1000 : ℝ) ^ 5 - (715 / 1000 : ℝ) ^ 5) * turanSystemDensity 6 5 ≤
        (1 - (285 / 1000 : ℝ) ^ 5 - (715 / 1000 : ℝ) ^ 5) * ((4.911 : ℝ) / ((5 : ℝ) + 1)) := by
    calc (1 - (285 / 1000 : ℝ) ^ 5 - (715 / 1000 : ℝ) ^ 5) * turanSystemDensity 6 5
        ≤ _ := hrec
      _ ≤ (715 / 1000 : ℝ) ^ 5 * (8111 / 100000) +
            (5 * (285 / 1000) * (715 / 1000) ^ 4 * ((314 : ℝ) / 625 + 1 * (8111 / 100000)) +
              (10 * (285 / 1000) ^ 2 * (715 / 1000) ^ 3 *
                  ((157 : ℝ) / 250 + 1 / 2 * (8111 / 100000)) +
                (10 * (285 / 1000) ^ 3 * (715 / 1000) ^ 2 *
                    ((314 : ℝ) / 375 + 4 / 9 * (8111 / 100000)) +
                  5 * (285 / 1000) ^ 4 * (715 / 1000) *
                    ((157 : ℝ) / 125 + (4911 : ℝ) / 5000 * 1)))) := by gcongr
      _ ≤ _ := by norm_num
  exact le_of_mul_le_mul_left hbound (by norm_num)

private lemma tail_binom_sum_le (r : ℕ) (hr : 2 ≤ r) :
    ∑ i ∈ Icc 1 (r - 1),
        ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) ≤
      1 - (715 / 1000 : ℝ) ^ (r + 1) := by
  have hbinom : ∑ i ∈ range (r + 2),
      ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) = 1 := by
    have hpow := add_pow (285 / 1000 : ℝ) (715 / 1000 : ℝ) (r + 1)
    rw [show (285 / 1000 : ℝ) + 715 / 1000 = 1 by norm_num, one_pow] at hpow
    exact (sum_congr rfl fun _ _ ↦ by ring).trans hpow.symm
  have hsplit_top : ∑ i ∈ range (r + 2),
        ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) =
      ∑ i ∈ range r,
          ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) +
        ((r + 1).choose r : ℝ) * (285 / 1000 : ℝ) ^ r * (715 / 1000 : ℝ) ^ 1 +
        (285 / 1000 : ℝ) ^ (r + 1) := by
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, Nat.choose_self, pow_zero,
      show r + 1 - r = 1 by omega]; ring
  have hrange_split : range r = insert 0 (Icc 1 (r - 1)) := by
    ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
  have hsplit_bot : ∑ i ∈ range r,
        ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) =
      (715 / 1000 : ℝ) ^ (r + 1) + ∑ i ∈ Icc 1 (r - 1),
        ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) := by
    rw [hrange_split, sum_insert (by simp [mem_Icc])]; simp
  have hnonneg : 0 ≤ ((r + 1).choose r : ℝ) * (285 / 1000 : ℝ) ^ r * (715 / 1000 : ℝ) ^ 1 +
      (285 / 1000 : ℝ) ^ (r + 1) := by positivity
  linarith

private lemma choose_succ_mul_eq {r i : ℕ} (hir : i ≤ r) :
    (i + 1) * (r + 1).choose (i + 1) = (r + 1) * r.choose i := by
  refine Nat.eq_of_mul_eq_mul_right (show 0 < i.factorial * (r - i).factorial by positivity) ?_
  calc (i + 1) * (r + 1).choose (i + 1) * (i.factorial * (r - i).factorial)
      = (r + 1).choose (i + 1) * ((i + 1) * i.factorial) * (r - i).factorial := by ring
    _ = (r + 1).choose (i + 1) * (i + 1).factorial * (r + 1 - (i + 1)).factorial := by
          rw [← Nat.factorial_succ, show r + 1 - (i + 1) = r - i by omega]
    _ = (r + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    _ = (r + 1) * (r.choose i * i.factorial * (r - i).factorial) := by
          rw [Nat.factorial_succ, Nat.choose_mul_factorial_mul_factorial hir]
    _ = (r + 1) * r.choose i * (i.factorial * (r - i).factorial) := by ring

private lemma pikhurko_p_sum_le {r : ℕ} (hr : 6 ≤ r) :
    ∑ i ∈ Icc 1 (r - 1),
        (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r - i) *
          pikhurkoProbVal (r - i) ≤
      (2512 / 1000 : ℝ) / (((r : ℝ) + 1) * (715 / 1000 : ℝ)) *
        ∑ i ∈ Icc 1 (r - 1),
          ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) := by
  calc ∑ i ∈ Icc 1 (r - 1), (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i *
          (715 / 1000 : ℝ) ^ (r - i) * pikhurkoProbVal (r - i)
      ≤ ∑ i ∈ Icc 1 (r - 1), (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i *
          (715 / 1000 : ℝ) ^ (r - i) * ((2512 / 1000 : ℝ) / ((r - i : ℕ) + 1)) :=
        sum_le_sum fun i hi ↦ by have hpi := pikhurkoProbVal_le_div (r - i); gcongr
    _ = ∑ i ∈ Icc 1 (r - 1), (2512 / 1000 : ℝ) / (((r : ℝ) + 1) * (715 / 1000 : ℝ)) *
          (((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i)) := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hir : i ≤ r := by have := (mem_Icc.mp hi).2; omega
        have hch : (r + 1) * r.choose i = (r + 1).choose i * (r - i + 1) := by
          have h := choose_succ_mul_eq (r := r) (i := r - i) (by omega)
          rw [show r - i + 1 = r + 1 - i by omega, Nat.choose_symm (by omega : i ≤ r + 1),
            Nat.choose_symm (by omega : i ≤ r)] at h
          rw [show r - i + 1 = r + 1 - i by omega, h.symm]; ring
        have hch' : (r.choose i : ℝ) * ((r : ℝ) + 1) =
            ((r + 1).choose i : ℝ) * (((r - i : ℕ) : ℝ) + 1) := by
          have hcast : (((r + 1 : ℕ) : ℝ) * (r.choose i : ℝ)) =
              (((r + 1).choose i : ℝ) * ((r - i + 1 : ℕ) : ℝ)) := by exact_mod_cast hch
          push_cast at hcast; linarith
        have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
        have hri0 : ((r - i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ']
        field_simp [hr0, hri0]; rw [hch']; ring
    _ = _ := by rw [← mul_sum]

private lemma pikhurko_t_sum_le {r : ℕ} (hr : 6 ≤ r)
    (ih : ∀ i : ℕ, 1 ≤ i → i < r → turanSystemDensity (i + 1) i ≤ (4.911 : ℝ) / ((i : ℝ) + 1)) :
    (715 / 1000 : ℝ) ^ r * Real.exp (-(2512 / 1000 : ℝ)) +
        ∑ i ∈ Icc 1 (r - 2),
          (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r - i) *
            (turanSystemDensity (i + 1) i * (1 - pikhurkoProbVal (r - i - 1)) ^ (r - i)) ≤
      (4911 / 1000 : ℝ) * (8111 / 100000 : ℝ) / (((r : ℝ) + 1) * (285 / 1000 : ℝ)) *
        (∑ i ∈ Icc 1 (r - 1),
          ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i)) -
        ((4911 / 1000 : ℝ) - 1) * (811 / 10000 : ℝ) * (715 / 1000 : ℝ) ^ r := by
  let c : ℝ := 4911 / 1000; let e_u : ℝ := 8111 / 100000; let e_l : ℝ := 811 / 10000
  have h0_bound : (715 / 1000 : ℝ) ^ r * Real.exp (-(2512 / 1000 : ℝ)) ≤
      c * (715 / 1000 : ℝ) ^ r * e_u - (c - 1) * e_l * (715 / 1000 : ℝ) ^ r := by
    have hpos1 : 0 ≤ c * (715 / 1000 : ℝ) ^ r := by positivity
    have hpos2 : 0 ≤ (c - 1) * (715 / 1000 : ℝ) ^ r := by norm_num [c]
    nlinarith [mul_le_mul_of_nonneg_left exp_neg_2512_bounds.2 hpos1,
      mul_le_mul_of_nonneg_left exp_neg_2512_bounds.1 hpos2]
  have hsum_bound :
      ∑ i ∈ Icc 1 (r - 2), (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r - i) *
          (turanSystemDensity (i + 1) i * (1 - pikhurkoProbVal (r - i - 1)) ^ (r - i)) ≤
        ∑ i ∈ Icc 1 (r - 2), (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i *
          (715 / 1000 : ℝ) ^ (r - i) * (c / ((i : ℝ) + 1) * e_u) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1; have hi2 : i ≤ r - 2 := (mem_Icc.mp hi).2
    have hih := ih i hi1 (by omega); rw [show (4.911 : ℝ) = c by norm_num [c]] at hih
    have hpow_exp : (1 - pikhurkoProbVal (r - i - 1)) ^ (r - i) =
        Real.exp (-(2512 / 1000 : ℝ)) := by
      rw [show r - i = (r - i - 1) + 1 by omega]
      exact one_sub_pikhurkoProbVal_pow (k := r - i - 1) (by omega)
    have heu := exp_neg_2512_bounds.2; rw [hpow_exp]; gcongr
  have hcombine_range :
      c * (715 / 1000 : ℝ) ^ r * e_u + ∑ i ∈ Icc 1 (r - 2),
          (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r - i) *
            (c / ((i : ℝ) + 1) * e_u) =
        c * e_u / (((r : ℝ) + 1) * (285 / 1000 : ℝ)) * ∑ i ∈ Icc 1 (r - 1),
          ((r + 1).choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i) := by
    have hrng_eq : range (r - 1) = insert 0 (Icc 1 (r - 2)) := by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
    have h0term : (r.choose 0 : ℝ) * (285 / 1000 : ℝ) ^ 0 * (715 / 1000 : ℝ) ^ (r - 0) *
        (c / (((0 : ℕ) : ℝ) + 1) * e_u) = c * (715 / 1000 : ℝ) ^ r * e_u := by simp; ring
    have hsum_rng : ∑ i ∈ range (r - 1), (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i *
          (715 / 1000 : ℝ) ^ (r - i) * (c / ((i : ℝ) + 1) * e_u) =
        c * (715 / 1000 : ℝ) ^ r * e_u + ∑ i ∈ Icc 1 (r - 2),
          (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i * (715 / 1000 : ℝ) ^ (r - i) *
            (c / ((i : ℝ) + 1) * e_u) := by rw [hrng_eq, sum_insert (by simp [mem_Icc]), h0term]
    rw [← hsum_rng]
    calc ∑ i ∈ range (r - 1), (r.choose i : ℝ) * (285 / 1000 : ℝ) ^ i *
            (715 / 1000 : ℝ) ^ (r - i) * (c / ((i : ℝ) + 1) * e_u)
        = ∑ k ∈ Icc 1 (r - 1), c * e_u / (((r : ℝ) + 1) * (285 / 1000 : ℝ)) *
            (((r + 1).choose k : ℝ) * (285 / 1000 : ℝ) ^ k * (715 / 1000 : ℝ) ^ (r + 1 - k)) := by
          refine sum_bij (fun i _ ↦ i + 1)
            (fun i hi ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
            (fun i₁ _ i₂ _ hEq ↦ by omega)
            (fun k hk ↦ ⟨k - 1, mem_range.mpr (by have := mem_Icc.mp hk; omega), by
              have := (mem_Icc.mp hk).1; omega⟩)
            (fun i hi ↦ ?_)
          have hch' : ((i : ℝ) + 1) * ((r + 1).choose (i + 1) : ℝ) =
              ((r : ℝ) + 1) * (r.choose i : ℝ) := by
            exact_mod_cast choose_succ_mul_eq (r := r) (i := i) (by have := mem_range.mp hi; omega)
          have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
          have hi0 : (i : ℝ) + 1 ≠ 0 := by positivity
          rw [show r + 1 - (i + 1) = r - i by omega, pow_succ]; field_simp [hr0, hi0]
          rw [show (r.choose i : ℝ) * c * e_u * ((r : ℝ) + 1) =
              ((r : ℝ) + 1) * (r.choose i : ℝ) * (c * e_u) by ring, ← hch']
          ring
      _ = _ := by rw [← mul_sum]
  linarith

private lemma pikhurko_step_linear_bound {r : ℕ} (hr : 6 ≤ r) :
    let α : ℝ := 285 / 1000; let β : ℝ := 2512 / 1000; let c : ℝ := 4911 / 1000
    let e_u : ℝ := 8111 / 100000; let e_l : ℝ := 811 / 10000
    let L : ℝ := β / (715 / 1000 : ℝ) + c * e_u / α
    L * (1 - (715 / 1000 : ℝ) * (715 / 1000 : ℝ) ^ r) -
        ((r : ℝ) + 1) * (c - 1) * e_l * (715 / 1000 : ℝ) ^ r +
        ((r : ℝ) + 1) * ((715 / 1000 : ℝ) / α) * c * α ^ r ≤
      c * (1 - α ^ r - (715 / 1000 : ℝ) ^ r) := by
  intro α β c e_u e_l L
  have hr6 : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hcL : 0 ≤ c - L := by norm_num [c, L, α, β, e_u]
  have hc1 : 1 / 10 * ((r : ℝ) + 1) ≤
      ((r : ℝ) + 1) * (c - 1) * e_l + L * (715 / 1000 : ℝ) - c := by
    norm_num [c, e_l, L, α, β, e_u]; linarith
  have hc2 : c + ((r : ℝ) + 1) * ((715 / 1000 : ℝ) / α) * c ≤ 14 * ((r : ℝ) + 1) := by
    norm_num [c, α]; linarith
  have hα_pos : 0 < α ^ r := by norm_num [α]
  have hpow_ratio : 140 * α ^ r ≤ (715 / 1000 : ℝ) ^ r := by
    have h1 : (140 : ℝ) ≤ (5 / 2 : ℝ) ^ 6 := by norm_num
    have h2 : (5 / 2 : ℝ) ^ 6 ≤ (5 / 2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    have h3 : (5 / 2 : ℝ) ^ r ≤ ((715 / 1000 : ℝ) / α) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by norm_num [α]) r
    exact (le_div_iff₀ hα_pos).mp (h1.trans (h2.trans (h3.trans_eq (div_pow _ _ r))))
  have hr1_nonneg : 0 ≤ (r : ℝ) + 1 := by positivity
  have hprod1 : 1 / 10 * ((r : ℝ) + 1) * (140 * α ^ r) ≤
      (((r : ℝ) + 1) * (c - 1) * e_l + L * (715 / 1000 : ℝ) - c) * (715 / 1000 : ℝ) ^ r :=
    mul_le_mul hc1 hpow_ratio (by positivity) (by linarith)
  have hprod2 : (c + ((r : ℝ) + 1) * ((715 / 1000 : ℝ) / α) * c) * α ^ r ≤
      14 * ((r : ℝ) + 1) * α ^ r := mul_le_mul_of_nonneg_right hc2 hα_pos.le
  linarith

private lemma turanSystemDensity_succ_le_4911_step {r : ℕ} (hr : 6 ≤ r)
    (ih : ∀ i : ℕ, 1 ≤ i → i < r → turanSystemDensity (i + 1) i ≤ (4.911 : ℝ) / ((i : ℝ) + 1)) :
    turanSystemDensity (r + 1) r ≤ (4.911 : ℝ) / ((r : ℝ) + 1) := by
  let α : ℝ := 285 / 1000; let β : ℝ := 2512 / 1000; let c : ℝ := 4911 / 1000
  let e_u : ℝ := 8111 / 100000; let e_l : ℝ := 811 / 10000
  let S_tail : ℝ := ∑ i ∈ Icc 1 (r - 1),
    ((r + 1).choose i : ℝ) * α ^ i * (715 / 1000 : ℝ) ^ (r + 1 - i)
  have hrec := pikhurko_recurrence_apply (r := r) (by omega)
  have hp_sum := pikhurko_p_sum_le hr
  have ht_rest_le := pikhurko_t_sum_le hr ih
  have hIcc_split : Icc 1 (r - 1) = insert (r - 1) (Icc 1 (r - 2)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hnot_mem : r - 1 ∉ Icc 1 (r - 2) := by simp [mem_Icc]; omega
  have ht_last :
      (r.choose (r - 1) : ℝ) * α ^ (r - 1) * (715 / 1000 : ℝ) ^ (r - (r - 1)) *
          (turanSystemDensity (r - 1 + 1) (r - 1) *
            (1 - pikhurkoProbVal (r - (r - 1) - 1)) ^ (r - (r - 1))) ≤
        c * α ^ (r - 1) * (715 / 1000 : ℝ) := by
    have hch : r.choose (r - 1) = r := by rw [Nat.choose_symm (by omega), Nat.choose_one_right]
    have h1 : r - 1 + 1 = r := by omega
    rw [hch, h1, show r - (r - 1) = 1 by omega, Nat.sub_self, pikhurkoProbVal_zero]
    have hih := ih (r - 1) (by omega) (by omega)
    rw [h1, show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by rw [Nat.cast_sub (by omega)]; ring,
      show (4.911 : ℝ) = c by norm_num [c]] at hih
    have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
    calc (r : ℝ) * α ^ (r - 1) * (715 / 1000 : ℝ) ^ 1 *
          (turanSystemDensity r (r - 1) * (1 - 0) ^ 1)
        = (r : ℝ) * turanSystemDensity r (r - 1) * α ^ (r - 1) * (715 / 1000 : ℝ) := by ring
      _ ≤ (r : ℝ) * (c / (r : ℝ)) * α ^ (r - 1) * (715 / 1000 : ℝ) := by gcongr
      _ = c * α ^ (r - 1) * (715 / 1000 : ℝ) := by field_simp [hr0.ne']
  have hsum_split :
      ∑ i ∈ Icc 1 (r - 1), (r.choose i : ℝ) * α ^ i * (715 / 1000 : ℝ) ^ (r - i) *
          (pikhurkoProbVal (r - i) +
            turanSystemDensity (i + 1) i * (1 - pikhurkoProbVal (r - i - 1)) ^ (r - i)) =
        ∑ i ∈ Icc 1 (r - 1),
            (r.choose i : ℝ) * α ^ i * (715 / 1000 : ℝ) ^ (r - i) * pikhurkoProbVal (r - i) +
          ((r.choose (r - 1) : ℝ) * α ^ (r - 1) * (715 / 1000 : ℝ) ^ (r - (r - 1)) *
              (turanSystemDensity (r - 1 + 1) (r - 1) *
                (1 - pikhurkoProbVal (r - (r - 1) - 1)) ^ (r - (r - 1))) +
            ∑ i ∈ Icc 1 (r - 2), (r.choose i : ℝ) * α ^ i * (715 / 1000 : ℝ) ^ (r - i) *
              (turanSystemDensity (i + 1) i * (1 - pikhurkoProbVal (r - i - 1)) ^ (r - i))) := by
    simp_rw [mul_add, sum_add_distrib]; congr 1
    rw [hIcc_split, sum_insert hnot_mem]
  rw [hsum_split] at hrec
  let L : ℝ := β / (715 / 1000 : ℝ) + c * e_u / α
  have hL_pos : 0 < L := by norm_num [L, α, β, c, e_u]
  have hS_le : S_tail ≤ 1 - (715 / 1000 : ℝ) ^ (r + 1) := tail_binom_sum_le r (by omega)
  have hmul_S : ((r : ℝ) + 1) * (β / (((r : ℝ) + 1) * (715 / 1000 : ℝ)) * S_tail +
      c * e_u / (((r : ℝ) + 1) * α) * S_tail) = L * S_tail := by
    have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr0]; ring
  have hrec_flat : (1 - α ^ r - (715 / 1000 : ℝ) ^ r) * turanSystemDensity (r + 1) r ≤
      (β / (((r : ℝ) + 1) * (715 / 1000 : ℝ)) * S_tail +
        c * e_u / (((r : ℝ) + 1) * α) * S_tail) -
        (c - 1) * e_l * (715 / 1000 : ℝ) ^ r + c * α ^ (r - 1) * (715 / 1000 : ℝ) := by
    dsimp only [α, β, c, e_u, e_l, S_tail] at hrec ht_last ⊢; linarith
  have hcomb : ((r : ℝ) + 1) * (1 - α ^ r - (715 / 1000 : ℝ) ^ r) *
      turanSystemDensity (r + 1) r ≤
        L * (1 - (715 / 1000 : ℝ) * (715 / 1000 : ℝ) ^ r) -
          ((r : ℝ) + 1) * (c - 1) * e_l * (715 / 1000 : ℝ) ^ r +
          ((r : ℝ) + 1) * ((715 / 1000 : ℝ) / α) * c * α ^ r := by
    have hmul_rec := mul_le_mul_of_nonneg_left hrec_flat (show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity)
    have hLS : L * S_tail ≤ L * (1 - (715 / 1000 : ℝ) * (715 / 1000 : ℝ) ^ r) := by
      rw [pow_succ'] at hS_le; exact mul_le_mul_of_nonneg_left hS_le hL_pos.le
    have hα_pow : α ^ (r - 1) * (715 / 1000 : ℝ) = ((715 / 1000 : ℝ) / α) * α ^ r := by
      have hα0 : α ≠ 0 := by norm_num [α]
      rw [show α ^ r = α ^ (r - 1) * α by rw [← pow_succ, show r - 1 + 1 = r by omega]]
      field_simp [hα0]
    have hexpand : ((r : ℝ) + 1) * ((β / (((r : ℝ) + 1) * (715 / 1000 : ℝ)) * S_tail +
          c * e_u / (((r : ℝ) + 1) * α) * S_tail) -
          (c - 1) * e_l * (715 / 1000 : ℝ) ^ r + c * α ^ (r - 1) * (715 / 1000 : ℝ)) =
        L * S_tail - ((r : ℝ) + 1) * (c - 1) * e_l * (715 / 1000 : ℝ) ^ r +
          ((r : ℝ) + 1) * ((715 / 1000 : ℝ) / α) * c * α ^ r := by
      rw [mul_add, mul_sub, ← hmul_S,
        show ((r : ℝ) + 1) * (c * α ^ (r - 1) * (715 / 1000 : ℝ)) =
          ((r : ℝ) + 1) * c * (α ^ (r - 1) * (715 / 1000 : ℝ)) by ring, hα_pow]; ring
    linarith
  have hden_pos : 0 < ((r : ℝ) + 1) * (1 - α ^ r - (715 / 1000 : ℝ) ^ r) := by
    have hα_lt : α ^ r < α := pow_lt_self_of_lt_one₀ (by norm_num [α]) (by norm_num [α]) (by omega)
    have hβ_lt : (715 / 1000 : ℝ) ^ r < 715 / 1000 :=
      pow_lt_self_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hsub : 0 < 1 - α ^ r - (715 / 1000 : ℝ) ^ r := by norm_num [α] at *; linarith
    positivity
  have hfinal := hcomb.trans (pikhurko_step_linear_bound hr)
  rw [show c * (1 - α ^ r - (715 / 1000 : ℝ) ^ r) =
      ((r : ℝ) + 1) * (1 - α ^ r - (715 / 1000 : ℝ) ^ r) * (c / ((r : ℝ) + 1)) by
    have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr0]] at hfinal
  simpa only [c, show (4.911 : ℝ) = 4911 / 1000 by norm_num] using
    le_of_mul_le_mul_left hfinal hden_pos

/-- **Pikhurko's explicit upper bound**: for every `r ≥ 1`,
`turanSystemDensity (r + 1) r ≤ 4.911 / (r + 1)`. -/
theorem turanSystemDensity_succ_le_4911 {r : ℕ} (hr : 1 ≤ r) :
    turanSystemDensity (r + 1) r ≤ (4.911 : ℝ) / ((r : ℝ) + 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases lt_or_ge r 6 with hr6 | hr6
    · rcases r with _ | _ | _ | _ | _ | _ | _
      · omega
      · rw [turanSystemDensity_one_right (by omega)]; norm_num
      · rw [turanSystemDensity_two_three]; norm_num
      · exact turanSystemDensity_three_four_le.trans (by norm_num)
      · exact turanSystemDensity_five_four_le
      · exact turanSystemDensity_six_five_le
      · omega
    · exact turanSystemDensity_succ_le_4911_step hr6 fun i hi1 hir ↦ ih i hir hi1

/-- **Pikhurko's headline upper bound**: for every `r ≥ 1`,
`turanSystemDensity (r + 1) r ≤ 6.239 / (r + 1)`. -/
theorem turanSystemDensity_succ_le_6239 {r : ℕ} (hr : 1 ≤ r) :
    turanSystemDensity (r + 1) r ≤ (6.239 : ℝ) / ((r : ℝ) + 1) :=
  (turanSystemDensity_succ_le_4911 hr).trans (by gcongr; norm_num)

/-- **Asymptotic Pikhurko upper bound**: eventually as `r → ∞`,
`turanSystemDensity (r + 1) r ≤ 4.911 / (r + 1)`. -/
theorem eventually_turanSystemDensity_succ_le_4911 :
    ∀ᶠ r : ℕ in atTop, turanSystemDensity (r + 1) r ≤ (4.911 : ℝ) / ((r : ℝ) + 1) :=
  eventually_atTop.mpr ⟨1, fun _ hr ↦ turanSystemDensity_succ_le_4911 hr⟩

end PikhurkoBounds

end TauCeti.UniformHypergraph
