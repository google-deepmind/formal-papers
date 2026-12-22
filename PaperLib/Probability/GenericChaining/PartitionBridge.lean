/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.BernsteinChaining
public import PaperLib.Probability.GenericChaining.GammaAlpha
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Partition-to-Subset Comparison, $\gamma_\alpha$ Subadditivity, and Dirksen's Mixed-Tail Chaining

This module bridges the admissible-partition formulation (`ennrealGammaAlpha`, `gammaAlpha`) and
admissible-subset formulation (`ennrealGamma`, `gammaFunctional`) of Talagrand's generic chaining
functionals, establishes subadditivity of $\gamma_\alpha$ under addition of distance functions,
derives finite-cardinality logarithmic bounds for $\gamma_1$ and $\gamma_2$, and deduces
Dirksen's mixed-tail generic chaining integrability and expectation inequalities from Talagrand's
two-distance Bernstein chaining theorem.

## Main declarations

- **Partition-to-subset comparison**:
  `ProbabilityTheory.ennrealGamma_le_mul_ennrealGammaAlpha`,
  `ProbabilityTheory.gammaFunctional_le_mul_gammaAlpha_of_ne_top`,
  `ProbabilityTheory.gammaFunctional_le_mul_gammaAlpha`.
- **Subadditivity of $\gamma_\alpha$**:
  `ProbabilityTheory.ennrealGammaAlpha_add_le`,
  `ProbabilityTheory.gammaAlpha_add_le_of_ne_top`,
  `ProbabilityTheory.gammaAlpha_add_le`.
- **Finite discrete and diameter bounds**:
  `ProbabilityTheory.gammaAlpha_one_le_mul_log_card`,
  `ProbabilityTheory.gammaAlpha_discrete_one_le`,
  `ProbabilityTheory.gammaAlpha_discrete_two_le`,
  `ProbabilityTheory.gammaAlpha_le_mul_sqrt_log_card`.
- **Dirksen mixed-tail generic chaining**:
  `ProbabilityTheory.dirksen_mixed_tail_chaining_integrable`,
  `ProbabilityTheory.dirksen_mixed_tail_chaining`.
- **Finite calculations and sharpness examples**:
  `ProbabilityTheory.ennrealGammaAlpha_univ_fin4_discrete`,
  `ProbabilityTheory.gammaAlpha_univ_fin4_discrete`,
  `ProbabilityTheory.gammaFunctional_univ_fin4_discrete`,
  `ProbabilityTheory.gammaAlpha_not_subadditive_fin5`,
  `ProbabilityTheory.not_integrable_mixed_tail_of_infinite_measure`.

## References

* Dean Kraizberg, *Dynamic Averaging on Regular Graphs*, arXiv:2607.00966 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Partition-to-Subset Comparison -/

section PartitionToSubset

private lemma sum_range_admissibleCard_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), admissibleCard j ≤ 2 ^ (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, admissibleCard_zero]
    decide
  | succ k ih =>
    rw [Finset.sum_range_succ, admissibleCard_succ]
    have hsq : 2 ^ (2 ^ (k + 1)) + 2 ^ (2 ^ (k + 1)) ≤ 2 ^ (2 ^ (k + 2)) := by
      rw [← two_mul, ← pow_succ']
      refine Nat.pow_le_pow_right (by decide) ?_
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_two]
      omega
    exact (Nat.add_le_add ih le_rfl).trans hsq

/-- **Partition-to-subset comparison** (`ENNReal` form): for `0 < p`, the admissible-subset
functional `ennrealGamma p T d` is bounded by `(1 + 2^(1/p)) * ennrealGammaAlpha d p T`. -/
theorem ennrealGamma_le_mul_ennrealGammaAlpha {α : Type*} {p : ℝ} {T : Set α}
    {d : α → α → ℝ} (hp : 0 < p) :
    ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y)) ≤
      ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p)) * ennrealGammaAlpha d p T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
    Real.one_lt_rpow one_lt_two (one_div_pos.mpr hp)
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := zero_lt_one.trans h2p_gt1
  have hC_ne_zero : ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [ennrealGamma_of_nonempty ⟨x₀, hx₀⟩]
  conv_rhs =>
    rw [ennrealGammaAlpha_def, ENNReal.mul_iInf fun ht ↦ (ENNReal.ofReal_ne_top ht).elim]
  refine le_iInf fun A ↦ ?_
  by_cases hA : IsAdmissiblePartitionSeq T A
  · simp only [hA, iInf_pos]
    let rep : Set α → α := fun U ↦ if hU : U.Nonempty then hU.some else x₀
    have hrep_mem : ∀ U : Set α, U.Nonempty → rep U ∈ U := fun U hU ↦ by
      simp only [rep, hU, ↓reduceDIte]
      exact hU.some_mem
    let B : ℕ → Finset (Set α) := fun h ↦ (A h).filter Set.Nonempty
    let F : ℕ → Finset α := fun h ↦ (B h).image rep
    have hF_sub : ∀ h, (F h : Set α) ⊆ T := fun h s hs ↦ by
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨hUA, hUne⟩ := Finset.mem_filter.mp hU
      exact hA.subset_self h U hUA (hrep_mem U hUne)
    have hF_card : ∀ h, (F h).card ≤ admissibleCard h := fun h ↦
      (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (hA.card_le h)
    have hA0_eq : A 0 = {T} := by
      have hT_mem : T ∈ A 0 := by
        simpa [hA.cellOf_zero hx₀] using hA.cellOf_mem 0 hx₀
      obtain ⟨U₀, hU₀⟩ := Finset.card_eq_one.mp
        (le_antisymm (hA.card_le 0) (Finset.card_pos.mpr ⟨T, hT_mem⟩))
      rw [hU₀, Finset.mem_singleton] at hT_mem
      rw [hU₀, hT_mem]
    have hB0 : B 0 = {T} := by
      ext U
      simp only [B, hA0_eq, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ ⟨x₀, hx₀⟩⟩⟩
    have hF0_card : (F 0).card = 1 := by
      simp [F, hB0]
    let S : ℕ → Finset α
      | 0 => F 0
      | k + 1 => (Finset.range (k + 1)).biUnion F
    have hS0_eq : S 0 = F 0 := rfl
    have hS_succ_eq : ∀ k, S (k + 1) = (Finset.range (k + 1)).biUnion F := fun _ ↦ rfl
    have hF_sub_S : ∀ k, F k ⊆ S (k + 1) := fun k ↦ by
      rw [hS_succ_eq]
      exact Finset.subset_biUnion_of_mem F (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hS : IsAdmissibleSeq T S := by
      rw [isAdmissibleSeq_def]
      refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
      · cases n with
        | zero => exact hF_sub 0
        | succ k =>
          rw [hS_succ_eq, Finset.coe_biUnion]
          exact Set.iUnion₂_subset fun j _ ↦ hF_sub j
      · cases n with
        | zero =>
          rw [hS0_eq]
          exact hF_sub_S 0
        | succ k =>
          rw [hS_succ_eq, hS_succ_eq]
          exact Finset.biUnion_subset_biUnion_of_subset_left F
            (Finset.range_mono (Nat.le_succ (k + 1)))
      · rw [hS0_eq, hF0_card]
      · cases n with
        | zero =>
          rw [hS0_eq, hF0_card]
          exact Nat.one_le_two_pow
        | succ k =>
          rw [hS_succ_eq]
          calc ((Finset.range (k + 1)).biUnion F).card
              ≤ ∑ j ∈ Finset.range (k + 1), (F j).card := Finset.card_biUnion_le
            _ ≤ ∑ j ∈ Finset.range (k + 1), admissibleCard j :=
                Finset.sum_le_sum fun j _ ↦ hF_card j
            _ ≤ 2 ^ (2 ^ (k + 1)) := sum_range_admissibleCard_le k
    refine (iInf₂_le S hS).trans (iSup₂_le fun t ht ↦ ?_)
    have hcell_dist : ∀ k : ℕ, (⨅ s ∈ S (k + 1), ENNReal.ofReal (d t s)) ≤
        quasiEDiam d (cellOf A k t) := fun k ↦ by
      set U := cellOf A k t
      have hUA : U ∈ A k := hA.cellOf_mem k ht
      have hUne : U.Nonempty := ⟨t, hA.mem_cellOf_self k ht⟩
      have hUF : rep U ∈ F k := Finset.mem_image_of_mem rep (Finset.mem_filter.mpr ⟨hUA, hUne⟩)
      exact (iInf₂_le (rep U) (hF_sub_S k hUF)).trans
        (ofReal_le_quasiEDiam (hA.mem_cellOf_self k ht) (hrep_mem U hUne))
    have hterm0 : ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℝ) / p)) *
        (⨅ s ∈ S 0, ENNReal.ofReal (d t s)) ≤ ennrealCellCostAlpha d p A t := by
      have hrepT : rep T ∈ S 0 := by simp [hS0_eq, F, hB0]
      have h0 : (⨅ s ∈ S 0, ENNReal.ofReal (d t s)) ≤ quasiEDiam d (cellOf A 0 t) := by
        rw [hA.cellOf_zero ht]
        exact (iInf₂_le (rep T) hrepT).trans (ofReal_le_quasiEDiam ht (hrep_mem T ⟨x₀, hx₀⟩))
      refine le_trans ?_ (le_tsum (fun h : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / p)) * quasiEDiam d (cellOf A h t)) 0)
      simpa using h0
    have htail : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p)) *
          (⨅ s ∈ S (k + 1), ENNReal.ofReal (d t s))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) * ennrealCellCostAlpha d p A t := by
      rw [ennrealCellCostAlpha_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      have hpow : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p) =
          (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ ((k : ℝ) / p) := by
        rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two, mul_comm]
      rw [hpow, ENNReal.ofReal_mul h2p_pos.le, mul_assoc]
      gcongr
      exact hcell_dist k
    have hcost_le : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
          (⨅ s ∈ S n, ENNReal.ofReal (d t s)) ≤
        ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p)) * ennrealCellCostAlpha d p A t := by
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp only [Nat.cast_zero]
      calc ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℝ) / p)) * (⨅ s ∈ S 0, ENNReal.ofReal (d t s)) +
            ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / p)) *
              (⨅ s ∈ S (k + 1), ENNReal.ofReal (d t s))
          ≤ ennrealCellCostAlpha d p A t +
              ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) * ennrealCellCostAlpha d p A t :=
            add_le_add hterm0 htail
        _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ (1 / p))) * ennrealCellCostAlpha d p A t := by
            rw [add_mul, one_mul]
        _ = ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p)) * ennrealCellCostAlpha d p A t := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h2p_pos.le]
    refine hcost_le.trans ?_
    gcongr
    exact le_iSup₂_of_le t ht le_rfl
  · simp only [hA, iInf_false, ENNReal.mul_top hC_ne_zero]
    exact le_top

/-- **Partition-to-subset comparison** (real-valued form on finite sets): for `0 < p`,
`T.Finite`, and `∀ x ∈ T, d x x ≤ 0`,
`gammaFunctional p T d ≤ (1 + 2^(1/p)) * gammaAlpha d p T`. -/
theorem gammaFunctional_le_mul_gammaAlpha {α : Type*} {p : ℝ} {T : Set α} {d : α → α → ℝ}
    (hp : 0 < p) (hT : T.Finite) (hdiag : ∀ x ∈ T, d x x ≤ 0) :
    gammaFunctional p T d ≤ (1 + (2 : ℝ) ^ (1 / p)) * gammaAlpha d p T := by
  rw [gammaFunctional_def, gammaAlpha_def]
  have hfin : ennrealGammaAlpha d p T ≠ ⊤ := (ennrealGammaAlpha_lt_top_of_finite hT hdiag).ne
  have hmul_ne_top : ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p)) * ennrealGammaAlpha d p T ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  calc (ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y))).toReal
      ≤ (ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p)) * ennrealGammaAlpha d p T).toReal :=
        ENNReal.toReal_mono hmul_ne_top (ennrealGamma_le_mul_ennrealGammaAlpha hp)
    _ = (1 + (2 : ℝ) ^ (1 / p)) * (ennrealGammaAlpha d p T).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end PartitionToSubset

/-! ### 2. Subadditivity of $\gamma_\alpha$ -/

section Subadditivity

private lemma quasiEDiam_add_le {X : Type*} (d₁ d₂ : X → X → ℝ) (W : Set X) :
    quasiEDiam (fun x y ↦ d₁ x y + d₂ x y) W ≤ quasiEDiam d₁ W + quasiEDiam d₂ W := by
  refine quasiEDiam_le_iff.mpr fun x hx y hy ↦ ?_
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (ofReal_le_quasiEDiam hx hy) (ofReal_le_quasiEDiam hx hy))

private noncomputable def refineProdSeq {X : Type*} (T : Set X)
    (A₁ A₂ : ℕ → Finset (Set X)) : ℕ → Finset (Set X)
  | 0 => {T}
  | h + 1 => by classical exact (A₁ h).biUnion fun U ↦ (A₂ h).image fun V ↦ U ∩ V

private lemma refineProdSeq_zero {X : Type*} (T : Set X) (A₁ A₂ : ℕ → Finset (Set X)) :
    refineProdSeq T A₁ A₂ 0 = {T} := rfl

private lemma refineProdSeq_succ {X : Type*} (T : Set X) (A₁ A₂ : ℕ → Finset (Set X))
    (h : ℕ) :
    refineProdSeq T A₁ A₂ (h + 1) =
      let _ := Classical.decEq (Set X)
      (A₁ h).biUnion fun U ↦ (A₂ h).image fun V ↦ U ∩ V := rfl

private lemma mem_refineProdSeq_succ {X : Type*} {T : Set X} {A₁ A₂ : ℕ → Finset (Set X)}
    {h : ℕ} {S : Set X} :
    S ∈ refineProdSeq T A₁ A₂ (h + 1) ↔ ∃ U ∈ A₁ h, ∃ V ∈ A₂ h, U ∩ V = S := by
  classical
  simp only [refineProdSeq_succ, Finset.mem_biUnion, Finset.mem_image]

private lemma isAdmissiblePartitionSeq_refineProd {X : Type*} {T : Set X}
    {A₁ A₂ : ℕ → Finset (Set X)} (hA₁ : IsAdmissiblePartitionSeq T A₁)
    (hA₂ : IsAdmissiblePartitionSeq T A₂) :
    IsAdmissiblePartitionSeq T (refineProdSeq T A₁ A₂) := by
  classical
  refine ⟨fun h ↦ ?_, fun h S hS ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h S hS ↦ ?_⟩
  · cases h with
    | zero => simp [refineProdSeq_zero]
    | succ k =>
      have hcard_eq : (refineProdSeq T A₁ A₂ (k + 1)).card ≤
          ∑ _U ∈ A₁ k, (A₂ k).card := by
        rw [refineProdSeq_succ]
        refine Finset.card_biUnion_le.trans ?_
        exact Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      calc (refineProdSeq T A₁ A₂ (k + 1)).card
          ≤ ∑ _U ∈ A₁ k, (A₂ k).card := hcard_eq
        _ = (A₁ k).card * (A₂ k).card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ admissibleCard k * admissibleCard k := Nat.mul_le_mul (hA₁.card_le k) (hA₂.card_le k)
        _ ≤ admissibleCard (k + 1) := admissibleCard_mul_le k
  · cases h with
    | zero =>
      rw [refineProdSeq_zero, Finset.mem_singleton] at hS
      rw [hS]
    | succ k =>
      obtain ⟨U, hU, _, _, rfl⟩ := mem_refineProdSeq_succ.mp hS
      exact Set.inter_subset_left.trans (hA₁.subset_self k U hU)
  · cases h with
    | zero => simp [refineProdSeq_zero]
    | succ k =>
      ext x
      simp only [mem_iUnion, exists_prop, mem_refineProdSeq_succ]
      refine ⟨fun ⟨S, ⟨U, hU, _, _, hUV⟩, hx⟩ ↦
        hA₁.subset_self k U hU (hUV ▸ hx).1, fun hx ↦ ?_⟩
      exact ⟨cellOf A₁ k x ∩ cellOf A₂ k x,
        ⟨cellOf A₁ k x, hA₁.cellOf_mem k hx, cellOf A₂ k x, hA₂.cellOf_mem k hx, rfl⟩,
        hA₁.mem_cellOf_self k hx, hA₂.mem_cellOf_self k hx⟩
  · cases h with
    | zero => simp [refineProdSeq_zero]
    | succ k =>
      intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨U₁, hU₁, V₁, hV₁, rfl⟩ := mem_refineProdSeq_succ.mp (Finset.mem_coe.mp hS₁)
      obtain ⟨U₂, hU₂, V₂, hV₂, rfl⟩ := mem_refineProdSeq_succ.mp (Finset.mem_coe.mp hS₂)
      by_cases hU : U₁ = U₂
      · have hVne : V₁ ≠ V₂ := fun hV ↦ hne (by rw [hU, hV])
        exact (hA₂.pairwiseDisjoint k hV₁ hV₂ hVne).mono inter_subset_right inter_subset_right
      · exact (hA₁.pairwiseDisjoint k hU₁ hU₂ hU).mono inter_subset_left inter_subset_left
  · cases h with
    | zero =>
      obtain ⟨U, hU, _, _, rfl⟩ := mem_refineProdSeq_succ.mp hS
      exact ⟨T, by simp [refineProdSeq_zero], inter_subset_left.trans (hA₁.subset_self 0 U hU)⟩
    | succ k =>
      obtain ⟨U, hU, V, hV, rfl⟩ := mem_refineProdSeq_succ.mp hS
      obtain ⟨P, hP, hUP⟩ := hA₁.nested k U hU
      obtain ⟨Q, hQ, hVQ⟩ := hA₂.nested k V hV
      exact ⟨P ∩ Q, mem_refineProdSeq_succ.mpr ⟨P, hP, Q, hQ, rfl⟩,
        Set.inter_subset_inter hUP hVQ⟩

private lemma cellOf_refineProdSeq_succ {X : Type*} {T : Set X} {A₁ A₂ : ℕ → Finset (Set X)}
    (hA₁ : IsAdmissiblePartitionSeq T A₁) (hA₂ : IsAdmissiblePartitionSeq T A₂)
    (hA : IsAdmissiblePartitionSeq T (refineProdSeq T A₁ A₂)) (h : ℕ) {x : X} (hx : x ∈ T) :
    cellOf (refineProdSeq T A₁ A₂) (h + 1) x = cellOf A₁ h x ∩ cellOf A₂ h x :=
  hA.cellOf_eq_of_mem
    (mem_refineProdSeq_succ.mpr ⟨cellOf A₁ h x, hA₁.cellOf_mem h hx,
      cellOf A₂ h x, hA₂.cellOf_mem h hx, rfl⟩)
    ⟨hA₁.mem_cellOf_self h hx, hA₂.mem_cellOf_self h hx⟩

/-- **Subadditivity of $\gamma_\alpha$** (`ENNReal` form): for `0 < α`,
`ennrealGammaAlpha (fun x y ↦ d₁ x y + d₂ x y) α T ≤`
`  ENNReal.ofReal (1 + 2^(1/α)) * (ennrealGammaAlpha d₁ α T + ennrealGammaAlpha d₂ α T)`. -/
theorem ennrealGammaAlpha_add_le {X : Type*} {α : ℝ} {T : Set X} {d₁ d₂ : X → X → ℝ}
    (hα : 0 < α) :
    ennrealGammaAlpha (fun x y ↦ d₁ x y + d₂ x y) α T ≤
      ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / α)) *
        (ennrealGammaAlpha d₁ α T + ennrealGammaAlpha d₂ α T) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / α) :=
    Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / α) := zero_lt_one.trans h2a_gt1
  set C : ℝ≥0∞ := ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / α))
  have hC_ne_zero : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  set G₁ : ℝ≥0∞ := ennrealGammaAlpha d₁ α T
  set G₂ : ℝ≥0∞ := ennrealGammaAlpha d₂ α T
  by_cases hG₁ : G₁ = ⊤
  · rw [hG₁, top_add, ENNReal.mul_top hC_ne_zero]; exact le_top
  by_cases hG₂ : G₂ = ⊤
  · rw [hG₂, add_top, ENNReal.mul_top hC_ne_zero]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  let δ : ℝ := (η : ℝ) / (2 * (2 : ℝ) ^ (1 / α))
  have hδ_pos : 0 < δ := by positivity
  have hlt₁ : G₁ < G₁ + ENNReal.ofReal δ :=
    ENNReal.lt_add_right hG₁ (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hlt₂ : G₂ < G₂ + ENNReal.ofReal δ :=
    ENNReal.lt_add_right hG₂ (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  dsimp only [G₁] at hlt₁
  dsimp only [G₂] at hlt₂
  rw [ennrealGammaAlpha_def] at hlt₁ hlt₂
  obtain ⟨A₁, hA₁_lt⟩ := iInf_lt_iff.mp hlt₁
  obtain ⟨hA₁, hsup₁⟩ := iInf_lt_iff.mp hA₁_lt
  obtain ⟨A₂, hA₂_lt⟩ := iInf_lt_iff.mp hlt₂
  obtain ⟨hA₂, hsup₂⟩ := iInf_lt_iff.mp hA₂_lt
  let A := refineProdSeq T A₁ A₂
  have hA : IsAdmissiblePartitionSeq T A := isAdmissiblePartitionSeq_refineProd hA₁ hA₂
  refine ennrealGammaAlpha_le_of_forall hA fun x hx ↦ ?_
  have h0 : ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℝ) / α)) *
      quasiEDiam (fun u v ↦ d₁ u v + d₂ u v) (cellOf A 0 x) ≤ G₁ + G₂ := by
    rw [hA.cellOf_zero hx, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact (quasiEDiam_add_le d₁ d₂ T).trans
      (add_le_add (quasiEDiam_le_ennrealGammaAlpha d₁ α T) (quasiEDiam_le_ennrealGammaAlpha d₂ α T))
  have htail : (∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((h + 1 : ℕ) : ℝ) / α)) *
        quasiEDiam (fun u v ↦ d₁ u v + d₂ u v) (cellOf A (h + 1) x)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) *
        (ennrealCellCostAlpha d₁ α A₁ x + ennrealCellCostAlpha d₂ α A₂ x) := by
    rw [mul_add, ennrealCellCostAlpha_def, ennrealCellCostAlpha_def, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun h ↦ ?_
    have hpow : (2 : ℝ) ^ (((h + 1 : ℕ) : ℝ) / α) =
        (2 : ℝ) ^ (1 / α) * (2 : ℝ) ^ ((h : ℝ) / α) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two, mul_comm]
    have hcell : cellOf A (h + 1) x = cellOf A₁ h x ∩ cellOf A₂ h x :=
      cellOf_refineProdSeq_succ hA₁ hA₂ hA h hx
    have hdiam : quasiEDiam (fun u v ↦ d₁ u v + d₂ u v) (cellOf A (h + 1) x) ≤
        quasiEDiam d₁ (cellOf A₁ h x) + quasiEDiam d₂ (cellOf A₂ h x) := by
      rw [hcell]
      exact (quasiEDiam_add_le d₁ d₂ _).trans
        (add_le_add (quasiEDiam_mono inter_subset_left) (quasiEDiam_mono inter_subset_right))
    rw [hpow, ENNReal.ofReal_mul h2a_pos.le, mul_assoc]
    calc ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) *
            quasiEDiam (fun u v ↦ d₁ u v + d₂ u v) (cellOf A (h + 1) x))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) *
              (quasiEDiam d₁ (cellOf A₁ h x) + quasiEDiam d₂ (cellOf A₂ h x))) := by
          gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) * quasiEDiam d₁ (cellOf A₁ h x)) +
          ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / α)) * quasiEDiam d₂ (cellOf A₂ h x)) := by
          ring
  have hc₁ : ennrealCellCostAlpha d₁ α A₁ x ≤ G₁ + ENNReal.ofReal δ :=
    (le_iSup₂_of_le x hx le_rfl).trans hsup₁.le
  have hc₂ : ennrealCellCostAlpha d₂ α A₂ x ≤ G₂ + ENNReal.ofReal δ :=
    (le_iSup₂_of_le x hx le_rfl).trans hsup₂.le
  have h2δ : ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) * (ENNReal.ofReal δ + ENNReal.ofReal δ) =
      (η : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, ← ENNReal.ofReal_mul h2a_pos.le]
    have hmul : (2 : ℝ) ^ (1 / α) * (δ + δ) = (η : ℝ) := by
      dsimp only [δ]
      field_simp [h2a_pos.ne']
      ring
    rw [hmul, ENNReal.ofReal_coe_nnreal]
  rw [ennrealCellCostAlpha_def, tsum_eq_zero_add' CompleteLattice.summable]
  calc ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / α)) *
        quasiEDiam (fun u v ↦ d₁ u v + d₂ u v) (cellOf A 0 x) +
        ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((h + 1 : ℕ) : ℝ) / α)) *
          quasiEDiam (fun u v ↦ d₁ u v + d₂ u v) (cellOf A (h + 1) x)
      ≤ (G₁ + G₂) + ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) *
          ((G₁ + ENNReal.ofReal δ) + (G₂ + ENNReal.ofReal δ)) := by
        refine add_le_add (by simpa using h0) ?_
        refine htail.trans ?_
        gcongr
    _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ (1 / α))) * (G₁ + G₂) +
          ENNReal.ofReal ((2 : ℝ) ^ (1 / α)) * (ENNReal.ofReal δ + ENNReal.ofReal δ) := by
        ring
    _ = C * (G₁ + G₂) + (η : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h2a_pos.le, h2δ]

/-- **Subadditivity of $\gamma_\alpha$** (real-valued form on finite sets): for `0 < α`,
`T.Finite`, and `d₁, d₂ ≤ 0` on the diagonal of `T`,
`gammaAlpha (fun x y ↦ d₁ x y + d₂ x y) α T ≤`
`  (1 + 2^(1/α)) * (gammaAlpha d₁ α T + gammaAlpha d₂ α T)`. -/
theorem gammaAlpha_add_le {X : Type*} {α : ℝ} {T : Set X} {d₁ d₂ : X → X → ℝ}
    (hα : 0 < α) (hT : T.Finite) (hdiag₁ : ∀ x ∈ T, d₁ x x ≤ 0)
    (hdiag₂ : ∀ x ∈ T, d₂ x x ≤ 0) :
    gammaAlpha (fun x y ↦ d₁ x y + d₂ x y) α T ≤
      (1 + (2 : ℝ) ^ (1 / α)) * (gammaAlpha d₁ α T + gammaAlpha d₂ α T) := by
  rw [gammaAlpha_def, gammaAlpha_def, gammaAlpha_def]
  have hfin₁ : ennrealGammaAlpha d₁ α T ≠ ⊤ := (ennrealGammaAlpha_lt_top_of_finite hT hdiag₁).ne
  have hfin₂ : ennrealGammaAlpha d₂ α T ≠ ⊤ := (ennrealGammaAlpha_lt_top_of_finite hT hdiag₂).ne
  have htop : ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / α)) *
      (ennrealGammaAlpha d₁ α T + ennrealGammaAlpha d₂ α T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
  calc (ennrealGammaAlpha (fun x y ↦ d₁ x y + d₂ x y) α T).toReal
      ≤ (ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / α)) *
          (ennrealGammaAlpha d₁ α T + ennrealGammaAlpha d₂ α T)).toReal :=
        ENNReal.toReal_mono htop (ennrealGammaAlpha_add_le hα)
    _ = (1 + (2 : ℝ) ^ (1 / α)) *
          ((ennrealGammaAlpha d₁ α T).toReal + (ennrealGammaAlpha d₂ α T).toReal) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_add hfin₁ hfin₂,
          ENNReal.toReal_ofReal (by positivity)]

end Subadditivity

/-! ### 3. Finite Discrete and Diameter Bounds for $\gamma_1$ and $\gamma_2$ -/

section FiniteDiscreteAndDiameter

private lemma exists_min_admissible_scale {N : ℕ} (hN : 2 ≤ N) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ N ≤ admissibleCard h₀ ∧ 2 ^ (2 ^ (h₀ - 1)) ≤ N := by
  classical
  have hex : ∃ h : ℕ, 1 ≤ h ∧ N ≤ admissibleCard h := ⟨N, by omega, le_admissibleCard N⟩
  let h₀ : ℕ := Nat.find hex
  obtain ⟨hh₀_ge, hh₀_le⟩ := Nat.find_spec hex
  refine ⟨h₀, hh₀_ge, hh₀_le, ?_⟩
  by_cases h1 : h₀ = 1
  · simpa [h1] using hN
  · have hpred_ge : 1 ≤ h₀ - 1 := by omega
    have hpred_lt : admissibleCard (h₀ - 1) < N := by
      by_contra hle
      push Not at hle
      exact Nat.find_min hex (Nat.sub_lt hh₀_ge zero_lt_one) ⟨hpred_ge, hle⟩
    have heq : admissibleCard (h₀ - 1) = 2 ^ (2 ^ (h₀ - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpred_ge, admissibleCard_succ,
        Nat.sub_add_cancel hpred_ge]
    rw [heq] at hpred_lt
    exact hpred_lt.le

private lemma two_pow_le_four_mul_log {N h₀ : ℕ} (hh₀ : 1 ≤ h₀) (hpow : 2 ^ (2 ^ (h₀ - 1)) ≤ N) :
    (2 : ℝ) ^ h₀ ≤ 4 * Real.log (2 * (N : ℝ)) := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := (Nat.one_le_pow _ _ (by decide)).trans hpow
    exact_mod_cast this
  have hpow_real : ((2 : ℝ) ^ (2 ^ (h₀ - 1))) ≤ 2 * (N : ℝ) := by
    have h1 : ((2 : ℝ) ^ (2 ^ (h₀ - 1))) ≤ (N : ℝ) := by exact_mod_cast hpow
    linarith
  have hlog_pow : (2 : ℝ) ^ (h₀ - 1) * Real.log 2 ≤ Real.log (2 * (N : ℝ)) := by
    have h := Real.log_le_log (by positivity) hpow_real
    rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  have h2_eq : (2 : ℝ) ^ h₀ = 2 * (2 : ℝ) ^ (h₀ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh₀, pow_succ']
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (h₀ - 1) := by positivity
  nlinarith

private lemma sum_two_rpow_half_range_le {N h₀ : ℕ} (hh₀ : 1 ≤ h₀)
    (hpow : 2 ^ (2 ^ (h₀ - 1)) ≤ N) :
    ∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 2) ≤
      8 * Real.sqrt (Real.log (2 * (N : ℝ))) := by
  have hsqrt_pos : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsqrt_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hterm_eq : ∀ h : ℕ, (2 : ℝ) ^ ((h : ℝ) / 2) = (Real.sqrt 2) ^ h := fun h ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hgeom_sum : ∑ h ∈ Finset.range h₀, (Real.sqrt 2) ^ h ≤
      ((Real.sqrt 2) ^ h₀) / (Real.sqrt 2 - 1) := by
    have hmul := geom_sum_mul (Real.sqrt 2) h₀
    have h1 :
        ∑ h ∈ Finset.range h₀, (Real.sqrt 2) ^ h * (Real.sqrt 2 - 1) ≤ (Real.sqrt 2) ^ h₀ := by
      rw [← Finset.sum_mul, hmul]
      linarith
    rw [← Finset.sum_mul] at h1
    exact (le_div_iff₀ hsqrt_pos).mpr h1
  have hinv_le : (Real.sqrt 2 - 1)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀' hsqrt_pos]
    have hmul_eq : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hle : Real.sqrt 2 + 1 ≤ 4 := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - (Real.sqrt 2 + 1)) hsqrt_pos.le]
  have hr_pow : (Real.sqrt 2) ^ h₀ = Real.sqrt ((2 : ℝ) ^ h₀) := by
    symm
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [← pow_mul, mul_comm h₀ 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hsqrt_log : Real.sqrt ((2 : ℝ) ^ h₀) ≤ 2 * Real.sqrt (Real.log (2 * (N : ℝ))) := by
    have hlog_bd := two_pow_le_four_mul_log hh₀ hpow
    calc Real.sqrt ((2 : ℝ) ^ h₀)
        ≤ Real.sqrt (4 * Real.log (2 * (N : ℝ))) := Real.sqrt_le_sqrt hlog_bd
      _ = Real.sqrt (2 ^ 2 * Real.log (2 * (N : ℝ))) := by norm_num
      _ = 2 * Real.sqrt (Real.log (2 * (N : ℝ))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hr_pow_nn : 0 ≤ (Real.sqrt 2) ^ h₀ := by positivity
  calc ∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 2)
      = ∑ h ∈ Finset.range h₀, (Real.sqrt 2) ^ h := Finset.sum_congr rfl fun h _ ↦ hterm_eq h
    _ ≤ (Real.sqrt 2) ^ h₀ / (Real.sqrt 2 - 1) := hgeom_sum
    _ = (Real.sqrt 2 - 1)⁻¹ * (Real.sqrt 2) ^ h₀ := by ring
    _ ≤ 4 * (Real.sqrt 2) ^ h₀ := mul_le_mul_of_nonneg_right hinv_le hr_pow_nn
    _ ≤ 4 * (2 * Real.sqrt (Real.log (2 * (N : ℝ)))) := by rw [hr_pow]; linarith
    _ = 8 * Real.sqrt (Real.log (2 * (N : ℝ))) := by ring

private lemma ennrealGammaAlpha_le_of_singleton_tail {α : Type*} {d : α → α → ℝ} {p : ℝ}
    {T : Set α} (hT : T.Finite) (hdiag : ∀ x ∈ T, d x x ≤ 0) {h₀ : ℕ}
    (hle : hT.toFinset.card ≤ admissibleCard h₀) :
    ennrealGammaAlpha d p T ≤
      ENNReal.ofReal (∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / p)) * quasiEDiam d T := by
  obtain ⟨A, hA, htail⟩ := exists_isAdmissiblePartitionSeq_singleton_tail_of_le hT hle
  refine ennrealGammaAlpha_le_of_forall hA fun x hx ↦ ?_
  rw [ennrealCellCostAlpha_def, tsum_eq_sum (s := Finset.range h₀)]
  · rw [ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity, Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    exact mul_le_mul_right (quasiEDiam_mono (hA.cellOf_subset h x)) _
  · intro h hh
    rw [htail h (not_lt.mp (Finset.mem_range.not.mp hh)) x hx,
      quasiEDiam_singleton (hdiag x hx), mul_zero]

/-- **Diameter-times-entropy bound for $\gamma_2$ on finite sets**:
for any finite set `T` and any `d` with `∀ x ∈ T, d x x ≤ 0`,
`gammaAlpha d 2 T ≤ 8 * quasiDiam d T * Real.sqrt (Real.log (2 * (T.ncard : ℝ)))`. -/
theorem gammaAlpha_le_mul_sqrt_log_card {α : Type*} {d : α → α → ℝ} {T : Set α}
    (hT : T.Finite) (hdiag : ∀ x ∈ T, d x x ≤ 0) :
    gammaAlpha d 2 T ≤ 8 * quasiDiam d T * Real.sqrt (Real.log (2 * (T.ncard : ℝ))) := by
  have hncard : T.ncard = hT.toFinset.card := by
    rw [Set.ncard_def, hT.encard_eq_coe_toFinset_card]
    simp
  rcases Nat.lt_or_ge hT.toFinset.card 2 with hlt2 | hge2
  · rcases Nat.eq_zero_or_pos hT.toFinset.card with h0 | hpos
    · have hTe : T = ∅ := by simpa using Finset.card_eq_zero.mp h0
      subst hTe
      simp
    · have hcard1 : hT.toFinset.card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hTx : T = {x} := by
        simp [← Finset.coe_singleton, ← hx]
      rw [hTx, gammaAlpha_singleton (hdiag x (hTx ▸ mem_singleton x))]
      have hqd : 0 ≤ quasiDiam d {x} := quasiDiam_nonneg _ _
      have hlog : 0 ≤ Real.log (2 * (({x} : Set α).ncard : ℝ)) := by
        rw [Set.ncard_singleton]; positivity
      positivity
  · obtain ⟨h₀, hh₀_ge, hh₀_le, hpow⟩ := exists_min_admissible_scale hge2
    have hbd := ennrealGammaAlpha_le_of_singleton_tail (p := 2) hT hdiag hh₀_le
    have hsum_le : ∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 2) ≤
        8 * Real.sqrt (Real.log (2 * (T.ncard : ℝ))) := by
      rw [hncard]
      exact sum_two_rpow_half_range_le hh₀_ge hpow
    have hdiam_ne_top : quasiEDiam d T ≠ ⊤ := (quasiEDiam_lt_top_of_finite hT).ne
    have hqd_nn : 0 ≤ quasiDiam d T := quasiDiam_nonneg _ _
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (2 * (T.ncard : ℝ))) := Real.sqrt_nonneg _
    have hbd2 : ennrealGammaAlpha d 2 T ≤
        ENNReal.ofReal (8 * quasiDiam d T * Real.sqrt (Real.log (2 * (T.ncard : ℝ)))) := by
      refine hbd.trans ?_
      rw [← ENNReal.ofReal_toReal hdiam_ne_top, ← quasiDiam_def,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
    rw [gammaAlpha_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd2

/-- **Logarithmic discrete bound for $\gamma_1$**: on any finite set `T` equipped with the
discrete `0`/`1` metric, `gammaAlpha d_disc 1 T ≤ 8 * Real.log (2 * (T.ncard : ℝ))`. -/
theorem gammaAlpha_discrete_one_le {α : Type*} [DecidableEq α] {T : Set α} (hT : T.Finite) :
    gammaAlpha (fun u v : α ↦ if u = v then (0 : ℝ) else 1) 1 T ≤
      8 * Real.log (2 * (T.ncard : ℝ)) := by
  let d : α → α → ℝ := fun u v ↦ if u = v then 0 else 1
  have hdiag : ∀ x ∈ T, d x x ≤ 0 := fun x _ ↦ by simp [d]
  have hncard : T.ncard = hT.toFinset.card := by
    rw [Set.ncard_def, hT.encard_eq_coe_toFinset_card]
    simp
  rcases Nat.lt_or_ge hT.toFinset.card 2 with hlt2 | hge2
  · rcases Nat.eq_zero_or_pos hT.toFinset.card with h0 | hpos
    · have hTe : T = ∅ := by simpa using Finset.card_eq_zero.mp h0
      subst hTe
      simp
    · have hcard1 : hT.toFinset.card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hTx : T = {x} := by
        simp [← Finset.coe_singleton, ← hx]
      rw [hTx, gammaAlpha_singleton (hdiag x (hTx ▸ mem_singleton x)), Set.ncard_singleton]
      have hlog : 0 ≤ Real.log (2 * ((1 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
      positivity
  · obtain ⟨h₀, hh₀_ge, hh₀_le, hpow⟩ := exists_min_admissible_scale hge2
    have hbd := ennrealGammaAlpha_le_of_singleton_tail (p := 1) hT hdiag hh₀_le
    have hdiam : quasiEDiam d T ≤ 1 :=
      quasiEDiam_le_iff.mpr fun x _ y _ ↦ by dsimp only [d]; split_ifs <;> simp
    have hsum_eq : ∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 1) ≤
        ((2 ^ h₀ : ℕ) : ℝ) := by
      have hgeom : ∑ h ∈ Finset.range h₀, (2 : ℕ) ^ h = 2 ^ h₀ - 1 := by
        simpa using Nat.geomSum_eq (by decide : 2 ≤ 2) h₀
      have hcast : ∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 1) =
          ((∑ h ∈ Finset.range h₀, (2 : ℕ) ^ h : ℕ) : ℝ) := by
        push_cast
        exact Finset.sum_congr rfl fun h _ ↦ by rw [div_one, Real.rpow_natCast]
      rw [hcast, hgeom]
      exact_mod_cast Nat.sub_le (2 ^ h₀) 1
    have hbd2 : ennrealGammaAlpha d 1 T ≤ ENNReal.ofReal (8 * Real.log (2 * (T.ncard : ℝ))) := by
      refine hbd.trans ?_
      calc ENNReal.ofReal (∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 1)) * quasiEDiam d T
          ≤ ENNReal.ofReal (∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 1)) * 1 := by gcongr
        _ = ENNReal.ofReal (∑ h ∈ Finset.range h₀, (2 : ℝ) ^ ((h : ℝ) / 1)) := mul_one _
        _ ≤ ENNReal.ofReal (8 * Real.log (2 * (T.ncard : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal (hsum_eq.trans ?_)
            rw [hncard]
            have h4 := two_pow_le_four_mul_log hh₀_ge hpow
            have hlog_nn : 0 ≤ Real.log (2 * (hT.toFinset.card : ℝ)) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * hT.toFinset.card))
            push_cast
            linarith
    have hlog_nn : 0 ≤ Real.log (2 * (T.ncard : ℝ)) := by
      rw [hncard]
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * hT.toFinset.card))
    rw [gammaAlpha_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd2

/-- **Square-root logarithmic discrete bound for $\gamma_2$**: on any finite set `T` equipped
with the discrete `0`/`1` metric,
`gammaAlpha d_disc 2 T ≤ 8 * Real.sqrt (Real.log (2 * (T.ncard : ℝ)))`. -/
theorem gammaAlpha_discrete_two_le {α : Type*} [DecidableEq α] {T : Set α} (hT : T.Finite) :
    gammaAlpha (fun u v : α ↦ if u = v then (0 : ℝ) else 1) 2 T ≤
      8 * Real.sqrt (Real.log (2 * (T.ncard : ℝ))) := by
  let d : α → α → ℝ := fun u v ↦ if u = v then 0 else 1
  have hdiag : ∀ x ∈ T, d x x ≤ 0 := fun x _ ↦ by simp [d]
  have hqd : quasiDiam d T ≤ 1 :=
    quasiDiam_le_of_forall zero_le_one fun x _ y _ ↦ by dsimp only [d]; split_ifs <;> norm_num
  have h := gammaAlpha_le_mul_sqrt_log_card hT hdiag
  exact h.trans <| by
    have hsqrt : 0 ≤ Real.sqrt (Real.log (2 * (T.ncard : ℝ))) := Real.sqrt_nonneg _
    nlinarith

end FiniteDiscreteAndDiameter

/-! ### 4. Dirksen's Mixed-Tail Generic Chaining Inequality -/

section DirksenMixedTail

private lemma hasBernsteinIncrements_of_mixed_tail {α Ω : Type*} [MeasurableSpace Ω]
    {T : Finset α} {μ : Measure Ω} [IsProbabilityMeasure μ] {r₁ r₂ : α → α → ℝ}
    (hr₂ : IsPseudoQuasiMetric r₂ 1) {Y : α → Ω → ℝ}
    (htail : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z : ℝ, 0 ≤ z →
      μ.real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤ 2 * Real.exp (-z)) :
    HasBernsteinIncrements μ (T : Set α) (fun u v ↦ 2 * r₁ u v) (fun u v ↦ 2 * r₂ u v) Y := by
  rw [hasBernsteinIncrements_def]
  intro s hs t ht u hu z hz hz1 hz2
  by_cases hst : s = t
  · subst hst
    have hsub : {ω | u ≤ |Y s ω - Y s ω|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, sub_self, abs_zero, mem_empty_iff_false, iff_false, not_le]
      exact hu
    rw [hsub, measureReal_empty]
    positivity
  · have h2 : Real.sqrt z * r₂ s t ≤ u / 2 := by
      have hsq : (Real.sqrt z * (2 * r₂ s t)) ^ 2 ≤ u ^ 2 := by
        calc (Real.sqrt z * (2 * r₂ s t)) ^ 2
            = Real.sqrt z ^ 2 * (2 * r₂ s t) ^ 2 := by ring
          _ = z * (2 * r₂ s t) ^ 2 := by rw [Real.sq_sqrt hz]
          _ ≤ u ^ 2 := hz2
      have hnn : 0 ≤ Real.sqrt z * (2 * r₂ s t) :=
        mul_nonneg (Real.sqrt_nonneg z) (mul_nonneg zero_le_two (hr₂.nonneg s t))
      have hle : Real.sqrt z * (2 * r₂ s t) ≤ u := by
        nlinarith [sq_nonneg (u - Real.sqrt z * (2 * r₂ s t))]
      linarith
    have h1 : z * r₁ s t ≤ u / 2 := by linarith
    have hsub : {ω | u ≤ |Y s ω - Y t ω|} ⊆
        {ω | Real.sqrt z * r₂ s t + z * r₁ s t ≤ |Y t ω - Y s ω|} := fun ω (hω : u ≤ _) ↦ by
      change Real.sqrt z * r₂ s t + z * r₁ s t ≤ |Y t ω - Y s ω|
      rw [abs_sub_comm]
      linarith
    exact (measureReal_mono hsub).trans (htail s hs t ht hst z hz)

/-- **Dirksen's mixed-tail generic chaining integrability**: under mixed sub-Gaussian /
sub-exponential increment tail bounds with respect to pseudometrics `(r₂, r₁)` on a finite
nonempty index set `T` with base point `o ∈ T` over a probability space `(Ω, μ)`, the
supremum `sup_{v ∈ T} |Y v - Y o|` is integrable. -/
theorem dirksen_mixed_tail_chaining_integrable {α Ω : Type*} {T : Finset α} (hT : T.Nonempty)
    {o : α} (ho : o ∈ T) [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r₁ r₂ : α → α → ℝ} (hr₁ : IsPseudoQuasiMetric r₁ 1) (hr₂ : IsPseudoQuasiMetric r₂ 1)
    {Y : α → Ω → ℝ} (hY_meas : ∀ v ∈ T, Measurable (Y v))
    (htail : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z : ℝ, 0 ≤ z →
      μ.real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤ 2 * Real.exp (-z)) :
    Integrable (fun ω ↦ T.sup' hT (fun v ↦ |Y v ω - Y o ω|)) μ :=
  bernstein_chaining_integrable_sup_abs_sub_base hT ho
    (fun x _ ↦ by rw [hr₁.self x, mul_zero])
    (fun x _ y _ ↦ by rw [hr₁.symm x y])
    (fun x _ y _ z _ ↦ by linarith [hr₁.triangle x y z])
    (fun x _ ↦ by rw [hr₂.self x, mul_zero])
    (fun x _ y _ ↦ by rw [hr₂.symm x y])
    (fun x _ y _ z _ ↦ by linarith [hr₂.triangle x y z])
    hY_meas (hasBernsteinIncrements_of_mixed_tail hr₂ htail)

/-- **Dirksen's mixed-tail generic chaining expectation inequality**: under mixed sub-Gaussian /
sub-exponential increment tail bounds with respect to pseudometrics `(r₂, r₁)` on a finite
nonempty index set `T` with base point `o ∈ T` over a probability space `(Ω, μ)`,
`∫ ω, sup_{v ∈ T} |Y v ω - Y o ω| ∂μ ≤ 1536 * (gammaAlpha r₂ 2 T + gammaAlpha r₁ 1 T)`. -/
theorem dirksen_mixed_tail_chaining {α Ω : Type*} {T : Finset α} (hT : T.Nonempty)
    {o : α} (ho : o ∈ T) [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r₁ r₂ : α → α → ℝ} (hr₁ : IsPseudoQuasiMetric r₁ 1) (hr₂ : IsPseudoQuasiMetric r₂ 1)
    {Y : α → Ω → ℝ} (hY_meas : ∀ v ∈ T, Measurable (Y v))
    (htail : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z : ℝ, 0 ≤ z →
      μ.real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤ 2 * Real.exp (-z)) :
    ∫ ω, T.sup' hT (fun v ↦ |Y v ω - Y o ω|) ∂μ ≤
      1536 * (gammaAlpha r₂ 2 (T : Set α) + gammaAlpha r₁ 1 (T : Set α)) := by
  have hbern := bernstein_chaining_integral_sup_abs_sub_base_le hT ho
    (fun x _ ↦ by rw [hr₁.self x, mul_zero])
    (fun x _ y _ ↦ by rw [hr₁.symm x y])
    (fun x _ y _ z _ ↦ by linarith [hr₁.triangle x y z])
    (fun x _ ↦ by rw [hr₂.self x, mul_zero])
    (fun x _ y _ ↦ by rw [hr₂.symm x y])
    (fun x _ y _ z _ ↦ by linarith [hr₂.triangle x y z])
    hY_meas (hasBernsteinIncrements_of_mixed_tail hr₂ htail)
  rw [gammaFunctional_const_mul (by norm_num : (0 : ℝ) ≤ 2),
    gammaFunctional_const_mul (by norm_num : (0 : ℝ) ≤ 2)] at hbern
  have hγ₁ : gammaFunctional 1 (T : Set α) r₁ ≤ 3 * gammaAlpha r₁ 1 (T : Set α) := by
    have h := gammaFunctional_le_mul_gammaAlpha (by norm_num : (0 : ℝ) < 1) T.finite_toSet
      fun x _ ↦ (hr₁.self x).le
    rw [div_one, Real.rpow_one] at h
    linarith
  have hγ₂ : gammaFunctional 2 (T : Set α) r₂ ≤ 3 * gammaAlpha r₂ 2 (T : Set α) := by
    have h := gammaFunctional_le_mul_gammaAlpha (by norm_num : (0 : ℝ) < 2) T.finite_toSet
      fun x _ ↦ (hr₂.self x).le
    have hconst : 1 + (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 3 := by
      rw [← Real.sqrt_eq_rpow]
      have hsqrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hnn : 0 ≤ gammaAlpha r₂ 2 (T : Set α) := gammaAlpha_nonneg _ _ _
    exact h.trans (mul_le_mul_of_nonneg_right hconst hnn)
  linarith

end DirksenMixedTail

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact calculation on `Fin 4` with the discrete `0`/`1` metric: `ennrealGammaAlpha = 1` for
every `α : ℝ`. -/
theorem ennrealGammaAlpha_univ_fin4_discrete (α : ℝ) :
    ennrealGammaAlpha (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1) α
      (Set.univ : Set (Fin 4)) = 1 := by
  let d : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then 0 else 1
  have hdiam : quasiEDiam d Set.univ = 1 :=
    le_antisymm (quasiEDiam_le_iff.mpr fun x _ y _ ↦ by dsimp only [d]; split_ifs <;> simp) <| by
      simpa [d] using ofReal_le_quasiEDiam (d := d) (A := Set.univ) (mem_univ (0 : Fin 4))
        (mem_univ 1)
  refine le_antisymm ?_ (hdiam ▸ quasiEDiam_le_ennrealGammaAlpha d α _)
  obtain ⟨A, hA, htail⟩ := exists_isAdmissiblePartitionSeq_singleton_tail_of_le
    (Set.toFinite (Set.univ : Set (Fin 4))) (h₀ := 1) (by rw [admissibleCard_succ]; simp)
  refine ennrealGammaAlpha_le_of_forall hA fun x _ ↦ ?_
  rw [ennrealCellCostAlpha_def, tsum_eq_single 0]
  · simp only [hA.cellOf_zero (mem_univ x), Nat.cast_zero, zero_div, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    exact hdiam.le
  · intro h hh
    rw [htail h (Nat.one_le_iff_ne_zero.mpr hh) x (mem_univ x),
      quasiEDiam_singleton (by simp), mul_zero]

/-- Exact real-valued calculation on `Fin 4` with the discrete `0`/`1` metric: `gammaAlpha = 1`
for every `α : ℝ`. -/
theorem gammaAlpha_univ_fin4_discrete (α : ℝ) :
    gammaAlpha (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1) α
      (Set.univ : Set (Fin 4)) = 1 := by
  simp [gammaAlpha_def, ennrealGammaAlpha_univ_fin4_discrete]

/-- Exact `gammaFunctional` calculation on `Fin 4` with the discrete `0`/`1` metric (`= 1`),
illustrating `gammaFunctional_le_mul_gammaAlpha` on a nontrivial 4-point space. -/
theorem gammaFunctional_univ_fin4_discrete {p : ℝ} (hp : 0 < p) :
    gammaFunctional p (Set.univ : Set (Fin 4)) (fun i j ↦ if i = j then (0 : ℝ) else 1) = 1 ∧
      gammaFunctional p (Set.univ : Set (Fin 4)) (fun i j ↦ if i = j then (0 : ℝ) else 1) ≤
        (1 + (2 : ℝ) ^ (1 / p)) *
          gammaAlpha (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1) p Set.univ := by
  classical
  let d : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then 0 else 1
  let S : ℕ → Finset (Fin 4) := fun n ↦ if n = 0 then {0} else Finset.univ
  have hS : IsAdmissibleSeq (Set.univ : Set (Fin 4)) S := by
    rw [isAdmissibleSeq_def]
    refine ⟨fun _ _ _ ↦ mem_univ _, fun n ↦ ?_, by simp [S], fun n ↦ ?_⟩
    · cases n <;> simp [S]
    · cases n with
      | zero => simp [S]
      | succ k =>
        have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        simp only [S, Nat.succ_ne_zero, ↓reduceIte, hcard]
        have hk : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by decide) hk
  have hup : ennrealGamma p (Set.univ : Set (Fin 4)) (fun x y ↦ ENNReal.ofReal (d x y)) ≤ 1 := by
    refine ennrealGamma_le_of_isAdmissibleSeq_le hS fun t _ ↦ ?_
    rw [tsum_eq_single 0]
    · simp only [S, ↓reduceIte, Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
        one_mul]
      refine (iInf₂_le 0 (Finset.mem_singleton_self 0)).trans ?_
      dsimp only [d]; split_ifs <;> simp
    · intro n hn
      have hSn : S n = Finset.univ := by simp [S, hn]
      rw [hSn]
      have hinf : (⨅ s ∈ (Finset.univ : Finset (Fin 4)), ENNReal.ofReal (d t s)) = 0 :=
        le_antisymm ((iInf₂_le t (Finset.mem_univ t)).trans (by simp [d])) zero_le
      rw [hinf, mul_zero]
  have hlo : 1 ≤ ennrealGamma p (Set.univ : Set (Fin 4)) (fun x y ↦ ENNReal.ofReal (d x y)) := by
    rw [ennrealGamma_of_nonempty ⟨0, mem_univ _⟩]
    refine le_iInf₂ fun S' hS' ↦ ?_
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS'.card_zero
    have hex : ∃ t : Fin 4, t ≠ s₀ := by
      fin_cases s₀ <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
    obtain ⟨t, hne⟩ := hex
    refine le_trans ?_ (le_iSup₂_of_le t (mem_univ t) le_rfl)
    refine le_trans ?_ (le_tsum _ 0)
    simp [hs₀, d, hne]
  have heq : gammaFunctional p (Set.univ : Set (Fin 4)) d = 1 := by
    rw [gammaFunctional_def, le_antisymm hup hlo]
    simp
  exact ⟨heq, gammaFunctional_le_mul_gammaAlpha hp Set.finite_univ fun x _ ↦ by simp⟩

/-- Active witness for `dirksen_mixed_tail_chaining`: a standard Gaussian two-point process
on `Fin 2` with both `r₁ ≠ 0` and `r₂ ≠ 0`, strictly positive supremum expectation, and the
Dirksen bound satisfied. -/
theorem exists_dirksen_mixed_tail_chaining_witness :
    ∃ (T : Finset (Fin 2)) (hT : T.Nonempty) (o : Fin 2) (_ : o ∈ T)
      (r₁ r₂ : Fin 2 → Fin 2 → ℝ) (Y : Fin 2 → ℝ → ℝ),
      IsPseudoQuasiMetric r₁ 1 ∧ IsPseudoQuasiMetric r₂ 1 ∧
      0 < ∫ ω, T.sup' hT (fun v ↦ |Y v ω - Y o ω|) ∂(gaussianReal 0 1) ∧
      ∫ ω, T.sup' hT (fun v ↦ |Y v ω - Y o ω|) ∂(gaussianReal 0 1) ≤
        1536 * (gammaAlpha r₂ 2 (T : Set (Fin 2)) + gammaAlpha r₁ 1 (T : Set (Fin 2))) := by
  let T : Finset (Fin 2) := Finset.univ
  have hT : T.Nonempty := ⟨0, Finset.mem_univ _⟩
  let r₁ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 1
  let r₂ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else Real.sqrt 2
  let Y : Fin 2 → ℝ → ℝ := fun v ω ↦ if v = 0 then 0 else ω
  have hr₁ : IsPseudoQuasiMetric r₁ 1 :=
    ⟨le_rfl, fun u v ↦ by dsimp only [r₁]; split_ifs <;> norm_num,
      fun u ↦ by simp [r₁], fun u v ↦ by dsimp only [r₁]; simp [eq_comm],
      fun u v w ↦ by dsimp only [r₁]; split_ifs <;> simp_all⟩
  have hr₂ : IsPseudoQuasiMetric r₂ 1 :=
    ⟨le_rfl, fun u v ↦ by dsimp only [r₂]; split_ifs <;> positivity,
      fun u ↦ by simp [r₂], fun u v ↦ by dsimp only [r₂]; simp [eq_comm],
      fun u v w ↦ by dsimp only [r₂]; split_ifs <;> simp_all⟩
  have hY_meas : ∀ v ∈ T, Measurable (Y v) := fun v _ ↦ by
    dsimp only [Y]; split_ifs; exacts [measurable_const, measurable_id]
  have hmgf : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have htail : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z : ℝ, 0 ≤ z →
      (gaussianReal 0 1).real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤
        2 * Real.exp (-z) := by
    intro u _ v _ huv z hz
    have hdiff : ∀ ω : ℝ, |Y v ω - Y u ω| = |ω| := fun ω ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [Y]
    have hge : Real.sqrt (2 * z) ≤ Real.sqrt z * r₂ u v + z * r₁ u v := by
      simp only [r₁, r₂, huv, ↓reduceIte]
      have hsq : Real.sqrt (2 * z) = Real.sqrt z * Real.sqrt 2 := by
        rw [mul_comm 2 z, Real.sqrt_mul hz]
      linarith
    have hsub : {ω : ℝ | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ⊆
        {ω : ℝ | Real.sqrt (2 * z) ≤ ω} ∪ {ω : ℝ | Real.sqrt (2 * z) ≤ -ω} := by
      intro ω (hω : _ ≤ |Y v ω - Y u ω|)
      rw [hdiff] at hω
      rcases le_or_gt 0 ω with h | h
      · exact Or.inl (by change Real.sqrt (2 * z) ≤ ω; rw [abs_of_nonneg h] at hω; linarith)
      · exact Or.inr (by change Real.sqrt (2 * z) ≤ -ω; rw [abs_of_neg h] at hω; linarith)
    have hpos_tail := hmgf.measure_ge_le (Real.sqrt_nonneg (2 * z))
    have hneg_tail := hmgf.neg.measure_ge_le (Real.sqrt_nonneg (2 * z))
    have hexp : -(Real.sqrt (2 * z)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -z := by
      rw [Real.sq_sqrt (by positivity)]; norm_num; ring
    rw [hexp] at hpos_tail hneg_tail
    calc (gaussianReal 0 1).real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|}
        ≤ (gaussianReal 0 1).real
            ({ω : ℝ | Real.sqrt (2 * z) ≤ ω} ∪ {ω : ℝ | Real.sqrt (2 * z) ≤ -ω}) :=
          measureReal_mono hsub
      _ ≤ (gaussianReal 0 1).real {ω : ℝ | Real.sqrt (2 * z) ≤ ω} +
            (gaussianReal 0 1).real {ω : ℝ | Real.sqrt (2 * z) ≤ -ω} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-z) + Real.exp (-z) := add_le_add hpos_tail hneg_tail
      _ = 2 * Real.exp (-z) := by ring
  have hsup_eq : (fun ω : ℝ ↦ T.sup' hT (fun v ↦ |Y v ω - Y 0 ω|)) = fun ω ↦ |ω| := by
    ext ω
    refine le_antisymm (Finset.sup'_le hT _ fun v _ ↦ by
      fin_cases v <;> simp [Y]) ?_
    calc |ω| = |Y 1 ω - Y 0 ω| := by simp [Y]
      _ ≤ T.sup' hT (fun v ↦ |Y v ω - Y 0 ω|) :=
          Finset.le_sup' (f := fun v ↦ |Y v ω - Y 0 ω|) (Finset.mem_univ (1 : Fin 2))
  have hint_pos : 0 < ∫ ω, T.sup' hT (fun v ↦ |Y v ω - Y 0 ω|) ∂(gaussianReal 0 1) := by
    rw [hsup_eq]
    have hint_abs : Integrable (fun ω : ℝ ↦ |ω|) (gaussianReal 0 1) := hmgf.integrable.abs
    refine (integral_pos_iff_support_of_nonneg (fun ω ↦ abs_nonneg ω) hint_abs).mpr ?_
    have hsupp : Function.support (fun ω : ℝ ↦ |ω|) = {0}ᶜ := by
      ext ω; simp [Function.mem_support]
    rw [hsupp]
    have hzero : (gaussianReal 0 1) {0} = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
      exact measure_singleton 0
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hzero,
      tsub_zero]
    exact zero_lt_one
  exact ⟨T, hT, 0, Finset.mem_univ _, r₁, r₂, Y, hr₁, hr₂, hint_pos,
    dirksen_mixed_tail_chaining hT (Finset.mem_univ _) hr₁ hr₂ hY_meas htail⟩

private lemma isPseudoQuasiMetric_fiber_discrete {α β : Type*} [DecidableEq β] (f : α → β) :
    IsPseudoQuasiMetric (fun x y ↦ if f x = f y then (0 : ℝ) else 1) 1 := by
  refine ⟨le_rfl, fun x y ↦ by split_ifs <;> norm_num, fun x ↦ by simp,
    fun x y ↦ by simp [eq_comm], fun x y z ↦ ?_⟩
  rw [one_mul]
  split_ifs with h1 h2 h3 <;> simp_all

private lemma fiber_partition_gammaAlpha_le_one {d : Fin 5 → Fin 5 → ℝ}
    {f : Fin 5 → ℕ} (hf_card : (Finset.univ.image f).card ≤ 4)
    (hd_le : ∀ x y : Fin 5, d x y ≤ 1)
    (hd_zero : ∀ x y : Fin 5, f x = f y → d x y ≤ 0) :
    gammaAlpha d 1 (Set.univ : Set (Fin 5)) ≤ 1 := by
  classical
  let P : Finset (Set (Fin 5)) := (Finset.univ.image f).image fun c ↦ {x : Fin 5 | f x = c}
  let A : ℕ → Finset (Set (Fin 5)) := fun h ↦ if h = 0 then {Set.univ} else P
  have hA : IsAdmissiblePartitionSeq (Set.univ : Set (Fin 5)) A := by
    refine ⟨fun h ↦ ?_, fun h S _ ↦ subset_univ _, fun h ↦ ?_, fun h ↦ ?_, fun h S hS ↦ ?_⟩
    · cases h with
      | zero => simp [A]
      | succ k =>
        simp only [A, Nat.succ_ne_zero, ↓reduceIte, P]
        refine (Finset.card_image_le.trans hf_card).trans ?_
        rw [admissibleCard_succ]
        have hk : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by decide) hk
    · cases h with
      | zero => simp [A]
      | succ k =>
        ext x
        simp only [A, Nat.succ_ne_zero, ↓reduceIte, P, mem_iUnion, exists_prop, Finset.mem_image,
          Finset.mem_univ, true_and, mem_univ, iff_true]
        exact ⟨{y : Fin 5 | f y = f x}, ⟨f x, ⟨x, rfl⟩, rfl⟩, rfl⟩
    · cases h with
      | zero => simp [A]
      | succ k =>
        simp only [A, Nat.succ_ne_zero, ↓reduceIte, P]
        intro S₁ hS₁ S₂ hS₂ hne
        obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
        obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (by rw [← hx₁, ← hx₂])
    · cases h with
      | zero => exact ⟨Set.univ, by simp [A], subset_univ _⟩
      | succ k =>
        simp only [A, Nat.succ_ne_zero, ↓reduceIte] at hS ⊢
        exact ⟨S, hS, subset_rfl⟩
  have he : ennrealGammaAlpha d 1 (Set.univ : Set (Fin 5)) ≤ 1 := by
    refine ennrealGammaAlpha_le_of_forall hA fun x _ ↦ ?_
    rw [ennrealCellCostAlpha_def, tsum_eq_single 0]
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact quasiEDiam_le_iff.mpr fun u _ v _ ↦
        (ENNReal.ofReal_le_ofReal (hd_le u v)).trans_eq ENNReal.ofReal_one
    · intro h hh
      have hcell : cellOf A h x ∈ P := by simpa [A, hh] using hA.cellOf_mem h (mem_univ x)
      obtain ⟨c, _, hc_eq⟩ := Finset.mem_image.mp hcell
      have hq0 : quasiEDiam d (cellOf A h x) = 0 := by
        refine le_antisymm (quasiEDiam_le_iff.mpr fun u hu v hv ↦ ?_) bot_le
        rw [← hc_eq] at hu hv
        exact (ENNReal.ofReal_eq_zero.mpr (hd_zero u v (hu.trans hv.symm))).le
      rw [hq0, mul_zero]
  rw [gammaAlpha_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using he)

private lemma three_le_ennrealGammaAlpha_fin5 {d : Fin 5 → Fin 5 → ℝ}
    (hge : ∀ x y : Fin 5, x ≠ y → 1 ≤ d x y) :
    3 ≤ ennrealGammaAlpha d 1 (Set.univ : Set (Fin 5)) := by
  refine le_iInf₂ fun A hA ↦ ?_
  let g : Fin 5 → {S : Set (Fin 5) // S ∈ A 1} :=
    fun x ↦ ⟨cellOf A 1 x, hA.cellOf_mem 1 (mem_univ x)⟩
  have hcard_lt : Fintype.card {S : Set (Fin 5) // S ∈ A 1} < Fintype.card (Fin 5) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (hA.card_le 1).trans_lt (by decide : admissibleCard 1 < 5)
  obtain ⟨x, y, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  have hcell_eq : cellOf A 1 x = cellOf A 1 y := congrArg Subtype.val hfeq
  have hy1 : y ∈ cellOf A 1 x := hcell_eq ▸ hA.mem_cellOf_self 1 (mem_univ y)
  have hdiam0 : (1 : ℝ≥0∞) ≤ quasiEDiam d (cellOf A 0 x) := by
    rw [hA.cellOf_zero (mem_univ x)]
    exact (ENNReal.one_le_ofReal.mpr (hge x y hne)).trans
      (ofReal_le_quasiEDiam (mem_univ x) (mem_univ y))
  have hdiam1 : (1 : ℝ≥0∞) ≤ quasiEDiam d (cellOf A 1 x) :=
    (ENNReal.one_le_ofReal.mpr (hge x y hne)).trans
      (ofReal_le_quasiEDiam (hA.mem_cellOf_self 1 (mem_univ x)) hy1)
  refine le_trans ?_ (le_iSup₂_of_le x (mem_univ x) le_rfl)
  rw [ennrealCellCostAlpha_def]
  have hsum01 :
      ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℝ) / 1)) * quasiEDiam d (cellOf A 0 x) +
        ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℝ) / 1)) * quasiEDiam d (cellOf A 1 x) ≤
      ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 1)) * quasiEDiam d (cellOf A h x) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable,
      tsum_eq_zero_add' (f := fun j : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 1)) *
          quasiEDiam d (cellOf A (j + 1) x)) CompleteLattice.summable]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add]
    rw [← add_assoc]
    exact le_add_right le_rfl
  refine le_trans ?_ hsum01
  calc (3 : ℝ≥0∞) = 1 + 2 := by norm_num
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℝ) / 1)) * quasiEDiam d (cellOf A 0 x) +
          ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℝ) / 1)) * quasiEDiam d (cellOf A 1 x) := by
        refine add_le_add ?_ ?_
        · simpa only [zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using hdiam0
        · simp only [div_one, Real.rpow_one, ENNReal.ofReal_ofNat]
          simpa only [mul_one] using mul_le_mul_right hdiam1 2

/-- Sharpness witness for `gammaAlpha_add_le`: there exist genuine `1`-pseudometrics `d₁, d₂`
on `Fin 5` with `gammaAlpha (d₁ + d₂) 1 univ ≥ 3 > 2 ≥ gammaAlpha d₁ 1 univ + gammaAlpha d₂ 1 univ`,
showing that subadditivity of $\gamma_1$ fails without a multiplicative prefactor `> 1`. -/
theorem gammaAlpha_not_subadditive_fin5 :
    ∃ d₁ d₂ : Fin 5 → Fin 5 → ℝ,
      IsPseudoQuasiMetric d₁ 1 ∧ IsPseudoQuasiMetric d₂ 1 ∧
      gammaAlpha d₁ 1 (Set.univ : Set (Fin 5)) + gammaAlpha d₂ 1 (Set.univ : Set (Fin 5)) <
        gammaAlpha (fun x y ↦ d₁ x y + d₂ x y) 1 (Set.univ : Set (Fin 5)) := by
  let f₁ : Fin 5 → ℕ := fun i ↦ if i.val ≤ 1 then 0 else i.val
  let f₂ : Fin 5 → ℕ := fun i ↦ if i.val = 2 ∨ i.val = 3 then 2 else i.val
  let d₁ : Fin 5 → Fin 5 → ℝ := fun i j ↦ if f₁ i = f₁ j then 0 else 1
  let d₂ : Fin 5 → Fin 5 → ℝ := fun i j ↦ if f₂ i = f₂ j then 0 else 1
  have hd₁ : IsPseudoQuasiMetric d₁ 1 := isPseudoQuasiMetric_fiber_discrete f₁
  have hd₂ : IsPseudoQuasiMetric d₂ 1 := isPseudoQuasiMetric_fiber_discrete f₂
  have hf₁_card : (Finset.univ.image f₁).card ≤ 4 := by
    have hsub : Finset.univ.image f₁ ⊆ {0, 2, 3, 4} := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      dsimp only [f₁]
      have hi : i.val < 5 := i.isLt
      split_ifs <;> simp; omega
    exact (Finset.card_le_card hsub).trans (by decide)
  have hf₂_card : (Finset.univ.image f₂).card ≤ 4 := by
    have hsub : Finset.univ.image f₂ ⊆ {0, 1, 2, 4} := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      dsimp only [f₂]
      have hi : i.val < 5 := i.isLt
      split_ifs <;> simp; omega
    exact (Finset.card_le_card hsub).trans (by decide)
  have hg₁ : gammaAlpha d₁ 1 (Set.univ : Set (Fin 5)) ≤ 1 :=
    fiber_partition_gammaAlpha_le_one hf₁_card
      (fun x y ↦ by dsimp only [d₁]; split_ifs <;> norm_num)
      (fun x y h ↦ by simp [d₁, h])
  have hg₂ : gammaAlpha d₂ 1 (Set.univ : Set (Fin 5)) ≤ 1 :=
    fiber_partition_gammaAlpha_le_one hf₂_card
      (fun x y ↦ by dsimp only [d₂]; split_ifs <;> norm_num)
      (fun x y h ↦ by simp [d₂, h])
  have hsum_ge1 : ∀ x y : Fin 5, x ≠ y → 1 ≤ d₁ x y + d₂ x y := by
    intro x y hne
    have hne_val : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
    by_cases h1 : f₁ x = f₁ y
    · have h2 : f₂ x ≠ f₂ y := by
        dsimp only [f₁] at h1
        dsimp only [f₂]
        split_ifs at h1 ⊢ <;> omega
      dsimp only [d₁, d₂]
      simp [h1, h2]
    · dsimp only [d₁, d₂]
      split_ifs <;> norm_num
  have hge3 :
      3 ≤ ennrealGammaAlpha (fun x y ↦ d₁ x y + d₂ x y) 1 (Set.univ : Set (Fin 5)) :=
    three_le_ennrealGammaAlpha_fin5 hsum_ge1
  have hfin_sum :
      ennrealGammaAlpha (fun x y ↦ d₁ x y + d₂ x y) 1 (Set.univ : Set (Fin 5)) ≠ ⊤ :=
    (ennrealGammaAlpha_lt_top_of_finite Set.finite_univ fun x _ ↦ by
      rw [hd₁.self x, hd₂.self x, add_zero]).ne
  have hg3 : 3 ≤ gammaAlpha (fun x y ↦ d₁ x y + d₂ x y) 1 (Set.univ : Set (Fin 5)) := by
    rw [gammaAlpha_def]
    have h := ENNReal.toReal_mono hfin_sum hge3
    simpa using h
  exact ⟨d₁, d₂, hd₁, hd₂, by linarith⟩

/-- Sharpness witness for `dirksen_mixed_tail_chaining_integrable`: on `(ℝ, volume)` (which is
not a probability measure), the mixed-tail hypothesis holds vacuously via
`volume.real Set.univ = 0`, yet `sup_{v ∈ T} |Y v - Y o|` fails to be integrable. -/
theorem not_integrable_mixed_tail_of_infinite_measure :
    ∃ (T : Finset (Fin 2)) (hT : T.Nonempty) (o : Fin 2) (_ : o ∈ T)
      (r₁ r₂ : Fin 2 → Fin 2 → ℝ) (Y : Fin 2 → ℝ → ℝ),
      IsPseudoQuasiMetric r₁ 1 ∧ IsPseudoQuasiMetric r₂ 1 ∧
      (∀ v ∈ T, Measurable (Y v)) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z : ℝ, 0 ≤ z →
        (volume : Measure ℝ).real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤
          2 * Real.exp (-z)) ∧
      ¬ Integrable (fun ω ↦ T.sup' hT (fun v ↦ |Y v ω - Y o ω|)) (volume : Measure ℝ) := by
  let T : Finset (Fin 2) := Finset.univ
  have hT : T.Nonempty := ⟨0, Finset.mem_univ _⟩
  let r₁ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 1
  let r₂ : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 1
  let Y : Fin 2 → ℝ → ℝ := fun v _ ↦ if v = 0 then 0 else 1
  have hr₁ : IsPseudoQuasiMetric r₁ 1 :=
    ⟨le_rfl, fun u v ↦ by dsimp only [r₁]; split_ifs <;> norm_num,
      fun u ↦ by simp [r₁], fun u v ↦ by dsimp only [r₁]; simp [eq_comm],
      fun u v w ↦ by dsimp only [r₁]; split_ifs <;> simp_all⟩
  have htail : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z : ℝ, 0 ≤ z →
      (volume : Measure ℝ).real {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} ≤
        2 * Real.exp (-z) := by
    intro u _ v _ huv z _
    have hdiff : ∀ ω : ℝ, |Y v ω - Y u ω| = 1 := fun ω ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [Y]
    by_cases hle : Real.sqrt z * r₂ u v + z * r₁ u v ≤ 1
    · have huniv : {ω : ℝ | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} = Set.univ := by
        ext ω; simp [hdiff, hle]
      rw [huniv, measureReal_def, Real.volume_univ, ENNReal.toReal_top]
      positivity
    · have hempty : {ω : ℝ | Real.sqrt z * r₂ u v + z * r₁ u v ≤ |Y v ω - Y u ω|} = ∅ := by
        ext ω; simp [hdiff, hle]
      rw [hempty, measureReal_empty]
      positivity
  have hsup_eq : (fun ω : ℝ ↦ T.sup' hT (fun v ↦ |Y v ω - Y 0 ω|)) = fun _ ↦ (1 : ℝ) := by
    ext ω
    refine le_antisymm (Finset.sup'_le hT _ fun v _ ↦ by
      fin_cases v <;> simp [Y]) ?_
    calc (1 : ℝ) = |Y 1 ω - Y 0 ω| := by simp [Y]
      _ ≤ T.sup' hT (fun v ↦ |Y v ω - Y 0 ω|) :=
          Finset.le_sup' (f := fun v ↦ |Y v ω - Y 0 ω|) (Finset.mem_univ (1 : Fin 2))
  have hnot_int : ¬ Integrable (fun ω ↦ T.sup' hT (fun v ↦ |Y v ω - Y 0 ω|)) volume := by
    rw [hsup_eq]
    intro h
    have hinf := h.2
    rw [HasFiniteIntegral] at hinf
    simp at hinf
  exact ⟨T, hT, 0, Finset.mem_univ _, r₁, r₂, Y, hr₁, hr₁, fun _ _ ↦ measurable_const,
    htail, hnot_int⟩

end Witnesses

end ProbabilityTheory
