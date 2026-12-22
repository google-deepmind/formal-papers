module

public import PaperLib.Combinatorics.SetFamily.CancellativePairs

import PaperLib.InformationTheory.Entropy.BinaryMarkov
import Mathlib.Tactic.Positivity

/-!
# Exact Small-Dimension Cancellative Maxima, One-Sided Sharpness, and the Fang–Huang Bound

This module extends `PaperLib.Combinatorics.SetFamily.CancellativePairs` with proofs of:
1. One-sided left-cancellativity (`Finset.IsLeftCancellativePair`), exact evaluations of
   `Finset.maxCancellativePairProd n` for all `n ≤ 3` (`1`, `2`, `4`, `9`), verification of
   `4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n` for `n ≤ 3`, and a concrete left-cancellative witness on `Fin 2`
   exceeding `(9 / 4) ^ 2` (`4 ^ 2 * (#𝒞 * #𝒟) = 96 > 81 = 9 ^ 2`); and
2. The **Fang–Huang** sharp exponential upper bound
   (`Finset.fangHuang_four_pow_mul_card_mul_le_nine_pow`) establishing `4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n`
   (equivalently `#𝒞 * #𝒟 ≤ (9 / 4) ^ n`) for every cancellative pair `(𝒞, 𝒟)` of families of
   subsets of `Fin n` via uniform-marginal Sinkhorn scaling and the binary Markov-chain entropy
   inequality (`PaperLib.InformationTheory.Entropy.BinaryMarkov`), together with consequences for
   arbitrary finite ground types, families supported in an ambient subset `D`, the symmetric bound
   `#𝒞 ≤ (3 / 2) ^ |α|`, extremal sequences `Finset.maxCancellativePairProd` and
   `Finset.symmetricCancellativeMax`, and the Fekete growth rates `Finset.cancellativeGrowthRate`
   and `Finset.recoveringGrowthRate`.

## Main declarations

* **Small-dimension foundations and sharpness (`section SmallDimensionFoundations`)**:
  * `Finset.IsLeftCancellativePair`, `Finset.isLeftCancellativePair_def`,
    `Finset.isLeftCancellativePair_iff`, `Finset.IsCancellativePair.isLeftCancellativePair`:
    one-sided left-cancellative set-family pairs.
  * `Finset.maxCancellativePairProd_zero`, `Finset.maxCancellativePairProd_one`,
    `Finset.maxCancellativePairProd_two`, `Finset.maxCancellativePairProd_three`:
    exact small-dimension maxima `M_can(0) = 1`, `M_can(1) = 2`, `M_can(2) = 4`, `M_can(3) = 9`.
  * `Finset.four_pow_mul_card_mul_le_nine_pow_of_le_three`: small-dimension upper bound
    `4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n` for all `n ≤ 3`.
  * `Finset.exists_isLeftCancellativePair_four_pow_mul_gt_nine_pow`: hypothesis-sharpness witness
    on `Fin 2` satisfying `IsLeftCancellativePair 𝒞 𝒟`, `¬ IsCancellativePair 𝒞 𝒟`, and
    `9 ^ 2 < 4 ^ 2 * (#𝒞 * #𝒟)`.
* **Fang–Huang upper bound and corollaries (`section FangHuangBound`)**:
  * `Finset.fangHuang_four_pow_mul_card_mul_le_nine_pow`:
    `4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n` for every cancellative pair `(𝒞, 𝒟)` on `Fin n`.
  * `Finset.IsCancellativePair.four_pow_mul_card_mul_le_nine_pow`,
    `Finset.IsCancellativePair.card_mul_le_nine_div_four_pow`,
    `Finset.IsCancellativePair.four_pow_mul_card_mul_le_nine_pow_of_subset`,
    `Finset.IsCancellativePair.card_mul_le_nine_div_four_pow_of_subset`,
    `Finset.four_pow_mul_maxCancellativePairProd_le_nine_pow`,
    `Finset.maxCancellativePairProd_le_nine_div_four_pow`,
    `Finset.IsCancellativePair.card_le_three_halves_pow`,
    `Finset.symmetricCancellativeMax_le_three_halves_pow`,
    `Finset.cancellativeGrowthRate_le_nine_div_four`,
    `Finset.recoveringGrowthRate_le_nine_div_four`: finite ground-type bounds, subset-restriction
    bounds, symmetric family bounds, extremal product bounds, and growth-rate upper bounds.

## References

* Simone Costa, *An Improved Upper Bound for Recovering Pairs*, arXiv:2610.03851 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Left-cancellativity, exact `n ≤ 3` maxima, and one-sided sharpness -/

section SmallDimensionFoundations

section LeftCancellative

variable {α : Type*} [DecidableEq α] {𝒞 𝒟 : Finset (Finset α)}

/-- A pair `(𝒞, 𝒟)` of finite set families is **left-cancellative** if every `D ∈ 𝒟` acts
injectively on `𝒞` by union (`C₁ ∪ D = C₂ ∪ D → C₁ = C₂` for all `C₁, C₂ ∈ 𝒞` and `D ∈ 𝒟`). -/
def IsLeftCancellativePair (𝒞 𝒟 : Finset (Finset α)) : Prop :=
  ∀ ⦃C₁ C₂ : Finset α⦄, C₁ ∈ 𝒞 → C₂ ∈ 𝒞 → ∀ ⦃D : Finset α⦄, D ∈ 𝒟 →
    C₁ ∪ D = C₂ ∪ D → C₁ = C₂

/-- Definitional unfolding of `Finset.IsLeftCancellativePair`. -/
theorem isLeftCancellativePair_def (𝒞 𝒟 : Finset (Finset α)) :
    IsLeftCancellativePair 𝒞 𝒟 =
      (∀ ⦃C₁ C₂ : Finset α⦄, C₁ ∈ 𝒞 → C₂ ∈ 𝒞 → ∀ ⦃D : Finset α⦄, D ∈ 𝒟 →
        C₁ ∪ D = C₂ ∪ D → C₁ = C₂) := by rfl

/-- Characterization of `Finset.IsLeftCancellativePair`. -/
theorem isLeftCancellativePair_iff :
    IsLeftCancellativePair 𝒞 𝒟 ↔
      ∀ ⦃C₁ C₂ : Finset α⦄, C₁ ∈ 𝒞 → C₂ ∈ 𝒞 → ∀ ⦃D : Finset α⦄, D ∈ 𝒟 →
        C₁ ∪ D = C₂ ∪ D → C₁ = C₂ := by
  simp [isLeftCancellativePair_def]

/-- Every two-sided cancellative pair `(𝒞, 𝒟)` is left-cancellative. -/
theorem IsCancellativePair.isLeftCancellativePair (h : IsCancellativePair 𝒞 𝒟) :
    IsLeftCancellativePair 𝒞 𝒟 :=
  h.1

end LeftCancellative

private lemma card_finset_fin_le_two_pow' {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    #𝒜 ≤ 2 ^ n :=
  (card_le_univ 𝒜).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])

private lemma exists_nonempty_mem_of_not_subset_singleton_empty {α : Type*}
    {𝒜 : Finset (Finset α)} (h : ¬ 𝒜 ⊆ ({∅} : Finset (Finset α))) :
    ∃ A ∈ 𝒜, 1 ≤ #A := by
  classical
  obtain ⟨A, hA, hAne⟩ := not_subset.mp h
  exact ⟨A, hA, card_pos.mpr (ne_empty_iff_nonempty.mp (mem_singleton.not.mp hAne))⟩

private lemma card_le_pow_pred_of_two_le_card {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : IsCancellativePair 𝒜 ℬ) (hℬ : 2 ≤ #ℬ) : #𝒜 ≤ 2 ^ (n - 1) := by
  have hnotSub : ¬ ℬ ⊆ ({∅} : Finset (Finset (Fin n))) := fun hsub ↦ by
    have hle := (card_le_card hsub).trans (card_singleton (∅ : Finset (Fin n))).le
    omega
  obtain ⟨B, hB, hB_pos⟩ := exists_nonempty_mem_of_not_subset_singleton_empty hnotSub
  have hle := h.card_le_pow_sub_left hB
  rw [Fintype.card_fin] at hle
  exact hle.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma card_mul_le_two_pow_of_le_two {n : ℕ} (hn : n ≤ 2)
    {𝒞 𝒟 : Finset (Finset (Fin n))} (h : IsCancellativePair 𝒞 𝒟) : #𝒞 * #𝒟 ≤ 2 ^ n := by
  have h𝒞_le := card_finset_fin_le_two_pow' 𝒞
  have h𝒟_le := card_finset_fin_le_two_pow' 𝒟
  rcases n with _ | _ | _ | n
  · simp only [pow_zero] at h𝒞_le h𝒟_le ⊢
    exact Nat.mul_le_mul h𝒞_le h𝒟_le
  · rcases le_or_gt #𝒞 1 with hC1 | hC1
    · exact (Nat.mul_le_mul hC1 h𝒟_le).trans (by norm_num)
    · rcases le_or_gt #𝒟 1 with hD1 | hD1
      · exact (Nat.mul_le_mul h𝒞_le hD1).trans (by norm_num)
      · have hle := card_le_pow_pred_of_two_le_card h hD1
        norm_num at hle
        omega
  · rcases le_or_gt #𝒞 2 with hC2 | hC2
    · rcases le_or_gt #𝒟 2 with hD2 | hD2
      · exact (Nat.mul_le_mul hC2 hD2).trans (by norm_num)
      · rcases le_or_gt #𝒞 1 with hC1 | hC1
        · exact (Nat.mul_le_mul hC1 h𝒟_le).trans (by norm_num)
        · have hle := card_le_pow_pred_of_two_le_card h.symm hC1
          norm_num at hle
          omega
    · rcases le_or_gt #𝒟 1 with hD1 | hD1
      · exact (Nat.mul_le_mul h𝒞_le hD1).trans (by norm_num)
      · have hle := card_le_pow_pred_of_two_le_card h hD1
        norm_num at hle
        omega
  · omega

/-- Exact evaluation `maxCancellativePairProd 0 = 1`. -/
@[simp]
theorem maxCancellativePairProd_zero : maxCancellativePairProd 0 = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using maxCancellativePairProd_le_four_pow 0
  · exact (one_le_maxRecoveringPairProd 0).trans
      (maxRecoveringPairProd_le_maxCancellativePairProd 0)

/-- Exact evaluation `maxCancellativePairProd 1 = 2`. -/
@[simp]
theorem maxCancellativePairProd_one : maxCancellativePairProd 1 = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒞, 𝒟, h, hcard⟩ := exists_isCancellativePair_card_mul_eq 1
    exact hcard ▸ card_mul_le_two_pow_of_le_two (by decide) h
  · have h2 : 2 ≤ maxRecoveringPairProd 1 := by simpa using two_pow_le_maxRecoveringPairProd 1
    exact h2.trans (maxRecoveringPairProd_le_maxCancellativePairProd 1)

/-- Exact evaluation `maxCancellativePairProd 2 = 4`. -/
@[simp]
theorem maxCancellativePairProd_two : maxCancellativePairProd 2 = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒞, 𝒟, h, hcard⟩ := exists_isCancellativePair_card_mul_eq 2
    exact hcard ▸ card_mul_le_two_pow_of_le_two (by decide) h
  · have h4 : 4 ≤ maxRecoveringPairProd 2 := by simpa using two_pow_le_maxRecoveringPairProd 2
    exact h4.trans (maxRecoveringPairProd_le_maxCancellativePairProd 2)

private lemma notMem_of_empty_mem_of_singleton_mem {α : Type*} [DecidableEq α]
    {𝒞 𝒟 : Finset (Finset α)} (h : IsCancellativePair 𝒞 𝒟) (he : (∅ : Finset α) ∈ 𝒟)
    {x : α} (hx : ({x} : Finset α) ∈ 𝒟) {C : Finset α} (hC : C ∈ 𝒞) : x ∉ C := fun hxC ↦ by
  have hEq : C ∪ ∅ = C ∪ {x} := by
    rw [union_empty, union_eq_left.mpr (singleton_subset_iff.mpr hxC)]
  exact (singleton_nonempty x).ne_empty.symm (h.2 hC he hx hEq)

private lemma card_le_two_or_three_of_rank_one {𝒞 𝒟 : Finset (Finset (Fin 3))}
    (h : IsCancellativePair 𝒞 𝒟) (h𝒟_rank : ∀ D ∈ 𝒟, #D ≤ 1) (h𝒟3 : 3 ≤ #𝒟) :
    ((∅ : Finset (Fin 3)) ∈ 𝒟 ∧ #𝒞 ≤ 2) ∨ ((∅ : Finset (Fin 3)) ∉ 𝒟 ∧ #𝒟 = 3) := by
  by_cases he : (∅ : Finset (Fin 3)) ∈ 𝒟
  · left
    refine ⟨he, ?_⟩
    have hcard_er : 2 ≤ #(𝒟.erase ∅) := by
      rw [card_erase_of_mem he]
      omega
    obtain ⟨B₁, B₂, hB₁, hB₂, hBne⟩ := one_lt_card_iff.mp (by omega : 1 < #(𝒟.erase ∅))
    have hB₁_ne : B₁ ≠ ∅ := (mem_erase.mp hB₁).1
    have hB₂_ne : B₂ ≠ ∅ := (mem_erase.mp hB₂).1
    have hB₁_mem : B₁ ∈ 𝒟 := (mem_erase.mp hB₁).2
    have hB₂_mem : B₂ ∈ 𝒟 := (mem_erase.mp hB₂).2
    have hB₁_card : #B₁ = 1 :=
      le_antisymm (h𝒟_rank B₁ hB₁_mem) (card_pos.mpr (ne_empty_iff_nonempty.mp hB₁_ne))
    have hB₂_card : #B₂ = 1 :=
      le_antisymm (h𝒟_rank B₂ hB₂_mem) (card_pos.mpr (ne_empty_iff_nonempty.mp hB₂_ne))
    obtain ⟨i, rfl⟩ := card_eq_one.mp hB₁_card
    obtain ⟨j, rfl⟩ := card_eq_one.mp hB₂_card
    have hij : i ≠ j := fun hEq ↦ hBne (congrArg singleton hEq)
    have hsub : 𝒞 ⊆ ((univ : Finset (Fin 3)) \ {i, j}).powerset := fun C hC ↦ by
      rw [mem_powerset]
      intro x hxC
      rw [mem_sdiff]
      refine ⟨mem_univ x, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun hxi ↦ notMem_of_empty_mem_of_singleton_mem h he hB₁_mem hC (hxi ▸ hxC),
        fun hxj ↦ notMem_of_empty_mem_of_singleton_mem h he hB₂_mem hC (hxj ▸ hxC)⟩
    have hcard_sdiff : #((univ : Finset (Fin 3)) \ {i, j}) = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
    calc #𝒞 ≤ #(((univ : Finset (Fin 3)) \ {i, j}).powerset) := card_le_card hsub
      _ = 2 ^ #((univ : Finset (Fin 3)) \ {i, j}) := card_powerset _
      _ = 2 := by rw [hcard_sdiff]; norm_num
  · right
    refine ⟨he, ?_⟩
    have hsub : 𝒟 ⊆ singletonsFinThree := fun D hD ↦ by
      have hDne : D ≠ ∅ := fun h0 ↦ he (h0 ▸ hD)
      have hD1 : #D = 1 :=
        le_antisymm (h𝒟_rank D hD) (card_pos.mpr (ne_empty_iff_nonempty.mp hDne))
      obtain ⟨x, rfl⟩ := card_eq_one.mp hD1
      fin_cases x <;> simp [singletonsFinThree_def]
    have hle : #𝒟 ≤ 3 := (card_le_card hsub).trans_eq card_singletonsFinThree
    omega

private lemma card_mul_le_nine_fin_three {𝒞 𝒟 : Finset (Finset (Fin 3))}
    (h : IsCancellativePair 𝒞 𝒟) : #𝒞 * #𝒟 ≤ 9 := by
  have h𝒞8 : #𝒞 ≤ 8 := by simpa using card_finset_fin_le_two_pow' 𝒞
  have h𝒟8 : #𝒟 ≤ 8 := by simpa using card_finset_fin_le_two_pow' 𝒟
  by_cases hC_sub : 𝒞 ⊆ ({∅} : Finset (Finset (Fin 3)))
  · have h𝒞1 : #𝒞 ≤ 1 := (card_le_card hC_sub).trans_eq (card_singleton _)
    calc #𝒞 * #𝒟 ≤ 1 * 8 := Nat.mul_le_mul h𝒞1 h𝒟8
      _ ≤ 9 := by norm_num
  by_cases hD_sub : 𝒟 ⊆ ({∅} : Finset (Finset (Fin 3)))
  · have h𝒟1 : #𝒟 ≤ 1 := (card_le_card hD_sub).trans_eq (card_singleton _)
    calc #𝒞 * #𝒟 ≤ 8 * 1 := Nat.mul_le_mul h𝒞8 h𝒟1
      _ ≤ 9 := by norm_num
  obtain ⟨C₀, hC₀, hC₀_pos⟩ := exists_nonempty_mem_of_not_subset_singleton_empty hC_sub
  obtain ⟨D₀, hD₀, hD₀_pos⟩ := exists_nonempty_mem_of_not_subset_singleton_empty hD_sub
  have h𝒟4 : #𝒟 ≤ 4 := by
    have hle := h.card_le_pow_sub hC₀
    rw [Fintype.card_fin] at hle
    exact hle.trans ((Nat.pow_le_pow_right (by norm_num) (j := 2) (by omega)).trans (by norm_num))
  have h𝒞4 : #𝒞 ≤ 4 := by
    have hle := h.card_le_pow_sub_left hD₀
    rw [Fintype.card_fin] at hle
    exact hle.trans ((Nat.pow_le_pow_right (by norm_num) (j := 2) (by omega)).trans (by norm_num))
  by_cases hC_ge2 : ∃ C ∈ 𝒞, 2 ≤ #C
  · obtain ⟨C, hC, hC2⟩ := hC_ge2
    have h𝒟2 : #𝒟 ≤ 2 := by
      have hle := h.card_le_pow_sub hC
      rw [Fintype.card_fin] at hle
      exact hle.trans ((Nat.pow_le_pow_right (by norm_num) (j := 1) (by omega)).trans (by norm_num))
    calc #𝒞 * #𝒟 ≤ 4 * 2 := Nat.mul_le_mul h𝒞4 h𝒟2
      _ ≤ 9 := by norm_num
  by_cases hD_ge2 : ∃ D ∈ 𝒟, 2 ≤ #D
  · obtain ⟨D, hD, hD2⟩ := hD_ge2
    have h𝒞2 : #𝒞 ≤ 2 := by
      have hle := h.card_le_pow_sub_left hD
      rw [Fintype.card_fin] at hle
      exact hle.trans ((Nat.pow_le_pow_right (by norm_num) (j := 1) (by omega)).trans (by norm_num))
    calc #𝒞 * #𝒟 ≤ 2 * 4 := Nat.mul_le_mul h𝒞2 h𝒟4
      _ ≤ 9 := by norm_num
  push Not at hC_ge2 hD_ge2
  have h𝒞_rank : ∀ C ∈ 𝒞, #C ≤ 1 := fun C hC ↦ Nat.lt_succ_iff.mp (hC_ge2 C hC)
  have h𝒟_rank : ∀ D ∈ 𝒟, #D ≤ 1 := fun D hD ↦ Nat.lt_succ_iff.mp (hD_ge2 D hD)
  rcases lt_or_ge #𝒟 3 with h𝒟_lt3 | h𝒟_ge3
  · have h𝒟2 : #𝒟 ≤ 2 := by omega
    calc #𝒞 * #𝒟 ≤ 4 * 2 := Nat.mul_le_mul h𝒞4 h𝒟2
      _ ≤ 9 := by norm_num
  · rcases card_le_two_or_three_of_rank_one h h𝒟_rank h𝒟_ge3 with ⟨_, h𝒞2⟩ | ⟨_, h𝒟3⟩
    · calc #𝒞 * #𝒟 ≤ 2 * 4 := Nat.mul_le_mul h𝒞2 h𝒟4
        _ ≤ 9 := by norm_num
    · rcases lt_or_ge #𝒞 3 with h𝒞_lt3 | h𝒞_ge3
      · rw [h𝒟3]; omega
      · rcases card_le_two_or_three_of_rank_one h.symm h𝒞_rank h𝒞_ge3 with ⟨_, h𝒟2⟩ | ⟨_, h𝒞3⟩
        · omega
        · rw [h𝒞3, h𝒟3]

/-- Exact evaluation `maxCancellativePairProd 3 = 9`. -/
@[simp]
theorem maxCancellativePairProd_three : maxCancellativePairProd 3 = 9 := by
  refine le_antisymm ?_ nine_le_maxCancellativePairProd_three
  obtain ⟨𝒞, 𝒟, h, hcard⟩ := exists_isCancellativePair_card_mul_eq 3
  exact hcard ▸ card_mul_le_nine_fin_three h

/-- **Small-dimension Fang–Huang bound (`n ≤ 3`)**: for every `n ≤ 3` and every cancellative pair
`(𝒞, 𝒟)` of families of subsets of `Fin n`, `4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n`. -/
theorem four_pow_mul_card_mul_le_nine_pow_of_le_three {n : ℕ} (hn : n ≤ 3)
    {𝒞 𝒟 : Finset (Finset (Fin n))} (h : IsCancellativePair 𝒞 𝒟) :
    4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n := by
  have hle := card_mul_le_maxCancellativePairProd h
  rcases n with _ | _ | _ | _ | n
  · rw [maxCancellativePairProd_zero] at hle; omega
  · rw [maxCancellativePairProd_one] at hle; omega
  · rw [maxCancellativePairProd_two] at hle; omega
  · rw [maxCancellativePairProd_three] at hle; omega
  · omega

/-- **Necessity of two-sided cancellativity on `Fin 2`**: the families `𝒞 = {{0}, {1}}` and
`𝒟 = {∅, {0}, {1}}` on `Fin 2` form a left-cancellative pair that is not two-sided cancellative
and satisfies `9 ^ 2 < 4 ^ 2 * (#𝒞 * #𝒟)` (`81 < 96`, i.e. `#𝒞 * #𝒟 = 6 > (9 / 4) ^ 2`). -/
theorem exists_isLeftCancellativePair_four_pow_mul_gt_nine_pow :
    ∃ 𝒞 𝒟 : Finset (Finset (Fin 2)),
      IsLeftCancellativePair 𝒞 𝒟 ∧ ¬ IsCancellativePair 𝒞 𝒟 ∧ 9 ^ 2 < 4 ^ 2 * (#𝒞 * #𝒟) := by
  let 𝒞 : Finset (Finset (Fin 2)) := {{0}, {1}}
  let 𝒟 : Finset (Finset (Fin 2)) := {∅, {0}, {1}}
  refine ⟨𝒞, 𝒟, ?_, ?_, ?_⟩
  · intro C₁ C₂ hC₁ hC₂ D hD hEq
    simp only [𝒞, 𝒟, mem_insert, mem_singleton] at hC₁ hC₂ hD
    rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
    · rfl
    · rcases hD with rfl | rfl | rfl
      · exact absurd hEq (by decide)
      · exact absurd hEq (by decide)
      · exact absurd hEq (by decide)
    · rcases hD with rfl | rfl | rfl
      · exact absurd hEq (by decide)
      · exact absurd hEq (by decide)
      · exact absurd hEq (by decide)
    · rfl
  · intro hcan
    have h0C : ({0} : Finset (Fin 2)) ∈ 𝒞 := by simp [𝒞]
    have heD : (∅ : Finset (Fin 2)) ∈ 𝒟 := by simp [𝒟]
    have h0D : ({0} : Finset (Fin 2)) ∈ 𝒟 := by simp [𝒟]
    have hEq : ({0} : Finset (Fin 2)) ∪ ∅ = {0} ∪ {0} := by simp
    exact (singleton_nonempty (0 : Fin 2)).ne_empty.symm (hcan.2 h0C heD h0D hEq)
  · have hcard𝒞 : #𝒞 = 2 := by decide
    have hcard𝒟 : #𝒟 = 3 := by decide
    rw [hcard𝒞, hcard𝒟]
    norm_num

end SmallDimensionFoundations

/-! ### 2. Sinkhorn-Markov coupling and the Fang–Huang upper bound -/

section SinkhornCoupling

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

private noncomputable def bitWeight (u m : Fin 2) : ℝ :=
  if u = 1 then (if m = 1 then 1 else 0) else (if m = 1 then 1 / 3 else 2 / 3)

private lemma bitWeight_nonneg (u m : Fin 2) : 0 ≤ bitWeight u m := by
  fin_cases u <;> fin_cases m <;> norm_num [bitWeight]

private lemma sum_bitWeight (u : Fin 2) : ∑ m : Fin 2, bitWeight u m = 1 := by
  fin_cases u <;> simp [Fin.sum_univ_two, bitWeight]; norm_num

private lemma sum_prod_bitWeight {n : ℕ} (u : Fin n → Fin 2) :
    ∑ c : Fin n → Fin 2, ∏ i : Fin n, bitWeight (u i) (c i) = 1 := by
  rw [← Fintype.prod_sum]
  simp_rw [sum_bitWeight, Finset.prod_const_one]

private def uBit {m k n : ℕ} (A : Fin m → Finset (Fin n)) (B : Fin k → Finset (Fin n))
    (a : Fin m) (b : Fin k) (i : Fin n) : Fin 2 :=
  if i ∈ A a ∪ B b then 1 else 0

private lemma uBit_comm {m k n : ℕ} (A : Fin m → Finset (Fin n)) (B : Fin k → Finset (Fin n))
    (a : Fin m) (b : Fin k) : uBit B A b a = uBit A B a b := by
  funext i
  simp [uBit, Finset.union_comm]

private noncomputable def jointMass {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (ω : Fin m × Fin k × (Fin n → Fin 2)) : ℝ :=
  (3 : ℝ)⁻¹ ^ #(A ω.1 ∪ B ω.2.1) * r ω.1 * s ω.2.1 *
    ∏ i : Fin n, bitWeight (uBit A B ω.1 ω.2.1 i) (ω.2.2 i)

private lemma jointMass_nonneg {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (ω : Fin m × Fin k × (Fin n → Fin 2)) :
    0 ≤ jointMass A B r s ω := by
  refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hr ω.1)) (hs ω.2.1)) ?_
  exact Finset.prod_nonneg fun i _ ↦ bitWeight_nonneg _ _

private lemma sum_jointMass_snd {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ) (a : Fin m) (b : Fin k) :
    ∑ c : Fin n → Fin 2, jointMass A B r s (a, b, c) =
      (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b := by
  simp only [jointMass, ← Finset.mul_sum, sum_prod_bitWeight, mul_one]

private lemma sum_jointMass_eq_one {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    ∑ ω : Fin m × Fin k × (Fin n → Fin 2), jointMass A B r s ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, sum_jointMass_snd]
  exact hsum

private noncomputable def jointPMF {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    PMF (Fin m × Fin k × (Fin n → Fin 2)) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (jointMass A B r s ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ jointMass_nonneg A B r s hr hs ω,
      sum_jointMass_eq_one A B r s hsum, ENNReal.ofReal_one])

private noncomputable def jointMeasure {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    Measure (Fin m × Fin k × (Fin n → Fin 2)) :=
  (jointPMF A B r s hr hs hsum).toMeasure

private noncomputable instance instIsProbabilityMeasure_jointMeasure {m k n : ℕ}
    (A : Fin m → Finset (Fin n)) (B : Fin k → Finset (Fin n))
    (r : Fin m → ℝ) (s : Fin k → ℝ) (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    IsProbabilityMeasure (jointMeasure A B r s hr hs hsum) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma jointMeasure_apply {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1)
    (S : Set (Fin m × Fin k × (Fin n → Fin 2))) :
    jointMeasure A B r s hr hs hsum S =
      ENNReal.ofReal (∑ ω, S.indicator (jointMass A B r s) ω) := by
  rw [jointMeasure, PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
      Set.indicator_nonneg (fun _ _ ↦ jointMass_nonneg A B r s hr hs _) ω]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ S <;> simp [jointPMF, hω]

private lemma jointMeasure_real_apply {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1)
    (S : Set (Fin m × Fin k × (Fin n → Fin 2))) :
    (jointMeasure A B r s hr hs hsum).real S = ∑ ω, S.indicator (jointMass A B r s) ω := by
  rw [Measure.real, jointMeasure_apply, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun ω _ ↦
    Set.indicator_nonneg (fun _ _ ↦ jointMass_nonneg A B r s hr hs _) ω

private noncomputable def indFamily {m n : ℕ} (A : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (a : Fin m) (c : Fin n → Fin 2) : ℝ :=
  r a * ∏ i : Fin n, if i ∈ A a → c i = 1 then (1 : ℝ) else 0

private noncomputable def baseWeight {n : ℕ} (c : Fin n → Fin 2) : ℝ :=
  ∏ i : Fin n, if c i = 1 then (1 / 3 : ℝ) else 2 / 3

private lemma jointMass_factor {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (a : Fin m) (b : Fin k) (c : Fin n → Fin 2) :
    jointMass A B r s (a, b, c) = indFamily A r a c * indFamily B s b c * baseWeight c := by
  have hpow : (3 : ℝ)⁻¹ ^ #(A a ∪ B b) =
      ∏ i : Fin n, if i ∈ A a ∪ B b then (3 : ℝ)⁻¹ else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2; ext i; simp
  have hpt : ∀ i : Fin n,
      (if i ∈ A a ∪ B b then (3 : ℝ)⁻¹ else 1) * bitWeight (uBit A B a b i) (c i) =
      (if i ∈ A a → c i = 1 then (1 : ℝ) else 0) * (if i ∈ B b → c i = 1 then (1 : ℝ) else 0) *
        (if c i = 1 then (1 / 3 : ℝ) else 2 / 3) := fun i ↦ by
    have hci : c i = 0 ∨ c i = 1 := by
      have hlt : (c i).val = 0 ∨ (c i).val = 1 := by omega
      rcases hlt with h | h <;> [left; right] <;> exact Fin.ext h
    by_cases hiA : i ∈ A a <;> by_cases hiB : i ∈ B b <;> rcases hci with hci | hci <;>
      simp [uBit, bitWeight, hiA, hiB, hci]
  have hprod : (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * ∏ i : Fin n, bitWeight (uBit A B a b i) (c i) =
      (∏ i : Fin n, if i ∈ A a → c i = 1 then (1 : ℝ) else 0) *
      (∏ i : Fin n, if i ∈ B b → c i = 1 then (1 : ℝ) else 0) * baseWeight c := by
    rw [hpow, ← Finset.prod_mul_distrib]
    simp_rw [hpt, Finset.prod_mul_distrib, baseWeight]
  dsimp only [jointMass, indFamily]
  calc (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b *
        ∏ i : Fin n, bitWeight (uBit A B a b i) (c i)
      = r a * s b * ((3 : ℝ)⁻¹ ^ #(A a ∪ B b) *
          ∏ i : Fin n, bitWeight (uBit A B a b i) (c i)) := by ring
    _ = r a * s b * ((∏ i : Fin n, if i ∈ A a → c i = 1 then (1 : ℝ) else 0) *
          (∏ i : Fin n, if i ∈ B b → c i = 1 then (1 : ℝ) else 0) * baseWeight c) := by
        rw [hprod]
    _ = _ := by ring

private lemma condMutualInfo_X_Y_M_eq_zero {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    condMutualInfoRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2)
      (jointMeasure A B r s hr hs hsum) = 0 := by
  let P := jointMeasure A B r s hr hs hsum
  rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  intro a b c
  have h1 : P.real ((fun ω ↦ ω.1) ⁻¹' {a} ∩ ((fun ω ↦ ω.2.1) ⁻¹' {b} ∩
      (fun ω ↦ ω.2.2) ⁻¹' {c})) = indFamily A r a c * indFamily B s b c * baseWeight c := by
    rw [jointMeasure_real_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun b' _ ↦
      Finset.sum_eq_zero fun c' _ ↦ by simp [Set.indicator, ha']) (by simp),
      Finset.sum_eq_single b (fun b' _ hb' ↦ Finset.sum_eq_zero fun c' _ ↦ by
        simp [Set.indicator, hb']) (by simp),
      Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [Set.indicator, hc']) (by simp)]
    simp [Set.indicator, jointMass_factor]
  have h2 : P.real ((fun ω ↦ ω.1) ⁻¹' {a} ∩ (fun ω ↦ ω.2.2) ⁻¹' {c}) =
      indFamily A r a c * (∑ b' : Fin k, indFamily B s b' c) * baseWeight c := by
    rw [jointMeasure_real_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun b' _ ↦
      Finset.sum_eq_zero fun c' _ ↦ by simp [Set.indicator, ha']) (by simp)]
    have hinner : ∀ b' : Fin k,
        ∑ c' : Fin n → Fin 2, ((fun ω ↦ ω.1) ⁻¹' {a} ∩ (fun ω ↦ ω.2.2) ⁻¹' {c}).indicator
          (jointMass A B r s) (a, b', c') =
        indFamily A r a c * indFamily B s b' c * baseWeight c := fun b' ↦ by
      rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [Set.indicator, hc']) (by simp)]
      simp [Set.indicator, jointMass_factor]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  have h3 : P.real ((fun ω ↦ ω.2.1) ⁻¹' {b} ∩ (fun ω ↦ ω.2.2) ⁻¹' {c}) =
      (∑ a' : Fin m, indFamily A r a' c) * indFamily B s b c * baseWeight c := by
    rw [jointMeasure_real_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ a' : Fin m,
        ∑ b' : Fin k, ∑ c' : Fin n → Fin 2,
          ((fun ω ↦ ω.2.1) ⁻¹' {b} ∩ (fun ω ↦ ω.2.2) ⁻¹' {c}).indicator
            (jointMass A B r s) (a', b', c') =
        indFamily A r a' c * indFamily B s b c * baseWeight c := fun a' ↦ by
      rw [Finset.sum_eq_single b (fun b' _ hb' ↦ Finset.sum_eq_zero fun c' _ ↦ by
        simp [Set.indicator, hb']) (by simp),
        Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [Set.indicator, hc']) (by simp)]
      simp [Set.indicator, jointMass_factor]
    simp_rw [hinner, ← Finset.sum_mul]
  have h4 : P.real ((fun ω ↦ ω.2.2) ⁻¹' {c}) =
      (∑ a' : Fin m, indFamily A r a' c) * (∑ b' : Fin k, indFamily B s b' c) * baseWeight c := by
    rw [jointMeasure_real_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ a' : Fin m, ∀ b' : Fin k,
        ∑ c' : Fin n → Fin 2, ((fun ω ↦ ω.2.2) ⁻¹' {c}).indicator
          (jointMass A B r s) (a', b', c') =
        indFamily A r a' c * indFamily B s b' c * baseWeight c := fun a' b' ↦ by
      rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [Set.indicator, hc']) (by simp)]
      simp [Set.indicator, jointMass_factor]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h1, h2, h3, h4]
  ring

private def coordSplitEquiv {n : ℕ} (i : Fin n) :
    {c : Fin n → Fin 2 // c i = 0} × Fin 2 ≃ (Fin n → Fin 2) where
  toFun p := Function.update p.1.val i p.2
  invFun c := (⟨Function.update c i 0, Function.update_self i 0 c⟩, c i)
  left_inv p := by
    ext1
    · ext1; simp [p.1.property]
    · simp
  right_inv c := by simp

private lemma jointMeasure_inter_coord_eq {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1)
    (i : Fin n) (u_val m_val : Fin 2)
    (S : Set (Fin m × Fin k × (Fin n → Fin 2)))
    (hS_indep : ∀ a b c v, (a, b, Function.update c i v) ∈ S ↔ (a, b, c) ∈ S)
    (hS_u : ∀ ω ∈ S, uBit A B ω.1 ω.2.1 i = u_val) :
    jointMeasure A B r s hr hs hsum ((fun ω ↦ ω.2.2 i) ⁻¹' {m_val} ∩ S) =
      ENNReal.ofReal (bitWeight u_val m_val) * jointMeasure A B r s hr hs hsum S := by
  rw [jointMeasure_apply, jointMeasure_apply, ← ENNReal.ofReal_mul (bitWeight_nonneg _ _)]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let rest (c₀ : {c : Fin n → Fin 2 // c i = 0}) : ℝ :=
    (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b *
      ∏ j ∈ Finset.univ.erase i, bitWeight (uBit A B a b j) (c₀.val j)
  have hmass_split : ∀ (c₀ : {c : Fin n → Fin 2 // c i = 0}) (v : Fin 2),
      jointMass A B r s (a, b, Function.update c₀.val i v) =
        bitWeight (uBit A B a b i) v * rest c₀ := fun c₀ v ↦ by
    dsimp only [jointMass, rest]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have hcong :
        ∏ j ∈ Finset.univ.erase i, bitWeight (uBit A B a b j) (Function.update c₀.val i v j) =
        ∏ j ∈ Finset.univ.erase i, bitWeight (uBit A B a b j) (c₀.val j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcong]; ring
  have hlhs : ∑ c : Fin n → Fin 2,
      ((fun ω ↦ ω.2.2 i) ⁻¹' {m_val} ∩ S).indicator (jointMass A B r s) (a, b, c) =
      bitWeight u_val m_val * ∑ c₀ : {c : Fin n → Fin 2 // c i = 0},
        S.indicator (fun _ ↦ rest c₀) (a, b, c₀.val) := by
    rw [← (coordSplitEquiv i).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    rw [Finset.sum_eq_single m_val (fun v _ hv ↦ by
      simp [coordSplitEquiv, Set.indicator, hv]) (by simp)]
    simp only [coordSplitEquiv, Equiv.coe_fn_mk]
    by_cases hmem : (a, b, c₀.val) ∈ S
    · have hmem' : (a, b, Function.update c₀.val i m_val) ∈
          (fun ω : Fin m × Fin k × (Fin n → Fin 2) ↦ ω.2.2 i) ⁻¹' {m_val} ∩ S :=
        ⟨by simp, (hS_indep a b c₀.val m_val).2 hmem⟩
      have hu : uBit A B a b i = u_val := hS_u (a, b, c₀.val) hmem
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, hmass_split, hu]
    · have hmem' : (a, b, Function.update c₀.val i m_val) ∉
          (fun ω : Fin m × Fin k × (Fin n → Fin 2) ↦ ω.2.2 i) ⁻¹' {m_val} ∩ S :=
        fun h ↦ hmem ((hS_indep a b c₀.val m_val).1 h.2)
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, mul_zero]
  have hrhs : ∑ c : Fin n → Fin 2, S.indicator (jointMass A B r s) (a, b, c) =
      ∑ c₀ : {c : Fin n → Fin 2 // c i = 0}, S.indicator (fun _ ↦ rest c₀) (a, b, c₀.val) := by
    rw [← (coordSplitEquiv i).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    simp only [coordSplitEquiv, Equiv.coe_fn_mk]
    by_cases hmem : (a, b, c₀.val) ∈ S
    · have hmem' : ∀ v : Fin 2, (a, b, Function.update c₀.val i v) ∈ S := fun v ↦
        (hS_indep a b c₀.val v).2 hmem
      have hu : uBit A B a b i = u_val := hS_u (a, b, c₀.val) hmem
      have hterm : ∀ v : Fin 2,
          S.indicator (jointMass A B r s) (a, b, Function.update c₀.val i v) =
          bitWeight u_val v * rest c₀ := fun v ↦ by
        rw [Set.indicator_of_mem (hmem' v), hmass_split, hu]
      simp_rw [hterm, ← Finset.sum_mul, sum_bitWeight, one_mul, Set.indicator_of_mem hmem]
    · have hmem' : ∀ v : Fin 2, (a, b, Function.update c₀.val i v) ∉ S := fun v h ↦
        hmem ((hS_indep a b c₀.val v).1 h)
      have hterm : ∀ v : Fin 2,
          S.indicator (jointMass A B r s) (a, b, Function.update c₀.val i v) = 0 := fun v ↦
        Set.indicator_of_notMem (hmem' v) _
      simp_rw [hterm, Finset.sum_const_zero, Set.indicator_of_notMem hmem]
  rw [hlhs, hrhs]

private lemma cond_coord_eq {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1)
    (i : Fin n) (u_val m_val : Fin 2)
    (S : Set (Fin m × Fin k × (Fin n → Fin 2)))
    (hS_indep : ∀ a b c v, (a, b, Function.update c i v) ∈ S ↔ (a, b, c) ∈ S)
    (hS_u : ∀ ω ∈ S, uBit A B ω.1 ω.2.1 i = u_val)
    (hS_ne : jointMeasure A B r s hr hs hsum S ≠ 0) :
    (jointMeasure A B r s hr hs hsum)[(fun ω ↦ ω.2.2 i) ⁻¹' {m_val} | S] =
      ENNReal.ofReal (bitWeight u_val m_val) := by
  let P := jointMeasure A B r s hr hs hsum
  change P[ (fun ω ↦ ω.2.2 i) ⁻¹' {m_val} | S ] = _
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, Set.inter_comm,
    jointMeasure_inter_coord_eq A B r s hr hs hsum i u_val m_val S hS_indep hS_u,
    mul_left_comm, ENNReal.inv_mul_cancel hS_ne (measure_ne_top P S), mul_one]

private lemma markov_bound_left {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    let P := jointMeasure A B r s hr hs hsum
    shannonEntropyRVTwo (fun ω ↦ ω.2.2) P -
      condEntropyRVTwo (fun ω ↦ ω.2.2) (fun ω ↦ ω.1) P +
      condEntropyRVTwo (fun ω ↦ uBit A B ω.1 ω.2.1) (fun ω ↦ (ω.1, ω.2.2)) P ≤
      (n : ℝ) * Real.logb 2 (3 / 2) := by
  intro P
  have hM_sub := shannonEntropyRVTwo_pi_fin_le_sum (P := P) (M := fun ω ↦ ω.2.2)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hMX_eq := condEntropyRVTwo_pi_fin (P := P) (M := fun ω ↦ ω.2.2) (X := fun ω ↦ ω.1)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) Measurable.of_discrete.aemeasurable
  have hU_sub := condEntropyRVTwo_pi_fin_le_sum (P := P)
    (U := fun ω ↦ uBit A B ω.1 ω.2.1) (M := fun ω ↦ ω.2.2) (X := fun ω ↦ ω.1)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    Measurable.of_discrete.aemeasurable
  have hcoord : ∀ i : Fin n,
      shannonEntropyRVTwo (fun ω ↦ ω.2.2 i) P -
        condEntropyRVTwo (fun ω ↦ ω.2.2 i)
          (fun ω ↦ (ω.1, fun j : Fin i.val ↦ ω.2.2 ⟨j.val, j.isLt.trans i.isLt⟩)) P +
        condEntropyRVTwo (fun ω ↦ uBit A B ω.1 ω.2.1 i)
          (fun ω ↦ ((ω.1, fun j : Fin i.val ↦ ω.2.2 ⟨j.val, j.isLt.trans i.isLt⟩), ω.2.2 i)) P ≤
        Real.logb 2 (3 / 2) := fun i ↦ by
    let Mi : Fin m × Fin k × (Fin n → Fin 2) → Fin 2 := fun ω ↦ ω.2.2 i
    let Ui : Fin m × Fin k × (Fin n → Fin 2) → Fin 2 := fun ω ↦ uBit A B ω.1 ω.2.1 i
    let Ri : Fin m × Fin k × (Fin n → Fin 2) → Fin m × (Fin i.val → Fin 2) :=
      fun ω ↦ (ω.1, fun j : Fin i.val ↦ ω.2.2 ⟨j.val, j.isLt.trans i.isLt⟩)
    have hU_cond : ∀ (u_val m_val : Fin 2), P (Ui ⁻¹' {u_val}) ≠ 0 →
        P[Mi ⁻¹' {m_val} | Ui ⁻¹' {u_val}] = ENNReal.ofReal (bitWeight u_val m_val) :=
      fun u_val m_val hne ↦ cond_coord_eq A B r s hr hs hsum i u_val m_val (Ui ⁻¹' {u_val})
        (fun _ _ _ _ ↦ Iff.rfl) (fun _ hω ↦ hω) hne
    refine entropy_ineq_markov_binary (P := P) (M := Mi) (U := Ui) (R := Ri)
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete ?_ ?_ ?_
    · intro hne
      simpa [bitWeight] using hU_cond 1 1 hne
    · intro hne
      rw [hU_cond 0 1 hne]
      simp [bitWeight, ENNReal.ofReal_inv_of_pos]
    · intro m_val u_val r_val hne
      have hU_ne : P (Ui ⁻¹' {u_val}) ≠ 0 := fun h0 ↦
        hne (measure_mono_null Set.inter_subset_left h0)
      have hR_indep : ∀ a b c v,
          (a, b, Function.update c i v) ∈ Ui ⁻¹' {u_val} ∩ Ri ⁻¹' {r_val} ↔
          (a, b, c) ∈ Ui ⁻¹' {u_val} ∩ Ri ⁻¹' {r_val} := fun a b c v ↦ by
        have hRi : Ri (a, b, Function.update c i v) = Ri (a, b, c) := by
          ext1
          · rfl
          · funext j
            have hne : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n) ≠ i := fun hji ↦
              Nat.ne_of_lt j.isLt (congrArg Fin.val hji)
            exact Function.update_of_ne hne v c
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hRi]
        rfl
      rw [cond_coord_eq A B r s hr hs hsum i u_val m_val (Ui ⁻¹' {u_val} ∩ Ri ⁻¹' {r_val})
        hR_indep (fun _ hω ↦ hω.1) hne, hU_cond u_val m_val hU_ne]
  have hsum_le :
      (∑ i : Fin n, shannonEntropyRVTwo (fun ω ↦ ω.2.2 i) P) -
      (∑ i : Fin n, condEntropyRVTwo (fun ω ↦ ω.2.2 i)
        (fun ω ↦ (ω.1, fun j : Fin i.val ↦ ω.2.2 ⟨j.val, j.isLt.trans i.isLt⟩)) P) +
      (∑ i : Fin n, condEntropyRVTwo (fun ω ↦ uBit A B ω.1 ω.2.1 i)
        (fun ω ↦ ((ω.1, fun j : Fin i.val ↦ ω.2.2 ⟨j.val, j.isLt.trans i.isLt⟩), ω.2.2 i)) P) ≤
      (n : ℝ) * Real.logb 2 (3 / 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, Real.logb 2 (3 / 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * Real.logb 2 (3 / 2) := by simp
  linarith

private def swapOmegaEquiv (m k n : ℕ) :
    (Fin m × Fin k × (Fin n → Fin 2)) ≃ᵐ (Fin k × Fin m × (Fin n → Fin 2)) where
  toFun ω := (ω.2.1, ω.1, ω.2.2)
  invFun ω := (ω.2.1, ω.1, ω.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private lemma jointMeasure_map_swap {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1)
    (hsum' : ∑ b : Fin k, ∑ a : Fin m, (3 : ℝ)⁻¹ ^ #(B b ∪ A a) * s b * r a = 1) :
    (jointMeasure A B r s hr hs hsum).map (swapOmegaEquiv m k n) =
      jointMeasure B A s r hs hr hsum' := by
  rw [jointMeasure, jointMeasure, PMF.toMeasure_map (swapOmegaEquiv m k n)
    (jointPMF A B r s hr hs hsum) Measurable.of_discrete]
  congr 1
  ext ⟨b, a, c⟩
  rw [PMF.map_apply, tsum_eq_single (a, b, c) fun ω hω ↦ by
    have hne : (b, a, c) ≠ swapOmegaEquiv m k n ω := fun h ↦ hω <| by
      rcases ω with ⟨a', b', c'⟩
      simp only [swapOmegaEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Prod.mk.injEq] at h
      exact Prod.ext h.2.1.symm (Prod.ext h.1.symm h.2.2.symm)
    simp [hne]]
  simp only [swapOmegaEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ↓reduceIte, jointPMF,
    PMF.ofFintype_apply]
  congr 1
  simp only [jointMass, Finset.union_comm (B b) (A a), uBit_comm]
  ring

private lemma markov_bound_right {m k n : ℕ} (A : Fin m → Finset (Fin n))
    (B : Fin k → Finset (Fin n)) (r : Fin m → ℝ) (s : Fin k → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    let P := jointMeasure A B r s hr hs hsum
    shannonEntropyRVTwo (fun ω ↦ ω.2.2) P -
      condEntropyRVTwo (fun ω ↦ ω.2.2) (fun ω ↦ ω.2.1) P +
      condEntropyRVTwo (fun ω ↦ uBit A B ω.1 ω.2.1) (fun ω ↦ (ω.2.1, ω.2.2)) P ≤
      (n : ℝ) * Real.logb 2 (3 / 2) := by
  intro P
  have hsum' : ∑ b : Fin k, ∑ a : Fin m, (3 : ℝ)⁻¹ ^ #(B b ∪ A a) * s b * r a = 1 := by
    rw [Finset.sum_comm, ← hsum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.union_comm]; ring
  let e := swapOmegaEquiv m k n
  let Q := jointMeasure B A s r hs hr hsum'
  have hmap : P.map e = Q := jointMeasure_map_swap A B r s hr hs hsum hsum'
  have h1 : shannonEntropyRVTwo (fun ω ↦ ω.2.2) P = shannonEntropyRVTwo (fun ω ↦ ω.2.2) Q := by
    rw [shannonEntropyRVTwo_def, shannonEntropyRVTwo_def, shannonEntropyRVReal_def,
      shannonEntropyRVReal_def, ← hmap, Measure.map_map Measurable.of_discrete e.measurable]
    rfl
  have h2 : condEntropyRVTwo (fun ω ↦ ω.2.2) (fun ω ↦ ω.2.1) P =
      condEntropyRVTwo (fun ω ↦ ω.2.2) (fun ω ↦ ω.1) Q := by
    rw [condEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVReal_def, condEntropyRVReal_def,
      ← hmap, Measure.map_map Measurable.of_discrete e.measurable]
    rfl
  have h3 : condEntropyRVTwo (fun ω ↦ uBit A B ω.1 ω.2.1) (fun ω ↦ (ω.2.1, ω.2.2)) P =
      condEntropyRVTwo (fun ω ↦ uBit B A ω.1 ω.2.1) (fun ω ↦ (ω.1, ω.2.2)) Q := by
    rw [condEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVReal_def, condEntropyRVReal_def,
      ← hmap, Measure.map_map Measurable.of_discrete e.measurable]
    have hfun : (fun ω ↦ (uBit A B ω.1 ω.2.1, (ω.2.1, ω.2.2))) =
        (fun ω ↦ (uBit B A ω.1 ω.2.1, (ω.1, ω.2.2))) ∘ e := by
      funext ⟨a, b, c⟩
      exact Prod.ext (uBit_comm A B a b).symm rfl
    rw [hfun]
  rw [h1, h2, h3]
  exact markov_bound_left B A s r hs hr hsum'

private lemma condEntropyRVTwo_eq_of_det {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {Y : Ω → α} {U : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : Measurable Y) (hU : Measurable U) (hZ : Measurable Z)
    (hYU : ∀ ω₁ ω₂, Y ω₁ = Y ω₂ → Z ω₁ = Z ω₂ → U ω₁ = U ω₂)
    (hUY : ∀ ω₁ ω₂, U ω₁ = U ω₂ → Z ω₁ = Z ω₂ → Y ω₁ = Y ω₂) :
    condEntropyRVTwo Y Z P = condEntropyRVTwo U Z P := by
  have h1 := condEntropyRVTwo_prod_left (P := P) hU.aemeasurable hY.aemeasurable hZ.aemeasurable
  have h2 := condEntropyRVTwo_prod_left (P := P) hY.aemeasurable hU.aemeasurable hZ.aemeasurable
  have hswap : condEntropyRVTwo (fun ω ↦ (U ω, Y ω)) Z P =
      condEntropyRVTwo (fun ω ↦ (Y ω, U ω)) Z P := by
    rw [condEntropyRVTwo_def, condEntropyRVTwo_def]
    congr 1
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, U ω)) Z P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hY.prodMk hU).aemeasurable hZ.aemeasurable
  have hz1 : condEntropyRVTwo U (fun ω ↦ (Y ω, Z ω)) P = 0 :=
    condEntropyRVTwo_eq_zero_of_det hU.aemeasurable (hY.prodMk hZ).aemeasurable fun ω₁ ω₂ h ↦
      hYU ω₁ ω₂ (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hz2 : condEntropyRVTwo Y (fun ω ↦ (U ω, Z ω)) P = 0 :=
    condEntropyRVTwo_eq_zero_of_det hY.aemeasurable (hU.prodMk hZ).aemeasurable fun ω₁ ω₂ h ↦
      hUY ω₁ ω₂ (congrArg Prod.fst h) (congrArg Prod.snd h)
  linarith

private lemma shannonEntropyRVTwo_fst_eq_logb {m k n : ℕ} (hm : 0 < m)
    (A : Fin m → Finset (Fin n)) (B : Fin k → Finset (Fin n))
    (r : Fin m → ℝ) (s : Fin k → ℝ) (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hrow : ∀ a, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = (m : ℝ)⁻¹)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    shannonEntropyRVTwo (fun ω ↦ ω.1) (jointMeasure A B r s hr hs hsum) = Real.logb 2 m := by
  have hunif : ∀ a : Fin m,
      ((jointMeasure A B r s hr hs hsum).map (fun ω ↦ ω.1)) {a} =
        (Fintype.card (Fin m) : ℝ≥0∞)⁻¹ := fun a ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
      jointMeasure_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun p _ ↦ by
      simp [Set.indicator, ha']) (by simp)]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∑ b : Fin k, ∑ c : Fin n → Fin 2,
        ((fun ω : Fin m × Fin k × (Fin n → Fin 2) ↦ ω.1) ⁻¹' {a}).indicator
          (jointMass A B r s) (a, b, c) = (m : ℝ)⁻¹ := by
      simpa [Set.indicator, sum_jointMass_snd] using hrow a
    rw [hinner, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm), ENNReal.ofReal_natCast,
      Fintype.card_fin]
  simpa [Fintype.card_fin] using shannonEntropyRVTwo_eq_logb_card_of_uniform hunif

private lemma shannonEntropyRVTwo_snd_eq_logb {m k n : ℕ} (hk : 0 < k)
    (A : Fin m → Finset (Fin n)) (B : Fin k → Finset (Fin n))
    (r : Fin m → ℝ) (s : Fin k → ℝ) (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hcol : ∀ b, ∑ a : Fin m, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = (k : ℝ)⁻¹)
    (hsum : ∑ a : Fin m, ∑ b : Fin k, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1) :
    shannonEntropyRVTwo (fun ω ↦ ω.2.1) (jointMeasure A B r s hr hs hsum) = Real.logb 2 k := by
  have hunif : ∀ b : Fin k,
      ((jointMeasure A B r s hr hs hsum).map (fun ω ↦ ω.2.1)) {b} =
        (Fintype.card (Fin k) : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
      jointMeasure_apply, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin m,
        ∑ p : Fin k × (Fin n → Fin 2),
          ((fun ω : Fin m × Fin k × (Fin n → Fin 2) ↦ ω.2.1) ⁻¹' {b}).indicator
            (jointMass A B r s) (a, p) =
          (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b := fun a ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b (fun b' _ hb' ↦
        Finset.sum_eq_zero fun c _ ↦ by simp [Set.indicator, hb']) (by simp)]
      simpa [Set.indicator] using sum_jointMass_snd A B r s a b
    simp_rw [hinner, hcol b]
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hk), ENNReal.ofReal_natCast, Fintype.card_fin]
  simpa [Fintype.card_fin] using shannonEntropyRVTwo_eq_logb_card_of_uniform hunif

private lemma card_mul_le_nine_div_four_pow_fin {n : ℕ}
    {𝒞 𝒟 : Finset (Finset (Fin n))} (h : IsCancellativePair 𝒞 𝒟) :
    (#𝒞 : ℝ) * (#𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ n := by
  by_cases h𝒞 : 𝒞 = ∅
  · subst h𝒞; simp only [card_empty, CharP.cast_eq_zero, zero_mul]; positivity
  by_cases h𝒟 : 𝒟 = ∅
  · subst h𝒟; simp only [card_empty, CharP.cast_eq_zero, mul_zero]; positivity
  have hm : 0 < #𝒞 := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h𝒞)
  have hk : 0 < #𝒟 := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h𝒟)
  have hne𝒞 : Nonempty (Fin #𝒞) := Fin.pos_iff_nonempty.mp hm
  have hne𝒟 : Nonempty (Fin #𝒟) := Fin.pos_iff_nonempty.mp hk
  let eA : Fin #𝒞 ≃ ↥𝒞 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒞)).symm
  let eB : Fin #𝒟 ≃ ↥𝒟 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒟)).symm
  let A : Fin #𝒞 → Finset (Fin n) := fun a ↦ (eA a).val
  let B : Fin #𝒟 → Finset (Fin n) := fun b ↦ (eB b).val
  have hA_inj : Function.Injective A := Subtype.val_injective.comp eA.injective
  have hB_inj : Function.Injective B := Subtype.val_injective.comp eB.injective
  obtain ⟨r, s, hr, hs, hrow, hcol⟩ :=
    Matrix.sinkhorn_uniform_marginals (fun a b ↦ (3 : ℝ)⁻¹ ^ #(A a ∪ B b))
      (fun _ _ ↦ by positivity)
  simp only [Fintype.card_fin] at hrow hcol
  have hr_nn : ∀ a, 0 ≤ r a := fun a ↦ (hr a).le
  have hs_nn : ∀ b, 0 ≤ s b := fun b ↦ (hs b).le
  have hsum : ∑ a : Fin #𝒞, ∑ b : Fin #𝒟, (3 : ℝ)⁻¹ ^ #(A a ∪ B b) * r a * s b = 1 := by
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
  let P := jointMeasure A B r s hr_nn hs_nn hsum
  let X : Fin #𝒞 × Fin #𝒟 × (Fin n → Fin 2) → Fin #𝒞 := fun ω ↦ ω.1
  let Y : Fin #𝒞 × Fin #𝒟 × (Fin n → Fin 2) → Fin #𝒟 := fun ω ↦ ω.2.1
  let M : Fin #𝒞 × Fin #𝒟 × (Fin n → Fin 2) → (Fin n → Fin 2) := fun ω ↦ ω.2.2
  let U : Fin #𝒞 × Fin #𝒟 × (Fin n → Fin 2) → (Fin n → Fin 2) := fun ω ↦ uBit A B ω.1 ω.2.1
  have hHX : shannonEntropyRVTwo X P = Real.logb 2 #𝒞 :=
    shannonEntropyRVTwo_fst_eq_logb hm A B r s hr_nn hs_nn hrow hsum
  have hHY : shannonEntropyRVTwo Y P = Real.logb 2 #𝒟 :=
    shannonEntropyRVTwo_snd_eq_logb hk A B r s hr_nn hs_nn hcol hsum
  have hCI : condEntropyRVTwo (fun ω ↦ (X ω, Y ω)) M P =
      condEntropyRVTwo X M P + condEntropyRVTwo Y M P :=
    condEntropyRVTwo_prod_eq_add_of_condMutualInfo_eq_zero
      (condMutualInfo_X_Y_M_eq_zero A B r s hr_nn hs_nn hsum)
  have hU_eq_union : ∀ ω₁ ω₂, U ω₁ = U ω₂ → A (X ω₁) ∪ B (Y ω₁) = A (X ω₂) ∪ B (Y ω₂) := by
    intro ω₁ ω₂ hU
    ext i
    have hi := congrFun hU i
    dsimp only [U, uBit] at hi
    by_cases h1 : i ∈ A (X ω₁) ∪ B (Y ω₁) <;> by_cases h2 : i ∈ A (X ω₂) ∪ B (Y ω₂)
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exfalso
      have h1' : i ∈ A ω₁.1 ∪ B ω₁.2.1 := h1
      have h2' : i ∉ A ω₂.1 ∪ B ω₂.2.1 := h2
      simp only [h1', ↓reduceIte, h2'] at hi
      exact absurd hi (by decide)
    · exfalso
      have h1' : i ∉ A ω₁.1 ∪ B ω₁.2.1 := h1
      have h2' : i ∈ A ω₂.1 ∪ B ω₂.2.1 := h2
      simp only [h1', ↓reduceIte, h2'] at hi
      exact absurd hi (by decide)
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  have hY_eq_U : condEntropyRVTwo Y (fun ω ↦ (X ω, M ω)) P =
      condEntropyRVTwo U (fun ω ↦ (X ω, M ω)) P := by
    refine condEntropyRVTwo_eq_of_det Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete (fun ω₁ ω₂ hY hXM ↦ ?_) (fun ω₁ ω₂ hU hXM ↦ ?_)
    · have hX : ω₁.1 = ω₂.1 := (Prod.mk.inj hXM).1
      have hY' : ω₁.2.1 = ω₂.2.1 := hY
      dsimp only [U]; rw [hX, hY']
    · have hX : X ω₁ = X ω₂ := (Prod.mk.inj hXM).1
      have hunion := hU_eq_union ω₁ ω₂ hU
      rw [hX] at hunion
      exact hB_inj (h.2 (eA (X ω₂)).property (eB (Y ω₁)).property (eB (Y ω₂)).property hunion)
  have hX_eq_U : condEntropyRVTwo X (fun ω ↦ (Y ω, M ω)) P =
      condEntropyRVTwo U (fun ω ↦ (Y ω, M ω)) P := by
    refine condEntropyRVTwo_eq_of_det Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete (fun ω₁ ω₂ hX hYM ↦ ?_) (fun ω₁ ω₂ hU hYM ↦ ?_)
    · have hY : ω₁.2.1 = ω₂.2.1 := (Prod.mk.inj hYM).1
      have hX' : ω₁.1 = ω₂.1 := hX
      dsimp only [U]; rw [hX', hY]
    · have hY : Y ω₁ = Y ω₂ := (Prod.mk.inj hYM).1
      have hunion := hU_eq_union ω₁ ω₂ hU
      rw [hY] at hunion
      exact hA_inj (h.1 (eA (X ω₁)).property (eA (X ω₂)).property (eB (Y ω₂)).property hunion)
  have hboundX : shannonEntropyRVTwo M P - condEntropyRVTwo M X P +
      condEntropyRVTwo U (fun ω ↦ (X ω, M ω)) P ≤ (n : ℝ) * Real.logb 2 (3 / 2) :=
    markov_bound_left A B r s hr_nn hs_nn hsum
  have hboundY : shannonEntropyRVTwo M P - condEntropyRVTwo M Y P +
      condEntropyRVTwo U (fun ω ↦ (Y ω, M ω)) P ≤ (n : ℝ) * Real.logb 2 (3 / 2) :=
    markov_bound_right A B r s hr_nn hs_nn hsum
  have hchain_XY := condEntropyRVTwo_prod_left (P := P) (U := X) (V := Y) (W := M)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hchain_YX := condEntropyRVTwo_prod_left (P := P) (U := Y) (V := X) (W := M)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hswap_XY : condEntropyRVTwo (fun ω ↦ (Y ω, X ω)) M P =
      condEntropyRVTwo (fun ω ↦ (X ω, Y ω)) M P := by
    rw [condEntropyRVTwo_def, condEntropyRVTwo_def]
    congr 1
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, Y ω)) M P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hXM_l := shannonEntropyRVTwo_prod_eq_left (P := P) (U := X) (V := M)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hXM_r := shannonEntropyRVTwo_prod_eq_right (P := P) (U := X) (V := M)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hYM_l := shannonEntropyRVTwo_prod_eq_left (P := P) (U := Y) (V := M)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hYM_r := shannonEntropyRVTwo_prod_eq_right (P := P) (U := Y) (V := M)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hlogb_sum : Real.logb 2 (#𝒞 : ℝ) + Real.logb 2 (#𝒟 : ℝ) ≤
      2 * ((n : ℝ) * Real.logb 2 (3 / 2)) := by
    linarith
  have hlog_lhs : Real.logb 2 (#𝒞 : ℝ) + Real.logb 2 (#𝒟 : ℝ) =
      Real.logb 2 ((#𝒞 : ℝ) * (#𝒟 : ℝ)) :=
    (Real.logb_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hk.ne')).symm
  have hlog_rhs : 2 * ((n : ℝ) * Real.logb 2 (3 / 2)) = Real.logb 2 ((9 / 4 : ℝ) ^ n) := by
    rw [Real.logb_pow, show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    push_cast; ring
  rw [hlog_lhs, hlog_rhs, Real.logb, Real.logb,
    div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)] at hlogb_sum
  exact (Real.log_le_log_iff (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hk))
    (by positivity)).mp hlogb_sum

end SinkhornCoupling

section FangHuangBound

/-- **Fang–Huang Upper Bound for Cancellative Pairs**: for every `n : ℕ` and every cancellative
pair `(𝒞, 𝒟)` of families of subsets of `Fin n`, `4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n` (equivalently
`#𝒞 * #𝒟 ≤ (9 / 4) ^ n`). -/
theorem fangHuang_four_pow_mul_card_mul_le_nine_pow {n : ℕ}
    {𝒞 𝒟 : Finset (Finset (Fin n))} (h : IsCancellativePair 𝒞 𝒟) :
    4 ^ n * (#𝒞 * #𝒟) ≤ 9 ^ n := by
  have hreal := card_mul_le_nine_div_four_pow_fin h
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hreal h4pos.le
  rw [div_pow, mul_div_cancel₀ _ h4pos.ne'] at hmul
  exact_mod_cast hmul

/-- **Fang–Huang bound on an arbitrary finite ground type `α`**: every cancellative pair `(𝒞, 𝒟)`
of families of subsets of `α` satisfies `4 ^ Fintype.card α * (#𝒞 * #𝒟) ≤ 9 ^ Fintype.card α`. -/
theorem IsCancellativePair.four_pow_mul_card_mul_le_nine_pow {α : Type*} [Fintype α]
    [DecidableEq α] {𝒞 𝒟 : Finset (Finset α)} (h : IsCancellativePair 𝒞 𝒟) :
    4 ^ Fintype.card α * (#𝒞 * #𝒟) ≤ 9 ^ Fintype.card α := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  simpa [card_map] using fangHuang_four_pow_mul_card_mul_le_nine_pow (h.map_equiv e)

/-- Real-valued **Fang–Huang bound on an arbitrary finite ground type `α`**: every cancellative
pair `(𝒞, 𝒟)` on `α` satisfies `(#𝒞 * #𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ Fintype.card α`. -/
theorem IsCancellativePair.card_mul_le_nine_div_four_pow {α : Type*} [Fintype α] [DecidableEq α]
    {𝒞 𝒟 : Finset (Finset α)} (h : IsCancellativePair 𝒞 𝒟) :
    (#𝒞 * #𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ Fintype.card α := by
  have hnat : (4 : ℝ) ^ Fintype.card α * (#𝒞 * #𝒟 : ℝ) ≤ (9 : ℝ) ^ Fintype.card α := by
    exact_mod_cast h.four_pow_mul_card_mul_le_nine_pow
  rw [div_pow]
  exact (le_div_iff₀' (by positivity)).mpr hnat

private lemma subtype_injOn_of_subset {α : Type*} [DecidableEq α] {D : Finset α}
    {ℱ : Finset (Finset α)} (hℱ : ∀ A ∈ ℱ, A ⊆ D) :
    Set.InjOn (fun A : Finset α ↦ A.subtype (· ∈ D)) ℱ := fun A₁ hA₁ A₂ hA₂ hEq ↦ by
  ext x
  by_cases hx : x ∈ D
  · have hmem := Finset.ext_iff.mp hEq ⟨x, hx⟩
    simpa [mem_subtype] using hmem
  · exact iff_of_false (fun hx₁ ↦ hx (hℱ A₁ hA₁ hx₁)) (fun hx₂ ↦ hx (hℱ A₂ hA₂ hx₂))

private lemma isCancellativePair_image_subtype {α : Type*} [DecidableEq α] {D : Finset α}
    {𝒞 𝒟 : Finset (Finset α)} (h : IsCancellativePair 𝒞 𝒟)
    (h𝒞 : ∀ C ∈ 𝒞, C ⊆ D) (h𝒟 : ∀ B ∈ 𝒟, B ⊆ D) :
    IsCancellativePair (𝒞.image fun C ↦ C.subtype (· ∈ D))
      (𝒟.image fun B ↦ B.subtype (· ∈ D)) := by
  have hunion : ∀ X Y : Finset α,
      X.subtype (· ∈ D) ∪ Y.subtype (· ∈ D) = (X ∪ Y).subtype (· ∈ D) := fun X Y ↦ by
    ext ⟨x, hx⟩
    simp [mem_subtype]
  rw [isCancellativePair_iff]
  simp only [mem_image]
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨C₁, hC₁, rfl⟩ ⟨C₂, hC₂, rfl⟩ _ ⟨B, hB, rfl⟩ hEq
    rw [hunion, hunion] at hEq
    have hsub₁ : C₁ ∪ B ⊆ D := union_subset (h𝒞 C₁ hC₁) (h𝒟 B hB)
    have hsub₂ : C₂ ∪ B ⊆ D := union_subset (h𝒞 C₂ hC₂) (h𝒟 B hB)
    have hunion_eq : C₁ ∪ B = C₂ ∪ B :=
      subtype_injOn_of_subset (ℱ := {C₁ ∪ B, C₂ ∪ B})
        (by intro A hA; simp only [mem_insert, mem_singleton] at hA; rcases hA with rfl | rfl <;>
          assumption)
        (by simp) (by simp) hEq
    exact congrArg (fun C : Finset α ↦ C.subtype (· ∈ D)) (h.1 hC₁ hC₂ hB hunion_eq)
  · rintro _ ⟨C, hC, rfl⟩ _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ hEq
    rw [hunion, hunion] at hEq
    have hsub₁ : C ∪ B₁ ⊆ D := union_subset (h𝒞 C hC) (h𝒟 B₁ hB₁)
    have hsub₂ : C ∪ B₂ ⊆ D := union_subset (h𝒞 C hC) (h𝒟 B₂ hB₂)
    have hunion_eq : C ∪ B₁ = C ∪ B₂ :=
      subtype_injOn_of_subset (ℱ := {C ∪ B₁, C ∪ B₂})
        (by intro A hA; simp only [mem_insert, mem_singleton] at hA; rcases hA with rfl | rfl <;>
          assumption)
        (by simp) (by simp) hEq
    exact congrArg (fun B : Finset α ↦ B.subtype (· ∈ D)) (h.2 hC hB₁ hB₂ hunion_eq)

/-- **Subset-restricted Fang–Huang bound**: if `(𝒞, 𝒟)` is a cancellative pair of finite set
families on an arbitrary type `α` and every member of `𝒞` and `𝒟` is contained in `D : Finset α`,
then `4 ^ #D * (#𝒞 * #𝒟) ≤ 9 ^ #D`. -/
theorem IsCancellativePair.four_pow_mul_card_mul_le_nine_pow_of_subset {α : Type*} [DecidableEq α]
    {D : Finset α} {𝒞 𝒟 : Finset (Finset α)} (h : IsCancellativePair 𝒞 𝒟)
    (h𝒞 : ∀ C ∈ 𝒞, C ⊆ D) (h𝒟 : ∀ B ∈ 𝒟, B ⊆ D) :
    4 ^ #D * (#𝒞 * #𝒟) ≤ 9 ^ #D := by
  have hsub := isCancellativePair_image_subtype h h𝒞 h𝒟
  have hbound := hsub.four_pow_mul_card_mul_le_nine_pow
  rwa [Fintype.card_coe, card_image_of_injOn (subtype_injOn_of_subset h𝒞),
    card_image_of_injOn (subtype_injOn_of_subset h𝒟)] at hbound

/-- Real-valued **subset-restricted Fang–Huang bound**: if `(𝒞, 𝒟)` is a cancellative pair on an
arbitrary type `α` supported inside `D : Finset α`, then `(#𝒞 * #𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ #D`. -/
theorem IsCancellativePair.card_mul_le_nine_div_four_pow_of_subset {α : Type*} [DecidableEq α]
    {D : Finset α} {𝒞 𝒟 : Finset (Finset α)} (h : IsCancellativePair 𝒞 𝒟)
    (h𝒞 : ∀ C ∈ 𝒞, C ⊆ D) (h𝒟 : ∀ B ∈ 𝒟, B ⊆ D) :
    (#𝒞 * #𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ #D := by
  have hnat : (4 : ℝ) ^ #D * (#𝒞 * #𝒟 : ℝ) ≤ (9 : ℝ) ^ #D := by
    exact_mod_cast h.four_pow_mul_card_mul_le_nine_pow_of_subset h𝒞 h𝒟
  rw [div_pow]
  exact (le_div_iff₀' (by positivity)).mpr hnat

/-- Extremal integer **Fang–Huang bound**: `4 ^ n * maxCancellativePairProd n ≤ 9 ^ n` for every
`n : ℕ`. -/
theorem four_pow_mul_maxCancellativePairProd_le_nine_pow (n : ℕ) :
    4 ^ n * maxCancellativePairProd n ≤ 9 ^ n := by
  obtain ⟨𝒞, 𝒟, h, hcard⟩ := exists_isCancellativePair_card_mul_eq n
  exact hcard ▸ fangHuang_four_pow_mul_card_mul_le_nine_pow h

/-- Extremal real **Fang–Huang bound**: `(maxCancellativePairProd n : ℝ) ≤ (9 / 4 : ℝ) ^ n` for
every `n : ℕ`. -/
theorem maxCancellativePairProd_le_nine_div_four_pow (n : ℕ) :
    (maxCancellativePairProd n : ℝ) ≤ (9 / 4 : ℝ) ^ n := by
  obtain ⟨𝒞, 𝒟, h, hcard⟩ := exists_isCancellativePair_card_mul_eq n
  have hreal := h.card_mul_le_nine_div_four_pow
  rw [Fintype.card_fin] at hreal
  exact (by exact_mod_cast hcard.symm :
    (maxCancellativePairProd n : ℝ) = (#𝒞 * #𝒟 : ℝ)).trans_le hreal

/-- **Symmetric cancellative bound**: every symmetric cancellative family `(𝒞, 𝒞)` on a finite
ground type `α` satisfies `(#𝒞 : ℝ) ≤ (3 / 2 : ℝ) ^ Fintype.card α`. -/
theorem IsCancellativePair.card_le_three_halves_pow {α : Type*} [Fintype α] [DecidableEq α]
    {𝒞 : Finset (Finset α)} (h : IsCancellativePair 𝒞 𝒞) :
    (#𝒞 : ℝ) ≤ (3 / 2 : ℝ) ^ Fintype.card α := by
  have hmul := h.card_mul_le_nine_div_four_pow
  have hsq : (#𝒞 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) ^ Fintype.card α) ^ 2 := by
    have hrhs : ((3 / 2 : ℝ) ^ Fintype.card α) ^ 2 = (9 / 4 : ℝ) ^ Fintype.card α := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [sq, hrhs]
    exact hmul
  have h32_nn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ Fintype.card α := by positivity
  nlinarith

/-- Symmetric extremal bound: `(symmetricCancellativeMax n : ℝ) ≤ (3 / 2) ^ n`. -/
theorem symmetricCancellativeMax_le_three_halves_pow (n : ℕ) :
    (symmetricCancellativeMax n : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
  obtain ⟨𝒞, h, hcard⟩ := exists_isCancellativePair_self_card_eq n
  rw [← hcard]
  simpa only [Fintype.card_fin] using h.card_le_three_halves_pow

/-- **Cancellative Fekete growth-rate bound**: `cancellativeGrowthRate ≤ 9 / 4`. -/
theorem cancellativeGrowthRate_le_nine_div_four : cancellativeGrowthRate ≤ 9 / 4 := by
  rw [cancellativeGrowthRate_def]
  refine ciSup_le fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hpow : (maxCancellativePairProd n : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) ≤
      ((9 / 4 : ℝ) ^ (n : ℕ)) ^ (((n : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (maxCancellativePairProd_le_nine_div_four_pow n)
      (inv_nonneg.mpr hn_pos.le)
  rwa [← Real.rpow_natCast (9 / 4 : ℝ) (n : ℕ), ← Real.rpow_mul (by norm_num),
    mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hpow

/-- **Recovering Fekete growth-rate bound**: `recoveringGrowthRate ≤ 9 / 4`. -/
theorem recoveringGrowthRate_le_nine_div_four : recoveringGrowthRate ≤ 9 / 4 :=
  recoveringGrowthRate_le_cancellativeGrowthRate.trans cancellativeGrowthRate_le_nine_div_four

end FangHuangBound

end Finset

end
