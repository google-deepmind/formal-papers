module

public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

/-!
# Thresholded Low-Energy Subsets and Additive–Multiplicative Sidon Conjectures

This module introduces `Finset.maxLowMulEnergyCardWith` ($t_{*,K}(A)$) and
`Finset.maxLowAddEnergyCardWith` ($t_{+,K}(A)$), measuring the largest subset `B ⊆ A` whose
multiplicative or additive energy satisfies `(Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2` or
`(E[B] : ℝ) < K * (#B : ℝ) ^ 2` for a real threshold `K`. Setting `K = 2` recovers
`Finset.maxLowMulEnergyCard` and `Finset.maxLowAddEnergyCard`, thresholds `K ≤ 1` vanish, and
thresholds `K ≥ 2` dominate the maximum Sidon subset cardinalities.

In `namespace Real`, we formulate the canonical additive–multiplicative Sidon and low-energy
subset conjectures on finite subsets of `ℝ` due to Klurman and Pohoata (2021) and Rudnev,
Shkredov, and Stevens (2020), together with the parameterized low-energy subset and Balog–Wooley
(2017) energy-partition predicates and their structural implications under standard Lean axioms.

## Main declarations

* `Finset.maxLowMulEnergyCardWith`, `Finset.maxLowAddEnergyCardWith`: thresholded maximum
  low-energy subset cardinalities and their extremal, monotonicity, and regime API.
* `Finset.maxLowMulEnergyCardWith_two`, `Finset.maxLowAddEnergyCardWith_two`,
  `Finset.maxMulSidonCard_le_maxLowMulEnergyCardWith`,
  `Finset.maxAddSidonCard_le_maxLowAddEnergyCardWith`: specialization at `K = 2` and Sidon bounds.
* `Real.KlurmanPohoataSidonConjecture`, `Real.StrongKlurmanPohoataSidonConjecture`,
  `Real.KlurmanPohoataDoublingConjecture`,
  `Real.StrongKlurmanPohoataSidonConjecture.klurmanPohoataSidonConjecture`: Sidon conjectures.
* `Real.LowEnergySubsetBound`, `Real.RudnevShkredovStevensEnergyConjecture`,
  `Real.BalogWooleyPartitionBound`, `Real.LowEnergySubsetBound.mono`,
  `Real.BalogWooleyPartitionBound.lowEnergySubsetBound`, `Real.balogWooleyPartitionBound_zero`,
  `Real.lowEnergySubsetBound_three`: low-energy subset and partition predicates and relations.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise Combinatorics.Additive

namespace Finset

/-! ### 1. Thresholded Maximum Low-Energy Subset Cardinality -/

section ThresholdLowEnergy

variable {α : Type*} [Mul α] [DecidableEq α]

/-- The maximum cardinality of a subset `B ⊆ A` whose multiplicative energy satisfies
`(Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2` for a real threshold `K`. -/
@[to_additive /-- The maximum cardinality of a subset `B ⊆ A` whose additive energy satisfies
`(E[B] : ℝ) < K * (#B : ℝ) ^ 2` for a real threshold `K`. -/]
noncomputable def maxLowMulEnergyCardWith (K : ℝ) (A : Finset α) : ℕ :=
  sSup { n : ℕ | ∃ B ⊆ A, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = n }

/-- Definitional equality unfolding `Finset.maxLowMulEnergyCardWith`. -/
@[to_additive /-- Definitional equality unfolding `Finset.maxLowAddEnergyCardWith`. -/]
theorem maxLowMulEnergyCardWith_def (K : ℝ) (A : Finset α) :
    maxLowMulEnergyCardWith K A =
      sSup { n : ℕ | ∃ B ⊆ A, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = n } := by
  rw [maxLowMulEnergyCardWith]

@[to_additive]
private lemma mulEnergy_singleton_eq_one (a : α) : Eₘ[({a} : Finset α)] = 1 := by
  apply le_antisymm
  · rw [mulEnergy_eq_card_filter]
    exact (card_filter_le _ _).trans_eq (by simp)
  · simpa using (le_mulEnergy_self (s := ({a} : Finset α)))

@[to_additive]
private lemma lowMulEnergyCardWithSet_bddAbove (K : ℝ) (A : Finset α) :
    BddAbove { n : ℕ | ∃ B ⊆ A, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = n } :=
  ⟨#A, by rintro n ⟨B, hBA, _, rfl⟩; exact card_le_card hBA⟩

@[to_additive lowAddEnergyCardWithSet_nonempty_of_one_lt]
private lemma lowMulEnergyCardWithSet_nonempty_of_one_lt {K : ℝ} (hK : 1 < K) {A : Finset α}
    (hA : A.Nonempty) :
    { n : ℕ | ∃ B ⊆ A, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = n }.Nonempty := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨1, {a}, singleton_subset_iff.mpr ha, ?_, card_singleton a⟩
  simpa [mulEnergy_singleton_eq_one] using hK

/-- Every finite subset `A` satisfies `A.maxLowMulEnergyCardWith K ≤ #A` for all `K : ℝ`. -/
@[to_additive
/-- Every finite subset `A` satisfies `A.maxLowAddEnergyCardWith K ≤ #A` for all `K : ℝ`. -/]
theorem maxLowMulEnergyCardWith_le_card (K : ℝ) (A : Finset α) :
    maxLowMulEnergyCardWith K A ≤ #A := by
  rw [maxLowMulEnergyCardWith_def]
  rcases { n : ℕ | ∃ B ⊆ A, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = n }.eq_empty_or_nonempty with
    hEmpty | hNe
  · rw [hEmpty, sSup_empty]
    exact Nat.zero_le _
  · exact csSup_le hNe (by rintro n ⟨B, hBA, _, rfl⟩; exact card_le_card hBA)

/-- For `K > 1` and nonempty `A`, some `B ⊆ A` attains `A.maxLowMulEnergyCardWith K`. -/
@[to_additive exists_subset_addEnergy_lt_card_eq_of_one_lt
/-- For `K > 1` and nonempty `A`, some `B ⊆ A` attains `A.maxLowAddEnergyCardWith K`. -/]
theorem exists_subset_mulEnergy_lt_card_eq_of_one_lt {K : ℝ} (hK : 1 < K) {A : Finset α}
    (hA : A.Nonempty) :
    ∃ B ⊆ A, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = maxLowMulEnergyCardWith K A := by
  rw [maxLowMulEnergyCardWith_def]
  exact Nat.sSup_mem (lowMulEnergyCardWithSet_nonempty_of_one_lt hK hA)
    (lowMulEnergyCardWithSet_bddAbove K A)

/-- If `B ⊆ A` satisfies `(Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2`, then
`#B ≤ A.maxLowMulEnergyCardWith K`. -/
@[to_additive /-- If `B ⊆ A` satisfies `(E[B] : ℝ) < K * (#B : ℝ) ^ 2`, then
`#B ≤ A.maxLowAddEnergyCardWith K`. -/]
theorem card_le_maxLowMulEnergyCardWith {K : ℝ} {A B : Finset α} (hBA : B ⊆ A)
    (hE : (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2) : #B ≤ maxLowMulEnergyCardWith K A := by
  rw [maxLowMulEnergyCardWith_def]
  exact le_csSup (lowMulEnergyCardWithSet_bddAbove K A) ⟨B, hBA, hE, rfl⟩

/-- Monotonicity of `Finset.maxLowMulEnergyCardWith` under subset inclusion. -/
@[to_additive /-- Monotonicity of `Finset.maxLowAddEnergyCardWith` under subset inclusion. -/]
theorem maxLowMulEnergyCardWith_mono {K : ℝ} {A₁ A₂ : Finset α} (h : A₁ ⊆ A₂) :
    maxLowMulEnergyCardWith K A₁ ≤ maxLowMulEnergyCardWith K A₂ := by
  rw [maxLowMulEnergyCardWith_def]
  rcases { n : ℕ | ∃ B ⊆ A₁, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = n }.eq_empty_or_nonempty with
    hEmpty | hNe
  · rw [hEmpty, sSup_empty]
    exact Nat.zero_le _
  · refine csSup_le hNe fun n ⟨B, hBA₁, hE, hcard⟩ ↦ ?_
    exact hcard ▸ card_le_maxLowMulEnergyCardWith (hBA₁.trans h) hE

/-- Monotonicity of `Finset.maxLowMulEnergyCardWith` in the threshold `K`. -/
@[to_additive /-- Monotonicity of `Finset.maxLowAddEnergyCardWith` in the threshold `K`. -/]
theorem maxLowMulEnergyCardWith_mono_left {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (A : Finset α) :
    maxLowMulEnergyCardWith K₁ A ≤ maxLowMulEnergyCardWith K₂ A := by
  rw [maxLowMulEnergyCardWith_def]
  rcases { n : ℕ | ∃ B ⊆ A, (Eₘ[B] : ℝ) < K₁ * (#B : ℝ) ^ 2 ∧ #B = n }.eq_empty_or_nonempty with
    hEmpty | hNe
  · rw [hEmpty, sSup_empty]
    exact Nat.zero_le _
  · refine csSup_le hNe fun n ⟨B, hBA, hE, hcard⟩ ↦ hcard ▸ ?_
    exact card_le_maxLowMulEnergyCardWith hBA
      (hE.trans_le (mul_le_mul_of_nonneg_right hK (sq_nonneg _)))

/-- The thresholded low-multiplicative-energy subset cardinality of `∅` is `0`. -/
@[to_additive (attr := simp)
/-- The thresholded low-additive-energy subset cardinality of `∅` is `0`. -/]
theorem maxLowMulEnergyCardWith_empty (K : ℝ) : maxLowMulEnergyCardWith K (∅ : Finset α) = 0 :=
  Nat.le_zero.mp (maxLowMulEnergyCardWith_le_card K ∅)

/-- When `K ≤ 1`, `A.maxLowMulEnergyCardWith K = 0` because `Eₘ[B] ≥ #B ^ 2` for all `B`. -/
@[to_additive maxLowAddEnergyCardWith_eq_zero_of_le_one
/-- When `K ≤ 1`, `A.maxLowAddEnergyCardWith K = 0` because `E[B] ≥ #B ^ 2` for all `B`. -/]
theorem maxLowMulEnergyCardWith_eq_zero_of_le_one {K : ℝ} (hK : K ≤ 1) (A : Finset α) :
    maxLowMulEnergyCardWith K A = 0 := by
  rw [maxLowMulEnergyCardWith_def]
  have hEmpty : { n : ℕ | ∃ B ⊆ A, (Eₘ[B] : ℝ) < K * (#B : ℝ) ^ 2 ∧ #B = n } = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨B, _, hE, _⟩
    have hlow : (#B : ℝ) ^ 2 ≤ (Eₘ[B] : ℝ) := by exact_mod_cast le_mulEnergy_self
    nlinarith [sq_nonneg (#B : ℝ)]
  rw [hEmpty, sSup_empty, Nat.bot_eq_zero]

/-- For every `K > 1`, the thresholded low-multiplicative-energy subset cardinality of `{a}` is
`1`. -/
@[to_additive /-- For every `K > 1`, the thresholded low-additive-energy subset cardinality of
`{a}` is `1`. -/]
theorem maxLowMulEnergyCardWith_singleton {K : ℝ} (hK : 1 < K) (a : α) :
    maxLowMulEnergyCardWith K ({a} : Finset α) = 1 := by
  apply le_antisymm ((maxLowMulEnergyCardWith_le_card K {a}).trans_eq (card_singleton a))
  have hE : (Eₘ[({a} : Finset α)] : ℝ) < K * (#({a} : Finset α) : ℝ) ^ 2 := by
    simpa [mulEnergy_singleton_eq_one] using hK
  exact (card_singleton a).symm.trans_le (card_le_maxLowMulEnergyCardWith Subset.rfl hE)

/-- For every `K > 1` and nonempty finite set `A`, `1 ≤ A.maxLowMulEnergyCardWith K`. -/
@[to_additive one_le_maxLowAddEnergyCardWith
/-- For every `K > 1` and nonempty finite set `A`, `1 ≤ A.maxLowAddEnergyCardWith K`. -/]
theorem one_le_maxLowMulEnergyCardWith {K : ℝ} (hK : 1 < K) {A : Finset α} (hA : A.Nonempty) :
    1 ≤ maxLowMulEnergyCardWith K A := by
  obtain ⟨a, ha⟩ := hA
  rw [← maxLowMulEnergyCardWith_singleton hK a]
  exact maxLowMulEnergyCardWith_mono (singleton_subset_iff.mpr ha)

/-- Specializing `Finset.maxLowMulEnergyCardWith` at `K = 2` recovers
`Finset.maxLowMulEnergyCard`. -/
@[to_additive (attr := simp) /-- Specializing `Finset.maxLowAddEnergyCardWith` at `K = 2` recovers
`Finset.maxLowAddEnergyCard`. -/]
theorem maxLowMulEnergyCardWith_two (A : Finset α) :
    maxLowMulEnergyCardWith 2 A = maxLowMulEnergyCard A := by
  rw [maxLowMulEnergyCardWith_def, maxLowMulEnergyCard_def]
  congr 1
  ext n
  constructor <;> rintro ⟨B, hBA, hE, rfl⟩ <;> exact ⟨B, hBA, by exact_mod_cast hE, rfl⟩

end ThresholdLowEnergy

section SidonVsThresholdLowEnergy

variable {α : Type*} [CommMonoid α] [DecidableEq α]

/-- For `K ≥ 2` in a commutative monoid, `A.maxMulSidonCard ≤ A.maxLowMulEnergyCardWith K`. -/
@[to_additive /-- For `K ≥ 2` in an additive commutative monoid,
`A.maxAddSidonCard ≤ A.maxLowAddEnergyCardWith K`. -/]
theorem maxMulSidonCard_le_maxLowMulEnergyCardWith {K : ℝ} (hK : 2 ≤ K) (A : Finset α) :
    maxMulSidonCard A ≤ maxLowMulEnergyCardWith K A :=
  (maxMulSidonCard_le_maxLowMulEnergyCard A).trans <|
    (maxLowMulEnergyCardWith_two A).symm.trans_le (maxLowMulEnergyCardWith_mono_left hK A)

end SidonVsThresholdLowEnergy

end Finset

/-! ### 2. Additive–Multiplicative Sidon and Low-Energy Conjectures on `ℝ` -/

namespace Real

/-- **Klurman–Pohoata Sidon Conjecture** (Klurman and Pohoata, 2021): there exist `c > 0` and
`C > 0` such that `C * (#A) ^ (1 / 2 + c) ≤ max (A.maxAddSidonCard) (A.maxMulSidonCard)` for all
`A : Finset ℝ`. -/
def KlurmanPohoataSidonConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ,
    C * (#A : ℝ) ^ ((1 : ℝ) / 2 + c) ≤ max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ)

/-- Definitional equality unfolding `Real.KlurmanPohoataSidonConjecture`. -/
theorem klurmanPohoataSidonConjecture_def :
    KlurmanPohoataSidonConjecture = (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ,
      C * (#A : ℝ) ^ ((1 : ℝ) / 2 + c) ≤
        max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ)) := by
  rw [KlurmanPohoataSidonConjecture]

/-- Logical equivalence unfolding `Real.KlurmanPohoataSidonConjecture`. -/
theorem klurmanPohoataSidonConjecture_iff :
    KlurmanPohoataSidonConjecture ↔ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ,
      C * (#A : ℝ) ^ ((1 : ℝ) / 2 + c) ≤
        max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) := by
  rw [KlurmanPohoataSidonConjecture]

/-- **Strong Klurman–Pohoata Sidon Conjecture** (Klurman and Pohoata, 2021): for every `ε > 0`
there exists `c > 0` such that `c * (#A) ^ (1 - ε) ≤ max (A.maxAddSidonCard) (A.maxMulSidonCard)`
for every nonempty `A : Finset ℝ`. -/
def StrongKlurmanPohoataSidonConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
    c * (#A : ℝ) ^ (1 - ε) ≤ max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ)

/-- Definitional equality unfolding `Real.StrongKlurmanPohoataSidonConjecture`. -/
theorem strongKlurmanPohoataSidonConjecture_def :
    StrongKlurmanPohoataSidonConjecture =
      (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
        c * (#A : ℝ) ^ (1 - ε) ≤ max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ)) := by
  rw [StrongKlurmanPohoataSidonConjecture]

/-- Logical equivalence unfolding `Real.StrongKlurmanPohoataSidonConjecture`. -/
theorem strongKlurmanPohoataSidonConjecture_iff :
    StrongKlurmanPohoataSidonConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
        c * (#A : ℝ) ^ (1 - ε) ≤ max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) := by
  rw [StrongKlurmanPohoataSidonConjecture]

/-- `Real.StrongKlurmanPohoataSidonConjecture` implies `Real.KlurmanPohoataSidonConjecture`. -/
theorem StrongKlurmanPohoataSidonConjecture.klurmanPohoataSidonConjecture
    (h : StrongKlurmanPohoataSidonConjecture) : KlurmanPohoataSidonConjecture := by
  rw [strongKlurmanPohoataSidonConjecture_iff] at h
  rw [klurmanPohoataSidonConjecture_iff]
  obtain ⟨C, hC, hbound⟩ := h (1 / 4) (by norm_num)
  refine ⟨1 / 4, by norm_num, C, hC, fun A ↦ ?_⟩
  by_cases hA : A.Nonempty
  · rw [show ((1 : ℝ) / 2 + 1 / 4) = 1 - 1 / 4 by norm_num]
    exact hbound A hA
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp only [Finset.card_empty, Nat.cast_zero, Finset.maxAddSidonCard_empty,
      Finset.maxMulSidonCard_empty, max_self]
    rw [zero_rpow (by norm_num), mul_zero]

/-- **Low-energy subset bound** at exponent `β`: there exists `C > 0` such that every
`A : Finset ℝ` contains `A' ⊆ A` with `#A' ≥ #A / 2` and `min E[A'] Eₘ[A'] ≤ C * (#A) ^ β`. -/
def LowEnergySubsetBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
    (#A : ℝ) / 2 ≤ (#A' : ℝ) ∧ min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ β

/-- Definitional equality unfolding `Real.LowEnergySubsetBound`. -/
theorem lowEnergySubsetBound_def (β : ℝ) :
    LowEnergySubsetBound β = (∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
      (#A : ℝ) / 2 ≤ (#A' : ℝ) ∧ min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ β) := by
  rw [LowEnergySubsetBound]

/-- Logical equivalence unfolding `Real.LowEnergySubsetBound`. -/
theorem lowEnergySubsetBound_iff {β : ℝ} :
    LowEnergySubsetBound β ↔ ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ A' ⊆ A,
      (#A : ℝ) / 2 ≤ (#A' : ℝ) ∧ min (E[A'] : ℝ) (Eₘ[A'] : ℝ) ≤ C * (#A : ℝ) ^ β := by
  rw [LowEnergySubsetBound]

/-- Monotonicity of `Real.LowEnergySubsetBound` in the exponent `β`. -/
theorem LowEnergySubsetBound.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (h : LowEnergySubsetBound β₁) :
    LowEnergySubsetBound β₂ := by
  rw [lowEnergySubsetBound_iff] at h ⊢
  obtain ⟨C, hC, hsub⟩ := h
  refine ⟨C, hC, fun A ↦ ?_⟩
  by_cases hA : A.Nonempty
  · obtain ⟨A', hA'A, hcard, hmin⟩ := hsub A
    have hrpow : (#A : ℝ) ^ β₁ ≤ (#A : ℝ) ^ β₂ :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hA.card_pos) hβ
    exact ⟨A', hA'A, hcard, hmin.trans (mul_le_mul_of_nonneg_left hrpow hC.le)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    refine ⟨∅, Finset.Subset.rfl, by norm_num, ?_⟩
    simp only [Finset.addEnergy_empty_left, Finset.mulEnergy_empty_left, Nat.cast_zero, min_self,
      Finset.card_empty]
    positivity

/-- **Rudnev–Shkredov–Stevens Low-Energy Subset Conjecture** (Rudnev, Shkredov, and Stevens,
2020): for every `ε > 0`, `Real.LowEnergySubsetBound (7 / 3 + ε)` holds. -/
def RudnevShkredovStevensEnergyConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → LowEnergySubsetBound ((7 : ℝ) / 3 + ε)

/-- Definitional equality unfolding `Real.RudnevShkredovStevensEnergyConjecture`. -/
theorem rudnevShkredovStevensEnergyConjecture_def :
    RudnevShkredovStevensEnergyConjecture =
      (∀ ε : ℝ, 0 < ε → LowEnergySubsetBound ((7 : ℝ) / 3 + ε)) := by
  rw [RudnevShkredovStevensEnergyConjecture]

/-- Logical equivalence unfolding `Real.RudnevShkredovStevensEnergyConjecture`. -/
theorem rudnevShkredovStevensEnergyConjecture_iff :
    RudnevShkredovStevensEnergyConjecture ↔
      ∀ ε : ℝ, 0 < ε → LowEnergySubsetBound ((7 : ℝ) / 3 + ε) := by
  rw [RudnevShkredovStevensEnergyConjecture]

/-- **Balog–Wooley energy-partition bound** with saving `κ` (after Balog and Wooley, 2017): there
exists `C > 0` such that every `A : Finset ℝ` partitions into disjoint `B, C'` with `B ∪ C' = A`
and `max E[B] Eₘ[C'] ≤ C * (#A) ^ (3 - κ)`. -/
def BalogWooleyPartitionBound (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ B C' : Finset ℝ,
    Disjoint B C' ∧ B ∪ C' = A ∧ max (E[B] : ℝ) (Eₘ[C'] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - κ)

/-- Definitional equality unfolding `Real.BalogWooleyPartitionBound`. -/
theorem balogWooleyPartitionBound_def (κ : ℝ) :
    BalogWooleyPartitionBound κ = (∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ B C' : Finset ℝ,
      Disjoint B C' ∧ B ∪ C' = A ∧
        max (E[B] : ℝ) (Eₘ[C'] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - κ)) := by
  rw [BalogWooleyPartitionBound]

/-- Logical equivalence unfolding `Real.BalogWooleyPartitionBound`. -/
theorem balogWooleyPartitionBound_iff {κ : ℝ} :
    BalogWooleyPartitionBound κ ↔ ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, ∃ B C' : Finset ℝ,
      Disjoint B C' ∧ B ∪ C' = A ∧
        max (E[B] : ℝ) (Eₘ[C'] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - κ) := by
  rw [BalogWooleyPartitionBound]

/-- `Real.BalogWooleyPartitionBound κ` implies `Real.LowEnergySubsetBound (3 - κ)`. -/
theorem BalogWooleyPartitionBound.lowEnergySubsetBound {κ : ℝ}
    (h : BalogWooleyPartitionBound κ) : LowEnergySubsetBound ((3 : ℝ) - κ) := by
  rw [balogWooleyPartitionBound_iff] at h
  rw [lowEnergySubsetBound_iff]
  obtain ⟨C, hC, hpart⟩ := h
  refine ⟨C, hC, fun A ↦ ?_⟩
  obtain ⟨B, C', hdisj, hunion, hmax⟩ := hpart A
  have hsum : (#B : ℝ) + (#C' : ℝ) = (#A : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  by_cases hB : (#A : ℝ) / 2 ≤ (#B : ℝ)
  · exact ⟨B, hunion ▸ Finset.subset_union_left, hB,
      (min_le_left _ _).trans ((le_max_left _ _).trans hmax)⟩
  · exact ⟨C', hunion ▸ Finset.subset_union_right, by linarith,
      (min_le_right _ _).trans ((le_max_right _ _).trans hmax)⟩

private lemma addEnergy_le_card_cube_real (A : Finset ℝ) : E[A] ≤ #A ^ 3 := by
  rw [Finset.addEnergy_eq_card_filter]
  refine (Finset.card_le_card_of_injOn (t := (A ×ˢ A) ×ˢ A) (fun x ↦ (x.1, x.2.1)) ?_ ?_).trans_eq
    (by simp only [Finset.card_product]; ring)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨hx.1.1, hx.1.2.1⟩
  · rintro ⟨⟨a₁, b₁⟩, c₁, d₁⟩ hx ⟨⟨a₂, b₂⟩, c₂, d₂⟩ hy hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hx hy hEq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEq
    obtain rfl : d₁ = d₂ := by linarith [hx.2, hy.2]
    rfl

/-- Trivial baseline partition bound at saving `κ = 0` via the partition `A = A ∪ ∅`. -/
theorem balogWooleyPartitionBound_zero : BalogWooleyPartitionBound 0 := by
  rw [balogWooleyPartitionBound_iff]
  refine ⟨1, zero_lt_one, fun A ↦ ⟨A, ∅, Finset.disjoint_empty_right A, Finset.union_empty A, ?_⟩⟩
  have hE : (E[A] : ℝ) ≤ (#A : ℝ) ^ 3 := by exact_mod_cast addEnergy_le_card_cube_real A
  rw [sub_zero, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  simp only [Finset.mulEnergy_empty_left, Nat.cast_zero, max_le_iff]
  exact ⟨hE, by positivity⟩

/-- Trivial baseline low-energy subset bound at exponent `β = 3` on `ℝ`. -/
theorem lowEnergySubsetBound_three : LowEnergySubsetBound 3 := by
  simpa using balogWooleyPartitionBound_zero.lowEnergySubsetBound

/-- **Klurman–Pohoata Small-Doubling Sidon Conjecture** (Klurman and Pohoata, 2021): for every
`ε > 0` and `K ≥ 1`, there exists `c > 0` such that every nonempty `A : Finset ℝ` satisfying
`#(A + A) ≤ K * #A` has `c * (#A) ^ (1 - ε) ≤ A.maxMulSidonCard`. -/
def KlurmanPohoataDoublingConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℝ, 1 ≤ K → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
    A.Nonempty → (#(A + A) : ℝ) ≤ K * (#A : ℝ) → c * (#A : ℝ) ^ (1 - ε) ≤ (A.maxMulSidonCard : ℝ)

/-- Definitional equality unfolding `Real.KlurmanPohoataDoublingConjecture`. -/
theorem klurmanPohoataDoublingConjecture_def :
    KlurmanPohoataDoublingConjecture =
      (∀ ε : ℝ, 0 < ε → ∀ K : ℝ, 1 ≤ K → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
        (#(A + A) : ℝ) ≤ K * (#A : ℝ) → c * (#A : ℝ) ^ (1 - ε) ≤ (A.maxMulSidonCard : ℝ)) := by
  rw [KlurmanPohoataDoublingConjecture]

/-- Logical equivalence unfolding `Real.KlurmanPohoataDoublingConjecture`. -/
theorem klurmanPohoataDoublingConjecture_iff :
    KlurmanPohoataDoublingConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ K : ℝ, 1 ≤ K → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
        (#(A + A) : ℝ) ≤ K * (#A : ℝ) → c * (#A : ℝ) ^ (1 - ε) ≤ (A.maxMulSidonCard : ℝ) := by
  rw [KlurmanPohoataDoublingConjecture]

end Real
