module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand

/-!
# Maximum Sidon and Low-Energy Subset Cardinalities

This module defines the extremal subset cardinalities `Finset.maxMulSidonCard` ($s_*(A)$) and
`Finset.maxAddSidonCard` ($s_+(A)$) measuring the largest multiplicative or additive Sidon subset
contained in a finite set `A`, together with `Finset.maxLowMulEnergyCard` ($t_*(A)$) and
`Finset.maxLowAddEnergyCard` ($t_+(A)$) measuring the largest subset `B ⊆ A` with sub-threshold
energy `Eₘ[B] < 2 * #B ^ 2` or `E₊[B] < 2 * #B ^ 2`.

## Main declarations

* `Finset.maxMulSidonCard`, `Finset.maxAddSidonCard`: maximum cardinality of a multiplicative or
  additive Sidon subset of a finite set `A`.
* `Finset.maxMulSidonCard_le_card`, `Finset.maxAddSidonCard_le_card`,
  `Finset.exists_subset_isMulSidon_card_eq`, `Finset.exists_subset_isAddSidon_card_eq`,
  `Finset.card_le_maxMulSidonCard`, `Finset.card_le_maxAddSidonCard`,
  `Finset.maxMulSidonCard_mono`, `Finset.maxAddSidonCard_mono`,
  `Finset.maxMulSidonCard_eq_card_iff`, `Finset.maxAddSidonCard_eq_card_iff`,
  `Finset.maxMulSidonCard_eq_sup`, `Finset.maxAddSidonCard_eq_sup`: structural API for
  `maxMulSidonCard` and `maxAddSidonCard`.
* `Finset.choose_maxMulSidonCard_le_card_mul_self`,
  `Finset.choose_maxAddSidonCard_le_card_add_self`: product-set and sumset upper bounds on the
  largest Sidon subset.
* `Finset.maxLowMulEnergyCard`, `Finset.maxLowAddEnergyCard`: maximum cardinality of a subset
  `B ⊆ A` satisfying `Eₘ[B] < 2 * #B ^ 2` or `E₊[B] < 2 * #B ^ 2`.
* `Finset.maxMulSidonCard_le_maxLowMulEnergyCard`,
  `Finset.maxAddSidonCard_le_maxLowAddEnergyCard`: comparison between largest Sidon subsets and
  largest low-energy subsets.
* `Finset.maxAddSidonCard_Icc_ge_sqrt`: explicit parabola lower bound on `Finset.Icc 1 n`.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### 1. Maximum Cardinality of a Sidon Subset -/

section MaxSidon

variable {α : Type*} [CommMonoid α]

/-- The maximum cardinality `s_*(A)` of a multiplicative Sidon subset contained in a finite
subset `A` of a commutative monoid. -/
@[to_additive
/-- The maximum cardinality `s_+(A)` of an additive Sidon subset contained in a finite subset `A`
of an additive commutative monoid. -/]
noncomputable def maxMulSidonCard (A : Finset α) : ℕ :=
  sSup { n : ℕ | ∃ B ⊆ A, Set.IsMulSidon (B : Set α) ∧ #B = n }

/-- Definitional equality unfolding `Finset.maxMulSidonCard`. -/
@[to_additive /-- Definitional equality unfolding `Finset.maxAddSidonCard`. -/]
theorem maxMulSidonCard_def (A : Finset α) :
    maxMulSidonCard A = sSup { n : ℕ | ∃ B ⊆ A, Set.IsMulSidon (B : Set α) ∧ #B = n } :=
  rfl

@[to_additive]
private lemma mulSidonCardSet_nonempty (A : Finset α) :
    { n : ℕ | ∃ B ⊆ A, Set.IsMulSidon (B : Set α) ∧ #B = n }.Nonempty :=
  ⟨0, ∅, empty_subset A, by simp, card_empty⟩

@[to_additive]
private lemma mulSidonCardSet_bddAbove (A : Finset α) :
    BddAbove { n : ℕ | ∃ B ⊆ A, Set.IsMulSidon (B : Set α) ∧ #B = n } :=
  ⟨#A, by rintro n ⟨B, hBA, _, rfl⟩; exact card_le_card hBA⟩

/-- Every finite subset `A` of a commutative monoid satisfies `A.maxMulSidonCard ≤ #A`. -/
@[to_additive
/-- Every finite subset `A` of an additive commutative monoid satisfies
`A.maxAddSidonCard ≤ #A`. -/]
theorem maxMulSidonCard_le_card (A : Finset α) : maxMulSidonCard A ≤ #A :=
  csSup_le (mulSidonCardSet_nonempty A) (by rintro n ⟨B, hBA, _, rfl⟩; exact card_le_card hBA)

/-- Every finite subset `A` of a commutative monoid contains a multiplicative Sidon subset `B ⊆ A`
of cardinality `A.maxMulSidonCard`. -/
@[to_additive
/-- Every finite subset `A` of an additive commutative monoid contains an additive Sidon subset
`B ⊆ A` of cardinality `A.maxAddSidonCard`. -/]
theorem exists_subset_isMulSidon_card_eq (A : Finset α) :
    ∃ B ⊆ A, Set.IsMulSidon (B : Set α) ∧ #B = maxMulSidonCard A :=
  Nat.sSup_mem (mulSidonCardSet_nonempty A) (mulSidonCardSet_bddAbove A)

/-- If `B ⊆ A` is a multiplicative Sidon subset of `A`, then `#B ≤ A.maxMulSidonCard`. -/
@[to_additive
/-- If `B ⊆ A` is an additive Sidon subset of `A`, then `#B ≤ A.maxAddSidonCard`. -/]
theorem card_le_maxMulSidonCard {A B : Finset α} (hBA : B ⊆ A) (hB : Set.IsMulSidon (B : Set α)) :
    #B ≤ maxMulSidonCard A :=
  le_csSup (mulSidonCardSet_bddAbove A) ⟨B, hBA, hB, rfl⟩

/-- Monotonicity of `Finset.maxMulSidonCard` under subset inclusion. -/
@[to_additive /-- Monotonicity of `Finset.maxAddSidonCard` under subset inclusion. -/]
theorem maxMulSidonCard_mono {A₁ A₂ : Finset α} (h : A₁ ⊆ A₂) :
    maxMulSidonCard A₁ ≤ maxMulSidonCard A₂ := by
  obtain ⟨B, hBA₁, hB, hcard⟩ := exists_subset_isMulSidon_card_eq A₁
  rw [← hcard]
  exact card_le_maxMulSidonCard (hBA₁.trans h) hB

/-- The maximum multiplicative Sidon subset cardinality of the empty set is `0`. -/
@[to_additive (attr := simp)
/-- The maximum additive Sidon subset cardinality of the empty set is `0`. -/]
theorem maxMulSidonCard_empty : maxMulSidonCard (∅ : Finset α) = 0 :=
  Nat.le_zero.mp (maxMulSidonCard_le_card ∅)

/-- The maximum multiplicative Sidon subset cardinality of a singleton is `1`. -/
@[to_additive (attr := simp)
/-- The maximum additive Sidon subset cardinality of a singleton is `1`. -/]
theorem maxMulSidonCard_singleton (a : α) : maxMulSidonCard ({a} : Finset α) = 1 :=
  le_antisymm ((maxMulSidonCard_le_card {a}).trans_eq (card_singleton a))
    ((card_singleton a).symm.trans_le
      (card_le_maxMulSidonCard (Subset.refl {a}) (by simp)))

/-- If `A` is nonempty, then `1 ≤ A.maxMulSidonCard`. -/
@[to_additive one_le_maxAddSidonCard
/-- If `A` is nonempty, then `1 ≤ A.maxAddSidonCard`. -/]
theorem one_le_maxMulSidonCard {A : Finset α} (hA : A.Nonempty) : 1 ≤ maxMulSidonCard A := by
  obtain ⟨a, ha⟩ := hA
  simpa using maxMulSidonCard_mono (singleton_subset_iff.mpr ha)

/-- A finite subset `A` satisfies `A.maxMulSidonCard = #A` if and only if `A` itself is a
multiplicative Sidon set. -/
@[to_additive
/-- A finite subset `A` satisfies `A.maxAddSidonCard = #A` if and only if `A` itself is an
additive Sidon set. -/]
theorem maxMulSidonCard_eq_card_iff {A : Finset α} :
    maxMulSidonCard A = #A ↔ Set.IsMulSidon (A : Set α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (maxMulSidonCard_le_card A)
    (card_le_maxMulSidonCard (Subset.refl A) h)⟩
  obtain ⟨B, hBA, hB, hcard⟩ := exists_subset_isMulSidon_card_eq A
  have hBeq : B = A := eq_of_subset_of_card_le hBA (hcard.trans h).ge
  rwa [← hBeq]

/-- When `α` has decidable equality, `A.maxMulSidonCard` equals the supremum of `#B` over all
multiplicative Sidon subsets `B ∈ A.powerset`. -/
@[to_additive
/-- When `α` has decidable equality, `A.maxAddSidonCard` equals the supremum of `#B` over all
additive Sidon subsets `B ∈ A.powerset`. -/]
theorem maxMulSidonCard_eq_sup [DecidableEq α] (A : Finset α) :
    maxMulSidonCard A =
      (A.powerset.filter fun B : Finset α ↦ Set.IsMulSidon (B : Set α)).sup Finset.card := by
  apply le_antisymm
  · obtain ⟨B, hBA, hB, hcard⟩ := exists_subset_isMulSidon_card_eq A
    rw [← hcard]
    exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr hBA, hB⟩)
  · refine Finset.sup_le fun B hB ↦ ?_
    obtain ⟨hBA, hSid⟩ := mem_filter.mp hB
    exact card_le_maxMulSidonCard (mem_powerset.mp hBA) hSid

/-- Product-set upper bound: `(A.maxMulSidonCard + 1).choose 2 ≤ #(A * A)` for every finite
subset `A` of a commutative monoid with decidable equality. -/
@[to_additive
/-- Sumset upper bound: `(A.maxAddSidonCard + 1).choose 2 ≤ #(A + A)` for every finite subset `A`
of an additive commutative monoid with decidable equality. -/]
theorem choose_maxMulSidonCard_le_card_mul_self [DecidableEq α] (A : Finset α) :
    (maxMulSidonCard A + 1).choose 2 ≤ #(A * A) := by
  obtain ⟨B, hBA, hB, hcard⟩ := exists_subset_isMulSidon_card_eq A
  rw [← hcard, ← card_mul_self_eq_choose_iff_isMulSidon.mpr hB]
  exact card_le_card (mul_subset_mul hBA hBA)

end MaxSidon

/-! ### 2. Maximum Cardinality of a Low-Energy Subset -/

section MaxLowEnergy

variable {α : Type*} [Mul α] [DecidableEq α]

/-- The maximum cardinality `t_*(A)` of a subset `B ⊆ A` whose multiplicative energy satisfies
`Eₘ[B] < 2 * #B ^ 2`. -/
@[to_additive
/-- The maximum cardinality `t_+(A)` of a subset `B ⊆ A` whose additive energy satisfies
`E₊[B] < 2 * #B ^ 2`. -/]
noncomputable def maxLowMulEnergyCard (A : Finset α) : ℕ :=
  sSup { n : ℕ | ∃ B ⊆ A, Eₘ[B] < 2 * #B ^ 2 ∧ #B = n }

/-- Definitional equality unfolding `Finset.maxLowMulEnergyCard`. -/
@[to_additive /-- Definitional equality unfolding `Finset.maxLowAddEnergyCard`. -/]
theorem maxLowMulEnergyCard_def (A : Finset α) :
    maxLowMulEnergyCard A = sSup { n : ℕ | ∃ B ⊆ A, Eₘ[B] < 2 * #B ^ 2 ∧ #B = n } :=
  rfl

@[to_additive]
private lemma lowMulEnergyCardSet_eq_empty_of_empty :
    { n : ℕ | ∃ B ⊆ (∅ : Finset α), Eₘ[B] < 2 * #B ^ 2 ∧ #B = n } = ∅ := by
  ext n
  simp

@[to_additive]
private lemma lowMulEnergyCardSet_nonempty {A : Finset α} (hA : A.Nonempty) :
    { n : ℕ | ∃ B ⊆ A, Eₘ[B] < 2 * #B ^ 2 ∧ #B = n }.Nonempty := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨1, {a}, singleton_subset_iff.mpr ha, ?_, card_singleton a⟩
  have hle : Eₘ[({a} : Finset α)] ≤ #({a} : Finset α) ^ 4 := by
    rw [mulEnergy]
    calc
      #{x ∈ (({a} ×ˢ {a}) ×ˢ {a} ×ˢ {a}) | x.1.1 * x.1.2 = x.2.1 * x.2.2} ≤
          #(({a} ×ˢ {a}) ×ˢ {a} ×ˢ {a}) := card_filter_le _ _
      _ = #({a} : Finset α) ^ 4 := by simp
  simp only [card_singleton] at hle ⊢
  omega

@[to_additive]
private lemma lowMulEnergyCardSet_bddAbove (A : Finset α) :
    BddAbove { n : ℕ | ∃ B ⊆ A, Eₘ[B] < 2 * #B ^ 2 ∧ #B = n } :=
  ⟨#A, by rintro n ⟨B, hBA, _, rfl⟩; exact card_le_card hBA⟩

/-- Every finite subset `A` satisfies `A.maxLowMulEnergyCard ≤ #A`. -/
@[to_additive /-- Every finite subset `A` satisfies `A.maxLowAddEnergyCard ≤ #A`. -/]
theorem maxLowMulEnergyCard_le_card (A : Finset α) : maxLowMulEnergyCard A ≤ #A := by
  by_cases hA : A.Nonempty
  · exact csSup_le (lowMulEnergyCardSet_nonempty hA)
      (by rintro n ⟨B, hBA, _, rfl⟩; exact card_le_card hBA)
  · rw [not_nonempty_iff_eq_empty.mp hA, maxLowMulEnergyCard_def,
      lowMulEnergyCardSet_eq_empty_of_empty, sSup_empty]
    exact Nat.zero_le _

/-- Every nonempty finite subset `A` contains a subset `B ⊆ A` of cardinality
`A.maxLowMulEnergyCard` satisfying `Eₘ[B] < 2 * #B ^ 2`. -/
@[to_additive
/-- Every nonempty finite subset `A` contains a subset `B ⊆ A` of cardinality
`A.maxLowAddEnergyCard` satisfying `E₊[B] < 2 * #B ^ 2`. -/]
theorem exists_subset_mulEnergy_lt_card_eq {A : Finset α} (hA : A.Nonempty) :
    ∃ B ⊆ A, Eₘ[B] < 2 * #B ^ 2 ∧ #B = maxLowMulEnergyCard A :=
  Nat.sSup_mem (lowMulEnergyCardSet_nonempty hA) (lowMulEnergyCardSet_bddAbove A)

/-- If `B ⊆ A` satisfies `Eₘ[B] < 2 * #B ^ 2`, then `#B ≤ A.maxLowMulEnergyCard`. -/
@[to_additive
/-- If `B ⊆ A` satisfies `E₊[B] < 2 * #B ^ 2`, then `#B ≤ A.maxLowAddEnergyCard`. -/]
theorem card_le_maxLowMulEnergyCard {A B : Finset α} (hBA : B ⊆ A) (hE : Eₘ[B] < 2 * #B ^ 2) :
    #B ≤ maxLowMulEnergyCard A :=
  le_csSup (lowMulEnergyCardSet_bddAbove A) ⟨B, hBA, hE, rfl⟩

/-- Monotonicity of `Finset.maxLowMulEnergyCard` under subset inclusion. -/
@[to_additive /-- Monotonicity of `Finset.maxLowAddEnergyCard` under subset inclusion. -/]
theorem maxLowMulEnergyCard_mono {A₁ A₂ : Finset α} (h : A₁ ⊆ A₂) :
    maxLowMulEnergyCard A₁ ≤ maxLowMulEnergyCard A₂ := by
  by_cases hA₁ : A₁.Nonempty
  · obtain ⟨B, hBA₁, hE, hcard⟩ := exists_subset_mulEnergy_lt_card_eq hA₁
    rw [← hcard]
    exact card_le_maxLowMulEnergyCard (hBA₁.trans h) hE
  · rw [not_nonempty_iff_eq_empty.mp hA₁, maxLowMulEnergyCard_def,
      lowMulEnergyCardSet_eq_empty_of_empty, sSup_empty]
    exact Nat.zero_le _

/-- The maximum low-multiplicative-energy subset cardinality of the empty set is `0`. -/
@[to_additive (attr := simp)
/-- The maximum low-additive-energy subset cardinality of the empty set is `0`. -/]
theorem maxLowMulEnergyCard_empty : maxLowMulEnergyCard (∅ : Finset α) = 0 :=
  Nat.le_zero.mp (maxLowMulEnergyCard_le_card ∅)

/-- The maximum low-multiplicative-energy subset cardinality of a singleton is `1`. -/
@[to_additive (attr := simp)
/-- The maximum low-additive-energy subset cardinality of a singleton is `1`. -/]
theorem maxLowMulEnergyCard_singleton (a : α) : maxLowMulEnergyCard ({a} : Finset α) = 1 := by
  apply le_antisymm ((maxLowMulEnergyCard_le_card {a}).trans_eq (card_singleton a))
  have hE : Eₘ[({a} : Finset α)] < 2 * #({a} : Finset α) ^ 2 := by
    have hle : Eₘ[({a} : Finset α)] ≤ #({a} : Finset α) ^ 4 := by
      rw [mulEnergy]
      calc
        #{x ∈ (({a} ×ˢ {a}) ×ˢ {a} ×ˢ {a}) | x.1.1 * x.1.2 = x.2.1 * x.2.2} ≤
            #(({a} ×ˢ {a}) ×ˢ {a} ×ˢ {a}) := card_filter_le _ _
        _ = #({a} : Finset α) ^ 4 := by simp
    simp only [card_singleton] at hle ⊢
    omega
  exact (card_singleton a).symm.trans_le (card_le_maxLowMulEnergyCard (Subset.refl {a}) hE)

/-- If `A` is nonempty, then `1 ≤ A.maxLowMulEnergyCard`. -/
@[to_additive one_le_maxLowAddEnergyCard
/-- If `A` is nonempty, then `1 ≤ A.maxLowAddEnergyCard`. -/]
theorem one_le_maxLowMulEnergyCard {A : Finset α} (hA : A.Nonempty) :
    1 ≤ maxLowMulEnergyCard A := by
  obtain ⟨a, ha⟩ := hA
  simpa using maxLowMulEnergyCard_mono (singleton_subset_iff.mpr ha)

end MaxLowEnergy

section SidonVsLowEnergy

variable {α : Type*} [CommMonoid α] [DecidableEq α]

/-- Every multiplicative Sidon subset `A` satisfies `A.maxMulSidonCard ≤ A.maxLowMulEnergyCard`. -/
@[to_additive
/-- Every additive Sidon subset `A` satisfies `A.maxAddSidonCard ≤ A.maxLowAddEnergyCard`. -/]
theorem maxMulSidonCard_le_maxLowMulEnergyCard (A : Finset α) :
    maxMulSidonCard A ≤ maxLowMulEnergyCard A := by
  by_cases hA : A.Nonempty
  · obtain ⟨B, hBA, hB, hcard⟩ := exists_subset_isMulSidon_card_eq A
    have hBpos : 1 ≤ #B := hcard.symm ▸ one_le_maxMulSidonCard hA
    have hE_eq : Eₘ[B] + #B = 2 * #B ^ 2 :=
      mulEnergy_add_card_eq_two_mul_card_sq_iff_isMulSidon.mpr hB
    rw [← hcard]
    exact card_le_maxLowMulEnergyCard hBA (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hA, maxMulSidonCard_empty, maxLowMulEnergyCard_empty]

end SidonVsLowEnergy

/-! ### 3. Explicit Interval Lower Bound via Erdős's Parabola Construction -/

section IntervalParabola

/-- Explicit parabola lower bound for integer intervals: for every `n ≥ 1`, the interval
`Finset.Icc 1 n` contains an additive Sidon subset of size at least `(1 / 6 : ℝ) * √n`
(specifically, a `+ 1` translate of `Finset.erdosParabolaSidon p` for a prime `p ≤ √(n / 2)`). -/
theorem maxAddSidonCard_Icc_ge_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (1 / 6 : ℝ) * Real.sqrt n ≤ ((Finset.Icc 1 n).maxAddSidonCard : ℝ) := by
  by_cases hn32 : n < 32
  · have h1 : (1 : ℝ) ≤ ((Finset.Icc 1 n).maxAddSidonCard : ℝ) := by
      exact_mod_cast one_le_maxAddSidonCard ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hsqrt : Real.sqrt n ≤ 6 := by
      have hn_le : (n : ℝ) ≤ 36 := by exact_mod_cast (show n ≤ 36 by omega)
      calc
        Real.sqrt n ≤ Real.sqrt 36 := Real.sqrt_le_sqrt hn_le
        _ = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · push Not at hn32
    let m : ℕ := Nat.sqrt (n / 2)
    have hm4 : 4 ≤ m := by
      have h16 : 16 ≤ n / 2 := by omega
      exact (Nat.le_sqrt.mpr (by decide : 4 * 4 ≤ 16)).trans (Nat.sqrt_le_sqrt h16)
    have hm_sq : 2 * m ^ 2 ≤ n := by
      have hsq : m * m ≤ n / 2 := Nat.sqrt_le (n / 2)
      nlinarith [Nat.div_mul_le_self n 2]
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
    have hp_le_m : p ≤ m := by omega
    have hp_sq : 2 * p ^ 2 ≤ n := by nlinarith
    have hp_ne_two : p ≠ 2 := by have := hp_prime.two_le; omega
    have : Fact p.Prime := ⟨hp_prime⟩
    let S : Finset ℕ := (Finset.erdosParabolaSidon p).image (· + 1)
    have hS_sub : S ⊆ Finset.Icc 1 n := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      have hz_range := erdosParabolaSidon_subset_range p hz
      rw [mem_range] at hz_range
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hS_sidon : Set.IsAddSidon (S : Set ℕ) := by
      rw [coe_image]
      intro a ha b hb c hc d hd habcd
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      obtain ⟨b₀, hb₀, rfl⟩ := hb
      obtain ⟨c₀, hc₀, rfl⟩ := hc
      obtain ⟨d₀, hd₀, rfl⟩ := hd
      dsimp only at habcd
      have h0 : a₀ + b₀ = c₀ + d₀ := by omega
      rcases isAddSidon_erdosParabolaSidon hp_ne_two ha₀ hb₀ hc₀ hd₀ h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hp_le_sidon : (p : ℝ) ≤ ((Finset.Icc 1 n).maxAddSidonCard : ℝ) := by
      have hS_card : #S = p := by
        rw [card_image_of_injective _ (add_left_injective 1), card_erdosParabolaSidon]
      have hbound := card_le_maxAddSidonCard hS_sub hS_sidon
      rw [hS_card] at hbound
      exact_mod_cast hbound
    have hm_ge_half_sqrt : (1 / 2 : ℝ) * Real.sqrt n ≤ (m : ℝ) := by
      have hm1 : n / 2 < (m + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (n / 2)
      have hn_lt : (n : ℝ) < 2 * ((m : ℝ) + 1) ^ 2 := by
        have hnat : n < 2 * (m + 1) ^ 2 := by omega
        exact_mod_cast hnat
      have hsqrt_le : Real.sqrt n ≤ 2 * (m : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        nlinarith
      linarith
    have hp_ge_half_m : (1 / 2 : ℝ) * (m : ℝ) ≤ (p : ℝ) := by
      have hm_lt : (m : ℝ) < 2 * (p : ℝ) := by
        have : m < 2 * p := by omega
        exact_mod_cast this
      linarith
    linarith

end IntervalParabola

end Finset
