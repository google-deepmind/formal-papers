/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Størmer Numbers and the Everest–Harman Asymptotic Density Conjecture

This module defines Størmer numbers—positive integers `n` such that `n ^ 2 + 1` has a prime
factor at least `2 * n`, equivalently `n ^ 2 + 1 ∉ Nat.smoothNumbers (2 * n)`—together with their
smooth-number and greatest-prime-factor characterizations and the Everest–Harman asymptotic density
conjecture. All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Nat.IsStormerNumber`: predicate characterizing natural numbers `n ≥ 1` for which `n ^ 2 + 1`
  admits a prime divisor `p ≥ 2 * n`.
- `Nat.stormerNumbers`: the set `{n : ℕ | Nat.IsStormerNumber n}` of Størmer numbers.
- `Nat.EverestHarmanStormerConjecture`: canonical open conjecture that `Nat.stormerNumbers` has
  asymptotic natural density `Real.log 2` (Everest and Harman 2008, Conjecture 1.5).

## Main results

- `Nat.isStormerNumber_iff_not_mem_smoothNumbers`,
  `Nat.isStormerNumber_iff_two_mul_le_maxPrimeFac`: smooth-number and `Nat.maxPrimeFac`
  characterizations of Størmer numbers.
- `Nat.not_isStormerNumber_zero`, `Nat.isStormerNumber_one`, `Nat.isStormerNumber_two`,
  `Nat.not_isStormerNumber_three`, `Nat.not_isStormerNumber_seven`: concrete arithmetic
  evaluations.
- `Nat.everestHarmanStormerConjecture_iff_one_lt`,
  `Nat.everestHarmanStormerConjecture_iff_tendsto_card_Icc`: boundary-cutoff and inclusive
  `Set.Icc 1 N` counting formulations equivalent to `Nat.EverestHarmanStormerConjecture`.
- `Nat.EverestHarmanStormerConjecture.hasAsymptoticDensity_compl`,
  `Nat.EverestHarmanStormerConjecture.infinite_compl`: conditional consequences showing that the
  complement `Nat.stormerNumbersᶜ` has asymptotic natural density `1 - Real.log 2` and contains
  infinitely many positive non-Størmer integers.

## References

- G. Everest and G. Harman, *On primitive divisors of $n^2 + b$*, in *Number Theory and
  Polynomials*, London Math. Soc. Lecture Note Ser. **352**, Cambridge Univ. Press, 2008,
  Conjecture 1.5, pp. 142–154, `doi:10.1017/CBO9780511721274.011`.
- D. H. Lehmer, *On a problem of Størmer*, Illinois J. Math. **8** (1964), 57–79,
  `doi:10.1215/ijm/1256067456`.
- A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres
  Bordeaux **5** (1993), no. 2, 411–484, `doi:10.5802/jtnb.101`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. **163**, Amer. Math. Soc., 2015, `doi:10.1090/gsm/163`.
- T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge Tracts in Math.
  **87**, Cambridge Univ. Press, 1986, `doi:10.1017/CBO9780511566042`.
* Matthew Kroesche, Lance L. Littlejohn, Graeme Reinhart, *Carl Størmer and his Numbers*,
  arXiv:2511.03030 (2026) (source licensed under CC BY 4.0).

## Tags

Størmer numbers, smooth numbers, greatest prime factor, asymptotic natural density,
Everest–Harman conjecture
-/

public section

namespace Nat

/-! ### Størmer Numbers and Smooth-Number Characterizations -/

/-- A natural number `n` is a *Størmer number* (`Nat.IsStormerNumber n`) if `1 ≤ n` and `n ^ 2 + 1`
admits a prime divisor `p ≥ 2 * n`. -/
@[expose] def IsStormerNumber (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * n ≤ p

/-- Explicit definition of `Nat.IsStormerNumber`. -/
theorem isStormerNumber_def (n : ℕ) :
    IsStormerNumber n = (1 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * n ≤ p) :=
  rfl

/-- Equivalence characterization of `Nat.IsStormerNumber`. -/
@[simp, grind =]
theorem isStormerNumber_iff {n : ℕ} :
    IsStormerNumber n ↔ 1 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * n ≤ p :=
  Iff.rfl

/-- Every Størmer number is at least `1`. -/
theorem IsStormerNumber.one_le {n : ℕ} (hn : IsStormerNumber n) : 1 ≤ n :=
  hn.1

/-- Every Størmer number is strictly positive. -/
theorem IsStormerNumber.pos {n : ℕ} (hn : IsStormerNumber n) : 0 < n :=
  hn.1

/-- The set of all Størmer numbers `{n : ℕ | Nat.IsStormerNumber n}`. -/
@[expose] def stormerNumbers : Set ℕ :=
  {n : ℕ | IsStormerNumber n}

/-- Explicit definition of `Nat.stormerNumbers`. -/
theorem stormerNumbers_def : stormerNumbers = {n : ℕ | IsStormerNumber n} :=
  rfl

/-- Membership characterization for `Nat.stormerNumbers`. -/
@[simp, grind =]
theorem mem_stormerNumbers_iff {n : ℕ} : n ∈ stormerNumbers ↔ IsStormerNumber n :=
  Iff.rfl

/-- For `1 ≤ n`, `n` is a Størmer number if and only if `n ^ 2 + 1` is not `(2 * n - 1)`-smooth,
i.e. `n ^ 2 + 1 ∉ Nat.smoothNumbers (2 * n)`. -/
theorem isStormerNumber_iff_not_mem_smoothNumbers {n : ℕ} (hn : 1 ≤ n) :
    IsStormerNumber n ↔ n ^ 2 + 1 ∉ Nat.smoothNumbers (2 * n) := by
  rw [isStormerNumber_iff, and_iff_right hn, Nat.mem_smoothNumbers']
  push Not
  rfl

/-- Greatest-prime-factor characterization of Størmer numbers: `n` is a Størmer number if and only
if `1 ≤ n` and `2 * n ≤ (n ^ 2 + 1).maxPrimeFac`. -/
theorem isStormerNumber_iff_two_mul_le_maxPrimeFac {n : ℕ} :
    IsStormerNumber n ↔ 1 ≤ n ∧ 2 * n ≤ (n ^ 2 + 1).maxPrimeFac := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [isStormerNumber_iff_not_mem_smoothNumbers hn1, and_iff_right hn1]
    have hsucc : 2 * n = (2 * n - 1) + 1 := by omega
    rw [hsucc, mem_smoothNumbers_succ_iff_maxPrimeFac_le (by omega),
      and_iff_right (by positivity : n ^ 2 + 1 ≠ 0)]
    omega

/-- `0` is not a Størmer number. -/
theorem not_isStormerNumber_zero : ¬ IsStormerNumber 0 := by
  simp

/-- `1` is a Størmer number (`1 ^ 2 + 1 = 2`, which is prime and at least `2 * 1`). -/
theorem isStormerNumber_one : IsStormerNumber 1 :=
  ⟨le_rfl, 2, Nat.prime_two, dvd_rfl, le_rfl⟩

/-- `2` is a Størmer number (`2 ^ 2 + 1 = 5`, which is prime and at least `2 * 2`). -/
theorem isStormerNumber_two : IsStormerNumber 2 :=
  ⟨by decide, 5, by decide, by decide, by decide⟩

/-- `3` is not a Størmer number (`3 ^ 2 + 1 = 10 = 2 * 5` has prime factors `2, 5 < 6`). -/
theorem not_isStormerNumber_three : ¬ IsStormerNumber 3 := by
  rw [isStormerNumber_iff]
  rintro ⟨_, p, hp, hdvd, hle⟩
  have h10 : (3 : ℕ) ^ 2 + 1 = 2 * 5 := by norm_num
  rw [h10] at hdvd
  rcases hp.dvd_mul.mp hdvd with hp2 | hp5
  · have := Nat.le_of_dvd (by decide) hp2
    omega
  · have := Nat.le_of_dvd (by decide) hp5
    omega

/-- `7` is not a Størmer number (`7 ^ 2 + 1 = 50 = 2 * 5 ^ 2` has prime factors `2, 5 < 14`). -/
theorem not_isStormerNumber_seven : ¬ IsStormerNumber 7 := by
  rw [isStormerNumber_iff]
  rintro ⟨_, p, hp, hdvd, hle⟩
  have h50 : (7 : ℕ) ^ 2 + 1 = 2 * 5 ^ 2 := by norm_num
  rw [h50] at hdvd
  rcases hp.dvd_mul.mp hdvd with hp2 | hp25
  · have := Nat.le_of_dvd (by decide) hp2
    omega
  · have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow hp25
    have := Nat.le_of_dvd (by decide) hp5
    omega

/-! ### The Everest–Harman Asymptotic Density Conjecture -/

private lemma hasAsymptoticDensity_diff_finite_iff {B C : Set ℕ} {d : ℝ} (hC : C.Finite) :
    ProbabilityTheory.HasAsymptoticDensity (B \ C) d ↔
      ProbabilityTheory.HasAsymptoticDensity B d := by
  have hBC_fin : (B ∩ C).Finite := hC.subset Set.inter_subset_right
  have hBC_zero : ProbabilityTheory.HasAsymptoticDensity (B ∩ C) 0 :=
    hBC_fin.hasAsymptoticDensity_zero
  have hdisj : Disjoint (B \ C) (B ∩ C) :=
    Set.disjoint_iff.mpr fun _ ⟨⟨_, hxnC⟩, _, hxC⟩ ↦ hxnC hxC
  have hunion : (B \ C) ∪ (B ∩ C) = B := Set.sdiff_union_inter B C
  constructor
  · intro hdiff
    have hsum := hdiff.union_disjoint hdisj hBC_zero
    rwa [hunion, add_zero] at hsum
  · intro hB
    rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hB hBC_zero ⊢
    have heq : ProbabilityTheory.natInitialDensity (B \ C) =
        fun n ↦ ProbabilityTheory.natInitialDensity B n -
          ProbabilityTheory.natInitialDensity (B ∩ C) n := by
      ext n
      have hu := ProbabilityTheory.natInitialDensity_union_disjoint hdisj n
      rw [hunion] at hu
      linarith
    rw [heq]
    simpa only [sub_zero] using hB.sub hBC_zero

/-- **Everest–Harman Størmer Density Conjecture**: the set `Nat.stormerNumbers` of Størmer numbers
has asymptotic natural density `Real.log 2`.

Reference: G. Everest and G. Harman, *On primitive divisors of $n^2 + b$*, in *Number Theory and
Polynomials*, London Math. Soc. Lecture Note Ser. **352**, Cambridge Univ. Press, 2008,
Conjecture 1.5, pp. 142–154. -/
@[expose] def EverestHarmanStormerConjecture : Prop :=
  ProbabilityTheory.HasAsymptoticDensity stormerNumbers (Real.log 2)

/-- Explicit definition of `Nat.EverestHarmanStormerConjecture`. -/
theorem everestHarmanStormerConjecture_def :
    EverestHarmanStormerConjecture =
      ProbabilityTheory.HasAsymptoticDensity stormerNumbers (Real.log 2) :=
  rfl

/-- Equivalence characterization of `Nat.EverestHarmanStormerConjecture`. -/
@[simp, grind =]
theorem everestHarmanStormerConjecture_iff :
    EverestHarmanStormerConjecture ↔
      ProbabilityTheory.HasAsymptoticDensity stormerNumbers (Real.log 2) :=
  Iff.rfl

/-- Removing the boundary element `1` preserves the Everest–Harman asymptotic density conjecture:
`Nat.EverestHarmanStormerConjecture` holds if and only if `{n : ℕ | 1 < n ∧ Nat.IsStormerNumber n}`
has asymptotic natural density `Real.log 2`. -/
theorem everestHarmanStormerConjecture_iff_one_lt :
    EverestHarmanStormerConjecture ↔
      ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 < n ∧ IsStormerNumber n} (Real.log 2) := by
  have hset : {n : ℕ | 1 < n ∧ IsStormerNumber n} = stormerNumbers \ {1} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_stormerNumbers_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hs⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, _⟩ ↦ ⟨?_, hs⟩⟩
    have := hs.one_le
    omega
  rw [everestHarmanStormerConjecture_iff, hset,
    hasAsymptoticDensity_diff_finite_iff (Set.finite_singleton 1)]

private lemma card_filter_stormer_range_le_Icc [DecidablePred (· ∈ stormerNumbers)] (N : ℕ) :
    ((Finset.range N).filter (· ∈ stormerNumbers)).card ≤
      ((Finset.Icc 1 N).filter (· ∈ stormerNumbers)).card := by
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  rw [Finset.mem_filter, Finset.mem_Icc]
  have hk1 : 1 ≤ k := (mem_stormerNumbers_iff.mp hk.2).one_le
  exact ⟨⟨hk1, by omega⟩, hk.2⟩

private lemma card_filter_stormer_Icc_le_range_add_one [DecidablePred (· ∈ stormerNumbers)]
    (N : ℕ) :
    ((Finset.Icc 1 N).filter (· ∈ stormerNumbers)).card ≤
      ((Finset.range N).filter (· ∈ stormerNumbers)).card + 1 := by
  have hsub : (Finset.Icc 1 N).filter (· ∈ stormerNumbers) ⊆
      insert N ((Finset.range N).filter (· ∈ stormerNumbers)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.1.2 with rfl | hlt
    · exact Finset.mem_insert_self k _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Inclusive interval-counting formulation of the Everest–Harman conjecture:
`Nat.EverestHarmanStormerConjecture` holds if and only if the proportion of Størmer numbers in
`Set.Icc 1 N` tends to `Real.log 2` as `N → ∞`. -/
theorem everestHarmanStormerConjecture_iff_tendsto_card_Icc :
    EverestHarmanStormerConjecture ↔
      Filter.Tendsto
        (fun N : ℕ ↦ ((Set.Icc 1 N ∩ stormerNumbers).ncard : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.log 2)) := by
  classical
  rw [everestHarmanStormerConjecture_iff, ProbabilityTheory.hasAsymptoticDensity_iff]
  let f : ℕ → ℝ := ProbabilityTheory.natInitialDensity stormerNumbers
  let g : ℕ → ℝ :=
    fun N : ℕ ↦ (((Finset.Icc 1 N).filter (· ∈ stormerNumbers)).card : ℝ) / (N : ℝ)
  have hncard : ∀ N : ℕ,
      ((Set.Icc 1 N ∩ stormerNumbers).ncard : ℝ) / (N : ℝ) = g N := fun N ↦ by
    have hfin : (Set.Icc 1 N ∩ stormerNumbers).Finite :=
      (Set.finite_Icc 1 N).subset Set.inter_subset_left
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have hfinset : hfin.toFinset = (Finset.Icc 1 N).filter (· ∈ stormerNumbers) := by
      ext k
      simp [Finset.mem_filter, Finset.mem_Icc]
    rw [hfinset]
  -- Step 1: Bound `0 ≤ g N - f N ≤ 1 / N` since `stormerNumbers` only adds `{N}` on `[1, N]`.
  have hdiff_tendsto : Filter.Tendsto (fun N : ℕ ↦ g N - f N) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) tendsto_one_div_atTop_nhds_zero_nat
    · dsimp only [f, g]
      rw [ProbabilityTheory.natInitialDensity_def,
        ProbabilityTheory.natInitialCount_eq_card_filter]
      have hle : (((Finset.range N).filter (· ∈ stormerNumbers)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (· ∈ stormerNumbers)).card : ℝ) := by
        exact_mod_cast card_filter_stormer_range_le_Icc N
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right hle (Nat.cast_nonneg N))
    · dsimp only [f, g]
      rw [ProbabilityTheory.natInitialDensity_def,
        ProbabilityTheory.natInitialCount_eq_card_filter, ← sub_div]
      have hcast : (((Finset.Icc 1 N).filter (· ∈ stormerNumbers)).card : ℝ) ≤
          (((Finset.range N).filter (· ∈ stormerNumbers)).card : ℝ) + 1 := by
        exact_mod_cast card_filter_stormer_Icc_le_range_add_one N
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  -- Step 2: Transfer convergence across the vanishing boundary discrepancy `g N - f N → 0`.
  simp_rw [hncard]
  constructor
  · intro hf
    simpa [f, g] using hf.add hdiff_tendsto
  · intro hg
    simpa [f, g] using hg.sub hdiff_tendsto

/-- Assuming `Nat.EverestHarmanStormerConjecture`, the complement `Nat.stormerNumbersᶜ` has
asymptotic natural density `1 - Real.log 2`. -/
theorem EverestHarmanStormerConjecture.hasAsymptoticDensity_compl
    (h : EverestHarmanStormerConjecture) :
    ProbabilityTheory.HasAsymptoticDensity stormerNumbersᶜ (1 - Real.log 2) :=
  (everestHarmanStormerConjecture_iff.mp h).compl

/-- Assuming `Nat.EverestHarmanStormerConjecture`, there are infinitely many positive integers `n`
that are not Størmer numbers (equivalently, infinitely many `n ≥ 1` with `n ^ 2 + 1`
`(2 * n - 1)`-smooth). -/
theorem EverestHarmanStormerConjecture.infinite_compl
    (h : EverestHarmanStormerConjecture) :
    {n : ℕ | 1 ≤ n ∧ ¬ IsStormerNumber n}.Infinite := by
  have hpos : 0 < 1 - Real.log 2 := sub_pos.mpr (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hinf_compl : stormerNumbersᶜ.Infinite :=
    h.hasAsymptoticDensity_compl.infinite_of_pos hpos
  have hset : {n : ℕ | 1 ≤ n ∧ ¬ IsStormerNumber n} = stormerNumbersᶜ \ {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_compl_iff, mem_stormerNumbers_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hns⟩ ↦ ⟨hns, by omega⟩, fun ⟨hns, _⟩ ↦ ⟨by omega, hns⟩⟩
  rw [hset]
  exact hinf_compl.sdiff (Set.finite_singleton 0)

end Nat
