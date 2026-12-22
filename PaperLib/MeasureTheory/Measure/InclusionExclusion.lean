/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Count

/-!
# Finite-Measure Inclusion--Exclusion and Bonferroni Inequalities

This module proves the inclusion--exclusion principle, general even- and odd-order Bonferroni
truncation inequalities, and second-order unordered and ordered-pair Bonferroni lower bounds for
finite families of `NullMeasurableSet`s on a finite measure space `[IsFiniteMeasure μ]`, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.MeasureTheory.measureReal_biUnion_eq_inclusionExclusion`: the inclusion--exclusion
  identity expressing `μ.real (⋃ i ∈ I, s i)` as the alternating sum over `k ∈ Finset.Icc 1 I.card`
  of `(-1) ^ (k - 1) * ∑ t ∈ I.powersetCard k, μ.real (⋂ i ∈ t, s i)`.
* `PaperLib.MeasureTheory.bonferroni_lower_measureReal_biUnion`: even-order (`2 * m`) Bonferroni
  lower bound on `μ.real (⋃ i ∈ I, s i)`.
* `PaperLib.MeasureTheory.bonferroni_upper_measureReal_biUnion`: odd-order (`2 * m + 1`) Bonferroni
  upper bound on `μ.real (⋃ i ∈ I, s i)`.
* `PaperLib.MeasureTheory.sum_sub_powersetCard_two_le_measureReal_biUnion`: second-order
  unordered-pair Bonferroni lower bound without an ordering on the index type `ι`.
* `PaperLib.MeasureTheory.sum_sub_pair_le_measureReal_biUnion`: second-order ordered-pair Bonferroni
  lower bound over `I : Finset ι` with `[LinearOrder ι]`.
* `PaperLib.MeasureTheory.sum_sub_pair_le_measureReal_iUnion`: second-order ordered-pair Bonferroni
  lower bound over `[Fintype ι] [LinearOrder ι]`.

## References

* Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999,
  ISBN 0-471-19745-9, doi:10.1002/9780470316962.
* Janos Galambos, "Bonferroni Inequalities", *The Annals of Probability* 5 (1977), no. 4,
  577--581, doi:10.1214/aop/1176995765.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  ISBN 978-3-030-61871-1, doi:10.1007/978-3-030-61871-1.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).

## Tags

inclusion-exclusion, Bonferroni inequality, finite measure, null-measurable set
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section CombinatorialHelpers

private lemma sum_powersetCard_indicator_one_nat {Ω ι : Type*} (I : Finset ι) (s : ι → Set Ω)
    (k : ℕ) (ω : Ω) :
    ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω =
      (by classical exact (I.filter (fun i ↦ ω ∈ s i)).card.choose k) := by
  classical
  let T : Finset ι := I.filter (fun i ↦ ω ∈ s i)
  have hfilt : (I.powersetCard k).filter (fun t ↦ ω ∈ ⋂ i ∈ t, s i) = T.powersetCard k := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Set.mem_iInter, T]
    exact ⟨fun ⟨⟨htI, hcard⟩, hmem⟩ ↦
        ⟨fun i hi ↦ Finset.mem_filter.mpr ⟨htI hi, hmem i hi⟩, hcard⟩,
      fun ⟨htT, hcard⟩ ↦ ⟨⟨fun i hi ↦ (Finset.mem_filter.mp (htT hi)).1, hcard⟩,
        fun i hi ↦ (Finset.mem_filter.mp (htT hi)).2⟩⟩
  calc
    ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω
        = ∑ t ∈ I.powersetCard k, if ω ∈ ⋂ i ∈ t, s i then 1 else 0 :=
          Finset.sum_congr rfl fun t _ ↦ by by_cases h : ω ∈ ⋂ i ∈ t, s i <;> simp [h]
    _ = ((I.powersetCard k).filter (fun t ↦ ω ∈ ⋂ i ∈ t, s i)).card := by
          rw [Finset.card_filter]
    _ = (T.powersetCard k).card := by rw [hfilt]
    _ = T.card.choose k := Finset.card_powersetCard k T

private lemma one_sub_sum_Icc_neg_one_pow_mul_choose (r m : ℕ) :
    1 - ∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (k - 1) * ((r + 1).choose k : ℝ) =
      (-1 : ℝ) ^ m * (r.choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.add_sub_cancel]
    have hpas : (r + 1).choose (m + 1) = r.choose m + r.choose (m + 1) :=
      Nat.choose_succ_succ r m
    have ih' : ∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (k - 1) * ((r + 1).choose k : ℝ) =
        1 - (-1 : ℝ) ^ m * (r.choose m : ℝ) := by linarith
    rw [ih', hpas]
    push_cast
    ring

private lemma sum_Icc_neg_one_pow_eq_odd_sub_even (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) * f k =
      ∑ k ∈ (Finset.Icc 1 N).filter Odd, f k -
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ ¬ Odd k), f k := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Odd]
  have hodd :
      ∑ k ∈ (Finset.Icc 1 N).filter Odd, (-1 : ℝ) ^ (k - 1) * f k =
        ∑ k ∈ (Finset.Icc 1 N).filter Odd, f k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk_odd⟩ := Finset.mem_filter.mp hk
    obtain ⟨j, rfl⟩ := hk_odd
    have hpow : (-1 : ℝ) ^ (2 * j + 1 - 1) = 1 := by
      rw [Nat.add_sub_cancel, pow_mul]
      norm_num
    rw [hpow, one_mul]
  have heven :
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ ¬ Odd k), (-1 : ℝ) ^ (k - 1) * f k =
        -∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ ¬ Odd k), f k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hmem, hk_nodd⟩ := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hmem).1
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hk_nodd
    have hpow : (-1 : ℝ) ^ (k - 1) = -1 := by
      rw [show k - 1 = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [hpow, neg_one_mul]
  rw [hodd, heven]
  ring

private lemma pointwise_sieve_real {Ω ι : Type*} (I : Finset ι) (s : ι → Set Ω)
    (N : ℕ) (ω : Ω) :
    let oddN : ℕ :=
      ∑ k ∈ (Finset.Icc 1 N).filter Odd,
        ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω
    let evenN : ℕ :=
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ ¬ Odd k),
        ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω
    let indU : ℕ := (⋃ i ∈ I, s i).indicator (1 : Ω → ℕ) ω
    ((indU + evenN : ℕ) : ℝ) - (oddN : ℝ) =
      by classical
         exact if (I.filter (fun i ↦ ω ∈ s i)).card = 0 then 0
           else (-1 : ℝ) ^ N * (((I.filter (fun i ↦ ω ∈ s i)).card - 1).choose N : ℝ) := by
  classical
  intro oddN evenN indU
  set T : Finset ι := I.filter (fun i ↦ ω ∈ s i)
  have hsum :
      (oddN : ℝ) - (evenN : ℝ) =
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) * (T.card.choose k : ℝ) := by
    rw [sum_Icc_neg_one_pow_eq_odd_sub_even]
    simp only [oddN, evenN, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · exact_mod_cast sum_powersetCard_indicator_one_nat I s k ω
    · exact_mod_cast sum_powersetCard_indicator_one_nat I s k ω
  have hmemU : ω ∈ ⋃ i ∈ I, s i ↔ 0 < T.card := by
    simp only [Set.mem_iUnion, exists_prop, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, T]
  by_cases h0 : T.card = 0
  · simp only [h0, ↓reduceIte]
    have hnot : ω ∉ ⋃ i ∈ I, s i := by rw [hmemU]; omega
    have hind0 : indU = 0 := by simp [indU, hnot]
    have hsum0 : ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) * (T.card.choose k : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [h0, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    have hoe : (oddN : ℝ) - (evenN : ℝ) = 0 := hsum.trans hsum0
    rw [Nat.cast_add, hind0, Nat.cast_zero, zero_add]
    linarith
  · simp only [h0, ↓reduceIte]
    have hmem : ω ∈ ⋃ i ∈ I, s i := hmemU.mpr (Nat.pos_of_ne_zero h0)
    have hind1 : indU = 1 := by simp [indU, hmem]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hchoose := one_sub_sum_Icc_neg_one_pow_mul_choose r N
    have hsub : T.card - 1 = r := by omega
    have hT : T.card = r + 1 := by omega
    rw [← hT, ← hsub] at hchoose
    rw [Nat.cast_add, hind1, Nat.cast_one]
    linarith

private lemma natCast_indicator_one {Ω : Type*} (E : Set Ω) (ω : Ω) :
    ((E.indicator (1 : Ω → ℕ) ω : ℕ) : ℝ≥0∞) = E.indicator (1 : Ω → ℝ≥0∞) ω := by
  by_cases h : ω ∈ E <;> simp [h]

private lemma indicator_biUnion_add_even_eq_odd {Ω ι : Type*} (I : Finset ι) (s : ι → Set Ω)
    (ω : Ω) :
    (⋃ i ∈ I, s i).indicator (1 : Ω → ℝ≥0∞) ω +
        ∑ k ∈ (Finset.Icc 1 I.card).filter (fun k ↦ ¬ Odd k),
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω =
      ∑ k ∈ (Finset.Icc 1 I.card).filter Odd,
        ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω := by
  classical
  have hreal := pointwise_sieve_real I s I.card ω
  have hzero :
      (if (I.filter (fun i ↦ ω ∈ s i)).card = 0 then (0 : ℝ)
        else (-1 : ℝ) ^ I.card *
          (((I.filter (fun i ↦ ω ∈ s i)).card - 1).choose I.card : ℝ)) = 0 := by
    split_ifs with h0
    · rfl
    · have hle : (I.filter (fun i ↦ ω ∈ s i)).card ≤ I.card := Finset.card_filter_le I _
      have hlt : (I.filter (fun i ↦ ω ∈ s i)).card - 1 < I.card := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [hzero] at hreal
  have hnat :
      (⋃ i ∈ I, s i).indicator (1 : Ω → ℕ) ω +
          ∑ k ∈ (Finset.Icc 1 I.card).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω =
        ∑ k ∈ (Finset.Icc 1 I.card).filter Odd,
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω := by
    exact_mod_cast sub_eq_zero.mp hreal
  have hcast := congrArg (Nat.cast : ℕ → ℝ≥0∞) hnat
  simpa only [Nat.cast_add, Nat.cast_sum, natCast_indicator_one] using hcast

private lemma sum_odd_le_indicator_biUnion_add_even {Ω ι : Type*} (I : Finset ι) (s : ι → Set Ω)
    (m : ℕ) (ω : Ω) :
    ∑ k ∈ (Finset.Icc 1 (2 * m)).filter Odd,
        ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω ≤
      (⋃ i ∈ I, s i).indicator (1 : Ω → ℝ≥0∞) ω +
        ∑ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k ↦ ¬ Odd k),
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω := by
  classical
  have hreal := pointwise_sieve_real I s (2 * m) ω
  have hnonneg :
      (0 : ℝ) ≤
        if (I.filter (fun i ↦ ω ∈ s i)).card = 0 then 0
        else (-1 : ℝ) ^ (2 * m) *
          (((I.filter (fun i ↦ ω ∈ s i)).card - 1).choose (2 * m) : ℝ) := by
    split_ifs with h0
    · exact le_rfl
    · rw [pow_mul, neg_one_sq, one_pow, one_mul]
      exact Nat.cast_nonneg _
  have hnat :
      ∑ k ∈ (Finset.Icc 1 (2 * m)).filter Odd,
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω ≤
        (⋃ i ∈ I, s i).indicator (1 : Ω → ℕ) ω +
          ∑ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω := by
    exact_mod_cast sub_nonneg.mp (hreal ▸ hnonneg)
  have hcast :
      ((∑ k ∈ (Finset.Icc 1 (2 * m)).filter Odd,
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ≥0∞) ≤
        (((⋃ i ∈ I, s i).indicator (1 : Ω → ℕ) ω +
          ∑ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr hnat
  simpa only [Nat.cast_add, Nat.cast_sum, natCast_indicator_one] using hcast

private lemma indicator_biUnion_add_even_le_odd {Ω ι : Type*} (I : Finset ι) (s : ι → Set Ω)
    (m : ℕ) (ω : Ω) :
    (⋃ i ∈ I, s i).indicator (1 : Ω → ℝ≥0∞) ω +
        ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ ¬ Odd k),
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω ≤
      ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Odd,
        ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω := by
  classical
  have hreal := pointwise_sieve_real I s (2 * m + 1) ω
  have hnonpos :
      (if (I.filter (fun i ↦ ω ∈ s i)).card = 0 then (0 : ℝ)
        else (-1 : ℝ) ^ (2 * m + 1) *
          (((I.filter (fun i ↦ ω ∈ s i)).card - 1).choose (2 * m + 1) : ℝ)) ≤ 0 := by
    split_ifs with h0
    · exact le_rfl
    · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hnat :
      (⋃ i ∈ I, s i).indicator (1 : Ω → ℕ) ω +
          ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω ≤
        ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Odd,
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω := by
    exact_mod_cast sub_nonpos.mp (hreal ▸ hnonpos)
  have hcast :
      (((⋃ i ∈ I, s i).indicator (1 : Ω → ℕ) ω +
          ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ≥0∞) ≤
        ((∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Odd,
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℕ) ω : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr hnat
  simpa only [Nat.cast_add, Nat.cast_sum, natCast_indicator_one] using hcast

end CombinatorialHelpers

section MeasureHelpers

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma nullMeasurableSet_biUnion_finset {μ : Measure Ω} (I : Finset ι)
    {s : ι → Set Ω} (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) :
    NullMeasurableSet (⋃ i ∈ I, s i) μ :=
  NullMeasurableSet.biUnion (Finset.countable_toSet I) hs

private lemma nullMeasurableSet_biInter_subset {μ : Measure Ω} {I t : Finset ι}
    {s : ι → Set Ω} (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) (ht : t ⊆ I) :
    NullMeasurableSet (⋂ i ∈ t, s i) μ :=
  NullMeasurableSet.biInter (Finset.countable_toSet t) fun i hi ↦ hs i (ht hi)

private lemma aemeasurable_indicator_one {μ : Measure Ω} {E : Set Ω}
    (hE : NullMeasurableSet E μ) :
    AEMeasurable (E.indicator (1 : Ω → ℝ≥0∞)) μ :=
  (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).mpr hE

private lemma aemeasurable_sum_powersetCard_indicator {μ : Measure Ω} (I : Finset ι)
    (s : ι → Set Ω) (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) (k : ℕ) :
    AEMeasurable
      (fun ω ↦ ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) μ := by
  refine Finset.aemeasurable_fun_sum (I.powersetCard k) fun t ht ↦
    aemeasurable_indicator_one
      (nullMeasurableSet_biInter_subset hs (Finset.mem_powersetCard.mp ht).1)

private lemma lintegral_sum_powersetCard_indicator_one {μ : Measure Ω} (I : Finset ι)
    (s : ι → Set Ω) (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) (K : Finset ℕ) :
    ∫⁻ ω, (∑ k ∈ K, ∑ t ∈ I.powersetCard k,
        (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ =
      ∑ k ∈ K, ∑ t ∈ I.powersetCard k, μ (⋂ i ∈ t, s i) := by
  have h1 := lintegral_finsetSum' (μ := μ) K (f := fun k ω ↦
      ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω)
    fun k _ ↦ aemeasurable_sum_powersetCard_indicator I s hs k
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := lintegral_finsetSum' (μ := μ) (I.powersetCard k) (f := fun t ω ↦
      (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω)
    fun t ht ↦ aemeasurable_indicator_one
      (nullMeasurableSet_biInter_subset hs (Finset.mem_powersetCard.mp ht).1)
  rw [h2]
  exact Finset.sum_congr rfl fun t ht ↦
    lintegral_indicator_one₀ (nullMeasurableSet_biInter_subset hs (Finset.mem_powersetCard.mp ht).1)

private lemma sum_powersetCard_measure_ne_top {μ : Measure Ω} [IsFiniteMeasure μ]
    (I : Finset ι) (s : ι → Set Ω) (K : Finset ℕ) :
    ∑ k ∈ K, ∑ t ∈ I.powersetCard k, μ (⋂ i ∈ t, s i) ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _

private lemma toReal_sum_powersetCard_measure {μ : Measure Ω} [IsFiniteMeasure μ]
    (I : Finset ι) (s : ι → Set Ω) (K : Finset ℕ) :
    (∑ k ∈ K, ∑ t ∈ I.powersetCard k, μ (⋂ i ∈ t, s i)).toReal =
      ∑ k ∈ K, ∑ t ∈ I.powersetCard k, μ.real (⋂ i ∈ t, s i) := by
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  simp only [measureReal_def]

end MeasureHelpers

section InclusionExclusionAndBonferroni

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Finite-measure inclusion--exclusion principle** for a `Finset`-indexed family of
`NullMeasurableSet`s under `[IsFiniteMeasure μ]`. -/
theorem measureReal_biUnion_eq_inclusionExclusion
    (I : Finset ι) (s : ι → Set Ω) (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) :
    μ.real (⋃ i ∈ I, s i) =
      ∑ k ∈ Finset.Icc 1 I.card, (-1 : ℝ) ^ (k - 1) *
        ∑ t ∈ I.powersetCard k, μ.real (⋂ i ∈ t, s i) := by
  have hU : NullMeasurableSet (⋃ i ∈ I, s i) μ := nullMeasurableSet_biUnion_finset I hs
  have hint_eq :
      ∫⁻ ω, ((⋃ i ∈ I, s i).indicator (1 : Ω → ℝ≥0∞) ω +
          ∑ k ∈ (Finset.Icc 1 I.card).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ =
        ∫⁻ ω, (∑ k ∈ (Finset.Icc 1 I.card).filter Odd,
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ := by
    congr 1; ext ω; exact indicator_biUnion_add_even_eq_odd I s ω
  rw [lintegral_add_left' (aemeasurable_indicator_one hU),
    lintegral_indicator_one₀ hU, lintegral_sum_powersetCard_indicator_one I s hs,
    lintegral_sum_powersetCard_indicator_one I s hs] at hint_eq
  have htoReal := congrArg ENNReal.toReal hint_eq
  rw [ENNReal.toReal_add (measure_ne_top μ _) (sum_powersetCard_measure_ne_top I s _),
    toReal_sum_powersetCard_measure, toReal_sum_powersetCard_measure, ← measureReal_def] at htoReal
  rw [sum_Icc_neg_one_pow_eq_odd_sub_even]
  linarith

/-- **Even-order Bonferroni lower bound** for a `Finset`-indexed family of `NullMeasurableSet`s
under `[IsFiniteMeasure μ]`. -/
theorem bonferroni_lower_measureReal_biUnion
    (I : Finset ι) (s : ι → Set Ω) (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) *
        ∑ t ∈ I.powersetCard k, μ.real (⋂ i ∈ t, s i) ≤
      μ.real (⋃ i ∈ I, s i) := by
  have hU : NullMeasurableSet (⋃ i ∈ I, s i) μ := nullMeasurableSet_biUnion_finset I hs
  have hint_le :
      ∫⁻ ω, (∑ k ∈ (Finset.Icc 1 (2 * m)).filter Odd,
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ ≤
        ∫⁻ ω, ((⋃ i ∈ I, s i).indicator (1 : Ω → ℝ≥0∞) ω +
          ∑ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ :=
    lintegral_mono (sum_odd_le_indicator_biUnion_add_even I s m)
  rw [lintegral_add_left' (aemeasurable_indicator_one hU),
    lintegral_indicator_one₀ hU, lintegral_sum_powersetCard_indicator_one I s hs,
    lintegral_sum_powersetCard_indicator_one I s hs] at hint_le
  have hR_ne :
      μ (⋃ i ∈ I, s i) +
        ∑ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k ↦ ¬ Odd k),
          ∑ t ∈ I.powersetCard k, μ (⋂ i ∈ t, s i) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, sum_powersetCard_measure_ne_top I s _⟩
  have htoReal := ENNReal.toReal_mono hR_ne hint_le
  rw [ENNReal.toReal_add (measure_ne_top μ _) (sum_powersetCard_measure_ne_top I s _),
    toReal_sum_powersetCard_measure, toReal_sum_powersetCard_measure, ← measureReal_def] at htoReal
  rw [sum_Icc_neg_one_pow_eq_odd_sub_even]
  linarith

/-- **Odd-order Bonferroni upper bound** for a `Finset`-indexed family of `NullMeasurableSet`s
under `[IsFiniteMeasure μ]`. -/
theorem bonferroni_upper_measureReal_biUnion
    (I : Finset ι) (s : ι → Set Ω) (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) (m : ℕ) :
    μ.real (⋃ i ∈ I, s i) ≤
      ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) *
        ∑ t ∈ I.powersetCard k, μ.real (⋂ i ∈ t, s i) := by
  have hU : NullMeasurableSet (⋃ i ∈ I, s i) μ := nullMeasurableSet_biUnion_finset I hs
  have hint_le :
      ∫⁻ ω, ((⋃ i ∈ I, s i).indicator (1 : Ω → ℝ≥0∞) ω +
          ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ ¬ Odd k),
            ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ ≤
        ∫⁻ ω, (∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Odd,
          ∑ t ∈ I.powersetCard k, (⋂ i ∈ t, s i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ :=
    lintegral_mono (indicator_biUnion_add_even_le_odd I s m)
  rw [lintegral_add_left' (aemeasurable_indicator_one hU),
    lintegral_indicator_one₀ hU, lintegral_sum_powersetCard_indicator_one I s hs,
    lintegral_sum_powersetCard_indicator_one I s hs] at hint_le
  have htoReal := ENNReal.toReal_mono (sum_powersetCard_measure_ne_top I s _) hint_le
  rw [ENNReal.toReal_add (measure_ne_top μ _) (sum_powersetCard_measure_ne_top I s _),
    toReal_sum_powersetCard_measure, toReal_sum_powersetCard_measure, ← measureReal_def] at htoReal
  rw [sum_Icc_neg_one_pow_eq_odd_sub_even]
  linarith

end InclusionExclusionAndBonferroni

section SecondOrderPairBounds

private lemma sum_powersetCard_one_measureReal {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (s : ι → Set Ω) :
    ∑ t ∈ I.powersetCard 1, μ.real (⋂ i ∈ t, s i) = ∑ i ∈ I, μ.real (s i) := by
  classical
  symm
  refine Finset.sum_nbij (fun i ↦ ({i} : Finset ι))
    (fun i hi ↦ Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hi, rfl⟩)
    (fun a _ b _ h ↦ Finset.singleton_injective h)
    (fun t ht ↦ ?_)
    (fun i _ ↦ by simp)
  obtain ⟨htI, hcard⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  exact ⟨a, htI (Finset.mem_singleton_self a), rfl⟩

/-- **Second-order unordered-pair Bonferroni lower bound** (`m = 1`) without requiring an ordering
on the index type `ι`. -/
theorem sum_sub_powersetCard_two_le_measureReal_biUnion
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (I : Finset ι) (s : ι → Set Ω) (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) :
    ∑ i ∈ I, μ.real (s i) - ∑ t ∈ I.powersetCard 2, μ.real (⋂ i ∈ t, s i) ≤
      μ.real (⋃ i ∈ I, s i) := by
  have hbonf := bonferroni_lower_measureReal_biUnion I s hs 1
  rw [show (2 * 1 : ℕ) = 2 by rfl, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self,
    Finset.sum_singleton] at hbonf
  norm_num at hbonf
  rw [sum_powersetCard_one_measureReal] at hbonf
  linarith

/-- **Second-order ordered-pair Bonferroni lower bound** over a `Finset` of a linearly ordered
index type `ι`. -/
theorem sum_sub_pair_le_measureReal_biUnion
    {Ω ι : Type*} [LinearOrder ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (I : Finset ι) (s : ι → Set Ω) (hs : ∀ i ∈ I, NullMeasurableSet (s i) μ) :
    ∑ i ∈ I, μ.real (s i) -
        ∑ p ∈ (I ×ˢ I).filter (fun p : ι × ι ↦ p.1 < p.2), μ.real (s p.1 ∩ s p.2) ≤
      μ.real (⋃ i ∈ I, s i) := by
  have hpair :
      ∑ p ∈ (I ×ˢ I).filter (fun p : ι × ι ↦ p.1 < p.2), μ.real (s p.1 ∩ s p.2) =
        ∑ t ∈ I.powersetCard 2, μ.real (⋂ i ∈ t, s i) := by
    refine Finset.sum_nbij (fun p : ι × ι ↦ ({p.1, p.2} : Finset ι))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun t ht ↦ ?_) (fun p _ ↦ ?_)
    · obtain ⟨hp_prod, hp_lt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hp_lt.ne⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp1
      · rwa [Finset.mem_singleton.mp hx]
    · dsimp only at h
      obtain ⟨_, hp₁_lt⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hp₂_lt⟩ := Finset.mem_filter.mp hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset ι) := h ▸ Finset.mem_insert_self _ _
      have h2 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset ι) := h.symm ▸ Finset.mem_insert_self _ _
      have hfsts : p₁.1 = p₂.1 := by
        rcases Finset.mem_insert.mp h1 with h11 | h12
        · exact h11
        · rcases Finset.mem_insert.mp h2 with h21 | h22
          · exact h21.symm
          · exfalso
            have h12' : p₁.1 = p₂.2 := Finset.mem_singleton.mp h12
            have h22' : p₂.1 = p₁.2 := Finset.mem_singleton.mp h22
            exact lt_asymm (hp₁_lt.trans_eq h22'.symm) (hp₂_lt.trans_eq h12'.symm)
      have hsnd_mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset ι) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hsnd_mem with h12 | h22
      · exfalso; exact hp₁_lt.ne (hfsts.trans h12.symm)
      · exact Prod.ext hfsts (Finset.mem_singleton.mp h22)
    · obtain ⟨htI, hcard⟩ := Finset.mem_powersetCard.mp ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have haI : a ∈ I := htI (Finset.mem_insert_self _ _)
      have hbI : b ∈ I := htI (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haI, hbI⟩, hab_lt⟩, rfl⟩
      · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbI, haI⟩, hba_lt⟩, ?_⟩
        exact Finset.pair_comm b a
    · simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
        Set.iInter_iInter_eq_left]
  rw [hpair]
  exact sum_sub_powersetCard_two_le_measureReal_biUnion I s hs

/-- **Second-order ordered-pair Bonferroni lower bound** over a finite linearly ordered index
type `ι`. -/
theorem sum_sub_pair_le_measureReal_iUnion
    {Ω ι : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : ι → Set Ω) (hs : ∀ i : ι, NullMeasurableSet (s i) μ) :
    ∑ i : ι, μ.real (s i) -
        ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), μ.real (s p.1 ∩ s p.2) ≤
      μ.real (⋃ i : ι, s i) := by
  have h := sum_sub_pair_le_measureReal_biUnion (Finset.univ : Finset ι) s (fun i _ ↦ hs i)
  simpa only [Finset.univ_product_univ, Finset.mem_univ, Set.iUnion_true] using h

end SecondOrderPairBounds

/-! ### Non-vacuity and strict-improvement check -/

example :
    let μ : Measure (Fin 3) := Measure.count
    let s : Fin 3 → Set (Fin 3) := ![({0, 1} : Set (Fin 3)), {0, 2}, {0, 1, 2}]
    (∀ i, NullMeasurableSet (s i) μ) ∧
      0 < ∑ i : Fin 3, μ.real (s i) -
        ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2), μ.real (s p.1 ∩ s p.2) ∧
      ∑ i : Fin 3, μ.real (s i) -
        ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2), μ.real (s p.1 ∩ s p.2) <
        μ.real (⋃ i : Fin 3, s i) ∧
      μ.real (⋃ i : Fin 3, s i) < ∑ i : Fin 3, μ.real (s i) := by
  intro μ s
  have hnull : ∀ i, NullMeasurableSet (s i) μ :=
    fun _ ↦ (MeasurableSet.of_discrete).nullMeasurableSet
  have h_union : μ.real (⋃ i : Fin 3, s i) = 3 := by
    have hu : (⋃ i : Fin 3, s i) = Set.univ := by
      ext x
      refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      fin_cases x
      · exact Set.mem_iUnion.mpr ⟨0, by simp [s]⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [s]⟩
      · exact Set.mem_iUnion.mpr ⟨1, by simp [s]⟩
    rw [hu, measureReal_def, Measure.count_univ]
    norm_num
  have hs0 : μ.real (s 0) = 2 := by
    rw [show s 0 = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) by simp [s],
      measureReal_def, Measure.count_apply_finset]
    norm_num
  have hs1 : μ.real (s 1) = 2 := by
    rw [show s 1 = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) by simp [s],
      measureReal_def, Measure.count_apply_finset]
    norm_num
  have hs2 : μ.real (s 2) = 3 := by
    rw [show s 2 = (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) by simp [s],
      measureReal_def, Measure.count_apply_finset]
    norm_num
  have hsum1 : ∑ i : Fin 3, μ.real (s i) = 7 := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hs0, hs1, hs2]
    norm_num
  have hsum2 :
      ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2), μ.real (s p.1 ∩ s p.2) = 5 := by
    have h01 : μ.real (s 0 ∩ s 1) = 1 := by
      have : s 0 ∩ s 1 = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
        ext x; fin_cases x <;> simp [s]
      rw [this, measureReal_def, Measure.count_apply_finset]; norm_num
    have h02 : μ.real (s 0 ∩ s 2) = 2 := by
      have : s 0 ∩ s 2 = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
        ext x; fin_cases x <;> simp [s]
      rw [this, measureReal_def, Measure.count_apply_finset]; norm_num
    have h12 : μ.real (s 1 ∩ s 2) = 2 := by
      have : s 1 ∩ s 2 = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        ext x; fin_cases x <;> simp [s]
      rw [this, measureReal_def, Measure.count_apply_finset]; norm_num
    have hfilt :
        (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2)) =
          {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h01, h02, h12]
    norm_num
  refine ⟨hnull, ?_, ?_, ?_⟩ <;> linarith

end PaperLib.MeasureTheory
