/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Uniform
public import PaperLib.Statistics.Dependence.Correlation

/-!
# Finite-Sample Midranks and Spearman Rank Correlation

This module develops finite-sample midranks (average ranks for ties) and the finite-sample
Spearman rank correlation coefficient on real tuples `Fin W → ℝ`, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-Sample Midranks**: Definition `PaperLib.ProbabilityTheory.sampleMidrank` assigning to
   index `k : Fin W` the average 1-based rank
   `(#{i | u i < u k} + #{i | u i ≤ u k} + 1) / 2`, constant evaluation, permutation equivariance,
   strict monotone invariance, strict antitone reflection, order monotonicity and strict
   monotonicity, identification with `((Tuple.sort u).symm k : ℝ) + 1` on injective tuples, exact
   tie-invariant rank sum `W * (W + 1) / 2`, unit-interval `[1, W]` bounds, and the tie-free
   sum-of-squares identity.
2. **Finite-Sample Spearman Rank Correlation**: Definition
   `PaperLib.ProbabilityTheory.sampleSpearmanCorr` as the Pearson linear correlation of
   `sampleMidrank u` and `sampleMidrank v` under the uniform discrete probability measure
   `Measure.uniformOfFinset Finset.univ` on `Fin W` (evaluating to `0` when `W = 0`), symmetry,
   `[-1, 1]` range bounds, vanishing on constant samples, strict monotone invariance, strict
   antitone sign reversal, simultaneous permutation invariance, unit self-correlation on
   non-constant samples, and the classical tie-free rank-difference formula
   `1 - 6 * ∑ k, (R k - S k) ^ 2 / (W * (W ^ 2 - 1))` for `W ≥ 2`.
3. **Concrete Non-Degenerate `Fin 4` Examples**: Exact evaluations on strictly monotone, strictly
   antitone, interior tie-free, and tied `Fin 4` samples (including separation from the tie-free
   formula in the presence of ties).

## Main definitions

* `PaperLib.ProbabilityTheory.sampleMidrank`: finite-sample midrank with ties resolved by averaging.
* `PaperLib.ProbabilityTheory.sampleSpearmanCorr`: finite-sample Spearman rank correlation.

## Main results

* `PaperLib.ProbabilityTheory.sampleMidrank_const`,
  `PaperLib.ProbabilityTheory.sampleMidrank_comp_perm`,
  `PaperLib.ProbabilityTheory.sampleMidrank_comp_strictMono`,
  `PaperLib.ProbabilityTheory.sampleMidrank_comp_strictAnti`: constant, permutation, and
  monotone/antitone laws for midranks.
* `PaperLib.ProbabilityTheory.sampleMidrank_mono_of_le`,
  `PaperLib.ProbabilityTheory.sampleMidrank_strictMono_of_lt`,
  `PaperLib.ProbabilityTheory.sampleMidrank_le_iff_le`,
  `PaperLib.ProbabilityTheory.sampleMidrank_lt_iff_lt`,
  `PaperLib.ProbabilityTheory.sampleMidrank_eq_of_injective`,
  `PaperLib.ProbabilityTheory.sum_sampleMidrank`,
  `PaperLib.ProbabilityTheory.sampleMidrank_mem_Icc`,
  `PaperLib.ProbabilityTheory.sum_sampleMidrank_sq_of_injective`: order preservation, injective
  sort formula, tie-invariant rank sum, `[1, W]` bounds, and injective sum of squares.
* `PaperLib.ProbabilityTheory.sampleSpearmanCorr_eq_pearsonCorr`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comm`,
  `PaperLib.ProbabilityTheory.abs_sampleSpearmanCorr_le_one`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_mem_Icc`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_const_left`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_const_right`: Pearson characterization, symmetry,
  `[-1, 1]` bounds, and constant vanishing.
* `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comp_strictMono_left`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comp_strictMono_right`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comp_strictMono`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comp_strictAnti_left`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comp_strictAnti_right`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comp_strictAnti`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_comp_perm`: monotone, antitone, and permutation
  laws.
* `PaperLib.ProbabilityTheory.sampleSpearmanCorr_self_of_not_const`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_eq_one_sub_of_injective`: non-constant
  self-correlation and classical tie-free rank-difference formula.
* `PaperLib.ProbabilityTheory.sampleSpearmanCorr_fin4_monotone`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_fin4_antitone`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_fin4_interior`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_fin4_ties`,
  `PaperLib.ProbabilityTheory.sampleSpearmanCorr_fin4_ties_ne_tieFree`: concrete `Fin 4`
  evaluations and tie separation.

## References

* C. Spearman, *The Proof and Measurement of Association between Two Things*,
  Amer. J. Psychol. **15** (1904), no. 1, 72–101, doi:10.2307/1412159.
* Erich L. Lehmann, *Nonparametrics: Statistical Methods Based on Ranks*, rev. 1st ed.,
  Springer, New York, 2006, ISBN 0-387-35212-0, Zbl 1217.62061.
* Larry Wasserman, *All of Statistics: A Concise Course in Statistical Inference*,
  Springer Texts in Statistics, Springer, New York, 2004,
  doi:10.1007/978-0-387-21736-9, ISBN 0-387-40272-1, Zbl 1053.62005.
* Dennis N. Páez-Chala, Alfred Peris, *Frequency Structure of AMM Liquidity Pools: A
  Multiresolution Analysis of Regime Transitions*, arXiv:2610.29485 (2026) (source licensed
  under CC BY 4.0).

## Tags

Spearman rank correlation, midrank, nonparametric statistics, rank order, ties
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-Sample Midranks -/

section SampleMidrank

private lemma card_filter_le_add_card_filter_gt {W : ℕ} (u : Fin W → ℝ) (k : Fin W) :
    #{i : Fin W | u i ≤ u k} + #{i : Fin W | u k < u i} = W := by
  simpa only [not_le, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ u i ≤ u k)

private lemma card_filter_lt_add_card_filter_ge {W : ℕ} (u : Fin W → ℝ) (k : Fin W) :
    #{i : Fin W | u i < u k} + #{i : Fin W | u k ≤ u i} = W := by
  simpa only [not_lt, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ u i < u k)

private lemma card_filter_perm {W : ℕ} (P : Fin W → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin W)) :
    #{i : Fin W | P (σ i)} = #{i : Fin W | P i} := by
  simpa only [Finset.card_filter] using
    Fintype.sum_equiv σ (fun i ↦ if P (σ i) then 1 else 0) (fun i ↦ if P i then 1 else 0)
      (fun _ ↦ rfl)

private lemma sum_fin_add_one_sq (W : ℕ) :
    ∑ i : Fin W, ((i : ℝ) + 1) ^ 2 = (W : ℝ) * ((W : ℝ) + 1) * (2 * (W : ℝ) + 1) / 6 := by
  induction W with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

/-- The **finite-sample midrank** (average rank for ties) of entry `k` in `u : Fin W → ℝ`,
defined as `(#{i | u i < u k} + #{i | u i ≤ u k} + 1) / 2`. When `u` is injective, this equals
the 1-based position `((Tuple.sort u).symm k : ℝ) + 1`. -/
@[expose]
def sampleMidrank {W : ℕ} (u : Fin W → ℝ) (k : Fin W) : ℝ :=
  ((#{i : Fin W | u i < u k} : ℝ) + (#{i : Fin W | u i ≤ u k} : ℝ) + 1) / 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sampleMidrank`. -/
theorem sampleMidrank_def {W : ℕ} (u : Fin W → ℝ) (k : Fin W) :
    sampleMidrank u k =
      ((#{i : Fin W | u i < u k} : ℝ) + (#{i : Fin W | u i ≤ u k} : ℝ) + 1) / 2 :=
  rfl

/-- Every entry of a constant tuple `fun _ ↦ c` has midrank `(W + 1) / 2`. -/
@[simp]
theorem sampleMidrank_const {W : ℕ} (c : ℝ) (k : Fin W) :
    sampleMidrank (fun _ : Fin W ↦ c) k = ((W : ℝ) + 1) / 2 := by
  simp [sampleMidrank]

/-- Permuting the sample indices shifts midranks by the same permutation. -/
@[simp]
theorem sampleMidrank_comp_perm {W : ℕ} (u : Fin W → ℝ) (σ : Equiv.Perm (Fin W)) (k : Fin W) :
    sampleMidrank (u ∘ σ) k = sampleMidrank u (σ k) := by
  simp only [sampleMidrank, Function.comp_apply, card_filter_perm (fun i ↦ u i < u (σ k)) σ,
    card_filter_perm (fun i ↦ u i ≤ u (σ k)) σ]

/-- Post-composing a sample with a strictly increasing map leaves all midranks unchanged. -/
@[simp]
theorem sampleMidrank_comp_strictMono {W : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (u : Fin W → ℝ) (k : Fin W) :
    sampleMidrank (φ ∘ u) k = sampleMidrank u k := by
  simp only [sampleMidrank, Function.comp_apply, hφ.lt_iff_lt, hφ.le_iff_le]

/-- Post-composing a sample with a strictly decreasing map reflects midranks across `(W + 1) / 2`.
-/
@[simp]
theorem sampleMidrank_comp_strictAnti {W : ℕ} {ψ : ℝ → ℝ} (hψ : StrictAnti ψ)
    (u : Fin W → ℝ) (k : Fin W) :
    sampleMidrank (ψ ∘ u) k = ((W : ℝ) + 1) - sampleMidrank u k := by
  have h1 : (#{i : Fin W | u k < u i} : ℝ) + (#{i : Fin W | u i ≤ u k} : ℝ) = W := by
    exact_mod_cast (add_comm _ _).trans (card_filter_le_add_card_filter_gt u k)
  have h2 : (#{i : Fin W | u i < u k} : ℝ) + (#{i : Fin W | u k ≤ u i} : ℝ) = W := by
    exact_mod_cast card_filter_lt_add_card_filter_ge u k
  simp only [sampleMidrank, Function.comp_apply, hψ.lt_iff_gt, hψ.le_iff_ge]
  linarith

/-- Midranks preserve weak inequality: `u j ≤ u k → sampleMidrank u j ≤ sampleMidrank u k`. -/
theorem sampleMidrank_mono_of_le {W : ℕ} {u : Fin W → ℝ} {j k : Fin W} (hjk : u j ≤ u k) :
    sampleMidrank u j ≤ sampleMidrank u k := by
  have hlt : #{i : Fin W | u i < u j} ≤ #{i : Fin W | u i < u k} :=
    Finset.card_le_card fun _ hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_of_lt_of_le hx hjk
  have hle : #{i : Fin W | u i ≤ u j} ≤ #{i : Fin W | u i ≤ u k} :=
    Finset.card_le_card fun _ hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact le_trans hx hjk
  have hltR : (#{i : Fin W | u i < u j} : ℝ) ≤ #{i : Fin W | u i < u k} := by exact_mod_cast hlt
  have hleR : (#{i : Fin W | u i ≤ u j} : ℝ) ≤ #{i : Fin W | u i ≤ u k} := by exact_mod_cast hle
  rw [sampleMidrank, sampleMidrank]
  linarith

/-- Midranks preserve strict inequality: `u j < u k → sampleMidrank u j < sampleMidrank u k`. -/
theorem sampleMidrank_strictMono_of_lt {W : ℕ} {u : Fin W → ℝ} {j k : Fin W} (hjk : u j < u k) :
    sampleMidrank u j < sampleMidrank u k := by
  have hlt : #{i : Fin W | u i < u j} < #{i : Fin W | u i < u k} := by
    refine Finset.card_lt_card ⟨fun _ hx ↦ ?_, Finset.not_subset.mpr ⟨j, by simp [hjk], by simp⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_trans hx hjk
  have hle : #{i : Fin W | u i ≤ u j} < #{i : Fin W | u i ≤ u k} := by
    refine Finset.card_lt_card ⟨fun _ hx ↦ ?_, Finset.not_subset.mpr ⟨k, by simp, by simp [hjk]⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact le_trans hx hjk.le
  have hltR : (#{i : Fin W | u i < u j} : ℝ) < #{i : Fin W | u i < u k} := by exact_mod_cast hlt
  have hleR : (#{i : Fin W | u i ≤ u j} : ℝ) < #{i : Fin W | u i ≤ u k} := by exact_mod_cast hle
  rw [sampleMidrank, sampleMidrank]
  linarith

/-- Weak-order equivalence for midranks: `sampleMidrank u j ≤ sampleMidrank u k ↔ u j ≤ u k`. -/
@[simp]
theorem sampleMidrank_le_iff_le {W : ℕ} {u : Fin W → ℝ} {j k : Fin W} :
    sampleMidrank u j ≤ sampleMidrank u k ↔ u j ≤ u k :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ (sampleMidrank_strictMono_of_lt hlt).not_ge h,
    sampleMidrank_mono_of_le⟩

/-- Strict-order equivalence for midranks: `sampleMidrank u j < sampleMidrank u k ↔ u j < u k`. -/
@[simp]
theorem sampleMidrank_lt_iff_lt {W : ℕ} {u : Fin W → ℝ} {j k : Fin W} :
    sampleMidrank u j < sampleMidrank u k ↔ u j < u k :=
  ⟨fun h ↦ not_le.mp fun hle ↦ (sampleMidrank_mono_of_le hle).not_gt h,
    sampleMidrank_strictMono_of_lt⟩

private lemma val_sort_symm_apply {W : ℕ} {u : Fin W → ℝ} (hu : Function.Injective u) (k : Fin W) :
    ((Tuple.sort u).symm k : ℕ) = #{i : Fin W | u i < u k} := by
  have hstrict : StrictMono (u ∘ Tuple.sort u) := fun a b hab ↦
    lt_of_le_of_ne (Tuple.monotone_sort u hab.le) fun h ↦
      hab.ne ((Tuple.sort u).injective (hu h))
  have hfilter : #{i : Fin W | u i < u k} = #{j : Fin W | j < (Tuple.sort u).symm k} := by
    rw [← card_filter_perm (fun i ↦ u i < u k) (Tuple.sort u)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hiff : (u ∘ Tuple.sort u) j < (u ∘ Tuple.sort u) ((Tuple.sort u).symm k) ↔
        j < (Tuple.sort u).symm k := hstrict.lt_iff_lt
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hiff
  rw [hfilter, ← Finset.card_range ((Tuple.sort u).symm k : ℕ)]
  symm
  refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro n hn
    have hn' : n < ((Tuple.sort u).symm k : ℕ) := Finset.mem_range.mp hn
    exact ⟨⟨n, lt_trans hn' ((Tuple.sort u).symm k).isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩

/-- On an injective tuple `u : Fin W → ℝ`, the midrank of `k` equals
`((Tuple.sort u).symm k : ℝ) + 1`. -/
theorem sampleMidrank_eq_of_injective {W : ℕ} {u : Fin W → ℝ} (hu : Function.Injective u)
    (k : Fin W) :
    sampleMidrank u k = ((Tuple.sort u).symm k : ℝ) + 1 := by
  have hins : Finset.univ.filter (fun i : Fin W ↦ u i ≤ u k) =
      insert k (Finset.univ.filter (fun i : Fin W ↦ u i < u k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt,
      hu.eq_iff]
  have hnot : k ∉ Finset.univ.filter (fun i : Fin W ↦ u i < u k) := by simp
  have hcard_le : #{i : Fin W | u i ≤ u k} = #{i : Fin W | u i < u k} + 1 := by
    rw [hins, Finset.card_insert_of_notMem hnot]
  have hcard_lt : (#{i : Fin W | u i < u k} : ℝ) = ((Tuple.sort u).symm k : ℝ) := by
    exact_mod_cast (val_sort_symm_apply hu k).symm
  have hcard_leR : (#{i : Fin W | u i ≤ u k} : ℝ) = ((Tuple.sort u).symm k : ℝ) + 1 := by
    exact_mod_cast hcard_le.trans (congrArg (· + 1) (val_sort_symm_apply hu k).symm)
  rw [sampleMidrank, hcard_lt, hcard_leR]
  ring

/-- For every finite tuple `u : Fin W → ℝ` (including tuples with arbitrary ties), the sum of all
midranks equals `W * (W + 1) / 2`. -/
@[simp]
theorem sum_sampleMidrank {W : ℕ} (u : Fin W → ℝ) :
    ∑ k : Fin W, sampleMidrank u k = (W : ℝ) * ((W : ℝ) + 1) / 2 := by
  have hterm : ∀ k : Fin W, sampleMidrank u k =
      ((W : ℝ) + 1) / 2 +
        ((#{i : Fin W | u i < u k} : ℝ) - (#{i : Fin W | u k < u i} : ℝ)) / 2 := by
    intro k
    have hcomp : (#{i : Fin W | u i ≤ u k} : ℝ) = (W : ℝ) - (#{i : Fin W | u k < u i} : ℝ) := by
      have hR : (#{i : Fin W | u i ≤ u k} : ℝ) + (#{i : Fin W | u k < u i} : ℝ) = W := by
        exact_mod_cast card_filter_le_add_card_filter_gt u k
      linarith
    rw [sampleMidrank, hcomp]
    ring
  have hswap : ∑ k : Fin W, (#{i : Fin W | u i < u k} : ℝ) =
      ∑ k : Fin W, (#{i : Fin W | u k < u i} : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, hswap, sub_self,
    zero_div, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Every midrank of `u : Fin W → ℝ` is at least `1`. -/
theorem one_le_sampleMidrank {W : ℕ} (u : Fin W → ℝ) (k : Fin W) :
    1 ≤ sampleMidrank u k := by
  have hpos : 1 ≤ #{i : Fin W | u i ≤ u k} := Finset.card_pos.mpr ⟨k, by simp⟩
  have hposR : (1 : ℝ) ≤ #{i : Fin W | u i ≤ u k} := by exact_mod_cast hpos
  rw [sampleMidrank]
  linarith [Nat.cast_nonneg (α := ℝ) #{i : Fin W | u i < u k}]

/-- Every midrank of `u : Fin W → ℝ` is at most `W`. -/
theorem sampleMidrank_le_card {W : ℕ} (u : Fin W → ℝ) (k : Fin W) :
    sampleMidrank u k ≤ W := by
  have hk_le : 1 ≤ #{i : Fin W | u k ≤ u i} := Finset.card_pos.mpr ⟨k, by simp⟩
  have hcomp : #{i : Fin W | u i < u k} + #{i : Fin W | u k ≤ u i} = W :=
    card_filter_lt_add_card_filter_ge u k
  have hlt_le : (#{i : Fin W | u i < u k} : ℝ) + 1 ≤ W := by
    exact_mod_cast (by omega : #{i : Fin W | u i < u k} + 1 ≤ W)
  have hle_le : (#{i : Fin W | u i ≤ u k} : ℝ) ≤ W := by
    have hcard : #{i : Fin W | u i ≤ u k} ≤ W :=
      (Finset.card_filter_le (Finset.univ : Finset (Fin W)) (fun i ↦ u i ≤ u k)).trans_eq
        (Fintype.card_fin W)
    exact_mod_cast hcard
  rw [sampleMidrank]
  linarith

/-- Every midrank of `u : Fin W → ℝ` lies in `[1, W]`. -/
theorem sampleMidrank_mem_Icc {W : ℕ} (u : Fin W → ℝ) (k : Fin W) :
    sampleMidrank u k ∈ Set.Icc (1 : ℝ) W :=
  ⟨one_le_sampleMidrank u k, sampleMidrank_le_card u k⟩

/-- On an injective tuple `u : Fin W → ℝ`, the sum of squared midranks equals
`W * (W + 1) * (2 * W + 1) / 6`. -/
theorem sum_sampleMidrank_sq_of_injective {W : ℕ} {u : Fin W → ℝ} (hu : Function.Injective u) :
    ∑ k : Fin W, sampleMidrank u k ^ 2 = (W : ℝ) * ((W : ℝ) + 1) * (2 * (W : ℝ) + 1) / 6 := by
  simp_rw [sampleMidrank_eq_of_injective hu]
  rw [Equiv.sum_comp (Tuple.sort u).symm (fun i : Fin W ↦ ((i : ℝ) + 1) ^ 2)]
  exact sum_fin_add_one_sq W

end SampleMidrank

/-! ### 2. Finite-Sample Spearman Rank Correlation -/

section SampleSpearmanCorr

private lemma uniformFin_singleton (W : ℕ) (x : Fin W) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin W)) {x} = (W : ℝ≥0∞)⁻¹ := by
  simp

private lemma isFiniteMeasure_uniformFin (W : ℕ) :
    IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin W))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  rcases eq_or_ne W 0 with rfl | hW
  · simp
  · rw [ENNReal.div_self (Nat.cast_ne_zero.mpr hW) (ENNReal.natCast_ne_top W)]
    exact ENNReal.one_lt_top

private lemma isProbabilityMeasure_uniformFin (W : ℕ) [NeZero W] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin W))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne W)) (ENNReal.natCast_ne_top W)

private lemma memLp_uniformFin {W : ℕ} (f : Fin W → ℝ) :
    MemLp f 2 (Measure.uniformOfFinset (Finset.univ : Finset (Fin W))) :=
  have := isFiniteMeasure_uniformFin W
  MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable (∑ i : Fin W, ‖f i‖)
    (.of_forall fun i ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))

private lemma uniformFin_map_perm {W : ℕ} (σ : Equiv.Perm (Fin W)) :
    Measure.map σ (Measure.uniformOfFinset (Finset.univ : Finset (Fin W))) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin W)) := by
  have := isFiniteMeasure_uniformFin W
  refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
  have hpre : (σ ⁻¹' ({x} : Set (Fin W))) = {σ.symm x} := by
    ext y
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x), hpre,
    uniformFin_singleton, uniformFin_singleton]

private lemma uniformFin_integral {W : ℕ} (f : Fin W → ℝ) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin W)))[f] = (∑ x : Fin W, f x) / (W : ℝ) := by
  have := isFiniteMeasure_uniformFin W
  rw [integral_fintype Integrable.of_finite]
  simp_rw [Measure.real, uniformFin_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

private lemma uniformFin_covariance {W : ℕ} (f g : Fin W → ℝ) :
    cov[f, g; Measure.uniformOfFinset (Finset.univ : Finset (Fin W))] =
      (∑ x : Fin W, f x * g x) / (W : ℝ) -
        ((∑ x : Fin W, f x) / (W : ℝ)) * ((∑ x : Fin W, g x) / (W : ℝ)) := by
  by_cases hW : W = 0
  · subst hW
    simp [Measure.uniformOfFinset]
  · have : NeZero W := ⟨hW⟩
    have := isProbabilityMeasure_uniformFin W
    rw [covariance_eq_sub (memLp_uniformFin f) (memLp_uniformFin g)]
    simp only [Pi.mul_apply, uniformFin_integral]

private lemma uniformFin_variance {W : ℕ} (f : Fin W → ℝ) :
    Var[f; Measure.uniformOfFinset (Finset.univ : Finset (Fin W))] =
      (∑ x : Fin W, f x ^ 2) / (W : ℝ) - ((∑ x : Fin W, f x) / (W : ℝ)) ^ 2 := by
  have := isFiniteMeasure_uniformFin W
  rw [← covariance_self (memLp_uniformFin f).aemeasurable, uniformFin_covariance]
  simp only [sq]

private lemma sampleMidrank_comp_strictMono_fun {W : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (u : Fin W → ℝ) :
    sampleMidrank (φ ∘ u) = sampleMidrank u :=
  funext (sampleMidrank_comp_strictMono hφ u)

/-- The **finite-sample Spearman rank correlation** of two real tuples `u, v : Fin W → ℝ`, defined
as the Pearson linear correlation of their midrank vectors `sampleMidrank u` and `sampleMidrank v`
under `Measure.uniformOfFinset Finset.univ` (vanishing automatically when `W = 0`). -/
@[expose]
def sampleSpearmanCorr {W : ℕ} (u v : Fin W → ℝ) : ℝ :=
  pearsonCorr (sampleMidrank u) (sampleMidrank v)
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin W)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sampleSpearmanCorr`. -/
theorem sampleSpearmanCorr_def {W : ℕ} (u v : Fin W → ℝ) :
    sampleSpearmanCorr u v =
      pearsonCorr (sampleMidrank u) (sampleMidrank v)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin W))) :=
  rfl

/-- For empty samples (`W = 0`), `sampleSpearmanCorr` vanishes. -/
@[simp]
theorem sampleSpearmanCorr_zero (u v : Fin 0 → ℝ) :
    sampleSpearmanCorr u v = 0 := by
  simp [sampleSpearmanCorr, Measure.uniformOfFinset]

/-- For every sample size `W : ℕ`, `sampleSpearmanCorr u v` equals `pearsonCorr` of the midrank
vectors under the uniform discrete measure on `Fin W`. -/
theorem sampleSpearmanCorr_eq_pearsonCorr {W : ℕ} (u v : Fin W → ℝ) :
    sampleSpearmanCorr u v =
      pearsonCorr (sampleMidrank u) (sampleMidrank v)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin W))) :=
  rfl

/-- Finite-sample Spearman rank correlation is symmetric in `u` and `v`. -/
theorem sampleSpearmanCorr_comm {W : ℕ} (u v : Fin W → ℝ) :
    sampleSpearmanCorr u v = sampleSpearmanCorr v u := by
  rw [sampleSpearmanCorr_eq_pearsonCorr, sampleSpearmanCorr_eq_pearsonCorr]
  exact pearsonCorr_comm _ _ _

/-- Finite-sample Spearman rank correlation has absolute value at most `1`. -/
theorem abs_sampleSpearmanCorr_le_one {W : ℕ} (u v : Fin W → ℝ) :
    |sampleSpearmanCorr u v| ≤ 1 := by
  have := isFiniteMeasure_uniformFin W
  rw [sampleSpearmanCorr_eq_pearsonCorr]
  exact abs_pearsonCorr_le_one (memLp_uniformFin _) (memLp_uniformFin _)

/-- Finite-sample Spearman rank correlation lies in `[-1, 1]`. -/
theorem sampleSpearmanCorr_mem_Icc {W : ℕ} (u v : Fin W → ℝ) :
    sampleSpearmanCorr u v ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_sampleSpearmanCorr_le_one u v)

/-- A constant sample on the left has zero Spearman rank correlation with any sample. -/
@[simp]
theorem sampleSpearmanCorr_const_left {W : ℕ} (c : ℝ) (v : Fin W → ℝ) :
    sampleSpearmanCorr (fun _ : Fin W ↦ c) v = 0 := by
  by_cases h : W = 0
  · subst h; simp
  · have : NeZero W := ⟨h⟩
    have := isProbabilityMeasure_uniformFin W
    have hconst : sampleMidrank (fun _ : Fin W ↦ c) = fun _ ↦ ((W : ℝ) + 1) / 2 :=
      funext (sampleMidrank_const c)
    rw [sampleSpearmanCorr_eq_pearsonCorr, hconst, pearsonCorr_const_left]

/-- A constant sample on the right has zero Spearman rank correlation with any sample. -/
@[simp]
theorem sampleSpearmanCorr_const_right {W : ℕ} (u : Fin W → ℝ) (c : ℝ) :
    sampleSpearmanCorr u (fun _ : Fin W ↦ c) = 0 := by
  rw [sampleSpearmanCorr_comm, sampleSpearmanCorr_const_left]

/-- Applying a strictly increasing transformation to `u` leaves `sampleSpearmanCorr u v`
unchanged. -/
theorem sampleSpearmanCorr_comp_strictMono_left {W : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (u v : Fin W → ℝ) :
    sampleSpearmanCorr (φ ∘ u) v = sampleSpearmanCorr u v := by
  rw [sampleSpearmanCorr_eq_pearsonCorr, sampleSpearmanCorr_eq_pearsonCorr,
    sampleMidrank_comp_strictMono_fun hφ]

/-- Applying a strictly increasing transformation to `v` leaves `sampleSpearmanCorr u v`
unchanged. -/
theorem sampleSpearmanCorr_comp_strictMono_right {W : ℕ} {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    (u v : Fin W → ℝ) :
    sampleSpearmanCorr u (ψ ∘ v) = sampleSpearmanCorr u v := by
  rw [sampleSpearmanCorr_eq_pearsonCorr, sampleSpearmanCorr_eq_pearsonCorr,
    sampleMidrank_comp_strictMono_fun hψ]

/-- Applying strictly increasing transformations to both `u` and `v` leaves
`sampleSpearmanCorr u v` unchanged. -/
theorem sampleSpearmanCorr_comp_strictMono {W : ℕ} {φ ψ : ℝ → ℝ} (hφ : StrictMono φ)
    (hψ : StrictMono ψ) (u v : Fin W → ℝ) :
    sampleSpearmanCorr (φ ∘ u) (ψ ∘ v) = sampleSpearmanCorr u v := by
  rw [sampleSpearmanCorr_comp_strictMono_left hφ, sampleSpearmanCorr_comp_strictMono_right hψ]

/-- Applying a strictly decreasing transformation to `u` negates `sampleSpearmanCorr u v`. -/
theorem sampleSpearmanCorr_comp_strictAnti_left {W : ℕ} {φ : ℝ → ℝ} (hφ : StrictAnti φ)
    (u v : Fin W → ℝ) :
    sampleSpearmanCorr (φ ∘ u) v = -sampleSpearmanCorr u v := by
  by_cases h : W = 0
  · subst h; simp
  · have : NeZero W := ⟨h⟩
    have := isProbabilityMeasure_uniformFin W
    rw [sampleSpearmanCorr_eq_pearsonCorr, sampleSpearmanCorr_eq_pearsonCorr]
    have hfn : sampleMidrank (φ ∘ u) = fun k ↦ (-sampleMidrank u) k + ((W : ℝ) + 1) := by
      ext k
      simp [hφ]
      ring
    rw [hfn, pearsonCorr_add_const_left (memLp_uniformFin (-sampleMidrank u)) ((W : ℝ) + 1),
      pearsonCorr_neg_left]

/-- Applying a strictly decreasing transformation to `v` negates `sampleSpearmanCorr u v`. -/
theorem sampleSpearmanCorr_comp_strictAnti_right {W : ℕ} {ψ : ℝ → ℝ} (hψ : StrictAnti ψ)
    (u v : Fin W → ℝ) :
    sampleSpearmanCorr u (ψ ∘ v) = -sampleSpearmanCorr u v := by
  rw [sampleSpearmanCorr_comm, sampleSpearmanCorr_comp_strictAnti_left hψ, sampleSpearmanCorr_comm]

/-- Applying strictly decreasing transformations to both `u` and `v` leaves
`sampleSpearmanCorr u v` unchanged. -/
theorem sampleSpearmanCorr_comp_strictAnti {W : ℕ} {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ)
    (hψ : StrictAnti ψ) (u v : Fin W → ℝ) :
    sampleSpearmanCorr (φ ∘ u) (ψ ∘ v) = sampleSpearmanCorr u v := by
  rw [sampleSpearmanCorr_comp_strictAnti_left hφ, sampleSpearmanCorr_comp_strictAnti_right hψ,
    neg_neg]

/-- Simultaneous permutation of sample indices leaves `sampleSpearmanCorr u v` unchanged. -/
theorem sampleSpearmanCorr_comp_perm {W : ℕ} (u v : Fin W → ℝ) (σ : Equiv.Perm (Fin W)) :
    sampleSpearmanCorr (u ∘ σ) (v ∘ σ) = sampleSpearmanCorr u v := by
  rw [sampleSpearmanCorr_eq_pearsonCorr, sampleSpearmanCorr_eq_pearsonCorr,
    pearsonCorr_def, pearsonCorr_def]
  have hR : sampleMidrank (u ∘ σ) = sampleMidrank u ∘ σ := by
    ext k; exact sampleMidrank_comp_perm u σ k
  have hS : sampleMidrank (v ∘ σ) = sampleMidrank v ∘ σ := by
    ext k; exact sampleMidrank_comp_perm v σ k
  rw [hR, hS, ← covariance_map Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable,
    ← variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    ← variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    uniformFin_map_perm σ]

/-- Every non-constant sample `u : Fin W → ℝ` (even in the presence of ties) has Spearman rank
correlation `1` with itself. -/
theorem sampleSpearmanCorr_self_of_not_const {W : ℕ} {u : Fin W → ℝ}
    (hu : ∃ j k : Fin W, u j ≠ u k) :
    sampleSpearmanCorr u u = 1 := by
  obtain ⟨j, k, hjk⟩ := hu
  have := isFiniteMeasure_uniformFin W
  rw [sampleSpearmanCorr_eq_pearsonCorr]
  set μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin W))
  have hR_mem : MemLp (sampleMidrank u) 2 μ := memLp_uniformFin (sampleMidrank u)
  have hVX_pos : 0 < Var[sampleMidrank u; μ] := by
    refine (variance_nonneg _ μ).lt_of_ne' fun hzero ↦ ?_
    have hae : ∀ᵐ ω ∂μ, sampleMidrank u ω = μ[sampleMidrank u] :=
      ae_eq_integral_of_variance_eq_zero hR_mem hzero
    have hall : ∀ ω : Fin W, sampleMidrank u ω = μ[sampleMidrank u] := by
      intro ω
      have hpos_sing : μ {ω} ≠ 0 := by
        rw [uniformFin_singleton]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top W)
      by_contra hne
      exact hpos_sing (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))
    have hR_ne : sampleMidrank u j ≠ sampleMidrank u k := by
      rcases ne_iff_lt_or_gt.mp hjk with hlt | hgt
      · exact (sampleMidrank_strictMono_of_lt hlt).ne
      · exact (sampleMidrank_strictMono_of_lt hgt).ne'
    exact hR_ne ((hall j).trans (hall k).symm)
  exact pearsonCorr_self hR_mem hVX_pos

/-- **Classical tie-free Spearman rank-difference formula**: when `W ≥ 2` and both `u` and `v`
have no ties (`Function.Injective u` and `Function.Injective v`),
`sampleSpearmanCorr u v = 1 - 6 * (∑ k, (sampleMidrank u k - sampleMidrank v k) ^ 2) / D`,
where `D = (W : ℝ) * ((W : ℝ) ^ 2 - 1)`. -/
theorem sampleSpearmanCorr_eq_one_sub_of_injective {W : ℕ} (hW : 2 ≤ W) {u v : Fin W → ℝ}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    sampleSpearmanCorr u v =
      1 - 6 * (∑ k : Fin W, (sampleMidrank u k - sampleMidrank v k) ^ 2) /
        ((W : ℝ) * ((W : ℝ) ^ 2 - 1)) := by
  -- Step 1: Unfold Pearson correlation into uniform sums and record midrank moments.
  rw [sampleSpearmanCorr_eq_pearsonCorr, pearsonCorr_def, uniformFin_covariance,
    uniformFin_variance, uniformFin_variance]
  have hn_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_sq_sub : (W : ℝ) ^ 2 - 1 > 0 := by
    have hn2 : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    nlinarith
  set R := sampleMidrank u
  set S := sampleMidrank v
  set n : ℝ := (W : ℝ)
  have hsumR : ∑ k : Fin W, R k = n * (n + 1) / 2 := sum_sampleMidrank u
  have hsumS : ∑ k : Fin W, S k = n * (n + 1) / 2 := sum_sampleMidrank v
  have hsumR2 : ∑ k : Fin W, R k ^ 2 = n * (n + 1) * (2 * n + 1) / 6 :=
    sum_sampleMidrank_sq_of_injective hu
  have hsumS2 : ∑ k : Fin W, S k ^ 2 = n * (n + 1) * (2 * n + 1) / 6 :=
    sum_sampleMidrank_sq_of_injective hv
  -- Step 2: Express cross-sums, variances, and covariance in terms of `∑ k, (R k - S k) ^ 2`.
  have hD : ∑ k : Fin W, (R k - S k) ^ 2 =
      ∑ k : Fin W, R k ^ 2 - 2 * (∑ k : Fin W, R k * S k) + ∑ k : Fin W, S k ^ 2 := by
    have hexp : ∀ k : Fin W, (R k - S k) ^ 2 = R k ^ 2 - 2 * (R k * S k) + S k ^ 2 := fun k ↦ by
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hprod : ∑ k : Fin W, R k * S k =
      n * (n + 1) * (2 * n + 1) / 6 - (∑ k : Fin W, (R k - S k) ^ 2) / 2 := by
    linarith
  have hvarR : (∑ k : Fin W, R k ^ 2) / n - ((∑ k : Fin W, R k) / n) ^ 2 = (n ^ 2 - 1) / 12 := by
    rw [hsumR2, hsumR]
    field_simp
    ring
  have hvarS : (∑ k : Fin W, S k ^ 2) / n - ((∑ k : Fin W, S k) / n) ^ 2 = (n ^ 2 - 1) / 12 := by
    rw [hsumS2, hsumS]
    field_simp
    ring
  have hcov : (∑ k : Fin W, R k * S k) / n -
      ((∑ k : Fin W, R k) / n) * ((∑ k : Fin W, S k) / n) =
      (n ^ 2 - 1) / 12 - (∑ k : Fin W, (R k - S k) ^ 2) / (2 * n) := by
    rw [hprod, hsumR, hsumS]
    field_simp
    ring
  -- Step 3: Simplify the ratio `cov / (√Var[R] * √Var[S])`.
  rw [hcov, hvarR, hvarS, Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

end SampleSpearmanCorr

/-! ### 3. Concrete Non-Degenerate `Fin 4` Examples -/

section Fin4Examples

private lemma sampleMidrank_fin4_apply (u : Fin 4 → ℝ) (k : Fin 4) :
    sampleMidrank u k =
      (((if u 0 < u k then (1 : ℝ) else 0) + (if u 1 < u k then 1 else 0) +
          (if u 2 < u k then 1 else 0) + (if u 3 < u k then 1 else 0)) +
        ((if u 0 ≤ u k then 1 else 0) + (if u 1 ≤ u k then 1 else 0) +
          (if u 2 ≤ u k then 1 else 0) + (if u 3 ≤ u k then 1 else 0)) + 1) / 2 := by
  rw [sampleMidrank_def, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fin.sum_univ_four]

private lemma sampleSpearmanCorr_fin4_eq {u v r s : Fin 4 → ℝ} {c : ℝ}
    (hr : sampleMidrank u = r) (hs : sampleMidrank v = s)
    (hv : 0 ≤ (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2) / 4 - ((r 0 + r 1 + r 2 + r 3) / 4) ^ 2)
    (heq : (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) / 4 - ((s 0 + s 1 + s 2 + s 3) / 4) ^ 2 =
      (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2) / 4 - ((r 0 + r 1 + r 2 + r 3) / 4) ^ 2)
    (hval : ((r 0 * s 0 + r 1 * s 1 + r 2 * s 2 + r 3 * s 3) / 4 -
        ((r 0 + r 1 + r 2 + r 3) / 4) * ((s 0 + s 1 + s 2 + s 3) / 4)) /
      ((r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2) / 4 - ((r 0 + r 1 + r 2 + r 3) / 4) ^ 2) = c) :
    sampleSpearmanCorr u v = c := by
  rw [sampleSpearmanCorr_eq_pearsonCorr, hr, hs, pearsonCorr_def, uniformFin_covariance,
    uniformFin_variance, uniformFin_variance]
  simp only [Fin.sum_univ_four, Nat.cast_ofNat]
  rw [heq, Real.mul_self_sqrt hv, hval]

/-- Concrete `Fin 4` example for strictly monotone (concordant) samples: `sampleSpearmanCorr`
equals `1`. -/
theorem sampleSpearmanCorr_fin4_monotone :
    sampleSpearmanCorr (![1, 3, 7, 12] : Fin 4 → ℝ) ![(-4 : ℝ), 0, 2, 9] = 1 :=
  sampleSpearmanCorr_fin4_eq (r := ![1, 2, 3, 4]) (s := ![1, 2, 3, 4])
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `Fin 4` example for strictly antitone (discordant) samples: `sampleSpearmanCorr`
equals `-1`. -/
theorem sampleSpearmanCorr_fin4_antitone :
    sampleSpearmanCorr (![1, 3, 7, 12] : Fin 4 → ℝ) ![10, 5, 2, -1] = -1 :=
  sampleSpearmanCorr_fin4_eq (r := ![1, 2, 3, 4]) (s := ![4, 3, 2, 1])
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `Fin 4` example for non-extremal tie-free samples: `sampleSpearmanCorr` equals
`3 / 5`. -/
theorem sampleSpearmanCorr_fin4_interior :
    sampleSpearmanCorr (![1, 2, 3, 4] : Fin 4 → ℝ) ![2, 1, 4, 3] = 3 / 5 :=
  sampleSpearmanCorr_fin4_eq (r := ![1, 2, 3, 4]) (s := ![2, 1, 4, 3])
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `Fin 4` example with ties in both coordinates (`u = ![1, 1, 3, 4]`,
`v = ![2, 4, 4, 6]`): `sampleSpearmanCorr u v` equals `5 / 6`. -/
theorem sampleSpearmanCorr_fin4_ties :
    sampleSpearmanCorr (![1, 1, 3, 4] : Fin 4 → ℝ) ![2, 4, 4, 6] = 5 / 6 :=
  sampleSpearmanCorr_fin4_eq (r := ![3 / 2, 3 / 2, 3, 4]) (s := ![1, 5 / 2, 5 / 2, 4])
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply]); all_goals norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Separation example showing that when ties are present (`u = ![1, 1, 3, 4]`,
`v = ![2, 4, 4, 6]`), `sampleSpearmanCorr u v` (`5 / 6`) differs from the tie-free
rank-difference formula (`17 / 20`). -/
theorem sampleSpearmanCorr_fin4_ties_ne_tieFree :
    let u : Fin 4 → ℝ := ![1, 1, 3, 4]
    let v : Fin 4 → ℝ := ![2, 4, 4, 6]
    sampleSpearmanCorr u v ≠
      1 - 6 * (∑ k : Fin 4, (sampleMidrank u k - sampleMidrank v k) ^ 2) /
        ((4 : ℝ) * ((4 : ℝ) ^ 2 - 1)) := by
  intro u v
  have hr : sampleMidrank u = ![3 / 2, 3 / 2, 3, 4] :=
    funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply, u]); all_goals norm_num
  have hs : sampleMidrank v = ![1, 5 / 2, 5 / 2, 4] :=
    funext fun k ↦ by (fin_cases k <;> simp [sampleMidrank_fin4_apply, v]); all_goals norm_num
  rw [sampleSpearmanCorr_fin4_ties, Fin.sum_univ_four, hr, hs]
  norm_num

end Fin4Examples

end PaperLib.ProbabilityTheory
