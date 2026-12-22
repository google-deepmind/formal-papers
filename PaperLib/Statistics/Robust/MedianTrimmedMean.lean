/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic

/-!
# Median-Anchored Nearest-Neighbor Trimmed Mean and Breakdown Bounds

This module develops one-dimensional geometric medians ($L^1$ empirical risk minimizers), their
order-statistic bracketing and high-breakdown deterministic error bounds under $(1 - \alpha)$
inlier concentration, and the median-anchored nearest-neighbor trimmed mean in both one dimension
and Euclidean space `EuclideanSpace ℝ (Fin d)`:

1. **One-dimensional geometric median and breakdown bound**:
   `ProbabilityTheory.IsGeometricMedian1D` characterizes $L^1$ minimizers of a finite real sample
   `r : Fin N → ℝ`. Every $L^1$ minimizer lies between the central order statistics
   `TauCeti.orderStatistic ⟨(N - 1) / 2, _⟩ r` and `TauCeti.orderStatistic ⟨N / 2, _⟩ r`
   (`ProbabilityTheory.orderStatistic_le_of_isGeometricMedian1D`,
   `ProbabilityTheory.le_orderStatistic_of_isGeometricMedian1D`), and every point in that central
   interval—in particular `ProbabilityTheory.centralSampleMedian r`—is a one-dimensional geometric
   median (`ProbabilityTheory.isGeometricMedian1D_centralSampleMedian`). When an inlier subset
   `H ⊆ Finset.univ` of cardinality at least `(1 - α) * N` (`0 ≤ α < 1 / 2`) lies within radius `ρ`
   of `μ`, every geometric median satisfies `|m - μ| ≤ ρ`
   (`ProbabilityTheory.abs_sub_le_of_isGeometricMedian1D`,
   `ProbabilityTheory.abs_centralSampleMedian_sub_le`), which implies the relaxed radical bound
   `(1 - α) * Real.sqrt (1 / (1 - 2 * α)) * ρ` via
   `ProbabilityTheory.one_le_mul_sqrt_inv_sub_two_mul`.
2. **Nearest-neighbor selector and median-anchored trimmed mean**:
   `ProbabilityTheory.nearestNeighbors r c k` selects the `k` sample indices sorted first by
   distance `|r i - c|` via `Tuple.sort`, with exact cardinality `k` for `k ≤ N`
   (`ProbabilityTheory.card_nearestNeighbors`) and separation from complement indices
   (`ProbabilityTheory.abs_sub_le_of_mem_nearestNeighbors`). Averaging over `nearestNeighbors`
   anchored at `centralSampleMedian r` defines `ProbabilityTheory.medianTrimmedMean1D` on `ℝ` and
   its coordinatewise lifting `ProbabilityTheory.coordMedianTrimmedMean` on
   `EuclideanSpace ℝ (Fin d)`.
3. **Sharp finite-sample breakdown bounds and tightness witness**:
   For any nearest-`k` subset `S` around any 1D geometric median `m` with `(1 - α) * N ≤ S.card ≤
   H.card`, the deviation from the clean sample mean over `H` is bounded by `(4 * α / (1 - α)) * ρ`
   (`ProbabilityTheory.abs_subset_mean_sub_mean_le_of_nearest`), specializing to
   `ProbabilityTheory.abs_medianTrimmedMean1D_sub_mean_le` in `1`D and
   `ProbabilityTheory.norm_coordMedianTrimmedMean_sub_mean_le` in `EuclideanSpace ℝ (Fin d)` (with
   factor `Real.sqrt d`), together with the relaxed `(α / (1 - α)) * (2 + 2 * √((1 - α)^2 /
   (1 - 2 * α)))` corollary and a concrete `N = 6` witness
   `ProbabilityTheory.medianTrimmedMean1D_sharpness_witness` refuting replacement of `4` by
   `2 + √((1 - α)^2 / (1 - 2 * α))`.

## Main declarations

- `ProbabilityTheory.IsGeometricMedian1D`, `ProbabilityTheory.isGeometricMedian1D_def`,
  `ProbabilityTheory.isGeometricMedian1D_iff`,
  `ProbabilityTheory.isGeometricMedian1D_of_mem_Icc_orderStatistic`,
  `ProbabilityTheory.isGeometricMedian1D_centralSampleMedian`,
  `ProbabilityTheory.orderStatistic_le_of_isGeometricMedian1D`,
  `ProbabilityTheory.le_orderStatistic_of_isGeometricMedian1D`,
  `ProbabilityTheory.isGeometricMedian1D_iff_mem_Icc_orderStatistic`: 1D geometric median and exact
  central order-statistic characterization.
- `ProbabilityTheory.abs_sub_le_of_isGeometricMedian1D`,
  `ProbabilityTheory.abs_centralSampleMedian_sub_le`,
  `ProbabilityTheory.one_le_sqrt_sq_div_sub_two_mul`,
  `ProbabilityTheory.one_le_mul_sqrt_inv_sub_two_mul`,
  `ProbabilityTheory.abs_centralSampleMedian_sub_le_feng`: sharp deterministic breakdown bound for
  1D geometric medians and its radical relaxation.
- `ProbabilityTheory.nearestNeighbors`, `ProbabilityTheory.nearestNeighbors_def`,
  `ProbabilityTheory.card_nearestNeighbors`,
  `ProbabilityTheory.abs_sub_le_of_mem_nearestNeighbors`,
  `ProbabilityTheory.abs_sub_le_of_mem_nearestNeighbors_of_subset_bound`,
  `ProbabilityTheory.medianTrimmedMean1D`, `ProbabilityTheory.medianTrimmedMean1D_def`,
  `ProbabilityTheory.coordMedianTrimmedMean`, `ProbabilityTheory.coordMedianTrimmedMean_def`,
  `ProbabilityTheory.coordMedianTrimmedMean_apply`: nearest-neighbor selector and median-anchored
  trimmed mean in `ℝ` and `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.abs_subset_mean_sub_mean_le_of_nearest`,
  `ProbabilityTheory.abs_medianTrimmedMean1D_sub_mean_le`,
  `ProbabilityTheory.norm_coordMedianTrimmedMean_sub_mean_le`,
  `ProbabilityTheory.four_mul_div_le_mul_two_add_two_mul_sqrt`,
  `ProbabilityTheory.abs_medianTrimmedMean1D_sub_mean_le_two_add_two_sqrt`,
  `ProbabilityTheory.norm_coordMedianTrimmedMean_sub_mean_le_two_add_two_sqrt`,
  `ProbabilityTheory.medianTrimmedMean1D_sharpness_witness`: sharp `(4 * α / (1 - α)) * ρ` error
  bounds and `N = 6` tightness witness.

## References

* César A. Uribe, Hoi-To Wai, Mahnoosh Alizadeh, *Resilient Distributed Optimization Algorithms
  for Resource Allocation*, arXiv:1904.02638 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

section FinPrefixCard

private lemma card_filter_val_lt {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun p : Fin N ↦ p.val < k).card = k := by
  have hcard : (Finset.univ.filter fun p : Fin N ↦ p.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hk⟩, ?_, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_range.mpr hp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_range.mp hn
  rw [hcard, Finset.card_range]

end FinPrefixCard

section GeometricMedian1D

/-- A real number `m` is a one-dimensional geometric median ($L^1$ empirical risk minimizer) of a
finite sample `r : Fin N → ℝ` if `x ↦ ∑ i, |r i - x|` attains its global minimum on `ℝ` at `m`. -/
def IsGeometricMedian1D {N : ℕ} (r : Fin N → ℝ) (m : ℝ) : Prop :=
  ∀ x : ℝ, ∑ i : Fin N, |r i - m| ≤ ∑ i : Fin N, |r i - x|

/-- Unfolding lemma for `ProbabilityTheory.IsGeometricMedian1D`. -/
lemma isGeometricMedian1D_def {N : ℕ} (r : Fin N → ℝ) (m : ℝ) :
    IsGeometricMedian1D r m = ∀ x : ℝ, ∑ i : Fin N, |r i - m| ≤ ∑ i : Fin N, |r i - x| :=
  rfl

@[simp, grind =]
lemma isGeometricMedian1D_iff {N : ℕ} {r : Fin N → ℝ} {m : ℝ} :
    IsGeometricMedian1D r m ↔ ∀ x : ℝ, ∑ i : Fin N, |r i - m| ≤ ∑ i : Fin N, |r i - x| :=
  Iff.rfl

private lemma abs_sub_eq_add_of_ge {u m x : ℝ} (hxm : x ≤ m) (hmu : m ≤ u) :
    |u - x| = |u - m| + (m - x) := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

private lemma abs_sub_eq_add_of_le {u m x : ℝ} (hum : u ≤ m) (hmx : m ≤ x) :
    |u - x| = |u - m| + (x - m) := by
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma abs_sub_sub_le_of_le {u a b : ℝ} (hba : b ≤ a) :
    |u - a| - (a - b) ≤ |u - b| := by
  have h := abs_sub_abs_le_abs_sub (u - a) (b - a)
  have hsub : (u - a) - (b - a) = u - b := by ring
  rw [hsub] at h
  have habs : |b - a| = a - b := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

private lemma abs_sub_sub_le_of_ge {u a b : ℝ} (hab : a ≤ b) :
    |u - a| - (b - a) ≤ |u - b| := by
  have h := abs_sub_abs_le_abs_sub (u - a) (b - a)
  have hsub : (u - a) - (b - a) = u - b := by ring
  rw [hsub] at h
  have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
  linarith

/-- Any point `m` lying between the two central order statistics
`TauCeti.orderStatistic ⟨(N - 1) / 2, _⟩ r` and `TauCeti.orderStatistic ⟨N / 2, _⟩ r` is a
one-dimensional geometric median of `r`. -/
theorem isGeometricMedian1D_of_mem_Icc_orderStatistic {N : ℕ} [NeZero N] {r : Fin N → ℝ} {m : ℝ}
    (hlo : TauCeti.orderStatistic ⟨(N - 1) / 2, by have := NeZero.pos N; omega⟩ r ≤ m)
    (hhi : m ≤ TauCeti.orderStatistic ⟨N / 2, by have := NeZero.pos N; omega⟩ r) :
    IsGeometricMedian1D r m := by
  rw [isGeometricMedian1D_iff]
  intro x
  let s := r ∘ Tuple.sort r
  have hs_sum : ∀ y : ℝ, ∑ i : Fin N, |r i - y| = ∑ i : Fin N, |s i - y| := fun y ↦
    (Equiv.sum_comp (Tuple.sort r) fun i ↦ |r i - y|).symm
  rw [hs_sum m, hs_sum x]
  have hmono : Monotone s := Tuple.monotone_sort r
  have hN : 0 < N := NeZero.pos N
  rcases le_total x m with hxm | hmx
  · let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < N / 2
    have hcardB : B.card = N / 2 := card_filter_val_lt (by omega)
    have hcardBc : Bᶜ.card = N - N / 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hcardB]
    have hB : ∑ i ∈ B, (|s i - m| - (m - x)) ≤ ∑ i ∈ B, |s i - x| :=
      Finset.sum_le_sum fun i _ ↦ abs_sub_sub_le_of_le hxm
    have hBc : ∑ i ∈ Bᶜ, (|s i - m| + (m - x)) ≤ ∑ i ∈ Bᶜ, |s i - x| := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hik : (⟨N / 2, by omega⟩ : Fin N) ≤ i := hi
      have hord : TauCeti.orderStatistic ⟨N / 2, by omega⟩ r ≤ s i := by
        rw [TauCeti.orderStatistic_def]
        exact hmono hik
      rw [abs_sub_eq_add_of_ge hxm (hhi.trans hord)]
    rw [← Finset.sum_add_sum_compl B (fun i ↦ |s i - m|),
      ← Finset.sum_add_sum_compl B (fun i ↦ |s i - x|)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcardB, hcardBc] at hB hBc
    have hle_cards : ((N / 2 : ℕ) : ℝ) ≤ ((N - N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N / 2 ≤ N - N / 2)
    have hdiff : ((N / 2 : ℕ) : ℝ) * (m - x) ≤ ((N - N / 2 : ℕ) : ℝ) * (m - x) :=
      mul_le_mul_of_nonneg_right hle_cards (by linarith)
    linarith
  · let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < (N - 1) / 2 + 1
    have hcardB : B.card = (N - 1) / 2 + 1 := card_filter_val_lt (by omega)
    have hcardBc : Bᶜ.card = N - ((N - 1) / 2 + 1) := by
      rw [Finset.card_compl, Fintype.card_fin, hcardB]
    have hB : ∑ i ∈ B, (|s i - m| + (x - m)) ≤ ∑ i ∈ B, |s i - x| := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hik : i ≤ (⟨(N - 1) / 2, by omega⟩ : Fin N) := by
        change i.val ≤ (N - 1) / 2
        omega
      have hord : s i ≤ TauCeti.orderStatistic ⟨(N - 1) / 2, by omega⟩ r := by
        rw [TauCeti.orderStatistic_def]
        exact hmono hik
      rw [abs_sub_eq_add_of_le (hord.trans hlo) hmx]
    have hBc : ∑ i ∈ Bᶜ, (|s i - m| - (x - m)) ≤ ∑ i ∈ Bᶜ, |s i - x| :=
      Finset.sum_le_sum fun i _ ↦ abs_sub_sub_le_of_ge hmx
    rw [← Finset.sum_add_sum_compl B (fun i ↦ |s i - m|),
      ← Finset.sum_add_sum_compl B (fun i ↦ |s i - x|)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcardB, hcardBc] at hB hBc
    have hle_cards : ((N - ((N - 1) / 2 + 1) : ℕ) : ℝ) ≤ (((N - 1) / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N - ((N - 1) / 2 + 1) ≤ (N - 1) / 2 + 1)
    have hdiff : ((N - ((N - 1) / 2 + 1) : ℕ) : ℝ) * (x - m) ≤
        (((N - 1) / 2 + 1 : ℕ) : ℝ) * (x - m) :=
      mul_le_mul_of_nonneg_right hle_cards (by linarith)
    linarith

/-- For any nonempty finite real sample `r : Fin N → ℝ`, `ProbabilityTheory.centralSampleMedian r`
is a one-dimensional geometric median of `r`. -/
theorem isGeometricMedian1D_centralSampleMedian {N : ℕ} [NeZero N] (r : Fin N → ℝ) :
    IsGeometricMedian1D r (centralSampleMedian r) := by
  have hN : 0 < N := NeZero.pos N
  have hmono : TauCeti.orderStatistic ⟨(N - 1) / 2, by omega⟩ r ≤
      TauCeti.orderStatistic ⟨N / 2, by omega⟩ r := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort r (by change (N - 1) / 2 ≤ N / 2; omega)
  rw [centralSampleMedian_def]
  exact isGeometricMedian1D_of_mem_Icc_orderStatistic (by linarith) (by linarith)

/-- Lower central order-statistic bound: every one-dimensional geometric median `m` of `r` is at
least `TauCeti.orderStatistic ⟨(N - 1) / 2, _⟩ r`. -/
theorem orderStatistic_le_of_isGeometricMedian1D {N : ℕ} [NeZero N] {r : Fin N → ℝ} {m : ℝ}
    (hm : IsGeometricMedian1D r m) :
    TauCeti.orderStatistic ⟨(N - 1) / 2, by have := NeZero.pos N; omega⟩ r ≤ m := by
  have hN : 0 < N := NeZero.pos N
  let x := TauCeti.orderStatistic ⟨(N - 1) / 2, by omega⟩ r
  by_contra! hlt
  have hmin := hm x
  let s := r ∘ Tuple.sort r
  have hs_sum : ∀ y : ℝ, ∑ i : Fin N, |r i - y| = ∑ i : Fin N, |s i - y| := fun y ↦
    (Equiv.sum_comp (Tuple.sort r) fun i ↦ |r i - y|).symm
  rw [hs_sum m, hs_sum x] at hmin
  have hmono : Monotone s := Tuple.monotone_sort r
  let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < (N - 1) / 2
  have hcardB : B.card = (N - 1) / 2 := card_filter_val_lt (by omega)
  have hcardBc : Bᶜ.card = N - (N - 1) / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hcardB]
  have hB : ∑ i ∈ B, |s i - x| ≤ ∑ i ∈ B, (|s i - m| + (x - m)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := abs_sub_sub_le_of_le (u := s i) hlt.le
    linarith
  have hBc : ∑ i ∈ Bᶜ, |s i - x| ≤ ∑ i ∈ Bᶜ, (|s i - m| - (x - m)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hik : (⟨(N - 1) / 2, by omega⟩ : Fin N) ≤ i := hi
    have hsi : x ≤ s i := by
      change TauCeti.orderStatistic ⟨(N - 1) / 2, by omega⟩ r ≤ s i
      rw [TauCeti.orderStatistic_def]
      exact hmono hik
    have heq := abs_sub_eq_add_of_ge hlt.le hsi
    linarith
  rw [← Finset.sum_add_sum_compl B (fun i ↦ |s i - m|),
    ← Finset.sum_add_sum_compl B (fun i ↦ |s i - x|)] at hmin
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hcardB, hcardBc] at hB hBc
  have hlt_cards : (((N - 1) / 2 : ℕ) : ℝ) < ((N - (N - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (N - 1) / 2 < N - (N - 1) / 2)
  have hstrict : (((N - 1) / 2 : ℕ) : ℝ) * (x - m) < ((N - (N - 1) / 2 : ℕ) : ℝ) * (x - m) :=
    mul_lt_mul_of_pos_right hlt_cards (by linarith)
  linarith

/-- Upper central order-statistic bound: every one-dimensional geometric median `m` of `r` is at
most `TauCeti.orderStatistic ⟨N / 2, _⟩ r`. -/
theorem le_orderStatistic_of_isGeometricMedian1D {N : ℕ} [NeZero N] {r : Fin N → ℝ} {m : ℝ}
    (hm : IsGeometricMedian1D r m) :
    m ≤ TauCeti.orderStatistic ⟨N / 2, by have := NeZero.pos N; omega⟩ r := by
  have hN : 0 < N := NeZero.pos N
  let x := TauCeti.orderStatistic ⟨N / 2, by omega⟩ r
  by_contra! hgt
  have hmin := hm x
  let s := r ∘ Tuple.sort r
  have hs_sum : ∀ y : ℝ, ∑ i : Fin N, |r i - y| = ∑ i : Fin N, |s i - y| := fun y ↦
    (Equiv.sum_comp (Tuple.sort r) fun i ↦ |r i - y|).symm
  rw [hs_sum m, hs_sum x] at hmin
  have hmono : Monotone s := Tuple.monotone_sort r
  let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < N / 2 + 1
  have hcardB : B.card = N / 2 + 1 := card_filter_val_lt (by omega)
  have hcardBc : Bᶜ.card = N - (N / 2 + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hcardB]
  have hB : ∑ i ∈ B, |s i - x| ≤ ∑ i ∈ B, (|s i - m| - (m - x)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hik : i ≤ (⟨N / 2, by omega⟩ : Fin N) := by
      change i.val ≤ N / 2
      omega
    have hsi : s i ≤ x := by
      change s i ≤ TauCeti.orderStatistic ⟨N / 2, by omega⟩ r
      rw [TauCeti.orderStatistic_def]
      exact hmono hik
    have heq := abs_sub_eq_add_of_le hsi hgt.le
    linarith
  have hBc : ∑ i ∈ Bᶜ, |s i - x| ≤ ∑ i ∈ Bᶜ, (|s i - m| + (m - x)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := abs_sub_sub_le_of_ge (u := s i) hgt.le
    linarith
  rw [← Finset.sum_add_sum_compl B (fun i ↦ |s i - m|),
    ← Finset.sum_add_sum_compl B (fun i ↦ |s i - x|)] at hmin
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hcardB, hcardBc] at hB hBc
  have hlt_cards : ((N - (N / 2 + 1) : ℕ) : ℝ) < ((N / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N - (N / 2 + 1) < N / 2 + 1)
  have hstrict : ((N - (N / 2 + 1) : ℕ) : ℝ) * (m - x) < ((N / 2 + 1 : ℕ) : ℝ) * (m - x) :=
    mul_lt_mul_of_pos_right hlt_cards (by linarith)
  linarith

/-- Exact characterization of one-dimensional geometric medians on `Fin N → ℝ` (`[NeZero N]`):
`IsGeometricMedian1D r m` holds if and only if `m` lies in the closed interval between the two
central order statistics of `r`. -/
theorem isGeometricMedian1D_iff_mem_Icc_orderStatistic {N : ℕ} [NeZero N] (r : Fin N → ℝ) (m : ℝ) :
    IsGeometricMedian1D r m ↔
      TauCeti.orderStatistic ⟨(N - 1) / 2, by have := NeZero.pos N; omega⟩ r ≤ m ∧
        m ≤ TauCeti.orderStatistic ⟨N / 2, by have := NeZero.pos N; omega⟩ r :=
  ⟨fun hm ↦ ⟨orderStatistic_le_of_isGeometricMedian1D hm,
    le_orderStatistic_of_isGeometricMedian1D hm⟩,
    fun ⟨hlo, hhi⟩ ↦ isGeometricMedian1D_of_mem_Icc_orderStatistic hlo hhi⟩

end GeometricMedian1D

section MedianBreakdown

/-- Sharp deterministic breakdown bound for one-dimensional geometric medians: if a subset
`H : Finset (Fin N)` of cardinality at least `(1 - α) * N` (`α < 1 / 2`, so `H` is a strict
majority) satisfies `|r i - μ| ≤ ρ` for every `i ∈ H`, then every one-dimensional geometric median
`m` of `r` satisfies `|m - μ| ≤ ρ`. -/
theorem abs_sub_le_of_isGeometricMedian1D {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    {H : Finset (Fin N)} {μ ρ α m : ℝ} (hα : α < 1 / 2)
    (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ)) (hH : ∀ i ∈ H, |r i - μ| ≤ ρ)
    (hm : IsGeometricMedian1D r m) : |m - μ| ≤ ρ := by
  have hNpos : 0 < N := NeZero.pos N
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hhalf : (N : ℝ) / 2 < (H.card : ℝ) := by nlinarith
  have hhalf_nat : N / 2 < H.card := by
    by_contra! hle
    have hcast : (H.card : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    have hdiv : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
      have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      have h2 : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hup : TauCeti.orderStatistic ⟨N / 2, by omega⟩ r ≤ μ + ρ := by
    rw [TauCeti.orderStatistic_le_iff]
    refine lt_of_lt_of_le hhalf_nat (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    linarith [(abs_le.mp (hH i hi)).2]
  have hlo : μ - ρ ≤ TauCeti.orderStatistic ⟨(N - 1) / 2, by omega⟩ r := by
    by_contra! hlt
    rw [TauCeti.orderStatistic_lt_iff] at hlt
    let S := Finset.univ.filter fun i : Fin N ↦ r i < μ - ρ
    have hdisj : Disjoint H S := by
      rw [Finset.disjoint_left]
      intro i hiH hiS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
      linarith [(abs_le.mp (hH i hiH)).1]
    have hunion : H.card + S.card ≤ N := by
      calc
        H.card + S.card = (H ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := Fintype.card_fin N
    have hScard : (N - 1) / 2 < S.card := hlt
    omega
  have hm_lo := orderStatistic_le_of_isGeometricMedian1D hm
  have hm_hi := le_orderStatistic_of_isGeometricMedian1D hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharp deterministic breakdown bound for `ProbabilityTheory.centralSampleMedian`: if at least
`(1 - α) * N` observations (`α < 1 / 2`) lie within distance `ρ` of `μ`, then
`|centralSampleMedian r - μ| ≤ ρ`. -/
theorem abs_centralSampleMedian_sub_le {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    {H : Finset (Fin N)} {μ ρ α : ℝ} (hα : α < 1 / 2)
    (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ)) (hH : ∀ i ∈ H, |r i - μ| ≤ ρ) :
    |centralSampleMedian r - μ| ≤ ρ :=
  abs_sub_le_of_isGeometricMedian1D hα hHcard hH (isGeometricMedian1D_centralSampleMedian r)

/-- For `α < 1 / 2`, the radical factor `Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))` is at least `1`
(since `(1 - α)^2 - (1 - 2α) = α^2 ≥ 0`). -/
theorem one_le_sqrt_sq_div_sub_two_mul {α : ℝ} (hα : α < 1 / 2) :
    1 ≤ Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α)) := by
  rw [Real.one_le_sqrt, one_le_div (by linarith)]
  nlinarith [sq_nonneg α]

/-- Factored form of `ProbabilityTheory.one_le_sqrt_sq_div_sub_two_mul`: for `α < 1 / 2`,
`1 ≤ (1 - α) * Real.sqrt (1 / (1 - 2 * α))`. -/
theorem one_le_mul_sqrt_inv_sub_two_mul {α : ℝ} (hα : α < 1 / 2) :
    1 ≤ (1 - α) * Real.sqrt (1 / (1 - 2 * α)) := by
  have h1 := one_le_sqrt_sq_div_sub_two_mul hα
  have h1α : 0 ≤ 1 - α := by linarith
  have heq : Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α)) =
      (1 - α) * Real.sqrt (1 / (1 - 2 * α)) := by
    rw [show (1 - α) ^ 2 / (1 - 2 * α) = (1 - α) ^ 2 * (1 / (1 - 2 * α)) by ring,
      Real.sqrt_mul (sq_nonneg (1 - α)), Real.sqrt_sq h1α]
  rwa [heq] at h1

/-- Radical-factor corollary of `ProbabilityTheory.abs_centralSampleMedian_sub_le`: for
`α < 1 / 2` and `0 ≤ ρ`, `|centralSampleMedian r - μ| ≤ (1 - α) * √(1 / (1 - 2α)) * ρ`. -/
theorem abs_centralSampleMedian_sub_le_feng {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    {H : Finset (Fin N)} {μ ρ α : ℝ} (hα : α < 1 / 2) (hρ : 0 ≤ ρ)
    (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ)) (hH : ∀ i ∈ H, |r i - μ| ≤ ρ) :
    |centralSampleMedian r - μ| ≤ (1 - α) * Real.sqrt (1 / (1 - 2 * α)) * ρ := by
  calc
    |centralSampleMedian r - μ| ≤ 1 * ρ := by
      simpa using abs_centralSampleMedian_sub_le hα hHcard hH
    _ ≤ (1 - α) * Real.sqrt (1 / (1 - 2 * α)) * ρ :=
      mul_le_mul_of_nonneg_right (one_le_mul_sqrt_inv_sub_two_mul hα) hρ

end MedianBreakdown

section NearestNeighbors

/-- The `k`-nearest-neighbor index selector around anchor `c : ℝ` for a tuple `r : Fin N → ℝ`,
defined canonically as the image of the prefix `{p : Fin N | p.val < k}` under the stable sorting
permutation `Tuple.sort (fun i ↦ |r i - c|)`. -/
noncomputable def nearestNeighbors {N : ℕ} (r : Fin N → ℝ) (c : ℝ) (k : ℕ) : Finset (Fin N) :=
  (Finset.univ.filter fun p : Fin N ↦ p.val < k).image (Tuple.sort fun i : Fin N ↦ |r i - c|)

/-- Unfolding lemma for `ProbabilityTheory.nearestNeighbors`. -/
lemma nearestNeighbors_def {N : ℕ} (r : Fin N → ℝ) (c : ℝ) (k : ℕ) :
    nearestNeighbors r c k =
      (Finset.univ.filter fun p : Fin N ↦ p.val < k).image
        (Tuple.sort fun i : Fin N ↦ |r i - c|) :=
  rfl

/-- For `k ≤ N`, `ProbabilityTheory.nearestNeighbors r c k` contains exactly `k` indices. -/
theorem card_nearestNeighbors {N : ℕ} (r : Fin N → ℝ) (c : ℝ) {k : ℕ} (hk : k ≤ N) :
    (nearestNeighbors r c k).card = k := by
  rw [nearestNeighbors_def, Finset.card_image_of_injective _ (Equiv.injective _)]
  exact card_filter_val_lt hk

/-- Nearest-neighbor separation: every selected index `i ∈ nearestNeighbors r c k` is at least as
close to `c` as every unselected index `j ∉ nearestNeighbors r c k`. -/
theorem abs_sub_le_of_mem_nearestNeighbors {N : ℕ} {r : Fin N → ℝ} {c : ℝ} {k : ℕ}
    {i j : Fin N} (hi : i ∈ nearestNeighbors r c k) (hj : j ∉ nearestNeighbors r c k) :
    |r i - c| ≤ |r j - c| := by
  let d : Fin N → ℝ := fun l ↦ |r l - c|
  let σ : Equiv.Perm (Fin N) := Tuple.sort d
  rw [nearestNeighbors_def] at hi hj
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  let q : Fin N := σ.symm j
  have hqj : σ q = j := σ.apply_symm_apply j
  have hq : ¬ q.val < k := by
    intro hlt
    apply hj
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩, hqj⟩
  have hpq : p ≤ q := by
    change p.val ≤ q.val
    omega
  have hmono := Tuple.monotone_sort d hpq
  simpa only [Function.comp_apply, d, σ, hqj] using hmono

/-- Subset-radius transfer for `ProbabilityTheory.nearestNeighbors`: if at least `k` indices lie in
a subset `H` satisfying `|r i - c| ≤ R`, then every `i ∈ nearestNeighbors r c k` satisfies
`|r i - c| ≤ R`. -/
theorem abs_sub_le_of_mem_nearestNeighbors_of_subset_bound {N : ℕ} {r : Fin N → ℝ} {c R : ℝ}
    {k : ℕ} {H : Finset (Fin N)} (hk : k ≤ H.card) (hH : ∀ i ∈ H, |r i - c| ≤ R)
    {i : Fin N} (hi : i ∈ nearestNeighbors r c k) : |r i - c| ≤ R := by
  classical
  let S := nearestNeighbors r c k
  by_cases hsub : H ⊆ S
  · have hHleN : H.card ≤ N := by
      simpa [Fintype.card_fin] using Finset.card_le_univ H
    have hScard : S.card = k := card_nearestNeighbors r c (hk.trans hHleN)
    have hEq : H = S := Finset.eq_of_subset_of_card_le hsub (hScard.symm ▸ hk)
    exact hH i (hEq ▸ hi)
  · obtain ⟨j, hjH, hjS⟩ := Finset.not_subset.mp hsub
    exact (abs_sub_le_of_mem_nearestNeighbors hi hjS).trans (hH j hjH)

/-- One-dimensional median-anchored nearest-neighbor trimmed mean: the arithmetic mean of the `k`
observations closest to `ProbabilityTheory.centralSampleMedian r`. -/
noncomputable def medianTrimmedMean1D {N : ℕ} [NeZero N] (r : Fin N → ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ i ∈ nearestNeighbors r (centralSampleMedian r) k, r i

/-- Unfolding lemma for `ProbabilityTheory.medianTrimmedMean1D`. -/
lemma medianTrimmedMean1D_def {N : ℕ} [NeZero N] (r : Fin N → ℝ) (k : ℕ) :
    medianTrimmedMean1D r k =
      (1 / (k : ℝ)) * ∑ i ∈ nearestNeighbors r (centralSampleMedian r) k, r i :=
  rfl

/-- Coordinatewise median-anchored nearest-neighbor trimmed mean in Euclidean space
`EuclideanSpace ℝ (Fin d)`, applying `ProbabilityTheory.medianTrimmedMean1D` independently to each
of the `d` coordinates. -/
noncomputable def coordMedianTrimmedMean {N d : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ medianTrimmedMean1D (fun i ↦ r i j) k

/-- Unfolding lemma for `ProbabilityTheory.coordMedianTrimmedMean`. -/
lemma coordMedianTrimmedMean_def {N d : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    coordMedianTrimmedMean r k =
      WithLp.toLp 2 fun j ↦ medianTrimmedMean1D (fun i ↦ r i j) k :=
  rfl

@[simp, grind =]
lemma coordMedianTrimmedMean_apply {N d : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin d) :
    coordMedianTrimmedMean r k j = medianTrimmedMean1D (fun i ↦ r i j) k :=
  rfl

end NearestNeighbors

section TrimmedMeanErrorBounds

/-- Sharp finite-sample error bound for any `k`-nearest-neighbor subset around any one-dimensional
geometric median: if `α < 1 / 2`, `0 ≤ ρ`, `(1 - α) * N ≤ S.card`, `S.card ≤ H.card`, `m` is a
1D geometric median of `r`, every `i ∈ S` is at least as close to `m` as every `j ∉ S`, and every
inlier `i ∈ H` lies within `ρ` of the clean sample mean `μ = (1 / H.card) * ∑ l ∈ H, r l`, then
`|(1 / S.card) * ∑ i ∈ S, r i - (1 / H.card) * ∑ i ∈ H, r i| ≤ (4 * α / (1 - α)) * ρ`. -/
theorem abs_subset_mean_sub_mean_le_of_nearest {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    {H S : Finset (Fin N)} {m α ρ : ℝ} (hα : α < 1 / 2) (hρ : 0 ≤ ρ)
    (hScard : (1 - α) * (N : ℝ) ≤ (S.card : ℝ)) (hSH : S.card ≤ H.card)
    (hm : IsGeometricMedian1D r m) (hnear : ∀ i ∈ S, ∀ j ∉ S, |r i - m| ≤ |r j - m|)
    (hH : ∀ i ∈ H, |r i - (1 / (H.card : ℝ)) * ∑ l ∈ H, r l| ≤ ρ) :
    |(1 / (S.card : ℝ)) * ∑ i ∈ S, r i - (1 / (H.card : ℝ)) * ∑ i ∈ H, r i| ≤
      (4 * α / (1 - α)) * ρ := by
  classical
  let μ : ℝ := (1 / (H.card : ℝ)) * ∑ l ∈ H, r l
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1α : 0 < 1 - α := by linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (mul_pos h1α hNpos) hScard
  have hSH_real : (S.card : ℝ) ≤ (H.card : ℝ) := Nat.cast_le.mpr hSH
  have hHpos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le hSpos hSH_real
  have hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ) := hScard.trans hSH_real
  have hSU : S.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hHU : H.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ H
  have hα_nonneg : 0 ≤ α := by
    have : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hSU
    nlinarith
  have hmμ : |m - μ| ≤ ρ := abs_sub_le_of_isGeometricMedian1D hα hHcard hH hm
  have hHm : ∀ i ∈ H, |r i - m| ≤ 2 * ρ := fun i hi ↦ by
    calc
      |r i - m| = |(r i - μ) - (m - μ)| := by ring_nf
      _ ≤ |r i - μ| + |m - μ| := abs_sub _ _
      _ ≤ ρ + ρ := add_le_add (hH i hi) hmμ
      _ = 2 * ρ := by ring
  have hSm : ∀ i ∈ S, |r i - m| ≤ 2 * ρ := fun i hi ↦ by
    by_cases hsub : H ⊆ S
    · have hEq : H = S := Finset.eq_of_subset_of_card_le hsub hSH
      exact hHm i (hEq ▸ hi)
    · obtain ⟨j, hjH, hjS⟩ := Finset.not_subset.mp hsub
      exact (hnear i hi j hjS).trans (hHm j hjH)
  have hSμ : ∀ i ∈ S, |r i - μ| ≤ 3 * ρ := fun i hi ↦ by
    calc
      |r i - μ| = |(r i - m) + (m - μ)| := by ring_nf
      _ ≤ |r i - m| + |m - μ| := abs_add_le _ _
      _ ≤ 2 * ρ + ρ := add_le_add (hSm i hi) hmμ
      _ = 3 * ρ := by ring
  have hHsum_zero : ∑ i ∈ H, (r i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hHne : (H.card : ℝ) ≠ 0 := ne_of_gt hHpos
    dsimp [μ]
    field_simp [hHne]
    ring
  have hdecomp : ∑ i ∈ S, (r i - μ) =
      ∑ i ∈ S \ H, (r i - μ) - ∑ i ∈ H \ S, (r i - μ) := by
    have hS_split : ∑ i ∈ S \ H, (r i - μ) + ∑ i ∈ S ∩ H, (r i - μ) = ∑ i ∈ S, (r i - μ) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S H), Finset.sdiff_union_inter]
    have hH_split : ∑ i ∈ H \ S, (r i - μ) + ∑ i ∈ H ∩ S, (r i - μ) = ∑ i ∈ H, (r i - μ) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter H S), Finset.sdiff_union_inter]
    rw [Finset.inter_comm H S, hHsum_zero] at hH_split
    linarith
  have hcard_HS : ((H \ S).card : ℝ) ≤ α * (N : ℝ) := by
    have hsub : H \ S ⊆ Sᶜ := fun i hi ↦
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    have hle : (H \ S).card ≤ N - S.card := by
      calc
        (H \ S).card ≤ Sᶜ.card := Finset.card_le_card hsub
        _ = N - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hle_real : ((H \ S).card : ℝ) ≤ (N : ℝ) - (S.card : ℝ) := by
      have : ((N - S.card : ℕ) : ℝ) = (N : ℝ) - (S.card : ℝ) := Nat.cast_sub hSU
      exact (Nat.cast_le.mpr hle).trans_eq this
    linarith
  have hcard_SH : ((S \ H).card : ℝ) ≤ α * (N : ℝ) := by
    have hsub : S \ H ⊆ Hᶜ := fun i hi ↦
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    have hle : (S \ H).card ≤ N - H.card := by
      calc
        (S \ H).card ≤ Hᶜ.card := Finset.card_le_card hsub
        _ = N - H.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hle_real : ((S \ H).card : ℝ) ≤ (N : ℝ) - (H.card : ℝ) := by
      have : ((N - H.card : ℕ) : ℝ) = (N : ℝ) - (H.card : ℝ) := Nat.cast_sub hHU
      exact (Nat.cast_le.mpr hle).trans_eq this
    linarith
  have hsum_SH : |∑ i ∈ S \ H, (r i - μ)| ≤ 3 * α * (N : ℝ) * ρ := by
    calc
      |∑ i ∈ S \ H, (r i - μ)| ≤ ∑ i ∈ S \ H, |r i - μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S \ H, (3 * ρ) :=
        Finset.sum_le_sum fun i hi ↦ hSμ i (Finset.sdiff_subset hi)
      _ = ((S \ H).card : ℝ) * (3 * ρ) := by simp
      _ ≤ (α * (N : ℝ)) * (3 * ρ) := mul_le_mul_of_nonneg_right hcard_SH (by linarith)
      _ = 3 * α * (N : ℝ) * ρ := by ring
  have hsum_HS : |∑ i ∈ H \ S, (r i - μ)| ≤ α * (N : ℝ) * ρ := by
    calc
      |∑ i ∈ H \ S, (r i - μ)| ≤ ∑ i ∈ H \ S, |r i - μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ H \ S, ρ := Finset.sum_le_sum fun i hi ↦ hH i (Finset.sdiff_subset hi)
      _ = ((H \ S).card : ℝ) * ρ := by simp
      _ ≤ (α * (N : ℝ)) * ρ := mul_le_mul_of_nonneg_right hcard_HS hρ
      _ = α * (N : ℝ) * ρ := by ring
  have hsum_S : |∑ i ∈ S, (r i - μ)| ≤ 4 * α * (N : ℝ) * ρ := by
    rw [hdecomp]
    calc
      |∑ i ∈ S \ H, (r i - μ) - ∑ i ∈ H \ S, (r i - μ)|
        ≤ |∑ i ∈ S \ H, (r i - μ)| + |∑ i ∈ H \ S, (r i - μ)| := abs_sub _ _
      _ ≤ 3 * α * (N : ℝ) * ρ + α * (N : ℝ) * ρ := add_le_add hsum_SH hsum_HS
      _ = 4 * α * (N : ℝ) * ρ := by ring
  have hmean_diff : (1 / (S.card : ℝ)) * ∑ i ∈ S, r i - μ =
      (∑ i ∈ S, (r i - μ)) / (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hSne : (S.card : ℝ) ≠ 0 := ne_of_gt hSpos
    field_simp [hSne]
  change |(1 / (S.card : ℝ)) * ∑ i ∈ S, r i - μ| ≤ (4 * α / (1 - α)) * ρ
  rw [hmean_diff, abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
  calc
    |∑ i ∈ S, (r i - μ)| ≤ 4 * α * (N : ℝ) * ρ := hsum_S
    _ = (4 * α / (1 - α)) * ρ * ((1 - α) * (N : ℝ)) := by
      have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α
      field_simp [h1α_ne]
    _ ≤ (4 * α / (1 - α)) * ρ * (S.card : ℝ) := by
      refine mul_le_mul_of_nonneg_left hScard ?_
      exact mul_nonneg (div_nonneg (by linarith) h1α.le) hρ

/-- Sharp finite-sample error bound for the 1D median-anchored nearest-neighbor trimmed mean
`ProbabilityTheory.medianTrimmedMean1D`: if `α < 1 / 2`, `0 ≤ ρ`, `(1 - α) * N ≤ k`, `k ≤ H.card`,
and every inlier `i ∈ H` lies within `ρ` of `(1 / H.card) * ∑ l ∈ H, r l`, then
`|medianTrimmedMean1D r k - (1 / H.card) * ∑ i ∈ H, r i| ≤ (4 * α / (1 - α)) * ρ`. -/
theorem abs_medianTrimmedMean1D_sub_mean_le {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    {H : Finset (Fin N)} {k : ℕ} {α ρ : ℝ} (hα : α < 1 / 2) (hρ : 0 ≤ ρ)
    (hk_lo : (1 - α) * (N : ℝ) ≤ (k : ℝ)) (hk_hi : k ≤ H.card)
    (hH : ∀ i ∈ H, |r i - (1 / (H.card : ℝ)) * ∑ l ∈ H, r l| ≤ ρ) :
    |medianTrimmedMean1D r k - (1 / (H.card : ℝ)) * ∑ i ∈ H, r i| ≤
      (4 * α / (1 - α)) * ρ := by
  let S := nearestNeighbors r (centralSampleMedian r) k
  have hkN : k ≤ N := hk_hi.trans (by simpa [Fintype.card_fin] using Finset.card_le_univ H)
  have hcard : S.card = k := card_nearestNeighbors r (centralSampleMedian r) hkN
  have hmain := abs_subset_mean_sub_mean_le_of_nearest (S := S) hα hρ
    (hcard.symm ▸ hk_lo) (hcard.symm ▸ hk_hi)
    (isGeometricMedian1D_centralSampleMedian r)
    (fun _ hi _ hj ↦ abs_sub_le_of_mem_nearestNeighbors hi hj)
    hH
  rw [hcard] at hmain
  rwa [medianTrimmedMean1D_def]

/-- Sharp finite-sample Euclidean (`L²`) error bound for the coordinatewise median-anchored
nearest-neighbor trimmed mean `ProbabilityTheory.coordMedianTrimmedMean` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem norm_coordMedianTrimmedMean_sub_mean_le {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {k : ℕ} {α ρ : ℝ}
    (hα : α < 1 / 2) (hρ : 0 ≤ ρ) (hk_lo : (1 - α) * (N : ℝ) ≤ (k : ℝ))
    (hk_hi : k ≤ H.card)
    (hH : ∀ i ∈ H, ∀ j : Fin d, |r i j - ((1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j| ≤ ρ) :
    ‖coordMedianTrimmedMean r k - (1 / (H.card : ℝ)) • ∑ l ∈ H, r l‖ ≤
      (4 * α / (1 - α)) * ρ * Real.sqrt d := by
  have h1α : 0 < 1 - α := by linarith
  have hkN : k ≤ N := hk_hi.trans (by simpa [Fintype.card_fin] using Finset.card_le_univ H)
  have hα_nonneg : 0 ≤ α := by
    have hkN_real : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    nlinarith
  let C : ℝ := (4 * α / (1 - α)) * ρ
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (by linarith) h1α.le) hρ
  have hcoord : ∀ j : Fin d,
      ‖(coordMedianTrimmedMean r k - (1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j‖ ≤ C := by
    intro j
    have hmean_j : ((1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j =
        (1 / (H.card : ℝ)) * ∑ l ∈ H, r l j := by
      simp
    change |coordMedianTrimmedMean r k j - ((1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j| ≤ C
    rw [coordMedianTrimmedMean_apply, hmean_j]
    refine abs_medianTrimmedMean1D_sub_mean_le hα hρ hk_lo hk_hi fun i hi ↦ ?_
    rw [← hmean_j]
    exact hH i hi j
  rw [EuclideanSpace.norm_eq]
  have hsum_sq : ∑ j : Fin d,
      ‖(coordMedianTrimmedMean r k - (1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j‖ ^ 2 ≤
        (d : ℝ) * C ^ 2 := by
    calc
      ∑ j : Fin d, ‖(coordMedianTrimmedMean r k - (1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j‖ ^ 2
        ≤ ∑ _j : Fin d, C ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
      _ = (d : ℝ) * C ^ 2 := by simp
  calc
    Real.sqrt (∑ j : Fin d,
        ‖(coordMedianTrimmedMean r k - (1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt d * C := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC]
    _ = C * Real.sqrt d := mul_comm _ _

/-- Algebraic comparison between the sharp constant `4 * α / (1 - α)` and the radical-factor
expression `(α / (1 - α)) * (2 + 2 * √((1 - α)^2 / (1 - 2α)))` for `0 ≤ α < 1 / 2`. -/
theorem four_mul_div_le_mul_two_add_two_mul_sqrt {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) :
    4 * α / (1 - α) ≤
      (α / (1 - α)) * (2 + 2 * Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) := by
  have h1 := one_le_sqrt_sq_div_sub_two_mul hα₁
  have hfactor : 0 ≤ α / (1 - α) := div_nonneg hα₀ (by linarith)
  have hlhs : 4 * α / (1 - α) = (α / (1 - α)) * 4 := by ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left (by linarith) hfactor

/-- Relaxed `2 + 2 * √((1 - α)^2 / (1 - 2α))` corollary for `ProbabilityTheory.medianTrimmedMean1D`.
-/
theorem abs_medianTrimmedMean1D_sub_mean_le_two_add_two_sqrt {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    {H : Finset (Fin N)} {k : ℕ} {α ρ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) (hρ : 0 ≤ ρ)
    (hk_lo : (1 - α) * (N : ℝ) ≤ (k : ℝ)) (hk_hi : k ≤ H.card)
    (hH : ∀ i ∈ H, |r i - (1 / (H.card : ℝ)) * ∑ l ∈ H, r l| ≤ ρ) :
    |medianTrimmedMean1D r k - (1 / (H.card : ℝ)) * ∑ i ∈ H, r i| ≤
      (α / (1 - α)) * (2 + 2 * Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * ρ := by
  calc
    |medianTrimmedMean1D r k - (1 / (H.card : ℝ)) * ∑ i ∈ H, r i|
      ≤ (4 * α / (1 - α)) * ρ := abs_medianTrimmedMean1D_sub_mean_le hα₁ hρ hk_lo hk_hi hH
    _ ≤ (α / (1 - α)) * (2 + 2 * Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * ρ :=
      mul_le_mul_of_nonneg_right (four_mul_div_le_mul_two_add_two_mul_sqrt hα₀ hα₁) hρ

/-- Relaxed `2 + 2 * √((1 - α)^2 / (1 - 2α))` Euclidean (`L²`) corollary for
`ProbabilityTheory.coordMedianTrimmedMean` on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_coordMedianTrimmedMean_sub_mean_le_two_add_two_sqrt {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {k : ℕ} {α ρ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) (hρ : 0 ≤ ρ) (hk_lo : (1 - α) * (N : ℝ) ≤ (k : ℝ))
    (hk_hi : k ≤ H.card)
    (hH : ∀ i ∈ H, ∀ j : Fin d, |r i j - ((1 / (H.card : ℝ)) • ∑ l ∈ H, r l) j| ≤ ρ) :
    ‖coordMedianTrimmedMean r k - (1 / (H.card : ℝ)) • ∑ l ∈ H, r l‖ ≤
      (α / (1 - α)) * (2 + 2 * Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * ρ * Real.sqrt d := by
  calc
    ‖coordMedianTrimmedMean r k - (1 / (H.card : ℝ)) • ∑ l ∈ H, r l‖
      ≤ (4 * α / (1 - α)) * ρ * Real.sqrt d :=
        norm_coordMedianTrimmedMean_sub_mean_le hα₁ hρ hk_lo hk_hi hH
    _ ≤ (α / (1 - α)) * (2 + 2 * Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * ρ * Real.sqrt d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (four_mul_div_le_mul_two_add_two_mul_sqrt hα₀ hα₁) hρ)
        (Real.sqrt_nonneg d)

end TrimmedMeanErrorBounds

section SharpnessWitness

/-- Concrete `N = 6` sharpness witness `r = ![-1, -1, 1, 1, 29/10, 29/10]` with inlier set
`H = {0, 1, 2, 3}`, `α = 1 / 3`, `k = 4`, and `ρ = 1`:
1. `centralSampleMedian r = 1` and `1` is the unique 1D geometric median of `r`;
2. the clean mean over `H` is `0` and every `i ∈ H` satisfies `|r i - 0| ≤ 1`;
3. `medianTrimmedMean1D r 4 = 39 / 20`;
4. `(α / (1 - α)) * (2 + √((1 - α)^2 / (1 - 2α))) * 1 < |medianTrimmedMean1D r 4 - 0| ≤
   (4 * α / (1 - α)) * 1`, showing that the coefficient `4` in `(4 * α / (1 - α)) * ρ` cannot be
   lowered to `2 + √((1 - α)^2 / (1 - 2α))`. -/
theorem medianTrimmedMean1D_sharpness_witness :
    let r : Fin 6 → ℝ := ![-1, -1, 1, 1, (29 : ℝ) / 10, 29 / 10]
    let H : Finset (Fin 6) := {0, 1, 2, 3}
    let α : ℝ := 1 / 3
    centralSampleMedian r = 1 ∧
      (∀ m : ℝ, IsGeometricMedian1D r m ↔ m = 1) ∧
      (1 / (H.card : ℝ)) * (∑ i ∈ H, r i) = 0 ∧
      (∀ i ∈ H, |r i - 0| ≤ 1) ∧
      medianTrimmedMean1D r 4 = 39 / 20 ∧
      (α / (1 - α)) * (2 + Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * 1 <
        |medianTrimmedMean1D r 4 - 0| ∧
      |medianTrimmedMean1D r 4 - 0| ≤ (4 * α / (1 - α)) * 1 := by
  let r : Fin 6 → ℝ := ![-1, -1, 1, 1, (29 : ℝ) / 10, 29 / 10]
  let H : Finset (Fin 6) := {0, 1, 2, 3}
  let α : ℝ := 1 / 3
  have hrmono : Monotone r := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (by decide) | norm_num [r]
  have hsort : Tuple.sort r = Equiv.refl (Fin 6) :=
    Tuple.sort_eq_refl_iff_monotone.mpr hrmono
  have hord2 : TauCeti.orderStatistic (⟨(6 - 1) / 2, by omega⟩ : Fin 6) r = 1 := by
    rw [TauCeti.orderStatistic_def, hsort]
    rfl
  have hord3 : TauCeti.orderStatistic (⟨6 / 2, by omega⟩ : Fin 6) r = 1 := by
    rw [TauCeti.orderStatistic_def, hsort]
    rfl
  have hmed : centralSampleMedian r = 1 := by
    rw [centralSampleMedian_def, hord2, hord3]
    norm_num
  have hgeom : ∀ m : ℝ, IsGeometricMedian1D r m ↔ m = 1 := by
    intro m
    rw [isGeometricMedian1D_iff_mem_Icc_orderStatistic, hord2, hord3]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hHcard : H.card = 4 := by decide
  have hHmean : (1 / (H.card : ℝ)) * (∑ i ∈ H, r i) = 0 := by
    have hsumH : ∑ i ∈ H, r i = r 0 + r 1 + r 2 + r 3 := by
      simp [H, add_assoc]
    rw [hHcard, hsumH]
    norm_num [r]
  have hHbound : ∀ i ∈ H, |r i - 0| ≤ 1 := by
    intro i hi
    fin_cases i
    all_goals first | exact absurd hi (by decide) | norm_num [r]
  have hnn : nearestNeighbors r 1 4 = ({2, 3, 4, 5} : Finset (Fin 6)) := by
    let T : Finset (Fin 6) := {2, 3, 4, 5}
    have hTcard : T.card = 4 := by decide
    have hsub : T ⊆ nearestNeighbors r 1 4 := by
      intro i hi
      by_contra hni
      have hcard_nn : (nearestNeighbors r 1 4).card = 4 :=
        card_nearestNeighbors r 1 (by decide)
      have hnotsub : ¬ nearestNeighbors r 1 4 ⊆ T := by
        intro hsub'
        have hEq := Finset.eq_of_subset_of_card_le hsub' (by rw [hTcard, hcard_nn])
        exact hni (hEq ▸ hi)
      obtain ⟨j, hj_nn, hj_notT⟩ := Finset.not_subset.mp hnotsub
      have hij := abs_sub_le_of_mem_nearestNeighbors hj_nn hni
      have hi_le : |r i - 1| ≤ 19 / 10 := by
        fin_cases i
        all_goals first | exact absurd hi (by decide) | norm_num [r]
      have hj_gt : 19 / 10 < |r j - 1| := by
        fin_cases j
        all_goals first | exact absurd hj_notT (by decide) | norm_num [r]
      linarith
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_nearestNeighbors r 1 (by decide), hTcard])).symm
  have htm : medianTrimmedMean1D r 4 = 39 / 20 := by
    rw [medianTrimmedMean1D_def, hmed, hnn]
    have hsumT : ∑ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), r i = r 2 + r 3 + r 4 + r 5 := by
      simp [add_assoc]
    rw [hsumT]
    norm_num [r]
  have hlt_feng : (α / (1 - α)) * (2 + Real.sqrt ((1 - α) ^ 2 / (1 - 2 * α))) * 1 <
      |medianTrimmedMean1D r 4 - 0| := by
    rw [htm]
    have hrad : (1 - α) ^ 2 / (1 - 2 * α) = 4 / 3 := by norm_num [α]
    have hsqrt_lt : Real.sqrt (4 / 3) < 19 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hval : |((39 : ℝ) / 20) - 0| = 39 / 20 := by norm_num
    rw [hrad, hval]
    have hfac : α / (1 - α) = 1 / 2 := by norm_num [α]
    rw [hfac]
    linarith
  have hle_sharp : |medianTrimmedMean1D r 4 - 0| ≤ (4 * α / (1 - α)) * 1 := by
    rw [htm]
    norm_num [α]
  exact ⟨hmed, hgeom, hHmean, hHbound, htm, hlt_feng, hle_sharp⟩

end SharpnessWitness

end ProbabilityTheory
