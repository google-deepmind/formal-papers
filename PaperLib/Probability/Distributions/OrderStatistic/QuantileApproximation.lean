/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Sorting Contraction, Quantile `L²` Approximation, and Uniform Concentration

This module develops finite-sample sorting inequalities, Steklov `L²` approximation of monotone
functions on `(0, 1)`, and uniform order-statistic concentration:

1. **Sorting identities and `ℓ²`-contraction**: permutation invariance of coordinatewise sums
   under sorting, the Hardy–Littlewood–Pólya rearrangement inequality for order statistics, and
   non-expansiveness of sorting in `ℓ²` distance.
2. **Quantile `Lᵖ` integrability and `L²` Lipschitz approximation**: `MemLp id p μ` transfers to
   `MemLp μ.quantile p (volume.restrict (Ioo 0 1))`, and any monotone `L²` function on `(0, 1)`
   can be approximated arbitrarily closely in `L²` by a monotone, globally bounded, globally
   Lipschitz function obtained via truncation and Steklov averaging.
3. **Uniform-quantile concentration**: for any `L`-Lipschitz function `f : ℝ → ℝ`, the mean
   squared deviation of `f (U_{(k)})` around `f ((k + 1) / (n + 1))` for an i.i.d.
   `Uniform(0, 1)` sample is at most `L² / (4 * (n + 2))`.

## Main declarations

* `ProbabilityTheory.sum_comp_orderStatistic`,
  `ProbabilityTheory.sum_mul_le_sum_orderStatistic_mul`,
  `ProbabilityTheory.sum_sq_orderStatistic_sub_le`: permutation invariance, rearrangement
  inequality, and `ℓ²`-contraction under sorting.
* `ProbabilityTheory.memLp_quantile_Ioo`,
  `ProbabilityTheory.exists_monotone_bounded_lipschitz_l2_approx`: `Lᵖ` quantile integrability and
  monotone bounded Lipschitz `L²` approximation on `(0, 1)`.
* `ProbabilityTheory.integral_sq_comp_orderStatistic_sub_uniformMeasure`: beta-variance
  concentration of Lipschitz functions of uniform order statistics.

## Formalization notes

None.

## References

* Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, et
  al., *Reconfigurable Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices*,
  arXiv:2203.08184 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Permutation Invariance and Sorting `ℓ²`-Contraction -/

/-- Summing any function of the order statistics of a finite tuple agrees with summing over the
original coordinates. -/
theorem sum_comp_orderStatistic {α β : Type*} [LinearOrder α] [AddCommMonoid β]
    (n : ℕ) (f : α → β) (x : Fin n → α) :
    ∑ k : Fin n, f (TauCeti.orderStatistic k x) = ∑ i : Fin n, f (x i) := by
  simp_rw [TauCeti.orderStatistic_def]
  exact Equiv.sum_comp (Tuple.sort x) fun i ↦ f (x i)

/-- **Hardy–Littlewood–Pólya rearrangement inequality for order statistics**: pairing two tuples
in increasing order maximizes their Euclidean inner product. -/
theorem sum_mul_le_sum_orderStatistic_mul (n : ℕ) (x y : Fin n → ℝ) :
    ∑ i : Fin n, x i * y i ≤
      ∑ k : Fin n, TauCeti.orderStatistic k x * TauCeti.orderStatistic k y := by
  let f : Fin n → ℝ := fun k ↦ TauCeti.orderStatistic k x
  let g : Fin n → ℝ := fun k ↦ TauCeti.orderStatistic k y
  have hf_mono : Monotone f := fun i j hij ↦ by
    simp only [f, TauCeti.orderStatistic_def]; exact Tuple.monotone_sort x hij
  have hg_mono : Monotone g := fun i j hij ↦ by
    simp only [g, TauCeti.orderStatistic_def]; exact Tuple.monotone_sort y hij
  have hmono : Monovary f g := fun i j hij ↦
    hf_mono (lt_of_not_ge fun hji ↦ not_lt_of_ge (hg_mono hji) hij).le
  let σ : Equiv.Perm (Fin n) := (Tuple.sort y).symm * Tuple.sort x
  have hlhs : ∑ i : Fin n, x i * y i = ∑ k : Fin n, f k * g (σ k) := by
    rw [← Equiv.sum_comp (Tuple.sort x) fun i ↦ x i * y i]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, g, σ, TauCeti.orderStatistic_def, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.apply_symm_apply]
  rw [hlhs]
  exact hmono.sum_mul_comp_perm_le_sum_mul

/-- **Sorting `ℓ²`-contraction**: sorting two `n`-tuples does not increase their squared Euclidean
distance. -/
theorem sum_sq_orderStatistic_sub_le (n : ℕ) (x y : Fin n → ℝ) :
    ∑ k : Fin n, (TauCeti.orderStatistic k x - TauCeti.orderStatistic k y) ^ 2 ≤
      ∑ i : Fin n, (x i - y i) ^ 2 := by
  have hx := sum_comp_orderStatistic n (fun t ↦ t ^ 2) x
  have hy := sum_comp_orderStatistic n (fun t ↦ t ^ 2) y
  have hxy := sum_mul_le_sum_orderStatistic_mul n x y
  have hsq (a b : ℝ) : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
  have hlhs :
      ∑ k : Fin n, (TauCeti.orderStatistic k x - TauCeti.orderStatistic k y) ^ 2 =
        (∑ k : Fin n, TauCeti.orderStatistic k x ^ 2) +
          (∑ k : Fin n, TauCeti.orderStatistic k y ^ 2) -
          2 * ∑ k : Fin n, TauCeti.orderStatistic k x * TauCeti.orderStatistic k y := by
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hrhs :
      ∑ i : Fin n, (x i - y i) ^ 2 =
        (∑ i : Fin n, x i ^ 2) + (∑ i : Fin n, y i ^ 2) - 2 * ∑ i : Fin n, x i * y i := by
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

/-! ### 2. Quantile `Lᵖ` Integrability, Steklov Approximation, and Uniform Concentration -/

/-- If `μ` lies in `Lᵖ`, then its quantile function lies in `Lᵖ` on `(0, 1)` with respect to
Lebesgue measure. -/
theorem memLp_quantile_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
    (hμ : MemLp id p μ) :
    MemLp μ.quantile p (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmp := μ.measurePreserving_quantile
  have hmap : MemLp id p ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile) := by
    rwa [hmp.map_eq]
  exact (memLp_map_measure_iff aestronglyMeasurable_id hmp.measurable.aemeasurable).mp hmap

private def clampBound (M t : ℝ) : ℝ :=
  max (-M) (min M t)

private lemma abs_clampBound_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampBound M t| ≤ M := by
  rw [clampBound, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma monotone_clampBound (M : ℝ) : Monotone (clampBound M) :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)

private lemma continuous_clampBound (M : ℝ) : Continuous (clampBound M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_sub_clampBound_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |t - clampBound M t| ≤ |t| := by
  rw [clampBound]
  by_cases h1 : t ≤ -M
  · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1,
      abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (h1.trans (neg_nonpos.mpr hM))]
    linarith
  · push Not at h1
    by_cases h2 : M ≤ t
    · rw [min_eq_left h2, max_eq_right (by linarith : -M ≤ M),
        abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (hM.trans h2)]
      linarith
    · push Not at h2
      rw [min_eq_right h2.le, max_eq_right h1.le, sub_self, abs_zero]
      exact abs_nonneg t

private lemma tendsto_clampBound_nat (t : ℝ) :
    Tendsto (fun n : ℕ ↦ clampBound n t) atTop (𝓝 t) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  obtain ⟨hr1, hr2⟩ := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
  rw [clampBound, min_eq_right hr2, max_eq_right hr1]

private def clampExt (q : ℝ → ℝ) (M u : ℝ) : ℝ :=
  if u ≤ 0 then -M else if 1 ≤ u then M else clampBound M (q u)

private lemma clampExt_eq_of_mem_Ioo {q : ℝ → ℝ} {M u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    clampExt q M u = clampBound M (q u) := by
  rw [clampExt]; split_ifs <;> linarith [hu.1, hu.2]

private lemma abs_clampExt_le {q : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    |clampExt q M u| ≤ M := by
  rw [clampExt]
  split_ifs
  · rw [abs_neg, abs_of_nonneg hM]
  · rw [abs_of_nonneg hM]
  · exact abs_clampBound_le hM (q u)

private lemma monotone_clampExt {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Ioo (0 : ℝ) 1))
    {M : ℝ} (hM : 0 ≤ M) :
    Monotone (clampExt q M) := by
  intro u v huv
  rcases le_or_gt u 0 with hu0 | hu0
  · have hu_eq : clampExt q M u = -M := by rw [clampExt]; split_ifs <;> linarith
    rw [hu_eq]
    exact (abs_le.mp (abs_clampExt_le hM v)).1
  · rcases le_or_gt 1 v with hv1 | hv1
    · have hv_eq : clampExt q M v = M := by rw [clampExt]; split_ifs <;> linarith
      rw [hv_eq]
      exact (abs_le.mp (abs_clampExt_le hM u)).2
    · rw [clampExt_eq_of_mem_Ioo ⟨hu0, huv.trans_lt hv1⟩,
        clampExt_eq_of_mem_Ioo ⟨hu0.trans_le huv, hv1⟩]
      exact monotone_clampBound M (hq ⟨hu0, huv.trans_lt hv1⟩ ⟨hu0.trans_le huv, hv1⟩ huv)

private def steklovAvg (f : ℝ → ℝ) (h u : ℝ) : ℝ :=
  h⁻¹ * ∫ t in (0 : ℝ)..h, f (u + t)

private lemma monotone_steklovAvg {f : ℝ → ℝ} (hf_mono : Monotone f) {h : ℝ} (hh : 0 < h) :
    Monotone (steklovAvg f h) := fun u v huv ↦
  mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hh.le
      (hf_mono.comp (monotone_id.const_add u)).intervalIntegrable
      (hf_mono.comp (monotone_id.const_add v)).intervalIntegrable fun _ _ ↦ hf_mono (by linarith))
    (inv_nonneg.mpr hh.le)

private lemma abs_steklovAvg_le {f : ℝ → ℝ} {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M)
    {h : ℝ} (hh : 0 < h) (u : ℝ) :
    |steklovAvg f h u| ≤ M := by
  rw [steklovAvg, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
    (C := M) (f := fun t ↦ f (u + t)) fun t _ ↦ by simpa [Real.norm_eq_abs] using hf_bdd (u + t)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at h1
  calc h⁻¹ * |∫ t in (0 : ℝ)..h, f (u + t)| ≤ h⁻¹ * (M * h) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
    _ = M := by field_simp

private lemma abs_steklovAvg_sub_le_of_le {f : ℝ → ℝ} (hf_mono : Monotone f) {M : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ M) {h : ℝ} (hh : 0 < h) {u v : ℝ} (huv : u ≤ v) :
    |steklovAvg f h v - steklovAvg f h u| ≤ (2 * M / h) * (v - u) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0)
  by_cases hbig : h ≤ v - u
  · calc |steklovAvg f h v - steklovAvg f h u| ≤ |steklovAvg f h v| + |steklovAvg f h u| :=
          abs_sub _ _
      _ ≤ M + M := add_le_add (abs_steklovAvg_le hf_bdd hh v) (abs_steklovAvg_le hf_bdd hh u)
      _ = (2 * M / h) * h := by field_simp; ring
      _ ≤ (2 * M / h) * (v - u) := mul_le_mul_of_nonneg_left hbig (by positivity)
  · push Not at hbig
    let δ : ℝ := v - u
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr huv
    let g : ℝ → ℝ := fun s ↦ f (u + s)
    have hg_int (a b : ℝ) : IntervalIntegrable g volume a b :=
      (hf_mono.comp (monotone_id.const_add u)).intervalIntegrable
    have hv_eq : ∫ t in (0 : ℝ)..h, f (v + t) = ∫ s in δ..(h + δ), g s := by
      have hcomp := intervalIntegral.integral_comp_add_right g δ (a := (0 : ℝ)) (b := h)
      have heq : (fun t : ℝ ↦ f (v + t)) = fun t ↦ g (t + δ) := by
        ext t; simp only [g, δ]; ring_nf
      rw [heq, hcomp, zero_add]
    have hsplit1 :=
      intervalIntegral.integral_add_adjacent_intervals (hg_int δ h) (hg_int h (h + δ))
    have hsplit2 :=
      intervalIntegral.integral_add_adjacent_intervals (hg_int 0 δ) (hg_int δ h)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := h) (b := h + δ)
      (C := M) (f := g) fun s _ ↦ by simpa [Real.norm_eq_abs, g] using hf_bdd (u + s)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      (C := M) (f := g) fun s _ ↦ by simpa [Real.norm_eq_abs, g] using hf_bdd (u + s)
    simp only [Real.norm_eq_abs, add_sub_cancel_left, sub_zero, abs_of_nonneg hδ0] at h1 h2
    have hdiff_int : (∫ t in (0 : ℝ)..h, f (v + t)) - (∫ t in (0 : ℝ)..h, f (u + t)) =
        (∫ s in h..(h + δ), g s) - ∫ s in (0 : ℝ)..δ, g s := by
      rw [hv_eq, ← hsplit1, ← hsplit2]; ring
    rw [steklovAvg, steklovAvg, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hh), hdiff_int]
    calc h⁻¹ * |(∫ s in h..(h + δ), g s) - ∫ s in (0 : ℝ)..δ, g s| ≤
          h⁻¹ * (|∫ s in h..(h + δ), g s| + |∫ s in (0 : ℝ)..δ, g s|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hh.le)
      _ ≤ h⁻¹ * (M * δ + M * δ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.mpr hh.le)
      _ = (2 * M / h) * (v - u) := by simp only [δ]; ring

private lemma abs_steklovAvg_sub_le {f : ℝ → ℝ} (hf_mono : Monotone f) {M : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ M) {h : ℝ} (hh : 0 < h) (u v : ℝ) :
    |steklovAvg f h u - steklovAvg f h v| ≤ (2 * M / h) * |u - v| := by
  rcases le_total u v with hle | hle
  · rw [abs_sub_comm (steklovAvg f h u), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_steklovAvg_sub_le_of_le hf_mono hf_bdd hh hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_steklovAvg_sub_le_of_le hf_mono hf_bdd hh hle

private lemma integral_Ioo_sq_steklovAvg_sub_le {f : ℝ → ℝ} (hf_mono : Monotone f) {M : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ M) {h : ℝ} (hh : 0 < h) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (steklovAvg f h u - f u) ^ 2 ≤ 4 * M ^ 2 * h := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0)
  have hpoint (u : ℝ) : f u ≤ steklovAvg f h u ∧ steklovAvg f h u ≤ f (u + h) := by
    rw [steklovAvg]
    have hg : IntervalIntegrable (fun t ↦ f (u + t)) volume 0 h :=
      (hf_mono.comp (monotone_id.const_add u)).intervalIntegrable
    have hl := intervalIntegral.integral_mono_on hh.le
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := h) (c := f u)) hg
      fun t ht ↦ hf_mono (by linarith [ht.1])
    have hr := intervalIntegral.integral_mono_on hh.le hg
      (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := h) (c := f (u + h)))
      fun t ht ↦ hf_mono (by linarith [ht.2])
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl hr
    exact ⟨by calc f u = h⁻¹ * (h * f u) := by field_simp
        _ ≤ h⁻¹ * ∫ t in (0 : ℝ)..h, f (u + t) :=
          mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hh.le),
      by calc h⁻¹ * ∫ t in (0 : ℝ)..h, f (u + t) ≤ h⁻¹ * (h * f (u + h)) :=
          mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hh.le)
        _ = f (u + h) := by field_simp⟩
  have hdom (u : ℝ) : (steklovAvg f h u - f u) ^ 2 ≤ 2 * M * (f (u + h) - f u) := by
    have h0 : 0 ≤ steklovAvg f h u - f u := sub_nonneg.mpr (hpoint u).1
    have h1 : steklovAvg f h u - f u ≤ f (u + h) - f u := sub_le_sub_right (hpoint u).2 _
    have h2 : f (u + h) - f u ≤ 2 * M := by
      linarith [(abs_le.mp (hf_bdd (u + h))).2, (abs_le.mp (hf_bdd u)).1]
    nlinarith [sq_nonneg (steklovAvg f h u - f u)]
  have hs_meas : Measurable (steklovAvg f h) := (monotone_steklovAvg hf_mono hh).measurable
  have hf_meas : Measurable f := hf_mono.measurable
  have hl_int : IntegrableOn (fun u ↦ (steklovAvg f h u - f u) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (MemLp.of_bound (hs_meas.sub hf_meas).aestronglyMeasurable (2 * M) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans
        (by linarith [abs_steklovAvg_le hf_bdd hh u, hf_bdd u]))).integrable_sq
  have hr_int : IntegrableOn (fun u ↦ 2 * M * (f (u + h) - f u)) (Set.Ioo (0 : ℝ) 1) := by
    have hm : Measurable (fun u ↦ 2 * M * (f (u + h) - f u)) :=
      measurable_const.mul ((hf_meas.comp (measurable_id.add_const h)).sub hf_meas)
    refine (MemLp.of_bound hm.aestronglyMeasurable (4 * M ^ 2) (.of_forall fun u ↦ ?_)).integrable
      one_le_two
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hf_bdd _) (hf_bdd _))) (by positivity)).trans_eq (by ring)
  have hmono_int := setIntegral_mono_on hl_int hr_int measurableSet_Ioo fun u _ ↦ hdom u
  have heq_Ioo :
      ∫ u in Set.Ioo (0 : ℝ) 1, 2 * M * (f (u + h) - f u) =
        2 * M * ∫ u in (0 : ℝ)..1, (f (u + h) - f u) := by
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
  have hint_shift : ∫ u in (0 : ℝ)..1, (f (u + h) - f u) ≤ 2 * M * h := by
    have hf_shift : IntervalIntegrable (fun u ↦ f (u + h)) volume 0 1 :=
      (hf_mono.comp (monotone_id.add_const h)).intervalIntegrable
    rw [intervalIntegral.integral_sub hf_shift hf_mono.intervalIntegrable,
      intervalIntegral.integral_comp_add_right f h (a := (0 : ℝ)) (b := 1), zero_add]
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_mono.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := 1))
      (hf_mono.intervalIntegrable (μ := volume) (a := (1 : ℝ)) (b := 1 + h))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_mono.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := h))
      (hf_mono.intervalIntegrable (μ := volume) (a := h) (b := 1 + h))
    have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 1 + h)
      (C := M) (f := f) fun u _ ↦ by simpa [Real.norm_eq_abs] using hf_bdd u
    have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
      (C := M) (f := f) fun u _ ↦ by simpa [Real.norm_eq_abs] using hf_bdd u
    simp only [Real.norm_eq_abs, add_sub_cancel_left, sub_zero, abs_of_pos hh] at hb1 hb2
    linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).1]
  calc ∫ u in Set.Ioo (0 : ℝ) 1, (steklovAvg f h u - f u) ^ 2 ≤
        2 * M * ∫ u in (0 : ℝ)..1, (f (u + h) - f u) := hmono_int.trans_eq heq_Ioo
    _ ≤ 2 * M * (2 * M * h) := mul_le_mul_of_nonneg_left hint_shift (by positivity)
    _ = 4 * M ^ 2 * h := by ring

/-- **Monotone bounded Lipschitz `L²` approximation on `(0, 1)`**: any function `q : ℝ → ℝ`
monotone and square-integrable on `(0, 1)` can be approximated within any `ε > 0` in `L²(0, 1)`
by a globally monotone, globally bounded, globally Lipschitz function `f : ℝ → ℝ`. -/
theorem exists_monotone_bounded_lipschitz_l2_approx {q : ℝ → ℝ}
    (hq_mono : MonotoneOn q (Set.Ioo (0 : ℝ) 1))
    (hq_Lp : MemLp q 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℝ → ℝ) (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧ Monotone f ∧ (∀ u, |f u| ≤ M) ∧
      (∀ u v, |f u - f v| ≤ L * |u - v|) ∧
      ∫ u in Set.Ioo (0 : ℝ) 1, (q u - f u) ^ 2 < ε := by
  have hlim :
      Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, (q u - clampBound n (q u)) ^ 2)
        atTop (𝓝 (∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) u ↦ (q u - clampBound n (q u)) ^ 2)
      (f := fun _ ↦ (0 : ℝ)) (fun u ↦ (q u) ^ 2) (fun n ↦ ?_) hq_Lp.integrable_sq
      (fun n ↦ .of_forall fun u ↦ ?_) (.of_forall fun u ↦ ?_)
    · exact (hq_Lp.aestronglyMeasurable.sub
        ((continuous_clampBound n).comp_aestronglyMeasurable hq_Lp.aestronglyMeasurable)).pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by
        simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
          abs_sub_clampBound_le (Nat.cast_nonneg (α := ℝ) n) (q u))
    · simpa using (tendsto_const_nhds (x := q u).sub (tendsto_clampBound_nat (q u))).pow 2
  have htend :
      Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, (q u - clampBound n (q u)) ^ 2)
        atTop (𝓝 0) := by simpa using hlim
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (ε / 4) (by linarith)
  let N : ℕ := max N₀ 1
  let M : ℝ := (N : ℝ)
  have hM : 0 < M := by positivity
  have herr1 : ∫ u in Set.Ioo (0 : ℝ) 1, (q u - clampBound M (q u)) ^ 2 < ε / 4 := by
    have hd := hN₀ N (le_max_left _ _)
    have hnn : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (q u - clampBound M (q u)) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn, M] using hd
  let h : ℝ := ε / (32 * M ^ 2)
  have hh : 0 < h := by positivity
  let g : ℝ → ℝ := clampExt q M
  let f : ℝ → ℝ := steklovAvg g h
  let L : ℝ := 2 * M / h
  refine ⟨f, M, L, hM.le, by positivity, monotone_steklovAvg (monotone_clampExt hq_mono hM.le) hh,
    abs_steklovAvg_le (abs_clampExt_le hM.le) hh,
    abs_steklovAvg_sub_le (monotone_clampExt hq_mono hM.le) (abs_clampExt_le hM.le) hh, ?_⟩
  have herr2 : ∫ u in Set.Ioo (0 : ℝ) 1, (f u - g u) ^ 2 ≤ ε / 8 := by
    have hste := integral_Ioo_sq_steklovAvg_sub_le (monotone_clampExt hq_mono hM.le)
      (abs_clampExt_le hM.le) hh
    have hcalc : 4 * M ^ 2 * h = ε / 8 := by simp only [h]; field_simp; ring
    linarith
  have hq_clamp_int :
      IntegrableOn (fun u ↦ (q u - clampBound M (q u)) ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    have hm := (hq_Lp.aestronglyMeasurable.sub
      ((continuous_clampBound M).comp_aestronglyMeasurable hq_Lp.aestronglyMeasurable)).pow 2
    exact hq_Lp.integrable_sq.mono' hm (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (abs_sub_clampBound_le hM.le (q u)))
  have hf_meas : Measurable f :=
    (monotone_steklovAvg (monotone_clampExt hq_mono hM.le) hh).measurable
  have hg_meas : Measurable g := (monotone_clampExt hq_mono hM.le).measurable
  have hfg_int : IntegrableOn (fun u ↦ (f u - g u) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (MemLp.of_bound ((hf_meas.sub hg_meas).aestronglyMeasurable) (2 * M) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f, g]
      exact (abs_sub _ _).trans (by
        linarith [abs_steklovAvg_le (abs_clampExt_le (q := q) hM.le) hh u,
          abs_clampExt_le (q := q) hM.le u]))).integrable_sq
  have hqf_int : IntegrableOn (fun u ↦ (q u - f u) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    (hq_Lp.sub (MemLp.of_bound hf_meas.aestronglyMeasurable M (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]; exact abs_steklovAvg_le (abs_clampExt_le hM.le) hh u))).integrable_sq
  have hqg_int : IntegrableOn (fun u ↦ (q u - g u) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    hq_clamp_int.congr_fun (fun u hu ↦ by dsimp only [g]; rw [clampExt_eq_of_mem_Ioo hu])
      measurableSet_Ioo
  have hcongr :
      ∫ u in Set.Ioo (0 : ℝ) 1, (q u - g u) ^ 2 =
        ∫ u in Set.Ioo (0 : ℝ) 1, (q u - clampBound M (q u)) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      dsimp only [g]; rw [clampExt_eq_of_mem_Ioo hu]
  have hbound_int :
      ∫ u in Set.Ioo (0 : ℝ) 1, (q u - f u) ^ 2 ≤
        ∫ u in Set.Ioo (0 : ℝ) 1, 2 * (q u - g u) ^ 2 + 2 * (f u - g u) ^ 2 :=
    setIntegral_mono_on hqf_int ((hqg_int.const_mul 2).add (hfg_int.const_mul 2))
      measurableSet_Ioo fun u _ ↦ by nlinarith [sq_nonneg ((q u - g u) + (f u - g u))]
  rw [integral_add (hqg_int.const_mul 2) (hfg_int.const_mul 2), integral_const_mul,
    integral_const_mul] at hbound_int
  linarith

private lemma continuous_of_lipschitz_bound {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |f y - f x| ≤ L * |y - x| := hf y x
    _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := by field_simp

/-- **Uniform-quantile order-statistic concentration**: for any `L`-Lipschitz function `f : ℝ → ℝ`
and `k : Fin n`, the mean squared deviation of `f (U_{(k)})` from `f ((k + 1) / (n + 1))` for
an i.i.d. `Uniform(0, 1)` sample is at most `L² / (4 * (n + 2))`. -/
theorem integral_sq_comp_orderStatistic_sub_uniformMeasure {n : ℕ} (k : Fin n)
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    ∫ u, (f (TauCeti.orderStatistic k u) - f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
      L ^ 2 / (4 * ((n : ℝ) + 2)) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let α : ℝ := (k : ℝ) + 1
  let β : ℝ := (n : ℝ) - k
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by
    have hkR : (k : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
    dsimp [β]; linarith
  have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hf_cont : Continuous f := continuous_of_lipschitz_bound hL hf
  let c : ℝ := ((k : ℝ) + 1) / ((n : ℝ) + 1)
  have hc : α / (α + β) = c := by dsimp [α, β, c]; ring_nf
  have heq_map :
      ∫ u, (f (TauCeti.orderStatistic k u) - f c) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ U) =
        ∫ x, (f x - f c) ^ 2 ∂betaMeasure α β := by
    calc ∫ u, (fun x ↦ (f x - f c) ^ 2) (TauCeti.orderStatistic k u)
          ∂(Measure.pi fun _ : Fin n ↦ U) =
          ∫ x, (f x - f c) ^ 2 ∂((Measure.pi fun _ : Fin n ↦ U).map (TauCeti.orderStatistic k)) :=
        (integral_map (TauCeti.measurable_orderStatistic k).aemeasurable
          ((hf_cont.sub continuous_const).pow 2).aestronglyMeasurable).symm
      _ = ∫ x, (f x - f c) ^ 2 ∂betaMeasure α β := by
        rw [TauCeti.Probability.map_orderStatistic_pi_uniformMeasure k]
  rw [heq_map]
  have hmem_id : MemLp id 2 (betaMeasure α β) :=
    memLp_of_bounded (ae_mem_Icc_betaMeasure α β) aestronglyMeasurable_id 2
  have hrhs_int : Integrable (fun x : ℝ ↦ L ^ 2 * (x - c) ^ 2) (betaMeasure α β) :=
    ((hmem_id.sub (memLp_const c)).integrable_sq).const_mul (L ^ 2)
  have hpt (x : ℝ) : (f x - f c) ^ 2 ≤ L ^ 2 * (x - c) ^ 2 := by
    calc (f x - f c) ^ 2 = |f x - f c| ^ 2 := (sq_abs _).symm
      _ ≤ (L * |x - c|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf x c) 2
      _ = L ^ 2 * (x - c) ^ 2 := by rw [mul_pow, sq_abs]
  have hlhs_int : Integrable (fun x : ℝ ↦ (f x - f c) ^ 2) (betaMeasure α β) :=
    hrhs_int.mono' ((hf_cont.sub continuous_const).pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  have hmean : ∫ x, id x ∂betaMeasure α β = c := by
    simpa [id_eq] using (integral_id_betaMeasure hα hβ).trans hc
  have hvar : ∫ x, L ^ 2 * (x - c) ^ 2 ∂betaMeasure α β = L ^ 2 * Var[id; betaMeasure α β] := by
    rw [integral_const_mul, variance_eq_integral measurable_id.aemeasurable, hmean]; rfl
  have hbeta_var : Var[id; betaMeasure α β] ≤ 1 / (4 * ((n : ℝ) + 2)) := by
    rw [variance_id_betaMeasure hα hβ]
    have hsum : α + β = (n : ℝ) + 1 := by dsimp [α, β]; ring
    rw [hsum]
    have ham : 4 * (α * β) ≤ ((n : ℝ) + 1) ^ 2 := by
      have : 4 * (α * β) ≤ (α + β) ^ 2 := by nlinarith [sq_nonneg (α - β)]
      rwa [hsum] at this
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
      div_le_div_iff₀ (by positivity : 0 < ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) (by positivity)]
    nlinarith
  calc ∫ x, (f x - f c) ^ 2 ∂betaMeasure α β ≤ L ^ 2 * Var[id; betaMeasure α β] :=
        (integral_mono hlhs_int hrhs_int hpt).trans_eq hvar
    _ ≤ L ^ 2 * (1 / (4 * ((n : ℝ) + 2))) := mul_le_mul_of_nonneg_left hbeta_var (sq_nonneg L)
    _ = L ^ 2 / (4 * ((n : ℝ) + 2)) := by ring

end ProbabilityTheory
