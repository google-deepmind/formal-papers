/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.EuclideanDyadicRate.Defs
public import PaperLib.MeasureTheory.OptimalTransport.MomentCompactness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Euclidean Dyadic Empirical $W_1$ Upper Bounds ($q > 2$)

This module establishes (under standard Lean axioms) sharpened binomial $L^1$ deviation bounds,
discrete Cauchy--Schwarz estimates across dyadic sub-cubes, and the quantitative Fournier--Guillin
expected and Markov tail $1$-Wasserstein upper bounds for empirical measures on
`EuclideanSpace ℝ (Fin d)` under finite moment order `q > 2` (including the specialization
`q = d / 2 + 2`).

## Main results (in `MeasureTheory`)

- `integral_abs_empiricalFreq_sub_measureReal_le_sqrt`,
  `integral_abs_empiricalMeasureOfFintype_real_sub_le_sqrt`: sharpened
  $\sqrt{\mu(S) / n}$ empirical frequency $L^1$ deviation bounds under `Measure.pi`.
- `integral_sum_abs_empiricalMeasureOfFintype_dyadicSubCube_le`: discrete
  Cauchy--Schwarz bound summing empirical deviations across the $2^{dl}$ dyadic sub-cubes
  partitioning `dyadicBoxShell d m`.
- `integral_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_le`,
  `measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_gt_le`:
  Fournier--Guillin expected and Markov tail empirical $W_1$ convergence rates on
  `EuclideanSpace ℝ (Fin d)` for `q > 2`.
- `integral_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_half_add_two_le`,
  `measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_half_add_two_gt_le`:
  specializations of the expected and tail bounds to `q = d / 2 + 2`.

## References

- N. Fournier and A. Guillin, *On the rate of convergence in Wasserstein distance of the empirical
  measure*, Probab. Theory Relat. Fields (2014), doi:10.1007/s00440-014-0583-7.
- J. Weed and F. Bach, *Sharp asymptotic and finite-sample rates of convergence of empirical
  measures in Wasserstein distance*, Bernoulli **25** (2019), doi:10.3150/18-bej1065.
* Benjamin Bobbia, Matthias Picard, *Active Learning for Regression based on Wasserstein
  distance and GroupSort Neural Networks*, arXiv:2403.15108 (2024) (source licensed under CC0
  1.0).
-/

public section
noncomputable section

open Set

namespace MeasureTheory

/-! ### 1. Sharpened binomial $L^1$ bound, discrete Cauchy--Schwarz, and Fournier--Guillin rates -/

section EuclideanDyadicRateBounds

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three

private lemma abs_integral_le_sqrt_integral_sq' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable (fun ω ↦ g ω ^ 2) P)
    (hg1 : Integrable g P) : ∫ ω, |g ω| ∂P ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hcs := integral_mul_sq_le_of_integrable P (u := fun _ ↦ (1 : ℝ)) (v := fun ω ↦ |g ω|)
    (integrable_const ((1 : ℝ) ^ 2)) (by simpa only [sq_abs] using hg)
    (by simpa only [one_mul] using hg1.abs)
  simp only [one_mul, one_pow, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, mul_one, sq_abs] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- **Sharpened binomial $L^1$ bound under product measure:** for any probability measure `μ`,
nonempty finite index type `ι`, and measurable set `S`, the expected `L^1` deviation of the
empirical frequency from `μ.real S` is at most `√(μ.real S) / √(Fintype.card ι)`. -/
theorem integral_abs_empiricalFreq_sub_measureReal_le_sqrt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set X} (hS : MeasurableSet S) :
    ∫ x : ι → X, |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator 1 (x j)) - μ.real S|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤ Real.sqrt (μ.real S) / Real.sqrt (Fintype.card ι) := by
  -- Step 1: Center the indicator of `S` and verify boundedness, zero mean, and variance `≤ p`.
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  let p : ℝ := μ.real S
  let f : X → ℝ := fun y ↦ S.indicator 1 y - p
  have hf_meas : Measurable f := (measurable_const.indicator hS).sub measurable_const
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := (measureReal_mono (subset_univ S) (measure_ne_top μ _)).trans_eq probReal_univ
  have hf_bound : ∀ y, |f y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ S
    · simp only [f, indicator_of_mem hy, Pi.one_apply, abs_le]
      constructor <;> linarith
    · simpa only [f, indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hp0] using hp1
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bound y)
  have hf_sq_int : Integrable (fun y ↦ f y ^ 2) μ := (integrable_const (1 : ℝ)).mono'
    (hf_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf_bound y) 2)
  have hind_int : Integrable (S.indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff hS).2 (integrableOn_const (hs := measure_ne_top μ S))
  have hf_mean : ∫ y, f y ∂μ = 0 := by
    rw [integral_sub hind_int (integrable_const p), integral_indicator_one hS, integral_const]
    simp [Measure.real_def, p]
  have hf_var_le : ∫ y, f y ^ 2 ∂μ ≤ p := by
    have hpt : ∀ y, f y ^ 2 = (1 - 2 * p) * S.indicator 1 y + p ^ 2 := fun y ↦ by
      by_cases hy : y ∈ S <;> [simp [f, hy]; simp [f, hy]]
      ring
    simp_rw [hpt]
    rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one hS, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    rw [show (μ S).toReal = p from rfl]
    nlinarith [sq_nonneg p]
  -- Step 2: Rewrite the deviation as the sample average `g` and bound its second moment under `P`.
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let g : (ι → X) → ℝ := fun x ↦ n⁻¹ * ∑ j : ι, f (x j)
  have hg_eq : ∀ x : ι → X, ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator 1 (x j)) - μ.real S =
      g x := fun x ↦ by
    simp only [g, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, n]
    rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  simp_rw [hg_eq]
  have hprod_int : ∀ j k : ι, Integrable (fun x : ι → X ↦ f (x j) * f (x k)) P := fun j k ↦
    (integrable_const (1 : ℝ)).mono' (((hf_meas.comp (measurable_pi_apply j)).mul
      (hf_meas.comp (measurable_pi_apply k))).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [mul_one] using
          mul_le_mul (hf_bound (x j)) (hf_bound (x k)) (abs_nonneg _) zero_le_one)
  have hg_sq_eq : ∀ x : ι → X, g x ^ 2 = n⁻¹ ^ 2 * (∑ j : ι, f (x j)) ^ 2 := fun x ↦ by
    dsimp only [g]
    rw [mul_pow]
  have hg_sq_int : Integrable (fun x : ι → X ↦ g x ^ 2) P := by
    have hpt : ∀ x : ι → X, (∑ j : ι, f (x j)) ^ 2 = ∑ j : ι, ∑ k : ι, f (x j) * f (x k) :=
      fun x ↦ by
        rw [sq, Finset.sum_mul]
        simp only [Finset.mul_sum]
    simp_rw [hg_sq_eq, hpt]
    exact (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      hprod_int j k).const_mul _
  have hg_var : ∫ x : ι → X, g x ^ 2 ∂P ≤ n⁻¹ * p := by
    simp_rw [hg_sq_eq]
    rw [integral_const_mul, integral_pi_sum_sq_eq μ hf_sq_int hf_mean hprod_int, ← mul_assoc,
      show n⁻¹ ^ 2 * n = n⁻¹ by rw [sq, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]]
    exact mul_le_mul_of_nonneg_left hf_var_le (inv_nonneg.2 hn_pos.le)
  -- Step 3: Apply Cauchy--Schwarz (`L¹ ≤ L²`) and simplify `√(n⁻¹ * p) = √p / √n`.
  refine (abs_integral_le_sqrt_integral_sq' P hg_sq_int ((integrable_finsetSum _ fun j _ ↦
    integrable_comp_eval hf_int).const_mul _)).trans ((Real.sqrt_le_sqrt hg_var).trans_eq ?_)
  rw [Real.sqrt_mul (inv_nonneg.2 hn_pos.le), Real.sqrt_inv, inv_mul_eq_div]

private lemma empiricalMeasureOfFintype_real_eq_freq {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X} (hS : MeasurableSet S) (x : ι → X) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator (1 : X → ℝ) (x j) := by
  rw [Measure.real_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hS, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ ↦ by by_cases hx : x j ∈ S <;> simp [hx])]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x j ∈ S <;> simp [hx]

/-- Sharpened empirical measure $L^1$ deviation bound for any measurable set `S`, bounding the
expected deviation `|(empiricalMeasureOfFintype x).real S - μ.real S|` by
`√(μ.real S) / √(Fintype.card ι)`. -/
theorem integral_abs_empiricalMeasureOfFintype_real_sub_le_sqrt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set X} (hS : MeasurableSet S) :
    ∫ x : ι → X, |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S - μ.real S|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤ Real.sqrt (μ.real S) / Real.sqrt (Fintype.card ι) := by
  simp_rw [empiricalMeasureOfFintype_real_eq_freq hS]
  exact integral_abs_empiricalFreq_sub_measureReal_le_sqrt μ hS

private lemma integrable_abs_empirical_real_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set X} (hS : MeasurableSet S) :
    Integrable (fun x : ι → X ↦
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S - μ.real S|)
      (Measure.pi fun _ : ι ↦ μ) := by
  simp_rw [empiricalMeasureOfFintype_real_eq_freq hS]
  have hm : Measurable fun x : ι → X ↦
      |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator 1 (x j)) - μ.real S| :=
    continuous_abs.measurable.comp (((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply j)).const_mul _).sub
      measurable_const)
  refine (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, ← empiricalMeasureOfFintype_real_eq_freq hS, abs_le]
  have hle : ∀ (ν : Measure X) [IsProbabilityMeasure ν], ν.real S ≤ 1 := fun ν _ ↦
    (measureReal_mono (subset_univ S) (measure_ne_top ν _)).trans_eq probReal_univ
  have h1 : 0 ≤ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X).real S :=
    measureReal_nonneg
  have h2 : 0 ≤ μ.real S := measureReal_nonneg
  constructor <;>
    linarith [hle (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X), hle μ]

/-- **Binomial Cauchy--Schwarz bound across dyadic sub-cubes:** summing expected empirical
deviations over the `2 ^ (d * l)` sub-cubes `dyadicSubCube d m l i` partitioning
`dyadicBoxShell d m` yields the bound `2 ^ (d * l / 2) * √(μ.real (dyadicBoxShell d m)) / √n`. -/
theorem integral_sum_abs_empiricalMeasureOfFintype_dyadicSubCube_le (d m l n : ℕ) [NeZero n]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d), ∑ i : Fin d → Fin (2 ^ l),
        |(TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d))).real (dyadicSubCube d m l i) -
          μ.real (dyadicSubCube d m l i)| ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      (2 : ℝ) ^ ((d : ℝ) * (l : ℝ) / 2) * Real.sqrt (μ.real (dyadicBoxShell d m)) /
        Real.sqrt n := by
  rw [integral_finsetSum _ fun i _ ↦
    integrable_abs_empirical_real_sub μ (measurableSet_dyadicSubCube d m l i)]
  have h1 : ∑ i : Fin d → Fin (2 ^ l), ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        |(TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d))).real (dyadicSubCube d m l i) -
          μ.real (dyadicSubCube d m l i)| ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      ∑ i : Fin d → Fin (2 ^ l), Real.sqrt (μ.real (dyadicSubCube d m l i)) / Real.sqrt n :=
    Finset.sum_le_sum fun i _ ↦ by
      have h := integral_abs_empiricalMeasureOfFintype_real_sub_le_sqrt (ι := Fin n) μ
        (measurableSet_dyadicSubCube d m l i)
      simpa only [Fintype.card_fin] using h
  refine h1.trans ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin d → Fin (2 ^ l)))
    (fun _ ↦ zero_le_one) (fun i ↦ measureReal_nonneg (μ := μ) (s := dyadicSubCube d m l i))
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsum_eq : ∑ i : Fin d → Fin (2 ^ l), μ.real (dyadicSubCube d m l i) =
      μ.real (dyadicBoxShell d m) := by
    rw [← iUnion_dyadicSubCube d m l]
    exact (measureReal_iUnion_fintype (pairwise_disjoint_dyadicSubCube d m l)
      (fun i ↦ measurableSet_dyadicSubCube d m l i)).symm
  rw [hsum_eq] at hcs
  refine hcs.trans_eq ?_
  congr 1
  rw [Real.sqrt_eq_rpow]
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_natCast ((2 : ℝ) ^ (l : ℝ)) d,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  ring_nf

private lemma moment_shell_tail_le {d m : ℕ} {q : ℝ} (hq : 0 < q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) :
    μ.real (dyadicBoxShell d (m + 1)) ≤
      (2 : ℝ) ^ q * moment q μ * (2 : ℝ) ^ (-q * ((m + 1 : ℕ) : ℝ)) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) μ :=
    integrable_norm_rpow_of_hasFiniteMoment hμ hq.le (ENNReal.toReal_ofReal hq.le).ge
  have hsub : dyadicBoxShell d (m + 1) ⊆ {x : EuclideanSpace ℝ (Fin d) |
      (2 : ℝ) ^ (q * (m : ℝ)) ≤ ‖x‖ ^ q} := fun x hx ↦ by
    rw [mem_ofPred_eq, show (2 : ℝ) ^ (q * (m : ℝ)) = ((2 : ℝ) ^ m) ^ q by
      rw [mul_comm, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]]
    exact Real.rpow_le_rpow (by positivity) (pow_lt_norm_of_mem_dyadicBoxShell_succ hx).le hq.le
  have hmarkov : (2 : ℝ) ^ (q * (m : ℝ)) * μ.real (dyadicBoxShell d (m + 1)) ≤ moment q μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
      (Real.rpow_nonneg (by norm_num) _)).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hint
        ((2 : ℝ) ^ (q * (m : ℝ)))).trans_eq (moment_def q μ).symm)
  have hdiv : μ.real (dyadicBoxShell d (m + 1)) ≤ moment q μ * (2 : ℝ) ^ (-(q * (m : ℝ))) := by
    have hle := (le_div_iff₀' (Real.rpow_pos_of_pos (by norm_num) _)).2 hmarkov
    rwa [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)] at hle
  refine hdiv.trans_eq ?_
  rw [show (2 : ℝ) ^ (-(q * (m : ℝ))) = (2 : ℝ) ^ q * (2 : ℝ) ^ (-q * ((m + 1 : ℕ) : ℝ)) by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring]
  ring

private lemma shell_sqrt_bound {d m : ℕ} {q : ℝ} (hq : 2 < q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) :
    (2 : ℝ) ^ (m + 1) * Real.sqrt (μ.real (dyadicBoxShell d m)) ≤
      2 * (2 : ℝ) ^ (q / 2) * (1 + Real.sqrt (moment q μ)) * ((2 : ℝ) ^ (1 - q / 2)) ^ m := by
  have hmom_nn : 0 ≤ moment q μ := moment_nonneg q μ
  have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ (q / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  cases m with
  | zero =>
      have hμ_le1 : μ.real (dyadicBoxShell d 0) ≤ 1 :=
        (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
      have h1 : 1 ≤ 1 + Real.sqrt (moment q μ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      simp only [zero_add, pow_one, pow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hμ_le1) (by norm_num)).trans
        (by nlinarith [h2q, h1])
  | succ k =>
      have hsqrt : Real.sqrt (μ.real (dyadicBoxShell d (k + 1))) ≤
          (2 : ℝ) ^ (q / 2) * Real.sqrt (moment q μ) *
            (2 : ℝ) ^ (-(q / 2) * ((k + 1 : ℕ) : ℝ)) := by
        refine (Real.sqrt_le_sqrt
          (moment_shell_tail_le (d := d) (m := k) (by linarith) hμ)).trans_eq ?_
        rw [Real.sqrt_mul (mul_nonneg (by positivity) hmom_nn), Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow ((2 : ℝ) ^ q), ← Real.rpow_mul (by norm_num),
          Real.sqrt_eq_rpow ((2 : ℝ) ^ (-q * ((k + 1 : ℕ) : ℝ))), ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) ^ (q * (1 / 2 : ℝ)) = (2 : ℝ) ^ (q / 2) by congr 1; ring,
          show (2 : ℝ) ^ (-q * ↑(k + 1) * (1 / 2 : ℝ)) = (2 : ℝ) ^ (-(q / 2) * ↑(k + 1)) by
            congr 1; ring]
      have hpow : (2 : ℝ) ^ (k + 1 + 1) * (2 : ℝ) ^ (-(q / 2) * ((k + 1 : ℕ) : ℝ)) =
          2 * ((2 : ℝ) ^ (1 - q / 2)) ^ (k + 1) := by
        rw [pow_succ', ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 - q / 2)) (k + 1),
          ← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2
        ring
      have hmul : (2 : ℝ) ^ (k + 1 + 1) * Real.sqrt (μ.real (dyadicBoxShell d (k + 1))) ≤
          2 * (2 : ℝ) ^ (q / 2) * Real.sqrt (moment q μ) * ((2 : ℝ) ^ (1 - q / 2)) ^ (k + 1) :=
        (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by
          rw [show (2 : ℝ) ^ (k + 1 + 1) * ((2 : ℝ) ^ (q / 2) * Real.sqrt (moment q μ) *
            (2 : ℝ) ^ (-(q / 2) * ((k + 1 : ℕ) : ℝ))) = (2 : ℝ) ^ (q / 2) *
            Real.sqrt (moment q μ) * ((2 : ℝ) ^ (k + 1 + 1) *
            (2 : ℝ) ^ (-(q / 2) * ((k + 1 : ℕ) : ℝ))) by ring, hpow]
          ring)
      have hsq_le : Real.sqrt (moment q μ) ≤ 1 + Real.sqrt (moment q μ) :=
        le_add_of_nonneg_left zero_le_one
      exact hmul.trans (by gcongr)

private def dyadicDepthChoice (d n : ℕ) : ℕ :=
  if d ≤ 2 then Nat.ceil (Real.logb 2 ((n : ℝ) + 1) / 2)
  else Nat.floor (Real.logb 2 (n : ℝ) / (d : ℝ))

private def euclidKRate : ℝ :=
  max (2 + 2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))
    (max (4 + 1 / Real.log 2) (4 + 4 * (1 + 1 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1))))

private lemma euclidKRate_pos : 0 < euclidKRate := by
  have h1 : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  exact lt_max_of_lt_left (by positivity)

private lemma two_rpow_neg_ceil_half {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 ((n : ℝ) + 1) / 2) : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Nat.le_ceil _))).trans ?_
  rw [show -(Real.logb 2 ((n : ℝ) + 1) / 2) = Real.logb 2 ((n : ℝ) + 1) * (-(1 / 2 : ℝ)) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by norm_num)

private lemma sum_Icc_pow_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, r ^ l ≤ 1 / (1 - r) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.mem_Icc.1 hl).2)) (fun _ _ _ ↦ pow_nonneg hr0 _)).trans ?_
  rw [geom_sum_eq hr1.ne (L + 1), show (r ^ (L + 1) - 1) / (r - 1) = (1 - r ^ (L + 1)) / (1 - r) by
    field_simp [sub_ne_zero.2 hr1.ne]; ring]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 _)) (sub_pos.2 hr1).le

private lemma sum_Icc_pow_le_of_one_lt {a : ℝ} (ha : 1 < a) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, a ^ l ≤ a ^ (L + 1) / (a - 1) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.mem_Icc.1 hl).2)) (fun _ _ _ ↦ pow_nonneg (by linarith) _)).trans ?_
  rw [geom_sum_eq ha.ne' (L + 1)]
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 ha).le

private lemma dyadicDepthChoice_rate_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    2 * (2 : ℝ) ^ (-(dyadicDepthChoice d n : ℝ)) + (2 / Real.sqrt n) *
      ∑ l ∈ Finset.Icc 1 (dyadicDepthChoice d n), (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (l : ℝ)) ≤
      euclidKRate * euclideanWassersteinRate d n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hinv_sqrt : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  -- Step 1: Regime `d = 1` (convergent geometric series with ratio `2 ^ (-1/2) < 1`).
  rcases eq_or_lt_of_le hd with rfl | hd2
  · let L := dyadicDepthChoice 1 n
    let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have h2L : (2 : ℝ) ^ (-(L : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (by simp [L, dyadicDepthChoice] : L = Nat.ceil (Real.logb 2 ((n : ℝ) + 1) / 2)) ▸
        two_rpow_neg_ceil_half hn
    have hsum : ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (((1 : ℝ) / 2 - 1) * (l : ℝ)) ≤ 1 / (1 - r) := by
      simp_rw [show ∀ l : ℕ, (2 : ℝ) ^ (((1 : ℝ) / 2 - 1) * (l : ℝ)) = r ^ l from fun l ↦ by
        dsimp only [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) l, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring]
      exact sum_Icc_pow_le_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) L
    have h2 : (2 / Real.sqrt n) * ∑ l ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ (((1 : ℝ) / 2 - 1) * (l : ℝ)) ≤ (2 / (1 - r)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [← hinv_sqrt]; ring)
    rw [euclideanWassersteinRate_one hn0]
    exact (by linarith : _ ≤ (2 + 2 / (1 - r)) * (n : ℝ) ^ (-(1 / 2 : ℝ))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- Step 2: Regime `d = 2` (constant summands yielding the `log (n + 2) / √n` rate).
  rcases eq_or_lt_of_le (show 2 ≤ d from hd2) with rfl | hd3
  · let L := dyadicDepthChoice 2 n
    have hL_def : L = Nat.ceil (Real.logb 2 ((n : ℝ) + 1) / 2) := by simp [L, dyadicDepthChoice]
    have h2L : (2 : ℝ) ^ (-(L : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := hL_def ▸ two_rpow_neg_ceil_half hn
    have hL_log : (L : ℝ) ≤ (1 / (2 * Real.log 2) + 1) * Real.log ((n : ℝ) + 2) := by
      have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) / 2 :=
        div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) (by norm_num)
      have hL_le : (L : ℝ) ≤ Real.logb 2 ((n : ℝ) + 1) / 2 + 1 := by
        rw [hL_def]
        rcases eq_or_lt_of_le hlog_nn with h0 | _
        · rw [← h0, Nat.ceil_zero]
          norm_num
        · exact (Nat.ceil_lt_add_one hlog_nn).le
      have h1 : 1 ≤ Real.log ((n : ℝ) + 2) :=
        one_lt_log_three.le.trans (Real.log_le_log (by positivity) (by linarith))
      have hm : Real.logb 2 ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith))
          (Real.log_pos (by norm_num)).le
      linarith [show (Real.log ((n : ℝ) + 2) / Real.log 2) / 2 + Real.log ((n : ℝ) + 2) =
        (1 / (2 * Real.log 2) + 1) * Real.log ((n : ℝ) + 2) by ring]
    have h2L_rate : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.log ((n : ℝ) + 2) / Real.sqrt n := by
      rw [← hinv_sqrt, ← euclideanWassersteinRate_two hn0]
      exact inv_sqrt_le_euclideanWassersteinRate (by omega) hn
    have hpart2 : (2 / Real.sqrt n) * (L : ℝ) ≤
        (1 / Real.log 2 + 2) * (Real.log ((n : ℝ) + 2) / Real.sqrt n) :=
      (mul_le_mul_of_nonneg_left hL_log (by positivity)).trans_eq (by field_simp)
    rw [show ∑ l ∈ Finset.Icc 1 (dyadicDepthChoice 2 n),
        (2 : ℝ) ^ (((↑(2 : ℕ) : ℝ) / 2 - 1) * (l : ℝ)) = L by simp [L, Finset.sum_const],
      euclideanWassersteinRate_two hn0]
    exact (by linarith : _ ≤ (4 + 1 / Real.log 2) * (Real.log ((n : ℝ) + 2) / Real.sqrt n)).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (div_nonneg
        (Real.log_nonneg (by linarith)) hsqrt_pos.le))
  -- Step 3: Regime `d ≥ 3` (diverging geometric series balanced at `L = ⌊log₂(n) / d⌋`).
  · let L := dyadicDepthChoice d n
    let a : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 - 1)
    have hL_def : L = Nat.floor (Real.logb 2 (n : ℝ) / (d : ℝ)) := by
      simp [L, dyadicDepthChoice, show ¬ d ≤ 2 by omega]
    have hd_pos : (0 : ℝ) < d := by positivity
    have hL_le : (L : ℝ) ≤ Real.logb 2 (n : ℝ) / (d : ℝ) := hL_def ▸
      Nat.floor_le (div_nonneg (Real.logb_nonneg (by norm_num) hn1) hd_pos.le)
    have h2L : (2 : ℝ) ^ (-(L : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
      have hgt : Real.logb 2 (n : ℝ) / (d : ℝ) - 1 < (L : ℝ) := by
        rw [hL_def]
        linarith [Nat.lt_floor_add_one (Real.logb 2 (n : ℝ) / (d : ℝ))]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith : -(L : ℝ) ≤ 1 - Real.logb 2 (n : ℝ) / (d : ℝ))).trans_eq ?_
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one,
        show -(Real.logb 2 (n : ℝ) / (d : ℝ)) = Real.logb 2 (n : ℝ) * (-(1 / (d : ℝ))) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    have ha_ge : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ a := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd3])
    have ha1 : 1 < a := lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) (by norm_num)) ha_ge
    have hsum : ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (l : ℝ)) ≤
        a ^ (L + 1) / (a - 1) := by
      simp_rw [show ∀ l : ℕ, (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (l : ℝ)) = a ^ l from fun l ↦ by
        dsimp only [a]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2 - 1)) l, ← Real.rpow_mul (by norm_num)]]
      exact sum_Icc_pow_le_of_one_lt ha1 L
    have haL_div : a ^ L / Real.sqrt n ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
      have hpow : a ^ L = (2 : ℝ) ^ ((d : ℝ) * (L : ℝ) / 2) * (2 : ℝ) ^ (-(L : ℝ)) := by
        dsimp only [a]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2 - 1)) L, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1
        ring
      have h2dL : (2 : ℝ) ^ ((d : ℝ) * (L : ℝ) / 2) ≤ Real.sqrt n := by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [(le_div_iff₀' hd_pos).1 hL_le] :
            (d : ℝ) * (L : ℝ) / 2 ≤ Real.logb 2 (n : ℝ) / 2)).trans_eq ?_
        rw [show Real.logb 2 (n : ℝ) / 2 = Real.logb 2 (n : ℝ) * (1 / 2 : ℝ) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
          ← Real.sqrt_eq_rpow]
      rw [hpow, mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_right ((div_le_one hsqrt_pos).2 h2dL) (by positivity)).trans_eq
        (one_mul _)
    have h2' : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) - 1 :=
      sub_pos.2 (Real.one_lt_rpow (by norm_num) (by norm_num))
    have ha_ratio : a / (a - 1) ≤ 1 + 1 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) := by
      rw [show a / (a - 1) = 1 + 1 / (a - 1) by rw [one_add_div (sub_pos.2 ha1).ne']; ring]
      linarith [one_div_le_one_div_of_le h2' (sub_le_sub_right ha_ge 1)]
    have hpart2 : (2 / Real.sqrt n) * ∑ l ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (l : ℝ)) ≤
        4 * (1 + 1 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)) * (n : ℝ) ^ (-(1 / (d : ℝ))) :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ((show (2 / Real.sqrt n) *
        (a ^ (L + 1) / (a - 1)) = 2 * (a / (a - 1)) * (a ^ L / Real.sqrt n) by
          rw [pow_succ]; ring).trans_le ((mul_le_mul (mul_le_mul_of_nonneg_left ha_ratio
            (by norm_num)) (haL_div.trans h2L) (by positivity) (by positivity)).trans_eq (by ring)))
    rw [euclideanWassersteinRate_of_three_le hd3 hn0]
    exact (by linarith [h2L, hpart2] : _ ≤ (4 + 4 * (1 + 1 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1))) *
      (n : ℝ) ^ (-(1 / (d : ℝ)))).trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))

private def shellErr (d L n : ℕ) [NeZero n] (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let emp : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.Probability.empiricalMeasureOfFintype x
  Real.sqrt d * (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (-(L : ℝ)) *
      (μ.real (dyadicBoxShell d m) + emp.real (dyadicBoxShell d m)) + ∑ l ∈ Finset.Icc 1 L,
        (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∑ i : Fin d → Fin (2 ^ l),
          |μ.real (dyadicSubCube d m l i) - emp.real (dyadicSubCube d m l i)|)

private lemma shellErr_nonneg (d L n : ℕ) [NeZero n] (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ shellErr d L n μ m x :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (add_nonneg
    (mul_nonneg (by positivity) (add_nonneg measureReal_nonneg measureReal_nonneg))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))

private lemma shellErr_measurable (d L n : ℕ) [NeZero n]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Measurable (shellErr d L n μ m) := by
  have hm : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet S → Measurable (fun x :
      Fin n → EuclideanSpace ℝ (Fin d) ↦ (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin d))).real S) := fun {S} hS ↦ by
    simp_rw [empiricalMeasureOfFintype_real_eq_freq hS]
    exact (Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply j)).const_mul _
  exact Measurable.const_mul (Measurable.add (Measurable.const_mul (Measurable.add measurable_const
    (hm (measurableSet_dyadicBoxShell d m))) _) (Finset.measurable_sum _ fun l _ ↦
      Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp
        (measurable_const.sub (hm (measurableSet_dyadicSubCube d m l i)))) _)) _

private lemma shellErr_integrable (d L n : ℕ) [NeZero n]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (m : ℕ) :
    Integrable (shellErr d L n μ m) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine (integrable_const (Real.sqrt d * (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (-(L : ℝ)) * 2 +
    ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (-((l : ℝ) - 1)) * 2))).mono'
    (shellErr_measurable d L n μ m).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (shellErr_nonneg d L n μ m x)]
  let emp : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.Probability.empiricalMeasureOfFintype x
  have hBm_le : μ.real (dyadicBoxShell d m) + emp.real (dyadicBoxShell d m) ≤ 2 := by
    have hle1 : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        ρ.real (dyadicBoxShell d m) ≤ 1 := fun ρ _ ↦
      (measureReal_mono (subset_univ _) (measure_ne_top ρ _)).trans_eq probReal_univ
    linarith [hle1 μ, hle1 emp]
  have hQ_le : ∀ l, ∑ i : Fin d → Fin (2 ^ l),
      |μ.real (dyadicSubCube d m l i) - emp.real (dyadicSubCube d m l i)| ≤ 2 := fun l ↦
    (Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])).trans ((by
        rw [Finset.sum_add_distrib, ← iUnion_dyadicSubCube d m l, measureReal_iUnion_fintype
          (pairwise_disjoint_dyadicSubCube d m l) (fun i ↦ measurableSet_dyadicSubCube d m l i),
          measureReal_iUnion_fintype (pairwise_disjoint_dyadicSubCube d m l)
            (fun i ↦ measurableSet_dyadicSubCube d m l i)] : ∑ i : Fin d → Fin (2 ^ l),
          (μ.real (dyadicSubCube d m l i) + emp.real (dyadicSubCube d m l i)) = _).trans_le hBm_le)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hBm_le (by positivity))
    (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hQ_le l) (by positivity)))
    (mul_nonneg (Real.sqrt_nonneg _) (by positivity))

private lemma shellErr_integral_le {d n : ℕ} (hd : 1 ≤ d) [NeZero n] {q : ℝ} (hq : 2 < q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμq : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) (m : ℕ) :
    ∫ x, shellErr d (dyadicDepthChoice d n) n μ m x ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      (2 * Real.sqrt d * (2 : ℝ) ^ (q / 2) * euclidKRate * (1 + Real.sqrt (moment q μ)) *
        euclideanWassersteinRate d n) * ((2 : ℝ) ^ (1 - q / 2)) ^ m := by
  let P : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ μ
  let L : ℕ := dyadicDepthChoice d n
  let emp : (Fin n → EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ TauCeti.Probability.empiricalMeasureOfFintype x
  -- Step 1: Compute the expectation of the empirical shell mass and bound sub-cube deviations.
  have hemp_ind_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (dyadicBoxShell d m).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y) μ :=
    (integrable_indicator_iff (measurableSet_dyadicBoxShell d m)).2
      (integrableOn_const (hs := measure_ne_top μ _))
  have hemp_int : Integrable (fun x ↦ (emp x).real (dyadicBoxShell d m)) P := by
    simp_rw [emp, empiricalMeasureOfFintype_real_eq_freq (measurableSet_dyadicBoxShell d m)]
    exact (integrable_finsetSum _ fun j _ ↦ integrable_comp_eval hemp_ind_int).const_mul _
  have hemp_exp : ∫ x, (emp x).real (dyadicBoxShell d m) ∂P = μ.real (dyadicBoxShell d m) := by
    simp_rw [emp, empiricalMeasureOfFintype_real_eq_freq (measurableSet_dyadicBoxShell d m)]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_comp_eval hemp_ind_int]
    simp_rw [integral_comp_eval (μ := fun _ : Fin n ↦ μ) hemp_ind_int.aestronglyMeasurable,
      integral_indicator_one (measurableSet_dyadicBoxShell d m)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_mul]
  have hcell_int : ∀ l, Integrable (fun x ↦ ∑ i : Fin d → Fin (2 ^ l),
      |μ.real (dyadicSubCube d m l i) - (emp x).real (dyadicSubCube d m l i)|) P := fun l ↦
    integrable_finsetSum _ fun i _ ↦ by
      simpa only [abs_sub_comm] using
        integrable_abs_empirical_real_sub (ι := Fin n) μ (measurableSet_dyadicSubCube d m l i)
  have hBM_le_sqrt : μ.real (dyadicBoxShell d m) ≤ Real.sqrt (μ.real (dyadicBoxShell d m)) :=
    (Real.mul_self_sqrt measureReal_nonneg).symm.trans_le ((mul_le_mul_of_nonneg_right
      (Real.sqrt_le_one.2 ((measureReal_mono (subset_univ _)
        (measure_ne_top μ _)).trans_eq probReal_univ)) (Real.sqrt_nonneg _)).trans_eq (one_mul _))
  have hsum_bd : ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∫ x, ∑ i : Fin d → Fin (2 ^ l),
        |μ.real (dyadicSubCube d m l i) - (emp x).real (dyadicSubCube d m l i)| ∂P ≤
      Real.sqrt (μ.real (dyadicBoxShell d m)) * ((2 / Real.sqrt n) * ∑ l ∈ Finset.Icc 1 L,
        (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (l : ℝ))) := by
    refine (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (by
      simp_rw [abs_sub_comm (μ.real _)]
      exact integral_sum_abs_empiricalMeasureOfFintype_dyadicSubCube_le d m l n μ)
      (by positivity)).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (2 : ℝ) ^ (-((l : ℝ) - 1)) * ((2 : ℝ) ^ ((d : ℝ) * (l : ℝ) / 2) *
        Real.sqrt (μ.real (dyadicBoxShell d m)) / Real.sqrt n) = ((2 : ℝ) ^ (-((l : ℝ) - 1)) *
        (2 : ℝ) ^ ((d : ℝ) * (l : ℝ) / 2)) * (Real.sqrt (μ.real (dyadicBoxShell d m)) /
        Real.sqrt n) by ring, ← Real.rpow_add (by norm_num), show -((l : ℝ) - 1) + (d : ℝ) *
        (l : ℝ) / 2 = 1 + (((d : ℝ) / 2 - 1) * (l : ℝ)) by ring, Real.rpow_add (by norm_num),
      Real.rpow_one]
    ring
  -- Step 2: Factor out `2 ^ (m + 1) * √(μ.real (dyadicBoxShell d m))` and combine bounds.
  have h_inner : ∫ x, shellErr d L n μ m x ∂P ≤
      Real.sqrt d * ((2 : ℝ) ^ (m + 1) * Real.sqrt (μ.real (dyadicBoxShell d m))) *
        (2 * (2 : ℝ) ^ (-(L : ℝ)) + (2 / Real.sqrt n) * ∑ l ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (l : ℝ))) := by
    dsimp only [shellErr]
    rw [integral_const_mul, integral_add (f := fun x ↦ (2 : ℝ) ^ (-(L : ℝ)) *
        (μ.real (dyadicBoxShell d m) + (emp x).real (dyadicBoxShell d m)))
        (((integrable_const _).add hemp_int).const_mul _) (integrable_finsetSum _ fun l _ ↦
          (hcell_int l).const_mul _), integral_const_mul, integral_add (integrable_const _)
        hemp_int, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      hemp_exp, integral_finsetSum _ fun l _ ↦ (hcell_int l).const_mul _]
    simp_rw [integral_const_mul]
    have h_sum : (2 : ℝ) ^ (-(L : ℝ)) *
          (μ.real (dyadicBoxShell d m) + μ.real (dyadicBoxShell d m)) +
        ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∫ x, ∑ i : Fin d → Fin (2 ^ l),
          |μ.real (dyadicSubCube d m l i) - (emp x).real (dyadicSubCube d m l i)| ∂P ≤
        Real.sqrt (μ.real (dyadicBoxShell d m)) * (2 * (2 : ℝ) ^ (-(L : ℝ)) +
          (2 / Real.sqrt n) * ∑ l ∈ Finset.Icc 1 L,
            (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (l : ℝ))) := by
      linarith [mul_le_mul_of_nonneg_left hBM_le_sqrt
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(L : ℝ))), hsum_bd]
    exact (mul_le_mul_of_nonneg_left h_sum (mul_nonneg (Real.sqrt_nonneg _)
      (by positivity))).trans_eq (by ring)
  exact h_inner.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (shell_sqrt_bound hq hμq)
    (Real.sqrt_nonneg _)) (dyadicDepthChoice_rate_bound hd (Nat.pos_of_ne_zero (NeZero.ne n)))
    (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))) (by positivity)).trans_eq (by ring))

private lemma wassersteinEDist_one_empirical_bound_and_integrable (d : ℕ) (hd : 1 ≤ d) {q : ℝ}
    (hq : 2 < q) : ∃ C > 0, ∀ (n : ℕ) [NeZero n] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal) (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
        C * (1 + Real.sqrt (moment q μ)) * euclideanWassersteinRate d n := by
  -- Step 1: Assemble the geometric-series constant `C(d, q) > 0` independent of `n` and `μ`.
  let r_q : ℝ := (2 : ℝ) ^ (1 - q / 2)
  have hr_q_pos : 0 < r_q := by positivity
  have hr_q_lt : r_q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C : ℝ := 2 * Real.sqrt d * (2 : ℝ) ^ (q / 2) * euclidKRate / (1 - r_q)
  have hC_pos : 0 < C :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)))
      (by positivity)) euclidKRate_pos) (sub_pos.2 hr_q_lt)
  refine ⟨C, hC_pos, fun n _ μ _ hμq ↦ ?_⟩
  have hμ1 : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_mono_exponent
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)) hμq
  let P : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ μ
  let L : ℕ := dyadicDepthChoice d n
  let M₀ : ℝ := 2 * Real.sqrt d * (2 : ℝ) ^ (q / 2) * euclidKRate *
    (1 + Real.sqrt (moment q μ)) * euclideanWassersteinRate d n
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) euclidKRate_pos.le)
    (add_nonneg zero_le_one (Real.sqrt_nonneg _))) (euclideanWassersteinRate_nonneg d n)
  -- Step 2: Sum the pointwise dyadic-shell bound via Tonelli to bound the `lintegral`.
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d), TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ∑' m : ℕ, ENNReal.ofReal (shellErr d L n μ m x) := fun x ↦ by
    obtain ⟨s, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype x
    simpa only [shellErr] using wassersteinEDist_one_le_tsum_dyadicBoxShell d L μ _ hμ1
      (TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin d)) hs)
  have hshell : ∀ m : ℕ, ∫ x, shellErr d L n μ m x ∂P ≤ M₀ * r_q ^ m :=
    shellErr_integral_le hd hq μ hμq
  have hlin_bound : ∫⁻ x, TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) ∂P ≤
      ENNReal.ofReal (C * (1 + Real.sqrt (moment q μ)) * euclideanWassersteinRate d n) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_tsum fun m ↦ (shellErr_measurable d L n μ m).ennreal_ofReal.aemeasurable,
      tsum_congr fun m ↦ (ofReal_integral_eq_lintegral_ofReal (shellErr_integrable d L n μ m)
        (ae_of_all _ fun x ↦ shellErr_nonneg d L n μ m x)).symm]
    refine (tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hshell m)).trans_eq ?_
    simp_rw [ENNReal.ofReal_mul hM₀_nn, ENNReal.ofReal_pow hr_q_pos.le]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hr_q_pos.le, ← ENNReal.ofReal_inv_of_pos (sub_pos.2 hr_q_lt),
      ← ENNReal.ofReal_mul hM₀_nn]
    congr 1
    dsimp only [C, M₀]
    ring
  -- Step 3: Deduce Bochner integrability and transfer the `lintegral` bound to the integral.
  have hf_int : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal) P :=
    ⟨(measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 μ).aestronglyMeasurable,
      ((lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal ENNReal.toReal_nonneg).trans_le
        ((lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans hlin_bound)).trans_lt
        ENNReal.ofReal_lt_top⟩
  refine ⟨hf_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC_pos.le (add_nonneg zero_le_one
    (Real.sqrt_nonneg _))) (euclideanWassersteinRate_nonneg d n)),
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  exact (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans hlin_bound

/-- **Fournier--Guillin expected empirical $W_1$ rate on Euclidean space (`q > 2`):** for `1 ≤ d`
and `2 < q`, there is a constant `C > 0` depending only on `d` and `q` such that every Borel
probability measure `μ` on `EuclideanSpace ℝ (Fin d)` with finite `q`-th moment satisfies
`E[W₁(μ, μ̂ₙ)] ≤ C * (1 + √(moment q μ)) * euclideanWassersteinRate d n`. -/
theorem integral_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_le
    (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
        C * (1 + Real.sqrt (moment q μ)) * euclideanWassersteinRate d n := by
  obtain ⟨C, hC_pos, hC⟩ := wassersteinEDist_one_empirical_bound_and_integrable d hd hq
  exact ⟨C, hC_pos, fun n _ μ _ hμq ↦ (hC n μ hμq).2⟩

/-- **Markov probability tail bound for Euclidean empirical $W_1$ error (`q > 2`):** for `1 ≤ d`,
`2 < q`, and `ε > 0`, the probability that `W₁(μ, μ̂ₙ) > ε` is bounded by
`C * (1 + √(moment q μ)) * euclideanWassersteinRate d n / ε`. -/
theorem measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_gt_le
    (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 2 < q) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      ∀ {ε : ℝ}, 0 < ε → (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) | ε < (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal} ≤
          C * (1 + Real.sqrt (moment q μ)) * euclideanWassersteinRate d n / ε := by
  obtain ⟨C, hC_pos, hC⟩ := wassersteinEDist_one_empirical_bound_and_integrable d hd hq
  refine ⟨C, hC_pos, fun n _ μ _ hμq ε hε ↦ ?_⟩
  let f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ (TauCeti.wassersteinEDist 1 μ
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))).toReal
  have ⟨hf_int, hf_bd⟩ := hC n μ hμq
  exact (le_div_iff₀' hε).2 (((mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hx ↦
    le_of_lt (by simpa using hx) : {x | ε < f x} ⊆ {x | ε ≤ f x})) hε.le).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        hf_int ε)).trans hf_bd)

/-- Specialization of
`MeasureTheory.integral_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_le` to
`q = d / 2 + 2`. -/
theorem integral_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_half_add_two_le
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) μ →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d), (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
        C * (1 + Real.sqrt (moment ((d : ℝ) / 2 + 2) μ)) * euclideanWassersteinRate d n :=
  integral_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_le d hd
    (by have : (0 : ℝ) < d := Nat.cast_pos.2 hd; linarith)

/-- Specialization of
`MeasureTheory.measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_gt_le` to
`q = d / 2 + 2`. -/
theorem measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_half_add_two_gt_le
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (μ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal ((d : ℝ) / 2 + 2)) μ →
      ∀ {ε : ℝ}, 0 < ε → (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → EuclideanSpace ℝ (Fin d) | ε < (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal} ≤
          C * (1 + Real.sqrt (moment ((d : ℝ) / 2 + 2) μ)) * euclideanWassersteinRate d n / ε :=
  measureReal_wassersteinEDist_one_empiricalMeasureOfFintype_euclidean_gt_le d hd
    (by have : (0 : ℝ) < d := Nat.cast_pos.2 hd; linarith)

end EuclideanDyadicRateBounds

end MeasureTheory
