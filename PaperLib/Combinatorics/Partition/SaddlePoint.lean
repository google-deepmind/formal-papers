/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Partition.Boltzmann

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Saddle-Point Moments, Asymptotics, and Cosine-Sum Lower Bounds for Partitions

This module develops the mean and variance of partition size under the Boltzmann measure
`Nat.Partition.boltzmannMeasure t`, their quantitative `t → 0⁺` asymptotics via
antitone Riemann-sum bounds, the unique positive saddle-point calibration
`Nat.Partition.saddlePoint` solving `μ(t_n) = n` with `t_n ~ π / √(6n)`, and the uniform
trigonometric lower bound on `∑_{k=1}^K (1 - cos(k θ))`.

## Main declarations

* `Nat.Partition.boltzmannMean`, `Nat.Partition.boltzmannVar`, `Nat.Partition.saddlePoint`:
  mean and variance of partition size under `boltzmannMeasure t`, and the calibrated saddle-point
  parameter `t_n`.
* `Nat.Partition.integral_size_boltzmannMeasure`, `Nat.Partition.variance_size_boltzmannMeasure`:
  exact expectation and variance identities.
* `Nat.Partition.isBigO_boltzmannMean_sub`, `Nat.Partition.isBigO_boltzmannVar_sub`,
  `Nat.Partition.tendsto_sq_mul_boltzmannMean`, `Nat.Partition.tendsto_cube_mul_boltzmannVar`:
  quantitative `t → 0⁺` moment asymptotics.
* `Nat.Partition.existsUnique_boltzmannMean_eq`, `Nat.Partition.saddlePoint_pos`,
  `Nat.Partition.boltzmannMean_saddlePoint`, `Nat.Partition.tendsto_saddlePoint_zero`,
  `Nat.Partition.isEquivalent_saddlePoint`: existence, uniqueness, and asymptotic of `t_n`.
* `Nat.Partition.exists_pos_le_sum_one_sub_cos`: uniform trigonometric lower bound.
* `Nat.Partition.saddlePoint_nonvacuity_witness`: non-vacuity witness for `saddlePoint 1`.

## References

* Asaf Cohen Antonir, Asaf Shapira, *Exact Limit Theorems for Restricted Integer Partitions*,
  arXiv:2104.02692 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Nat.Partition

/-! ### Saddle-Point Moments and Asymptotics -/

/-- Expected partition size under `boltzmannMeasure t`: `μ(t) = ∑_{k ≥ 1} k / (e^{tk} - 1)`. -/
noncomputable def boltzmannMean (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1)

/-- Definitional equality for `Nat.Partition.boltzmannMean`. -/
theorem boltzmannMean_def (t : ℝ) :
    boltzmannMean t = ∑' k : ℕ, ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) := by
  rw [boltzmannMean]

/-- Variance of partition size under `boltzmannMeasure t`:
`σ²(t) = ∑_{k ≥ 1} k² e^{-tk} / (1 - e^{-tk})²`. -/
noncomputable def boltzmannVar (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℝ) ^ 2 * Real.exp (-t * (k + 1))) / (1 - Real.exp (-t * (k + 1))) ^ 2

/-- Definitional equality for `Nat.Partition.boltzmannVar`. -/
theorem boltzmannVar_def (t : ℝ) :
    boltzmannVar t =
      ∑' k : ℕ, ((k + 1 : ℝ) ^ 2 * Real.exp (-t * (k + 1))) /
        (1 - Real.exp (-t * (k + 1))) ^ 2 := by
  rw [boltzmannVar]

private lemma div_exp_sub_one_eq_exp_neg_div {x : ℝ} (hx : 0 < x) :
    1 / (Real.exp x - 1) = Real.exp (-x) / (1 - Real.exp (-x)) := by
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [div_eq_div_iff (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne']; linear_combination -h1

private lemma summable_pow_mul_exp_neg {t : ℝ} (ht : 0 < t) (d : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ d * Real.exp (-t * (k + 1))) := by
  have hlt : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
  exact ((summable_pow_mul_geometric_of_norm_lt_one d hlt).comp_injective Nat.succ_injective).congr
    fun _ ↦ by simp only [Function.comp_apply, Nat.cast_succ, ← Real.exp_natCast_mul]; congr 2; ring

/-- Summability of the Boltzmann mean series for `t > 0`. -/
theorem summable_boltzmannMean {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1)) := by
  have hc : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ((summable_pow_mul_exp_neg ht 1).mul_left (1 - Real.exp (-t))⁻¹).of_nonneg_of_le
    (fun _ ↦ div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
    fun k ↦ ?_
  have h0 := div_exp_sub_one_eq_exp_neg_div (x := t * ((k : ℝ) + 1)) (by positivity)
  rw [show -(t * ((k : ℝ) + 1)) = -t * ((k : ℝ) + 1) by ring] at h0
  rw [show ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) =
    (1 - Real.exp (-t * (k + 1)))⁻¹ * (((k : ℝ) + 1) ^ 1 * Real.exp (-t * (k + 1))) by
      rw [pow_one, show ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) =
        ((k : ℝ) + 1) * (1 / (Real.exp (t * ((k : ℝ) + 1)) - 1)) by ring, h0]; ring]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hc (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1)) (by positivity)

/-- Summability of the Boltzmann variance series for `t > 0`. -/
theorem summable_boltzmannVar {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℝ) ^ 2 * Real.exp (-t * (k + 1))) / (1 - Real.exp (-t * (k + 1))) ^ 2) := by
  have hc : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ((summable_pow_mul_exp_neg ht 2).mul_left ((1 - Real.exp (-t)) ^ 2)⁻¹).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hc)
        (pow_le_pow_left₀ hc.le (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1) 2))
        (by positivity)

private lemma hasLaw_cast_multiplicity {t : ℝ} (ht : 0 < t) (k : ℕ) :
    HasLaw (fun p : Σ n : ℕ, Nat.Partition n ↦ (multiplicity (k + 1) p : ℝ))
      ((geometricMeasure ⟨1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)),
        one_sub_exp_neg_mul_mem_unitInterval ht (Nat.succ_le_succ (Nat.zero_le k))⟩).map
        (Nat.cast : ℕ → ℝ)) (boltzmannMeasure t) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    rw [← (hasLaw_multiplicity_boltzmannMeasure ht (Nat.succ_le_succ (Nat.zero_le k))).map_eq,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl

private lemma memLp_cast_multiplicity_two {t : ℝ} (ht : 0 < t) (k : ℕ) :
    MemLp (fun p : Σ n : ℕ, Nat.Partition n ↦ (multiplicity (k + 1) p : ℝ)) 2
      (boltzmannMeasure t) := by
  have hlaw := hasLaw_multiplicity_boltzmannMeasure ht (Nat.succ_le_succ (Nat.zero_le k))
  have hlt : ‖Real.exp (-t * ((k + 1 : ℕ) : ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; push_cast
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsq : Integrable (fun n : ℕ ↦ ((n : ℝ) ^ 2))
      (geometricMeasure ⟨1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)),
        one_sub_exp_neg_mul_mem_unitInterval ht (Nat.succ_le_succ (Nat.zero_le k))⟩) := by
    rw [integrable_geometricMeasure_iff (one_sub_exp_succ_ne_zero ht k)]
    exact ((summable_pow_mul_geometric_of_norm_lt_one 2 hlt).mul_left
      (1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)))).congr fun n ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg (n : ℝ)), sub_sub_cancel]; ring
  rw [← hlaw.map_eq] at hsq
  exact (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr <|
    (integrable_map_measure hsq.aestronglyMeasurable Measurable.of_discrete.aemeasurable).mp hsq

private lemma integral_mul_multiplicity {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ p, ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ)) ∂boltzmannMeasure t =
      ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) := by
  rw [integral_const_mul, (hasLaw_cast_multiplicity ht k).integral_eq,
    TauCeti.Probability.integral_id_map_cast_geometricMeasure]
  simp only [Nat.cast_add, Nat.cast_one, sub_sub_cancel]
  have h0 := div_exp_sub_one_eq_exp_neg_div (x := t * ((k : ℝ) + 1)) (by positivity)
  rw [show -(t * ((k : ℝ) + 1)) = -t * ((k : ℝ) + 1) by ring] at h0; rw [← h0]; ring

private lemma sum_range_mul_multiplicity (p : Σ n : ℕ, Nat.Partition n) {N : ℕ}
    (hN : p.1 < N) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ)) = (p.1 : ℝ) := by
  have hsub : p.2.parts.toFinset ⊆ (Finset.range N).image (fun k : ℕ ↦ k + 1) := fun m hm ↦ by
    have hm_mem := Multiset.mem_toFinset.mp hm
    have := p.2.parts_pos hm_mem; have := p.2.le_of_mem_parts hm_mem
    exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ))
      = ∑ m ∈ (Finset.range N).image (fun k : ℕ ↦ k + 1),
          ((m : ℝ) * (multiplicity m p : ℝ)) := by
        symm
        refine (Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ) * (multiplicity m p : ℝ))
          (g := fun k : ℕ ↦ k + 1) fun _ _ _ _ h ↦ Nat.succ.inj h).trans ?_
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
    _ = ∑ m ∈ p.2.parts.toFinset, ((m : ℝ) * (multiplicity m p : ℝ)) :=
        (Finset.sum_subset hsub fun m _ hnm ↦ by
          have hm0 : multiplicity m p = 0 := by
            rw [multiplicity_def]
            exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnm)
          rw [hm0]; simp).symm
    _ = (p.1 : ℝ) := sum_toFinset_mul_multiplicity p

/-- For `t > 0`, the expected partition size under `boltzmannMeasure t` equals `boltzmannMean t`. -/
theorem integral_size_boltzmannMeasure {t : ℝ} (ht : 0 < t) :
    ∫ p : Σ n : ℕ, Nat.Partition n, (p.1 : ℝ) ∂boltzmannMeasure t = boltzmannMean t := by
  let _ := isProbabilityMeasure_boltzmannMeasure ht
  have hpt : ∀ p, ENNReal.ofReal (p.1 : ℝ) =
      ∑' k : ℕ, ENNReal.ofReal ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ)) := fun p ↦ by
    rw [← sum_range_mul_multiplicity p (Nat.lt_succ_self p.1),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
      ← tsum_eq_sum (L := .unconditional _)
        (f := fun k : ℕ ↦ ENNReal.ofReal ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ)))
        fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          simp [multiplicity_eq_zero_of_lt (by omega : p.1 < k + 1)]]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [hpt]
  rw [lintegral_tsum fun _ ↦ Measurable.of_discrete.aemeasurable, tsum_congr fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (((memLp_cast_multiplicity_two ht k).integrable one_le_two).const_mul _)
        (Eventually.of_forall fun _ ↦ by positivity), integral_mul_multiplicity ht k],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))) (summable_boltzmannMean ht),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))), ← boltzmannMean_def]

/-- For `t > 0`, the variance of partition size under `boltzmannMeasure t` equals
`boltzmannVar t`. -/
theorem variance_size_boltzmannMeasure {t : ℝ} (ht : 0 < t) :
    variance (fun p : Σ n : ℕ, Nat.Partition n ↦ (p.1 : ℝ)) (boltzmannMeasure t) =
      boltzmannVar t := by
  let μ := boltzmannMeasure t
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannMeasure ht
  let X : ℕ → (Σ n : ℕ, Nat.Partition n) → ℝ :=
    fun k p ↦ ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ))
  let S : ℕ → (Σ n : ℕ, Nat.Partition n) → ℝ := fun N p ↦ ∑ k ∈ Finset.range N, X k p
  have hX : ∀ k, MemLp (X k) 2 μ := fun k ↦ (memLp_cast_multiplicity_two ht k).const_mul _
  have hS_eq : ∀ N, S N = ∑ k ∈ Finset.range N, X k := fun _ ↦ by ext p; simp [S, Finset.sum_apply]
  have hS_var : ∀ N, variance (S N) μ = ∑ k ∈ Finset.range N,
      ((k + 1 : ℝ) ^ 2 * Real.exp (-t * (k + 1))) / (1 - Real.exp (-t * (k + 1))) ^ 2 := fun N ↦ by
    rw [hS_eq N, IndepFun.variance_sum (fun k _ ↦ hX k) fun i _ j _ hij ↦
      ((iIndepFun_multiplicity_boltzmannMeasure ht).indepFun
        (i := ⟨i + 1, Nat.succ_pos i⟩) (j := ⟨j + 1, Nat.succ_pos j⟩)
        (fun h ↦ hij (by have : i + 1 = j + 1 := congrArg Subtype.val h; omega))).comp
        (Measurable.of_discrete (f := fun n : ℕ ↦ ((i + 1 : ℝ) * (n : ℝ))))
        (Measurable.of_discrete (f := fun n : ℕ ↦ ((j + 1 : ℝ) * (n : ℝ))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [X, μ]
    rw [variance_const_mul, (hasLaw_cast_multiplicity ht k).variance_eq,
      TauCeti.Probability.variance_id_map_cast_geometricMeasure]
    simp only [Nat.cast_add, Nat.cast_one, sub_sub_cancel]; ring
  have hS_mean : ∀ N, ∫ p, S N p ∂μ =
      ∑ k ∈ Finset.range N, ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) := fun N ↦ by
    rw [integral_finsetSum _ fun k _ ↦ (hX k).integrable one_le_two]
    exact Finset.sum_congr rfl fun k _ ↦ integral_mul_multiplicity ht k
  have hS_sq : ∀ N, ∫⁻ p, ENNReal.ofReal ((S N p) ^ 2) ∂μ =
      ENNReal.ofReal (variance (S N) μ + (∫ p, S N p ∂μ) ^ 2) := fun N ↦ by
    have hmem : MemLp (S N) 2 μ := hS_eq N ▸ memLp_finsetSum' _ fun k _ ↦ hX k
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem)
      (Eventually.of_forall fun _ ↦ sq_nonneg _), variance_eq_sub hmem, sub_add_cancel]; rfl
  have hlint_eq : ∫⁻ p, ENNReal.ofReal ((p.1 : ℝ) ^ 2) ∂μ =
      ENNReal.ofReal (boltzmannVar t + (boltzmannMean t) ^ 2) := by
    have h1 := (summable_boltzmannVar ht).hasSum.tendsto_sum_nat
    have h2 := (summable_boltzmannMean ht).hasSum.tendsto_sum_nat
    rw [← boltzmannVar_def] at h1; rw [← boltzmannMean_def] at h2
    have hS_lim : Tendsto (fun N ↦ variance (S N) μ + (∫ p, S N p ∂μ) ^ 2) atTop
        (𝓝 (boltzmannVar t + (boltzmannMean t) ^ 2)) := by
      simp_rw [hS_var, hS_mean]; exact h1.add (h2.pow 2)
    refine tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (Eventually.of_forall fun p ↦ monotone_nat_of_le_succ fun N ↦ ENNReal.ofReal_le_ofReal <|
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by simp only [Finset.sum_range_succ]; linarith [show 0 ≤ X N p by positivity]) 2)
      (Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' <| eventually_atTop.mpr
        ⟨p.1 + 1, fun N hN ↦ by
          dsimp only
          exact congrArg (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2))
            (sum_range_mul_multiplicity p (N := N) hN).symm⟩))
      ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hS_lim).congr fun N ↦ (hS_sq N).symm)
  have hsq_int : Integrable (fun p : Σ n : ℕ, Nat.Partition n ↦ (p.1 : ℝ) ^ 2) μ :=
    ⟨Measurable.of_discrete.aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun p : Σ n : ℕ, Nat.Partition n ↦ ‖(p.1 : ℝ) ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal ((p.1 : ℝ) ^ 2) by ext p; exact Real.eNorm_eq_ofReal (sq_nonneg _),
        hlint_eq]; exact ENNReal.ofReal_lt_top⟩
  have hvar_nn : 0 ≤ boltzmannVar t := tsum_nonneg fun _ ↦ by positivity
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq
    Measurable.of_discrete.aestronglyMeasurable).mpr hsq_int)]
  simp only [Pi.pow_apply]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hsq_int.aestronglyMeasurable, hlint_eq,
    ENNReal.toReal_ofReal (add_nonneg hvar_nn (sq_nonneg _)),
    integral_size_boltzmannMeasure ht, add_sub_cancel_right]

/-! #### Quantitative Riemann-Sum Asymptotics via Antitone Kernels -/

private lemma riemann_sum_antitone_bound {f : ℝ → ℝ}
    (hf_nonneg : ∀ x ≥ 0, 0 ≤ f x) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_int : IntegrableOn f (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    t * (∑' k : ℕ, f (((k : ℝ) + 1) * t)) ≤ ∫ x in Set.Ioi 0, f x ∧
      ∫ x in Set.Ioi 0, f x ≤ t * f 0 + t * (∑' k : ℕ, f (((k : ℝ) + 1) * t)) := by
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * t) (((k : ℝ) + 1) * t)
  have hstep : ∀ k : ℕ, t * f (((k : ℝ) + 1) * t) ≤ ∫ x in I k, f x ∧
      ∫ x in I k, f x ≤ t * f ((k : ℝ) * t) := fun k ↦ by
    have hint_k := hf_int.mono_set (s := I k)
      fun _ hx ↦ lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) ht.le) hx.1
    have hlen : volume.real (I k) = t := by rw [Real.volume_real_Ioc_of_le (by nlinarith)]; ring
    have h1 := setIntegral_mono_on
      (integrableOn_const (C := f (((k : ℝ) + 1) * t)) (hs := measure_Ioc_lt_top.ne)) hint_k
      measurableSet_Ioc fun _ hx ↦ hf_anti
        (le_trans (mul_nonneg (Nat.cast_nonneg k) ht.le) hx.1.le)
        (Set.mem_Ici.mpr (by positivity)) hx.2
    have h2 := setIntegral_mono_on hint_k
      (integrableOn_const (C := f ((k : ℝ) * t)) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun _ hx ↦ hf_anti (Set.mem_Ici.mpr (by positivity))
        (le_trans (mul_nonneg (Nat.cast_nonneg k) ht.le) hx.1.le) hx.1.le
    rw [setIntegral_const, smul_eq_mul, hlen] at h1 h2; exact ⟨h1, h2⟩
  have hpart : ∀ N : ℕ,
      t * (∑ k ∈ Finset.range N, f (((k : ℝ) + 1) * t)) ≤ ∫ x in Set.Ioc 0 ((N : ℝ) * t), f x ∧
      ∫ x in Set.Ioc 0 ((N : ℝ) * t), f x ≤ t * (∑ k ∈ Finset.range N, f ((k : ℝ) * t)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.cast_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
        ← Set.Ioc_union_Ioc_eq_Ioc (b := (N : ℝ) * t) (by positivity) (by nlinarith),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hf_int.mono_set Set.Ioc_subset_Ioi_self)
          (hf_int.mono_set fun _ hx ↦ lt_of_le_of_lt (by positivity) hx.1)]
      exact ⟨by linarith [ih.1, (hstep N).1], by linarith [ih.2, (hstep N).2]⟩
  have hpart2 : ∀ N : ℕ, ∫ x in Set.Ioc 0 ((N : ℝ) * t), f x ≤
      t * f 0 + t * (∑ k ∈ Finset.range N, f (((k : ℝ) + 1) * t)) := fun N ↦
    (hpart N).2.trans <| by
      cases N with
      | zero => simp [mul_nonneg ht.le (hf_nonneg 0 le_rfl)]
      | succ N =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [Nat.cast_zero, zero_mul, Nat.cast_succ]
        linarith [mul_nonneg ht.le (hf_nonneg (((N : ℝ) + 1) * t) (by positivity))]
  have hsummable : Summable (fun k : ℕ ↦ f (((k : ℝ) + 1) * t)) :=
    summable_of_sum_range_le (fun _ ↦ hf_nonneg _ (by positivity))
      (c := t⁻¹ * ∫ x in Set.Ioi 0, f x) fun N ↦ by
        rw [inv_mul_eq_div, le_div_iff₀' ht]
        exact (hpart N).1.trans (setIntegral_mono_set hf_int
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hf_nonneg x (le_of_lt hx))
          (Eventually.of_forall Set.Ioc_subset_Ioi_self))
  have hIoc := (intervalIntegral_tendsto_integral_Ioi 0 hf_int
    (Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop)).congr
    fun _ ↦ intervalIntegral.integral_of_le (by positivity)
  have hsum := (hsummable.hasSum.tendsto_sum_nat).const_mul t
  exact ⟨le_of_tendsto_of_tendsto hsum hIoc (Eventually.of_forall fun N ↦ (hpart N).1),
    le_of_tendsto_of_tendsto hIoc (hsum.const_add (t * f 0)) (Eventually.of_forall hpart2)⟩

private lemma integral_Ioi_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (d : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ d * Real.exp (-a * x)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), x ^ d * Real.exp (-a * x) = (d.factorial : ℝ) / a ^ (d + 1) :=
  ⟨(integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (d : ℝ)) (b := a)
      (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one ha).congr_fun
      (fun _ _ ↦ by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi,
   by rw [show ∫ x in Set.Ioi (0 : ℝ), x ^ d * Real.exp (-a * x) =
          ∫ t in Set.Ioi (0 : ℝ), t ^ ((d : ℝ) + 1 - 1) * Real.exp (-(a * t)) from
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [Real.rpow_natCast, neg_mul],
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (d : ℝ) + 1) (r := a) (by positivity) ha,
      Real.Gamma_nat_eq_factorial, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, one_div, inv_pow, div_eq_inv_mul]⟩

private lemma summable_inv_succ_sq : Summable (fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 1) ^ 2) :=
  (hasSum_zeta_two.summable.comp_injective Nat.succ_injective).congr fun _ ↦ by simp

private lemma tsum_inv_succ_sq : ∑' l : ℕ, (1 : ℝ) / ((l : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
  rw [← hasSum_zeta_two.tsum_eq, hasSum_zeta_two.summable.tsum_eq_zero_add]; simp

private noncomputable def momentKernel1 (x : ℝ) : ℝ := if x = 0 then 1 else x / (Real.exp x - 1)

private noncomputable def momentKernel2 (x : ℝ) : ℝ :=
  if x = 0 then 1 else x ^ 2 * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2

private lemma exp_sub_one_sub_mul_exp_nonpos {x : ℝ} : Real.exp x - 1 - x * Real.exp x ≤ 0 := by
  have h2 := mul_le_mul_of_nonneg_right (show 1 - x ≤ Real.exp (-x) by
    linarith [Real.add_one_le_exp (-x)]) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith

private lemma momentKernel1_antitoneOn : AntitoneOn momentKernel1 (Set.Ici 0) := by
  have hpos : AntitoneOn (fun x : ℝ ↦ x / (Real.exp x - 1)) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (ContinuousOn.div continuousOn_id (by fun_prop)
        fun _ hx ↦ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne')
      (DifferentiableOn.div differentiableOn_id (by fun_prop) fun _ hx ↦
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Set.mem_Ioi.mp (interior_subset hx)))).ne')
      fun x hx ↦ by
        rw [interior_Ioi] at hx
        rw [((hasDerivAt_id' x).fun_div ((Real.hasDerivAt_exp x).sub_const 1)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne').deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (by linarith [exp_sub_one_sub_mul_exp_nonpos (x := x)]) (sq_nonneg _)
  intro x hx y hy hxy
  by_cases hx0 : x = 0
  · subst hx0; by_cases hy0 : y = 0
    · subst hy0; exact le_rfl
    · simp only [momentKernel1, ↓reduceIte, hy0]
      rw [div_le_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr (lt_of_le_of_ne hy (Ne.symm hy0))))]
      linarith [Real.add_one_le_exp y]
  · have hxpos := lt_of_le_of_ne hx (Ne.symm hx0); have hypos := lt_of_lt_of_le hxpos hxy
    simp only [momentKernel1, hx0, hypos.ne', ↓reduceIte]; exact hpos hxpos hypos hxy

private lemma momentKernel2_antitoneOn : AntitoneOn momentKernel2 (Set.Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2
  have hq : ∀ x : ℝ, 0 ≤ x → 2 * (Real.exp x - 1) - x * (Real.exp x + 1) ≤ 0 := fun x hx ↦ by
    have hanti : AntitoneOn (fun v : ℝ ↦ 2 * (Real.exp v - 1) - v * (Real.exp v + 1)) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
        (by fun_prop : Differentiable ℝ _).differentiableOn fun v _ ↦ by
          have hd : HasDerivAt (fun v : ℝ ↦ 2 * (Real.exp v - 1) - v * (Real.exp v + 1))
              (Real.exp v - 1 - v * Real.exp v) v := by
            convert (((Real.hasDerivAt_exp v).sub_const 1).const_mul 2).fun_sub
              ((hasDerivAt_id' v).fun_mul ((Real.hasDerivAt_exp v).add_const 1)) using 1; ring
          rw [hd.deriv]; exact exp_sub_one_sub_mul_exp_nonpos
    simpa using hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hrew : ∀ x : ℝ, 0 < x → momentKernel2 x = g x := fun x hx ↦ by
    simp only [momentKernel2, g, hx.ne', ↓reduceIte]
    have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hsq := congrArg (· ^ 2) (div_exp_sub_one_eq_exp_neg_div hx)
    simp only [div_pow, one_pow] at hsq
    rw [show x ^ 2 * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 =
        x ^ 2 * (Real.exp x * Real.exp (-x)) * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 by
      rw [h1, mul_one], show x ^ 2 * (Real.exp x * Real.exp (-x)) * Real.exp (-x) /
        (1 - Real.exp (-x)) ^ 2 = x ^ 2 * Real.exp x * (Real.exp (-x) ^ 2 /
          (1 - Real.exp (-x)) ^ 2) by ring, ← hsq]; ring
  have hpos : AntitoneOn g (Set.Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun _ hx ↦ (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))).ne')
    (DifferentiableOn.div (by fun_prop) (by fun_prop) fun _ hx ↦
      (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (interior_subset hx)))).ne')
    fun x hx ↦ by
      rw [interior_Ioi] at hx
      have he1 : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
      have hd : HasDerivAt g ((x * Real.exp x * (Real.exp x - 1) *
          (2 * (Real.exp x - 1) - x * (Real.exp x + 1))) / ((Real.exp x - 1) ^ 2) ^ 2) x := by
        convert ((hasDerivAt_pow 2 x).fun_mul (Real.hasDerivAt_exp x)).fun_div
          (((Real.hasDerivAt_exp x).sub_const 1).fun_pow 2) (sq_pos_of_pos he1).ne' using 1; ring
      rw [hd.deriv]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by have : 0 < x := hx; positivity) (hq x (le_of_lt hx))) (sq_nonneg _)
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ x / (Real.exp x - 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa [inv_div, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using
        ((Real.hasDerivAt_exp 0).tendsto_slope_zero_right).inv₀ (Real.exp_ne_zero 0)
    have hmul : Tendsto (fun x : ℝ ↦ (x / (Real.exp x - 1)) ^ 2 * Real.exp x) (𝓝[>] 0) (𝓝 1) := by
      simpa [Real.exp_zero] using (hinv.pow 2).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_exp.tendsto 0))
    exact hmul.congr fun _ ↦ by dsimp only [g]; rw [div_pow, div_mul_eq_mul_div]
  intro x hx y hy hxy
  by_cases hx0 : x = 0
  · subst hx0; by_cases hy0 : y = 0
    · subst hy0; exact le_rfl
    · have hypos := lt_of_le_of_ne hy (Ne.symm hy0)
      rw [hrew y hypos]; simp only [momentKernel2, ↓reduceIte]
      exact ge_of_tendsto hlim <| by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hypos)] with
          z hz hzy using hpos hz hypos (le_of_lt hzy)
  · have hxpos := lt_of_le_of_ne hx (Ne.symm hx0); have hypos := lt_of_lt_of_le hxpos hxy
    rw [hrew x hxpos, hrew y hypos]; exact hpos hxpos hypos hxy

private lemma integrableOn_and_integral_of_lintegral_Ioi {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    (hlint : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f x) = ENNReal.ofReal c) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ x in Set.Ioi (0 : ℝ), f x = c :=
  ⟨⟨hmeas, by rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    Real.eNorm_eq_ofReal (hnn x hx), hlint]; exact ENNReal.ofReal_lt_top⟩,
   by rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono hnn) hmeas,
      hlint, ENNReal.toReal_ofReal hc]⟩

private lemma integral_momentKernel1 :
    IntegrableOn momentKernel1 (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), momentKernel1 x = Real.pi ^ 2 / 6 := by
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (momentKernel1 x) =
      ∑' l : ℕ, ENNReal.ofReal (x ^ 1 * Real.exp (-((l : ℝ) + 1) * x)) := fun x hx ↦ by
    have h0 := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-x))
      (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx]))).mul_left (x * Real.exp (-x))
    rw [show x * Real.exp (-x) * (1 - Real.exp (-x))⁻¹ = momentKernel1 x by
      simp only [momentKernel1, (Set.mem_Ioi.mp hx).ne', ↓reduceIte]
      rw [show x / (Real.exp x - 1) = x * (1 / (Real.exp x - 1)) by ring,
        div_exp_sub_one_eq_exp_neg_div (Set.mem_Ioi.mp hx)]; ring] at h0
    have hgeom : HasSum (fun l : ℕ ↦ x ^ 1 * Real.exp (-((l : ℝ) + 1) * x)) (momentKernel1 x) :=
      h0.congr_fun fun _ ↦ by
        rw [pow_one, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [← hgeom.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (pow_nonneg (le_of_lt hx) 1) (Real.exp_nonneg _)) hgeom.summable]
  have hlint : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (momentKernel1 x) =
      ENNReal.ofReal (Real.pi ^ 2 / 6) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum fun _ ↦ (by fun_prop : Measurable _).aemeasurable,
      tsum_congr fun (l : ℕ) ↦ (show _ = ENNReal.ofReal ((1 : ℝ) / ((l : ℝ) + 1) ^ 2) by
        have h := integral_Ioi_pow_mul_exp_neg (a := (l : ℝ) + 1) (by positivity) 1
        rw [← ofReal_integral_eq_lintegral_ofReal h.1 ((ae_restrict_mem measurableSet_Ioi).mono
          fun x hx ↦ mul_nonneg (pow_nonneg (le_of_lt hx) 1) (Real.exp_nonneg _)), h.2]; norm_num),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_inv_succ_sq,
      tsum_inv_succ_sq]
  exact integrableOn_and_integral_of_lintegral_Ioi (by positivity)
    (((ContinuousOn.div continuousOn_id (by fun_prop) fun _ hx ↦
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne').aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
        simp [momentKernel1, (Set.mem_Ioi.mp hx).ne']))
    (fun x hx ↦ by simp only [momentKernel1, (Set.mem_Ioi.mp hx).ne', ↓reduceIte]
                   exact div_nonneg (le_of_lt hx) (sub_nonneg.mpr (Real.one_le_exp (le_of_lt hx))))
    hlint

private lemma integral_momentKernel2 :
    IntegrableOn momentKernel2 (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), momentKernel2 x = Real.pi ^ 2 / 3 := by
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (momentKernel2 x) =
      ∑' l : ℕ, ENNReal.ofReal (((l : ℝ) + 1) * (x ^ 2 * Real.exp (-((l : ℝ) + 1) * x))) := by
    intro x hx
    have h0 := hasSum_coe_mul_geometric_of_norm_lt_one (r := Real.exp (-x)) (by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx]))
    rw [← hasSum_nat_add_iff' 1] at h0
    have h2 := (by simpa [Nat.cast_add, Nat.cast_one] using h0 :
      HasSum (fun l : ℕ ↦ ((l : ℝ) + 1) * Real.exp (-x) ^ (l + 1))
        (Real.exp (-x) / (1 - Real.exp (-x)) ^ 2)).mul_left (x ^ 2)
    rw [show x ^ 2 * (Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) = momentKernel2 x by
      simp only [momentKernel2, (Set.mem_Ioi.mp hx).ne', ↓reduceIte]; ring] at h2
    have hgeom : HasSum (fun l : ℕ ↦ ((l : ℝ) + 1) * (x ^ 2 * Real.exp (-((l : ℝ) + 1) * x)))
        (momentKernel2 x) := h2.congr_fun fun _ ↦ by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    rw [← hgeom.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable]
  have hlint : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (momentKernel2 x) =
      ENNReal.ofReal (Real.pi ^ 2 / 3) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum fun _ ↦ (by fun_prop : Measurable _).aemeasurable,
      tsum_congr fun (l : ℕ) ↦ (show _ = ENNReal.ofReal (2 * ((1 : ℝ) / ((l : ℝ) + 1) ^ 2)) by
        have h := integral_Ioi_pow_mul_exp_neg (a := (l : ℝ) + 1) (by positivity) 2
        rw [← ofReal_integral_eq_lintegral_ofReal (h.1.const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by positivity),
          integral_const_mul, h.2]; congr 1; simp [Nat.factorial]; field_simp),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_inv_succ_sq.mul_left 2),
      tsum_mul_left, tsum_inv_succ_sq]; congr 1; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2)
      (Set.Ioi 0) := ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx ↦
    (sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx])))).ne'
  exact integrableOn_and_integral_of_lintegral_Ioi (by positivity)
    ((hcont.aestronglyMeasurable measurableSet_Ioi).congr ((ae_restrict_mem measurableSet_Ioi).mono
      fun x hx ↦ by simp [momentKernel2, (Set.mem_Ioi.mp hx).ne']))
    (fun x hx ↦ by simp only [momentKernel2, (Set.mem_Ioi.mp hx).ne', ↓reduceIte]; positivity)
    hlint

private lemma boltzmannMean_bounds {t : ℝ} (ht : 0 < t) :
    Real.pi ^ 2 / 6 - t ≤ t ^ 2 * boltzmannMean t ∧
      t ^ 2 * boltzmannMean t ≤ Real.pi ^ 2 / 6 := by
  have hb := riemann_sum_antitone_bound
    (fun x hx ↦ by
      by_cases h : x = 0 <;> simp only [momentKernel1, h, ↓reduceIte]
      · exact zero_le_one
      · exact div_nonneg hx (sub_nonneg.mpr (Real.one_le_exp hx)))
    momentKernel1_antitoneOn integral_momentKernel1.1 ht
  rw [integral_momentKernel1.2, show momentKernel1 0 = 1 by simp [momentKernel1], mul_one,
    show t * (∑' k : ℕ, momentKernel1 (((k : ℝ) + 1) * t)) = t ^ 2 * boltzmannMean t by
      rw [boltzmannMean_def, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [momentKernel1, (show ((k : ℝ) + 1) * t ≠ 0 by positivity), ↓reduceIte]
      rw [show ((k : ℝ) + 1) * t = t * ((k : ℝ) + 1) by ring]; field_simp] at hb
  exact ⟨by linarith [hb.2], hb.1⟩

private lemma boltzmannVar_bounds {t : ℝ} (ht : 0 < t) :
    Real.pi ^ 2 / 3 - t ≤ t ^ 3 * boltzmannVar t ∧
      t ^ 3 * boltzmannVar t ≤ Real.pi ^ 2 / 3 := by
  have hb := riemann_sum_antitone_bound
    (fun x _ ↦ by by_cases h : x = 0 <;> simp only [momentKernel2, h, ↓reduceIte] <;> positivity)
    momentKernel2_antitoneOn integral_momentKernel2.1 ht
  rw [integral_momentKernel2.2, show momentKernel2 0 = 1 by simp [momentKernel2], mul_one,
    show t * (∑' k : ℕ, momentKernel2 (((k : ℝ) + 1) * t)) = t ^ 3 * boltzmannVar t by
      rw [boltzmannVar_def, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [momentKernel2, (show ((k : ℝ) + 1) * t ≠ 0 by positivity), ↓reduceIte]
      rw [show -(((k : ℝ) + 1) * t) = -t * (k + 1) by ring]; ring] at hb
  exact ⟨by linarith [hb.2], hb.1⟩

private lemma isBigO_sub_div_of_mul_bounds {f : ℝ → ℝ} {c : ℝ} {d : ℕ}
    (hb : ∀ {t : ℝ}, 0 < t → c - t ≤ t ^ (d + 1) * f t ∧ t ^ (d + 1) * f t ≤ c) :
    (fun t : ℝ ↦ f t - c / t ^ (d + 1)) =O[𝓝[>] 0] (fun t : ℝ ↦ (t ^ d)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht; have h := hb ht0; have hd : 0 < t ^ (d + 1) := pow_pos ht0 (d + 1)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht0 d)), abs_le]
  have h1 : c / t ^ (d + 1) - (t ^ d)⁻¹ ≤ f t := by
    rw [show c / t ^ (d + 1) - (t ^ d)⁻¹ = (c - t) / t ^ (d + 1) by
      rw [pow_succ]; field_simp [ht0.ne'], div_le_iff₀ hd, mul_comm]; exact h.1
  have h2 : f t ≤ c / t ^ (d + 1) := by rw [le_div_iff₀ hd, mul_comm]; exact h.2
  exact ⟨by linarith, by linarith [inv_pos.mpr (pow_pos ht0 d)]⟩

private lemma tendsto_pow_mul_of_bounds {f : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hb : ∀ {t : ℝ}, 0 < t → c - t ≤ t ^ k * f t ∧ t ^ k * f t ≤ c) :
    Tendsto (fun t : ℝ ↦ t ^ k * f t) (𝓝[>] 0) (𝓝 c) := by
  have hlo : Tendsto (fun t : ℝ ↦ c - t) (𝓝[>] 0) (𝓝 c) := by
    simpa using Filter.Tendsto.sub (f := fun _ : ℝ ↦ c) (g := id)
      tendsto_const_nhds (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun _ ht ↦ (hb ht).1)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ (hb ht).2)

/-- Small-parameter asymptotic for `boltzmannMean`: `μ(t) = π² / (6t²) + O(t⁻¹)` as `t → 0⁺`. -/
theorem isBigO_boltzmannMean_sub :
    (fun t : ℝ ↦ boltzmannMean t - Real.pi ^ 2 / (6 * t ^ 2)) =O[𝓝[>] 0] (fun t : ℝ ↦ t⁻¹) := by
  simpa only [pow_one, div_div] using
    isBigO_sub_div_of_mul_bounds (c := Real.pi ^ 2 / 6) (d := 1) boltzmannMean_bounds

/-- Small-parameter asymptotic for `boltzmannVar`: `σ²(t) = π² / (3t³) + O(t⁻²)` as `t → 0⁺`. -/
theorem isBigO_boltzmannVar_sub :
    (fun t : ℝ ↦ boltzmannVar t - Real.pi ^ 2 / (3 * t ^ 3)) =O[𝓝[>] 0]
      (fun t : ℝ ↦ (t ^ 2)⁻¹) := by
  simpa only [div_div] using
    isBigO_sub_div_of_mul_bounds (c := Real.pi ^ 2 / 3) (d := 2) boltzmannVar_bounds

/-- Leading small-parameter limit `t² μ(t) → π² / 6` as `t → 0⁺`. -/
theorem tendsto_sq_mul_boltzmannMean :
    Tendsto (fun t : ℝ ↦ t ^ 2 * boltzmannMean t) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) :=
  tendsto_pow_mul_of_bounds boltzmannMean_bounds

/-- Leading small-parameter limit `t³ σ²(t) → π² / 3` as `t → 0⁺`. -/
theorem tendsto_cube_mul_boltzmannVar :
    Tendsto (fun t : ℝ ↦ t ^ 3 * boltzmannVar t) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 3)) :=
  tendsto_pow_mul_of_bounds boltzmannVar_bounds

/-! ### Saddle-Point Calibration -/

/-- `boltzmannMean` is continuous on `(0, ∞)`. -/
theorem continuousOn_boltzmannMean : ContinuousOn boltzmannMean (Set.Ioi 0) := fun t₀ ht₀ ↦ by
  have hcont_ici : ContinuousOn boltzmannMean (Set.Ici (t₀ / 2)) := by
    refine continuousOn_tsum (u := fun k : ℕ ↦ ((k + 1 : ℝ)) / (Real.exp ((t₀ / 2) * (k + 1)) - 1))
      (fun _ ↦ ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr
          (by nlinarith [Set.mem_Ici.mp ht, Set.mem_Ioi.mp ht₀]))).ne')
      (summable_boltzmannMean (half_pos ht₀)) fun k t ht ↦ ?_
    have htpos : 0 < t := by linarith [Set.mem_Ici.mp ht, Set.mem_Ioi.mp ht₀]
    rw [Real.norm_of_nonneg (div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity))))]
    exact div_le_div_of_nonneg_left (by positivity)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht₀])))
      (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp ht])) 1)
  exact (hcont_ici.continuousAt (Filter.mem_of_superset
    (Icc_mem_nhds (by linarith [Set.mem_Ioi.mp ht₀]) (lt_add_one t₀))
    fun _ hx ↦ hx.1)).continuousWithinAt

/-- `boltzmannMean` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_boltzmannMean : StrictAntiOn boltzmannMean (Set.Ioi 0) :=
  fun _ ht₁ _ ht₂ hlt ↦ (summable_boltzmannMean ht₂).tsum_lt_tsum (i := 0)
    (fun _ ↦ div_le_div_of_nonneg_left (by positivity)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht₁])))
      (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) 1))
    (div_lt_div_of_pos_left (by positivity)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht₁])))
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (by nlinarith)) 1))
    (summable_boltzmannMean ht₁)

/-- `boltzmannMean t → +∞` as `t → 0⁺`. -/
theorem tendsto_boltzmannMean_zero : Tendsto boltzmannMean (𝓝[>] 0) atTop := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hid.pow 2)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ sq_pos_of_pos ht)
  have hnum : Tendsto (fun t : ℝ ↦ Real.pi ^ 2 / 6 - t) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ Real.pi ^ 2 / 6) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6))).sub hid
  refine tendsto_atTop_mono' _ (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    (by simpa [div_eq_mul_inv] using
      hnum.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hsq))
  rw [← div_eq_mul_inv, show Real.pi ^ 2 * 6⁻¹ = Real.pi ^ 2 / 6 by ring,
    div_le_iff₀ (sq_pos_of_pos ht), mul_comm]
  exact (boltzmannMean_bounds ht).1

/-- `boltzmannMean t → 0` as `t → +∞`. -/
theorem tendsto_boltzmannMean_atTop : Tendsto boltzmannMean atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := Real.pi ^ 2)).div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ tsum_nonneg fun _ ↦
      div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  rw [show Real.pi ^ 2 / (6 * t ^ 2) = (Real.pi ^ 2 / 6) / t ^ 2 by ring,
    le_div_iff₀ (sq_pos_of_pos ht), mul_comm]; exact (boltzmannMean_bounds ht).2

/-- For every positive integer `n`, the saddle-point equation `μ(t) = n` has a unique positive
solution `t > 0`. -/
theorem existsUnique_boltzmannMean_eq {n : ℕ} (hn : 0 < n) :
    ∃! t : ℝ, 0 < t ∧ boltzmannMean t = n := by
  rcases ((tendsto_boltzmannMean_zero.eventually (eventually_ge_atTop (n : ℝ))).and
    self_mem_nhdsWithin).exists with ⟨a, ha, ha0⟩
  rcases ((tendsto_boltzmannMean_atTop.eventually
    (Iio_mem_nhds (Nat.cast_pos.mpr hn : (0 : ℝ) < n))).and (eventually_ge_atTop a)).exists with
    ⟨b, hb, hab⟩
  rcases intermediate_value_Icc' hab
    (continuousOn_boltzmannMean.mono fun _ hx ↦ lt_of_lt_of_le ha0 hx.1) ⟨hb.le, ha⟩ with
    ⟨t, ht_mem, ht_eq⟩
  exact ⟨t, ⟨lt_of_lt_of_le ha0 ht_mem.1, ht_eq⟩, fun t' ⟨ht'pos, ht'eq⟩ ↦
    strictAntiOn_boltzmannMean.injOn ht'pos (lt_of_lt_of_le ha0 ht_mem.1)
      (ht'eq.trans ht_eq.symm)⟩

/-- The saddle-point parameter `t_n > 0` satisfying `boltzmannMean (saddlePoint n) = n` for
`n > 0`, extended by `0` at `n = 0`. -/
noncomputable def saddlePoint (n : ℕ) : ℝ :=
  if h : 0 < n then Classical.choose (existsUnique_boltzmannMean_eq h) else 0

theorem saddlePoint_def (n : ℕ) :
    saddlePoint n =
      if h : 0 < n then Classical.choose (existsUnique_boltzmannMean_eq h) else 0 := by
  rw [saddlePoint]

/-- At `n = 0`, `saddlePoint 0` is totalized to `0`. -/
@[simp] lemma saddlePoint_zero : saddlePoint 0 = 0 := by simp [saddlePoint]

/-- For `n > 0`, `saddlePoint n > 0`. -/
theorem saddlePoint_pos {n : ℕ} (hn : 0 < n) : 0 < saddlePoint n := by
  simp only [saddlePoint, hn, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_boltzmannMean_eq hn)).1.1

/-- For `n > 0`, `boltzmannMean (saddlePoint n) = n`. -/
theorem boltzmannMean_saddlePoint {n : ℕ} (hn : 0 < n) : boltzmannMean (saddlePoint n) = n := by
  simp only [saddlePoint, hn, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_boltzmannMean_eq hn)).1.2

/-- Uniqueness of `saddlePoint n`: any `t > 0` with `boltzmannMean t = n` equals
`saddlePoint n`. -/
theorem saddlePoint_eq_of_boltzmannMean_eq {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (h : boltzmannMean t = n) : t = saddlePoint n := by
  simp only [saddlePoint, hn, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_boltzmannMean_eq hn)).2 t ⟨ht, h⟩

/-- As `n → ∞`, `saddlePoint n → 0⁺`. -/
theorem tendsto_saddlePoint_zero : Tendsto saddlePoint atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := Real.pi)).div_atTop (Real.tendsto_sqrt_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) tendsto_natCast_atTop_atTop)))
      (eventually_atTop.mpr ⟨1, fun _ hn ↦ (saddlePoint_pos hn).le⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ saddlePoint_pos hn⟩)
  have hpos := saddlePoint_pos hn; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle := (boltzmannMean_bounds hpos).2; rw [boltzmannMean_saddlePoint hn] at hle
  have := Real.sqrt_le_sqrt (show saddlePoint n ^ 2 ≤ Real.pi ^ 2 / (6 * (n : ℝ)) by
    rw [le_div_iff₀ (by positivity)]; linarith)
  rwa [Real.sqrt_sq hpos.le, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le] at this

/-- Saddle-point asymptotic equivalence: `saddlePoint n ~ π / √(6n)` as `n → ∞`. -/
theorem isEquivalent_saddlePoint :
    saddlePoint ~[atTop] (fun n : ℕ ↦ Real.pi / Real.sqrt (6 * (n : ℝ))) := by
  rw [isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (_root_.div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'⟩)]
  have h2 :=
    (tendsto_sq_mul_boltzmannMean.comp tendsto_saddlePoint_zero).const_mul (6 / Real.pi ^ 2)
  rw [show (6 / Real.pi ^ 2) * (Real.pi ^ 2 / 6) = 1 by
    have := (sq_pos_of_pos Real.pi_pos).ne'; field_simp] at h2
  have hlim : Tendsto (fun n : ℕ ↦
      Real.sqrt (6 / Real.pi ^ 2 * (saddlePoint n ^ 2 * boltzmannMean (saddlePoint n))))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h2
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  simp only [Pi.div_apply, boltzmannMean_saddlePoint hn]
  have hpos := saddlePoint_pos hn; have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_div_eq_mul_div, ← Real.sqrt_sq hpos.le, ← Real.sqrt_sq Real.pi_pos.le,
    ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_div (by positivity),
    Real.sqrt_sq hpos.le, Real.sqrt_sq Real.pi_pos.le]
  congr 1; ring

/-! ### Quantitative Trigonometric Lower Bound -/

private lemma sum_one_sub_cos_ge_cube {M : ℕ} {ψ : ℝ} (hψ0 : 0 ≤ ψ)
    (hMψ : (M : ℝ) * ψ ≤ Real.pi) :
    2 / (3 * Real.pi ^ 2) * ((M : ℝ) ^ 3 * ψ ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 M, (1 - Real.cos ((k : ℝ) * ψ)) := by
  have hcube : ∀ m : ℕ, (m : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      push_cast; nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
  refine ((show 2 / (3 * Real.pi ^ 2) * ((M : ℝ) ^ 3 * ψ ^ 2) =
      (2 / Real.pi ^ 2 * ψ ^ 2) * ((M : ℝ) ^ 3 / 3) by ring).trans_le
    (mul_le_mul_of_nonneg_left (hcube M) (by positivity))).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkψ : (k : ℝ) * ψ ≤ Real.pi :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) hψ0).trans hMψ
  have hsin : (k : ℝ) * ψ / Real.pi ≤ Real.sin ((k : ℝ) * ψ / 2) := by
    have := Real.mul_le_sin (x := (k : ℝ) * ψ / 2) (by positivity) (by linarith)
    linarith [show 2 / Real.pi * ((k : ℝ) * ψ / 2) = (k : ℝ) * ψ / Real.pi by ring]
  have hsq : ((k : ℝ) * ψ) ^ 2 / Real.pi ^ 2 ≤ Real.sin ((k : ℝ) * ψ / 2) ^ 2 := by
    simpa [div_pow] using pow_le_pow_left₀ (by positivity) hsin 2
  have hcos := Real.cos_two_mul' ((k : ℝ) * ψ / 2)
  rw [show 2 * ((k : ℝ) * ψ / 2) = (k : ℝ) * ψ by ring] at hcos
  have h1 : 2 / Real.pi ^ 2 * ψ ^ 2 * (k : ℝ) ^ 2 = 2 * (((k : ℝ) * ψ) ^ 2 / Real.pi ^ 2) := by
    ring
  nlinarith [Real.sin_sq_add_cos_sq ((k : ℝ) * ψ / 2)]

private lemma norm_sum_exp_I_mul_le {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) (K : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 K, Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ))‖ ≤ Real.pi / θ := by
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hsum_eq : ∑ k ∈ Finset.Icc 1 K, Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ)) =
      z * ∑ j ∈ Finset.range K, z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun _ hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ ha _ hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩) fun k hk ↦ ?_
    simp only [z, ← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1
    have hk1 : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1
    push_cast; linear_combination Complex.I * (θ : ℂ) * hk1.symm
  have hz_norm : ‖z‖ = 1 := by simp only [z, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hdiff : ‖z - 1‖ = 2 * Real.sin (θ / 2) := by
    dsimp only [z]; rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg (by positivity)]
  have hz_ne : z ≠ 1 := fun h ↦ by
    have h0 : ‖z - 1‖ = 0 := by rw [h, sub_self, norm_zero]
    linarith [hdiff, h0]
  rw [hsum_eq, geom_sum_eq hz_ne, norm_mul, hz_norm, one_mul, norm_div, hdiff]
  have hden : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  have hle : ‖z ^ K - 1‖ / (2 * Real.sin (θ / 2)) ≤ 2 / (2 * (θ / Real.pi)) :=
    div_le_div₀ (by positivity)
      ((norm_sub_le _ _).trans_eq (by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num))
      (by positivity) (by linarith)
  exact hle.trans_eq (by field_simp)

/-- Uniform trigonometric lower bound: there exists an absolute constant `c > 0` such that for
every integer `K ≥ 1` and every `|θ| ≤ π`,
`∑_{k=1}^K (1 - cos(k θ)) ≥ c · min(K³ θ², K)`. -/
theorem exists_pos_le_sum_one_sub_cos :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ), 1 ≤ K → ∀ θ : ℝ, |θ| ≤ Real.pi →
      c * min ((K : ℝ) ^ 3 * θ ^ 2) (K : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 K, (1 - Real.cos ((k : ℝ) * θ)) := by
  refine ⟨2 / 81, by norm_num, fun K hK θ hθ ↦ ?_⟩
  let S := Finset.Icc 1 K
  suffices ∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ Real.pi →
      (2 / 81 : ℝ) * min ((K : ℝ) ^ 3 * ψ ^ 2) (K : ℝ) ≤ ∑ k ∈ S, (1 - Real.cos ((k : ℝ) * ψ)) by
    have h := this |θ| (abs_nonneg θ) hθ; rw [sq_abs] at h
    refine h.trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
  intro ψ hψ0 hψpi
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  by_cases h1 : ψ ≤ Real.pi / K
  · have hc1 : (2 / 81 : ℝ) ≤ 2 / (3 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_pos, Real.pi_lt_four]
    exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hc1 (by positivity))).trans
      (sum_one_sub_cos_ge_cube hψ0 ((mul_le_mul_of_nonneg_left h1 hKpos.le).trans_eq
        (mul_div_cancel₀ Real.pi hKpos.ne')))
  · by_cases h2 : 4 / (K : ℝ) ≤ ψ
    · have hbound : ∑ k ∈ S, Real.cos ((k : ℝ) * ψ) ≤ Real.pi * K / 4 := by
        rw [show ∑ k ∈ S, Real.cos ((k : ℝ) * ψ) =
            (∑ k ∈ S, Complex.exp (Complex.I * ((k : ℝ) * ψ : ℝ))).re by
          rw [Complex.re_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]]
        exact ((Complex.re_le_norm _).trans
          (norm_sum_exp_I_mul_le (lt_of_lt_of_le (by positivity) h2) hψpi K)).trans
          ((div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2).trans_eq (by field_simp))
      have hsplit : ∑ k ∈ S, (1 - Real.cos ((k : ℝ) * ψ)) =
          (K : ℝ) - ∑ k ∈ S, Real.cos ((k : ℝ) * ψ) := by simp [S, Finset.sum_sub_distrib]
      have hmin := (mul_le_mul_of_nonneg_left (min_le_right ((K : ℝ) ^ 3 * ψ ^ 2) (K : ℝ))
        (by norm_num)).trans (mul_le_mul_of_nonneg_right
          (by linarith [Real.pi_lt_d2] : (2 / 81 : ℝ) ≤ 1 - Real.pi / 4) hKpos.le)
      linarith [hsplit, hbound]
    · push Not at h1 h2
      have hK2 : 2 ≤ K := by by_contra hlt; have : K = 1 := by omega
                             subst this; simp at h1; linarith
      let M : ℕ := K / 2
      have hM_ge : (K : ℝ) / 3 ≤ (M : ℝ) := by
        have : (K : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (show K ≤ 3 * M by omega)
        linarith
      have hM2 : (M : ℝ) ≤ (K : ℝ) / 2 := by
        have : 2 * (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.mul_div_le K 2
        linarith
      have hMψ : (M : ℝ) * ψ ≤ Real.pi := by
        have := mul_le_mul hM2 h2.le hψ0 (by positivity)
        have : ((K : ℝ) / 2) * (4 / (K : ℝ)) = 2 := by field_simp; ring
        linarith [Real.pi_gt_three]
      have hM3 : (K : ℝ) ^ 3 / 27 ≤ (M : ℝ) ^ 3 := by
        linarith [pow_le_pow_left₀ (by positivity) hM_ge 3,
          show ((K : ℝ) / 3) ^ 3 = (K : ℝ) ^ 3 / 27 by ring]
      exact (((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq
        (show (2 / 81 : ℝ) * (K : ℝ) =
          2 / (3 * Real.pi ^ 2) * ((K : ℝ) ^ 3 / 27 * (Real.pi / (K : ℝ)) ^ 2) by
            have := Real.pi_pos.ne'; have := hKpos.ne'; field_simp; ring)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hM3 (pow_le_pow_left₀ (by positivity) h1.le 2)
          (by positivity) (by positivity)) (by positivity))).trans
        ((sum_one_sub_cos_ge_cube hψ0 hMψ).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self K 2)) fun _ _ _ ↦
              sub_nonneg.mpr (Real.cos_le_one _)))

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `saddlePoint 1` is a strictly positive solution to
`boltzmannMean t = 1`, and `boltzmannVar 1` is strictly positive. -/
theorem saddlePoint_nonvacuity_witness :
    0 < saddlePoint 1 ∧ boltzmannMean (saddlePoint 1) = 1 ∧ 0 < boltzmannVar 1 := by
  have hvar : 0 < boltzmannVar 1 :=
    (summable_boltzmannVar zero_lt_one).tsum_pos (fun _ ↦ by positivity) 0 <|
      _root_.div_pos (mul_pos (by positivity) (Real.exp_pos _))
        (sq_pos_of_pos (sub_pos.mpr
          (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) * (((0 : ℕ) : ℝ) + 1) < 0))))
  exact ⟨saddlePoint_pos zero_lt_one, by simpa using boltzmannMean_saddlePoint zero_lt_one, hvar⟩

end Nat.Partition
