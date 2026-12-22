/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.Distributions.OrderStatistic.QuantileApproximation
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Asymptotic `L²` Quantile Inner-Product Limit for Order Statistics

This module establishes the asymptotic `L²` quantile inner-product limit for two independent
i.i.d. samples of square-integrable real random variables:

For two square-integrable Borel probability measures `μ_a` and `μ_b` on `ℝ`, the mean square of the
normalized empirical quantile inner product `N⁻¹ ∑_{k=0}^{N-1} X_{(k)} Y_{(k)}` converges as
`N → ∞` to `(∫ u in Ioo 0 1, μ_a.quantile u * μ_b.quantile u)²` (and to `(E[X²])²` when
`μ_a = μ_b`).

## Main declarations

* `ProbabilityTheory.tendsto_integral_sq_orderStatistic_inner_prod`: asymptotic `L²` quantile
  inner-product limit for two independent i.i.d. samples.
* `ProbabilityTheory.tendsto_integral_sq_orderStatistic_inner_prod_self`: self-sample
  specialization yielding `(E[X²])²`.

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

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num
  exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm

private lemma sq_integral_mul_Ioo_le {φ ψ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hψ : MemLp ψ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (∫ u in Set.Ioo (0 : ℝ) 1, φ u * ψ u) ^ 2 ≤
      (∫ u in Set.Ioo (0 : ℝ) 1, φ u ^ 2) * (∫ u in Set.Ioo (0 : ℝ) 1, ψ u ^ 2) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let A : ℝ := ∫ u, φ u ^ 2 ∂ν
  let B : ℝ := ∫ u, ψ u ^ 2 ∂ν
  let C : ℝ := ∫ u, φ u * ψ u ∂ν
  have hA_int : Integrable (fun u ↦ φ u ^ 2) ν := hφ.integrable_sq
  have hB_int : Integrable (fun u ↦ ψ u ^ 2) ν := hψ.integrable_sq
  have hC_int : Integrable (fun u ↦ φ u * ψ u) ν := hφ.integrable_mul hψ
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hnn : 0 ≤ ∫ u, (t * φ u - ψ u) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : (fun u ↦ (t * φ u - ψ u) ^ 2) =
        fun u ↦ (t ^ 2 * φ u ^ 2 - 2 * t * (φ u * ψ u)) + ψ u ^ 2 := by ext u; ring
    have h1 : Integrable (fun u ↦ t ^ 2 * φ u ^ 2 - 2 * t * (φ u * ψ u)) ν :=
      (hA_int.const_mul (t ^ 2)).sub (hC_int.const_mul (2 * t))
    rw [hsub, integral_add h1 hB_int,
      integral_sub (hA_int.const_mul (t ^ 2)) (hC_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hAz : A = 0
  · by_cases hCz : C = 0
    · change C ^ 2 ≤ A * B; rw [hCz, hAz]; norm_num
    · exfalso
      have hq := hquad ((B + 1) / (2 * C))
      rw [hAz, mul_zero, zero_sub] at hq
      have hcancel : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
  · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
    have hq := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp; ring
    rw [hsimp, le_div_iff₀ hAp, zero_mul] at hq
    linarith

private lemma abs_integral_Ioo_sub_riemannSum_le {h : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ x y, |h x - h y| ≤ L * |x - y|) {N : ℕ} (hN : 0 < N) :
    |(∫ u in Set.Ioo (0 : ℝ) 1, h u) -
        (N : ℝ)⁻¹ * ∑ k : Fin N, h (((k : ℝ) + 1) / ((N : ℝ) + 1))| ≤ L / (N : ℝ) := by
  have hcont : Continuous h := continuous_of_lipschitz_bound hL hh
  have hint_01 : ∫ u in Set.Ioo (0 : ℝ) 1, h u = ∫ u in (0 : ℝ)..1, h u := by
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hsplit : ∑ k ∈ Finset.range N, ∫ u in a k..a (k + 1), h u = ∫ u in (0 : ℝ)..1, h u := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := a) (n := N) (f := h) (μ := volume) fun k _ ↦ hcont.intervalIntegrable _ _
    have ha0 : a 0 = 0 := by simp [a]
    have haN : a N = 1 := by simp [a, hN.ne']
    rwa [ha0, haN] at hsum
  let c : ℕ → ℝ := fun k ↦ h (((k : ℝ) + 1) / ((N : ℝ) + 1))
  have hconst_sum :
      (N : ℝ)⁻¹ * ∑ k : Fin N, h (((k : ℝ) + 1) / ((N : ℝ) + 1)) =
        ∑ k ∈ Finset.range N, ∫ _ in a k..a (k + 1), c k := by
    have hrew : ∑ k : Fin N, h (((k : ℝ) + 1) / ((N : ℝ) + 1)) = ∑ k ∈ Finset.range N, c k := by
      simpa [c] using Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ c k) N
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const]
    have hlen : a (k + 1) - a k = (N : ℝ)⁻¹ := by
      simp only [a, Nat.cast_add, Nat.cast_one]; field_simp; ring
    rw [hlen, smul_eq_mul, mul_comm]
  rw [hint_01, ← hsplit, hconst_sum, ← Finset.sum_sub_distrib]
  have hterm (k : ℕ) (hk : k ∈ Finset.range N) :
      |∫ u in a k..a (k + 1), (h u - c k)| ≤ (L / (N : ℝ)) * (N : ℝ)⁻¹ := by
    rw [Finset.mem_range] at hk
    have hkR : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hak : a k ≤ a (k + 1) := by dsimp [a]; gcongr; exact Nat.le_succ k
    have ha_len : a (k + 1) - a k = (N : ℝ)⁻¹ := by
      simp only [a, Nat.cast_add, Nat.cast_one]; field_simp; ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (C := L / (N : ℝ)) (f := fun u ↦ h u - c k) fun u hu ↦ by
      rw [Set.uIoc_of_le hak] at hu
      have hmid1 : a k ≤ ((k : ℝ) + 1) / ((N : ℝ) + 1) := by
        dsimp [a]; rw [div_le_div_iff₀ hNR (by positivity)]; nlinarith
      have hmid2 : ((k : ℝ) + 1) / ((N : ℝ) + 1) ≤ a (k + 1) := by
        dsimp [a]; rw [div_le_div_iff₀ (by positivity) hNR]; push_cast; nlinarith
      have hdist : |u - ((k : ℝ) + 1) / ((N : ℝ) + 1)| ≤ (N : ℝ)⁻¹ :=
        abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      rw [Real.norm_eq_abs]
      calc |h u - c k| ≤ L * |u - ((k : ℝ) + 1) / ((N : ℝ) + 1)| :=
            hh u (((k : ℝ) + 1) / ((N : ℝ) + 1))
        _ ≤ L * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hdist hL
        _ = L / (N : ℝ) := by ring
    simpa [Real.norm_eq_abs, ha_len, abs_of_pos (inv_pos.mpr hNR)] using hle
  have hsub_eq (k : ℕ) :
      (∫ u in a k..a (k + 1), h u) - ∫ _ in a k..a (k + 1), c k =
        ∫ u in a k..a (k + 1), (h u - c k) :=
    (intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const).symm
  simp_rw [hsub_eq]
  calc |∑ k ∈ Finset.range N, ∫ u in a k..a (k + 1), (h u - c k)| ≤
        ∑ k ∈ Finset.range N, |∫ u in a k..a (k + 1), (h u - c k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range N, (L / (N : ℝ)) * (N : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = L / (N : ℝ) := by
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

private def orderInnerProd (N : ℕ) (φ ψ : ℝ → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, φ (TauCeti.orderStatistic k p.1) * ψ (TauCeti.orderStatistic k p.2)

private lemma measurable_orderInnerProd {N : ℕ} {φ ψ : ℝ → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) :
    Measurable (orderInnerProd N φ ψ) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    ((hφ.comp (TauCeti.measurable_orderStatistic k)).comp measurable_fst).mul
      ((hψ.comp (TauCeti.measurable_orderStatistic k)).comp measurable_snd))

private lemma orderInnerProd_sq_le {N : ℕ} (φ ψ : ℝ → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    (orderInnerProd N φ ψ p) ^ 2 ≤
      ((N : ℝ)⁻¹ * ∑ i : Fin N, φ (p.1 i) ^ 2) *
        ((N : ℝ)⁻¹ * ∑ j : Fin N, ψ (p.2 j) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun k ↦ φ (TauCeti.orderStatistic k p.1)) (fun k ↦ ψ (TauCeti.orderStatistic k p.2))
  rw [sum_comp_orderStatistic N (fun t ↦ φ t ^ 2) p.1,
    sum_comp_orderStatistic N (fun t ↦ ψ t ^ 2) p.2] at hcs
  rw [orderInnerProd, mul_pow]
  exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg ((N : ℝ)⁻¹))).trans_eq (by ring)

private lemma memLp_orderInnerProd_two {N : ℕ} {φ ψ : ℝ → ℝ}
    (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ : MemLp φ 2 (TauCeti.Probability.uniformMeasure 0 1))
    (hψ : MemLp ψ 2 (TauCeti.Probability.uniformMeasure 0 1)) :
    MemLp (orderInnerProd N φ ψ) 2
      ((Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let UN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ U
  have hA_int : Integrable (fun u : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (u i) ^ 2) UN :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_eval (μ := fun _ : Fin N ↦ U) hφ.integrable_sq).const_mul _
  have hB_int : Integrable (fun v : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, ψ (v j) ^ 2) UN :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_comp_eval (μ := fun _ : Fin N ↦ U) hψ.integrable_sq).const_mul _
  rw [memLp_two_iff_integrable_sq (measurable_orderInnerProd hφm hψm).aestronglyMeasurable]
  refine (hA_int.mul_prod hB_int).mono'
    ((measurable_orderInnerProd hφm hψm).pow_const 2).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact orderInnerProd_sq_le φ ψ p

private lemma integral_sq_orderInnerProd_le {N : ℕ} (hN : 0 < N) {φ ψ : ℝ → ℝ}
    (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ : MemLp φ 2 (TauCeti.Probability.uniformMeasure 0 1))
    (hψ : MemLp ψ 2 (TauCeti.Probability.uniformMeasure 0 1)) :
    ∫ p, (orderInnerProd N φ ψ p) ^ 2
      ∂((Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)) ≤
      (∫ u in Set.Ioo (0 : ℝ) 1, φ u ^ 2) * (∫ u in Set.Ioo (0 : ℝ) 1, ψ u ^ 2) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let UN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ U
  let A : (Fin N → ℝ) → ℝ := fun u ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (u i) ^ 2
  let B : (Fin N → ℝ) → ℝ := fun v ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, ψ (v j) ^ 2
  have hA_int : Integrable A UN :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_eval (μ := fun _ : Fin N ↦ U) hφ.integrable_sq).const_mul _
  have hB_int : Integrable B UN :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_comp_eval (μ := fun _ : Fin N ↦ U) hψ.integrable_sq).const_mul _
  have hmono : ∫ p, (orderInnerProd N φ ψ p) ^ 2 ∂(UN.prod UN) ≤
      ∫ p, A p.1 * B p.2 ∂(UN.prod UN) :=
    integral_mono (memLp_orderInnerProd_two hφm hψm hφ hψ).integrable_sq
      (hA_int.mul_prod hB_int) (orderInnerProd_sq_le φ ψ)
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hev_a (i : Fin N) : ∫ u : Fin N → ℝ, φ (u i) ^ 2 ∂UN = ∫ x, φ x ^ 2 ∂U :=
    integral_comp_eval (μ := fun _ : Fin N ↦ U) (hφm.pow_const 2).aestronglyMeasurable
  have hev_b (j : Fin N) : ∫ v : Fin N → ℝ, ψ (v j) ^ 2 ∂UN = ∫ x, ψ x ^ 2 ∂U :=
    integral_comp_eval (μ := fun _ : Fin N ↦ U) (hψm.pow_const 2).aestronglyMeasurable
  have hA_eq : ∫ u, A u ∂UN = ∫ u in Set.Ioo (0 : ℝ) 1, φ u ^ 2 := by
    dsimp only [A]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
        integrable_comp_eval (μ := fun _ : Fin N ↦ U) hφ.integrable_sq,
      Finset.sum_congr rfl fun i _ ↦ hev_a i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hNR, one_mul]
    dsimp only [U]
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  have hB_eq : ∫ v, B v ∂UN = ∫ u in Set.Ioo (0 : ℝ) 1, ψ u ^ 2 := by
    dsimp only [B]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
        integrable_comp_eval (μ := fun _ : Fin N ↦ U) hψ.integrable_sq,
      Finset.sum_congr rfl fun j _ ↦ hev_b j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hNR, one_mul]
    dsimp only [U]
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  rw [integral_prod_mul, hA_eq, hB_eq] at hmono
  exact hmono

private lemma integral_sq_orderStatistic_inner_prod_eq_uniform {N : ℕ} {μ_a μ_b : Measure ℝ}
    [IsProbabilityMeasure μ_a] [IsProbabilityMeasure μ_b] :
    ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
        (((N : ℝ)⁻¹ * ∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2)
          ^ 2)
        ∂((Measure.pi fun _ : Fin N ↦ μ_a).prod (Measure.pi fun _ : Fin N ↦ μ_b)) =
      ∫ q, (orderInnerProd N μ_a.quantile μ_b.quantile q) ^ 2
        ∂((Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1).prod
          (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let UN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ U
  let Φa : (Fin N → ℝ) → Fin N → ℝ := fun u i ↦ μ_a.quantile (u i)
  let Φb : (Fin N → ℝ) → Fin N → ℝ := fun v i ↦ μ_b.quantile (v i)
  have hΦa_meas : Measurable Φa :=
    measurable_pi_iff.mpr fun i ↦ μ_a.measurable_quantile.comp (measurable_pi_apply i)
  have hΦb_meas : Measurable Φb :=
    measurable_pi_iff.mpr fun i ↦ μ_b.measurable_quantile.comp (measurable_pi_apply i)
  have hqa : U.map μ_a.quantile = μ_a := by
    dsimp only [U]
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact μ_a.map_quantile_volume_Ioo
  have hqb : U.map μ_b.quantile = μ_b := by
    dsimp only [U]
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact μ_b.map_quantile_volume_Ioo
  have hmap_a : UN.map Φa = Measure.pi fun _ : Fin N ↦ μ_a := by
    dsimp only [UN, Φa]; rw [Measure.pi_map_pi fun _ ↦ μ_a.measurable_quantile.aemeasurable, hqa]
  have hmap_b : UN.map Φb = Measure.pi fun _ : Fin N ↦ μ_b := by
    dsimp only [UN, Φb]; rw [Measure.pi_map_pi fun _ ↦ μ_b.measurable_quantile.aemeasurable, hqb]
  have hprod_map :
      (UN.prod UN).map (Prod.map Φa Φb) =
        (Measure.pi fun _ : Fin N ↦ μ_a).prod (Measure.pi fun _ : Fin N ↦ μ_b) := by
    rw [← Measure.map_prod_map _ _ hΦa_meas hΦb_meas, hmap_a, hmap_b]
  have hF_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ((N : ℝ)⁻¹ *
        ∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2) ^ 2) :=
    (measurable_orderInnerProd measurable_id measurable_id).pow_const 2
  rw [← hprod_map,
    integral_map (hΦa_meas.prodMap hΦb_meas).aemeasurable hF_meas.aestronglyMeasurable]
  have hmemU : ∀ᵐ t ∂U, t ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [U]; rw [uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have hmemUN : ∀ᵐ u ∂UN, ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually hmemU
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_fst (μ := UN) (ν := UN)).quasiMeasurePreserving.ae hmemUN,
    (measurePreserving_snd (μ := UN) (ν := UN)).quasiMeasurePreserving.ae hmemUN]
    with q hq1 hq2
  simp only [orderInnerProd]; congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Φa, Φb]
  change TauCeti.orderStatistic k (μ_a.quantile ∘ q.1) *
      TauCeti.orderStatistic k (μ_b.quantile ∘ q.2) =
    μ_a.quantile (TauCeti.orderStatistic k q.1) * μ_b.quantile (TauCeti.orderStatistic k q.2)
  rw [TauCeti.orderStatistic_comp_of_monotoneOn μ_a.quantile μ_a.monotoneOn_quantile hq1 k,
    TauCeti.orderStatistic_comp_of_monotoneOn μ_b.quantile μ_b.monotoneOn_quantile hq2 k]

private lemma integral_mean_sq_orderStatistic_sub_uniformMeasure {N : ℕ}
    {f : ℝ → ℝ} {M L : ℝ} (hL : 0 ≤ L) (hf_bdd : ∀ x, |f x| ≤ M)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    Integrable (fun u : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
        (f (TauCeti.orderStatistic k u) - f (((k : ℝ) + 1) / ((N : ℝ) + 1))) ^ 2)
      (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1) ∧
    ∫ u : Fin N → ℝ, (N : ℝ)⁻¹ * ∑ k : Fin N,
        (f (TauCeti.orderStatistic k u) - f (((k : ℝ) + 1) / ((N : ℝ) + 1))) ^ 2
      ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
      L ^ 2 / (4 * ((N : ℝ) + 2)) := by
  let UN := Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1
  let t (k : Fin N) : ℝ := ((k : ℝ) + 1) / ((N : ℝ) + 1)
  have hf_m : Measurable f := (continuous_of_lipschitz_bound hL hf_lip).measurable
  have hdf (k : Fin N) :
      Integrable (fun u ↦ (f (TauCeti.orderStatistic k u) - f (t k)) ^ 2) UN :=
    (MemLp.of_bound ((hf_m.comp (TauCeti.measurable_orderStatistic k)).sub
      measurable_const).aestronglyMeasurable (2 * M) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub (f (TauCeti.orderStatistic k u)) (f (t k))).trans
        ((add_le_add (hf_bdd _) (hf_bdd _)).trans_eq (by ring)))).integrable_sq
  refine ⟨(integrable_finsetSum Finset.univ fun k _ ↦ hdf k).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hdf k]
  by_cases hN0 : N = 0
  · subst hN0
    simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, zero_add]
    positivity
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    calc (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ u, (f (TauCeti.orderStatistic k u) - f (t k)) ^ 2 ∂UN ≤
          (N : ℝ)⁻¹ * ∑ _ : Fin N, (L ^ 2 / (4 * ((N : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          integral_sq_comp_orderStatistic_sub_uniformMeasure k hL hf_lip)
          (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = L ^ 2 / (4 * ((N : ℝ) + 2)) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]; field_simp

private lemma integral_sq_orderInnerProd_lipschitz_sub_riemann_le {N : ℕ} (hN : 0 < N)
    {f g : ℝ → ℝ} {Ma Mb La Lb : ℝ} (hLa : 0 ≤ La) (hLb : 0 ≤ Lb)
    (hf_bdd : ∀ x, |f x| ≤ Ma) (hg_bdd : ∀ x, |g x| ≤ Mb)
    (hf_lip : ∀ x y, |f x - f y| ≤ La * |x - y|) (hg_lip : ∀ x y, |g x - g y| ≤ Lb * |x - y|) :
    ∫ q, (orderInnerProd N f g q -
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          f (((k : ℝ) + 1) / ((N : ℝ) + 1)) * g (((k : ℝ) + 1) / ((N : ℝ) + 1))) ^ 2
      ∂((Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)) ≤
      (2 * Mb ^ 2 * La ^ 2 + 2 * Ma ^ 2 * Lb ^ 2) / (4 * ((N : ℝ) + 2)) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let UN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ U
  let PN := UN.prod UN
  let t : Fin N → ℝ := fun k ↦ ((k : ℝ) + 1) / ((N : ℝ) + 1)
  let RN : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, f (t k) * g (t k)
  let Df : (Fin N → ℝ) → ℝ :=
    fun u ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, (f (TauCeti.orderStatistic k u) - f (t k)) ^ 2
  let Dg : (Fin N → ℝ) → ℝ :=
    fun v ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, (g (TauCeti.orderStatistic k v) - g (t k)) ^ 2
  have hf_m : Measurable f := (continuous_of_lipschitz_bound hLa hf_lip).measurable
  have hg_m : Measurable g := (continuous_of_lipschitz_bound hLb hg_lip).measurable
  have hf_U : MemLp f 2 U := MemLp.of_bound hf_m.aestronglyMeasurable Ma
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hg_U : MemLp g 2 U := MemLp.of_bound hg_m.aestronglyMeasurable Mb
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd x)
  obtain ⟨hDf_int, hDf_le⟩ := integral_mean_sq_orderStatistic_sub_uniformMeasure (N := N)
    hLa hf_bdd hf_lip
  obtain ⟨hDg_int, hDg_le⟩ := integral_mean_sq_orderStatistic_sub_uniformMeasure (N := N)
    hLb hg_bdd hg_lip
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpt (q : (Fin N → ℝ) × (Fin N → ℝ)) :
      (orderInnerProd N f g q - RN) ^ 2 ≤ 2 * Mb ^ 2 * Df q.1 + 2 * Ma ^ 2 * Dg q.2 := by
    have hde : orderInnerProd N f g q - RN =
        (N : ℝ)⁻¹ * ∑ k : Fin N, (f (TauCeti.orderStatistic k q.1) - f (t k)) *
          g (TauCeti.orderStatistic k q.2) +
        (N : ℝ)⁻¹ * ∑ k : Fin N, f (t k) * (g (TauCeti.orderStatistic k q.2) - g (t k)) := by
      simp only [orderInnerProd, RN, t, ← mul_sub, ← Finset.sum_sub_distrib,
        ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hcs1 :
        ((N : ℝ)⁻¹ * ∑ k : Fin N, (f (TauCeti.orderStatistic k q.1) - f (t k)) *
          g (TauCeti.orderStatistic k q.2)) ^ 2 ≤ Mb ^ 2 * Df q.1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun k ↦ f (TauCeti.orderStatistic k q.1) - f (t k))
        (fun k ↦ g (TauCeti.orderStatistic k q.2))
      have hgsum : ∑ k : Fin N, g (TauCeti.orderStatistic k q.2) ^ 2 ≤ (N : ℝ) * Mb ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hg_bdd _) 2)).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      have h1 := hcs.trans
        (mul_le_mul_of_nonneg_left hgsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [mul_pow]
      calc ((N : ℝ)⁻¹) ^ 2 * (∑ k : Fin N, (f (TauCeti.orderStatistic k q.1) - f (t k)) *
            g (TauCeti.orderStatistic k q.2)) ^ 2 ≤
            ((N : ℝ)⁻¹) ^ 2 *
              ((∑ k : Fin N, (f (TauCeti.orderStatistic k q.1) - f (t k)) ^ 2) *
                ((N : ℝ) * Mb ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = Mb ^ 2 * Df q.1 := by dsimp only [Df, t]; field_simp
    have hcs2 :
        ((N : ℝ)⁻¹ * ∑ k : Fin N, f (t k) * (g (TauCeti.orderStatistic k q.2) - g (t k))) ^ 2 ≤
          Ma ^ 2 * Dg q.2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun k ↦ f (t k)) (fun k ↦ g (TauCeti.orderStatistic k q.2) - g (t k))
      have hfsum : ∑ k : Fin N, f (t k) ^ 2 ≤ (N : ℝ) * Ma ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hf_bdd _) 2)).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      have h1 := hcs.trans
        (mul_le_mul_of_nonneg_right hfsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [mul_pow]
      calc ((N : ℝ)⁻¹) ^ 2 * (∑ k : Fin N, f (t k) *
            (g (TauCeti.orderStatistic k q.2) - g (t k))) ^ 2 ≤
            ((N : ℝ)⁻¹) ^ 2 *
              (((N : ℝ) * Ma ^ 2) *
                ∑ k : Fin N, (g (TauCeti.orderStatistic k q.2) - g (t k)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = Ma ^ 2 * Dg q.2 := by dsimp only [Dg, t]; field_simp
    rw [hde]
    nlinarith [sq_nonneg (((N : ℝ)⁻¹ * ∑ k : Fin N,
      (f (TauCeti.orderStatistic k q.1) - f (t k)) * g (TauCeti.orderStatistic k q.2)) -
      ((N : ℝ)⁻¹ * ∑ k : Fin N, f (t k) * (g (TauCeti.orderStatistic k q.2) - g (t k))))]
  have hL : Integrable (fun q ↦ (orderInnerProd N f g q - RN) ^ 2) PN :=
    ((memLp_orderInnerProd_two hf_m hg_m hf_U hg_U).sub (memLp_const RN)).integrable_sq
  have hR1 : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ 2 * Mb ^ 2 * Df q.1) PN :=
    (hDf_int.const_mul (2 * Mb ^ 2)).comp_fst UN
  have hR2 : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ 2 * Ma ^ 2 * Dg q.2) PN :=
    (hDg_int.const_mul (2 * Ma ^ 2)).comp_snd UN
  have hint_le : ∫ q, (orderInnerProd N f g q - RN) ^ 2 ∂PN ≤
      2 * Mb ^ 2 * (∫ u, Df u ∂UN) + 2 * Ma ^ 2 * (∫ v, Dg v ∂UN) := by
    have hR : Integrable (fun q ↦ 2 * Mb ^ 2 * Df q.1 + 2 * Ma ^ 2 * Dg q.2) PN := hR1.add hR2
    have h1 := integral_mono hL hR hpt
    rw [integral_add hR1 hR2, integral_prod _ hR1, integral_prod_symm _ hR2] at h1
    simpa [integral_const, probReal_univ, one_smul, integral_const_mul, mul_assoc] using h1
  calc ∫ q, (orderInnerProd N f g q - RN) ^ 2 ∂PN ≤
        2 * Mb ^ 2 * (La ^ 2 / (4 * ((N : ℝ) + 2))) +
          2 * Ma ^ 2 * (Lb ^ 2 / (4 * ((N : ℝ) + 2))) :=
      hint_le.trans (add_le_add (mul_le_mul_of_nonneg_left hDf_le (by positivity))
        (mul_le_mul_of_nonneg_left hDg_le (by positivity)))
    _ = (2 * Mb ^ 2 * La ^ 2 + 2 * Ma ^ 2 * Lb ^ 2) / (4 * ((N : ℝ) + 2)) := by ring

private lemma tendsto_l2_orderInnerProd_quantile {μ_a μ_b : Measure ℝ}
    [IsProbabilityMeasure μ_a] [IsProbabilityMeasure μ_b]
    (ha : MemLp id 2 μ_a) (hb : MemLp id 2 μ_b) :
    Tendsto
      (fun N : ℕ ↦
        ∫ q, (orderInnerProd N μ_a.quantile μ_b.quantile q -
            ∫ u in Set.Ioo (0 : ℝ) 1, μ_a.quantile u * μ_b.quantile u) ^ 2
          ∂((Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1).prod
            (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)))
      atTop (𝓝 0) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let qa := μ_a.quantile; let qb := μ_b.quantile
  let I : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, qa u * qb u
  have hqa_Ioo : MemLp qa 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := memLp_quantile_Ioo ha
  have hqb_Ioo : MemLp qb 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := memLp_quantile_Ioo hb
  have hqa_U : MemLp qa 2 U := by dsimp only [U]; rwa [uniformMeasure_zero_one_eq_restrict_Ioo]
  have hqb_U : MemLp qb 2 U := by dsimp only [U]; rwa [uniformMeasure_zero_one_eq_restrict_Ioo]
  let Nb2 : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, qb u ^ 2
  have hNb2 : 0 ≤ Nb2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_atTop]; intro δ hδ
  let δa : ℝ := δ / (64 * (Nb2 + 1))
  have hδa : 0 < δa := by positivity
  obtain ⟨f, Ma, La, hMa, hLa, _, hf_bdd, hf_lip, hf_err⟩ :=
    exists_monotone_bounded_lipschitz_l2_approx μ_a.monotoneOn_quantile hqa_Ioo hδa
  have hf_m : Measurable f := (continuous_of_lipschitz_bound hLa hf_lip).measurable
  have hf_Ioo : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound hf_m.aestronglyMeasurable Ma
      (.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hf_bdd u)
  have hf_U : MemLp f 2 U := by dsimp only [U]; rwa [uniformMeasure_zero_one_eq_restrict_Ioo]
  let Nf2 : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, f u ^ 2
  have hNf2 : 0 ≤ Nf2 := integral_nonneg fun _ ↦ sq_nonneg _
  let δb : ℝ := δ / (64 * (Nf2 + 1))
  have hδb : 0 < δb := by positivity
  obtain ⟨g, Mb, Lb, hMb, hLb, _, hg_bdd, hg_lip, hg_err⟩ :=
    exists_monotone_bounded_lipschitz_l2_approx μ_b.monotoneOn_quantile hqb_Ioo hδb
  have hg_m : Measurable g := (continuous_of_lipschitz_bound hLb hg_lip).measurable
  have hg_Ioo : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound hg_m.aestronglyMeasurable Mb
      (.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hg_bdd u)
  have hg_U : MemLp g 2 U := by dsimp only [U]; rwa [uniformMeasure_zero_one_eq_restrict_Ioo]
  let Lh : ℝ := Ma * Lb + Mb * La
  have hLh : 0 ≤ Lh := by positivity
  have hfg_lip (x y : ℝ) : |f x * g x - f y * g y| ≤ Lh * |x - y| := by
    rw [show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
    calc |f x * (g x - g y) + g y * (f x - f y)|
        ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |g y| * |f x - f y| := by rw [abs_mul, abs_mul]
      _ ≤ Ma * (Lb * |x - y|) + Mb * (La * |x - y|) :=
        add_le_add (mul_le_mul (hf_bdd x) (hg_lip x y) (abs_nonneg _) hMa)
          (mul_le_mul (hg_bdd y) (hf_lip x y) (abs_nonneg _) hMb)
      _ = Lh * |x - y| := by simp only [Lh]; ring
  let Ifg : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, f u * g u
  have hI_err : (Ifg - I) ^ 2 < δ / 16 := by
    have hfa : MemLp (fun u ↦ f u - qa u) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hf_Ioo.sub hqa_Ioo
    have hgb : MemLp (fun u ↦ g u - qb u) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hg_Ioo.sub hqb_Ioo
    have hdiff_eq : Ifg - I =
        (∫ u in Set.Ioo (0 : ℝ) 1, (f u - qa u) * qb u) +
          (∫ u in Set.Ioo (0 : ℝ) 1, f u * (g u - qb u)) := by
      have heq : (fun u ↦ f u * g u - qa u * qb u) =
          fun u ↦ (f u - qa u) * qb u + f u * (g u - qb u) := by ext u; ring
      have hsub_int : (∫ u in Set.Ioo (0 : ℝ) 1, f u * g u) -
            ∫ u in Set.Ioo (0 : ℝ) 1, qa u * qb u =
          ∫ u in Set.Ioo (0 : ℝ) 1, (f u * g u - qa u * qb u) :=
        (integral_sub (hf_Ioo.integrable_mul hg_Ioo) (hqa_Ioo.integrable_mul hqb_Ioo)).symm
      have hi_a : IntegrableOn (fun u ↦ (f u - qa u) * qb u) (Set.Ioo (0 : ℝ) 1) :=
        hfa.integrable_mul hqb_Ioo
      have hi_b : IntegrableOn (fun u ↦ f u * (g u - qb u)) (Set.Ioo (0 : ℝ) 1) :=
        hf_Ioo.integrable_mul hgb
      rw [hsub_int, heq]
      exact integral_add hi_a hi_b
    have hterm1 : (∫ u in Set.Ioo (0 : ℝ) 1, (f u - qa u) * qb u) ^ 2 < δ / 64 := by
      have hcs := sq_integral_mul_Ioo_le hfa hqb_Ioo
      have hsq' : ∫ u in Set.Ioo (0 : ℝ) 1, (f u - qa u) ^ 2 =
          ∫ u in Set.Ioo (0 : ℝ) 1, (qa u - f u) ^ 2 :=
        integral_congr_ae (.of_forall fun u ↦ by ring)
      rw [hsq'] at hcs
      calc (∫ u in Set.Ioo (0 : ℝ) 1, (f u - qa u) * qb u) ^ 2 ≤
            (∫ u in Set.Ioo (0 : ℝ) 1, (qa u - f u) ^ 2) * (Nb2 + 1) :=
          hcs.trans (mul_le_mul_of_nonneg_left (by linarith)
            (integral_nonneg fun _ ↦ sq_nonneg _))
        _ < δa * (Nb2 + 1) := mul_lt_mul_of_pos_right hf_err (by positivity)
        _ = δ / 64 := by simp only [δa]; field_simp
    have hterm2 : (∫ u in Set.Ioo (0 : ℝ) 1, f u * (g u - qb u)) ^ 2 < δ / 64 := by
      have hcs := sq_integral_mul_Ioo_le hf_Ioo hgb
      have hsq' : ∫ u in Set.Ioo (0 : ℝ) 1, (g u - qb u) ^ 2 =
          ∫ u in Set.Ioo (0 : ℝ) 1, (qb u - g u) ^ 2 :=
        integral_congr_ae (.of_forall fun u ↦ by ring)
      rw [hsq'] at hcs
      calc (∫ u in Set.Ioo (0 : ℝ) 1, f u * (g u - qb u)) ^ 2 ≤
            (Nf2 + 1) * ∫ u in Set.Ioo (0 : ℝ) 1, (qb u - g u) ^ 2 :=
          hcs.trans (mul_le_mul_of_nonneg_right (by linarith)
            (integral_nonneg fun _ ↦ sq_nonneg _))
        _ < (Nf2 + 1) * δb := mul_lt_mul_of_pos_left hg_err (by positivity)
        _ = δ / 64 := by simp only [δb]; field_simp
    rw [hdiff_eq]
    nlinarith [sq_nonneg ((∫ u in Set.Ioo (0 : ℝ) 1, (f u - qa u) * qb u) -
      (∫ u in Set.Ioo (0 : ℝ) 1, f u * (g u - qb u)))]
  let C : ℝ := 2 * Mb ^ 2 * La ^ 2 + 2 * Ma ^ 2 * Lb ^ 2 + 16 * Lh ^ 2
  have hC : 0 ≤ C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (32 * C / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hC_N : C / (N : ℝ) < δ / 32 := by
    have hgt : 32 * C / δ < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN0)
    rw [div_lt_iff₀ hδ] at hgt; rw [div_lt_div_iff₀ hNR (by norm_num)]; linarith
  let UN := Measure.pi fun _ : Fin N ↦ U; let PN := UN.prod UN
  let RN : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, f (((k : ℝ) + 1) / ((N : ℝ) + 1)) *
    g (((k : ℝ) + 1) / ((N : ℝ) + 1))
  have hS1_Lp : MemLp (orderInnerProd N (fun u ↦ qa u - f u) qb) 2 PN :=
    memLp_orderInnerProd_two (μ_a.measurable_quantile.sub hf_m) μ_b.measurable_quantile
      (hqa_U.sub hf_U) hqb_U
  have hS2_Lp : MemLp (orderInnerProd N f (fun u ↦ qb u - g u)) 2 PN :=
    memLp_orderInnerProd_two hf_m (μ_b.measurable_quantile.sub hg_m) hf_U (hqb_U.sub hg_U)
  have hSfg_Lp : MemLp (orderInnerProd N f g) 2 PN := memLp_orderInnerProd_two hf_m hg_m hf_U hg_U
  have hSqaqb_Lp : MemLp (orderInnerProd N qa qb) 2 PN :=
    memLp_orderInnerProd_two μ_a.measurable_quantile μ_b.measurable_quantile hqa_U hqb_U
  have hT1 : ∫ q, (orderInnerProd N (fun u ↦ qa u - f u) qb q) ^ 2 ∂PN < δ / 64 := by
    have hle := integral_sq_orderInnerProd_le hNpos (μ_a.measurable_quantile.sub hf_m)
      μ_b.measurable_quantile (hqa_U.sub hf_U) hqb_U
    calc ∫ q, (orderInnerProd N (fun u ↦ qa u - f u) qb q) ^ 2 ∂PN ≤
          (∫ u in Set.Ioo (0 : ℝ) 1, (qa u - f u) ^ 2) * (Nb2 + 1) :=
        hle.trans (mul_le_mul_of_nonneg_left (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
      _ < δa * (Nb2 + 1) := mul_lt_mul_of_pos_right hf_err (by positivity)
      _ = δ / 64 := by simp only [δa]; field_simp
  have hT2 : ∫ q, (orderInnerProd N f (fun u ↦ qb u - g u) q) ^ 2 ∂PN < δ / 64 := by
    have hle := integral_sq_orderInnerProd_le hNpos hf_m
      (μ_b.measurable_quantile.sub hg_m) hf_U (hqb_U.sub hg_U)
    calc ∫ q, (orderInnerProd N f (fun u ↦ qb u - g u) q) ^ 2 ∂PN ≤
          (Nf2 + 1) * ∫ u in Set.Ioo (0 : ℝ) 1, (qb u - g u) ^ 2 :=
        hle.trans (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
      _ < (Nf2 + 1) * δb := mul_lt_mul_of_pos_left hg_err (by positivity)
      _ = δ / 64 := by simp only [δb]; field_simp
  have hSfg_RN : ∫ q, (orderInnerProd N f g q - RN) ^ 2 ∂PN < δ / 32 := by
    have hlip_le := integral_sq_orderInnerProd_lipschitz_sub_riemann_le hNpos hLa hLb
      hf_bdd hg_bdd hf_lip hg_lip
    have hinvN : (4 * ((N : ℝ) + 2))⁻¹ ≤ (N : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hNR]; linarith
    calc ∫ q, (orderInnerProd N f g q - RN) ^ 2 ∂PN ≤
          (2 * Mb ^ 2 * La ^ 2 + 2 * Ma ^ 2 * Lb ^ 2) * (4 * ((N : ℝ) + 2))⁻¹ :=
        hlip_le.trans_eq (by ring)
      _ ≤ C * (N : ℝ)⁻¹ := mul_le_mul (by linarith [sq_nonneg Lh]) hinvN (by positivity) hC
      _ = C / (N : ℝ) := by ring
      _ < δ / 32 := hC_N
  have hRN_Ifg : (RN - Ifg) ^ 2 < δ / 32 := by
    have hriem := abs_integral_Ioo_sub_riemannSum_le hLh hfg_lip hNpos
    have hsq : (RN - Ifg) ^ 2 ≤ (Lh / (N : ℝ)) ^ 2 := by
      dsimp only [Ifg, RN]; rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hriem 2
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hpow : (Lh / (N : ℝ)) ^ 2 ≤ Lh ^ 2 / (N : ℝ) := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg Lh) hNR hNsq
    have hC16 : Lh ^ 2 / (N : ℝ) ≤ (C / 16) / (N : ℝ) := by
      gcongr; dsimp [C]
      linarith [mul_nonneg (sq_nonneg Mb) (sq_nonneg La),
        mul_nonneg (sq_nonneg Ma) (sq_nonneg Lb)]
    calc (RN - Ifg) ^ 2 ≤ (C / 16) / (N : ℝ) := hsq.trans (hpow.trans hC16)
      _ = (C / (N : ℝ)) / 16 := by ring
      _ < (δ / 32) / 16 := by gcongr
      _ ≤ δ / 32 := by linarith
  have hpt4 (q : (Fin N → ℝ) × (Fin N → ℝ)) :
      (orderInnerProd N qa qb q - I) ^ 2 ≤
        8 * (orderInnerProd N (fun u ↦ qa u - f u) qb q) ^ 2 +
          8 * (orderInnerProd N f (fun u ↦ qb u - g u) q) ^ 2 +
          4 * (orderInnerProd N f g q - RN) ^ 2 + 4 * ((RN - Ifg) ^ 2 + (Ifg - I) ^ 2) := by
    have hdecom : orderInnerProd N qa qb q - orderInnerProd N f g q =
        orderInnerProd N (fun u ↦ qa u - f u) qb q +
          orderInnerProd N f (fun u ↦ qb u - g u) q := by
      simp only [orderInnerProd, ← mul_sub, ← Finset.sum_sub_distrib,
        ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    set a1 := orderInnerProd N (fun u ↦ qa u - f u) qb q
    set a2 := orderInnerProd N f (fun u ↦ qb u - g u) q
    set b := orderInnerProd N f g q - RN; set c := RN - Ifg; set d := Ifg - I
    rw [show orderInnerProd N qa qb q - I = (a1 + a2) + b + c + d by linarith [hdecom]]
    nlinarith [sq_nonneg (a1 - a2), sq_nonneg ((a1 + a2) - b), sq_nonneg ((a1 + a2) - c),
      sq_nonneg ((a1 + a2) - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  have hi1 : Integrable (fun q ↦ 8 * orderInnerProd N (fun u ↦ qa u - f u) qb q ^ 2) PN :=
    hS1_Lp.integrable_sq.const_mul 8
  have hi2 : Integrable (fun q ↦ 8 * orderInnerProd N f (fun u ↦ qb u - g u) q ^ 2) PN :=
    hS2_Lp.integrable_sq.const_mul 8
  have hi3 : Integrable (fun q ↦ 4 * (orderInnerProd N f g q - RN) ^ 2) PN :=
    (hSfg_Lp.sub (memLp_const RN)).integrable_sq.const_mul 4
  have hi4 : Integrable (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦
      4 * ((RN - Ifg) ^ 2 + (Ifg - I) ^ 2)) PN := integrable_const _
  have hi12 : Integrable (fun q ↦ 8 * orderInnerProd N (fun u ↦ qa u - f u) qb q ^ 2 +
      8 * orderInnerProd N f (fun u ↦ qb u - g u) q ^ 2) PN := hi1.add hi2
  have hi123 : Integrable (fun q ↦ 8 * orderInnerProd N (fun u ↦ qa u - f u) qb q ^ 2 +
      8 * orderInnerProd N f (fun u ↦ qb u - g u) q ^ 2 +
      4 * (orderInnerProd N f g q - RN) ^ 2) PN := hi12.add hi3
  have hi1234 : Integrable (fun q ↦ 8 * orderInnerProd N (fun u ↦ qa u - f u) qb q ^ 2 +
      8 * orderInnerProd N f (fun u ↦ qb u - g u) q ^ 2 +
      4 * (orderInnerProd N f g q - RN) ^ 2 +
      4 * ((RN - Ifg) ^ 2 + (Ifg - I) ^ 2)) PN := hi123.add hi4
  have hint_all := integral_mono ((hSqaqb_Lp.sub (memLp_const I)).integrable_sq) hi1234 hpt4
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint_all
  have hnn : 0 ≤ ∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN :=
    integral_nonneg fun _ ↦ sq_nonneg _
  change dist (∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  dsimp only [Pi.sub_apply] at hint_all
  exact hint_all.trans_lt (by linarith)

/-- **Asymptotic `L²` quantile inner-product limit**: for two independent i.i.d. samples of size
`N` drawn from square-integrable probability laws `μ_a` and `μ_b`, the mean square of the
empirical quantile inner product `N⁻¹ ∑ k, X_{(k)} Y_{(k)}` converges as `N → ∞` to
`(∫ u in Ioo 0 1, μ_a.quantile u * μ_b.quantile u)²`. -/
theorem tendsto_integral_sq_orderStatistic_inner_prod {μ_a μ_b : Measure ℝ}
    [IsProbabilityMeasure μ_a] [IsProbabilityMeasure μ_b]
    (ha : MemLp id 2 μ_a) (hb : MemLp id 2 μ_b) :
    Tendsto
      (fun N : ℕ ↦
        ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          (((N : ℝ)⁻¹ *
            ∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2) ^ 2)
          ∂((Measure.pi fun _ : Fin N ↦ μ_a).prod (Measure.pi fun _ : Fin N ↦ μ_b)))
      atTop (𝓝 ((∫ u in Set.Ioo (0 : ℝ) 1, μ_a.quantile u * μ_b.quantile u) ^ 2)) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let qa := μ_a.quantile; let qb := μ_b.quantile
  let I : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, qa u * qb u
  have hqa_U : MemLp qa 2 U := by
    dsimp only [U]; rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact memLp_quantile_Ioo ha
  have hqb_U : MemLp qb 2 U := by
    dsimp only [U]; rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact memLp_quantile_Ioo hb
  have hL2 := tendsto_l2_orderInnerProd_quantile ha hb
  rw [Metric.tendsto_atTop] at hL2 ⊢; intro ε hε
  let η : ℝ := min (ε / 2) (ε ^ 2 / (16 * (I ^ 2 + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := hL2 η hη
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  let UN := Measure.pi fun _ : Fin N ↦ U; let PN := UN.prod UN
  have hS_Lp : MemLp (orderInnerProd N qa qb) 2 PN :=
    memLp_orderInnerProd_two μ_a.measurable_quantile μ_b.measurable_quantile hqa_U hqb_U
  have hSI_Lp : MemLp (fun q ↦ orderInnerProd N qa qb q - I) 2 PN := hS_Lp.sub (memLp_const I)
  have hdist_err : ∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN < η := by
    have hd := hN₀ N ((le_max_left _ _).trans hN)
    have hnn : 0 ≤ ∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN :=
      integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [PN, UN, U, qa, qb, I] at hnn ⊢
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  have hdiff_id :
      (∫ q, (orderInnerProd N qa qb q) ^ 2 ∂PN) - I ^ 2 =
        (∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN) +
          2 * I * ∫ q, (orderInnerProd N qa qb q - I) ∂PN := by
    have heq : (fun q ↦ (orderInnerProd N qa qb q) ^ 2 - I ^ 2) =
        fun q ↦ (orderInnerProd N qa qb q - I) ^ 2 + 2 * I * (orderInnerProd N qa qb q - I) := by
      ext q; ring
    have h1 : (∫ q, (orderInnerProd N qa qb q) ^ 2 ∂PN) - I ^ 2 =
        ∫ q, ((orderInnerProd N qa qb q) ^ 2 - I ^ 2) ∂PN := by
      rw [integral_sub hS_Lp.integrable_sq (integrable_const (I ^ 2)), integral_const]; simp
    rw [h1, heq, integral_add hSI_Lp.integrable_sq
      ((hSI_Lp.integrable one_le_two).const_mul (2 * I)), integral_const_mul]
  have hlin_sq :
      (∫ q, (orderInnerProd N qa qb q - I) ∂PN) ^ 2 ≤
        ∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN := by
    have hv := variance_nonneg (fun q ↦ orderInnerProd N qa qb q - I) PN
    rw [variance_eq_sub hSI_Lp] at hv; exact sub_nonneg.mp hv
  have hlin_abs : |2 * I * ∫ q, (orderInnerProd N qa qb q - I) ∂PN| < ε / 2 := by
    have hsq : (2 * I * ∫ q, (orderInnerProd N qa qb q - I) ∂PN) ^ 2 < (ε / 2) ^ 2 := by
      calc (2 * I * ∫ q, (orderInnerProd N qa qb q - I) ∂PN) ^ 2 =
            4 * I ^ 2 * (∫ q, (orderInnerProd N qa qb q - I) ∂PN) ^ 2 := by ring
        _ ≤ 4 * (I ^ 2 + 1) * ∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN := by
          have : 0 ≤ ∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN :=
            integral_nonneg fun _ ↦ sq_nonneg _
          nlinarith [hlin_sq]
        _ < 4 * (I ^ 2 + 1) * η := mul_lt_mul_of_pos_left hdist_err (by positivity)
        _ ≤ 4 * (I ^ 2 + 1) * (ε ^ 2 / (16 * (I ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (ε / 2) ^ 2 := by field_simp; ring
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (by positivity))
  rw [integral_sq_orderStatistic_inner_prod_eq_uniform, Real.dist_eq, hdiff_id]
  have h2 : ∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN < ε / 2 :=
    hdist_err.trans_le (min_le_left _ _)
  calc |(∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN) +
        2 * I * ∫ q, (orderInnerProd N qa qb q - I) ∂PN| ≤
        |∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN| +
          |2 * I * ∫ q, (orderInnerProd N qa qb q - I) ∂PN| := abs_add_le _ _
    _ = (∫ q, (orderInnerProd N qa qb q - I) ^ 2 ∂PN) +
          |2 * I * ∫ q, (orderInnerProd N qa qb q - I) ∂PN| := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    _ < ε / 2 + ε / 2 := add_lt_add h2 hlin_abs
    _ = ε := add_halves ε

/-- **Self-sample specialization**: when both independent i.i.d. samples are drawn from the same
square-integrable probability law `μ`, the asymptotic mean-square empirical quantile inner product
equals `(E[X²])²`. -/
theorem tendsto_integral_sq_orderStatistic_inner_prod_self {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    Tendsto
      (fun N : ℕ ↦
        ∫ p : (Fin N → ℝ) × (Fin N → ℝ),
          (((N : ℝ)⁻¹ *
            ∑ k : Fin N, TauCeti.orderStatistic k p.1 * TauCeti.orderStatistic k p.2) ^ 2)
          ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ μ)))
      atTop (𝓝 ((∫ x, x ^ 2 ∂μ) ^ 2)) := by
  have h := tendsto_integral_sq_orderStatistic_inner_prod hμ hμ
  have hmp := μ.measurePreserving_quantile
  have hsq :
      (fun u : ℝ ↦ μ.quantile u * μ.quantile u) = fun u ↦ (fun x : ℝ ↦ x ^ 2) (μ.quantile u) := by
    ext u; ring
  have heq : ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * μ.quantile u = ∫ x, x ^ 2 ∂μ := by
    rw [hsq, ← integral_map hmp.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hmp.map_eq]
  rwa [heq] at h

end ProbabilityTheory
