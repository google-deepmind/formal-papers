/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.BergmanCore

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$: Monomial Asymptotics and Kernel Powers

This module provides monomial norm asymptotics and reproducing-kernel Möbius test powers on the
normalized weighted Bergman spaces `Complex.NormalizedWeightedBergmanSpace p α`
($A_\alpha^p(\mathbb{D})$ for $0 < p < \infty$ and $-1 < \alpha$), re-exporting
`PaperLib.Analysis.Complex.WeightedBanach.BergmanCore` and
`PaperLib.Analysis.Complex.WeightedBanach.AreaMeasure`:

1. **Analytic monomials**: `NormalizedWeightedBergmanSpace.monomial`, nontriviality
   `instNontrivial`, uniform unit bound `norm_monomial_le_one`, and two-sided polynomial norm
   asymptotics `le_norm_monomial` and `norm_monomial_le` ($\|z^m\|_{A_\alpha^p} \asymp
   (m + 1)^{-(\alpha + 1)/p}$).
2. **Möbius kernel test powers**: `NormalizedWeightedBergmanSpace.kernelMoebiusPow`
2. **Möbius kernel test powers**: `NormalizedWeightedBergmanSpace.kernelMoebiusPow`
   ($f_a(z) \sigma_a(z)^k$ with $\gamma = (\alpha + 2)/p$) and uniform unit-ball membership
   `NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le`
   ($\|f_a \sigma_a^k\|_{A_\alpha^p} \le 1$).

## Main declarations

* `Complex.NormalizedWeightedBergmanSpace.monomial`,
  `Complex.NormalizedWeightedBergmanSpace.instNontrivial`,
  `Complex.NormalizedWeightedBergmanSpace.norm_monomial_le_one`,
  `Complex.NormalizedWeightedBergmanSpace.le_norm_monomial`,
  `Complex.NormalizedWeightedBergmanSpace.norm_monomial_le`.
* `Complex.NormalizedWeightedBergmanSpace.lintegral_diskKernelMoebiusPow_le_one`,
  `Complex.NormalizedWeightedBergmanSpace.kernelMoebiusPow`,
  `Complex.NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le`.

## References

* Aakriti Sharma, Ajay K. Sharma, *Compact and order bounded sum of weighted differentiation
  composition operators*, arXiv:2211.08845 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Uniformity

namespace Complex

namespace NormalizedWeightedBergmanSpace

private lemma one_sub_norm_sq_pos_berg {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [_root_.norm_nonneg z]

private lemma norm_rpow_inv_rpow_berg {p α : ℝ} (hp : 0 < p)
    (f : NormalizedWeightedBergmanSpace p α) : (‖f‖ ^ p) ^ (1 / p) = ‖f‖ := by
  rw [← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

/-! ### Monomial Asymptotics and Reproducing Kernel Test Powers in $A_\alpha^p(\mathbb{D})$ -/

section MonomialsAndKernels

/-- The analytic monomial $z \mapsto z^m$ in `NormalizedWeightedBergmanSpace p α` for `-1 < α`. -/
def monomial (p α : ℝ) (hα : -1 < α) (m : ℕ) : NormalizedWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α (fun z ↦ z ^ m) (differentiableOn_pow m) (by
    have : Fact (-1 < α) := ⟨hα⟩
    rcases le_or_gt p 0 with hp | hp
    · simp [hp]
    · simp_rw [guardedEnormRpow_of_pos hp]
      have hsub :
          (∫⁻ z in ball (0 : ℂ) 1, ‖z ^ m‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) ≤
            ∫⁻ _ in ball (0 : ℂ) 1, (1 : ℝ≥0∞) ∂normalizedWeightedDiskAreaMeasure α := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        have hz1 : ‖z‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le
        have hzm1 : ‖z ^ m‖ₑ ≤ 1 := by
          rw [eNorm_pow]
          exact pow_le_one₀ zero_le hz1
        exact (ENNReal.rpow_le_rpow hzm1 hp.le).trans_eq (ENNReal.one_rpow p)
      have huniv :
          (∫⁻ _ in ball (0 : ℂ) 1, (1 : ℝ≥0∞) ∂normalizedWeightedDiskAreaMeasure α) ≤ 1 := by
        simpa [measure_univ] using
          measure_mono (μ := normalizedWeightedDiskAreaMeasure α) (subset_univ (ball (0 : ℂ) 1))
      exact (hsub.trans huniv).trans_lt ENNReal.one_lt_top)

@[simp, grind =]
theorem monomial_apply_of_mem (p α : ℝ) (hα : -1 < α) (m : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p α hα m z = z ^ m :=
  indicator_of_mem hz _

@[grind =]
theorem monomial_apply_of_notMem (p α : ℝ) (hα : -1 < α) (m : ℕ)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p α hα m z = 0 :=
  indicator_of_notMem hz _

/-- Nontriviality of `NormalizedWeightedBergmanSpace p α` for `0 < p` and `-1 < α`. -/
instance instNontrivial (p α : ℝ) [Fact (-1 < α)] :
    Nontrivial (NormalizedWeightedBergmanSpace p α) :=
  ⟨⟨monomial p α Fact.out 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : NormalizedWeightedBergmanSpace p α ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- Uniform upper bound `‖monomial p α hα m‖ ≤ 1` for `0 < p` and `-1 < α`. -/
theorem norm_monomial_le_one {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (m : ℕ) :
    ‖monomial p α hα m‖ ≤ 1 := by
  have : Fact (-1 < α) := ⟨hα⟩
  have hle_int : ∫⁻ z, ‖monomial p α hα m z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α ≤ 1 := by
    calc (∫⁻ z, ‖monomial p α hα m z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α)
        ≤ ∫⁻ _ : ℂ, (1 : ℝ≥0∞) ∂normalizedWeightedDiskAreaMeasure α := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ ball (0 : ℂ) 1
          · rw [monomial_apply_of_mem p α hα m hz, eNorm_pow]
            have hz1 : ‖z‖ₑ ≤ 1 := by
              rw [← ofReal_norm, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le
            exact (ENNReal.rpow_le_rpow (pow_le_one₀ zero_le hz1) hp.le).trans_eq
              (ENNReal.one_rpow p)
          · rw [monomial_apply_of_notMem p α hα m hz, eNorm_zero, ENNReal.zero_rpow_of_pos hp]
            exact zero_le_one
      _ = 1 := by simp [measure_univ]
  have hrpow : ‖monomial p α hα m‖ ^ p ≤ 1 := by
    rw [norm_rpow_eq_lintegral hp]
    have hto := ENNReal.toReal_mono ENNReal.one_ne_top hle_int
    simpa using hto
  calc ‖monomial p α hα m‖ = (‖monomial p α hα m‖ ^ p) ^ (1 / p) :=
        (norm_rpow_inv_rpow_berg hp _).symm
    _ ≤ (1 : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
    _ = 1 := Real.one_rpow _

private lemma harmonic_sum_le_one_add_log_berg (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log m := by
  induction m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_pos k
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log m := by
        have hx : (0 : ℝ) < ((m : ℝ) + 1) / m := div_pos hm1_pos hm_pos
        have h1 := Real.one_sub_inv_le_log_of_pos hx
        rw [inv_div, Real.log_div hm1_pos.ne' hm_pos.ne'] at h1
        have hsub : 1 - (m : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
          field_simp [hm1_pos.ne']
          ring
        linarith
      rw [Finset.sum_range_succ]
      push_cast
      linarith [ih hm1]

private lemma risingCoeff_le_exp_mul_rpow {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    risingCoeff (1 + δ) N ≤ Real.exp δ * ((N : ℝ) + 1) ^ δ := by
  have hprod_eq : risingCoeff (1 + δ) N = ∏ i ∈ Finset.range N, (1 + δ * ((i : ℝ) + 1)⁻¹) := by
    rw [risingCoeff_def]
    have hfac_prod : (N.factorial : ℝ) = ∏ i ∈ Finset.range N, ((i : ℝ) + 1) := by
      induction N with
      | zero => simp
      | succ k ih =>
        push_cast [Nat.factorial_succ, Finset.prod_range_succ, ih]
        ring
    rw [hfac_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    field_simp [hi1.ne']
    ring
  rw [hprod_eq]
  have hterm : ∀ i ∈ Finset.range N,
      (1 + δ * ((i : ℝ) + 1)⁻¹) ≤ Real.exp (δ * ((i : ℝ) + 1)⁻¹) := fun i _ ↦ by
    linarith [Real.add_one_le_exp (δ * ((i : ℝ) + 1)⁻¹)]
  have hsum_le : ∑ i ∈ Finset.range N, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((N : ℝ) + 1) := by
    cases N with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have h1 := harmonic_sum_le_one_add_log_berg (k + 1) hk1
      have hlog_le : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) + 1 : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hk1) (by push_cast; linarith)
      push_cast at h1 hlog_le ⊢
      linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc (∏ i ∈ Finset.range N, (1 + δ * ((i : ℝ) + 1)⁻¹))
      ≤ ∏ i ∈ Finset.range N, Real.exp (δ * ((i : ℝ) + 1)⁻¹) := by
        gcongr with i hi
        exact hterm i hi
    _ = Real.exp (∑ i ∈ Finset.range N, δ * ((i : ℝ) + 1)⁻¹) := (Real.exp_sum _ _).symm
    _ = Real.exp (δ * ∑ i ∈ Finset.range N, ((i : ℝ) + 1)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (δ * (1 + Real.log ((N : ℝ) + 1))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le hδ.le)
    _ = Real.exp δ * ((N : ℝ) + 1) ^ δ := by
        rw [mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hN1_pos,
          mul_comm (Real.log ((N : ℝ) + 1))]

private lemma inv_risingCoeff_le_rpow_mul {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (risingCoeff (1 + δ) k)⁻¹ ≤ (1 + δ) ^ δ * ((k : ℝ) + δ) ^ (-δ) := by
  have hinv_eq : (risingCoeff (1 + δ) k)⁻¹ =
      ∏ i ∈ Finset.range k, ((i : ℝ) + 1) / ((i : ℝ) + 1 + δ) := by
    rw [risingCoeff_def, inv_div]
    have hfac_prod : (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((i : ℝ) + 1) := by
      induction k with
      | zero => simp
      | succ n ih =>
        push_cast [Nat.factorial_succ, Finset.prod_range_succ, ih]
        ring
    rw [hfac_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hinv_eq]
  have hterm : ∀ i : ℕ,
      ((i : ℝ) + 1) / ((i : ℝ) + 1 + δ) ≤ Real.exp (-δ * ((i : ℝ) + 1 + δ)⁻¹) := fun i ↦ by
    have hd : 0 < (i : ℝ) + 1 + δ := by positivity
    have hdiv_eq : ((i : ℝ) + 1) / ((i : ℝ) + 1 + δ) = 1 - δ * ((i : ℝ) + 1 + δ)⁻¹ := by
      field_simp [hd.ne']
      ring
    rw [hdiv_eq]
    linarith [Real.add_one_le_exp (-δ * ((i : ℝ) + 1 + δ)⁻¹)]
  have hsum_ge : Real.log ((k : ℝ) + δ) - Real.log (1 + δ) ≤
      ∑ i ∈ Finset.range k, ((i : ℝ) + 1 + δ)⁻¹ := by
    have hterm_log : ∀ i ∈ Finset.range k,
        Real.log (((i + 1 : ℕ) : ℝ) + 1 + δ) - Real.log ((i : ℝ) + 1 + δ) ≤
          ((i : ℝ) + 1 + δ)⁻¹ := fun i _ ↦ by
      have hden_pos : 0 < (i : ℝ) + 1 + δ := by positivity
      have hnum_pos : 0 < ((i + 1 : ℕ) : ℝ) + 1 + δ := by positivity
      have hx_pos : 0 < (((i + 1 : ℕ) : ℝ) + 1 + δ) / ((i : ℝ) + 1 + δ) :=
        div_pos hnum_pos hden_pos
      have h1 := Real.log_le_sub_one_of_pos hx_pos
      rw [Real.log_div hnum_pos.ne' hden_pos.ne'] at h1
      have hsub : (((i + 1 : ℕ) : ℝ) + 1 + δ) / ((i : ℝ) + 1 + δ) - 1 =
          ((i : ℝ) + 1 + δ)⁻¹ := by
        push_cast
        field_simp [hden_pos.ne']
        ring
      linarith
    have htele :
        ∑ i ∈ Finset.range k,
          (Real.log (((i + 1 : ℕ) : ℝ) + 1 + δ) - Real.log ((i : ℝ) + 1 + δ)) =
        Real.log ((k : ℝ) + 1 + δ) - Real.log (1 + δ) := by
      simpa using Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i : ℝ) + 1 + δ)) k
    have hlog_mono : Real.log ((k : ℝ) + δ) ≤ Real.log ((k : ℝ) + 1 + δ) :=
      Real.log_le_log (by positivity) (by linarith)
    have hsum_le := Finset.sum_le_sum hterm_log
    rw [htele] at hsum_le
    linarith
  have h1d_pos : 0 < 1 + δ := by linarith
  have hkd_pos : 0 < (k : ℝ) + δ := by positivity
  calc (∏ i ∈ Finset.range k, ((i : ℝ) + 1) / ((i : ℝ) + 1 + δ))
      ≤ ∏ i ∈ Finset.range k, Real.exp (-δ * ((i : ℝ) + 1 + δ)⁻¹) := by
        clear hinv_eq hsum_ge
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          exact mul_le_mul (ih (by positivity)) (hterm m)
            (div_nonneg (by positivity) (by positivity))
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    _ = Real.exp (∑ i ∈ Finset.range k, -δ * ((i : ℝ) + 1 + δ)⁻¹) := (Real.exp_sum _ _).symm
    _ = Real.exp (-δ * ∑ i ∈ Finset.range k, ((i : ℝ) + 1 + δ)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-δ * (Real.log ((k : ℝ) + δ) - Real.log (1 + δ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsum_ge (by linarith))
    _ = Real.exp (δ * Real.log (1 + δ) + (-δ) * Real.log ((k : ℝ) + δ)) := by
        congr 1; ring
    _ = (1 + δ) ^ δ * ((k : ℝ) + δ) ^ (-δ) := by
        rw [Real.exp_add, Real.rpow_def_of_pos h1d_pos, Real.rpow_def_of_pos hkd_pos,
          mul_comm (Real.log (1 + δ)), mul_comm (Real.log ((k : ℝ) + δ))]

/-- Lower monomial norm bound in `NormalizedWeightedBergmanSpace p α` (`0 < p`, `-1 < α`):
`Real.exp (-((α + 1) / p)) * (p / 2 + 2) ^ (-((α + 1) / p)) * (m + 1 : ℝ) ^ (-((α + 1) / p)) ≤
  ‖monomial p α hα m‖`. -/
theorem le_norm_monomial {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (m : ℕ) :
    Real.exp (-((α + 1) / p)) * (p / 2 + 2) ^ (-((α + 1) / p)) *
        (m + 1 : ℝ) ^ (-((α + 1) / p)) ≤
      ‖monomial p α hα m‖ := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  set N : ℕ := Nat.ceil ((p / 2) * (m : ℝ))
  have hpm_le : (p / 2) * (m : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < (p / 2) * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrad_le :
      ENNReal.ofReal ((risingCoeff (α + 2) N)⁻¹) ≤
        ENNReal.ofReal (‖monomial p α hα m‖ ^ p) := by
    rw [← lintegral_radial_pow_mul_one_sub_sq_rpow hα N,
      ← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (monomial p α hα m),
      lintegral_normalizedWeightedDiskAreaMeasure hα
        ((monomial p α hα m).measurable.eNorm.pow_const p)]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hinner :
        (∫⁻ ψ : AddCircle (1 : ℝ),
          ‖monomial p α hα m ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ₑ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) =
          ENNReal.ofReal (r ^ (p * (m : ℝ))) := by
      have hpt : ∀ ψ : AddCircle (1 : ℝ),
          ‖monomial p α hα m ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ₑ ^ p =
            ENNReal.ofReal (r ^ (p * (m : ℝ))) := fun ψ ↦ by
        have hmem : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
          exact hr1
        rw [monomial_apply_of_mem p α hα m hmem, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, norm_pow,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          PolydiscHardyCore.norm_circleChar, mul_one, ← Real.rpow_natCast r m,
          ← Real.rpow_mul hr0.le, mul_comm (m : ℝ) p]
      simp_rw [hpt, lintegral_const]
      have : Fact (-1 < α) := ⟨hα⟩
      simp [measure_univ]
    have hdens_nn : 0 ≤ 2 * (α + 1) * r * (1 - r ^ 2) ^ α := by
      have h1r2_nn : 0 ≤ 1 - r ^ 2 := h1r2.le
      positivity
    rw [hinner, ← ENNReal.ofReal_mul hdens_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ hdens_nn
    rw [← pow_mul, ← Real.rpow_natCast r (2 * N)]
    refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le ?_
    push_cast
    linarith
  have hrc_pos : 0 < risingCoeff (α + 2) N := by
    rw [risingCoeff_def]
    exact div_pos (Finset.prod_pos fun _ _ ↦ by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hrpow_inv : (risingCoeff (α + 2) N)⁻¹ ≤ ‖monomial p α hα m‖ ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) p)).mp hrad_le
  have hrc_upper : risingCoeff (α + 2) N ≤
      Real.exp (α + 1) * ((p / 2 + 2) * ((m : ℝ) + 1)) ^ (α + 1) := by
    have h1 := risingCoeff_le_exp_mul_rpow hα1 N
    rw [show (1 : ℝ) + (α + 1) = α + 2 by ring] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine Real.rpow_le_rpow (by positivity) ?_ hα1.le
    have hm_le1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hp2_le : ((N : ℝ) + 1) ≤ (p / 2) * (m : ℝ) + 2 := by linarith
    calc (N : ℝ) + 1 ≤ (p / 2) * (m : ℝ) + 2 := hp2_le
      _ ≤ (p / 2) * ((m : ℝ) + 1) + 2 * ((m : ℝ) + 1) := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) m]
      _ = (p / 2 + 2) * ((m : ℝ) + 1) := by ring
  have hinv_ge :
      Real.exp (-(α + 1)) * (p / 2 + 2) ^ (-(α + 1)) * ((m : ℝ) + 1) ^ (-(α + 1)) ≤
        (risingCoeff (α + 2) N)⁻¹ := by
    have hp2_pos : 0 < p / 2 + 2 := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hprod_eq :
        (Real.exp (α + 1) * ((p / 2 + 2) * ((m : ℝ) + 1)) ^ (α + 1))⁻¹ =
          Real.exp (-(α + 1)) * (p / 2 + 2) ^ (-(α + 1)) * ((m : ℝ) + 1) ^ (-(α + 1)) := by
      rw [mul_inv, Real.mul_rpow hp2_pos.le hm1_pos.le, mul_inv, ← Real.exp_neg,
        ← Real.rpow_neg hp2_pos.le, ← Real.rpow_neg hm1_pos.le, mul_assoc]
    rw [← hprod_eq]
    exact inv_anti₀ hrc_pos hrc_upper
  have hpow_ge :
      Real.exp (-(α + 1)) * (p / 2 + 2) ^ (-(α + 1)) * ((m : ℝ) + 1) ^ (-(α + 1)) ≤
        ‖monomial p α hα m‖ ^ p :=
    hinv_ge.trans hrpow_inv
  calc Real.exp (-((α + 1) / p)) * (p / 2 + 2) ^ (-((α + 1) / p)) *
        (m + 1 : ℝ) ^ (-((α + 1) / p))
      = (Real.exp (-(α + 1)) * (p / 2 + 2) ^ (-(α + 1)) *
          ((m : ℝ) + 1) ^ (-(α + 1))) ^ (1 / p) := by
        have hp2_pos : 0 < p / 2 + 2 := by positivity
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hp2_pos.le _))
            (Real.rpow_nonneg hm1_pos.le _),
          Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hp2_pos.le _),
          ← Real.exp_mul, ← Real.rpow_mul hp2_pos.le, ← Real.rpow_mul hm1_pos.le]
        congr 3 <;> ring
    _ ≤ (‖monomial p α hα m‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hpow_ge (by positivity)
    _ = ‖monomial p α hα m‖ := norm_rpow_inv_rpow_berg hp _

/-- Upper monomial norm bound in `NormalizedWeightedBergmanSpace p α` (`0 < p`, `-1 < α`):
`‖monomial p α hα m‖ ≤
  max ((2 / p + 1) ^ ((α + 1) / p)) ((α + 2) ^ ((α + 1) / p) * (p / 8) ^ (-((α + 1) / p))) *
    (m + 1 : ℝ) ^ (-((α + 1) / p))`. -/
theorem norm_monomial_le {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (m : ℕ) :
    ‖monomial p α hα m‖ ≤
      max ((2 / p + 1) ^ ((α + 1) / p))
        ((α + 2) ^ ((α + 1) / p) * (p / 8) ^ (-((α + 1) / p))) *
        (m + 1 : ℝ) ^ (-((α + 1) / p)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rcases lt_or_ge ((p / 2) * (m : ℝ)) 1 with hsmall | hlarge
  · have hm_lt : (m : ℝ) + 1 < 2 / p + 1 := by
      have hlt : (m : ℝ) < 2 / p := by
        rw [lt_div_iff₀ hp]
        linarith
      linarith
    have hrpow_le : (1 : ℝ) ≤ (2 / p + 1) ^ ((α + 1) / p) * (m + 1 : ℝ) ^ (-((α + 1) / p)) := by
      have h1 : (m + 1 : ℝ) ^ ((α + 1) / p) ≤ (2 / p + 1) ^ ((α + 1) / p) :=
        Real.rpow_le_rpow hm1_pos.le hm_lt.le (by positivity)
      calc (1 : ℝ) = (m + 1 : ℝ) ^ ((α + 1) / p) * (m + 1 : ℝ) ^ (-((α + 1) / p)) := by
            rw [← Real.rpow_add hm1_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (2 / p + 1) ^ ((α + 1) / p) * (m + 1 : ℝ) ^ (-((α + 1) / p)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm1_pos.le _)
    refine (norm_monomial_le_one hp hα m).trans (hrpow_le.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm1_pos.le _)
  · set k : ℕ := Nat.floor ((p / 2) * (m : ℝ))
    have hk_pos : 1 ≤ k := Nat.floor_pos.mpr hlarge
    have hk_le : (k : ℝ) ≤ (p / 2) * (m : ℝ) := Nat.floor_le (by positivity)
    have hk_gt : (p / 2) * (m : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hk_ge_lin : (p / 8) * ((m : ℝ) + 1) ≤ (k : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        by_contra hm_lt
        push Not at hm_lt
        have hm0 : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hm_lt)
        subst hm0
        simp at hlarge
        linarith
      have hm_plus : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      have hk_quarter : (p / 4) * (m : ℝ) ≤ (k : ℝ) := by
        rcases lt_or_ge ((p / 2) * (m : ℝ)) 2 with hlt2 | hge2
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
          linarith
        · linarith
      calc (p / 8) * ((m : ℝ) + 1) ≤ (p / 8) * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_plus (by positivity)
        _ = (p / 4) * (m : ℝ) := by ring
        _ ≤ (k : ℝ) := hk_quarter
    have hrad_le :
        ENNReal.ofReal (‖monomial p α hα m‖ ^ p) ≤
          ENNReal.ofReal ((risingCoeff (α + 2) k)⁻¹) := by
      rw [← lintegral_radial_pow_mul_one_sub_sq_rpow hα k,
        ← lintegral_enorm_rpow_eq_ofReal_norm_rpow hp (monomial p α hα m),
        lintegral_normalizedWeightedDiskAreaMeasure hα
          ((monomial p α hα m).measurable.eNorm.pow_const p)]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := hr.1
      have hr1 : r < 1 := hr.2
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
      have hinner :
          (∫⁻ ψ : AddCircle (1 : ℝ),
            ‖monomial p α hα m ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ₑ ^ p
              ∂PolydiscHardyCore.unitCircleMeasure) =
            ENNReal.ofReal (r ^ (p * (m : ℝ))) := by
        have hpt : ∀ ψ : AddCircle (1 : ℝ),
            ‖monomial p α hα m ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ₑ ^ p =
              ENNReal.ofReal (r ^ (p * (m : ℝ))) := fun ψ ↦ by
          have hmem : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              PolydiscHardyCore.norm_circleChar, mul_one]
            exact hr1
          rw [monomial_apply_of_mem p α hα m hmem, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, norm_pow,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            PolydiscHardyCore.norm_circleChar, mul_one, ← Real.rpow_natCast r m,
            ← Real.rpow_mul hr0.le, mul_comm (m : ℝ) p]
        simp_rw [hpt, lintegral_const]
        have : Fact (-1 < α) := ⟨hα⟩
        simp [measure_univ]
      have hdens_nn : 0 ≤ 2 * (α + 1) * r * (1 - r ^ 2) ^ α := by
        have h1r2_nn : 0 ≤ 1 - r ^ 2 := h1r2.le
        positivity
      rw [hinner, ← ENNReal.ofReal_mul hdens_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left ?_ hdens_nn
      rw [← pow_mul, ← Real.rpow_natCast r (2 * k)]
      refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le ?_
      push_cast
      linarith
    have hrpow_le : ‖monomial p α hα m‖ ^ p ≤ (risingCoeff (α + 2) k)⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff
        (inv_nonneg.mpr (risingCoeff_nonneg (by linarith) k))).mp hrad_le
    have hinv_le : (risingCoeff (α + 2) k)⁻¹ ≤
        (α + 2) ^ (α + 1) * (p / 8) ^ (-(α + 1)) * ((m : ℝ) + 1) ^ (-(α + 1)) := by
      have h1 := inv_risingCoeff_le_rpow_mul hα1 k
      rw [show (1 : ℝ) + (α + 1) = α + 2 by ring] at h1
      have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hkd_ge : (p / 8) * ((m : ℝ) + 1) ≤ (k : ℝ) + (α + 1) := by linarith
      have hrpow_kd : ((k : ℝ) + (α + 1)) ^ (-(α + 1)) ≤
          ((p / 8) * ((m : ℝ) + 1)) ^ (-(α + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hkd_ge (by linarith)
      rw [Real.mul_rpow (by positivity) hm1_pos.le] at hrpow_kd
      calc (risingCoeff (α + 2) k)⁻¹
          ≤ (α + 2) ^ (α + 1) * ((k : ℝ) + (α + 1)) ^ (-(α + 1)) := h1
        _ ≤ (α + 2) ^ (α + 1) * ((p / 8) ^ (-(α + 1)) * ((m : ℝ) + 1) ^ (-(α + 1))) :=
            mul_le_mul_of_nonneg_left hrpow_kd (Real.rpow_nonneg hα2.le _)
        _ = (α + 2) ^ (α + 1) * (p / 8) ^ (-(α + 1)) * ((m : ℝ) + 1) ^ (-(α + 1)) := by ring
    have hnorm_sub : ‖monomial p α hα m‖ ≤
        (α + 2) ^ ((α + 1) / p) * (p / 8) ^ (-((α + 1) / p)) *
          (m + 1 : ℝ) ^ (-((α + 1) / p)) := by
      have hp8_pos : 0 < p / 8 := by positivity
      calc ‖monomial p α hα m‖ = (‖monomial p α hα m‖ ^ p) ^ (1 / p) :=
            (norm_rpow_inv_rpow_berg hp _).symm
        _ ≤ ((α + 2) ^ (α + 1) * (p / 8) ^ (-(α + 1)) *
              ((m : ℝ) + 1) ^ (-(α + 1))) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p)
              (hrpow_le.trans hinv_le) (by positivity)
        _ = (α + 2) ^ ((α + 1) / p) * (p / 8) ^ (-((α + 1) / p)) *
              (m + 1 : ℝ) ^ (-((α + 1) / p)) := by
            rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hα2.le _)
                  (Real.rpow_nonneg hp8_pos.le _)) (Real.rpow_nonneg hm1_pos.le _),
              Real.mul_rpow (Real.rpow_nonneg hα2.le _) (Real.rpow_nonneg hp8_pos.le _),
              ← Real.rpow_mul hα2.le, ← Real.rpow_mul hp8_pos.le,
              ← Real.rpow_mul hm1_pos.le]
            congr 3 <;> ring
    exact hnorm_sub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hm1_pos.le _))

/-- Unit-ball bound for `diskKernelMoebiusPow ((α + 2) / p) k a` in
`NormalizedWeightedBergmanSpace p α` (`0 < p`, `-1 < α`). -/
theorem lintegral_diskKernelMoebiusPow_le_one {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∫⁻ z in ball (0 : ℂ) 1,
        guardedEnormRpow p (diskKernelMoebiusPow ((α + 2) / p) k a z)
          ∂normalizedWeightedDiskAreaMeasure α ≤ 1 := by
  have : Fact (-1 < α) := ⟨hα⟩
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  set γ : ℝ := (α + 2) / p
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a2 : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_berg ha
  let G : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator fun z ↦
      ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2) * ‖(1 - star a * z) ^ (-(α + 2) : ℂ)‖ ^ 2)
  have hG_cont : ContinuousOn
      (fun z : ℂ ↦
        ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2) * ‖(1 - star a * z) ^ (-(α + 2) : ℂ)‖ ^ 2))
      (ball (0 : ℂ) 1) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.mul continuousOn_const ?_)
    refine (ContinuousOn.norm ?_).pow 2
    exact ContinuousOn.cpow_const
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun z hz ↦ one_sub_star_mul_mem_slitPlane ha hz
  have hG_meas : Measurable G := by
    classical
    have hG_eq : G = (ball (0 : ℂ) 1).piecewise
        (fun z : ℂ ↦ ENNReal.ofReal
          ((1 - ‖a‖ ^ 2) ^ (α + 2) * ‖(1 - star a * z) ^ (-(α + 2) : ℂ)‖ ^ 2))
        0 := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [G, hz]
    rw [hG_eq]
    exact hG_cont.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
  have hpt_le : ∀ z ∈ ball (0 : ℂ) 1,
      guardedEnormRpow p (diskKernelMoebiusPow γ k a z) ≤ G z := by
    intro z hz
    rw [guardedEnormRpow_of_pos hp, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
    dsimp only [G]
    rw [indicator_of_mem hz]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmoeb : ‖diskMoebius a z‖ ^ k ≤ 1 :=
      pow_le_one₀ (_root_.norm_nonneg _) (mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius ha hz)).le
    have hpow_le : ‖diskKernelMoebiusPow γ k a z‖ ^ p ≤ ‖diskKernelPower γ a z‖ ^ p := by
      rw [diskKernelMoebiusPow_def, norm_mul, norm_pow,
        Real.mul_rpow (_root_.norm_nonneg _) (pow_nonneg (_root_.norm_nonneg _) k)]
      calc ‖diskKernelPower γ a z‖ ^ p * (‖diskMoebius a z‖ ^ k) ^ p
          ≤ ‖diskKernelPower γ a z‖ ^ p * (1 : ℝ) ^ p :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (pow_nonneg (_root_.norm_nonneg _) k) hmoeb hp.le)
              (Real.rpow_nonneg (_root_.norm_nonneg _) p)
        _ = ‖diskKernelPower γ a z‖ ^ p := by rw [Real.one_rpow, mul_one]
    have hker_eq : ‖diskKernelPower γ a z‖ ^ p =
        (1 - ‖a‖ ^ 2) ^ (α + 2) * ‖(1 - star a * z) ^ (-(α + 2) : ℂ)‖ ^ 2 := by
      have hden0 : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
      have hden_pos : 0 < ‖1 - star a * z‖ := norm_pos_iff.mpr hden0
      have hcpow_norm :
          ‖(1 - star a * z) ^ (-(α + 2) : ℂ)‖ = ‖1 - star a * z‖ ^ (-(α + 2)) := by
        have hneg : (-(α + 2) : ℂ) = ((-(α + 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hneg, Complex.cpow_def_of_ne_zero hden0, Complex.norm_exp,
          Real.rpow_def_of_pos hden_pos]
        congr 1
        simp [Complex.log_re]
      rw [norm_diskKernelPower γ ha hz, ← Real.rpow_mul (by positivity)]
      have hgp : γ * p = α + 2 := by
        dsimp only [γ]
        field_simp [hp.ne']
      rw [hgp, Real.div_rpow h1a2.le (sq_nonneg _), div_eq_mul_inv, hcpow_norm]
      have hpow_lhs :
          ((‖1 - star a * z‖ ^ 2) ^ (α + 2))⁻¹ = ‖1 - star a * z‖ ^ (-(2 * (α + 2))) := by
        rw [← Real.rpow_natCast ‖1 - star a * z‖ 2, ← Real.rpow_mul hden_pos.le,
          ← Real.rpow_neg hden_pos.le]
        ring_nf
      have hpow_rhs :
          (‖1 - star a * z‖ ^ (-(α + 2))) ^ 2 = ‖1 - star a * z‖ ^ (-(2 * (α + 2))) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le]
        ring_nf
      rw [hpow_lhs, hpow_rhs]
    exact hpow_le.trans_eq hker_eq
  have hsub_ball :
      (∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (diskKernelMoebiusPow γ k a z)
          ∂normalizedWeightedDiskAreaMeasure α) ≤
        ∫⁻ z, G z ∂normalizedWeightedDiskAreaMeasure α := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz]
      exact hpt_le z hz
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine hsub_ball.trans ?_
  rw [lintegral_normalizedWeightedDiskAreaMeasure hα hG_meas]
  have hradial_eq :
      (∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
            ∫⁻ ψ : AddCircle (1 : ℝ),
              G ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
                ∂PolydiscHardyCore.unitCircleMeasure) =
        ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2)) *
          ∑' m : ℕ, ENNReal.ofReal (risingCoeff (α + 2) m * (‖a‖ ^ 2) ^ m) := by
    have hinner_r : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
          (∫⁻ ψ : AddCircle (1 : ℝ),
            G ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
              ∂PolydiscHardyCore.unitCircleMeasure) =
          ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2)) *
            ∑' m : ℕ, ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α *
              ((risingCoeff (α + 2) m) ^ 2 * (‖a‖ ^ 2) ^ m * (r ^ 2) ^ m)) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hr1 : r < 1 := hr.2
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
      set c : ℂ := star a * (r : ℂ)
      have hc_norm : ‖c‖ = ‖a‖ * r := by
        dsimp only [c]
        rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hc1 : ‖c‖ < 1 := by
        rw [hc_norm]
        nlinarith [_root_.norm_nonneg a]
      let b : ℕ → ℂ := fun m ↦ ((risingCoeff (α + 2) m : ℝ) : ℂ) * c ^ m
      have hb_norm : ∀ m : ℕ, ‖b m‖ = risingCoeff (α + 2) m * (‖a‖ * r) ^ m := fun m ↦ by
        dsimp only [b]
        rw [norm_mul, Complex.norm_of_nonneg (risingCoeff_nonneg hα2.le m), norm_pow, hc_norm]
      have hb_sum : Summable (fun m : ℕ ↦ ‖b m‖) := by
        simp_rw [hb_norm]
        exact (hasSum_one_sub_mul_rpow_real (mul_nonneg (_root_.norm_nonneg a) hr0.le)
          (hc_norm ▸ hc1) (α + 2)).summable
      let f_circ : AddCircle (1 : ℝ) → ℂ := fun ψ ↦
        (1 - c * PolydiscHardyCore.circleChar ψ) ^ (-(α + 2) : ℂ)
      have hf_hasSum : ∀ ψ : AddCircle (1 : ℝ),
          HasSum (fun m : ℕ ↦ b m * PolydiscHardyCore.circleChar ψ ^ m) (f_circ ψ) := fun ψ ↦ by
        have h1 := hasSum_one_sub_mul_cpow hc1 (z := PolydiscHardyCore.circleChar ψ)
          (by simp [PolydiscHardyCore.norm_circleChar]) (α + 2)
        have hneg : ((-((α + 2) : ℝ) : ℝ) : ℂ) = (-(α + 2) : ℂ) := by push_cast; ring
        rw [hneg] at h1
        exact h1
      have hparseval := hasSum_norm_sq_unitCircle hb_sum hf_hasSum
      have hb_sq : ∀ m : ℕ, ‖b m‖ ^ 2 =
          (risingCoeff (α + 2) m) ^ 2 * (‖a‖ ^ 2) ^ m * (r ^ 2) ^ m := fun m ↦ by
        rw [hb_norm m]
        ring
      simp_rw [hb_sq] at hparseval
      have hcont_f2 : Continuous (fun ψ : AddCircle (1 : ℝ) ↦ ‖f_circ ψ‖ ^ 2) := by
        refine (Continuous.norm ?_).pow 2
        exact (ContinuousOn.cpow_const
          (continuous_const.sub
            (continuous_const.mul PolydiscHardyCore.continuous_circleChar)).continuousOn
          fun ψ _ ↦ by
            have hmem : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
                PolydiscHardyCore.norm_circleChar, mul_one]
              exact hr1
            simpa [c, mul_assoc] using one_sub_star_mul_mem_slitPlane ha hmem).comp_continuous
          continuous_id fun _ ↦ mem_univ _
      have hint_f2 : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ ‖f_circ ψ‖ ^ 2)
          PolydiscHardyCore.unitCircleMeasure :=
        hcont_f2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hofReal_int := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_f2
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [← hparseval.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hparseval.summable] at hofReal_int
      have hcongr_G :
          (∫⁻ ψ : AddCircle (1 : ℝ),
            G ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
              ∂PolydiscHardyCore.unitCircleMeasure) =
          ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2)) *
            ∫⁻ ψ : AddCircle (1 : ℝ),
              ENNReal.ofReal (‖f_circ ψ‖ ^ 2) ∂PolydiscHardyCore.unitCircleMeasure := by
        have hpt_G : ∀ ψ : AddCircle (1 : ℝ),
            G ((r : ℂ) * PolydiscHardyCore.circleChar ψ) =
              ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2)) * ENNReal.ofReal (‖f_circ ψ‖ ^ 2) := by
          intro ψ
          have hmem : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              PolydiscHardyCore.norm_circleChar, mul_one]
            exact hr1
          dsimp only [G, f_circ, c]
          rw [indicator_of_mem hmem, ENNReal.ofReal_mul (Real.rpow_nonneg h1a2.le _), mul_assoc]
        simp_rw [hpt_G]
        exact lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp hcont_f2.measurable)
      rw [hcongr_G, ← hofReal_int, ← mul_assoc,
        mul_comm (ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α))
          (ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ (α + 2))),
        mul_assoc, ← ENNReal.tsum_mul_left]
      congr 1
      refine tsum_congr fun m ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_r]
    have hmeas_term : ∀ m : ℕ, Measurable (fun r : ℝ ↦
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α *
          ((risingCoeff (α + 2) m) ^ 2 * (‖a‖ ^ 2) ^ m * (r ^ 2) ^ m))) := fun m ↦
      ENNReal.continuous_ofReal.measurable.comp
        ((((measurable_const.mul measurable_id).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const α))).mul
          (measurable_const.mul ((measurable_id.pow_const 2).pow_const m)))
    rw [lintegral_const_mul _ (Measurable.tsum hmeas_term),
      MeasureTheory.lintegral_tsum (fun m ↦ (hmeas_term m).aemeasurable)]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hfactor : ∀ r : ℝ,
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α *
          ((risingCoeff (α + 2) m) ^ 2 * (‖a‖ ^ 2) ^ m * (r ^ 2) ^ m)) =
        ENNReal.ofReal ((risingCoeff (α + 2) m) ^ 2 * (‖a‖ ^ 2) ^ m) *
          ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ m) := fun r ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp_rw [hfactor]
    have hmeas_r : Measurable (fun r : ℝ ↦
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ m)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((((measurable_const.mul measurable_id).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const α))).mul
          ((measurable_id.pow_const 2).pow_const m))
    rw [lintegral_const_mul _ hmeas_r, lintegral_radial_pow_mul_one_sub_sq_rpow hα m,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hrc_pos : 0 < risingCoeff (α + 2) m := by
      rw [risingCoeff_def]
      exact div_pos (Finset.prod_pos fun _ _ ↦ by positivity)
        (Nat.cast_pos.mpr (Nat.factorial_pos m))
    field_simp [hrc_pos.ne']
  rw [hradial_eq]
  have ha2_lt1 : ‖a‖ ^ 2 < 1 := by nlinarith [_root_.norm_nonneg a]
  have hsum_a := hasSum_one_sub_mul_rpow_real (sq_nonneg ‖a‖) ha2_lt1 (α + 2)
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (risingCoeff_nonneg hα2.le m) (pow_nonneg (sq_nonneg ‖a‖) m))
      hsum_a.summable,
    hsum_a.tsum_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1a2.le _),
    ← Real.rpow_add h1a2, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]

/-- In `NormalizedWeightedBergmanSpace p α` (`0 < p`, `-1 < α`), the Möbius reproducing-kernel test
power `z ↦ diskKernelMoebiusPow ((α + 2) / p) k a z = f_a(z) σ_a(z) ^ k`. -/
def kernelMoebiusPow {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : NormalizedWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α (diskKernelMoebiusPow ((α + 2) / p) k a)
    (differentiableOn_diskKernelMoebiusPow ((α + 2) / p) k ha)
    ((lintegral_diskKernelMoebiusPow_le_one hp hα k ha).trans_lt ENNReal.one_lt_top)

@[simp, grind =]
theorem kernelMoebiusPow_apply_of_mem {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    kernelMoebiusPow hp hα k ha z = diskKernelMoebiusPow ((α + 2) / p) k a z :=
  indicator_of_mem hz _

/-- Unit-ball bound `‖kernelMoebiusPow hp hα k ha‖ ≤ 1` in `NormalizedWeightedBergmanSpace p α`
(`0 < p`, `-1 < α`). -/
theorem norm_kernelMoebiusPow_le {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖kernelMoebiusPow hp hα k ha‖ ≤ 1 := by
  have hle_int :
      (∫⁻ z, ‖kernelMoebiusPow hp hα k ha z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) ≤ 1 := by
    have hcongr :
        (fun z : ℂ ↦ ‖kernelMoebiusPow hp hα k ha z‖ₑ ^ p) =
          (ball (0 : ℂ) 1).indicator (fun z : ℂ ↦
            guardedEnormRpow p (diskKernelMoebiusPow ((α + 2) / p) k a z)) := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · rw [kernelMoebiusPow_apply_of_mem hp hα k ha hz, indicator_of_mem hz,
          guardedEnormRpow_of_pos hp]
      · have hnot : kernelMoebiusPow hp hα k ha z = 0 :=
          (kernelMoebiusPow hp hα k ha).eq_zero_of_notMem hz
        rw [hnot, eNorm_zero, ENNReal.zero_rpow_of_pos hp, indicator_of_notMem hz]
    rw [hcongr, lintegral_indicator isOpen_ball.measurableSet]
    exact lintegral_diskKernelMoebiusPow_le_one hp hα k ha
  have hrpow : ‖kernelMoebiusPow hp hα k ha‖ ^ p ≤ 1 := by
    rw [norm_rpow_eq_lintegral hp]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_int
  calc ‖kernelMoebiusPow hp hα k ha‖
      = (‖kernelMoebiusPow hp hα k ha‖ ^ p) ^ (1 / p) :=
        (norm_rpow_inv_rpow_berg hp _).symm
    _ ≤ (1 : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow (by positivity)
    _ = 1 := Real.one_rpow _

end MonomialsAndKernels

end NormalizedWeightedBergmanSpace

end Complex
