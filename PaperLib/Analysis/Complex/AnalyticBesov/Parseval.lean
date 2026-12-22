/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parseval Identity in $H^2(\mathbb{D})$ and Bloch–$H^2$ Besov Interpolation

Establishes the weighted $L^2$ Parseval identity in `Complex.DiskHardySpace 2` and the resulting
$H^2 \to \mathcal{B}^0_{2,2}$ and Bloch–$H^2$ interpolation estimates for
`Complex.analyticBesovESeminorm`.

## Main declarations

* `Complex.radialMean_two_eq_tsum_of_hasSum`: Parseval formula expressing
  `DiskHardySpace.radialMean 2 g r` as `∑' n, ‖c n‖ ^ 2 * r ^ (2 * n)` from a convergent power
  series on the circle of radius `r`.
* `Complex.analyticBesovESeminorm_two_two_le_of_radialMean_tsum`: quantitative
  `analyticBesovESeminorm 2 2 F ≤ ENNReal.ofReal M ^ (1 / 2 : ℝ)` bound from a power-series
  radial-mean identity for `deriv F`.
* `Complex.DiskHardySpace.integral_mul_one_sub_sq_radialMean_deriv_eq`: the weighted Parseval
  identity
  `∫ ρ in Ioo 0 1, ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ =`
  `(1 / 2) * ∑' n, (n / (n + 1)) * ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2`.
* `Complex.analyticBesovESeminorm_two_two_le_norm` and
  `Complex.analyticBesovESeminorm_two_two_le_two_mul_norm`: $H^2 \to \mathcal{B}^0_{2,2}$
  embeddings (`analyticBesovESeminorm 2 2 f ≤ ENNReal.ofReal ‖f‖` and the factor-`2` bound).
* `Complex.analyticBesovESeminorm_two_two_le_one_of_norm_le_one`,
  `Complex.analyticBesovESeminorm_top_top_le_one_of_norm_le_one`, and
  `Complex.analyticBesovESeminorm_le_of_norm_le_one`: uniform $\mathcal{B}^0_{2,2}$ and Bloch
  bounds and Bloch–$H^2$ interpolation bound in `ℝ≥0∞` for bounded holomorphic functions
  (`2 ≤ q < ∞`).
* `Complex.radialMean_one_le_of_besov_one_one`: elementary radial FTC bound for
  $\mathcal{B}^0_{1,1}(\mathbb{D}) \hookrightarrow H^1(\mathbb{D})$.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Power-Series Parseval and $L^2$ Besov Criterion -/

section ParsevalAndInterpolation

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

private lemma continuous_radialSlice_aux {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ) :=
  hg.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (mul_circleChar_mem_ball hr0 hr1)

private lemma summable_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by rw [Real.norm_of_nonneg hr0]; exact hr1)
  have h0 := summable_geometric_of_lt_one hr0 hr1
  exact (h1.add h0).congr fun n ↦ by simp [add_mul]

private lemma summable_add_one_sq_mul_pow_two {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * ρ ^ (2 * n) := by
  have hr1 : ρ ^ 2 < 1 := by nlinarith
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := ρ ^ 2)
    (by rw [Real.norm_of_nonneg (sq_nonneg ρ)]; exact hr1)
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ ^ 2)
    (by rw [Real.norm_of_nonneg (sq_nonneg ρ)]; exact hr1)
  have h0 := summable_geometric_of_lt_one (sq_nonneg ρ) hr1
  exact ((h2.add (h1.mul_left 2)).add h0).congr fun n ↦ by rw [pow_mul]; ring

private lemma integral_fourier_int_eq (m : ℤ) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier (T := 1) m θ : ℂ) ∂AddCircle.haarAddCircle =
      if m = 0 then 1 else 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  by_cases hm : m = 0
  · subst hm; simp
  · have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-m)
    rw [Pi.single_eq_of_ne (neg_ne_zero.mpr hm)] at hc
    simpa [AddCircle.fourierCoeff, AddCircle.fourier_neg, smul_eq_mul, hm] using hc

/-- Parseval identity for a function `g : ℂ → ℂ` represented by a convergent power series
`∑' n, c n * z ^ n` on the circle of radius `r ≥ 0`:
`DiskHardySpace.radialMean 2 g r = ∑' n : ℕ, ‖c n‖ ^ 2 * r ^ (2 * n)`. -/
theorem radialMean_two_eq_tsum_of_hasSum {g : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hsum_c : Summable fun n : ℕ ↦ ‖c n‖ * r ^ n)
    (hrep : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun n : ℕ ↦ c n * ((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ n)
        (g ((r : ℂ) * PolydiscHardyCore.circleChar θ))) :
    DiskHardySpace.radialMean 2 g r = ∑' n : ℕ, ‖c n‖ ^ 2 * r ^ (2 * n) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hsum_a : Summable fun n : ℕ ↦ ‖c n * (r : ℂ) ^ n‖ :=
    hsum_c.congr fun n ↦ by rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0]
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      g ((r : ℂ) * PolydiscHardyCore.circleChar θ) :=
    (continuous_tsum (f := fun n (θ : AddCircle (1 : ℝ)) ↦
        (c n * (r : ℂ) ^ n) * PolydiscHardyCore.circleChar θ ^ n)
      (fun n ↦ continuous_const.mul (PolydiscHardyCore.continuous_circleChar.pow n)) hsum_a
      (fun n θ ↦ by
        rw [norm_mul, norm_pow, PolydiscHardyCore.norm_circleChar, one_pow, mul_one])).congr
      fun θ ↦ ((hrep θ).congr_fun fun n ↦ by rw [mul_pow]; ring).tsum_eq
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun θ ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ), hcont⟩
  let GL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    ContinuousMap.toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle G
  have hG_ae : (GL2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] G :=
    ContinuousMap.coeFn_toLp _ G
  have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff (GL2 : AddCircle (1 : ℝ) → ℂ) k =
      match k with | Int.ofNat n => c n * (r : ℂ) ^ n | Int.negSucc _ => 0 := fun k ↦ by
    have hfun : ∀ θ : AddCircle (1 : ℝ), AddCircle.fourier (T := 1) (-k) θ • G θ =
        ∑' n : ℕ, (c n * (r : ℂ) ^ n) * (AddCircle.fourier (T := 1) ((n : ℤ) - k) θ : ℂ) :=
            fun θ ↦ by
      change (AddCircle.fourier (T :=
          1) (-k) θ : ℂ) * g ((r : ℂ) * PolydiscHardyCore.circleChar θ) = _
      have htsum_g : g ((r : ℂ) * PolydiscHardyCore.circleChar θ) =
          ∑' n : ℕ, (c n * (r : ℂ) ^ n) * PolydiscHardyCore.circleChar θ ^ n :=
        ((hrep θ).congr_fun fun n ↦ by rw [mul_pow, mul_assoc]).tsum_eq.symm
      rw [htsum_g]
      have hterm_summ : Summable fun n : ℕ ↦
          (c n * (r : ℂ) ^ n) * PolydiscHardyCore.circleChar θ ^ n :=
        Summable.of_norm_bounded hsum_a fun n ↦ by
          rw [norm_mul, norm_pow, PolydiscHardyCore.norm_circleChar, one_pow, mul_one]
      rw [← (hterm_summ.hasSum.mul_left (AddCircle.fourier (T := 1) (-k) θ : ℂ)).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rw [PolydiscHardyCore.circleChar_pow, mul_left_comm, ← AddCircle.fourier_add,
        add_comm, ← sub_eq_add_neg]
    have hint_eq : AddCircle.fourierCoeff (GL2 : AddCircle (1 : ℝ) → ℂ) k =
        ∫ θ : AddCircle (1 : ℝ),
          ∑' n : ℕ, (c n * (r : ℂ) ^ n) * (AddCircle.fourier (T := 1) ((n : ℤ) - k) θ : ℂ)
          ∂AddCircle.haarAddCircle := by
      rw [AddCircle.fourierCoeff]
      refine integral_congr_ae (hG_ae.mono fun θ hθ ↦ ?_)
      dsimp only
      rw [hθ, hfun θ]
    rw [hint_eq, ← integral_tsum_of_summable_integral_norm
      (F := fun n : ℕ ↦ fun θ : AddCircle (1 : ℝ) ↦
        (c n * (r : ℂ) ^ n) * (AddCircle.fourier (T := 1) ((n : ℤ) - k) θ : ℂ))
      (fun n ↦ (continuous_const.mul
        (AddCircle.fourier (T := 1) ((n : ℤ) - k)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hsum_a.congr fun n ↦ by
        simp [AddCircle.fourier_apply, Circle.norm_coe, MeasureTheory.probReal_univ])]
    have hsingle : ∀ n : ℕ, ∫ θ : AddCircle (1 : ℝ),
        (c n * (r : ℂ) ^ n) * (AddCircle.fourier (T := 1) ((n : ℤ) - k) θ : ℂ)
        ∂AddCircle.haarAddCircle = if (n : ℤ) = k then c n * (r : ℂ) ^ n else 0 := fun n ↦ by
      rw [integral_const_mul, integral_fourier_int_eq]
      by_cases hnk : (n : ℤ) = k <;> simp [hnk, sub_eq_zero]
    simp_rw [hsingle]
    cases k with
    | ofNat m =>
      have hite : (fun n : ℕ ↦ if (n : ℤ) = Int.ofNat m then c n * (r : ℂ) ^ n else 0) =
          fun n ↦ if n = m then c m * (r : ℂ) ^ m else 0 :=
        funext fun n ↦ by by_cases hnm : n = m <;> simp [hnm]
      rw [hite, tsum_ite_eq]
    | negSucc m =>
      have hite : (fun n : ℕ ↦ if (n : ℤ) = Int.negSucc m then c n * (r : ℂ) ^ n else 0) =
          fun _ ↦ 0 := funext fun n ↦ by simp
      rw [hite, tsum_zero]
  have hparseval := AddCircle.hasSum_sq_fourierCoeff GL2
  have hlhs : DiskHardySpace.radialMean 2 g r =
      ∫ θ : AddCircle (1 : ℝ), ‖GL2 θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
    refine integral_congr_ae (hG_ae.symm.mono fun θ hθ ↦ ?_)
    change ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ) = ‖GL2 θ‖ ^ 2
    rw [show g ((r : ℂ) * PolydiscHardyCore.circleChar θ) = GL2 θ from hθ, Real.rpow_two]
  rw [hlhs, ← hparseval.tsum_eq,
    tsum_of_nat_of_neg_add_one (f := fun k : ℤ ↦ ‖AddCircle.fourierCoeff (GL2 : _ → ℂ) k‖ ^ 2)
      (hparseval.summable.comp_injective fun _ _ h ↦ Int.ofNat.inj h)
      (hparseval.summable.comp_injective fun _ _ h ↦ by omega)]
  have hz : ∑' n : ℕ, ‖AddCircle.fourierCoeff (GL2 : _ → ℂ) (-((n : ℤ) + 1))‖ ^ 2 = 0 := by
    rw [show (fun n : ℕ ↦ ‖AddCircle.fourierCoeff (GL2 : _ → ℂ) (-((n : ℤ) + 1))‖ ^ 2) =
        fun _ ↦ 0 from
      funext fun n ↦ by rw [show (-((n : ℤ) + 1)) = Int.negSucc n from rfl, hcoeff]; simp,
      tsum_zero]
  rw [hz, add_zero]
  refine tsum_congr fun n ↦ ?_
  rw [show (n : ℤ) = Int.ofNat n from rfl, hcoeff, norm_mul, norm_pow, Complex.norm_of_nonneg hr0,
    mul_pow, ← pow_mul, mul_comm n 2]

private lemma lintegral_Ioo_mul_one_sub_sq_mul_pow (n : ℕ) :
    ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)) =
      ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)) (Ioo 0 1) volume :=
    ((continuous_id.mul (continuous_const.sub (continuous_pow 2))).mul
      (continuous_pow (2 * n))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (mul_nonneg hρ.1.le (by nlinarith [hρ.1, hρ.2])) (pow_nonneg hρ.1.le _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∫ ρ in (0 : ℝ)..1, ρ * (1 - ρ ^ 2) * ρ ^ (2 * n) =
      (∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n + 1)) - ∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n + 3) := by
    rw [← intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
      ((continuous_pow _).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by ring
  rw [hsub, integral_pow, integral_pow]; congr 1
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast
  field_simp [(by positivity : (2 * (n : ℝ) + 1 + 1) ≠ 0),
    (by positivity : (2 * (n : ℝ) + 3 + 1) ≠ 0),
    (by positivity : 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0)]; ring

private lemma lintegral_Ioo_one_sub_mul_pow (n : ℕ) :
    ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - ρ) * ρ ^ (2 * n)) =
      ENNReal.ofReal (1 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))) := by
  have hint : IntegrableOn (fun ρ : ℝ ↦ (1 - ρ) * ρ ^ (2 * n)) (Ioo 0 1) volume :=
    ((continuous_const.sub continuous_id).mul
      (continuous_pow (2 * n))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (sub_nonneg.mpr hρ.2.le) (pow_nonneg hρ.1.le _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∫ ρ in (0 : ℝ)..1, (1 - ρ) * ρ ^ (2 * n) =
      (∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n)) - ∫ ρ in (0 : ℝ)..1, ρ ^ (2 * n + 1) := by
    rw [← intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
      ((continuous_pow _).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by ring
  rw [hsub, integral_pow, integral_pow]; congr 1
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast
  field_simp [(by positivity : (2 * (n : ℝ) + 1) ≠ 0), (by positivity : (2 * (n : ℝ) + 2) ≠ 0)]
  ring

/-- Shared $L^2$ Besov estimate from a power-series radial mean identity: if
`radialMean 2 (deriv F) ρ = ∑' n, (n + 1)^2 * ρ^(2n) * ‖a (n + 1)‖^2` with `∑' n, ‖a n‖^2 ≤ M`,
then `analyticBesovESeminorm 2 2 F ≤ ENNReal.ofReal M ^ (1 / 2 : ℝ)`. -/
theorem analyticBesovESeminorm_two_two_le_of_radialMean_tsum {F : ℂ → ℂ} {a : ℕ → ℂ} {M : ℝ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hsum_a : Summable fun n : ℕ ↦ ‖a n‖ ^ 2)
    (hM : ∑' n : ℕ, ‖a n‖ ^ 2 ≤ M)
    (hrad : ∀ ρ ∈ Ioo (0 : ℝ) 1, DiskHardySpace.radialMean 2 (deriv F) ρ =
      ∑' n : ℕ, ((n + 1 : ℝ) ^ 2) * ρ ^ (2 * n) * ‖a (n + 1)‖ ^ 2) :
    analyticBesovESeminorm 2 2 F ≤ ENNReal.ofReal M ^ (1 / 2 : ℝ) := by
  have hM_nn : 0 ≤ M := (tsum_nonneg fun _ ↦ sq_nonneg _).trans hM
  rw [analyticBesovESeminorm_of_ne_top 2 (by norm_num), ENNReal.toReal_ofNat]
  have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - ρ) ^ ((2 : ℝ) - 1)) * radialSliceELpNorm 2 (deriv F) ρ ^ (2 : ℝ) =
        ∑' n : ℕ, ENNReal.ofReal ((1 - ρ) * ρ ^ (2 * n)) *
          ENNReal.ofReal (((n + 1 : ℝ) ^ 2) * ‖a (n + 1)‖ ^ 2) := fun ρ hρ ↦ by
    have hrm_nn : 0 ≤ DiskHardySpace.radialMean 2 (deriv F) ρ :=
      DiskHardySpace.radialMean_nonneg _ _ _
    have hsq : radialSliceELpNorm 2 (deriv F) ρ ^ (2 : ℝ) =
        ENNReal.ofReal (DiskHardySpace.radialMean 2 (deriv F) ρ) := by
      rw [radialSliceELpNorm_eq_ofReal_radialMean (by norm_num) (by norm_num)
        (hF.deriv isOpen_ball).continuousOn hρ.1.le hρ.2, ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hrm_nn _) zero_le_two,
        ← Real.rpow_mul hrm_nn, one_div_mul_cancel two_ne_zero, Real.rpow_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hsq,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hρ.2.le), hrad ρ hρ]
    have hsumm : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * ρ ^ (2 * n) * ‖a (n + 1)‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
        (pow_nonneg hρ.1.le _)) (sq_nonneg _)) (fun n ↦
        mul_le_mul_of_nonneg_left ((hsum_a.le_tsum (n + 1) fun _ _ ↦ sq_nonneg _).trans hM)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)))
        ((summable_add_one_sq_mul_pow_two hρ.1.le hρ.2).mul_right M)
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n ↦
      mul_nonneg (sub_nonneg.mpr hρ.2.le)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)) (sq_nonneg _)))
      (hsumm.mul_left _)]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hρ.2.le) (pow_nonneg hρ.1.le _))]
    congr 1; ring
  have htsum_lin : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ ((2 : ℝ) - 1)) * radialSliceELpNorm 2 (deriv F) ρ ^ (2 : ℝ) =
      ∑' n : ℕ, ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - ρ) * ρ ^ (2 * n)) *
        ENNReal.ofReal (((n + 1 : ℝ) ^ 2) * ‖a (n + 1)‖ ^ 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    exact lintegral_tsum fun n ↦ (by fun_prop : Measurable fun ρ : ℝ ↦
      ENNReal.ofReal ((1 - ρ) * ρ ^ (2 * n)) *
        ENNReal.ofReal (((n + 1 : ℝ) ^ 2) * ‖a (n + 1)‖ ^ 2)).aemeasurable
  rw [htsum_lin]
  have hterm_le : ∀ n : ℕ, ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) * ρ ^ (2 * n)) *
          ENNReal.ofReal (((n + 1 : ℝ) ^ 2) * ‖a (n + 1)‖ ^ 2) ≤
      ENNReal.ofReal (‖a (n + 1)‖ ^ 2) := fun n ↦ by
    rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioo_one_sub_mul_pow n,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : (1 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))) * ((n + 1 : ℝ) ^ 2) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc 1 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) * (((n + 1 : ℝ) ^ 2) * ‖a (n + 1)‖ ^ 2)
        = (1 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) * (n + 1 : ℝ) ^ 2) * ‖a (n + 1)‖ ^ 2 := by
          ring
      _ ≤ 1 * ‖a (n + 1)‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = ‖a (n + 1)‖ ^ 2 := one_mul _
  have hsum_le : (∑' n : ℕ, ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - ρ) * ρ ^ (2 * n)) *
        ENNReal.ofReal (((n + 1 : ℝ) ^ 2) * ‖a (n + 1)‖ ^ 2)) ≤ ENNReal.ofReal M :=
    calc (∑' n : ℕ, _)
        ≤ ∑' n : ℕ, ENNReal.ofReal (‖a (n + 1)‖ ^ 2) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' n : ℕ, ‖a (n + 1)‖ ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
            ((summable_nat_add_iff 1).mpr hsum_a)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal <|
          (by rw [hsum_a.tsum_eq_zero_add]; linarith [sq_nonneg ‖a 0‖] : _ ≤ _).trans hM
  exact ENNReal.rpow_le_rpow hsum_le (by norm_num)

/-! ### Section 2: Weighted Parseval Identity (`\eqref{tind}`) and Bloch–$H^2$ Interpolation -/

private lemma radialMean_two_deriv_eq_tsum (f : DiskHardySpace 2) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    DiskHardySpace.radialMean 2 (deriv f) r =
      ∑' n : ℕ, ((n + 1 : ℝ) ^ 2) * r ^ (2 * n) *
        ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2 := by
  let c : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1) * DiskHardySpace.taylorCoeffCLM 2 (n + 1) f
  have hbd : ∀ n : ℕ, ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ≤ ‖f‖ := fun n ↦ by
    have hsq := (DiskHardySpace.parseval_diskHardySpace_two f).summable.le_tsum n
      fun _ _ ↦ sq_nonneg _
    rw [(DiskHardySpace.parseval_diskHardySpace_two f).tsum_eq] at hsq
    nlinarith [norm_nonneg (DiskHardySpace.taylorCoeffCLM 2 n f), norm_nonneg f]
  have hsum_c : Summable fun n : ℕ ↦ ‖c n‖ * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
      (fun n ↦ ?_) ((summable_add_one_mul_pow hr0 hr1).mul_right ‖f‖)
    rw [show ‖c n‖ = ((n : ℝ) + 1) * ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ by
      dsimp [c]; rw [norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        exact_mod_cast Complex.norm_natCast (n + 1)]]
    calc ((n : ℝ) + 1) * ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ * r ^ n
        = ((n : ℝ) + 1) * r ^ n * ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ := by ring
      _ ≤ ((n : ℝ) + 1) * r ^ n * ‖f‖ :=
          mul_le_mul_of_nonneg_left (hbd (n + 1)) (mul_nonneg (by positivity) (pow_nonneg hr0 _))
  have hrep : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun n : ℕ ↦ c n * ((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ n)
        (deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := fun θ ↦ by
    refine (Complex.hasSum_taylorSeries_on_ball (f.differentiableOn.deriv isOpen_ball)
      (mul_circleChar_mem_ball hr0 hr1 θ)).congr_fun fun n ↦ ?_
    have htc := DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv 2 (n + 1) f
    dsimp [c]; rw [htc, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, sub_zero]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  rw [radialMean_two_eq_tsum_of_hasSum hr0 hsum_c hrep]
  refine tsum_congr fun n ↦ ?_; dsimp [c]
  rw [norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (n + 1),
    mul_pow]; ring

/-- **Weighted Parseval derivative identity** in $H^2(\mathbb{D})$: for every
`f : DiskHardySpace 2`,
`∫ ρ in Ioo 0 1, ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ =`
`(1 / 2) * ∑' n : ℕ, ((n : ℝ) / ((n : ℝ) + 1)) * ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2`. -/
theorem DiskHardySpace.integral_mul_one_sub_sq_radialMean_deriv_eq (f : DiskHardySpace 2) :
    ∫ ρ in Ioo (0 : ℝ) 1, ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ =
      (1 / 2 : ℝ) * ∑' n : ℕ,
        ((n : ℝ) / ((n : ℝ) + 1)) * ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2 := by
  have hpars := DiskHardySpace.parseval_diskHardySpace_two f
  have hsum_rhs : Summable fun n : ℕ ↦
      ((n : ℝ) / ((n : ℝ) + 1)) * ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦
      mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).mpr (by linarith)))
      hpars.summable
  have hsum_shift : Summable fun n : ℕ ↦
      ((1 / 2 : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2))) *
        ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2 :=
    (((summable_nat_add_iff 1).mpr hsum_rhs).mul_left (1 / 2 : ℝ)).congr fun n ↦ by push_cast; ring
  have hlin_eq : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' n : ℕ,
        ((n : ℝ) / ((n : ℝ) + 1)) * ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2) := by
    have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ) =
          ∑' n : ℕ, ENNReal.ofReal (ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)) *
            ENNReal.ofReal (((n + 1 : ℝ) ^ 2) *
              ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2) := fun ρ hρ ↦ by
      have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
      rw [radialMean_two_deriv_eq_tsum f hρ.1.le hρ.2]
      have hsumm : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * ρ ^ (2 * n) *
          ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
          (pow_nonneg hρ.1.le _)) (sq_nonneg _)) (fun n ↦
          mul_le_mul_of_nonneg_left (by
            rw [← hpars.tsum_eq]; exact hpars.summable.le_tsum (n + 1) fun _ _ ↦ sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)))
          ((summable_add_one_sq_mul_pow_two hρ.1.le hρ.2).mul_right (‖f‖ ^ 2))
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n ↦
        mul_nonneg (mul_nonneg hρ.1.le h1ρ)
          (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)) (sq_nonneg _)))
        (hsumm.mul_left _)]
      refine tsum_congr fun n ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hρ.1.le h1ρ) (pow_nonneg hρ.1.le _))]
      congr 1; ring
    have hswap : ∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ) =
        ∑' n : ℕ, ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)) *
          ENNReal.ofReal (((n + 1 : ℝ) ^ 2) *
            ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
      exact lintegral_tsum fun n ↦ (by fun_prop : Measurable fun ρ : ℝ ↦
        ENNReal.ofReal (ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)) *
          ENNReal.ofReal (((n + 1 : ℝ) ^ 2) *
            ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2)).aemeasurable
    rw [hswap]
    have hterm : ∀ n : ℕ, ∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ρ * (1 - ρ ^ 2) * ρ ^ (2 * n)) *
            ENNReal.ofReal (((n + 1 : ℝ) ^ 2) *
              ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2) =
        ENNReal.ofReal (((1 / 2 : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2))) *
          ‖DiskHardySpace.taylorCoeffCLM 2 (n + 1) f‖ ^ 2) := fun n ↦ by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioo_mul_one_sub_sq_mul_pow n,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_shift]
    congr 1; rw [hsum_rhs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by push_cast; ring
  have hmeas : AEStronglyMeasurable
      (fun ρ : ℝ ↦ ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hrad_m : AEMeasurable (fun ρ : ℝ ↦ DiskHardySpace.radialMean 2 (deriv f) ρ)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hcongr : (fun ρ : ℝ ↦ ENNReal.ofReal (DiskHardySpace.radialMean 2 (deriv f) ρ)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)]
          fun ρ ↦ radialSliceELpNorm 2 (deriv f) ρ ^ (2 : ℝ) :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
          dsimp only
          have hrm_nn := DiskHardySpace.radialMean_nonneg 2 (deriv f) ρ
          rw [radialSliceELpNorm_eq_ofReal_radialMean (by norm_num) (by norm_num)
            (f.differentiableOn.deriv isOpen_ball).continuousOn hρ.1.le hρ.2, ENNReal.toReal_ofNat,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hrm_nn _) zero_le_two,
            ← Real.rpow_mul hrm_nn, one_div_mul_cancel two_ne_zero, Real.rpow_one]
      exact (((aemeasurable_radialSliceELpNorm 2
        (f.differentiableOn.deriv isOpen_ball)).pow_const (2 : ℝ)).congr
          hcongr.symm).ennreal_toReal.congr (ae_restrict_of_forall_mem measurableSet_Ioo
          fun ρ _ ↦ ENNReal.toReal_ofReal (DiskHardySpace.radialMean_nonneg _ _ _))
    exact ((measurable_id.mul (measurable_const.sub (measurable_id.pow_const 2))).aemeasurable.mul
      hrad_m).aestronglyMeasurable
  have hnn : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (mul_nonneg hρ.1.le (by nlinarith [hρ.1, hρ.2]))
        (DiskHardySpace.radialMean_nonneg _ _ _)
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ * (1 - ρ ^ 2) * DiskHardySpace.radialMean 2 (deriv f) ρ)
      (Ioo (0 : ℝ) 1) volume := by
    refine ⟨hmeas, ?_⟩; rw [HasFiniteIntegral]
    rw [lintegral_congr_ae (hnn.mono fun ρ hρ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg hρ]),
      hlin_eq]
    exact ENNReal.ofReal_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hlin_eq] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
    mul_nonneg (mul_nonneg hρ.1.le (by nlinarith [hρ.1, hρ.2]))
      (DiskHardySpace.radialMean_nonneg _ _ _))
    (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity))).mp hof

/-- **Quantitative $H^2 \to \mathcal{B}^0_{2,2}$ embedding**: for every `f : DiskHardySpace 2`,
`analyticBesovESeminorm 2 2 f ≤ ENNReal.ofReal ‖f‖`. -/
theorem analyticBesovESeminorm_two_two_le_norm (f : DiskHardySpace 2) :
    analyticBesovESeminorm 2 2 f ≤ ENNReal.ofReal ‖f‖ := by
  have hpars := DiskHardySpace.parseval_diskHardySpace_two f
  refine (analyticBesovESeminorm_two_two_le_of_radialMean_tsum f.differentiableOn hpars.summable
    hpars.tsum_eq.le fun ρ hρ ↦ radialMean_two_deriv_eq_tsum f hρ.1.le hρ.2).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg f)]; norm_num

/-- Weakened $H^2 \to \mathcal{B}^0_{2,2}$ bound with factor `2`:
`analyticBesovESeminorm 2 2 f ≤ ENNReal.ofReal 2 * ENNReal.ofReal ‖f‖`. -/
theorem analyticBesovESeminorm_two_two_le_two_mul_norm (f : DiskHardySpace 2) :
    analyticBesovESeminorm 2 2 f ≤ ENNReal.ofReal 2 * ENNReal.ofReal ‖f‖ :=
  (analyticBesovESeminorm_two_two_le_norm f).trans <| by
    rw [← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg f])

/-- For any function `f` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1`,
`analyticBesovESeminorm 2 2 f ≤ ENNReal.ofReal 1`. -/
theorem analyticBesovESeminorm_two_two_le_one_of_norm_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    analyticBesovESeminorm 2 2 f ≤ ENNReal.ofReal 1 := by
  let _ : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have hhardy : DiskHardySpace.SatisfiesHardyBound 2 f :=
    (DiskHardySpace.satisfiesHardyBound_iff 2 f).mpr ⟨1, fun r ⟨hr0, hr1⟩ ↦ by
      rw [DiskHardySpace.radialMean_def]
      calc ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ)
            ∂PolydiscHardyCore.unitCircleMeasure
          ≤ ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure := by
            refine integral_mono
              (((continuous_radialSlice_aux hf.continuousOn hr0 hr1).norm.rpow_const
                fun _ ↦ Or.inr zero_le_two).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun θ ↦ ?_
            exact Real.rpow_le_one (norm_nonneg _) (hbd _ (mul_circleChar_mem_ball hr0 hr1 θ))
              zero_le_two
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]⟩
  let F : DiskHardySpace 2 := DiskHardySpace.mkOfDifferentiableOn f hf hhardy
  have hF_norm : ‖F‖ ≤ 1 := DiskHardySpace.norm_le_of_forall_apply_le F zero_le_one fun z hz ↦ by
    rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]; exact hbd z hz
  rw [analyticBesovESeminorm_congr 2 2 fun z hz ↦
    (DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz).symm]
  exact (analyticBesovESeminorm_two_two_le_norm F).trans (ENNReal.ofReal_le_ofReal hF_norm)

/-- For any function `f` holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1`,
`analyticBesovESeminorm ⊤ ⊤ f ≤ ENNReal.ofReal 1`. -/
theorem analyticBesovESeminorm_top_top_le_one_of_norm_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    analyticBesovESeminorm ⊤ ⊤ f ≤ ENNReal.ofReal 1 := by
  rw [analyticBesovESeminorm_top]; refine iSup_le fun r ↦ ?_
  have h1r : 0 < 1 - r.val := sub_pos.mpr r.property.2
  have hslice : radialSliceELpNorm ⊤ (deriv f) r.val ≤ ENNReal.ofReal ((1 - r.val)⁻¹) := by
    refine radialSliceELpNorm_top_le_of_forall
        (hf.deriv isOpen_ball).continuousOn r.property.1.le r.property.2
      fun θ ↦ ?_
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    set z : ℂ := (r.val : ℂ) * PolydiscHardyCore.circleChar θ
    have hz_norm : ‖z‖ = r.val := by
      dsimp [z]; rw [norm_mul, Complex.norm_of_nonneg r.property.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
    have hle_R : ∀ R : ℝ, 0 < R → R < 1 - r.val → ‖deriv f z‖ ≤ 1 / R := fun R hR0 hR1 ↦ by
      have hsub : closedBall z R ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
        rw [mem_ball_zero_iff]
        have hd : ‖w - z‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hw
        calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ < 1 := by linarith [hz_norm]
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0
        ((hf.mono hsub).diffContOnCl_ball subset_rfl) fun w hw ↦
        hbd w (hsub (sphere_subset_closedBall hw))
    by_contra hlt; push Not at hlt
    have hpos_d : 0 < ‖deriv f z‖ := lt_trans (inv_pos.mpr h1r) hlt
    have hR_lt : ‖deriv f z‖⁻¹ < 1 - r.val := (inv_lt_comm₀ hpos_d h1r).mpr hlt
    set R : ℝ := (‖deriv f z‖⁻¹ + (1 - r.val)) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith [inv_pos.mpr hpos_d]
    have h1 := hle_R R hR0 (by dsimp [R]; linarith)
    rw [one_div] at h1
    have : R⁻¹ < ‖deriv f z‖ := (inv_lt_comm₀ hR0 hpos_d).mpr (by dsimp [R]; linarith)
    linarith
  calc ENNReal.ofReal (1 - r.val) * radialSliceELpNorm ⊤ (deriv f) r.val
      ≤ ENNReal.ofReal (1 - r.val) * ENNReal.ofReal ((1 - r.val)⁻¹) :=
        mul_le_mul_of_nonneg_left hslice zero_le
    _ = ENNReal.ofReal 1 := by rw [← ENNReal.ofReal_mul h1r.le, mul_inv_cancel₀ h1r.ne']

/-- **Bloch–$H^2$ interpolation bound** for `2 ≤ q < ∞`: if `f` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1`, then
`analyticBesovESeminorm (ENNReal.ofReal q) (ENNReal.ofReal q) f ≤`
`ENNReal.ofReal (4 ^ (1 / q) * ((analyticBesovESeminorm ⊤ ⊤ f).toReal) ^ (1 - 2 / q))`. -/
theorem analyticBesovESeminorm_le_of_norm_le_one {q : ℝ} (hq : 2 ≤ q) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    analyticBesovESeminorm (ENNReal.ofReal q) (ENNReal.ofReal q) f ≤
      ENNReal.ofReal
        ((4 : ℝ) ^ (1 / q) * ((analyticBesovESeminorm ⊤ ⊤ f).toReal) ^ (1 - 2 / q)) := by
  have hq0 : 0 < q := by linarith
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have htop_le_one := analyticBesovESeminorm_top_top_le_one_of_norm_le_one hf hbd
  have htop_lt : analyticBesovESeminorm ⊤ ⊤ f < ⊤ := htop_le_one.trans_lt ENNReal.ofReal_lt_top
  set B : ℝ := (analyticBesovESeminorm ⊤ ⊤ f).toReal
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have hB_ofReal : ENNReal.ofReal B = analyticBesovESeminorm ⊤ ⊤ f :=
    ENNReal.ofReal_toReal htop_lt.ne
  have hpt_B : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ θ : AddCircle (1 : ℝ),
      ENNReal.ofReal (1 - ρ) * ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ≤
        ENNReal.ofReal B := fun ρ hρ θ ↦ by
    rw [hB_ofReal, analyticBesovESeminorm_top]
    exact (mul_le_mul_of_nonneg_left
      (enorm_le_radialSliceELpNorm_top (hf.deriv isOpen_ball).continuousOn hρ.1.le hρ.2 θ)
      zero_le).trans (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
        ENNReal.ofReal (1 - s.val) * radialSliceELpNorm ⊤ (deriv f) s.val) ⟨ρ, hρ⟩)
  have h2_lint : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - ρ) * radialSliceELpNorm 2 (deriv f) ρ ^ (2 : ℝ) ≤
      ENNReal.ofReal 4 := by
    have heq : (analyticBesovESeminorm 2 2 f) ^ (2 : ℝ) =
        ∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 - ρ) * radialSliceELpNorm 2 (deriv f) ρ ^ (2 : ℝ) := by
      rw [analyticBesovESeminorm_of_ne_top 2 (by norm_num), ENNReal.toReal_ofNat,
        ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [← heq]
    calc (analyticBesovESeminorm 2 2 f) ^ (2 : ℝ)
        ≤ ENNReal.ofReal 1 ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (analyticBesovESeminorm_two_two_le_one_of_norm_le_one hf hbd)
            zero_le_two
      _ ≤ ENNReal.ofReal 4 := by
          rw [ENNReal.ofReal_one, ENNReal.one_rpow, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hq_lint : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q - 1)) *
          radialSliceELpNorm (ENNReal.ofReal q) (deriv f) ρ ^ q ≤
      ENNReal.ofReal (B ^ (q - 2)) * ENNReal.ofReal 4 := by
    have hstep : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q - 1)) *
            radialSliceELpNorm (ENNReal.ofReal q) (deriv f) ρ ^ q ≤
          ENNReal.ofReal (B ^ (q - 2)) *
            (ENNReal.ofReal (1 - ρ) * radialSliceELpNorm 2 (deriv f) ρ ^ (2 : ℝ)) := fun ρ hρ ↦ by
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
      have hc := continuous_radialSlice_aux (hf.deriv isOpen_ball).continuousOn hρ.1.le hρ.2
      have hrad_q : radialSliceELpNorm (ENNReal.ofReal q) (deriv f) ρ ^ q =
          ∫⁻ θ : AddCircle (1 : ℝ), ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q
            ∂PolydiscHardyCore.unitCircleMeasure := by
        rw [radialSliceELpNorm_def, eLpNorm_eq_eLpNorm' hq_ne hq_top hc.aestronglyMeasurable,
          eLpNorm', ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      have hrad_2 : radialSliceELpNorm 2 (deriv f) ρ ^ (2 : ℝ) =
          ∫⁻ θ : AddCircle (1 : ℝ), ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ)
            ∂PolydiscHardyCore.unitCircleMeasure := by
        rw [radialSliceELpNorm_def, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
          hc.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      rw [hrad_q, hrad_2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun θ ↦ ?_
      have hsplit_1 : ENNReal.ofReal ((1 - ρ) ^ (q - 1)) =
          ENNReal.ofReal (1 - ρ) ^ (q - 2) * ENNReal.ofReal (1 - ρ) := by
        rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one h1ρ.ne',
          ENNReal.ofReal_mul (Real.rpow_nonneg h1ρ.le _),
          ENNReal.ofReal_rpow_of_nonneg h1ρ.le (by linarith)]
      have hsplit_d : ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q =
          ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (q - 2) *
            ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ) := by
        conv_lhs =>
          rw [show q = (q - 2) + 2 by ring,
            ENNReal.rpow_add_of_nonneg (q - 2) 2 (by linarith) zero_le_two]
      rw [hsplit_1, hsplit_d]
      calc (ENNReal.ofReal (1 - ρ) ^ (q - 2) * ENNReal.ofReal (1 - ρ)) *
              (‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (q - 2) *
                ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ))
          = (ENNReal.ofReal (1 - ρ) * ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ) ^
                (q - 2) *
              (ENNReal.ofReal (1 - ρ) *
                ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; ring
        _ ≤ ENNReal.ofReal B ^ (q - 2) *
              (ENNReal.ofReal (1 - ρ) *
                ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hpt_B ρ hρ θ) (by linarith)) zero_le
        _ = ENNReal.ofReal (B ^ (q - 2)) * ENNReal.ofReal (1 - ρ) *
              ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hB_nn (by linarith), mul_assoc]
    calc ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - ρ) ^ (q - 1)) *
            radialSliceELpNorm (ENNReal.ofReal q) (deriv f) ρ ^ q
        ≤ ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (B ^ (q - 2)) *
              (ENNReal.ofReal (1 - ρ) * radialSliceELpNorm 2 (deriv f) ρ ^ (2 : ℝ)) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hstep)
      _ = ENNReal.ofReal (B ^ (q - 2)) * ∫⁻ ρ in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (1 - ρ) * radialSliceELpNorm 2 (deriv f) ρ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (B ^ (q - 2)) * ENNReal.ofReal 4 :=
          mul_le_mul_of_nonneg_left h2_lint zero_le
  rw [analyticBesovESeminorm_of_ne_top (ENNReal.ofReal q) hq_top, ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - ρ) ^ (q - 1)) *
          radialSliceELpNorm (ENNReal.ofReal q) (deriv f) ρ ^ q) ^ (1 / q)
      ≤ (ENNReal.ofReal (B ^ (q - 2)) * ENNReal.ofReal 4) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hq_lint (by positivity)
    _ = ENNReal.ofReal ((4 : ℝ) ^ (1 / q) * B ^ (1 - 2 / q)) := by
        have h1q : 0 ≤ 1 / q := by positivity
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1q,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB_nn _) h1q,
          ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) h1q,
          ← Real.rpow_mul hB_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB_nn _), mul_comm]
        congr 2; field_simp [hq0.ne']

end ParsevalAndInterpolation

/-! ### Section 2: Elementary Embedding $\mathcal{B}^0_{1,1} \hookrightarrow H^1$ via Radial FTC -/

section EmbeddingOne

/-- Radial FTC bound: for `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `r ∈ [0, 1)`,
`DiskHardySpace.radialMean 1 f r ≤ ‖f 0‖ + (analyticBesovESeminorm 1 1 f).toReal`
whenever `analyticBesovESeminorm 1 1 f < ⊤`. -/
theorem radialMean_one_le_of_besov_one_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : analyticBesovESeminorm 1 1 f < ⊤) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean 1 f r ≤ ‖f 0‖ + (analyticBesovESeminorm 1 1 f).toReal := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤
        ‖f 0‖ + ∫ ρ in (0 : ℝ)..r, ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ := by
    intro θ; set u : ℂ := PolydiscHardyCore.circleChar θ
    have hu_norm : ‖u‖ = 1 := PolydiscHardyCore.norm_circleChar θ
    have hpath : ∀ ρ ∈ uIcc (0 : ℝ) r, (ρ : ℂ) * u ∈ ball (0 : ℂ) 1 := fun ρ hρ ↦ by
      rw [uIcc_of_le hr0] at hρ
      exact mul_circleChar_mem_ball hρ.1 (hρ.2.trans_lt hr1) θ
    have hcont : ContinuousOn (fun ρ : ℝ ↦ deriv f ((ρ : ℂ) * u) * u) (uIcc (0 : ℝ) r) :=
      ((hf.deriv isOpen_ball).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hpath).mul continuousOn_const
    have hftc : ∫ ρ in (0 : ℝ)..r, deriv f ((ρ : ℂ) * u) * u = f ((r : ℂ) * u) - f 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ hρ ↦
        (show HasDerivAt (fun s : ℂ ↦ f (s * u)) (deriv f ((ρ : ℂ) * u) * u) (ρ : ℂ) by
          simpa [Function.comp_def] using
            (hf.differentiableAt (isOpen_ball.mem_nhds (hpath ρ hρ))).hasDerivAt.comp (ρ : ℂ)
              ((hasDerivAt_id (ρ : ℂ)).mul_const u)).comp_ofReal) hcont.intervalIntegrable]
      simp
    calc ‖f ((r : ℂ) * u)‖ = ‖f 0 + (f ((r : ℂ) * u) - f 0)‖ := by ring_nf
      _ ≤ ‖f 0‖ + ‖f ((r : ℂ) * u) - f 0‖ := norm_add_le _ _
      _ = ‖f 0‖ + ‖∫ ρ in (0 : ℝ)..r, deriv f ((ρ : ℂ) * u) * u‖ := by rw [hftc]
      _ ≤ ‖f 0‖ + ∫ ρ in (0 : ℝ)..r, ‖deriv f ((ρ : ℂ) * u) * u‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm hr0
      _ = ‖f 0‖ + ∫ ρ in (0 : ℝ)..r, ‖deriv f ((ρ : ℂ) * u)‖ := by
          congr 1
          exact intervalIntegral.integral_congr fun _ _ ↦ by rw [norm_mul, hu_norm, mul_one]
  have hofReal_le : ENNReal.ofReal (DiskHardySpace.radialMean 1 f r) ≤
      ENNReal.ofReal ‖f 0‖ + analyticBesovESeminorm 1 1 f := by
    have hc_f := (continuous_radialSlice_aux hf.continuousOn hr0 hr1).norm
    rw [DiskHardySpace.radialMean_def,
      show ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (1 : ℝ) ∂μ =
        ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ from
        integral_congr_ae (Eventually.of_forall fun _ ↦ Real.rpow_one _),
      ofReal_integral_eq_lintegral_ofReal
        (hc_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    have hpt_e : ∀ θ : AddCircle (1 : ℝ),
        ENNReal.ofReal ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤
          ENNReal.ofReal ‖f 0‖ + ∫⁻ ρ in Ioo (0 : ℝ) r,
            ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ := fun θ ↦ by
      refine (ENNReal.ofReal_le_ofReal (hpt θ)).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _)
        (intervalIntegral.integral_nonneg hr0 fun _ _ ↦ norm_nonneg _)]
      gcongr; rw [intervalIntegral.integral_of_le hr0, integral_Ioc_eq_integral_Ioo]
      have hcont_d : ContinuousOn (fun ρ : ℝ ↦
          ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖) (Icc 0 r) :=
        ((hf.deriv isOpen_ball).continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
          fun ρ (hρ : ρ ∈ Icc (0 : ℝ) r) ↦
            mul_circleChar_mem_ball hρ.1 (hρ.2.trans_lt hr1) θ).norm
      rw [ofReal_integral_eq_lintegral_ofReal
        (hcont_d.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ norm_nonneg _)]
      exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ofReal_norm _)
    have hmeas_F : AEMeasurable (Function.uncurry fun (θ : AddCircle (1 : ℝ)) (ρ : ℝ) ↦
        ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ)
        (μ.prod (volume.restrict (Ioo (0 : ℝ) r))) := by
      rw [show μ.prod (volume.restrict (Ioo (0 : ℝ) r)) =
          (μ.prod volume).restrict (univ ×ˢ Ioo (0 : ℝ) r) by
        rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.restrict_univ]]
      exact (continuous_eNorm.comp_continuousOn ((hf.deriv isOpen_ball).continuousOn.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          (PolydiscHardyCore.continuous_circleChar.comp continuous_fst)).continuousOn
        fun p (hp : p ∈ (univ : Set (AddCircle (1 : ℝ))) ×ˢ Ioo (0 : ℝ) r) ↦
          mul_circleChar_mem_ball hp.2.1.le (hp.2.2.trans hr1) p.1)).aemeasurable
        (MeasurableSet.univ.prod measurableSet_Ioo)
    calc ∫⁻ θ, ENNReal.ofReal ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂μ
        ≤ ∫⁻ θ, (ENNReal.ofReal ‖f 0‖ + ∫⁻ ρ in Ioo (0 : ℝ) r,
            ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ) ∂μ := lintegral_mono hpt_e
      _ = ENNReal.ofReal ‖f 0‖ + ∫⁻ ρ in Ioo (0 : ℝ) r,
            ∫⁻ θ, ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_lintegral_swap hmeas_F]
      _ = ENNReal.ofReal ‖f 0‖ + ∫⁻ ρ in Ioo (0 : ℝ) r, radialSliceELpNorm 1 (deriv f) ρ := by
          congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
          rw [radialSliceELpNorm_def]
          exact (eLpNorm_one_eq_lintegral_eNorm
            (continuous_radialSlice_aux (hf.deriv isOpen_ball).continuousOn hρ.1.le
              (hρ.2.trans hr1)).aestronglyMeasurable).symm
      _ ≤ ENNReal.ofReal ‖f 0‖ + ∫⁻ ρ in Ioo (0 : ℝ) 1, radialSliceELpNorm 1 (deriv f) ρ := by
          gcongr
      _ = ENNReal.ofReal ‖f 0‖ + analyticBesovESeminorm 1 1 f := by
          congr 1; rw [analyticBesovESeminorm_of_ne_top 1 ENNReal.one_ne_top, ENNReal.toReal_one,
            sub_self, div_one, ENNReal.rpow_one]
          exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            simp [Real.rpow_zero, ENNReal.rpow_one]
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin.ne⟩)
    hofReal_le
  rwa [ENNReal.toReal_ofReal (DiskHardySpace.radialMean_nonneg _ _ _),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hfin.ne, ENNReal.toReal_ofReal (norm_nonneg _)]
    at hreal

end EmbeddingOne

end Complex
