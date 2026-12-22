/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Fourier.Hardy.DiskFunction

/-!
# Radial Density, $H^2$ Parseval, and Isometric Boundary $L^p$ Embedding

This module develops the deeper structural theory of `Complex.DiskHardySpace p` (`1 ≤ p < ∞`):
$H^2$ Parseval (`parseval_diskHardySpace_two`, `norm_apply_le_two`), strong radial dilation
convergence (`tendsto_radDil`) and polynomial norm-density (`dense_span_monomial`), and the
isometric boundary $L^p$ embedding (`boundaryLp`, `tendsto_radialSliceLp_boundaryLp`,
`integral_boundaryLp_mul_star_fourier`, `fourierCoeff_boundaryLp_nat`).

## References

* Jianjun Jin, *On the Hilbert-type operators acting from function spaces into sequence spaces*,
  arXiv:2206.07265 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex.DiskHardySpace

/-! ### Section 1: $H^2$ Parseval and Strong Radial Convergence -/

section RadialDilationAndParseval

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out

private lemma hp_ge_one : (1 : ℝ) ≤ p := Fact.out

private lemma circleChar_eq_toCircle (t : AddCircle (1 : ℝ)) :
    circleChar t = (AddCircle.toCircle t : ℂ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circleChar_def, AddCircle.fourier_apply, one_zsmul]

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hr1

private lemma mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1

private lemma continuous_radialSlice {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar θ)) :=
  hg.comp_continuous (continuous_const.mul continuous_circleChar) (mul_circleChar_mem_ball hr0 hr1)

private lemma integrable_radialSlice_norm_rpow {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {q r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Integrable (fun θ ↦ ‖g ((r : ℂ) * circleChar θ)‖ ^ q) unitCircleMeasure :=
  ((continuous_radialSlice hg hr0 hr1).norm.rpow_const fun _ ↦
    Or.inr hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma lintegral_radialSlice_enorm_rpow {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {q r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : (∫⁻ θ, ‖g ((r : ℂ) * circleChar θ)‖ₑ ^ q ∂unitCircleMeasure) =
      ENNReal.ofReal (radialMean q g r) := by
  rw [radialMean_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_radialSlice_norm_rpow hg hq hr0 hr1)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) q)]
  exact lintegral_congr fun θ ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hq]

private lemma exists_tauCetiHardySpace_eq (f : DiskHardySpace 2) :
    ∃ x : TauCeti.HardySpace, (∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = f z) ∧
      (∀ n : ℕ, AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        taylorCoeffCLM 2 n f) ∧ ‖x‖ = ‖f‖ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let c : ℕ → ℂ := fun n ↦ taylorCoeffCLM 2 n f
  have hfin_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ ‖f‖ ^ 2 := fun N ↦ by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)).tendsto 1).mono_left
          nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    let g_r : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun t ↦ f ((r : ℂ) * circleChar t), continuous_radialSlice f.continuousOn hr0.le hr1⟩
    let gL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g_r
    have hsum_abs := summable_norm_taylorCoeff_mul_pow f hr0.le hr1
    have hsumm : Summable (fun n : ℕ ↦ (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ)) :=
      Summable.of_norm_bounded hsum_abs fun n ↦ by
        rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg
            hr0.le]
    have hg_series : g_r = ∑' n : ℕ, (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ) := by
      ext t; rw [tsum_apply hsumm]
      refine ((hasSum_taylorCoeffCLM_mul_pow f
        (mul_circleChar_mem_ball hr0.le hr1 t)).tsum_eq.symm).trans ?_
      congr 1; funext n; simp only [_root_.smul_apply, smul_eq_mul, mul_pow,
        circleChar_pow]; ring
    have htoLp : gL2 = ∑' k : ℕ, (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T := 1) (k : ℤ) := by
      dsimp [gL2]; rw [hg_series, ContinuousLinearMap.map_tsum _ hsumm]
      congr 1; funext k; simp [AddCircle.coe_fourierBasis]
    have hsumm_L2 :
        Summable (fun k : ℕ ↦ (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T := 1) (k : ℤ)) :=
      Summable.of_norm_bounded hsum_abs fun k ↦ by
        rw [norm_smul, (AddCircle.fourierBasis (T :=
            1)).orthonormal.1 (k : ℤ), mul_one, norm_mul, norm_pow,
          Complex.norm_of_nonneg hr0.le]
    have hcoeff : ∀ n : ℕ, AddCircle.fourierCoeff gL2 (n : ℤ) = c n * (r : ℂ) ^ n := fun n ↦ by
      rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply, htoLp, ←
          innerSL_apply_apply ℂ,
        ContinuousLinearMap.map_tsum _ hsumm_L2, tsum_eq_single n fun m hm ↦ by
          rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
            (orthonormal_iff_ite.mp
              (AddCircle.fourierBasis (T := 1)).orthonormal (n : ℤ) (m : ℤ)).trans
              (ite_eq_right (by omega)), mul_zero],
        innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
        inner_self_eq_one_of_norm_eq_one
          ((AddCircle.fourierBasis (T := 1)).orthonormal.1 (n : ℤ)), mul_one]
    have hnorm_gL2 : ‖gL2‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc ∫ t : AddCircle (1 : ℝ), ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle
          = ∫ t : AddCircle (1 : ℝ), ‖g_r t‖ ^ 2 ∂AddCircle.haarAddCircle :=
            integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
              AddCircle.haarAddCircle g_r).mono fun t ht ↦ by dsimp only [gL2]; rw [ht])
        _ ≤ ‖f‖ ^ 2 := by
            simpa only [radialMean_def, unitCircleMeasure_def, g_r, ContinuousMap.coe_mk,
              Real.rpow_two] using radialMean_le_norm_rpow f ⟨hr0.le, hr1⟩
    have hsumZ : Summable (fun k : ℤ ↦ ‖AddCircle.fourierCoeff gL2 k‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, AddCircle.fourierBasis_repr] using
        (lp.memℓp ((AddCircle.fourierBasis (T := 1)).repr gL2)).summable (by norm_num)
    calc ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)
        = ∑ k ∈ (Finset.range N).image Int.ofNat, ‖AddCircle.fourierCoeff gL2 k‖ ^ 2 := by
          rw [Finset.sum_image (f := fun k : ℤ ↦ ‖AddCircle.fourierCoeff gL2 k‖ ^ 2)
            fun _ _ _ _ h ↦ Int.ofNat.inj h]
          exact Finset.sum_congr rfl fun n _ ↦ by
            rw [Int.ofNat_eq_natCast, hcoeff n, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le,
              mul_pow, ← pow_mul, mul_comm n 2]
      _ ≤ ∑' k : ℤ, ‖AddCircle.fourierCoeff gL2 k‖ ^ 2 :=
          hsumZ.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ = ‖gL2‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((AddCircle.fourierBasis (T :=
              1)).repr gL2)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
            AddCircle.fourierBasis_repr] at h; exact h.symm
      _ ≤ ‖f‖ ^ 2 := hnorm_gL2
  have hc_lp : Memℓp c 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le)
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  have hx_coeff : ∀ n : ℕ,
      AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n = c n := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    simp only [x, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  have hx_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = f z := fun z hz ↦ by
    rw [TauCeti.HardySpace.diskFunction_def]; simp_rw [hx_coeff]
    exact (hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq
  refine ⟨x, hx_disk, hx_coeff, ?_⟩
  have hcongr : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r = radialMean 2 f r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r
    simp only [add_zero] at h1
    rw [← h1, radialMean_def, unitCircleMeasure_def]; congr 1; funext t
    rw [circleChar_eq_toCircle,
      hx_disk _ (circleChar_eq_toCircle t ▸ mul_circleChar_mem_ball hr0.le hr1 t), Real.rpow_two]
  have hsq : ‖x‖ ^ 2 = ‖f‖ ^ 2 := tendsto_nhds_unique
    (x.tendsto_circleAverage_norm_sq_diskFunction.congr' hcongr)
    (by simpa only [Real.rpow_two] using tendsto_radialMean f)
  nlinarith [norm_nonneg x, norm_nonneg f]

/-- **Parseval's identity in $H^2(\mathbb{D})$**: the squared norms of the Taylor coefficients of
`f : DiskHardySpace 2` sum to `‖f‖ ^ 2`. -/
theorem parseval_diskHardySpace_two (f : DiskHardySpace 2) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2) (‖f‖ ^ 2) := by
  obtain ⟨x, _, hx_coeff, hx_norm⟩ := exists_tauCetiHardySpace_eq f
  have hsum : Summable (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, TauCeti.hardyBasis_repr, hx_coeff] using
      (lp.memℓp (TauCeti.hardyBasis.repr x)).summable (by norm_num)
  have htsum := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    TauCeti.hardyBasis_repr, hx_coeff, hx_norm] at htsum
  rw [htsum]; exact hsum.hasSum

/-- **Sharp $H^2$ reproducing-kernel bound**: for `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖f‖`. -/
theorem norm_apply_le_two (f : DiskHardySpace 2) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖f‖ := by
  obtain ⟨x, hx_disk, _, hx_norm⟩ := exists_tauCetiHardySpace_eq f
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h := x.norm_diskFunction_le hz1
  rw [hx_disk z hz, hx_norm] at h
  exact h.trans_eq <| by
    rw [div_eq_mul_inv, mul_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by nlinarith [norm_nonneg z] : (0 : ℝ) ≤ 1 - ‖z‖ ^ 2)]

private lemma poissonKernel_le_of_norm_ge {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    {ψ : AddCircle (1 : ℝ)} {δ : ℝ} (hδ : 0 < δ) (hψ : δ ≤ ‖ψ‖) :
    poissonKernel r ψ ≤ 2 * (1 - r) / δ ^ 2 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective ψ
  set v : ℝ := u - round u
  have hv_coe : (v : AddCircle (1 : ℝ)) = ψ := by
    rw [← hu]
    change ((u - (round u : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = ‖ψ‖ := by rw [← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_ge : δ ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * circleChar ψ‖ ^ 2 := by
    rw [← hv_coe, circleChar_coe_real, show 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) =
      Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) by push_cast; ring,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_comm Complex.I ((2 * Real.pi * v : ℝ) : ℂ)]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    have hsq : 4 * δ ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
      have hdv : δ ≤ |v| := hv_abs.symm ▸ hψ
      rw [← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * v), Real.sin_sq_add_cos_sq (Real.pi * v),
      sq_nonneg (1 - r)]
  rw [poissonKernel_def]
  exact (div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos hδ) hden_ge).trans
    (div_le_div_of_nonneg_right (by nlinarith) (sq_pos_of_pos hδ).le)

private noncomputable def poissonConv (r : ℝ) (g : AddCircle (1 : ℝ) → ℂ)
    (φ : AddCircle (1 : ℝ)) : ℂ :=
  ∫ ψ, poissonKernel r ψ • g (φ - ψ) ∂unitCircleMeasure

private lemma measurePreserving_subLeft_unitCircle (φ : AddCircle (1 : ℝ)) :
    MeasurePreserving (MeasurableEquiv.subLeft φ) unitCircleMeasure unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change MeasurePreserving (fun ψ : AddCircle (1 : ℝ) ↦ φ - ψ)
    unitCircleMeasure unitCircleMeasure
  rw [show (fun ψ : AddCircle (1 : ℝ) ↦ φ - ψ) = (· + φ) ∘ Neg.neg from
    funext fun ψ ↦ sub_eq_neg_add φ ψ, unitCircleMeasure_def]
  exact (measurePreserving_add_right _ φ).comp (Measure.measurePreserving_neg _)

private lemma integrable_poissonKernel_smul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : AddCircle (1 : ℝ) → ℂ} (hg : Integrable g unitCircleMeasure)
    (φ : AddCircle (1 : ℝ)) :
    Integrable (fun ψ ↦ poissonKernel r ψ • g (φ - ψ)) unitCircleMeasure := by
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_poissonKernel hr0 hr1).continuousOn
  have hg_comp := (measurePreserving_subLeft_unitCircle φ).integrable_comp_of_integrable hg
  refine Integrable.mono' (hg_comp.norm.const_mul MK)
    ((continuous_poissonKernel hr0 hr1).aestronglyMeasurable.smul
      hg_comp.aestronglyMeasurable) (Eventually.of_forall fun ψ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 ψ)]
  exact mul_le_mul_of_nonneg_right (by
    simpa [Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 ψ)] using
      hMK ψ (mem_univ ψ)) (norm_nonneg _)

private lemma poissonConv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g₁ g₂ : AddCircle (1 : ℝ) → ℂ} (hg₁ : Integrable g₁ unitCircleMeasure)
    (hg₂ : Integrable g₂ unitCircleMeasure) (φ : AddCircle (1 : ℝ)) :
    poissonConv r (g₁ - g₂) φ = poissonConv r g₁ φ - poissonConv r g₂ φ := by
  unfold poissonConv
  rw [← integral_sub (integrable_poissonKernel_smul hr0 hr1 hg₁ φ)
    (integrable_poissonKernel_smul hr0 hr1 hg₂ φ)]
  congr 1; funext ψ; exact smul_sub _ _ _

private lemma qmp_sub_unitCircle : QuasiMeasurePreserving
    (fun x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ x.1 - x.2)
    (unitCircleMeasure.prod unitCircleMeasure) unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [unitCircleMeasure_def]
  exact MeasureTheory.quasiMeasurePreserving_sub_of_right_invariant _ _

private lemma aestronglyMeasurable_poissonConv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : AddCircle (1 : ℝ) → ℂ} (hg : AEStronglyMeasurable g unitCircleMeasure) :
    AEStronglyMeasurable (poissonConv r g) unitCircleMeasure :=
  (((continuous_poissonKernel hr0 hr1).aestronglyMeasurable.comp_snd).smul
    (hg.comp_quasiMeasurePreserving qmp_sub_unitCircle)).integral_prod_right'

private lemma eLpNorm_poissonConv_le {q : ℝ} (hq : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {g : AddCircle (1 : ℝ) → ℂ}
    (hg : AEStronglyMeasurable g unitCircleMeasure) :
    eLpNorm (poissonConv r g) (ENNReal.ofReal q) unitCircleMeasure ≤
      eLpNorm g (ENNReal.ofReal q) unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  set μ := unitCircleMeasure
  set K : AddCircle (1 : ℝ) → ℝ≥0∞ := fun ψ ↦ ENNReal.ofReal (poissonKernel r ψ)
  have hp0_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  rw [eLpNorm_eq_eLpNorm' hp0_ne ENNReal.ofReal_ne_top
        (aestronglyMeasurable_poissonConv hr0 hr1 hg),
    eLpNorm_eq_eLpNorm' hp0_ne ENNReal.ofReal_ne_top hg, eLpNorm', eLpNorm',
    ENNReal.toReal_ofReal hq0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hK_meas : Measurable K := ENNReal.measurable_ofReal.comp
    (continuous_poissonKernel hr0 hr1).measurable
  have hK_lint : ∫⁻ ψ, K ψ ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_poissonKernel hr0 hr1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall (poissonKernel_nonneg hr0 hr1)), integral_poissonKernel hr0 hr1,
      ENNReal.ofReal_one]
  have hpt : ∀ φ, ‖poissonConv r g φ‖ₑ ^ q ≤
      ∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ^ q ∂μ := fun φ ↦ by
    have h1 : ‖poissonConv r g φ‖ₑ ≤ ∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ∂μ :=
      (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun ψ ↦ by
        rw [eNorm_smul, Real.eNorm_eq_ofReal (poissonKernel_nonneg hr0 hr1 ψ)])
    rcases eq_or_lt_of_le hq with rfl | hq1
    · simpa [ENNReal.rpow_one] using h1
    · have hpq : q.HolderConjugate (Real.conjExponent q) := .conjExponent hq1
      let F₁ : AddCircle (1 : ℝ) → ℝ≥0∞ :=
        fun ψ ↦ K ψ ^ (1 / q) * ‖g (φ - ψ)‖ₑ
      let F₂ : AddCircle (1 : ℝ) → ℝ≥0∞ := fun ψ ↦ K ψ ^ (1 / Real.conjExponent q)
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
        ((hK_meas.aemeasurable.pow_const (1 / q)).mul (hg.eNorm.comp_quasiMeasurePreserving
          (measurePreserving_subLeft_unitCircle φ).quasiMeasurePreserving))
        (hK_meas.aemeasurable.pow_const (1 / Real.conjExponent q))
      have hL : ∫⁻ ψ, F₁ ψ ^ q ∂μ = ∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ^ q ∂μ :=
        lintegral_congr fun ψ ↦ by
          dsimp only [F₁]; rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      have hR : ∫⁻ ψ, F₂ ψ ^ Real.conjExponent q ∂μ = 1 := by
        rw [← hK_lint]; exact lintegral_congr fun ψ ↦ by
          dsimp only [F₂]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.pos.ne',
            ENNReal.rpow_one]
      have h2 : ∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ∂μ ≤
          (∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ^ q ∂μ) ^ (1 / q) :=
        calc ∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ∂μ
            = ∫⁻ ψ, (F₁ * F₂) ψ ∂μ := lintegral_congr fun ψ ↦ by
              dsimp only [Pi.mul_apply, F₁, F₂]
              rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _
                (one_div_nonneg.mpr hq0.le) (one_div_nonneg.mpr hpq.symm.pos.le),
                hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
          _ ≤ (∫⁻ ψ, F₁ ψ ^ q ∂μ) ^ (1 / q) *
              (∫⁻ ψ, F₂ ψ ^ Real.conjExponent q ∂μ) ^ (1 / Real.conjExponent q) := hhold
          _ = (∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ^ q ∂μ) ^ (1 / q) := by
              rw [hL, hR, ENNReal.one_rpow, mul_one]
      exact (ENNReal.rpow_le_rpow (h1.trans h2) hq0.le).trans_eq (by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one])
  have hjoint : AEMeasurable
      (Function.uncurry fun φ ψ : AddCircle (1 : ℝ) ↦ K ψ * ‖g (φ - ψ)‖ₑ ^ q)
      (μ.prod μ) :=
    (hK_meas.comp measurable_snd).aemeasurable.mul
      ((hg.eNorm.comp_quasiMeasurePreserving qmp_sub_unitCircle).pow_const q)
  calc ∫⁻ φ, ‖poissonConv r g φ‖ₑ ^ q ∂μ
      ≤ ∫⁻ φ, ∫⁻ ψ, K ψ * ‖g (φ - ψ)‖ₑ ^ q ∂μ ∂μ := lintegral_mono hpt
    _ = ∫⁻ ψ, ∫⁻ φ, K ψ * ‖g (φ - ψ)‖ₑ ^ q ∂μ ∂μ :=
        lintegral_lintegral_swap hjoint
    _ = ∫⁻ t, ‖g t‖ₑ ^ q ∂μ := by
        have hinner : ∀ ψ, ∫⁻ φ, K ψ * ‖g (φ - ψ)‖ₑ ^ q ∂μ =
            K ψ * ∫⁻ t, ‖g t‖ₑ ^ q ∂μ := fun ψ ↦ by
          have hmpφ : MeasurePreserving (MeasurableEquiv.subRight ψ) μ μ := by
            dsimp [μ]; rw [unitCircleMeasure_def]; exact measurePreserving_sub_right _ ψ
          have hmeas : AEMeasurable (fun φ ↦ ‖g (φ - ψ)‖ₑ ^ q) μ :=
            (hg.eNorm.pow_const q).comp_quasiMeasurePreserving hmpφ.quasiMeasurePreserving
          rw [lintegral_const_mul'' _ hmeas]
          congr 1; exact hmpφ.lintegral_comp_emb
            (MeasurableEquiv.subRight ψ).measurableEmbedding (fun t ↦ ‖g t‖ₑ ^ q)
        simp_rw [hinner]; rw [lintegral_mul_const'' _ hK_meas.aemeasurable, hK_lint, one_mul]

private lemma diskFunction_eq_poissonConv (x : TauCeti.HardySpace) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    x.diskFunction ((r : ℂ) * circleChar φ) =
      poissonConv r (fun t ↦ (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) φ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := unitCircleMeasure
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_poissonKernel hr0 hr1).continuousOn
  have hMK_nn : 0 ≤ MK := (norm_nonneg _).trans (hMK 0 (mem_univ 0))
  have hlim_L : Tendsto (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * ((r : ℂ) * circleChar φ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (x.diskFunction ((r : ℂ) * circleChar φ))) := by
    have hc : ContinuousAt
        (fun ρ : ℝ ↦ x.diskFunction ((ρ : ℂ) * ((r : ℂ) * circleChar φ))) 1 :=
      (x.analyticOnNhd_diskFunction _ (mul_circleChar_mem_ball hr0 hr1 φ)).continuousAt.comp_of_eq
        (Continuous.continuousAt (by fun_prop)) (one_mul _)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmp := measurePreserving_subLeft_unitCircle φ
  have hx_int : Integrable (fun t ↦ (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) μ := by
    dsimp [μ]; rw [unitCircleMeasure_def]
    exact (Lp.memLp (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))).integrable one_le_two
  have hlim_R : Tendsto (fun ρ : ℝ ↦ poissonConv r (fun t ↦ x.diskFunction
        ((ρ : ℂ) * circleChar t)) φ) (𝓝[<] (1 : ℝ))
      (𝓝 (poissonConv r (fun t ↦
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa [Function.comp_def] using ((ENNReal.continuousAt_toReal
        ENNReal.zero_ne_top).tendsto.comp x.tendsto_eLpNorm_diskFunction_sub).const_mul MK)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
    have hcont_ρ := continuous_radialSlice x.analyticOnNhd_diskFunction.continuousOn hρ0.le hρ1
    have hρ_int : Integrable (fun t ↦ x.diskFunction ((ρ : ℂ) * circleChar t)) μ :=
      hcont_ρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let d : AddCircle (1 : ℝ) → ℂ := fun t ↦ x.diskFunction ((ρ : ℂ) * circleChar t) -
      (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t
    have hd_int : Integrable d μ := hρ_int.sub hx_int
    rw [← poissonConv_sub hr0 hr1 hρ_int hx_int φ]
    have hle1 : ‖poissonConv r d φ‖ ≤ MK * ∫ t, ‖d t‖ ∂μ := by
      unfold poissonConv
      calc ‖∫ ψ, poissonKernel r ψ • d (φ - ψ) ∂μ‖
          ≤ ∫ ψ, ‖poissonKernel r ψ • d (φ - ψ)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ψ, MK * ‖d (φ - ψ)‖ ∂μ := integral_mono
            (integrable_poissonKernel_smul hr0 hr1 hd_int φ).norm
            ((hmp.integrable_comp_of_integrable hd_int).norm.const_mul MK) fun ψ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 ψ)]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              simpa [Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1 ψ)] using
                hMK ψ (mem_univ ψ)
        _ = MK * ∫ t, ‖d t‖ ∂μ := by
            rw [integral_const_mul]; congr 1; exact hmp.integral_comp' (fun t ↦ ‖d t‖)
    refine hle1.trans (mul_le_mul_of_nonneg_left ?_ hMK_nn)
    have hd_mem2 : MemLp d 2 AddCircle.haarAddCircle := by
      obtain ⟨Md, hMd⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_ρ.continuousOn
      exact (MemLp.of_bound hcont_ρ.aestronglyMeasurable Md
        (Eventually.of_forall fun t ↦ hMd t (mem_univ t))).sub (Lp.memLp _)
    have hd_int_h : Integrable d AddCircle.haarAddCircle := by
      dsimp [μ] at hd_int; rwa [unitCircleMeasure_def] at hd_int
    have hL1_eq : ∫ t, ‖d t‖ ∂μ = (eLpNorm d 1 AddCircle.haarAddCircle).toReal := by
      dsimp [μ]; rw [unitCircleMeasure_def, eLpNorm_one_eq_lintegral_eNorm
        hd_mem2.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_eNorm hd_int_h,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq_d : eLpNorm d 2 AddCircle.haarAddCircle = eLpNorm (fun t ↦ x.diskFunction
        ((ρ : ℂ) * (AddCircle.toCircle t : ℂ)) -
          (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) 2 AddCircle.haarAddCircle := by
      congr 1; funext t; dsimp [d]; rw [circleChar_eq_toCircle]
    rw [hL1_eq, ← heq_d]
    exact ENNReal.toReal_mono hd_mem2.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  refine tendsto_nhds_unique hlim_L (hlim_R.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
  have hF_diff : DifferentiableOn ℂ (fun z : ℂ ↦ x.diskFunction ((ρ : ℂ) * z))
      (ball 0 ρ⁻¹) :=
    x.analyticOnNhd_diskFunction.differentiableOn.comp
      ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hρ0).trans_eq
          (mul_inv_cancel₀ hρ0.ne')
  have hsub := hmp.integral_comp' (fun ψ ↦ poissonKernel r (φ - ψ) •
    x.diskFunction ((ρ : ℂ) * circleChar ψ))
  have hsub_eq : (fun ψ ↦ poissonKernel r (φ - (φ - ψ)) •
      x.diskFunction ((ρ : ℂ) * circleChar (φ - ψ))) =
      fun ψ ↦ poissonKernel r ψ • x.diskFunction ((ρ : ℂ) * circleChar (φ - ψ)) :=
    funext fun ψ ↦ by rw [sub_sub_cancel]
  unfold poissonConv; rw [← hsub_eq]
  exact hsub.trans (poissonIntegral_of_differentiableOn ((one_lt_inv₀ hρ0).mpr hρ1) hF_diff
    hr0 hr1 φ)

omit [Fact (1 ≤ p)] in
private lemma eLpNorm_toReal_eq_radialMean_rpow {q : ℝ} (hq : 0 < q) (f : DiskHardySpace p)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (eLpNorm (fun θ ↦ f ((r : ℂ) * circleChar θ)) (ENNReal.ofReal q)
      unitCircleMeasure).toReal = (radialMean q f r) ^ (1 / q) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      (continuous_radialSlice f.continuousOn hr.1 hr.2).aestronglyMeasurable,
    eLpNorm', ENNReal.toReal_ofReal hq.le, lintegral_radialSlice_enorm_rpow f.continuousOn hq.le
      hr.1 hr.2, ENNReal.ofReal_rpow_of_nonneg (radialMean_nonneg q f r) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (radialMean_nonneg q f r) _)]

private lemma tendsto_one_sub_div_add_two {a : ℝ} (ha : a < 1) :
    (∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1) ∧
    Tendsto (fun k : ℕ ↦ 1 - (1 - a) / ((k : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  have hmem : ∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1 := fun k ↦ by
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    exact ⟨by linarith [div_lt_self (sub_pos.mpr ha) hgt1],
      by linarith [div_pos (sub_pos.mpr ha) (zero_lt_one.trans hgt1)]⟩
  refine ⟨hmem, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hmem k).2⟩⟩
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - a))

private lemma exists_boundary_memLp_of_two_le (hp2 : 2 ≤ p) (f : DiskHardySpace p) :
    ∃ (bv : AddCircle (1 : ℝ) → ℂ), MemLp bv (ENNReal.ofReal p) unitCircleMeasure ∧
      ∀ (r : ℝ), 0 ≤ r → r < 1 → ∀ φ : AddCircle (1 : ℝ),
        f ((r : ℂ) * circleChar φ) = poissonConv r bv φ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp0 : 0 < p := hp_pos
  set μ := unitCircleMeasure; set q : ℝ≥0∞ := ENNReal.ofReal p
  have hf_bound2 : SatisfiesHardyBound 2 f := ⟨(‖f‖ ^ p + 1) ^ (2 / p), fun r hr ↦ by
    let u : AddCircle (1 : ℝ) → ℂ := fun θ ↦ f ((r : ℂ) * circleChar θ)
    have hu_cont : Continuous u := continuous_radialSlice f.continuousOn hr.1 hr.2
    obtain ⟨Mu, hMu⟩ := isCompact_univ.exists_bound_of_continuousOn hu_cont.continuousOn
    have hfin : eLpNorm u q μ ≠ ∞ := (MemLp.of_bound hu_cont.aestronglyMeasurable Mu
      (Eventually.of_forall fun t ↦ hMu t (mem_univ t))).eLpNorm_ne_top
    have hle := ENNReal.toReal_mono hfin
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := u) (ENNReal.ofReal_le_ofReal hp2))
    rw [eLpNorm_toReal_eq_radialMean_rpow two_pos f hr,
      eLpNorm_toReal_eq_radialMean_rpow hp0 f hr] at hle
    calc radialMean 2 f r = ((radialMean 2 f r) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (radialMean_nonneg 2 f r), one_div_mul_cancel two_ne_zero,
            Real.rpow_one]
      _ ≤ (‖f‖ ^ p + 1) ^ (2 / p) := by
          refine (Real.rpow_le_rpow (Real.rpow_nonneg (radialMean_nonneg 2 f r) _) hle
            (by norm_num)).trans ?_
          rw [← Real.rpow_mul (radialMean_nonneg p f r), one_div_mul_eq_div]
          exact Real.rpow_le_rpow (radialMean_nonneg p f r)
            (by linarith [radialMean_le_norm_rpow f hr]) (by positivity)⟩
  let f₂ : DiskHardySpace 2 := mkOfDifferentiableOn f f.differentiableOn hf_bound2
  obtain ⟨x, hx_disk, _, _⟩ := exists_tauCetiHardySpace_eq f₂
  have hx_f : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = f z := fun z hz ↦
    (hx_disk z hz).trans (mkOfDifferentiableOn_apply_of_mem _ _ hz)
  set bv : AddCircle (1 : ℝ) → ℂ :=
    fun t ↦ (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t
  have hbv_aesm : AEStronglyMeasurable bv μ := by
    dsimp [μ]; rw [unitCircleMeasure_def]; exact Lp.aestronglyMeasurable _
  have hbv_memq : MemLp bv q μ := by
    obtain ⟨hrk_mem, hrk_tend⟩ := tendsto_one_sub_div_add_two zero_lt_one
    set rk : ℕ → ℝ := fun k ↦ 1 - (1 - 0) / ((k : ℝ) + 2)
    obtain ⟨ns, -, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) two_ne_zero
        (x.tendsto_eLpNorm_diskFunction_sub.comp hrk_tend)).exists_seq_tendsto_ae
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0),
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        hbv_aesm, eLpNorm', ENNReal.toReal_ofReal hp0.le]
    have hae' : ∀ᵐ t ∂μ, ‖bv t‖ₑ ^ p ≤
        liminf (fun j ↦ ‖f ((rk (ns j) : ℂ) * circleChar t)‖ₑ ^ p) atTop := by
      dsimp [μ]; rw [unitCircleMeasure_def]; filter_upwards [hns_ae] with t ht
      have hlim_t :=
        ((ENNReal.continuous_rpow_const (y := p)).comp continuous_eNorm).tendsto _ |>.comp ht
      have heq_t : ∀ j,
          ‖x.diskFunction ((rk (ns j) : ℂ) * (AddCircle.toCircle t : ℂ))‖ₑ ^ p =
          ‖f ((rk (ns j) : ℂ) * circleChar t)‖ₑ ^ p := fun j ↦ by
        rw [circleChar_eq_toCircle, hx_f _ (circleChar_eq_toCircle t ▸
          mul_circleChar_mem_ball (hrk_mem (ns j)).1.le (hrk_mem (ns j)).2 t)]
      simp only [Function.comp_def, heq_t] at hlim_t; exact hlim_t.liminf_eq.ge
    have hfatou : ∫⁻ t, ‖bv t‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (‖f‖ ^ p) :=
      ((lintegral_mono_ae hae').trans (lintegral_liminf_le fun j ↦
        ((ENNReal.continuous_rpow_const (y := p)).comp
          (continuous_radialSlice f.continuousOn (hrk_mem (ns j)).1.le
            (hrk_mem (ns j)).2).eNorm).measurable)).trans <|
        liminf_le_of_frequently_le' <| (Eventually.of_forall fun j ↦ by
          rw [lintegral_radialSlice_enorm_rpow f.continuousOn hp0.le
            (hrk_mem (ns j)).1.le (hrk_mem (ns j)).2]
          exact ENNReal.ofReal_le_ofReal (radialMean_le_norm_rpow f
            ⟨(hrk_mem (ns j)).1.le, (hrk_mem (ns j)).2⟩)).frequently
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
  exact ⟨bv, hbv_memq, fun r hr0 hr1 φ ↦
    (hx_f _ (mul_circleChar_mem_ball hr0 hr1 φ)).symm.trans
      (diskFunction_eq_poissonConv x hr0 hr1 φ)⟩

private lemma norm_radDil_sub_le_eLpNorm_poissonConv (f : DiskHardySpace p)
    {bv : AddCircle (1 : ℝ) → ℂ} (hbv_memq : MemLp bv (ENNReal.ofReal p) unitCircleMeasure)
    (hbv_pois : ∀ (r : ℝ), 0 ≤ r → r < 1 → ∀ φ : AddCircle (1 : ℝ),
      f ((r : ℂ) * circleChar φ) = poissonConv r bv φ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖radDil p r hr0 hr1 f - f‖ ≤
      (eLpNorm (poissonConv r bv - bv) (ENNReal.ofReal p) unitCircleMeasure).toReal := by
  have hp0 : 0 < p := hp_pos
  set μ := unitCircleMeasure; set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp_ge_one
  have hpc_cont : Continuous (poissonConv r bv) :=
    (funext fun φ ↦ (hbv_pois r hr0 hr1 φ).symm :
      poissonConv r bv = fun φ ↦ f ((r : ℂ) * circleChar φ)) ▸
      continuous_radialSlice f.continuousOn hr0 hr1
  obtain ⟨Mp, hMp⟩ := isCompact_univ.exists_bound_of_continuousOn hpc_cont.continuousOn
  have hpc_memq : MemLp (poissonConv r bv) q μ := MemLp.of_bound hpc_cont.aestronglyMeasurable Mp
    (Eventually.of_forall fun t ↦ hMp t (mem_univ t))
  set df : DiskHardySpace p := radDil p r hr0 hr1 f - f
  refine norm_le_of_forall_radialMean_le df ENNReal.toReal_nonneg fun s hs ↦ ?_
  have hval_s : (fun φ ↦ df ((s : ℂ) * circleChar φ)) =
      poissonConv s (poissonConv r bv - bv) := funext fun φ ↦ by
    change (radDil p r hr0 hr1 f - f) ((s : ℂ) * circleChar φ) = _
    rw [sub_apply, radDil_apply_of_mem r hr0 hr1 f (mul_circleChar_mem_ball hs.1 hs.2 φ)]
    have hF_diff : DifferentiableOn ℂ (fun z : ℂ ↦ f ((r : ℂ) * z))
        (Metric.ball (0 : ℂ) (if r = 0 then 2 else r⁻¹)) :=
      f.differentiableOn.comp ((differentiable_const _).mul differentiable_id).differentiableOn
        fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
          rcases eq_or_lt_of_le hr0 with rfl | hr_pos
          · simp [zero_lt_one]
          · rw [ite_eq_right hr_pos.ne'] at hz
            exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr_pos).trans_eq
              (mul_inv_cancel₀ hr_pos.ne')
    have hR : 1 < (if r = 0 then (2 : ℝ) else r⁻¹) := by
      rcases eq_or_lt_of_le hr0 with rfl | hr_pos
      · norm_num
      · rw [ite_eq_right hr_pos.ne']; exact (one_lt_inv₀ hr_pos).mpr hr1
    have h1 := poissonIntegral_of_differentiableOn hR hF_diff hs.1 hs.2 φ
    have hsub := (measurePreserving_subLeft_unitCircle φ).integral_comp'
      (fun ψ ↦ poissonKernel s (φ - ψ) • f ((r : ℂ) * circleChar ψ))
    have hsub_eq : (fun ψ ↦ poissonKernel s (φ - (φ - ψ)) •
        f ((r : ℂ) * circleChar (φ - ψ))) =
        fun ψ ↦ poissonKernel s ψ • f ((r : ℂ) * circleChar (φ - ψ)) :=
      funext fun ψ ↦ by rw [sub_sub_cancel]
    change (∫ ψ, poissonKernel s (φ - (φ - ψ)) •
      f ((r : ℂ) * circleChar (φ - ψ)) ∂μ) = _ at hsub
    have hpois_fr : f ((r : ℂ) * ((s : ℂ) * circleChar φ)) =
        poissonConv s (poissonConv r bv) φ := by
      rw [← h1, ← hsub, hsub_eq]
      exact integral_congr_ae (Eventually.of_forall fun ψ ↦ by
        dsimp only; rw [hbv_pois r hr0 hr1 (φ - ψ)])
    rw [hpois_fr, hbv_pois s hs.1 hs.2 φ,
      ← poissonConv_sub hs.1 hs.2 (hpc_memq.integrable hq1) (hbv_memq.integrable hq1) φ]
  have hle := ENNReal.toReal_mono (hpc_memq.sub hbv_memq).eLpNorm_ne_top
    (eLpNorm_poissonConv_le hp_ge_one hs.1 hs.2 (hpc_memq.sub hbv_memq).aestronglyMeasurable)
  rw [← hval_s, eLpNorm_toReal_eq_radialMean_rpow hp0 df hs] at hle
  calc radialMean p df s = ((radialMean p df s) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul (radialMean_nonneg p df s), one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ (eLpNorm (poissonConv r bv - bv) q μ).toReal ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg (radialMean_nonneg p df s) _) hle hp0.le

private lemma poissonConv_continuous_sub_le (g : C(AddCircle (1 : ℝ), ℂ)) {r δ Mg ε' : ℝ}
    (hr_half : 1 / 2 ≤ r) (hr1 : r < 1) (hδ_pos : 0 < δ) (hε' : 0 < ε')
    (hMg : ∀ t : AddCircle (1 : ℝ), ‖g t‖ ≤ Mg)
    (hr_small : (2 * (1 - r) / δ ^ 2) * (2 * Mg + 1) < ε' / 4) (φ : AddCircle (1 : ℝ))
    (hδ_uc : ∀ ψ, ‖ψ‖ < δ → ‖g (φ - ψ) - g φ‖ ≤ ε' / 4) :
    ‖poissonConv r g φ - g φ‖ ≤ ε' / 2 := by
  have hr0 : 0 ≤ r := by linarith
  have hK_int : Integrable (poissonKernel r) unitCircleMeasure :=
    (continuous_poissonKernel hr0 hr1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hK_one := integral_poissonKernel hr0 hr1
  have hK_nn := poissonKernel_nonneg hr0 hr1
  set C : ℝ := (2 * (1 - r) / δ ^ 2) * (2 * Mg + 1)
  have heq_sub : poissonConv r g φ - g φ =
      ∫ ψ, poissonKernel r ψ • (g (φ - ψ) - g φ) ∂unitCircleMeasure := by
    have hg_eq : g φ = ∫ ψ, poissonKernel r ψ • g φ ∂unitCircleMeasure := by
      rw [integral_smul_const, hK_one, one_smul]
    unfold poissonConv; conv_lhs => rhs; rw [hg_eq]
    rw [← integral_sub (integrable_poissonKernel_smul hr0 hr1
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) φ)
      (hK_int.smul_const _)]
    congr 1; funext ψ; rw [smul_sub]
  rw [heq_sub]
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0)
  have hpt : ∀ ψ, poissonKernel r ψ * ‖g (φ - ψ) - g φ‖ ≤
      poissonKernel r ψ * (ε' / 4) + C := fun ψ ↦ by
    have hnn_t : 0 ≤ C := mul_nonneg (div_nonneg (by linarith) (sq_nonneg δ)) (by linarith)
    have hnn_h : 0 ≤ poissonKernel r ψ * (ε' / 4) := mul_nonneg (hK_nn ψ) (by linarith)
    rcases lt_or_ge ‖ψ‖ δ with hlt | hge
    · exact (mul_le_mul_of_nonneg_left (hδ_uc ψ hlt) (hK_nn ψ)).trans
        (le_add_of_nonneg_right hnn_t)
    · have h2g : ‖g (φ - ψ) - g φ‖ ≤ 2 * Mg + 1 := by
        linarith [norm_sub_le (g (φ - ψ)) (g φ), hMg (φ - ψ), hMg φ]
      exact (mul_le_mul (poissonKernel_le_of_norm_ge hr_half hr1 hδ_pos hge) h2g (norm_nonneg _)
        (div_nonneg (by linarith) (sq_nonneg δ))).trans (le_add_of_nonneg_left hnn_h)
  have hint_lhs : Integrable (fun ψ ↦ poissonKernel r ψ * ‖g (φ - ψ) - g φ‖)
      unitCircleMeasure := ((continuous_poissonKernel hr0 hr1).mul
        ((g.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs1 : Integrable (fun ψ ↦ poissonKernel r ψ * (ε' / 4)) unitCircleMeasure :=
    hK_int.mul_const (ε' / 4)
  have hint_rhs2 : Integrable (fun _ : AddCircle (1 : ℝ) ↦ C) unitCircleMeasure :=
    integrable_const C
  have hint_const : ∫ _ : AddCircle (1 : ℝ), C ∂unitCircleMeasure = C := by
    rw [integral_const, MeasureTheory.probReal_univ, one_smul]
  calc ‖∫ ψ, poissonKernel r ψ • (g (φ - ψ) - g φ) ∂unitCircleMeasure‖
      ≤ ∫ ψ, poissonKernel r ψ * ‖g (φ - ψ) - g φ‖ ∂unitCircleMeasure :=
        (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
          (Eventually.of_forall fun ψ ↦ by
            dsimp only; rw [norm_smul, Real.norm_of_nonneg (hK_nn ψ)]))
    _ ≤ ∫ ψ, (poissonKernel r ψ * (ε' / 4) + C) ∂unitCircleMeasure :=
        integral_mono hint_lhs (hint_rhs1.add hint_rhs2) hpt
    _ = ε' / 4 + C := by
        rw [integral_add hint_rhs1 hint_rhs2, integral_mul_const, hK_one, one_mul, hint_const]
    _ ≤ ε' / 2 := by linarith

private lemma tendsto_radDil_of_two_le (hp2 : 2 ≤ p) (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil p r hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := unitCircleMeasure
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp_ge_one
  obtain ⟨bv, hbv_memq, hbv_pois⟩ := exists_boundary_memLp_of_two_le hp2 f
  rw [Metric.tendsto_nhds]; intro ε hε
  set ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hwr : μ.WeaklyRegular := by dsimp [μ]; rw [unitCircleMeasure_def]; infer_instance
  obtain ⟨g_bcf, hg_close, hg_mem⟩ := hbv_memq.exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε' / 4)).ne'
  set g : AddCircle (1 : ℝ) → ℂ := ⇑g_bcf
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g_bcf.continuous) (ε' / 4) (by positivity)
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn g_bcf.continuous.continuousOn
  have h_ev_r : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      r ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ (2 * (1 - r) / δ ^ 2) * (2 * Mg + 1) < ε' / 4 := by
    have hlim : Tendsto (fun r : ℝ ↦ (2 * (1 - r) / δ ^ 2) * (2 * Mg + 1))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦
        (2 * (1 - r) / δ ^ 2) * (2 * Mg + 1)).tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
      (tendsto_order.mp hlim).2 (ε' / 4) (by positivity)] with r hr1 hr2 using ⟨hr1, hr2⟩
  filter_upwards [h_ev_r] with r ⟨⟨hr_half, hr1⟩, hr_small⟩
  have hr0 : 0 ≤ r := by linarith
  rw [dite_eq_left ⟨hr0, hr1⟩, dist_eq_norm]
  have hg_sup : ∀ φ : AddCircle (1 : ℝ), ‖poissonConv r g φ - g φ‖ ≤ ε' / 2 :=
    fun φ ↦ poissonConv_continuous_sub_le g_bcf.toContinuousMap hr_half hr1 hδ_pos hε'
      (fun t ↦ hMg t (mem_univ t)) hr_small φ fun ψ hψ ↦ by
        rw [← dist_eq_norm]
        exact (hδ_uc (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hψ)).le
  have hpc_sub : poissonConv r bv - bv =
      poissonConv r (bv - g) + ((poissonConv r g - g) + (g - bv)) := funext fun φ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [poissonConv_sub hr0 hr1 (hbv_memq.integrable hq1) (hg_mem.integrable hq1) φ]; ring
  have hg_eLp : eLpNorm (poissonConv r g - g) q μ ≤ ENNReal.ofReal (ε' / 2) := by
    simpa [measure_univ] using eLpNorm_le_of_ae_bound (μ := μ) (p := q) (C := ε' / 2)
      ((aestronglyMeasurable_poissonConv hr0 hr1 hg_mem.aestronglyMeasurable).sub
        hg_mem.aestronglyMeasurable) (Eventually.of_forall hg_sup)
  have heLp_total : eLpNorm (poissonConv r bv - bv) q μ ≤ ENNReal.ofReal ε' := by
    rw [hpc_sub, show ε' = ε' / 4 + (ε' / 2 + ε' / 4) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le hq1).trans (add_le_add ((eLpNorm_poissonConv_le hp_ge_one hr0 hr1
        (hbv_memq.sub hg_mem).aestronglyMeasurable).trans hg_close)
      ((eLpNorm_add_le hq1).trans (add_le_add hg_eLp (by
        rw [show g - bv = -(bv - g) from funext fun _ ↦ (neg_sub _ _).symm, eLpNorm_neg]
        exact hg_close))))
  exact (norm_radDil_sub_le_eLpNorm_poissonConv f hbv_memq hbv_pois hr0 hr1).trans_lt
    (((ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_total).trans_eq
      (ENNReal.toReal_ofReal hε'.le)).trans_lt (half_lt_self hε))

private lemma radialMean_mul_le (h2p : Fact (1 ≤ 2 * p))
    (u₁ u₂ : DiskHardySpace (2 * p)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialMean p (fun z ↦ u₁ z * u₂ z) r ≤ (‖u₁‖ * ‖u₂‖) ^ p := by
  let _ : Fact (1 ≤ 2 * p) := h2p
  have hp0 : 0 < p := hp_pos (p := p); set μ := unitCircleMeasure
  have hc : ∀ v : DiskHardySpace (2 * p), Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖v ((r : ℂ) * circleChar θ)‖ₑ ^ p) := fun v ↦
    (ENNReal.continuous_rpow_const (y := p)).comp
      (continuous_radialSlice v.continuousOn hr.1 hr.2).eNorm
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (hc u₁).aemeasurable (hc u₂).aemeasurable
  have hl_eq2 : ∀ v : DiskHardySpace (2 * p),
      ∫⁻ θ, (‖v ((r : ℂ) * circleChar θ)‖ₑ ^ p) ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (radialMean (2 * p) v r) := fun v ↦ by
    rw [← lintegral_radialSlice_enorm_rpow v.continuousOn (by positivity) hr.1 hr.2]
    exact lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul, mul_comm p 2]
  have hlhs : ∫⁻ θ, ((fun θ ↦ ‖u₁ ((r : ℂ) * circleChar θ)‖ₑ ^ p) *
      (fun θ ↦ ‖u₂ ((r : ℂ) * circleChar θ)‖ₑ ^ p)) θ ∂μ =
      ENNReal.ofReal (radialMean p (fun z ↦ u₁ z * u₂ z) r) := by
    rw [← lintegral_radialSlice_enorm_rpow (g := fun z ↦ u₁ z * u₂ z)
      (u₁.continuousOn.mul u₂.continuousOn) hp0.le hr.1 hr.2]
    exact lintegral_congr fun θ ↦ by
      rw [Pi.mul_apply, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← eNorm_mul]
  have h05 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [hlhs, hl_eq2 u₁, hl_eq2 u₂,
    ENNReal.ofReal_rpow_of_nonneg (radialMean_nonneg (2 * p) u₁ r) h05,
    ENNReal.ofReal_rpow_of_nonneg (radialMean_nonneg (2 * p) u₂ r) h05,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (radialMean_nonneg (2 * p) u₁ r) _)] at hcs
  have hcs_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (radialMean_nonneg (2 * p) u₁ r) _)
    (Real.rpow_nonneg (radialMean_nonneg (2 * p) u₂ r) _))).mp hcs
  refine hcs_real.trans ((mul_le_mul
    (Real.rpow_le_rpow (radialMean_nonneg _ u₁ r) (radialMean_le_norm_rpow u₁ hr) h05)
    (Real.rpow_le_rpow (radialMean_nonneg _ u₂ r) (radialMean_le_norm_rpow u₂ hr) h05)
    (Real.rpow_nonneg (radialMean_nonneg _ u₂ r) _)
    (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg u₁) _) _)).trans_eq ?_)
  rw [← Real.rpow_mul (norm_nonneg u₁), ← Real.rpow_mul (norm_nonneg u₂),
    show 2 * p * (1 / 2 : ℝ) = p by ring, Real.mul_rpow (norm_nonneg u₁) (norm_nonneg u₂)]

private lemma exists_riesz_sqrt_factorization (f : DiskHardySpace p) (hf0 : f ≠ 0) :
    let _ : Fact (1 ≤ 2 * p) := ⟨by linarith [hp_ge_one (p := p)]⟩
    ∃ u₁ u₂ : DiskHardySpace (2 * p), ∀ z ∈ ball (0 : ℂ) 1, f z = u₁ z * u₂ z := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp0 : 0 < p := hp_pos (p := p)
  let _ : Fact (1 ≤ 2 * p) := ⟨by linarith [hp_ge_one (p := p)]⟩
  set μ := unitCircleMeasure
  obtain ⟨z₀, hz₀, hfz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0 := by
    by_contra! hall; exact hf0 (ext fun z hz ↦ by rw [hall z hz, zero_apply])
  obtain ⟨hρ_mem, hρ_tend1⟩ := tendsto_one_sub_div_add_two (mem_ball_zero_iff.mp hz₀)
  set ρ : ℕ → ℝ := fun n ↦ 1 - (1 - ‖z₀‖) / ((n : ℝ) + 2)
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ lt_of_le_of_lt (norm_nonneg z₀) (hρ_mem n).1
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  have hstep : ∀ n : ℕ, ∃ h₁ h₂ : DiskHardySpace (2 * p),
      ‖h₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ‖h₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f ((ρ n : ℂ) * z) = h₁ z * h₂ z := fun n ↦ by
    have hFn_bh :
        IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z : ℂ ↦ f ((ρ n : ℂ) * z)) :=
      isBoundedHolomorphicOn_iff.mpr ⟨f.differentiableOn.comp
        ((differentiable_const _).mul differentiable_id).differentiableOn
        (fun z hz ↦ mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz),
        (2 / (1 - ρ n)) ^ (1 / p) * ‖f‖,
        mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr (hρ_mem n).2).le) _)
          (norm_nonneg f), fun z hz ↦ by
        have hrz : ‖(ρ n : ℂ) * z‖ ≤ ρ n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
          exact mul_le_of_le_one_right (hρ_pos n).le (mem_ball_zero_iff.mp hz).le
        have hmem := mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz
        exact (norm_apply_le_two_div f hmem).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp hmem)).le)
            (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr (hρ_mem n).2) (by linarith))
            (by positivity)) (norm_nonneg f))⟩
    let Fn : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hFn_bh
    have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
      have hw : z₀ / (ρ n : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
        exact (div_lt_one (hρ_pos n)).mpr (hρ_mem n).1
      have hev : Fn.val ⟨z₀ / (ρ n : ℂ), hw⟩ = 0 := by rw [h0]; rfl
      rw [coe_toHInftyBanachAlg_apply,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hρ_pos n).ne')] at hev
      exact hfz₀ hev
    obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ := exists_blaschke_mul_nonvanishing hFn_ne
    have hBn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Bn).1
    have hGn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Gn).1
    have hGn_mean : ∀ r ∈ Ico (0 : ℝ) 1,
        radialMean p (bcfZeroExtend Gn.val) r ≤ ‖f‖ ^ p := fun r hr ↦ by
      have hvol_eq : (volume : Measure UnitAddCircle) = μ := by
        dsimp [μ]; rw [unitCircleMeasure_def]; simp [AddCircle.volume_eq_smul_haarAddCircle]
      have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
      have hae_G := fatouRadialLimitProperty Gn
      rw [hvol_eq] at hae_B hae_G
      obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_div_add_two hr.2
      set sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
      have hae_lim : ∀ᵐ t ∂μ, Tendsto (fun k ↦
          ‖bcfZeroExtend Gn.val ((sSeq k : ℂ) * circleChar t)‖ ^ p) atTop
          (𝓝 (‖f ((ρ n : ℂ) * circleChar t)‖ ^ p)) := by
        filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
        have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
        have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
        have hFn_cont : ContinuousAt (fun z : ℂ ↦ f ((ρ n : ℂ) * z))
            (AddCircle.toCircle t : ℂ) :=
          (f.differentiableOn.analyticAt (isOpen_ball.mem_nhds (circleChar_eq_toCircle t ▸
            mul_circleChar_mem_ball (hρ_pos n).le (hρ_mem n).2 t))).continuousAt.comp
            (continuous_const.mul continuous_id).continuousAt
        have htF := (continuous_norm.tendsto _).comp
          ((hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh hFn_cont).comp
            hs_tend)
        have hprod' : Tendsto (fun k ↦
            ‖bcfZeroExtend Fn.val ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
            atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
          have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 :=
            circleChar_eq_toCircle t ▸
              mul_circleChar_mem_ball (hr.1.trans (hs_mem k).1.le) (hs_mem k).2 t
          dsimp only [Function.comp_def]
          rw [← norm_mul, bcfZeroExtend_of_mem Bn.val hm, bcfZeroExtend_of_mem Gn.val hm,
            bcfZeroExtend_of_mem Fn.val hm, hFn_eq]; rfl
        have hLG_eq : ‖LG‖ = ‖f ((ρ n : ℂ) * circleChar t)‖ := by
          rw [circleChar_eq_toCircle]; exact tendsto_nhds_unique hprod' htF
        simpa [Function.comp_def, ← circleChar_eq_toCircle, hLG_eq] using
          ((Real.continuous_rpow_const hp0.le).tendsto ‖LG‖).comp htG'
      have hdct : Tendsto (fun k ↦ radialMean p (bcfZeroExtend Gn.val) (sSeq k)) atTop
          (𝓝 (radialMean p f (ρ n))) := by
        simp only [radialMean_def]
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ p)
          (fun k ↦ (integrable_radialSlice_norm_rpow hGn_diff.continuousOn hp0.le
            (hr.1.trans (hs_mem k).1.le) (hs_mem k).2).aestronglyMeasurable) (integrable_const _)
          (fun k ↦ Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
            exact Real.rpow_le_rpow (_root_.norm_nonneg _)
              (norm_bcfZeroExtend_le_norm Gn _) hp0.le) hae_lim
      exact (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
        radialMean_mono hp0 hGn_diff hr.1 (hs_mem k).1.le (hs_mem k).2)).trans
        (radialMean_le_norm_rpow f ⟨(hρ_pos n).le, (hρ_mem n).2⟩)
    obtain ⟨g_sq, hg_sq_diff, hg_sq_eq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc
      isOpen_ball hGn_diff (by
        rintro ⟨z, hz, hz0⟩; rw [bcfZeroExtend_of_mem Gn.val hz] at hz0
        exact hGn_nz ⟨z, hz⟩ hz0) (two_ne_zero : (2 : ℕ) ≠ 0)
    have h_mean_sq : ∀ r ∈ Ico (0 : ℝ) 1,
        radialMean (2 * p) g_sq r ≤ ‖f‖ ^ p := fun r hr ↦ by
      have heq_mean : radialMean (2 * p) g_sq r = radialMean p (bcfZeroExtend Gn.val) r := by
        simp only [radialMean_def]; congr 1; funext θ
        rw [← hg_sq_eq (mul_circleChar_mem_ball hr.1 hr.2 θ), norm_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      rw [heq_mean]; exact hGn_mean r hr
    have h_mean_Bsq : ∀ r ∈ Ico (0 : ℝ) 1,
        radialMean (2 * p) (fun z ↦ bcfZeroExtend Bn.val z * g_sq z) r ≤ ‖f‖ ^ p :=
      fun r hr ↦ by
        refine (integral_mono (integrable_radialSlice_norm_rpow
          (hBn_diff.mul hg_sq_diff).continuousOn (by positivity) hr.1 hr.2)
          (integrable_radialSlice_norm_rpow hg_sq_diff.continuousOn (by positivity) hr.1 hr.2)
          fun θ ↦ ?_).trans (h_mean_sq r hr)
        change ‖bcfZeroExtend Bn.val _ * g_sq _‖ ^ (2 * p) ≤ _; rw [norm_mul]
        exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _)
            ((norm_bcfZeroExtend_le_norm Bn _).trans hBn_bl.isInnerElement.norm_le_one))
          (by positivity)
    have hmk_h : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        (∀ r ∈ Ico (0 : ℝ) 1, radialMean (2 * p) g r ≤ ‖f‖ ^ p) →
        ∃ h : DiskHardySpace (2 * p),
          (∀ z ∈ ball (0 : ℂ) 1, h z = g z) ∧ ‖h‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) :=
      fun g hg hb ↦ by
        let h : DiskHardySpace (2 * p) := mkOfDifferentiableOn g hg ⟨‖f‖ ^ p, hb⟩
        have hv : ∀ z ∈ ball (0 : ℂ) 1, h z = g z :=
          fun z hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
        refine ⟨h, hv, norm_le_of_forall_radialMean_le h (Real.rpow_nonneg (norm_nonneg f) _)
          fun r hr ↦ ?_⟩
        rw [← Real.rpow_mul (norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring]
        exact (by simp only [radialMean_def]; congr 1; funext θ
                  rw [hv _ (mul_circleChar_mem_ball hr.1 hr.2 θ)] :
          radialMean (2 * p) h r = radialMean (2 * p) g r) ▸ hb r hr
    obtain ⟨h₁, hh₁_val, hh₁_norm⟩ :=
      hmk_h (fun z ↦ bcfZeroExtend Bn.val z * g_sq z) (hBn_diff.mul hg_sq_diff) h_mean_Bsq
    obtain ⟨h₂, hh₂_val, hh₂_norm⟩ := hmk_h g_sq hg_sq_diff h_mean_sq
    refine ⟨h₁, h₂, hh₁_norm, hh₂_norm, fun z hz ↦ ?_⟩
    rw [hh₁_val z hz, hh₂_val z hz, mul_assoc, ← sq]
    change f ((ρ n : ℂ) * z) = bcfZeroExtend Bn.val z * (fun w ↦ g_sq w ^ 2) z
    rw [hg_sq_eq hz, bcfZeroExtend_of_mem Bn.val hz, bcfZeroExtend_of_mem Gn.val hz]
    have hmul : (Fn.val ⟨z, hz⟩ : ℂ) = Bn.val ⟨z, hz⟩ * Gn.val ⟨z, hz⟩ := by
      rw [hFn_eq]; rfl
    rw [← hmul, coe_toHInftyBanachAlg_apply]
  choose h₁ h₂ hh₁_norm hh₂_norm hh_prod using hstep
  have hlb : ∀ H : ℕ → DiskHardySpace (2 * p),
      (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) →
      TauCeti.IsLocallyBoundedOn (fun n z ↦ H n z) (ball (0 : ℂ) 1) := fun H hH ↦ by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
      refine ⟨(2 / (1 - ‖w₀‖)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ),
        fun n z hz ↦ ?_⟩
      have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
      exact (norm_apply_le_two_div (H n) (hK hz)).trans (mul_le_mul (Real.rpow_le_rpow
        (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp (hK hz))).le)
        (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hw₀_lt) (by linarith))
        (by positivity)) (hH n) (norm_nonneg _)
        (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hw₀_lt).le) _))
  obtain ⟨φ₁, g₁, hφ₁, hg₁_diff, hg₁_lim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (h₁ n).differentiableOn) (hlb h₁ hh₁_norm)
  obtain ⟨φ₂, g₂, hφ₂, hg₂_diff, hg₂_lim⟩ := TauCeti.montel isOpen_ball
    (fun n ↦ (h₂ (φ₁ n)).differentiableOn) ((hlb h₂ hh₂_norm).comp φ₁)
  have hg₁_lim' : TendstoLocallyUniformlyOn (fun n ↦ ⇑(h₁ (φ₁ (φ₂ n)))) g₁ atTop
      (ball (0 : ℂ) 1) := fun u hu x hx ↦
    let ⟨t, ht, hev⟩ := hg₁_lim u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually hev⟩
  have hmk_lim : ∀ (H : ℕ → DiskHardySpace (2 * p)) (g : ℂ → ℂ),
      (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) →
      TendstoLocallyUniformlyOn (fun n ↦ ⇑(H n)) g atTop (ball (0 : ℂ) 1) →
      SatisfiesHardyBound (2 * p) g := fun H g hH hg_lim ↦ ⟨‖f‖ ^ p, fun r hr ↦ by
    set B : ℝ := ((2 / (1 - r)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ)) ^ (2 * p)
    have hdct : Tendsto (fun n ↦ radialMean (2 * p) (H n) r) atTop
        (𝓝 (radialMean (2 * p) g r)) := by
      simp only [radialMean_def]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun n ↦ (integrable_radialSlice_norm_rpow (H n).continuousOn (by positivity)
          hr.1 hr.2).aestronglyMeasurable) (integrable_const B)
        (fun n ↦ Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
          have h1 := norm_apply_le_two_div (H n) (mul_circleChar_mem_ball hr.1 hr.2 θ)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar, mul_one] at h1
          exact Real.rpow_le_rpow (_root_.norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left
            (hH n) (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hr.2).le) _)))
            (by positivity))
        (Eventually.of_forall fun θ ↦
          ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 * p)).tendsto _).comp
            (hg_lim.tendsto_at (mul_circleChar_mem_ball hr.1 hr.2 θ)).norm)
    exact le_of_tendsto hdct (Eventually.of_forall fun n ↦
      (radialMean_le_norm_rpow (H n) hr).trans <|
        (Real.rpow_le_rpow (norm_nonneg _) (hH n) (by positivity)).trans_eq <| by
          rw [← Real.rpow_mul (norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring])⟩
  refine ⟨mkOfDifferentiableOn g₁ hg₁_diff
      (hmk_lim (fun n ↦ h₁ (φ₁ (φ₂ n))) g₁ (fun _ ↦ hh₁_norm _) hg₁_lim'),
    mkOfDifferentiableOn g₂ hg₂_diff
      (hmk_lim (fun n ↦ h₂ (φ₁ (φ₂ n))) g₂ (fun _ ↦ hh₂_norm _) hg₂_lim),
    fun z hz ↦ ?_⟩
  rw [mkOfDifferentiableOn_apply_of_mem _ _ hz, mkOfDifferentiableOn_apply_of_mem _ _ hz]
  have hc : ContinuousAt (fun t : ℝ ↦ f ((t : ℂ) * z)) 1 :=
    (f.analyticAt hz).continuousAt.comp_of_eq (Continuous.continuousAt (by fun_prop)) (one_mul z)
  have hlim_lhs : Tendsto (fun n ↦ f ((ρ (φ₁ (φ₂ n)) : ℂ) * z)) atTop (𝓝 (f z)) := by
    simpa [Function.comp_def] using hc.tendsto.comp ((hρ_tend1.mono_right nhdsWithin_le_nhds).comp
      (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop))
  exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hh_prod _ z hz)
    ((hg₁_lim'.tendsto_at hz).mul (hg₂_lim.tendsto_at hz))

end RadialDilationAndParseval

section RadialDensityPublic

/-- **Strong radial dilation convergence**: for every `1 ≤ p < ∞` and `f : DiskHardySpace p`,
`radDil p r hr0 hr1 f → f` in `DiskHardySpace p` norm as `r → 1⁻`. -/
theorem tendsto_radDil (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil p r hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  rcases le_or_gt 2 p with hp2 | hp2
  · exact tendsto_radDil_of_two_le hp2 f
  · by_cases hf0 : f = 0
    · subst hf0; refine tendsto_const_nhds.congr' (Eventually.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ Set.Ico (0 : ℝ) 1 <;> simp [hr]
    · let inst2p : Fact (1 ≤ 2 * p) := ⟨by linarith [hp_ge_one (p := p)]⟩
      let _ : Fact (1 ≤ 2 * p) := inst2p
      obtain ⟨u₁, u₂, hprod⟩ := exists_riesz_sqrt_factorization f hf0
      have hu₁ := tendsto_radDil_of_two_le (p := 2 * p) (by linarith [hp_ge_one (p := p)]) u₁
      have hu₂ := tendsto_radDil_of_two_le (p := 2 * p) (by linarith [hp_ge_one (p := p)]) u₂
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let d₁ : ℝ → DiskHardySpace (2 * p) := fun r ↦
        if hr : r ∈ Ico (0 : ℝ) 1 then radDil (2 * p) r hr.1 hr.2 u₁ else u₁
      let d₂ : ℝ → DiskHardySpace (2 * p) := fun r ↦
        if hr : r ∈ Ico (0 : ℝ) 1 then radDil (2 * p) r hr.1 hr.2 u₂ else u₂
      have hbound_zero : Tendsto
          (fun r : ℝ ↦ ‖d₁ r - u₁‖ * ‖u₂‖ + ‖u₁‖ * ‖d₂ r - u₂‖)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [d₁, d₂] using
          (((tendsto_iff_norm_sub_tendsto_zero.mp hu₁).mul_const ‖u₂‖).add
            ((tendsto_iff_norm_sub_tendsto_zero.mp hu₂).const_mul ‖u₁‖))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      simp only [d₁, d₂, dite_eq_left hr]
      have hmk_prod : ∀ a b : DiskHardySpace (2 * p),
          ∃ w : DiskHardySpace p, (∀ z ∈ Metric.ball (0 : ℂ) 1, w z = a z * b z) ∧
            ‖w‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
        let w : DiskHardySpace p := mkOfDifferentiableOn (fun z ↦ a z * b z)
          (a.differentiableOn.mul b.differentiableOn)
          ⟨(‖a‖ * ‖b‖) ^ p, fun s hs ↦ radialMean_mul_le inst2p a b hs⟩
        have hwv : ∀ z ∈ Metric.ball (0 : ℂ) 1, w z = a z * b z :=
          fun z hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
        refine ⟨w, hwv, norm_le_of_forall_radialMean_le w
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s hs ↦ ?_⟩
        exact (by simp only [radialMean_def]; congr 1; funext θ
                  rw [hwv _ (mul_circleChar_mem_ball hs.1 hs.2 θ)] :
          radialMean p w s = radialMean p (fun z ↦ a z * b z) s) ▸
          radialMean_mul_le inst2p a b hs
      obtain ⟨w₁, hw₁_val, hw₁_norm⟩ :=
        hmk_prod (radDil (2 * p) r hr.1 hr.2 u₁ - u₁) (radDil (2 * p) r hr.1 hr.2 u₂)
      obtain ⟨w₂, hw₂_val, hw₂_norm⟩ :=
        hmk_prod u₁ (radDil (2 * p) r hr.1 hr.2 u₂ - u₂)
      have hsplit : radDil p r hr.1 hr.2 f - f = w₁ + w₂ := by
        ext z hz
        rw [sub_apply, radDil_apply_of_mem r hr.1 hr.2 f hz, hprod _ (mul_mem_ball hr.1 hr.2 hz),
          hprod _ hz, add_apply, hw₁_val z hz, hw₂_val z hz, sub_apply, sub_apply,
          radDil_apply_of_mem r hr.1 hr.2 u₁ hz, radDil_apply_of_mem r hr.1 hr.2 u₂ hz]; ring
      rw [hsplit]; exact (norm_add_le w₁ w₂).trans (add_le_add
        (hw₁_norm.trans (mul_le_mul_of_nonneg_left (norm_radDil_le r hr.1 hr.2 u₂)
          (norm_nonneg _))) hw₂_norm)

/-- **Polynomial norm-density in $H^p(\mathbb{D})$**: for every `1 ≤ p < ∞`, the complex span of
the analytic monomials `Set.range (monomial p)` is norm-dense in `DiskHardySpace p`. -/
theorem dense_span_monomial (p : ℝ) [Fact (1 ≤ p)] :
    Dense (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskHardySpace p)) := fun f ↦ by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨r, hr_mem, hr_dist⟩ := Filter.nonempty_of_mem <| Filter.inter_mem
    (Ioo_mem_nhdsLT zero_lt_one)
    ((Metric.tendsto_nhds.mp (tendsto_radDil p f)) (ε / 2) (half_pos hε))
  change dist (if hr : r ∈ Set.Ico (0 : ℝ) 1 then radDil p r hr.1 hr.2 f else f) f < ε / 2
    at hr_dist
  rw [dite_eq_left ⟨hr_mem.1.le, hr_mem.2⟩] at hr_dist
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (radDil_mem_closure_span_monomial r hr_mem.1.le hr_mem.2 f) (ε / 2) (half_pos hε)
  refine ⟨q, hq_mem, (dist_triangle f (radDil p r hr_mem.1.le hr_mem.2 f) q).trans_lt ?_⟩
  rw [dist_comm f]; linarith

end RadialDensityPublic

/-! ### Section 2: Isometric Boundary $L^p$ Embedding and Fourier Coefficients -/

section BoundaryLp

/-- Canonical `Fact (1 ≤ ENNReal.ofReal p)` instance derived from `Fact (1 ≤ p)`. -/
instance instFactOneLeOfReal (p : ℝ) [Fact (1 ≤ p)] :
    Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal Fact.out⟩

/-- The radial slice `θ ↦ f (r * circleChar θ)` viewed as an element of
`Lp ℂ (ENNReal.ofReal p) unitCircleMeasure` for `r ∈ [0, 1)`. -/
noncomputable def radialSliceLp (p : ℝ) [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardySpace p) : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
  ContinuousMap.toLp (ENNReal.ofReal p) unitCircleMeasure ℂ
    ⟨fun θ ↦ f ((r : ℂ) * circleChar θ),
      f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar) fun θ ↦ by
        change (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          norm_circleChar, mul_one]; exact hr1⟩

/-- Almost-everywhere evaluation of `radialSliceLp`. -/
theorem radialSliceLp_ae_eq {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardySpace p) : (radialSliceLp p r hr0 hr1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      unitCircleMeasure] fun θ ↦ f ((r : ℂ) * circleChar θ) :=
  ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (μ := unitCircleMeasure) (𝕜 := ℂ) _

/-- The `L^p` norm of `radialSliceLp p r hr0 hr1 f` equals `‖radDil p r hr0 hr1 f‖`. -/
theorem norm_radialSliceLp {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskHardySpace p) : ‖radialSliceLp p r hr0 hr1 f‖ = ‖radDil p r hr0 hr1 f‖ := by
  have hp0 : 0 < p := hp_pos
  rw [Lp.norm_def, eLpNorm_congr_ae (radialSliceLp_ae_eq r hr0 hr1 f),
    eLpNorm_toReal_eq_radialMean_rpow hp0 f ⟨hr0, hr1⟩, ← norm_radDil_rpow r hr0 hr1 f,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- `radialSliceLp` is additive in `f`. -/
theorem radialSliceLp_add {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f g : DiskHardySpace p) : radialSliceLp p r hr0 hr1 (f + g) =
      radialSliceLp p r hr0 hr1 f + radialSliceLp p r hr0 hr1 g := by
  dsimp [radialSliceLp]; rw [← map_add]; rfl

/-- `radialSliceLp` is homogeneous in `f`. -/
theorem radialSliceLp_smul {p : ℝ} [Fact (1 ≤ p)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (c : ℂ) (f : DiskHardySpace p) :
    radialSliceLp p r hr0 hr1 (c • f) = c • radialSliceLp p r hr0 hr1 f := by
  dsimp [radialSliceLp]; rw [← map_smul]; rfl

/-- The `L^p` distance between two radial slices equals the `DiskHardySpace p` distance between the
corresponding radial dilations. -/
theorem norm_radialSliceLp_sub {p : ℝ} [Fact (1 ≤ p)] (r₁ : ℝ) (hr₁0 : 0 ≤ r₁)
    (hr₁1 : r₁ < 1) (r₂ : ℝ) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (f : DiskHardySpace p) :
    ‖radialSliceLp p r₁ hr₁0 hr₁1 f - radialSliceLp p r₂ hr₂0 hr₂1 f‖ =
      ‖radDil p r₁ hr₁0 hr₁1 f - radDil p r₂ hr₂0 hr₂1 f‖ := by
  have hp0 : 0 < p := hp_pos
  set g_diff : DiskHardySpace p := radDil p r₁ hr₁0 hr₁1 f - radDil p r₂ hr₂0 hr₂1 f
  set F : ℂ → ℂ := fun z ↦ f ((r₁ : ℂ) * z) - f ((r₂ : ℂ) * z)
  have hc : ∀ (r : ℝ), 0 ≤ r → r < 1 →
      ContinuousOn (fun z : ℂ ↦ f ((r : ℂ) * z)) (closedBall 0 1) :=
    fun r hr0 hr1 ↦ f.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
  have hF_cont : ContinuousOn F (closedBall 0 1) :=
    (hc r₁ hr₁0 hr₁1).sub (hc r₂ hr₂0 hr₂1)
  obtain ⟨MF, hMF⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF_cont
  have hlim_F : Tendsto (fun t : ℝ ↦ radialMean p g_diff t) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure)) := by
    have hcongr : (fun t : ℝ ↦ radialMean p g_diff t) =ᶠ[𝓝[<] (1 : ℝ)]
        fun t : ℝ ↦ ∫ θ, ‖F ((t : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure := by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      simp only [radialMean_def]; congr 1; funext θ
      simp only [g_diff, F, sub_apply,
        radDil_apply_of_mem _ _ _ f (mul_circleChar_mem_ball ht.1 ht.2 θ)]
    refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ MF ^ p)
      ?_ ?_ (integrable_const _) ?_).congr' hcongr.symm
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      exact ((hF_cont.comp_continuous (continuous_const.mul continuous_circleChar)
        fun θ ↦ ball_subset_closedBall (mul_circleChar_mem_ball ht.1 ht.2 θ)).norm.rpow_const
        fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      exact Real.rpow_le_rpow (_root_.norm_nonneg _)
        (hMF _ (ball_subset_closedBall (mul_circleChar_mem_ball ht.1 ht.2 θ))) hp0.le
    · refine Eventually.of_forall fun θ ↦ ?_
      have hcl : circleChar θ ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_circleChar]
      have hmap_t : Tendsto (fun t : ℝ ↦ (t : ℂ) * circleChar θ) (𝓝[<] (1 : ℝ))
          (𝓝[closedBall 0 1] circleChar θ) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ ↦
            (t : ℂ) * circleChar θ).tendsto 1).mono_left nhdsWithin_le_nhds,
          by filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
             exact ball_subset_closedBall (mul_circleChar_mem_ball ht.1 ht.2 θ)⟩
      exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp
        ((continuous_norm.tendsto _).comp ((hF_cont _ hcl).tendsto.comp hmap_t))
  have hnorm_p_eq : ∫ θ, ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure = ‖g_diff‖ ^ p :=
    tendsto_nhds_unique hlim_F (tendsto_radialMean g_diff)
  have hrad_ae : (fun θ : AddCircle (1 : ℝ) ↦
      (radialSliceLp p r₁ hr₁0 hr₁1 f : AddCircle (1 : ℝ) → ℂ) θ -
        (radialSliceLp p r₂ hr₂0 hr₂1 f : AddCircle (1 : ℝ) → ℂ) θ) =ᵐ[
      unitCircleMeasure] fun θ ↦ F (circleChar θ) := by
    filter_upwards [radialSliceLp_ae_eq r₁ hr₁0 hr₁1 f,
      radialSliceLp_ae_eq r₂ hr₂0 hr₂1 f] with θ h1 h2; rw [h1, h2]
  have hF_circ : Continuous (fun θ : AddCircle (1 : ℝ) ↦ F (circleChar θ)) :=
    hF_cont.comp_continuous continuous_circleChar fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleChar]
  rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub (radialSliceLp p r₁ hr₁0 hr₁1 f)
      (radialSliceLp p r₂ hr₂0 hr₂1 f)).trans hrad_ae),
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hF_circ.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ θ, ‖F (circleChar θ)‖ₑ ^ p ∂unitCircleMeasure =
      ENNReal.ofReal (‖g_diff‖ ^ p) := by
    rw [← hnorm_p_eq, ofReal_integral_eq_lintegral_ofReal
      ((hF_circ.norm.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    exact lintegral_congr fun θ ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg g_diff) p)
    (by positivity), ← Real.rpow_mul (norm_nonneg g_diff), mul_one_div_cancel hp0.ne',
    Real.rpow_one, ENNReal.toReal_ofReal (norm_nonneg g_diff)]

/-- Every `f : DiskHardySpace p` admits an `L^p` limit of its radial slices as `r → 1⁻`. -/
theorem exists_tendsto_radialSliceLp (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    ∃ g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure, Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 g) := by
  refine cauchy_map_iff_exists_tendsto.mp ?_
  rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  have hrad := Metric.tendsto_nhds.mp (tendsto_uniformity_iff_dist_tendsto_zero.mp
    (cauchy_map_iff'.mp (tendsto_radDil p f).cauchy_map)) ε hε
  filter_upwards [hrad, Filter.prod_mem_prod (Ico_mem_nhdsLT zero_lt_one)
    (Ico_mem_nhdsLT zero_lt_one)] with ⟨r₁, r₂⟩ hdist ⟨hr₁, hr₂⟩
  change dist (dist (if hr : r₁ ∈ Set.Ico (0 : ℝ) 1 then radDil p r₁ hr.1 hr.2 f else f)
    (if hr : r₂ ∈ Set.Ico (0 : ℝ) 1 then radDil p r₂ hr.1 hr.2 f else f)) 0 < ε at hdist
  change dist (dist
    (if hr : r₁ ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r₁ hr.1 hr.2 f else 0)
    (if hr : r₂ ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r₂ hr.1 hr.2 f else 0)) 0 < ε
  rw [dite_eq_left hr₁, dite_eq_left hr₂, dist_zero_right, Real.norm_of_nonneg dist_nonneg,
    dist_eq_norm] at hdist ⊢
  rwa [norm_radialSliceLp_sub r₁ hr₁.1 hr₁.2 r₂ hr₂.1 hr₂.2 f]

/-- The canonical isometric boundary-value embedding
`DiskHardySpace p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) unitCircleMeasure`. -/
noncomputable def boundaryLp (p : ℝ) [Fact (1 ≤ p)] :
    DiskHardySpace p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) unitCircleMeasure where
  toFun f := (exists_tendsto_radialSliceLp p f).choose
  map_add' f g := tendsto_nhds_unique (exists_tendsto_radialSliceLp p (f + g)).choose_spec <|
    ((exists_tendsto_radialSliceLp p f).choose_spec.add
      (exists_tendsto_radialSliceLp p g).choose_spec).congr' <| by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      simp only [dite_eq_left hr, radialSliceLp_add]
  map_smul' c f := tendsto_nhds_unique (exists_tendsto_radialSliceLp p (c • f)).choose_spec <|
    ((exists_tendsto_radialSliceLp p f).choose_spec.const_smul c).congr' <| by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      simp only [dite_eq_left hr, radialSliceLp_smul]
  norm_map' f := tendsto_nhds_unique (exists_tendsto_radialSliceLp p f).choose_spec.norm <|
    (tendsto_radDil p f).norm.congr' <| by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      simp only [dite_eq_left hr, norm_radialSliceLp]

/-- The radial slices `radialSliceLp p r hr0 hr1 f` converge in `L^p` to `boundaryLp p f` as
`r → 1⁻`. -/
theorem tendsto_radialSliceLp_boundaryLp (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦
      if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 (boundaryLp p f)) :=
  (exists_tendsto_radialSliceLp p f).choose_spec

/-- Fourier-coefficient bridge for `boundaryLp p f`: pairing `boundaryLp p f` against
`star (fourier n θ)` recovers `taylorCoeffCLM p n f`. -/
theorem integral_boundaryLp_mul_star_fourier (p : ℝ) [Fact (1 ≤ p)] (n : ℕ)
    (f : DiskHardySpace p) :
    ∫ θ, (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ *
        star ((AddCircle.fourier (T := 1) (n : ℤ) θ : ℂ)) ∂unitCircleMeasure =
      taylorCoeffCLM p n f := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set μ := unitCircleMeasure; set q : ℝ≥0∞ := ENNReal.ofReal p
  let χ : AddCircle (1 : ℝ) → ℂ := fun θ ↦ star ((AddCircle.fourier (T := 1) (n : ℤ) θ : ℂ))
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp_ge_one
  have hχ_norm : ∀ θ : AddCircle (1 : ℝ), ‖χ θ‖ = 1 := fun θ ↦ by
    change ‖star ((AddCircle.fourier (T := 1) (n : ℤ) θ : ℂ))‖ = 1
    rw [norm_star, AddCircle.fourier_apply, Circle.norm_coe]
  have hχ_cont : Continuous χ := continuous_star.comp (AddCircle.fourier (T :=
      1) (n : ℤ)).continuous
  have hlim_rhs : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ n * taylorCoeffCLM p n f)
      (𝓝[<] (1 : ℝ)) (𝓝 (taylorCoeffCLM p n f)) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦
      (r : ℂ) ^ n * taylorCoeffCLM p n f).tendsto 1).mono_left nhdsWithin_le_nhds
  let uFn : ℝ → Lp ℂ q μ := fun r ↦
    if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0
  let bv : Lp ℂ q μ := boundaryLp p f
  have hlim_lhs : Tendsto
      (fun r : ℝ ↦ ∫ θ, (uFn r : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ, (bv : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun r ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_radialSliceLp_boundaryLp p f))
    have hint_mul : ∀ v : Lp ℂ q μ,
        Integrable (fun θ ↦ (v : AddCircle (1 : ℝ) → ℂ) θ * χ θ) μ := fun v ↦
      Integrable.mono' ((Lp.memLp v).integrable hq1).norm
        (((Lp.memLp v).integrable hq1).aestronglyMeasurable.mul hχ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun θ ↦ by rw [norm_mul, hχ_norm, mul_one])
    rw [← integral_sub (hint_mul (uFn r)) (hint_mul bv)]
    calc ‖∫ θ, ((uFn r : AddCircle (1 : ℝ) → ℂ) θ * χ θ -
            (bv : AddCircle (1 : ℝ) → ℂ) θ * χ θ) ∂μ‖
        ≤ ∫ θ, ‖((uFn r - bv : Lp ℂ q μ) : AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ :=
          (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
            ((Lp.coeFn_sub (uFn r) bv).mono fun θ hθ ↦ by
              dsimp only; rw [← sub_mul, norm_mul, hχ_norm, mul_one, hθ, Pi.sub_apply]))
      _ = (eLpNorm (uFn r - bv : Lp ℂ q μ) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable hq1),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ ‖uFn r - bv‖ := by
          rw [Lp.norm_def]; exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le hq1)
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  symm
  have hcongr_r : ∫ θ, (uFn r : AddCircle (1 : ℝ) → ℂ) θ * χ θ ∂μ =
      ∫ θ, f ((r : ℂ) * circleChar θ) * χ θ ∂μ := by
    dsimp only [uFn]; rw [dite_eq_left ⟨hr0.le, hr1⟩]
    exact integral_congr_ae ((radialSliceLp_ae_eq r hr0.le hr1 f).mono fun θ hθ ↦ by
      dsimp only at hθ ⊢; rw [hθ])
  rw [hcongr_r]
  let term : ℕ → AddCircle (1 : ℝ) → ℂ :=
    fun k θ ↦ (taylorCoeffCLM p k f * (r : ℂ) ^ k) * circleChar θ ^ k * χ θ
  have hsum_enorm : ∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ ≠ ∞ := by
    have hpt : ∀ k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ =
        ENNReal.ofReal (‖taylorCoeffCLM p k f‖ * r ^ k) := fun k ↦ by
      have he : ∀ θ, ‖term k θ‖ₑ =
          ENNReal.ofReal (‖taylorCoeffCLM p k f‖ * r ^ k) := fun θ ↦ by
        dsimp [term]
        rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_circleChar,
          one_pow, mul_one, hχ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      simp_rw [he, lintegral_const, measure_univ, mul_one]
    simp_rw [hpt, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le k))
      (summable_norm_taylorCoeff_mul_pow f hr0.le hr1)]; exact ENNReal.ofReal_ne_top
  have htsum_eq : (fun θ : AddCircle (1 : ℝ) ↦ f ((r : ℂ) * circleChar θ) * χ θ) =
      fun θ ↦ ∑' k : ℕ, term k θ := funext fun θ ↦ by
    rw [← (hasSum_taylorCoeffCLM_mul_pow f (mul_circleChar_mem_ball hr0.le hr1 θ)).tsum_eq,
      ← tsum_mul_right]; congr 1; funext k; dsimp [term]; rw [mul_pow]; ring
  rw [htsum_eq, integral_tsum (f := term) (fun k ↦
    ((continuous_const.mul (continuous_circleChar.pow k)).mul hχ_cont).aestronglyMeasurable)
    hsum_enorm]
  have hortho : ∀ k : ℕ, ∫ θ : AddCircle (1 : ℝ), circleChar θ ^ k * χ θ ∂μ =
      if k = n then 1 else 0 := fun k ↦ by
    have heq : (fun θ : AddCircle (1 : ℝ) ↦ circleChar θ ^ k * χ θ) =
        fun θ ↦ (AddCircle.fourier (T := 1) ((k : ℤ) - (n : ℤ)) θ : ℂ) := funext fun θ ↦ by
      change circleChar θ ^ k * star ((AddCircle.fourier (T := 1) (n : ℤ) θ : ℂ)) = _
      rw [circleChar_pow, Complex.star_def, ← AddCircle.fourier_neg, sub_eq_add_neg,
        AddCircle.fourier_add]
    rw [heq]; dsimp [μ]; rw [unitCircleMeasure_def]
    by_cases hkn : k = n
    · subst hkn; simp
    · have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ))
        (-((k : ℤ) - (n : ℤ)))
      rw [Pi.single_eq_of_ne (by omega)] at hc
      have h0 : ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier (T := 1) ((k : ℤ) - (n : ℤ)) θ : ℂ)
          ∂AddCircle.haarAddCircle = 0 := by
        simpa [AddCircle.fourierCoeff, AddCircle.fourier_neg, smul_eq_mul] using hc
      simpa [hkn] using h0
  have hsingle : ∀ k : ℕ, ∫ θ, term k θ ∂μ =
      if k = n then (r : ℂ) ^ n * taylorCoeffCLM p n f else 0 := fun k ↦ by
    rw [show term k = fun θ ↦ (taylorCoeffCLM p k f * (r : ℂ) ^ k) *
          (circleChar θ ^ k * χ θ) from funext fun _ ↦ mul_assoc _ _ _,
      integral_const_mul, hortho k]
    by_cases hkn : k = n <;> simp [hkn, mul_comm]
  simp_rw [hsingle]; exact tsum_ite_eq n (fun _ ↦ (r : ℂ) ^ n * taylorCoeffCLM p n f)

/-- Equivalent `fourierCoeff` formulation of `integral_boundaryLp_mul_star_fourier`. -/
theorem fourierCoeff_boundaryLp_nat (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) (f : DiskHardySpace p) :
    AddCircle.fourierCoeff (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (n : ℤ) =
      taylorCoeffCLM p n f := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← integral_boundaryLp_mul_star_fourier p n f, AddCircle.fourierCoeff,
    unitCircleMeasure_def.symm]
  congr 1; funext θ; rw [AddCircle.fourier_neg, Complex.star_def, smul_eq_mul, mul_comm]

end BoundaryLp

end Complex.DiskHardySpace
