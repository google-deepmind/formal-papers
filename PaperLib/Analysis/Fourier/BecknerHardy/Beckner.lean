module

public import PaperLib.Analysis.Fourier.BecknerHardy.BecknerHypercontractivity
public import PaperLib.Analysis.Fourier.HausdorffYoungLp

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.EssSup.Iic
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval

/-!
# Beckner's Sharp Multidimensional Hausdorff–Young Inequality and Gaussian Saturation

On any finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`
equipped with Lebesgue measure and the unitary-frequency Fourier transform `𝓕`, Beckner (1975)
proved that centered real Gaussians saturate the Hausdorff–Young inequality: for `1 ≤ p ≤ 2` and
Hölder conjugate `p' = p.conjExponent`,

`‖𝓕 f‖_{L^{p'}(E)} ≤ becknerConst p ^ d * ‖f‖_{L^p(E)}`

where `becknerConst p = √(p ^ (1 / p) / (p') ^ (1 / p'))` for `1 < p < ∞` and `1` at `p = 1, ∞`,
with `becknerConst p < 1` for `1 < p < 2`.

## Main declarations

* `MeasureTheory.Integrable.eLpNorm_fourier_le_beckner`,
  `MeasureTheory.norm_fourierTransformLp_le_beckner`,
  `MeasureTheory.eLpNorm_fourierTransformLp_le_beckner`: Beckner's sharp multidimensional
  Hausdorff–Young inequality in `L¹`-integral, operator-norm, and `L^p`-extension forms.
* `MeasureTheory.eLpNorm_fourier_gaussian_eq_beckner`,
  `MeasureTheory.norm_fourierTransformLp_eq_beckner`,
  `MeasureTheory.eLpNorm_fourier_chirped_gaussian_lt_beckner`: exact saturation by real Gaussians
  and strict sub-extremality of chirped complex Gaussians.

## References

* Nicola Garofalo, *Dispersive equations with invariant measures*, arXiv:2509.23466 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set SchwartzMap Topology
open scoped ENNReal NNReal InnerProductSpace FourierTransform

namespace MeasureTheory

private lemma conjExponent_lt_top_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) : p.conjExponent < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hp1)⟩

private lemma one_lt_toReal_of_Ioo {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) : 1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1

private lemma holderConjugate_toReal_conjExponent {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    p.toReal.HolderConjugate p.conjExponent.toReal := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact ENNReal.HolderConjugate.toReal_of_ne_top hp_top (conjExponent_lt_top_of_one_lt hp1).ne

/-! ### One-dimensional sharp Beckner bound via Hermite density -/

section OneDimBeckner

private lemma eLpNorm_scaled_gaussian_eq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {F : ℝ → ℂ} (hF : Measurable F) :
    eLpNorm (fun u : ℝ ↦ F (Real.sqrt (2 * Real.pi * p.toReal) * u) *
        cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) p volume =
      ENNReal.ofReal (p.toReal ^ (-(1 / (2 * p.toReal)))) *
        eLpNorm F p (gaussianReal 0 1) := by
  have hp_pos_e : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos_e hp_top
  set α : ℝ := Real.sqrt (2 * Real.pi * p.toReal)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hF_lhs : AEStronglyMeasurable
      (fun u : ℝ ↦ F (α * u) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)) volume :=
    ((hF.comp (measurable_const.mul measurable_id)).mul (by fun_prop)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos_e hp_top hF_lhs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos_e hp_top hF.aestronglyMeasurable]
  have hpt : ∀ u : ℝ,
      ‖F (α * u) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)‖ₑ ^ p.toReal =
        ‖F (α * u)‖ₑ ^ p.toReal * ENNReal.ofReal (Real.exp (-((α * u) ^ 2 / 2))) := fun u ↦ by
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]; congr 1
    rw [← ofReal_norm, Complex.norm_exp,
      show (-(Real.pi : ℂ) * (u : ℂ) ^ 2).re = -Real.pi * u ^ 2 by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re],
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * p.toReal)]
    congr 2; ring
  have hl_eq : (∫⁻ u : ℝ, ‖F (α * u) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)‖ₑ ^ p.toReal) =
      ENNReal.ofReal ((Real.sqrt p.toReal)⁻¹) *
        ∫⁻ x : ℝ, ‖F x‖ₑ ^ p.toReal ∂gaussianReal 0 1 := by
    simp_rw [hpt]
    let g_int : ℝ → ℝ≥0∞ :=
      fun x ↦ ‖F x‖ₑ ^ p.toReal * ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))
    rw [show (fun u : ℝ ↦ ‖F (α * u)‖ₑ ^ p.toReal *
          ENNReal.ofReal (Real.exp (-((α * u) ^ 2 / 2)))) =
        fun u ↦ g_int (α • u) from funext fun u ↦ by simp [g_int, smul_eq_mul],
      Measure.lintegral_comp_smul volume g_int hα_pos.ne',
      Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hα_pos),
      gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      lintegral_withDensity_eq_lintegral_mul volume
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))
        (hF.eNorm.pow_const p.toReal),
      show α⁻¹ = (Real.sqrt p.toReal)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ by
        dsimp [α]; rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv, mul_comm],
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    congr 1
    have hg_meas : Measurable g_int :=
      (hF.eNorm.pow_const p.toReal).mul
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 / 2))))
    rw [← lintegral_const_mul _ hg_meas]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply, g_int]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, ENNReal.ofReal_mul (by positivity)]; ring
  rw [hl_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; congr 1
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp_pos))]; congr 1
  rw [Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le,
    ← Real.rpow_neg hp_pos.le]; congr 1; ring

private lemma fourier_hermite_span_le_beckner {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (D : ℕ) (c : ℕ → ℂ) :
    let g : ℝ → ℂ := fun u ↦ (∑ k ∈ Finset.range D, c k *
        (normHermite k (Real.sqrt (2 * Real.pi * p.toReal) * u) : ℂ)) *
        cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)
    Integrable g ∧ MemLp g p volume ∧
      eLpNorm (𝓕 g) p.conjExponent volume ≤
        ENNReal.ofReal (becknerConst p) * eLpNorm g p volume := by
  intro g
  have hp_top : p ≠ ⊤ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real1 : 1 < p.toReal := one_lt_toReal_of_Ioo hp1 hp_top
  have hp_real2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hpq := holderConjugate_toReal_conjExponent hp1 hp_top
  have hq_eq : p.conjExponent.toReal = p.toReal / (p.toReal - 1) := hpq.conjugate_eq
  have hq_top : p.conjExponent ≠ ⊤ := (conjExponent_lt_top_of_one_lt hp1).ne
  have hq1 : 1 ≤ p.conjExponent := (inferInstance : Fact (1 ≤ p.conjExponent)).out
  set α : ℝ := Real.sqrt (2 * Real.pi * p.toReal)
  set β : ℝ := Real.sqrt (2 * Real.pi * p.conjExponent.toReal)
  set lam : ℂ := -Complex.I * (Real.sqrt (p.toReal - 1) : ℂ)
  let gk : ℕ → ℝ → ℂ := fun k u ↦
    c k * ((normHermite k (α * u) : ℂ) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2))
  have hgk_int : ∀ k, Integrable (gk k) := fun k ↦
    ((integrable_poly_mul_gaussian (TauCeti.hermiteℝ k) α).const_mul
      (c k * (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ))).congr (ae_of_all _ fun u ↦ by
        dsimp only [gk]; rw [normHermite_eq_eval_hermiteℝ, div_eq_mul_inv]; push_cast; ring)
  have hgk_memLp : ∀ k, MemLp (gk k) p volume := fun k ↦
    ((memLp_poly_mul_gaussian (TauCeti.hermiteℝ k) α p hp0).const_mul
      (c k * (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ))).ae_eq (ae_of_all _ fun u ↦ by
        dsimp only [gk]; rw [normHermite_eq_eval_hermiteℝ, div_eq_mul_inv]; push_cast; ring)
  have hg_sum : g = fun u ↦ ∑ k ∈ Finset.range D, gk k u := by
    ext u; dsimp only [g, gk]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfin_int : ∀ u : Finset ℕ, Integrable (fun x : ℝ ↦ ∑ k ∈ u, gk k x) := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert k u hk ih =>
      exact ((hgk_int k).add ih).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_insert hk])
  have hg_int : Integrable g := hg_sum ▸ hfin_int (Finset.range D)
  have hg_memLp : MemLp g p volume := by
    have hfin : ∀ u : Finset ℕ, MemLp (fun x ↦ ∑ k ∈ u, gk k x) p volume := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert k u hk ih =>
        exact ((hgk_memLp k).add ih).ae_eq (ae_of_all _ fun x ↦ by simp [Finset.sum_insert hk])
    rw [hg_sum]; exact hfin (Finset.range D)
  refine ⟨hg_int, hg_memLp, ?_⟩
  let P : ℝ → ℂ := fun x ↦ ∑ k ∈ Finset.range D, c k * (normHermite k x : ℂ)
  let Q : ℝ → ℂ := fun y ↦ ∑ k ∈ Finset.range D, c k * lam ^ k * (normHermite k y : ℂ)
  have hP_meas : Measurable P := by dsimp only [P]; fun_prop
  have hQ_meas : Measurable Q := by dsimp only [Q]; fun_prop
  have hFg_eq : 𝓕 g = fun ξ ↦ Q (β * ξ) * cexp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
    have hsum_f : ∀ u : Finset ℕ, 𝓕 (fun x : ℝ ↦ ∑ k ∈ u, gk k x) =
        fun ξ ↦ (∑ k ∈ u, c k * lam ^ k * (normHermite k (β * ξ) : ℂ)) *
          cexp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => ext ξ; simp [Real.fourier_eq]
      | @insert k u hk ih =>
        ext ξ
        rw [show (fun x : ℝ ↦ ∑ j ∈ insert k u, gk j x) = gk k + fun x ↦ ∑ j ∈ u, gk j x from
            funext fun x ↦ Finset.sum_insert hk,
          congrFun ((hgk_int k).fourier_add (hfin_int u)) ξ, Pi.add_apply, ih,
          show gk k = c k • fun x : ℝ ↦ (normHermite k (α * x) : ℂ) *
            cexp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) from funext fun _ ↦ rfl,
          Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
          fourier_normHermite_gaussian hp_real1 k ξ, ← hq_eq, Finset.sum_insert hk]
        dsimp only [β, lam]; ring
    rw [hg_sum]; exact hsum_f (Finset.range D)
  have hP_mem : MemLp P p (gaussianReal 0 1) := by
    have hfin : ∀ u : Finset ℕ,
        MemLp (fun x ↦ ∑ k ∈ u, c k * (normHermite k x : ℂ)) p (gaussianReal 0 1) := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert k u hk ih =>
        exact (((memLp_normHermite_gaussianReal k hp_top).ofReal (K := ℂ)).const_mul
          (c k) |>.add ih).ae_eq (ae_of_all _ fun x ↦ by simp [Finset.sum_insert hk])
    exact hfin (Finset.range D)
  have hQ_mem : MemLp Q p.conjExponent (gaussianReal 0 1) := by
    have hfin : ∀ u : Finset ℕ, MemLp
        (fun y ↦ ∑ k ∈ u, c k * lam ^ k * (normHermite k y : ℂ)) p.conjExponent
        (gaussianReal 0 1) := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert k u hk ih =>
        exact (((memLp_normHermite_gaussianReal k hq_top).ofReal (K := ℂ)).const_mul
          (c k * lam ^ k) |>.add ih).ae_eq (ae_of_all _ fun x ↦ by simp [Finset.sum_insert hk])
    exact hfin (Finset.range D)
  rw [hFg_eq, eLpNorm_scaled_gaussian_eq hq1 hq_top hQ_meas,
    show g = fun u ↦ P (α * u) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) from rfl,
    eLpNorm_scaled_gaussian_eq hp1.le hp_top hP_meas]
  have hmehler := gaussian_complex_mehler_hypercontractivity hp_real1 hp_real2 D c
  rw [← hq_eq] at hmehler
  have hQP_le : eLpNorm Q p.conjExponent (gaussianReal 0 1) ≤ eLpNorm P p (gaussianReal 0 1) := by
    rw [← ofReal_lpNorm hQ_mem, lpNorm_eq_integral_norm_rpow_toReal (zero_lt_one.trans_le hq1).ne'
        hq_top hQ_mem.aestronglyMeasurable, ← ofReal_lpNorm hP_mem,
      lpNorm_eq_integral_norm_rpow_toReal (zero_lt_one.trans hp1).ne' hp_top
        hP_mem.aestronglyMeasurable, ← one_div, ← one_div]
    exact ENNReal.ofReal_le_ofReal hmehler
  have hconst_eq : p.conjExponent.toReal ^ (-(1 / (2 * p.conjExponent.toReal))) =
      becknerConst p * p.toReal ^ (-(1 / (2 * p.toReal))) := by
    rw [becknerConst_def, becknerRatio_of_one_lt hp1 hp_top, Real.sqrt_eq_rpow,
      Real.div_rpow (Real.rpow_nonneg hpq.pos.le _) (Real.rpow_nonneg hpq.symm.pos.le _),
      ← Real.rpow_mul hpq.pos.le, ← Real.rpow_mul hpq.symm.pos.le,
      div_eq_mul_inv (p.toReal ^ _) (p.conjExponent.toReal ^ _), mul_right_comm,
      ← Real.rpow_add hpq.pos,
      show 1 / p.toReal * (1 / 2) + -(1 / (2 * p.toReal)) = 0 by ring,
      Real.rpow_zero, one_mul, ← Real.rpow_neg hpq.symm.pos.le]
    congr 1; ring
  calc ENNReal.ofReal (p.conjExponent.toReal ^ (-(1 / (2 * p.conjExponent.toReal)))) *
        eLpNorm Q p.conjExponent (gaussianReal 0 1)
      ≤ ENNReal.ofReal (p.conjExponent.toReal ^ (-(1 / (2 * p.conjExponent.toReal)))) *
          eLpNorm P p (gaussianReal 0 1) := by gcongr
    _ = ENNReal.ofReal (becknerConst p) *
          (ENNReal.ofReal (p.toReal ^ (-(1 / (2 * p.toReal)))) *
            eLpNorm P p (gaussianReal 0 1)) := by
        rw [hconst_eq, ENNReal.ofReal_mul (becknerConst_pos p).le, mul_assoc]

private lemma norm_fourierTransformLp_real_le_beckner {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp2 : p ≤ 2) :
    ‖fourierTransformLp ℝ p hp2‖ ≤ becknerConst p := by
  rcases hp.out.eq_or_lt with rfl | hp1
  · simpa using norm_fourierTransformLp_le (E := ℝ) hp2
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · simpa using norm_fourierTransformLp_le (E := ℝ) le_rfl
  have hp_top : p ≠ ⊤ := (hp2_lt.trans ENNReal.ofNat_lt_top).ne
  have hp_pos_e : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos_r : 0 < p.toReal := ENNReal.toReal_pos hp_pos_e hp_top
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ p volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM hp_top
  refine ContinuousLinearMap.opNorm_le_bound _ (becknerConst_pos p).le fun u ↦ ?_
  refine hdense.induction (fun v hv ↦ ?_) (isClosed_le (by fun_prop) (by fun_prop)) u
  rcases hv with ⟨φ, rfl⟩
  change ‖fourierTransformLp ℝ p hp2 (φ.toLp p volume)‖ ≤ becknerConst p * ‖φ.toLp p volume‖
  set α : ℝ := Real.sqrt (2 * Real.pi * p.toReal)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have htrunc_bound : ∀ R : ℕ,
      let η : ℝ → ℂ := (Icc (-(R : ℝ)) (R : ℝ)).indicator (φ : ℝ → ℂ)
      ∃ hηp : MemLp η p volume,
        ‖fourierTransformLp ℝ p hp2 (hηp.toLp η)‖ ≤ becknerConst p * ‖hηp.toLp η‖ := by
    intro R η
    have hη_meas : Measurable η := φ.continuous.measurable.indicator measurableSet_Icc
    have hη_le : ∀ u : ℝ, ‖η u‖ ≤ ‖φ u‖ := fun u ↦ by
      by_cases hu : u ∈ Icc (-(R : ℝ)) (R : ℝ) <;> simp [η, hu]
    have hηp : MemLp η p volume :=
      (φ.memLp p hp_pos_e volume).mono hη_meas.aestronglyMeasurable (ae_of_all _ hη_le)
    refine ⟨hηp, ?_⟩
    let FR : ℝ → ℂ := fun x ↦ η (α⁻¹ * x) * cexp (((x ^ 2 / (2 * p.toReal) : ℝ) : ℂ))
    have hFR_meas : Measurable FR :=
      (hη_meas.comp (measurable_const.mul measurable_id)).mul (by fun_prop)
    obtain ⟨Mφ, hMφ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, ‖φ u‖ ≤ M := by
      obtain ⟨C, hC⟩ := φ.decay' 0 0
      refine ⟨|C|, abs_nonneg C, fun u ↦ ?_⟩
      have h0 := hC u; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_abs_self C)
    have hFR_bdd : ∀ x : ℝ, ‖FR x‖ ≤ Mφ * Real.exp ((α * R) ^ 2 / (2 * p.toReal)) := fun x ↦ by
      by_cases hx : α⁻¹ * x ∈ Icc (-(R : ℝ)) (R : ℝ)
      · have h_abs : |x| ≤ α * R := by
          rw [abs_le]
          have h1 := mul_le_mul_of_nonneg_left hx.1 hα_pos.le
          have h2 := mul_le_mul_of_nonneg_left hx.2 hα_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul, mul_neg] at h1
          rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at h2
          exact ⟨h1, h2⟩
        dsimp only [FR]; rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
        exact mul_le_mul ((hη_le _).trans (hMφ.2 _))
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h_abs 2) (by positivity)))
          (Real.exp_pos _).le hMφ.1
      · dsimp only [FR]
        rw [show η (α⁻¹ * x) = 0 from indicator_of_notMem hx _, zero_mul, norm_zero]
        exact mul_nonneg hMφ.1 (Real.exp_pos _).le
    have hFR_mem2 : MemLp FR 2 (gaussianReal 0 1) :=
      MemLp.of_bound hFR_meas.aestronglyMeasurable _ (ae_of_all _ hFR_bdd)
    let f2 : Lp ℂ 2 (gaussianReal 0 1) := hFR_mem2.toLp FR
    let coeff : ℕ → ℂ := fun k ↦ (TauCeti.gaussianHermiteHilbertBasis ℂ).repr f2 k
    have htend_L2 : Tendsto
        (fun N : ℕ ↦ ‖(∑ k ∈ Finset.range N,
          coeff k • TauCeti.gaussianHermiteHilbertBasis ℂ k) - f2‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        ((TauCeti.gaussianHermiteHilbertBasis ℂ).hasSum_repr f2).tendsto_sum_nat
    let PN : ℕ → ℝ → ℂ := fun N x ↦ ∑ k ∈ Finset.range N, coeff k * (normHermite k x : ℂ)
    let gN : ℕ → ℝ → ℂ := fun N u ↦ PN N (α * u) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)
    have hgN_prop : ∀ N : ℕ, Integrable (gN N) ∧ MemLp (gN N) p volume ∧
        eLpNorm (𝓕 (gN N)) p.conjExponent volume ≤
          ENNReal.ofReal (becknerConst p) * eLpNorm (gN N) p volume :=
      fun N ↦ fourier_hermite_span_le_beckner hp1 hp2 N coeff
    have hη_eq : ∀ u : ℝ, η u = FR (α * u) * cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := fun u ↦ by
      dsimp only [FR]
      rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, mul_assoc, ← Complex.exp_add]
      have hsq : α ^ 2 = 2 * Real.pi * p.toReal := Real.sq_sqrt (by positivity)
      have hr : (α * u) ^ 2 / (2 * p.toReal) - Real.pi * u ^ 2 = 0 := by
        rw [mul_pow, hsq]; field_simp [hp_pos_r.ne']; ring
      rw [show (((α * u) ^ 2 / (2 * p.toReal) : ℝ) : ℂ) + -(Real.pi : ℂ) * (u : ℂ) ^ 2 =
        (((α * u) ^ 2 / (2 * p.toReal) - Real.pi * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        hr, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have hPN_ae : ∀ N : ℕ,
        ((∑ k ∈ Finset.range N, coeff k • TauCeti.gaussianHermiteHilbertBasis ℂ k :
          Lp ℂ 2 (gaussianReal 0 1)) : ℝ → ℂ) =ᵐ[gaussianReal 0 1] PN N := fun N ↦ by
      have hfin : ∀ u : Finset ℕ,
          ((∑ k ∈ u, coeff k • TauCeti.gaussianHermiteHilbertBasis ℂ k :
            Lp ℂ 2 (gaussianReal 0 1)) : ℝ → ℂ) =ᵐ[gaussianReal 0 1]
            fun x ↦ ∑ k ∈ u, coeff k * (normHermite k x : ℂ) := fun u ↦ by
        induction u using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 (gaussianReal 0 1)] with x hx
          rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
        | @insert k u hk ih =>
          rw [Finset.sum_insert hk]
          filter_upwards [Lp.coeFn_add (coeff k • TauCeti.gaussianHermiteHilbertBasis ℂ k)
              (∑ j ∈ u, coeff j • TauCeti.gaussianHermiteHilbertBasis ℂ j),
            Lp.coeFn_smul (coeff k) (TauCeti.gaussianHermiteHilbertBasis ℂ k),
            TauCeti.coeFn_gaussianHermiteHilbertBasis ℂ k, ih] with x hadd hsmul hbasis hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hbasis, hih, Finset.sum_insert hk,
            smul_eq_mul, ← normHermite_def]; rfl
      exact hfin (Finset.range N)
    have htend_Lp_real : Tendsto
        (fun N : ℕ ↦ ‖(hgN_prop N).2.1.toLp (gN N) - hηp.toLp η‖) atTop (𝓝 0) := by
      have hdom : ∀ N : ℕ, ‖(hgN_prop N).2.1.toLp (gN N) - hηp.toLp η‖ ≤
          p.toReal ^ (-(1 / (2 * p.toReal))) *
            ‖(∑ k ∈ Finset.range N, coeff k • TauCeti.gaussianHermiteHilbertBasis ℂ k) - f2‖ := by
        intro N; rw [Lp.norm_def, Lp.norm_def]
        have hae_sub : (((hgN_prop N).2.1.toLp (gN N) - hηp.toLp η : Lp ℂ p volume) : ℝ → ℂ)
            =ᵐ[volume] fun u ↦ (PN N (α * u) - FR (α * u)) *
              cexp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := by
          filter_upwards [Lp.coeFn_sub ((hgN_prop N).2.1.toLp (gN N)) (hηp.toLp η),
            (hgN_prop N).2.1.coeFn_toLp, hηp.coeFn_toLp] with u hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2, hη_eq u]; dsimp only [gN]; ring
        have hPN_meas : Measurable (fun x : ℝ ↦ PN N x - FR x) :=
          (by dsimp only [PN]; fun_prop : Measurable (PN N)).sub hFR_meas
        have hae_f2 : (((∑ k ∈ Finset.range N,
              coeff k • TauCeti.gaussianHermiteHilbertBasis ℂ k) - f2 :
              Lp ℂ 2 (gaussianReal 0 1)) : ℝ → ℂ) =ᵐ[gaussianReal 0 1]
            fun x ↦ PN N x - FR x := by
          filter_upwards [Lp.coeFn_sub
              (∑ k ∈ Finset.range N, coeff k • TauCeti.gaussianHermiteHilbertBasis ℂ k) f2,
            hPN_ae N, hFR_mem2.coeFn_toLp] with x hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]
        rw [eLpNorm_congr_ae hae_sub, eLpNorm_scaled_gaussian_eq hp1.le hp_top hPN_meas,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          ((eLpNorm_le_eLpNorm_of_exponent_le hp2).trans_eq (eLpNorm_congr_ae hae_f2).symm))
          (by positivity)
      have hzero := htend_L2.const_mul (p.toReal ^ (-(1 / (2 * p.toReal))))
      rw [mul_zero] at hzero
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hdom hzero
    have htend_gN : Tendsto (fun N : ℕ ↦ (hgN_prop N).2.1.toLp (gN N)) atTop (𝓝 (hηp.toLp η)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr htend_Lp_real
    have hstepN : ∀ N : ℕ, ‖fourierTransformLp ℝ p hp2 ((hgN_prop N).2.1.toLp (gN N))‖ ≤
        becknerConst p * ‖(hgN_prop N).2.1.toLp (gN N)‖ := fun N ↦ by
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp2 (hgN_prop N).1 (hgN_prop N).2.1),
        eLpNorm_congr_ae (hgN_prop N).2.1.coeFn_toLp,
        ← ENNReal.toReal_ofReal (becknerConst_pos p).le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgN_prop N).2.1.eLpNorm_ne_top)
        (hgN_prop N).2.2
    exact le_of_tendsto_of_tendsto
      ((continuous_norm.comp (fourierTransformLp ℝ p hp2).continuous).continuousAt.tendsto.comp
        htend_gN)
      (((continuous_const.mul continuous_norm).continuousAt.tendsto).comp htend_gN)
      (Eventually.of_forall hstepN)
  let η : ℕ → ℝ → ℂ := fun R ↦ (Icc (-(R : ℝ)) (R : ℝ)).indicator (φ : ℝ → ℂ)
  let hηp : ∀ R, MemLp (η R) p volume := fun R ↦ (htrunc_bound R).choose
  have hη_bound : ∀ R, ‖fourierTransformLp ℝ p hp2 ((hηp R).toLp (η R))‖ ≤
      becknerConst p * ‖(hηp R).toLp (η R)‖ := fun R ↦ (htrunc_bound R).choose_spec
  have htend_trunc : Tendsto (fun R : ℕ ↦ ‖(hηp R).toLp (η R) - φ.toLp p volume‖)
      atTop (𝓝 0) := by
    have hint_φp : Integrable (fun u : ℝ ↦ ‖φ u‖ ^ p.toReal) volume :=
      (integrable_norm_rpow_iff φ.continuous.aestronglyMeasurable hp_pos_e hp_top).mpr
        (φ.memLp p hp_pos_e volume)
    have hdct : Tendsto (fun R : ℕ ↦ ∫ u : ℝ, ‖η R u - φ u‖ ^ p.toReal) atTop (𝓝 0) := by
      have hmeas_R : ∀ R : ℕ, AEStronglyMeasurable
          (fun u : ℝ ↦ ‖η R u - φ u‖ ^ p.toReal) volume := fun R ↦
        ((((φ.continuous.measurable.indicator measurableSet_Icc).sub
          φ.continuous.measurable).norm).pow_const p.toReal).aestronglyMeasurable
      have hbound_R : ∀ R : ℕ, ∀ᵐ u : ℝ ∂volume,
          ‖‖η R u - φ u‖ ^ p.toReal‖ ≤ ‖φ u‖ ^ p.toReal := fun R ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hu : u ∈ Icc (-(R : ℝ)) (R : ℝ)
        · simp [η, hu, Real.zero_rpow hp_pos_r.ne', Real.rpow_nonneg (norm_nonneg _)]
        · simp [η, hu]
      have hlim_pt : ∀ᵐ u : ℝ ∂volume,
          Tendsto (fun R : ℕ ↦ ‖η R u - φ u‖ ^ p.toReal) atTop (𝓝 0) := ae_of_all _ fun u ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt |u|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have hu : u ∈ Icc (-(R : ℝ)) (R : ℝ) :=
          mem_Icc.mpr (abs_le.mp (hR₀.le.trans (Nat.cast_le.mpr hR)))
        simp [η, hu, Real.zero_rpow hp_pos_r.ne']
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (fun u ↦ ‖φ u‖ ^ p.toReal) hmeas_R hint_φp hbound_R hlim_pt
    have hrpow_tend : Tendsto
        (fun R : ℕ ↦ (∫ u : ℝ, ‖η R u - φ u‖ ^ p.toReal) ^ (1 / p.toReal)) atTop (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ (1 / p.toReal)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
      have h0 : (0 : ℝ) ^ (1 / p.toReal) = 0 := Real.zero_rpow (one_div_ne_zero hp_pos_r.ne')
      simpa only [Function.comp_def, id_eq, h0] using (hc.tendsto 0).comp hdct
    refine hrpow_tend.congr fun R ↦ ?_
    have hae : (((hηp R).toLp (η R) - φ.toLp p volume : Lp ℂ p volume) : ℝ → ℂ) =ᵐ[volume]
        fun u ↦ η R u - φ u := by
      filter_upwards [Lp.coeFn_sub ((hηp R).toLp (η R)) (φ.toLp p volume),
        (hηp R).coeFn_toLp, SchwartzMap.coeFn_toLp φ hp_pos_e volume] with u hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hm_sub : AEStronglyMeasurable (fun u ↦ η R u - φ u) volume :=
      ((φ.continuous.measurable.indicator measurableSet_Icc).sub
        φ.continuous.measurable).aestronglyMeasurable
    rw [Lp.norm_def, eLpNorm_congr_ae hae, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hp_pos_e hp_top hm_sub, one_div]
  have htend_Lp_R : Tendsto (fun R : ℕ ↦ (hηp R).toLp (η R)) atTop (𝓝 (φ.toLp p volume)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_trunc
  exact le_of_tendsto_of_tendsto
    ((continuous_norm.comp (fourierTransformLp ℝ p hp2).continuous).continuousAt.tendsto.comp
      htend_Lp_R)
    (((continuous_const.mul continuous_norm).continuousAt.tendsto).comp htend_Lp_R)
    (Eventually.of_forall hη_bound)

private lemma eLpNorm_fourier_real_le_beckner {f : ℝ → ℂ} (hf : Integrable f)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤ ENNReal.ofReal (becknerConst p) * eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  rcases eq_or_ne (eLpNorm f p volume) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (becknerConst_pos p)).ne']; exact le_top
  have hfp : MemLp f p volume :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp1)).mpr (lt_top_iff_ne_top.mpr hfin)
  have hnorm : ‖fourierTransformLp ℝ p hp2 (hfp.toLp f)‖ ≤ becknerConst p * ‖hfp.toLp f‖ :=
    (ContinuousLinearMap.le_opNorm _ (hfp.toLp f)).trans
      (mul_le_mul_of_nonneg_right (norm_fourierTransformLp_real_le_beckner hp2) (norm_nonneg _))
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp2 hf hfp),
    eLpNorm_congr_ae hfp.coeFn_toLp, ← ENNReal.toReal_ofReal (becknerConst_pos p).le,
    ← ENNReal.toReal_mul] at hnorm
  have hfin_lhs : eLpNorm (𝓕 f) p.conjExponent volume ≠ ⊤ := by
    rw [← eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp2 hf hfp)]
    exact Lp.eLpNorm_ne_top _
  exact (ENNReal.toReal_le_toReal hfin_lhs
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).mp hnorm

end OneDimBeckner

/-! ### Multidimensional tensorization and operator norm bound -/

section MultidimBeckner

private lemma inner_consEquivL {m : ℕ} (x ξ : ℝ × EuclideanSpace ℝ (Fin m)) :
    ⟪EuclideanSpace.consEquivL ℝ m x, EuclideanSpace.consEquivL ℝ m ξ⟫_ℝ =
      x.1 * ξ.1 + ⟪x.2, ξ.2⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]; simp [mul_comm]

private lemma eLpNorm_fourier_euclidean_le_beckner :
    ∀ (m : ℕ) {f : EuclideanSpace ℝ (Fin m) → ℂ}, Integrable f →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≤ 2 →
        eLpNorm (𝓕 f) p.conjExponent volume ≤
          ENNReal.ofReal (becknerConst p ^ m) * eLpNorm f p volume := by
  intro m; induction m with
  | zero =>
    intro f hf p hp1 hp2
    rw [pow_zero, ENNReal.ofReal_one, one_mul]; exact hf.eLpNorm_fourier_le hp1 hp2
  | succ m ih =>
    intro f hf p hp1 hp2
    rcases hp1.eq_or_lt with rfl | hp1_lt
    · rw [becknerConst_one, one_pow, ENNReal.ofReal_one, one_mul]
      exact hf.eLpNorm_fourier_le le_rfl hp2
    rcases hp2.eq_or_lt with rfl | hp2_lt
    · rw [becknerConst_two, one_pow, ENNReal.ofReal_one, one_mul]
      exact hf.eLpNorm_fourier_le hp1 le_rfl
    have hp_top : p ≠ ⊤ := (hp2_lt.trans ENNReal.ofNat_lt_top).ne
    have hq_top : p.conjExponent ≠ ⊤ := (conjExponent_lt_top_of_one_lt hp1_lt).ne
    have hq1 : 1 ≤ p.conjExponent := (inferInstance : Fact (1 ≤ p.conjExponent)).out
    have hpq := holderConjugate_toReal_conjExponent hp1_lt hp_top
    have hp_pos_r : 0 < p.toReal := hpq.pos
    have hq_pos_r : 0 < p.conjExponent.toReal := hpq.symm.pos
    have hq_gt_p : p.toReal < p.conjExponent.toReal := by
      have hp2_r : p.toReal < 2 := by
        simpa using (ENNReal.toReal_lt_toReal hp_top ENNReal.ofNat_ne_top).mpr hp2_lt
      have hq2_r : 2 < p.conjExponent.toReal := by
        rw [hpq.conjugate_eq, lt_div_iff₀ (sub_pos.mpr hpq.lt)]; linarith
      exact hp2_r.trans hq2_r
    set q : ℝ := p.conjExponent.toReal
    set r : ℝ := q / p.toReal
    have hr1 : 1 ≤ r := (one_le_div hp_pos_r).mpr hq_gt_p.le
    let e := EuclideanSpace.consEquivL ℝ m
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      EuclideanSpace.measurePreserving_consEquivL m
    have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    let f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ := hf.aestronglyMeasurable.mk f
    have hf₀_ae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hf₀_int : Integrable f₀ := hf.congr hf₀_ae
    rw [show 𝓕 f = 𝓕 f₀ from funext fun w ↦ Real.fourier_congr_ae hf₀_ae w,
      eLpNorm_congr_ae hf₀_ae]
    let g : ℝ × EuclideanSpace ℝ (Fin m) → ℂ := f₀ ∘ e
    have hg_meas : Measurable g := hf₀_meas.comp e.continuous.measurable
    have hg_int : Integrable g (volume.prod volume) :=
      (he_mp.integrable_comp_emb he_emb).mpr hf₀_int
    let G : ℝ → EuclideanSpace ℝ (Fin m) → ℂ := fun t η ↦ 𝓕 (fun u ↦ g (t, u)) η
    have hG_joint : Measurable (Function.uncurry G) := by
      have hker : StronglyMeasurable
          (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
            (𝐞 (-⟪p.2, p.1.2⟫_ℝ) : ℂ) * g (p.1.1, p.2)) := by
        refine Measurable.stronglyMeasurable ?_
        have h1 : Measurable
            (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
              (𝐞 (-⟪p.2, p.1.2⟫_ℝ) : ℂ)) :=
          (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
            ((continuous_snd.inner (continuous_snd.comp continuous_fst)).neg))).measurable
        have h2 : Measurable
            (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
              g (p.1.1, p.2)) :=
          hg_meas.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable
        exact h1.mul h2
      have hm := (hker.integral_prod_right' (ν := volume)).measurable
      convert hm using 2 with ⟨t, η⟩
      simp only [Function.uncurry, G, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    have hG_int_t : ∀ η : EuclideanSpace ℝ (Fin m), Integrable (fun t : ℝ ↦ G t η) volume := by
      intro η
      have hprod_η : Integrable (fun tu : ℝ × EuclideanSpace ℝ (Fin m) ↦
          (𝐞 (-⟪tu.2, η⟫_ℝ) : ℂ) * g tu) (volume.prod volume) :=
        hg_int.mono (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          ((continuous_snd.inner continuous_const).neg))).measurable.mul
          hg_meas).aestronglyMeasurable)
          (ae_of_all _ fun _ ↦ by rw [norm_mul, Circle.norm_coe, one_mul])
      simpa only [G, Real.fourier_eq, Circle.smul_def, smul_eq_mul] using
        hprod_η.integral_prod_left
    have hF_split : ∀ (τ : ℝ) (η : EuclideanSpace ℝ (Fin m)),
        𝓕 f₀ (e (τ, η)) = 𝓕 (fun t : ℝ ↦ G t η) τ := fun τ η ↦ by
      rw [Real.fourier_eq, ← he_mp.integral_comp he_emb]
      have hprod_τη : Integrable (fun tu : ℝ × EuclideanSpace ℝ (Fin m) ↦
          (𝐞 (-⟪e tu, e (τ, η)⟫_ℝ) : ℂ) * g tu) (volume.prod volume) :=
        hg_int.mono (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          ((e.continuous.inner continuous_const).neg))).measurable.mul
          hg_meas).aestronglyMeasurable)
          (ae_of_all _ fun _ ↦ by rw [norm_mul, Circle.norm_coe, one_mul])
      have heq_in : (fun x : ℝ × EuclideanSpace ℝ (Fin m) ↦
            𝐞 (-⟪e x, e (τ, η)⟫_ℝ) • f₀ (e x)) =
          fun tu ↦ (𝐞 (-⟪e tu, e (τ, η)⟫_ℝ) : ℂ) * g tu := by
        ext tu; simp [Circle.smul_def, smul_eq_mul, g]
      rw [heq_in, integral_prod _ hprod_τη, Real.fourier_real_eq]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [G]; rw [Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hch : (𝐞 (-⟪e (t, u), e (τ, η)⟫_ℝ) : ℂ) =
          (𝐞 (-(t * τ)) : ℂ) * (𝐞 (-⟪u, η⟫_ℝ) : ℂ) := by
        rw [inner_consEquivL, neg_add, Real.fourierChar_apply, Real.fourierChar_apply,
          Real.fourierChar_apply, ← Complex.exp_add]
        congr 1; push_cast; ring
      change (𝐞 (-⟪e (t, u), e (τ, η)⟫_ℝ) : ℂ) * g (t, u) =
        (𝐞 (-(t * τ)) : ℂ) * ((𝐞 (-⟪u, η⟫_ℝ) : ℂ) * g (t, u))
      rw [hch, mul_assoc]
    have hFg_meas : AEStronglyMeasurable (𝓕 f₀ ∘ e) (volume.prod volume) :=
      (hf₀_int.continuous_fourier.comp e.continuous).aestronglyMeasurable
    rw [← eLpNorm_comp_measurePreserving hf₀_int.continuous_fourier.aestronglyMeasurable he_mp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq1).ne' hq_top hFg_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1_lt).ne' hp_top
        hf₀_meas.aestronglyMeasurable]
    have hprod_lhs : (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin m), ‖(𝓕 f₀ ∘ e) z‖ₑ ^ q
          ∂volume.prod volume) =
        ∫⁻ η : EuclideanSpace ℝ (Fin m), ∫⁻ τ : ℝ, ‖𝓕 (fun t : ℝ ↦ G t η) τ‖ₑ ^ q := by
      rw [lintegral_prod_symm _ ((hf₀_int.continuous_fourier.comp
        e.continuous).measurable.eNorm.pow_const q).aemeasurable]
      exact lintegral_congr fun η ↦ lintegral_congr fun τ ↦ by
        rw [Function.comp_apply, hF_split τ η]
    have hslice_1d : ∀ η : EuclideanSpace ℝ (Fin m),
        (∫⁻ τ : ℝ, ‖𝓕 (fun t : ℝ ↦ G t η) τ‖ₑ ^ q) ≤
          ENNReal.ofReal (becknerConst p ^ q) *
            (∫⁻ t : ℝ, ‖G t η‖ₑ ^ p.toReal) ^ r := fun η ↦ by
      have h1d := eLpNorm_fourier_real_le_beckner (hG_int_t η) hp1_lt.le hp2_lt.le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq1).ne' hq_top
          (hG_int_t η).continuous_fourier.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1_lt).ne' hp_top
          (hG_int_t η).aestronglyMeasurable] at h1d
      have hpow := ENNReal.rpow_le_rpow h1d hq_pos_r.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos_r.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos_r.le,
        ENNReal.ofReal_rpow_of_pos (becknerConst_pos p), ← ENNReal.rpow_mul] at hpow
      simpa only [one_div_mul_eq_div, r, q] using hpow
    have hmink : (∫⁻ η : EuclideanSpace ℝ (Fin m),
          (∫⁻ t : ℝ, ‖G t η‖ₑ ^ p.toReal) ^ r) ^ (1 / r) ≤
        ∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin m),
          (‖G t η‖ₑ ^ p.toReal) ^ r) ^ (1 / r) :=
      TauCeti.lintegral_Lp_lintegral_le
        (((hG_joint.comp measurable_swap).eNorm).pow_const p.toReal).aemeasurable hr1
    have hprod_step1 : (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin m), ‖(𝓕 f₀ ∘ e) z‖ₑ ^ q
          ∂volume.prod volume) ^ (1 / q) ≤
        ENNReal.ofReal (becknerConst p) *
          (∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin m), ‖G t η‖ₑ ^ q) ^
            (p.toReal / q)) ^ (1 / p.toReal) := by
      have hint_le : (∫⁻ η : EuclideanSpace ℝ (Fin m),
            ∫⁻ τ : ℝ, ‖𝓕 (fun t : ℝ ↦ G t η) τ‖ₑ ^ q) ≤
          ENNReal.ofReal (becknerConst p ^ q) *
            ∫⁻ η : EuclideanSpace ℝ (Fin m), (∫⁻ t : ℝ, ‖G t η‖ₑ ^ p.toReal) ^ r :=
        (lintegral_mono hslice_1d).trans_eq (lintegral_const_mul _
          ((((hG_joint.comp measurable_swap).eNorm.pow_const
            p.toReal).lintegral_prod_right').pow_const r))
      rw [hprod_lhs]
      calc (∫⁻ η : EuclideanSpace ℝ (Fin m), ∫⁻ τ : ℝ, ‖𝓕 (fun t : ℝ ↦ G t η) τ‖ₑ ^ q) ^ (1 / q)
          ≤ (ENNReal.ofReal (becknerConst p ^ q) *
              ∫⁻ η : EuclideanSpace ℝ (Fin m), (∫⁻ t : ℝ, ‖G t η‖ₑ ^ p.toReal) ^ r) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = ENNReal.ofReal (becknerConst p) *
              ((∫⁻ η : EuclideanSpace ℝ (Fin m), (∫⁻ t : ℝ, ‖G t η‖ₑ ^ p.toReal) ^ r) ^
                (1 / r)) ^ (1 / p.toReal) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (becknerConst_pos p) q),
              ← Real.rpow_mul (becknerConst_pos p).le, mul_one_div_cancel hq_pos_r.ne',
              Real.rpow_one, ← ENNReal.rpow_mul]
            congr 2; dsimp [r]; field_simp [hp_pos_r.ne', hq_pos_r.ne']
        _ ≤ ENNReal.ofReal (becknerConst p) *
              (∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin m),
                (‖G t η‖ₑ ^ p.toReal) ^ r) ^ (1 / r)) ^ (1 / p.toReal) := by gcongr
        _ = ENNReal.ofReal (becknerConst p) *
              (∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin m), ‖G t η‖ₑ ^ q) ^
                (p.toReal / q)) ^ (1 / p.toReal) := by
            have hexp_pr : p.toReal * r = q := mul_div_cancel₀ _ hp_pos_r.ne'
            have hexp_inv : 1 / r = p.toReal / q := by
              dsimp [r]; field_simp [hp_pos_r.ne', hq_pos_r.ne']
            simp_rw [← ENNReal.rpow_mul, hexp_pr, hexp_inv]
    have hae_ih : ∀ᵐ t : ℝ ∂volume,
        (∫⁻ η : EuclideanSpace ℝ (Fin m), ‖G t η‖ₑ ^ q) ^ (p.toReal / q) ≤
          ENNReal.ofReal ((becknerConst p ^ m) ^ p.toReal) *
            ∫⁻ u : EuclideanSpace ℝ (Fin m), ‖g (t, u)‖ₑ ^ p.toReal := by
      filter_upwards [hg_int.prod_right_ae] with t ht
      have hih_t := ih ht hp1_lt.le hp2_lt.le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq1).ne' hq_top
          ht.continuous_fourier.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1_lt).ne' hp_top
          ht.aestronglyMeasurable] at hih_t
      have hp_pow := ENNReal.rpow_le_rpow hih_t hp_pos_r.le
      rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ hp_pos_r.le,
        ENNReal.ofReal_rpow_of_pos (pow_pos (becknerConst_pos p) m),
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos_r.ne', ENNReal.rpow_one] at hp_pow
      exact hp_pow
    have hint_t_le : (∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin m), ‖G t η‖ₑ ^ q) ^
          (p.toReal / q)) ≤
        ENNReal.ofReal ((becknerConst p ^ m) ^ p.toReal) *
          ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f₀ x‖ₑ ^ p.toReal := by
      calc (∫⁻ t : ℝ, (∫⁻ η : EuclideanSpace ℝ (Fin m), ‖G t η‖ₑ ^ q) ^ (p.toReal / q))
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal ((becknerConst p ^ m) ^ p.toReal) *
              ∫⁻ u : EuclideanSpace ℝ (Fin m), ‖g (t, u)‖ₑ ^ p.toReal := lintegral_mono_ae hae_ih
        _ = ENNReal.ofReal ((becknerConst p ^ m) ^ p.toReal) *
              ∫⁻ t : ℝ, ∫⁻ u : EuclideanSpace ℝ (Fin m), ‖g (t, u)‖ₑ ^ p.toReal :=
            lintegral_const_mul _ ((hg_meas.eNorm.pow_const p.toReal).lintegral_prod_right')
        _ = ENNReal.ofReal ((becknerConst p ^ m) ^ p.toReal) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f₀ x‖ₑ ^ p.toReal := by
            rw [← lintegral_prod _ (hg_meas.eNorm.pow_const p.toReal).aemeasurable,
              ← he_mp.lintegral_comp (hf₀_meas.eNorm.pow_const p.toReal)]; rfl
    calc (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin m), ‖(𝓕 f₀ ∘ e) z‖ₑ ^ q ∂volume.prod volume) ^ (1 / q)
        ≤ ENNReal.ofReal (becknerConst p) *
            (ENNReal.ofReal ((becknerConst p ^ m) ^ p.toReal) *
              ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f₀ x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          hprod_step1.trans (by gcongr)
      _ = ENNReal.ofReal (becknerConst p ^ (m + 1)) *
            (∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)), ‖f₀ x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc]; congr 1
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (pow_pos (becknerConst_pos p) m) _),
            ← Real.rpow_mul (pow_nonneg (becknerConst_pos p).le m),
            mul_one_div_cancel hp_pos_r.ne', Real.rpow_one,
            ← ENNReal.ofReal_mul (becknerConst_pos p).le, pow_succ']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Beckner's sharp multidimensional Hausdorff–Young inequality (`L¹ ∩ L^p` integral form)**:
on any finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`, for
`1 ≤ p ≤ 2` and any integrable `f : E → ℂ`,
`eLpNorm (𝓕 f) p.conjExponent volume ≤ ENNReal.ofReal (becknerConst p ^ d) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_le_beckner {f : E → ℂ} (hf : Integrable f)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ E) * eLpNorm f p volume := by
  let U : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] E :=
    (stdOrthonormalBasis ℝ E).repr.symm
  have hU_mp : MeasurePreserving U volume volume := U.measurePreserving
  have hU_emb : MeasurableEmbedding U := U.toHomeomorph.measurableEmbedding
  have hfU : Integrable (f ∘ U) := (hU_mp.integrable_comp_emb hU_emb).mpr hf
  have hF_comp : 𝓕 (f ∘ U) = 𝓕 f ∘ U := funext fun w ↦ Real.fourier_comp_linearIsometry U f w
  rw [← eLpNorm_comp_measurePreserving hf.continuous_fourier.aestronglyMeasurable hU_mp, ← hF_comp,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hU_mp]
  exact eLpNorm_fourier_euclidean_le_beckner (Module.finrank ℝ E) hfU hp1 hp2

/-- **Beckner's sharp multidimensional Hausdorff–Young operator norm bound**:
`‖fourierTransformLp E p hp2‖ ≤ becknerConst p ^ Module.finrank ℝ E` for `1 ≤ p ≤ 2`. -/
theorem norm_fourierTransformLp_le_beckner {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    ‖fourierTransformLp E p hp2‖ ≤ becknerConst p ^ Module.finrank ℝ E := by
  have hp_ne_top : p ≠ ⊤ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hq0 : p.conjExponent ≠ 0 :=
    (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.conjExponent)).out).ne'
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (becknerConst_pos p).le _) fun u ↦ ?_
  refine hdense.induction (fun v hv ↦ ?_) (isClosed_le (by fun_prop) (by fun_prop)) u
  rcases hv with ⟨φ, rfl⟩
  change ‖fourierTransformLp E p hp2 (φ.toLp p volume)‖ ≤
    becknerConst p ^ Module.finrank ℝ E * ‖φ.toLp p volume‖
  rw [fourierTransformLp_toLp_schwartz hp2 φ, Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm ((𝓕 φ).toLp p.conjExponent volume : E → ℂ) p.conjExponent volume =
      eLpNorm (𝓕 (φ : E → ℂ)) p.conjExponent volume :=
    (eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (𝓕 φ) hq0 volume)).trans
      (eLpNorm_congr_ae (ae_of_all _ fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ))
  have h2 : eLpNorm (φ.toLp p volume : E → ℂ) p volume = eLpNorm (φ : E → ℂ) p volume :=
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ hp0 volume)
  rw [h1, h2, ← ENNReal.toReal_ofReal (pow_nonneg (becknerConst_pos p).le _), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (φ.memLp p hp0 volume).eLpNorm_ne_top)
    (φ.integrable.eLpNorm_fourier_le_beckner hp.out hp2)

/-- **Beckner's sharp multidimensional Hausdorff–Young `eLpNorm` bound on `L^p(E)`**:
for `1 ≤ p ≤ 2` and any `f ∈ L^p(E)`,
`eLpNorm (fourierTransformLp E p hp2 f) p.conjExponent volume ≤
  ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ E) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_le_beckner {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (f : Lp ℂ p (volume : Measure E)) :
    eLpNorm (fourierTransformLp E p hp2 f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ E) * eLpNorm f p volume := by
  have hnorm : ‖fourierTransformLp E p hp2 f‖ ≤ becknerConst p ^ Module.finrank ℝ E * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_fourierTransformLp_le_beckner hp2) (norm_nonneg f))
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (pow_nonneg (becknerConst_pos p).le _),
    ← ENNReal.toReal_mul] at hnorm
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))).mp hnorm

end MultidimBeckner

/-! ### Exact real Gaussian saturation and strict chirped Gaussian sub-extremality -/

section GaussianSaturation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_cexp_neg_real_mul_sq_norm {c : ℝ} (hc : 0 < c)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ⊤) :
    eLpNorm (fun x : E ↦ cexp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2)) r volume =
      ENNReal.ofReal
        ((Real.pi / (r.toReal * c)) ^ ((Module.finrank ℝ E : ℝ) / (2 * r.toReal))) := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hm : AEStronglyMeasurable (fun x : E ↦ cexp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2)) volume :=
    (by fun_prop : Continuous fun x : E ↦ cexp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2)).aestronglyMeasurable
  have hmem : MemLp (fun x : E ↦ cexp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2)) r volume := by
    let gS := SchwartzMap.gaussian (V := E) (b := (c : ℂ)) (by simpa using hc)
    exact (gS.memLp r hr0 volume).ae_eq (ae_of_all _ fun x ↦ by
      rw [SchwartzMap.gaussian_apply])
  rw [← ofReal_lpNorm hmem, lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hm]; congr 1
  have hpt : ∀ x : E, ‖cexp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2)‖ ^ r.toReal =
      Real.exp (-(r.toReal * c) * ‖x‖ ^ 2) := fun x ↦ by
    rw [Complex.norm_exp, show (-(c : ℂ) * (‖x‖ : ℂ) ^ 2).re = -c * ‖x‖ ^ 2 by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re],
      ← Real.exp_mul]; congr 1; ring
  simp_rw [hpt]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (mul_pos hr_pos hc),
    ← Real.rpow_mul (by positivity)]; congr 1; ring

private lemma eLpNorm_top_const_mul_cexp_neg_real_mul_sq_norm {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    eLpNorm (fun ξ : E ↦ (A : ℂ) * cexp (-(c : ℂ) * (‖ξ‖ : ℂ) ^ 2)) ⊤ volume =
      ENNReal.ofReal A := by
  let g : E → ℂ := fun ξ ↦ (A : ℂ) * cexp (-(c : ℂ) * (‖ξ‖ : ℂ) ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hnorm_g : ∀ ξ : E, ‖g ξ‖ = A * Real.exp (-c * ‖ξ‖ ^ 2) := fun ξ ↦ by
    dsimp [g]; rw [norm_mul, Complex.norm_of_nonneg hA, Complex.norm_exp,
      show (-(c : ℂ) * (‖ξ‖ : ℂ) ^ 2).re = -c * ‖ξ‖ ^ 2 by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
  rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable, eLpNormEssSup]
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [← ofReal_norm, hnorm_g ξ]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖])))
  · refine le_of_forall_lt fun b hb ↦ ?_
    have hb_top : b ≠ ⊤ := (hb.trans_le le_top).ne_top
    have hb_lt_A : b.toReal < A :=
      ((ENNReal.toReal_lt_toReal hb_top ENNReal.ofReal_ne_top).mpr hb).trans_eq
        (ENNReal.toReal_ofReal hA)
    have hcont0 : ContinuousAt (fun ξ : E ↦ ‖g ξ‖) 0 := hg_cont.norm.continuousAt
    have hg0 : ‖g 0‖ = A := by simp [hnorm_g]
    obtain ⟨U, hU_sub, hU_open, h0U⟩ :=
      mem_nhds_iff.mp (hcont0.preimage_mem_nhds (Ioi_mem_nhds (hg0 ▸ hb_lt_A)))
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨0, h0U⟩
    by_contra! hle
    have hae_le : ∀ᵐ ξ : E ∂volume, ‖g ξ‖ₑ ≤ b :=
      (ae_le_essSup (f := fun ξ : E ↦ ‖g ξ‖ₑ)).mono fun ξ hξ ↦ hξ.trans hle
    refine hU_pos.ne' (measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp hae_le))
    have hmem : b < ‖g ξ‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hb_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg (hU_sub hξ))).mpr
        (hU_sub hξ)
    exact not_le_of_gt hmem

private lemma norm_cpow_pi_div_gaussian {a β : ℝ} (d : ℕ) :
    ‖((Real.pi : ℂ) / ((a : ℂ) + Complex.I * (β : ℂ))) ^ ((d : ℂ) / 2)‖ =
      (Real.pi / Real.sqrt (a ^ 2 + β ^ 2)) ^ ((d : ℝ) / 2) := by
  set z : ℂ := (a : ℂ) + Complex.I * (β : ℂ)
  have hnorm_z : ‖z‖ = Real.sqrt (a ^ 2 + β ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
      add_zero, add_im, mul_im, one_mul]
    congr 1; ring
  rw [show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, norm_div, Complex.norm_of_nonneg Real.pi_pos.le, hnorm_z]

private lemma fourier_chirped_gaussian_norm_eq {a β : ℝ} (ha : 0 < a) (ξ : E) :
    ‖𝓕 (fun x : E ↦ cexp (-((a : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2)) ξ‖ =
      (Real.pi / Real.sqrt (a ^ 2 + β ^ 2)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(Real.pi ^ 2 * a / (a ^ 2 + β ^ 2)) * ‖ξ‖ ^ 2) := by
  set z : ℂ := (a : ℂ) + Complex.I * (β : ℂ)
  have hz_re : 0 < z.re := by simp [z, ha]
  rw [fourier_gaussian_innerProductSpace (V := E) (b := z) hz_re ξ, norm_mul,
    norm_cpow_pi_div_gaussian (Module.finrank ℝ E), Complex.norm_exp]
  congr 2
  have hre_z : z.re = a := by simp [z]
  have hnormSq_z : Complex.normSq z = a ^ 2 + β ^ 2 := by
    rw [Complex.normSq_apply]; simp [z]; ring
  have hnum : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 = ((-Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [div_eq_mul_inv, hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.inv_re, hre_z, hnormSq_z]; ring

private lemma beckner_gaussian_exponent_identity {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (d : ℕ) :
    let q : ℝ := p.conjExponent.toReal
    becknerConst p ^ d * (Real.pi / (p.toReal * a)) ^ ((d : ℝ) / (2 * p.toReal)) =
      (Real.pi / a) ^ ((d : ℝ) / (2 * p.toReal)) * q ^ (-(d : ℝ) / (2 * q)) := by
  intro q
  have hpq := holderConjugate_toReal_conjExponent hp1 hp_top
  have hp_r : 0 < p.toReal := hpq.pos
  have hq_r : 0 < q := hpq.symm.pos
  rw [becknerConst_def, becknerRatio_of_one_lt hp1 hp_top, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
    Real.div_rpow (Real.rpow_nonneg hp_r.le _) (Real.rpow_nonneg hq_r.le _),
    ← Real.rpow_mul hp_r.le, ← Real.rpow_mul hq_r.le,
    show Real.pi / (p.toReal * a) = p.toReal⁻¹ * (Real.pi / a) by field_simp [hp_r.ne', ha.ne'],
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hp_r.le,
    ← Real.rpow_neg hp_r.le, div_eq_mul_inv (p.toReal ^ _) (q ^ _), ← Real.rpow_neg hq_r.le]
  have hp_cancel : p.toReal ^ (1 / p.toReal * (1 / 2 * (d : ℝ))) *
      p.toReal ^ (-((d : ℝ) / (2 * p.toReal))) = 1 := by
    rw [← Real.rpow_add hp_r,
      show 1 / p.toReal * (1 / 2 * (d : ℝ)) + -((d : ℝ) / (2 * p.toReal)) = 0 by ring,
      Real.rpow_zero]
  have hq_exp : -(1 / q * (1 / 2 * (d : ℝ))) = -(d : ℝ) / (2 * q) := by ring
  dsimp only [q] at hq_exp ⊢; rw [hq_exp]
  linear_combination ((Real.pi / a) ^ ((d : ℝ) / (2 * p.toReal)) *
    p.conjExponent.toReal ^ (-(d : ℝ) / (2 * p.conjExponent.toReal))) * hp_cancel

/-- **Exact saturation of Beckner's inequality by centered real Gaussians**: for every `a > 0`
and `1 ≤ p ≤ 2`, the Gaussian `x ↦ e^{-a ‖x‖^2}` on `E` satisfies
`eLpNorm (𝓕 g_a) p.conjExponent volume =
  ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ E) * eLpNorm g_a p volume`. -/
theorem eLpNorm_fourier_gaussian_eq_beckner {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (𝓕 fun x : E ↦ cexp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) p.conjExponent volume =
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ E) *
        eLpNorm (fun x : E ↦ cexp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) p volume := by
  set d : ℕ := Module.finrank ℝ E
  have hp_top : p ≠ ⊤ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hlhs_rhs_ga : eLpNorm (fun x : E ↦ cexp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) p volume =
      ENNReal.ofReal ((Real.pi / (p.toReal * a)) ^ ((d : ℝ) / (2 * p.toReal))) :=
    eLpNorm_cexp_neg_real_mul_sq_norm ha hp0 hp_top
  have hF_ga : 𝓕 (fun x : E ↦ cexp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) =
      fun ξ : E ↦ (((Real.pi / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        cexp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    ext ξ; have hz : (0 : ℝ) < (a : ℂ).re := by simpa using ha
    rw [fourier_gaussian_innerProductSpace (V := E) (b := (a : ℂ)) hz ξ,
      ← Complex.ofReal_div, show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by positivity)]
    congr 1; congr 1; push_cast; ring
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · rw [ENNReal.HolderConjugate.conjExponent_eq (h := .one_top), becknerConst_one, one_pow,
      ENNReal.ofReal_one, one_mul, hF_ga,
      eLpNorm_top_const_mul_cexp_neg_real_mul_sq_norm (by positivity) (by positivity),
      hlhs_rhs_ga, ENNReal.toReal_one, one_mul, mul_one]
  · have hq_top : p.conjExponent ≠ ⊤ := (conjExponent_lt_top_of_one_lt hp1_lt).ne
    have hq1 : 1 ≤ p.conjExponent := (inferInstance : Fact (1 ≤ p.conjExponent)).out
    have hq0 : p.conjExponent ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hpq := holderConjugate_toReal_conjExponent hp1_lt hp_top
    set q : ℝ := p.conjExponent.toReal
    have hq_r : 0 < q := hpq.symm.pos
    have hA_nn : 0 ≤ (Real.pi / a) ^ ((d : ℝ) / 2) := by positivity
    have hC_nn : 0 ≤ becknerConst p ^ d := pow_nonneg (becknerConst_pos p).le d
    rw [hF_ga, show (fun ξ : E ↦ (((Real.pi / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          cexp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) =
        (((Real.pi / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
          fun ξ : E ↦ cexp (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Complex.norm_of_nonneg hA_nn,
      eLpNorm_cexp_neg_real_mul_sq_norm (by positivity) hq0 hq_top, hlhs_rhs_ga,
      ← ENNReal.ofReal_mul hA_nn, ← ENNReal.ofReal_mul hC_nn]
    congr 1
    have hinv : 1 - 1 / q = 1 / p.toReal := by
      have h := hpq.inv_add_inv_eq_one; simp only [one_div, q] at h ⊢; linarith
    have hlhs_alg : (Real.pi / a) ^ ((d : ℝ) / 2) *
          (Real.pi / (q * (Real.pi ^ 2 / a))) ^ ((d : ℝ) / (2 * q)) =
        (Real.pi / a) ^ ((d : ℝ) / (2 * p.toReal)) * q ^ (-(d : ℝ) / (2 * q)) := by
      rw [show Real.pi / (q * (Real.pi ^ 2 / a)) = q⁻¹ * (Real.pi / a)⁻¹ by
          field_simp [Real.pi_ne_zero, ha.ne', hq_r.ne'],
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hq_r.le, Real.inv_rpow (by positivity),
        ← Real.rpow_neg hq_r.le, ← Real.rpow_neg (by positivity),
        mul_comm (q ^ _), ← mul_assoc, ← Real.rpow_add (by positivity),
        show (d : ℝ) / 2 + -((d : ℝ) / (2 * q)) = (d : ℝ) / (2 * p.toReal) by
          calc (d : ℝ) / 2 + -((d : ℝ) / (2 * q)) = ((d : ℝ) / 2) * (1 - 1 / q) := by ring
            _ = _ := by rw [hinv]; ring]
      congr 2; ring
    rw [hlhs_alg, beckner_gaussian_exponent_identity ha hp1_lt hp_top d]

/-- **Exact operator norm of the Hausdorff–Young Fourier transform on `L^p(E)`**:
`‖fourierTransformLp E p hp2‖ = becknerConst p ^ Module.finrank ℝ E` for `1 ≤ p ≤ 2`. -/
theorem norm_fourierTransformLp_eq_beckner {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    ‖fourierTransformLp E p hp2‖ = becknerConst p ^ Module.finrank ℝ E := by
  refine le_antisymm (norm_fourierTransformLp_le_beckner hp2) ?_
  let φ : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := ((1 : ℝ) : ℂ)) (by simp)
  have hφ_eq : (φ : E → ℂ) = fun x : E ↦ cexp (-((1 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) :=
    funext fun x ↦ by rw [SchwartzMap.gaussian_apply]
  have hp_top : p ≠ ⊤ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hbase_pos : 0 < Real.pi / (p.toReal * 1) := by
    have := ENNReal.toReal_pos hp0 hp_top; positivity
  have hφ_pos : 0 < ‖φ.toLp p volume‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ hp0 volume), hφ_eq,
      eLpNorm_cexp_neg_real_mul_sq_norm zero_lt_one hp0 hp_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hbase_pos.le _)]
    exact Real.rpow_pos_of_pos hbase_pos _
  have hsat : ‖fourierTransformLp E p hp2 (φ.toLp p volume)‖ =
      becknerConst p ^ Module.finrank ℝ E * ‖φ.toLp p volume‖ := by
    have htoLp : φ.toLp p volume = (φ.memLp p hp0 volume).toLp (φ : E → ℂ) :=
      SchwartzMap.toLp_of_ne_zero φ hp0
    rw [Lp.norm_def, Lp.norm_def, htoLp,
      eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp2 φ.integrable (φ.memLp p hp0 volume)),
      eLpNorm_congr_ae (φ.memLp p hp0 volume).coeFn_toLp, hφ_eq,
      eLpNorm_fourier_gaussian_eq_beckner zero_lt_one hp.out hp2,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (becknerConst_pos p).le _)]
  have hle := ContinuousLinearMap.le_opNorm (fourierTransformLp E p hp2) (φ.toLp p volume)
  rw [hsat] at hle; exact le_of_mul_le_mul_right hle hφ_pos

/-- **Strict sub-extremality of chirped complex Gaussians** (`β ≠ 0`, `1 ≤ p < 2`, `dim E ≥ 1`):
for `g_{a,β}(x) = e^{-(a + iβ) ‖x‖^2}` with `a > 0` and `β ≠ 0`, one has
`eLpNorm (𝓕 g_{a,β}) p.conjExponent volume <
  ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ E) * eLpNorm g_{a,β} p volume`. -/
theorem eLpNorm_fourier_chirped_gaussian_lt_beckner (hd : 0 < Module.finrank ℝ E)
    {a β : ℝ} (ha : 0 < a) (hβ : β ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    eLpNorm (𝓕 fun x : E ↦ cexp (-((a : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2))
        p.conjExponent volume <
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ E) *
        eLpNorm (fun x : E ↦ cexp (-((a : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2))
          p volume := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let ga : E → ℂ := fun x ↦ cexp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)
  let gab : E → ℂ := fun x ↦ cexp (-((a : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2)
  have hnorm_eq : ∀ x : E, ‖gab x‖ = ‖ga x‖ := fun x ↦ by
    dsimp [gab, ga]; rw [Complex.norm_exp, Complex.norm_exp]; congr 1
    rw [show -((a : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2 =
        ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((-β * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero,
      show -(a : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have heLp_eq : eLpNorm gab p volume = eLpNorm ga p volume := by
    have hm1 : AEStronglyMeasurable gab volume :=
      (by dsimp [gab]; fun_prop : Continuous gab).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable ga volume :=
      (by dsimp [ga]; fun_prop : Continuous ga).aestronglyMeasurable
    have hp_top : p ≠ ⊤ := (hp2.trans ENNReal.ofNat_lt_top).ne
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm2]
    congr 1; exact lintegral_congr fun x ↦ by rw [← ofReal_norm, ← ofReal_norm, hnorm_eq x]
  rw [heLp_eq, ← eLpNorm_fourier_gaussian_eq_beckner ha hp1 hp2.le]
  set s : ℝ := Real.sqrt (a ^ 2 + β ^ 2)
  have hs_gt_a : a < s := (Real.lt_sqrt ha.le).mpr (by linarith [sq_pos_of_ne_zero hβ])
  have hs_pos : 0 < s := ha.trans hs_gt_a
  have hgab_int : Integrable gab :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (b := (a : ℂ) + Complex.I * (β : ℂ)) (by simp [ha]) 0 0).congr
      (ae_of_all _ fun x ↦ by simp [gab])
  have hFgab_meas : AEStronglyMeasurable (𝓕 gab) volume :=
    hgab_int.continuous_fourier.aestronglyMeasurable
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · rw [ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)]
    have hFga_eq : eLpNorm (𝓕 ga) ⊤ volume = ENNReal.ofReal ((Real.pi / a) ^ ((d : ℝ) / 2)) := by
      have h1 := eLpNorm_fourier_gaussian_eq_beckner (E := E) ha le_rfl one_le_two
      rw [ENNReal.HolderConjugate.conjExponent_eq (h := .one_top), becknerConst_one, one_pow,
        ENNReal.ofReal_one, one_mul,
        eLpNorm_cexp_neg_real_mul_sq_norm ha one_ne_zero ENNReal.one_ne_top,
        ENNReal.toReal_one, one_mul, mul_one] at h1
      exact h1
    have hFgab_le : eLpNorm (𝓕 gab) ⊤ volume ≤
        ENNReal.ofReal ((Real.pi / s) ^ ((d : ℝ) / 2)) := by
      rw [eLpNorm_exponent_top hFgab_meas, eLpNormEssSup]
      refine essSup_le_of_ae_le _ (ae_of_all _ fun ξ ↦ ?_)
      dsimp only; rw [← ofReal_norm, fourier_chirped_gaussian_norm_eq ha ξ]
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.exp_le_one_iff.mpr
        (by linarith [show 0 ≤ Real.pi ^ 2 * a / (a ^ 2 + β ^ 2) * ‖ξ‖ ^ 2 by positivity])
    change eLpNorm (𝓕 gab) ⊤ volume < eLpNorm (𝓕 ga) ⊤ volume
    rw [hFga_eq]
    exact hFgab_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_left Real.pi_pos ha hs_gt_a)
        (half_pos hd_pos)))
  · have hp_top : p ≠ ⊤ := (hp2.trans ENNReal.ofNat_lt_top).ne
    have hq_top : p.conjExponent ≠ ⊤ := (conjExponent_lt_top_of_one_lt hp1_lt).ne
    have hq1 : 1 ≤ p.conjExponent := (inferInstance : Fact (1 ≤ p.conjExponent)).out
    have hq0 : p.conjExponent ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hpq := holderConjugate_toReal_conjExponent hp1_lt hp_top
    set q : ℝ := p.conjExponent.toReal
    have hq_gt_two : 2 < q := by
      have hp2_r : p.toReal < 2 := by
        simpa using (ENNReal.toReal_lt_toReal hp_top ENNReal.ofNat_ne_top).mpr hp2
      rw [show q = p.toReal / (p.toReal - 1) from hpq.conjugate_eq,
        lt_div_iff₀ (sub_pos.mpr hpq.lt)]; linarith
    have hq_pos : 0 < q := by linarith
    have hFgab_mem : MemLp (𝓕 gab) p.conjExponent volume := by
      let c0 : ℝ := Real.pi ^ 2 * a / (a ^ 2 + β ^ 2)
      have hc0 : 0 < c0 := by dsimp [c0]; positivity
      let gS := SchwartzMap.gaussian (V := E) (b := (c0 : ℂ)) (by simpa using hc0)
      have hdom : MemLp (fun ξ : E ↦ (((Real.pi / s) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          cexp (-(c0 : ℂ) * (‖ξ‖ : ℂ) ^ 2)) p.conjExponent volume :=
        ((gS.memLp p.conjExponent hq0 volume).const_mul
          ((((Real.pi / s) ^ ((d : ℝ) / 2) : ℝ) : ℂ))).ae_eq (ae_of_all _ fun ξ ↦ by
          dsimp only [gS]; rw [SchwartzMap.gaussian_apply])
      refine hdom.mono hFgab_meas (ae_of_all _ fun ξ ↦ ?_)
      have hA_nn : 0 ≤ (Real.pi / s) ^ ((d : ℝ) / 2) := by positivity
      rw [fourier_chirped_gaussian_norm_eq ha ξ, norm_mul, Complex.norm_of_nonneg hA_nn,
        Complex.norm_exp, show (-(c0 : ℂ) * (‖ξ‖ : ℂ) ^ 2).re = -c0 * ‖ξ‖ ^ 2 by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
    have hFgab_val : eLpNorm (𝓕 gab) p.conjExponent volume =
        ENNReal.ofReal ((a / s) ^ (((q - 2) * (d : ℝ)) / (2 * q)) *
          ((Real.pi / a) ^ ((d : ℝ) / (2 * p.toReal)) * q ^ (-(d : ℝ) / (2 * q)))) := by
      rw [← ofReal_lpNorm hFgab_mem, lpNorm_eq_integral_norm_rpow_toReal hq0 hq_top hFgab_meas]
      congr 1
      have hpt : (fun ξ : E ↦ ‖𝓕 gab ξ‖ ^ q) = fun ξ : E ↦
          (Real.pi / s) ^ (q * ((d : ℝ) / 2)) *
            Real.exp (-(q * (Real.pi ^ 2 * a / s ^ 2)) * ‖ξ‖ ^ 2) := funext fun ξ ↦ by
        rw [fourier_chirped_gaussian_norm_eq ha ξ,
          show Real.sqrt (a ^ 2 + β ^ 2) = s from rfl,
          show a ^ 2 + β ^ 2 = s ^ 2 from (Real.sq_sqrt (by positivity)).symm,
          Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          ← Real.rpow_mul (by positivity), mul_comm ((d : ℝ) / 2) q, ← Real.exp_mul]
        congr 2; ring
      rw [hpt, integral_const_mul,
        GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity),
        show q * ((d : ℝ) / 2) * q⁻¹ = (d : ℝ) / 2 by field_simp [hq_pos.ne'],
        show Real.pi / (q * (Real.pi ^ 2 * a / s ^ 2)) = s ^ 2 * a⁻¹ * Real.pi⁻¹ * q⁻¹ by
          field_simp [Real.pi_ne_zero, ha.ne', hq_pos.ne', hs_pos.ne'],
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
      have hd_cast : (Module.finrank ℝ E : ℝ) = (d : ℝ) := rfl
      have hq_cast : p.conjExponent.toReal = q := rfl
      rw [hd_cast, hq_cast,
        Real.div_rpow Real.pi_pos.le hs_pos.le,
        Real.div_rpow Real.pi_pos.le ha.le,
        Real.div_rpow ha.le hs_pos.le,
        div_eq_mul_inv (Real.pi ^ ((d : ℝ) / 2)),
        div_eq_mul_inv (Real.pi ^ ((d : ℝ) / (2 * p.toReal))),
        div_eq_mul_inv (a ^ _), Real.inv_rpow ha.le,
        Real.inv_rpow Real.pi_pos.le, Real.inv_rpow hq_pos.le,
        ← Real.rpow_neg hs_pos.le, ← Real.rpow_neg ha.le,
        ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg hq_pos.le]
      have hinv : 1 - 1 / q = 1 / p.toReal := by
        have h := hpq.inv_add_inv_eq_one; simp only [one_div, q] at h ⊢; linarith
      have hs_exp : -((d : ℝ) / 2) + (2 : ℕ) * ((d : ℝ) / 2 * q⁻¹) =
          -((q - 2) * (d : ℝ) / (2 * q)) := by push_cast; field_simp [hq_pos.ne']; ring
      have hpi_exp : (d : ℝ) / 2 + -((d : ℝ) / 2 * q⁻¹) = (d : ℝ) / (2 * p.toReal) := by
        calc (d : ℝ) / 2 + -((d : ℝ) / 2 * q⁻¹) = ((d : ℝ) / 2) * (1 - 1 / q) := by ring
          _ = _ := by rw [hinv]; ring
      have ha_exp : -((d : ℝ) / 2 * q⁻¹) =
          (q - 2) * (d : ℝ) / (2 * q) + -((d : ℝ) / (2 * p.toReal)) := by
        rw [show (d : ℝ) / (2 * p.toReal) = ((d : ℝ) / 2) * (1 - 1 / q) by rw [hinv]; ring]
        field_simp [hq_pos.ne']; ring
      have hq_exp : -((d : ℝ) / 2 * q⁻¹) = -(d : ℝ) / (2 * q) := by ring
      calc (Real.pi ^ ((d : ℝ) / 2) * s ^ (-((d : ℝ) / 2))) *
              (s ^ ((2 : ℕ) * ((d : ℝ) / 2 * q⁻¹)) * a ^ (-((d : ℝ) / 2 * q⁻¹)) *
                Real.pi ^ (-((d : ℝ) / 2 * q⁻¹)) * q ^ (-((d : ℝ) / 2 * q⁻¹)))
          = (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-((d : ℝ) / 2 * q⁻¹))) *
              (s ^ (-((d : ℝ) / 2)) * s ^ ((2 : ℕ) * ((d : ℝ) / 2 * q⁻¹))) *
              a ^ (-((d : ℝ) / 2 * q⁻¹)) * q ^ (-((d : ℝ) / 2 * q⁻¹)) := by ring
        _ = Real.pi ^ ((d : ℝ) / (2 * p.toReal)) * s ^ (-((q - 2) * (d : ℝ) / (2 * q))) *
              (a ^ ((q - 2) * (d : ℝ) / (2 * q)) * a ^ (-((d : ℝ) / (2 * p.toReal)))) *
              q ^ (-(d : ℝ) / (2 * q)) := by
            rw [← Real.rpow_add Real.pi_pos, hpi_exp, ← Real.rpow_add hs_pos, hs_exp,
              show a ^ (-((d : ℝ) / 2 * q⁻¹)) =
                a ^ ((q - 2) * (d : ℝ) / (2 * q)) * a ^ (-((d : ℝ) / (2 * p.toReal))) by
                rw [ha_exp, Real.rpow_add ha],
              hq_exp]
        _ = (a ^ ((q - 2) * (d : ℝ) / (2 * q)) * (s ^ ((q - 2) * (d : ℝ) / (2 * q)))⁻¹) *
              (Real.pi ^ ((d : ℝ) / (2 * p.toReal)) * (a ^ ((d : ℝ) / (2 * p.toReal)))⁻¹ *
                q ^ (-(d : ℝ) / (2 * q))) := by
            rw [Real.rpow_neg hs_pos.le, Real.rpow_neg ha.le]; ring
    have hFga_val : eLpNorm (𝓕 ga) p.conjExponent volume =
        ENNReal.ofReal ((Real.pi / a) ^ ((d : ℝ) / (2 * p.toReal)) *
          q ^ (-(d : ℝ) / (2 * q))) := by
      change eLpNorm (𝓕 fun x : E ↦ cexp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) p.conjExponent volume = _
      rw [eLpNorm_fourier_gaussian_eq_beckner ha hp1 hp2.le,
        eLpNorm_cexp_neg_real_mul_sq_norm ha (zero_lt_one.trans hp1_lt).ne' hp_top,
        ← ENNReal.ofReal_mul (pow_nonneg (becknerConst_pos p).le d)]
      exact congrArg ENNReal.ofReal (beckner_gaussian_exponent_identity ha hp1_lt hp_top d)
    change eLpNorm (𝓕 gab) p.conjExponent volume < eLpNorm (𝓕 ga) p.conjExponent volume
    rw [hFgab_val, hFga_val]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (mul_lt_of_lt_one_left (by positivity)
        (Real.rpow_lt_one (div_nonneg ha.le hs_pos.le) ((div_lt_one hs_pos).mpr hs_gt_a)
          (div_pos (mul_pos (sub_pos.mpr hq_gt_two) hd_pos) (by positivity))))

end GaussianSaturation

end MeasureTheory
