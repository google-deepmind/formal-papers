module

public import PaperLib.MeasureTheory.Integral.BilinearRiesz

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Asymmetric Hardy–Littlewood–Sobolev Inequality and Riesz Energy Positivity

Let `E` be a finite-dimensional real normed (or inner product) space of dimension
`N = Module.finrank ℝ E` equipped with its Borel `σ`-algebra and an additive Haar measure `ν`.
This module establishes two reusable measure-theoretic theorems for the Riesz kernel
`(x, y) ↦ ‖x - y‖ ^ (-μ)`:

1. **General asymmetric two-exponent Hardy–Littlewood–Sobolev inequality** for all `0 < μ < N`,
   `1 < a`, `1 < b` with `1 / a + 1 / b + μ / N = 2`, together with the endpoint `μ = 0`,
   `a = b = 1` bound and a sharpness counterexample on `(ℝ, volume)` showing that `μ < N`
   cannot be omitted even when `0 < μ`, `1 < a < b`, and `1 / a + 1 / b + μ / N = 2`.
2. **Positive semidefiniteness and strict positivity of Riesz energy** on real inner product
   spaces via an elementary Laplace–Gaussian mixture representation (requiring no Fourier
   transform): for `0 ≤ μ < N` and `f ∈ L^{2N / (2N - μ)}(E, ν)`, the self-energy
   `∬ f(x) f(y) ‖x - y‖ ^ (-μ) d(ν × ν)(x, y)` is finite and nonnegative, and for `0 < μ < N`
   it vanishes if and only if `f = 0` `ν`-almost everywhere.

## Main declarations

* `MeasureTheory.exists_asymmetric_riesz_const`, `MeasureTheory.integrable_prod_mul_of_mu_zero`,
  `MeasureTheory.abs_integral_riesz_zero_le`: general asymmetric two-exponent HLS inequality for
  `0 < μ < N`, `1 < a`, `1 < b`, `1 / a + 1 / b + μ / N = 2`, plus the `μ = 0`, `a = b = 1`
  endpoint.
* `MeasureTheory.asymmetric_riesz_hls_sharpness`: counterexample on `(ℝ, volume)` with `a = 3`,
  `b = 4`, `μ = 17 / 12 > 1` showing that `μ < finrank ℝ E` is sharp.
* `MeasureTheory.rieszSelfExponent`, `MeasureTheory.rieszSelfExponent_def`,
  `MeasureTheory.rieszSelfExponent_zero`, `MeasureTheory.one_le_rieszSelfExponent`,
  `MeasureTheory.one_lt_rieszSelfExponent`, `MeasureTheory.rieszSelfExponent_lt_two`,
  `MeasureTheory.rieszSelfExponent_toReal`, `MeasureTheory.two_mul_rieszSelfExponent`:
  self-pairing exponent `2 N / (2 N - μ)` and its API.
* `MeasureTheory.integrable_riesz_self`, `MeasureTheory.integral_riesz_self_nonneg`,
  `MeasureTheory.ae_eq_zero_of_integral_riesz_self_eq_zero`,
  `MeasureTheory.integral_riesz_self_eq_zero_iff`, `MeasureTheory.integral_riesz_self_pos_iff`:
  integrability, positive semidefiniteness (`0 ≤ μ < N`), and strict positivity (`0 < μ < N`).
* `MeasureTheory.memLp_sq_sub_sq_rieszSelfExponent`, `MeasureTheory.integrable_riesz_sq_sub_sq`,
  `MeasureTheory.integral_riesz_sq_sub_sq_nonneg`,
  `MeasureTheory.integral_riesz_sq_sub_sq_eq_zero_iff`: difference-of-squares corollary for
  `ψ, φ ∈ L^{4N / (2N - μ)}(E, ν)`.
* `MeasureTheory.integral_riesz_self_pos_witness_half`,
  `MeasureTheory.integral_riesz_self_zero_eq_zero_witness`: non-vacuity and `μ = 0` sharpness
  witnesses on `(ℝ, volume)`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set Module Topology
open scoped ENNReal NNReal

/-! ### 1. General asymmetric two-exponent Hardy–Littlewood–Sobolev inequality -/

section AsymmetricHLS

private lemma enorm_rpow_neg_mul_le {E : Type*} [NormedAddCommGroup E] (μ : ℝ) (x y : E) (a : ℝ) :
    ‖‖x - y‖ ^ (-μ) * a‖ₑ ≤ ‖x - y‖ₑ ^ (-μ) * ‖a‖ₑ := by
  rw [eNorm_mul]
  gcongr
  rw [← eNorm_norm (x - y)]
  rcases lt_or_ge (-μ) 0 with hγ | hγ
  · rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]; exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg hpos.le,
        ENNReal.ofReal_rpow_of_pos hpos]
  · exact (Real.eNorm_rpow_of_nonneg (norm_nonneg _) hγ).le

/-- **General asymmetric two-exponent Hardy–Littlewood–Sobolev inequality.**
On a finite-dimensional real normed space `E` of dimension `N = Module.finrank ℝ E` with Borel
additive Haar measure `ν`, for `0 < μ < N`, `1 < a`, `1 < b` satisfying
`1 / a + 1 / b + μ / N = 2`, there exists `C > 0` such that for all `f ∈ L^a(ν)` and `g ∈ L^b(ν)`,
`(x, y) ↦ f x * g y * ‖x - y‖ ^ (-μ)` is `(ν.prod ν)`-integrable and
`|∬ f(x) g(y) ‖x - y‖ ^ (-μ) d(ν × ν)| ≤ C * ‖f‖_{L^a} * ‖g‖_{L^b}`. -/
theorem exists_asymmetric_riesz_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [ν.IsAddHaarMeasure] {μ a b : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E)
    (ha : 1 < a) (hb : 1 < b) (hsum : 1 / a + 1 / b + μ / (finrank ℝ E : ℝ) = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : E → ℝ),
      MemLp f (ENNReal.ofReal a) ν → MemLp g (ENNReal.ofReal b) ν →
      Integrable (fun z : E × E ↦ f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) ∧
      |∫ z : E × E, f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)| ≤
        C * (eLpNorm f (ENNReal.ofReal a) ν).toReal * (eLpNorm g (ENNReal.ofReal b) ν).toReal := by
  set N : ℝ := (finrank ℝ E : ℝ); set α : ℝ := N - μ
  have hN : 0 < N := hμ₀.trans hμN
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  set p : ℝ≥0 := Real.toNNReal a; set r : ℝ≥0 := Real.toNNReal b
  set q : ℝ≥0 := Real.toNNReal (b / (b - 1))
  have hp_val : (p : ℝ) = a := Real.coe_toNNReal a ha0.le
  have hr_val : (r : ℝ) = b := Real.coe_toNNReal b hb0.le
  have hq_val : (q : ℝ) = b / (b - 1) := Real.coe_toNNReal _ (div_nonneg hb0.le hb1.le)
  have hp_gt : (1 : ℝ≥0) < p := by rw [← NNReal.coe_lt_coe, NNReal.coe_one, hp_val]; exact ha
  have hr_gt : (1 : ℝ≥0) < r := by rw [← NNReal.coe_lt_coe, NNReal.coe_one, hr_val]; exact hb
  have hr_conj : (r : ℝ).HolderConjugate (q : ℝ) := Real.holderConjugate_iff.mpr
    ⟨by exact_mod_cast hr_gt, by rw [hr_val, hq_val]; field_simp [hb0.ne', hb1.ne']; ring⟩
  have hqp : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / N := by
    rw [hq_val, hp_val, show (b / (b - 1))⁻¹ = 1 - b⁻¹ by field_simp [hb0.ne', hb1.ne'],
      show (α : ℝ) / N = 1 - μ / N by dsimp only [α]; field_simp [hN.ne']]
    rw [one_div, one_div] at hsum; linarith
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ) ν (sub_pos.mpr hμN) hp_gt hqp
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun f g hf hg ↦ ?_⟩
  rw [show ENNReal.ofReal a = (p : ℝ≥0∞) by rw [← ENNReal.ofReal_coe_nnreal, hp_val]] at hf ⊢
  rw [show ENNReal.ofReal b = (r : ℝ≥0∞) by rw [← ENNReal.ofReal_coe_nnreal, hr_val]] at hg ⊢
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hr_gt).ne'
  have hpot_meas := TauCeti.aemeasurable_rieszPotential (α := α) hf.aestronglyMeasurable.eNorm
  have hholder : ∫⁻ y, ‖g y‖ₑ * TauCeti.rieszPotential ν α f y ∂ν ≤
      eLpNorm g r ν * eLpNorm (TauCeti.rieszPotential ν α f) q ν := by
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hr_conj
      hg.aestronglyMeasurable.eNorm hpot_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.coe_ne_top hg.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr_conj.symm.pos.ne')
        ENNReal.coe_ne_top hpot_meas.aestronglyMeasurable]
    simpa only [Pi.mul_apply, eNorm_eq_self, ENNReal.coe_toReal] using hmul
  have htonelli : ∫⁻ z : E × E, ‖f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ)‖ₑ ∂(ν.prod ν) ≤
      (C₀ : ℝ≥0∞) * eLpNorm f p ν * eLpNorm g r ν := by
    have hpm : AEMeasurable
        (fun z : E × E ↦ ‖g z.2‖ₑ * (‖z.2 - z.1‖ₑ ^ (-μ) * ‖f z.1‖ₑ)) (ν.prod ν) :=
      hg.aestronglyMeasurable.eNorm.comp_snd.mul
        ((by fun_prop : Measurable fun z : E × E ↦ ‖z.2 - z.1‖ₑ ^ (-μ)).aemeasurable.mul
          hf.aestronglyMeasurable.eNorm.comp_fst)
    calc _ ≤ ∫⁻ z : E × E, ‖g z.2‖ₑ * (‖z.2 - z.1‖ₑ ^ (-μ) * ‖f z.1‖ₑ) ∂(ν.prod ν) :=
          lintegral_mono fun z ↦ by
            rw [show f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ) =
                g z.2 * (‖z.2 - z.1‖ ^ (-μ) * f z.1) by rw [norm_sub_rev]; ring, eNorm_mul]
            exact mul_le_mul_right (enorm_rpow_neg_mul_le μ z.2 z.1 (f z.1)) _
      _ = ∫⁻ y, ∫⁻ x, ‖g y‖ₑ * (‖y - x‖ₑ ^ (-μ) * ‖f x‖ₑ) ∂ν ∂ν := lintegral_prod_symm _ hpm
      _ = ∫⁻ y, ‖g y‖ₑ * TauCeti.rieszPotential ν α f y ∂ν := lintegral_congr fun y ↦ by
            rw [lintegral_const_mul' _ _ eNorm_ne_top, TauCeti.rieszPotential_def,
              show α - (finrank ℝ E : ℝ) = -μ by dsimp only [α, N]; ring]
      _ ≤ eLpNorm g r ν * ((C₀ : ℝ≥0∞) * eLpNorm f p ν) :=
            hholder.trans (mul_le_mul_right (hC₀ f) _)
      _ = (C₀ : ℝ≥0∞) * eLpNorm f p ν * eLpNorm g r ν := by ring
  have hfin : (C₀ : ℝ≥0∞) * eLpNorm f p ν * eLpNorm g r ν < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top
  have hmeas : AEStronglyMeasurable
      (fun z : E × E ↦ f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) :=
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd).mul
      (measurable_rieszProductWeight μ).aestronglyMeasurable
  refine ⟨⟨hmeas, by rw [hasFiniteIntegral_iff_eNorm]; exact htonelli.trans_lt hfin⟩, ?_⟩
  have hle_abs : |∫ z : E × E, f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)| ≤
      (∫⁻ z : E × E, ‖f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ)‖ₑ ∂(ν.prod ν)).toReal :=
    calc _ ≤ ∫ z : E × E, ‖f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ)‖ ∂(ν.prod ν) := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ = _ := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hmeas.norm]
          congr 1; exact lintegral_congr fun z ↦ ofReal_norm _
  have hle_C0 : (∫⁻ z : E × E, ‖f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-μ)‖ₑ ∂(ν.prod ν)).toReal ≤
      (C₀ : ℝ) * (eLpNorm f p ν).toReal * (eLpNorm g r ν).toReal :=
    (ENNReal.toReal_mono hfin.ne htonelli).trans_eq (by simp [ENNReal.toReal_mul])
  nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm f p ν))
    (ENNReal.toReal_nonneg (a := eLpNorm g r ν))]

/-- Endpoint `μ = 0`, `a = b = 1` integrability for the Riesz product integrand: if `f, g ∈ L¹(ν)`,
then `(x, y) ↦ f x * g y * ‖x - y‖ ^ (-(0 : ℝ))` is `(ν.prod ν)`-integrable. -/
theorem integrable_prod_mul_of_mu_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ν : Measure E} {f g : E → ℝ} (hf : MemLp f 1 ν) (hg : MemLp g 1 ν) :
    Integrable (fun z : E × E ↦ f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-(0 : ℝ))) (ν.prod ν) := by
  simpa only [neg_zero, Real.rpow_zero, mul_one] using
    (memLp_one_iff_integrable.mp hf).mul_prod (memLp_one_iff_integrable.mp hg)

/-- Endpoint `μ = 0`, `a = b = 1` unit-constant bound:
`|∬ f(x) g(y) ‖x - y‖ ^ (-0) d(ν × ν)| ≤ ‖f‖_{L¹} * ‖g‖_{L¹}`. -/
theorem abs_integral_riesz_zero_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ν : Measure E} [SFinite ν] {f g : E → ℝ} (hf : MemLp f 1 ν) (hg : MemLp g 1 ν) :
    |∫ z : E × E, f z.1 * g z.2 * ‖z.1 - z.2‖ ^ (-(0 : ℝ)) ∂(ν.prod ν)| ≤
      (eLpNorm f 1 ν).toReal * (eLpNorm g 1 ν).toReal := by
  have habs_le : ∀ {h : E → ℝ}, MemLp h 1 ν → |∫ x, h x ∂ν| ≤ (eLpNorm h 1 ν).toReal := fun hh ↦
    calc |∫ x, _ ∂ν| ≤ ∫ x, ‖_‖ ∂ν := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ = (∫⁻ x, ‖_‖ₑ ∂ν).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            hh.aestronglyMeasurable.norm]
          congr 1; exact lintegral_congr fun x ↦ ofReal_norm _
      _ = _ := by rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
  simp only [neg_zero, Real.rpow_zero, mul_one]; rw [integral_prod_mul f g, abs_mul]
  exact mul_le_mul (habs_le hf) (habs_le hg) (abs_nonneg _) ENNReal.toReal_nonneg

/-- **Sharpness of `μ < finrank ℝ E` in the asymmetric HLS inequality.**
On `(ℝ, volume)` (`N = 1`), the exponents `a = 3`, `b = 4`, `μ = 17 / 12` satisfy
`0 < μ`, `1 < a < b`, and `1 / a + 1 / b + μ / N = 2`, yet `μ > N` and for
`f = g = 1_{(0, 1)}`, `f ∈ L^3(volume)` and `f ∈ L^4(volume)` while
`(x, y) ↦ f x * f y * ‖x - y‖ ^ (-17 / 12)` fails to be `(volume.prod volume)`-integrable. -/
theorem asymmetric_riesz_hls_sharpness :
    let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator 1
    MemLp f 3 volume ∧ MemLp f 4 volume ∧
      ¬ Integrable (fun z : ℝ × ℝ ↦ f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-(17 / 12 : ℝ)))
        (volume.prod volume) := by
  intro f
  refine ⟨memLp_indicator_const 3 measurableSet_Ioo.nullMeasurableSet 1
      (Or.inr measure_Ioo_lt_top.ne),
    memLp_indicator_const 4 measurableSet_Ioo.nullMeasurableSet 1
      (Or.inr measure_Ioo_lt_top.ne), fun hint ↦ ?_⟩
  have hpos : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  have ⟨x, hxIoo, hxint⟩ : ∃ x ∈ Ioo (0 : ℝ) 1,
      Integrable (fun y : ℝ ↦ f x * f y * ‖x - y‖ ^ (-(17 / 12 : ℝ))) volume := by
    by_contra hall; push Not at hall
    exact hpos (measure_mono_null (t := {x : ℝ | ¬ Integrable
      (fun y : ℝ ↦ f x * f y * ‖x - y‖ ^ (-(17 / 12 : ℝ))) volume}) hall
      (ae_iff.mp hint.prod_right_ae))
  have hIntOn : IntegrableOn (fun y : ℝ ↦ (y - x) ^ (-(17 / 12 : ℝ))) (Ioo x 1) volume := by
    refine IntegrableOn.congr_fun hxint.integrableOn (fun y hy ↦ ?_) measurableSet_Ioo
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hxIoo.1.trans hy.1, hy.2⟩
    dsimp only [f]
    rw [indicator_of_mem hxIoo, indicator_of_mem hyIoo, Pi.one_apply, Pi.one_apply,
      one_mul, one_mul, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
  have hshift : IntegrableOn (fun u : ℝ ↦ u ^ (-(17 / 12 : ℝ))) (Ioo (0 : ℝ) (1 - x)) volume := by
    have h := ((measurePreserving_add_right (volume : Measure ℝ) x).integrableOn_comp_preimage
      (measurableEmbedding_addRight x) (f := fun y : ℝ ↦ (y - x) ^ (-(17 / 12 : ℝ)))
      (s := Ioo x 1)).mpr hIntOn
    rw [show (fun u : ℝ ↦ u + x) ⁻¹' Ioo x 1 = Ioo (0 : ℝ) (1 - x) by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩] at h
    exact IntegrableOn.congr_fun h (fun u _ ↦ by simp) measurableSet_Ioo
  have hneg := (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hxIoo.2)).mp hshift
  norm_num at hneg

end AsymmetricHLS

/-! ### 2. Self-pairing exponent `rieszSelfExponent` and integrability -/

section SelfExponent

/-- The Lebesgue exponent `2 N / (2 N - μ)` in `ℝ≥0∞` for the Riesz self-energy
`∬ f(x) f(y) ‖x - y‖ ^ (-μ) d(ν × ν)(x, y)`, where `N = Module.finrank ℝ E`. -/
def rieszSelfExponent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / (2 * (finrank ℝ E : ℝ) - μ))

/-- Unfolded formula for `rieszSelfExponent`. -/
theorem rieszSelfExponent_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) :
    rieszSelfExponent E μ =
      ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / (2 * (finrank ℝ E : ℝ) - μ)) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At `μ = 0`, the self-interaction Riesz exponent equals `1`. -/
@[simp, grind =]
theorem rieszSelfExponent_zero [FiniteDimensional ℝ E] [Nontrivial E] :
    rieszSelfExponent E 0 = 1 := by
  have hN : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  rw [rieszSelfExponent_def, sub_zero, div_self (by positivity : (2 : ℝ) * finrank ℝ E ≠ 0)]
  norm_num

/-- For `0 ≤ μ < finrank ℝ E`, `1 ≤ rieszSelfExponent E μ`. -/
theorem one_le_rieszSelfExponent {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    (1 : ℝ≥0∞) ≤ rieszSelfExponent E μ := by
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith [hμ₀.trans_lt hμN]
  rw [rieszSelfExponent_def, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hden).mpr (by linarith))

/-- For `0 < μ < finrank ℝ E`, `1 < rieszSelfExponent E μ`. -/
theorem one_lt_rieszSelfExponent {μ : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) :
    (1 : ℝ≥0∞) < rieszSelfExponent E μ := by
  have hN : (0 : ℝ) < finrank ℝ E := hμ₀.trans hμN
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith
  rw [rieszSelfExponent_def, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) hden)).mpr
    ((lt_div_iff₀ hden).mpr (by linarith))

/-- For `0 ≤ μ < finrank ℝ E`, `rieszSelfExponent E μ < 2`. -/
theorem rieszSelfExponent_lt_two {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    rieszSelfExponent E μ < 2 := by
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith [hμ₀.trans_lt hμN]
  rw [rieszSelfExponent_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ((div_lt_iff₀ hden).mpr (by linarith))

/-- For `0 ≤ μ < finrank ℝ E`, `rieszSelfExponent E μ` is nonzero. -/
theorem rieszSelfExponent_ne_zero {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    rieszSelfExponent E μ ≠ 0 :=
  (zero_lt_one.trans_le (one_le_rieszSelfExponent hμ₀ hμN)).ne'

/-- `rieszSelfExponent E μ` is always finite (not equal to `∞`). -/
theorem rieszSelfExponent_ne_top {μ : ℝ} : rieszSelfExponent E μ ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- For `0 ≤ μ < finrank ℝ E`, `(rieszSelfExponent E μ).toReal = 2 N / (2 N - μ)`. -/
theorem rieszSelfExponent_toReal {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) :
    (rieszSelfExponent E μ).toReal = 2 * (finrank ℝ E : ℝ) / (2 * (finrank ℝ E : ℝ) - μ) := by
  have hN : (0 : ℝ) < finrank ℝ E := hμ₀.trans_lt hμN
  have hden : 0 < 2 * (finrank ℝ E : ℝ) - μ := by linarith
  rw [rieszSelfExponent_def, ENNReal.toReal_ofReal (div_nonneg (by positivity) hden.le)]

/-- Doubling `rieszSelfExponent E μ` recovers `bilinearRieszExp E μ`. -/
theorem two_mul_rieszSelfExponent (μ : ℝ) :
    2 * rieszSelfExponent E μ = bilinearRieszExp E μ := by
  rw [rieszSelfExponent_def, bilinearRieszExp_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- For `0 ≤ μ < finrank ℝ E` and `f ∈ L^{2N / (2N - μ)}(E, ν)`, the Riesz self-energy integrand
`(x, y) ↦ f x * f y * ‖x - y‖ ^ (-μ)` is `(ν.prod ν)`-integrable. -/
theorem integrable_riesz_self [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    {f : E → ℝ} (hf : MemLp f (rieszSelfExponent E μ) ν) :
    Integrable (fun z : E × E ↦ f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-μ)) (ν.prod ν) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hμ₀.trans_lt hμN)
  rcases hμ₀.eq_or_lt with rfl | hμpos
  · rw [rieszSelfExponent_zero] at hf; exact integrable_prod_mul_of_mu_zero hf hf
  · set N : ℝ := (finrank ℝ E : ℝ)
    have hN : 0 < N := hμpos.trans hμN
    have hden : 0 < 2 * N - μ := by linarith
    set a : ℝ := 2 * N / (2 * N - μ)
    have ha : 1 < a := (one_lt_div hden).mpr (by linarith)
    have hsum : 1 / a + 1 / a + μ / N = 2 := by
      dsimp only [a]; field_simp [hN.ne', hden.ne']; ring
    obtain ⟨_, _, hC⟩ := exists_asymmetric_riesz_const ν hμpos hμN ha ha hsum
    exact (hC f f (by rwa [← rieszSelfExponent_def]) (by rwa [← rieszSelfExponent_def])).1

end SelfExponent

/-! ### 3. Positive semidefiniteness and strict positivity of Riesz energy -/

section RieszPositivity

private lemma exp_neg_two_mul_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] {r R₁ : ℝ}
    (hr : 1 ≤ r) {x z : E} (hzR : ‖z‖ ≤ R₁) :
    Real.exp (-2 * r * ‖x - z‖ ^ 2) ≤
      Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-r * ‖x - z‖ ^ 2) := by
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * R₁ ^ 2 := by
    have htr : ‖x‖ ≤ ‖x - z‖ + R₁ := (norm_le_insert' x z).trans (by linarith)
    nlinarith [norm_nonneg x, norm_nonneg (x - z), sq_nonneg (‖x - z‖ - R₁)]
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x - z‖])

private lemma parallelogram_exp_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (x y z : E) :
    Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2) =
      Real.exp (-t * ‖x - y‖ ^ 2) * Real.exp (-(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  have hpar := parallelogram_law_with_norm ℝ (x - z) (y - z)
  have hsub : (x - z) - (y - z) = x - y := by abel
  have hadd : (x - z) + (y - z) = (-2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by
    rw [smul_sub, smul_smul, show (-2 : ℝ) * (1 / 2) = -1 by norm_num, neg_one_smul,
      neg_smul, two_smul]; abel
  rw [hsub, hadd, norm_smul, Real.norm_of_nonpos (by norm_num), mul_pow,
    show (- -2 : ℝ) ^ 2 = 4 by norm_num] at hpar
  calc -2 * t * ‖x - z‖ ^ 2 + -2 * t * ‖y - z‖ ^ 2
      = -t * (2 * (‖x - z‖ ^ 2 + ‖y - z‖ ^ 2)) := by ring
    _ = -t * (4 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2) := by rw [← hpar]
    _ = -t * ‖x - y‖ ^ 2 + -(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by ring

private lemma integrableOn_gamma_exp_neg_mul_sq {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (μ / 2 - 1) * Real.exp (-t * r ^ 2)) (Ioi 0) volume := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r ^ 2 * t)) * (r ^ 2 * t) ^ (μ / 2 - 1))
      (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ Real.exp (-s) * s ^ (μ / 2 - 1)) 0
      (sq_pos_of_pos hr)).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent (half_pos hμ))
  refine IntegrableOn.congr_fun (hcomp.const_mul ((r ^ 2) ^ (-(μ / 2 - 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow (sq_nonneg r) (le_of_lt ht)]
  calc _ = ((r ^ 2) ^ (-(μ / 2 - 1)) * (r ^ 2) ^ (μ / 2 - 1)) *
          (t ^ (μ / 2 - 1) * Real.exp (-t * r ^ 2)) := by
        rw [show -(r ^ 2 * t) = -t * r ^ 2 by ring]; ring
    _ = _ := by rw [← Real.rpow_add (sq_pos_of_pos hr), neg_add_cancel, Real.rpow_zero, one_mul]

private lemma integral_gamma_exp_neg_mul_sq {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (μ / 2 - 1) * Real.exp (-t * r ^ 2) =
      Real.Gamma (μ / 2) * r ^ (-μ) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := μ / 2 - 1) (b := r ^ 2)
    one_pos (by linarith) (sq_pos_of_pos hr)
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (μ / 2 - 1) * Real.exp (-t * r ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ (μ / 2 - 1) * Real.exp (-(r ^ 2) * t ^ (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]; ring_nf
  rw [hcongr, h, show (μ / 2 - 1 + 1) / 1 = μ / 2 by ring,
    show -(μ / 2 - 1 + 1) / 1 = -(μ / 2) by ring, div_one, mul_one,
    ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
    show ((2 : ℕ) : ℝ) * -(μ / 2) = -μ by push_cast; ring, mul_comm]

private lemma lintegral_gamma_exp_neg_mul_sq {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (μ / 2 - 1) * Real.exp (-t * r ^ 2)) =
      ENNReal.ofReal (Real.Gamma (μ / 2) * r ^ (-μ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_gamma_exp_neg_mul_sq hμ hr)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le),
    integral_gamma_exp_neg_mul_sq hμ hr]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_exp_neg_mul_norm_sq (ν : Measure E) [ν.IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c) : Integrable (fun x : E ↦ Real.exp (-c * ‖x‖ ^ 2)) ν := by
  refine ((TauCeti.integrable_exp_neg_mul_norm ν (by positivity : 0 < 2 * c)).const_mul
    (Real.exp c)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - 1)])

private lemma integral_exp_neg_norm_sq_pos (ν : Measure E) [ν.IsAddHaarMeasure] :
    0 < ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν := by
  have hint : Integrable (fun w : E ↦ Real.exp (-‖w‖ ^ 2)) ν := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_norm_sq ν one_pos
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun h0 ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
    hint).mp h0.symm
  exact (Real.exp_pos _).ne' (congrFun (Measure.eq_of_ae_eq hae (by fun_prop) continuous_const) 0)

private lemma integral_exp_neg_mul_norm_sub_sq (ν : Measure E) [ν.IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c) (m : E) :
    ∫ z : E, Real.exp (-c * ‖z - m‖ ^ 2) ∂ν =
      c ^ (-(finrank ℝ E : ℝ) / 2) * ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν := by
  rw [integral_sub_right_eq_self (fun w : E ↦ Real.exp (-c * ‖w‖ ^ 2)) m]
  have hsmul : ∫ w : E, Real.exp (-‖(√c) • w‖ ^ 2) ∂ν =
      ((√c) ^ finrank ℝ E)⁻¹ * ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν := by
    simpa [smul_eq_mul] using Measure.integral_comp_smul_of_nonneg (μ := ν)
      (fun w : E ↦ Real.exp (-‖w‖ ^ 2)) (√c) (hR := Real.sqrt_nonneg c)
  rw [show (fun w : E ↦ Real.exp (-c * ‖w‖ ^ 2)) = fun w ↦ Real.exp (-‖(√c) • w‖ ^ 2) by
    ext w
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc.le, neg_mul],
    hsmul]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le]
  congr 1; ring

private lemma integral_gaussian_product_scaled (ν : Measure E) [ν.IsAddHaarMeasure]
    {t : ℝ} (ht : 0 < t) (x y : E) :
    (4 * t) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ z : E, Real.exp (-2 * t * ‖x - z‖ ^ 2) * Real.exp (-2 * t * ‖y - z‖ ^ 2) ∂ν =
      (∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν) * Real.exp (-t * ‖x - y‖ ^ 2) := by
  simp_rw [parallelogram_exp_product]
  rw [integral_const_mul, integral_exp_neg_mul_norm_sub_sq ν (by positivity : 0 < 4 * t)]
  calc _ = ((4 * t) ^ ((finrank ℝ E : ℝ) / 2) * (4 * t) ^ (-(finrank ℝ E : ℝ) / 2)) *
          ((∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν) * Real.exp (-t * ‖x - y‖ ^ 2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by positivity : 0 < 4 * t),
        show (finrank ℝ E : ℝ) / 2 + -(finrank ℝ E : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

private lemma integrable_mul_exp_neg_mul_norm_sub_sq {ν : Measure E} [ν.IsAddHaarMeasure]
    {μ : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) {t : ℝ} (ht : 0 < t) (z : E) :
    Integrable (fun x : E ↦ f x * Real.exp (-2 * t * ‖x - z‖ ^ 2)) ν := by
  set p : ℝ≥0∞ := rieszSelfExponent E μ
  have hp0 : p ≠ 0 := rieszSelfExponent_ne_zero hμ₀.le hμN
  have hpt : p ≠ ∞ := rieszSelfExponent_ne_top
  have hp_gt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr (one_lt_rieszSelfExponent hμ₀ hμN)
  set q : ℝ := p.toReal / (p.toReal - 1)
  have hq_pos : 0 < q := div_pos (zero_lt_one.trans hp_gt) (sub_pos.mpr hp_gt)
  have hconj : p.toReal.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp_gt, by
    dsimp only [q]; field_simp [(zero_lt_one.trans hp_gt).ne', (sub_pos.mpr hp_gt).ne']; ring⟩
  refine ⟨hf.aestronglyMeasurable.mul (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∫⁻ x : E, ‖f x * Real.exp (-2 * t * ‖x - z‖ ^ 2)‖ₑ ∂ν ≤
      (∫⁻ x : E, ‖f x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) *
        (∫⁻ x : E, ‖Real.exp (-2 * t * ‖x - z‖ ^ 2)‖ₑ ^ q ∂ν) ^ (1 / q) := by
    simpa only [Pi.mul_apply, eNorm_mul] using ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
      hf.aestronglyMeasurable.eNorm (by fun_prop)
  have hf_fin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hpt hf.eLpNorm_lt_top
  have hg_fin : ∫⁻ x : E, ‖Real.exp (-2 * t * ‖x - z‖ ^ 2)‖ₑ ^ q ∂ν < ∞ := by
    rw [show (∫⁻ x : E, ‖Real.exp (-2 * t * ‖x - z‖ ^ 2)‖ₑ ^ q ∂ν) =
        ∫⁻ x : E, ‖Real.exp (-(2 * t * q) * ‖x - z‖ ^ 2)‖ₑ ∂ν from lintegral_congr fun x ↦ by
      rw [Real.eNorm_of_nonneg (Real.exp_pos _).le, Real.eNorm_of_nonneg (Real.exp_pos _).le,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring,
      ← hasFiniteIntegral_iff_eNorm]
    exact ((integrable_exp_neg_mul_norm_sq ν (by positivity : 0 < 2 * t * q)).comp_sub_right z).2
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_fin.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_fin.ne))

private lemma integrable_abs_mul_exp_neg_mul_norm_sq {ν : Measure E} [ν.IsAddHaarMeasure]
    {μ : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E ↦ |f x| * Real.exp (-c * ‖x‖ ^ 2)) ν := by
  refine (integrable_mul_exp_neg_mul_norm_sub_sq hμ₀ hμN hf (half_pos hc) (0 : E)).norm.congr
    (.of_forall fun x ↦ ?_)
  dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, sub_zero]
  congr 2; ring

private lemma continuous_gaussian_conv {ν : Measure E} [ν.IsAddHaarMeasure]
    {μ : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) {t : ℝ} (ht : 0 < t) :
    Continuous fun z : E ↦ ∫ x : E, f x * Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂ν := by
  rw [continuous_iff_continuousAt]; intro z₀; set R : ℝ := ‖z₀‖ + 1
  refine continuousAt_of_dominated (F := fun z x ↦ f x * Real.exp (-2 * t * ‖x - z‖ ^ 2))
    (bound := fun x ↦ |f x| * (Real.exp (2 * t * R ^ 2) * Real.exp (-t * ‖x‖ ^ 2)))
    (.of_forall fun z ↦ hf.aestronglyMeasurable.mul (by fun_prop)) ?_
    (((integrable_abs_mul_exp_neg_mul_norm_sq hμ₀ hμN hf ht).const_mul _).congr
      (.of_forall fun x ↦ by ring))
    (.of_forall fun x ↦ by fun_prop)
  filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
  refine .of_forall fun x ↦ ?_
  have hzR : ‖z‖ ≤ R := by
    have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hz
    linarith [show ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ by simpa using norm_add_le (z - z₀) z₀]
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * R ^ 2 := by
    have h1 : ‖x‖ ≤ ‖x - z‖ + R := (norm_le_insert' x z).trans (by linarith)
    nlinarith [norm_nonneg x, norm_nonneg (x - z), sq_nonneg (‖x - z‖ - R)]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)

private lemma riesz_self_laplace_gaussian_identity {ν : Measure E} [ν.IsAddHaarMeasure]
    {μ : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) :
    let τ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν
    let G : ℝ × E → ℝ := fun p ↦
      p.1 ^ (μ / 2 - 1) * (4 * p.1) ^ ((finrank ℝ E : ℝ) / 2) *
        (∫ x : E, f x * Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2) ∂ν) ^ 2
    Integrable G (τ.prod ν) ∧
      Real.Gamma (μ / 2) * I₁ *
        (∫ z : E × E, f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν)) =
        ∫ p : ℝ × E, G p ∂(τ.prod ν) := by
  intro τ I₁ G
  have : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hμ₀.trans hμN)
  have hI₁ : 0 < I₁ := integral_exp_neg_norm_sq_pos ν
  set N : ℝ := (finrank ℝ E : ℝ); set σ : Measure (ℝ × E) := τ.prod ν
  set Φ : (ℝ × E) × (E × E) → ℝ := fun w ↦
    w.1.1 ^ (μ / 2 - 1) * (4 * w.1.1) ^ (N / 2) *
      (f w.2.1 * Real.exp (-2 * w.1.1 * ‖w.2.1 - w.1.2‖ ^ 2)) *
      (f w.2.2 * Real.exp (-2 * w.1.1 * ‖w.2.2 - w.1.2‖ ^ 2))
  have hΦ_meas : AEStronglyMeasurable Φ (σ.prod (ν.prod ν)) :=
    (((by fun_prop : Measurable fun w : (ℝ × E) × (E × E) ↦
        w.1.1 ^ (μ / 2 - 1) * (4 * w.1.1) ^ (N / 2)).aestronglyMeasurable.mul
      ((hf.aestronglyMeasurable.comp_fst.comp_snd).mul
        (by fun_prop : Measurable fun w : (ℝ × E) × (E × E) ↦
          Real.exp (-2 * w.1.1 * ‖w.2.1 - w.1.2‖ ^ 2)).aestronglyMeasurable)).mul
      ((hf.aestronglyMeasurable.comp_snd.comp_snd).mul
        (by fun_prop : Measurable fun w : (ℝ × E) × (E × E) ↦
          Real.exp (-2 * w.1.1 * ‖w.2.2 - w.1.2‖ ^ 2)).aestronglyMeasurable))
  have hΦ_int : Integrable Φ (σ.prod (ν.prod ν)) := by
    refine ⟨hΦ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hΦ_meas.eNorm]
    have hinner : ∀ᵐ q : E × E ∂(ν.prod ν), ∫⁻ p : ℝ × E, ‖Φ (p, q)‖ₑ ∂σ =
        ENNReal.ofReal (Real.Gamma (μ / 2) * I₁) * ‖f q.1 * f q.2 * ‖q.1 - q.2‖ ^ (-μ)‖ₑ := by
      filter_upwards [ae_fst_ne_snd_prod ν] with q hq
      have hdist : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
      rw [lintegral_prod _
        (by dsimp only [Φ]; fun_prop : Measurable fun p ↦ Φ (p, q)).eNorm.aemeasurable]
      have hz_int : ∀ᵐ t ∂τ, ∫⁻ z : E, ‖Φ ((t, z), q)‖ₑ ∂ν =
          ENNReal.ofReal (I₁ * |f q.1 * f q.2|) *
            ENNReal.ofReal (t ^ (μ / 2 - 1) * Real.exp (-t * ‖q.1 - q.2‖ ^ 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := ht
        have hfact : ∀ z : E, ‖Φ ((t, z), q)‖ₑ =
            ENNReal.ofReal (t ^ (μ / 2 - 1) * |f q.1 * f q.2|) *
              ENNReal.ofReal ((4 * t) ^ (N / 2) *
                (Real.exp (-2 * t * ‖q.1 - z‖ ^ 2) * Real.exp (-2 * t * ‖q.2 - z‖ ^ 2))) :=
          fun z ↦ by
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]; congr 1
            rw [show Φ ((t, z), q) = (t ^ (μ / 2 - 1) * (4 * t) ^ (N / 2)) * (f q.1 * f q.2) *
                  (Real.exp (-2 * t * ‖q.1 - z‖ ^ 2) * Real.exp (-2 * t * ‖q.2 - z‖ ^ 2)) by ring,
              Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _)
                (Real.rpow_nonneg (by positivity) _)),
              abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
            ring
        simp_rw [hfact]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hint_z : Integrable (fun z : E ↦ (4 * t) ^ (N / 2) *
            (Real.exp (-2 * t * ‖q.1 - z‖ ^ 2) * Real.exp (-2 * t * ‖q.2 - z‖ ^ 2))) ν := by
          simp_rw [parallelogram_exp_product]
          have h := (integrable_exp_neg_mul_norm_sq ν (by positivity : 0 < 4 * t)).comp_sub_right
            ((1 / 2 : ℝ) • (q.1 + q.2))
          exact ((h.const_mul (Real.exp (-t * ‖q.1 - q.2‖ ^ 2))).const_mul
            ((4 * t) ^ (N / 2))).congr (.of_forall fun z ↦ by simp [neg_mul])
        rw [← ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall fun z ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)),
          integral_const_mul, integral_gaussian_product_scaled ν htpos q.1 q.2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [lintegral_congr_ae hz_int, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gamma_exp_neg_mul_sq hμ₀ hdist, ← ENNReal.ofReal_mul (by positivity),
        ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_mul]; ring
    rw [lintegral_congr_ae hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hasFiniteIntegral_iff_eNorm.mp (integrable_riesz_self hμ₀.le hμN hf).2)
  have hG_eq : ∀ p : ℝ × E, ∫ q : E × E, Φ (p, q) ∂(ν.prod ν) = G p := fun p ↦ by
    have hfun : (fun q : E × E ↦ Φ (p, q)) = fun q : E × E ↦
        (p.1 ^ (μ / 2 - 1) * (4 * p.1) ^ (N / 2)) *
          ((f q.1 * Real.exp (-2 * p.1 * ‖q.1 - p.2‖ ^ 2)) *
            (f q.2 * Real.exp (-2 * p.1 * ‖q.2 - p.2‖ ^ 2))) := by ext q; dsimp only [Φ]; ring
    rw [hfun, integral_const_mul,
      integral_prod_mul (fun x ↦ f x * Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2))
        (fun y ↦ f y * Real.exp (-2 * p.1 * ‖y - p.2‖ ^ 2)), ← sq]
  refine ⟨hΦ_int.integral_prod_left.congr (.of_forall hG_eq), ?_⟩
  rw [← (integral_prod _ hΦ_int).trans (integral_congr_ae (.of_forall hG_eq)),
    integral_prod_symm _ hΦ_int, ← integral_const_mul]
  refine (integral_congr_ae ?_).symm
  filter_upwards [ae_fst_ne_snd_prod ν, hΦ_int.prod_left_ae] with q hq hqint
  rw [integral_prod _ hqint]
  have ht_eq : ∀ᵐ t ∂τ, ∫ z : E, Φ ((t, z), q) ∂ν =
      (I₁ * (f q.1 * f q.2)) * (t ^ (μ / 2 - 1) * Real.exp (-t * ‖q.1 - q.2‖ ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hfun : (fun z : E ↦ Φ ((t, z), q)) = fun z : E ↦
        (t ^ (μ / 2 - 1) * (f q.1 * f q.2)) * ((4 * t) ^ (N / 2) *
          (Real.exp (-2 * t * ‖q.1 - z‖ ^ 2) * Real.exp (-2 * t * ‖q.2 - z‖ ^ 2))) := by
      ext z; dsimp only [Φ]; ring
    rw [hfun, integral_const_mul, integral_const_mul,
      integral_gaussian_product_scaled ν ht q.1 q.2]; ring
  rw [integral_congr_ae ht_eq, integral_const_mul,
    integral_gamma_exp_neg_mul_sq hμ₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hq))]; ring

private lemma gaussian_smooth_tendsto (ν : Measure E) [ν.IsAddHaarMeasure]
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (ht_top : Tendsto t atTop atTop) (x : E) :
    let I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν
    Tendsto (fun n ↦ (2 * t n) ^ ((finrank ℝ E : ℝ) / 2) * I₁⁻¹ *
        ∫ z : E, φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2) ∂ν)
      atTop (𝓝 (φ x)) := by
  intro I₁
  have hI₁_pos : 0 < I₁ := integral_exp_neg_norm_sq_pos ν
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  have hrew : ∀ n, (2 * t n) ^ ((finrank ℝ E : ℝ) / 2) * I₁⁻¹ *
      ∫ z : E, φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2) ∂ν =
      I₁⁻¹ * ∫ w : E, φ (x + (√(2 * t n))⁻¹ • w) * Real.exp (-‖w‖ ^ 2) ∂ν := fun n ↦ by
    have hc : 0 < 2 * t n := mul_pos zero_lt_two (ht_pos n)
    have hs : 0 < √(2 * t n) := Real.sqrt_pos.mpr hc
    have hshift : ∫ z : E, φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2) ∂ν =
        ∫ u : E, φ (x + u) * Real.exp (-2 * t n * ‖u‖ ^ 2) ∂ν := by
      rw [← integral_add_left_eq_self (fun z : E ↦ φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2)) x]
      exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [sub_add_cancel_left, norm_neg])
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := ν)
      (fun w : E ↦ φ (x + (√(2 * t n))⁻¹ • w) * Real.exp (-‖w‖ ^ 2)) (√(2 * t n)) (hR := hs.le)
    rw [show (fun u : E ↦ φ (x + (√(2 * t n))⁻¹ • (√(2 * t n) • u)) *
          Real.exp (-‖√(2 * t n) • u‖ ^ 2)) =
        fun u : E ↦ φ (x + u) * Real.exp (-2 * t n * ‖u‖ ^ 2) by
      ext u; rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, norm_smul,
        Real.norm_of_nonneg hs.le, mul_pow, Real.sq_sqrt hc.le]; congr 2; ring] at hsmul
    rw [hshift, hsmul, smul_eq_mul]
    have hpow : (2 * t n) ^ ((finrank ℝ E : ℝ) / 2) * ((√(2 * t n)) ^ finrank ℝ E)⁻¹ = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
        ← Real.rpow_neg hc.le, ← Real.rpow_add hc,
        show (finrank ℝ E : ℝ) / 2 + -(1 / 2 * (finrank ℝ E : ℝ)) = 0 by ring, Real.rpow_zero]
    calc _ = I₁⁻¹ * ((2 * t n) ^ ((finrank ℝ E : ℝ) / 2) * ((√(2 * t n)) ^ finrank ℝ E)⁻¹) *
            ∫ w : E, φ (x + (√(2 * t n))⁻¹ • w) * Real.exp (-‖w‖ ^ 2) ∂ν := by ring
      _ = _ := by rw [hpow, mul_one]
  simp_rw [hrew]
  have hlim : Tendsto (fun n ↦ ∫ w : E, φ (x + (√(2 * t n))⁻¹ • w) * Real.exp (-‖w‖ ^ 2) ∂ν)
      atTop (𝓝 (∫ w : E, φ x * Real.exp (-‖w‖ ^ 2) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun w ↦ M * Real.exp (-‖w‖ ^ 2))
      (fun n ↦ (hφ_cont.comp (by fun_prop)).aestronglyMeasurable.mul (by fun_prop))
      (by simpa only [neg_one_mul] using (integrable_exp_neg_mul_norm_sq ν one_pos).const_mul M)
      (fun n ↦ .of_forall fun w ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le)
      (.of_forall fun w ↦ ?_)
    have hinv0 : Tendsto (fun n ↦ (√(2 * t n))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (ht_top.const_mul_atTop zero_lt_two))
    exact (hφ_cont.continuousAt.tendsto.comp (by
      simpa only [zero_smul, add_zero] using
        tendsto_const_nhds.add (hinv0.smul (tendsto_const_nhds (x := w))))).mul tendsto_const_nhds
  rw [show φ x = I₁⁻¹ * ∫ w : E, φ x * Real.exp (-‖w‖ ^ 2) ∂ν by
    rw [integral_const_mul, ← mul_assoc, mul_comm I₁⁻¹, mul_assoc,
      inv_mul_cancel₀ hI₁_pos.ne', mul_one]]
  exact hlim.const_mul I₁⁻¹

private lemma gaussian_smooth_norm_le (ν : Measure E) [ν.IsAddHaarMeasure]
    {φ : E → ℝ} {M R₁ : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z, ‖φ z‖ ≤ M)
    (hsupp : ∀ z : E, φ z ≠ 0 → ‖z‖ ≤ R₁) {r : ℝ} (hr : 1 ≤ r) (x : E) :
    let I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν
    ‖(2 * r) ^ ((finrank ℝ E : ℝ) / 2) * I₁⁻¹ *
        ∫ z : E, φ z * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂ν‖ ≤
      2 ^ ((finrank ℝ E : ℝ) / 2) * M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  intro I₁
  have hI₁_pos : 0 < I₁ := integral_exp_neg_norm_sq_pos ν
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hconst_nn : 0 ≤ (2 * r) ^ ((finrank ℝ E : ℝ) / 2) * I₁⁻¹ := by positivity
  have hint_le : ‖∫ z : E, φ z * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂ν‖ ≤
      ∫ z : E, M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) *
        Real.exp (-r * ‖x - z‖ ^ 2) ∂ν := by
    refine norm_integral_le_of_norm_le
      ((((integrable_exp_neg_mul_norm_sq ν hr_pos).comp_sub_left x).const_mul
        (M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2))).congr
        (.of_forall fun z ↦ by simp [neg_mul])) (.of_forall fun z ↦ ?_)
    by_cases hφ0 : φ z = 0
    · simp only [hφ0, zero_mul, norm_zero]; positivity
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (hM z) (exp_neg_two_mul_norm_sub_sq_le hr (hsupp z hφ0))
        (Real.exp_pos _).le hM0).trans_eq (by ring)
  have heval : ∫ z : E, Real.exp (-r * ‖x - z‖ ^ 2) ∂ν = r ^ (-(finrank ℝ E : ℝ) / 2) * I₁ := by
    rw [show (fun z : E ↦ Real.exp (-r * ‖x - z‖ ^ 2)) = fun z ↦ Real.exp (-r * ‖z - x‖ ^ 2) from
      funext fun z ↦ by rw [norm_sub_rev], integral_exp_neg_mul_norm_sub_sq ν hr_pos x]
  have hpow_mul : (2 * r) ^ ((finrank ℝ E : ℝ) / 2) * r ^ (-(finrank ℝ E : ℝ) / 2) =
      2 ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [Real.mul_rpow zero_le_two hr_pos.le, mul_assoc, ← Real.rpow_add hr_pos,
      show (finrank ℝ E : ℝ) / 2 + -(finrank ℝ E : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  calc _ = (2 * r) ^ ((finrank ℝ E : ℝ) / 2) * I₁⁻¹ *
          ‖∫ z : E, φ z * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂ν‖ := by
        rw [norm_mul, Real.norm_of_nonneg hconst_nn]
    _ ≤ _ := mul_le_mul_of_nonneg_left hint_le hconst_nn
    _ = ((2 * r) ^ ((finrank ℝ E : ℝ) / 2) * r ^ (-(finrank ℝ E : ℝ) / 2)) * (I₁⁻¹ * I₁) *
          (M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
        rw [integral_const_mul, heval]; ring
    _ = _ := by rw [hpow_mul, inv_mul_cancel₀ hI₁_pos.ne', mul_one]; ring

private lemma ae_eq_zero_of_gaussian_conv_zero_seq {ν : Measure E} [ν.IsAddHaarMeasure]
    {μ : ℝ} (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) {t : ℕ → ℝ} (ht : ∀ n : ℕ, (n + 1 : ℝ) ≤ t n)
    (hconv : ∀ n z, ∫ x : E, f x * Real.exp (-2 * t n * ‖x - z‖ ^ 2) ∂ν = 0) : f =ᵐ[ν] 0 := by
  set I₁ : ℝ := ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν; set N : ℝ := (finrank ℝ E : ℝ)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrable (one_le_rieszSelfExponent hμ₀.le hμN)) fun φ hφ_diff hφ_supp ↦ ?_
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_diff.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (φ 0)).trans (hM 0)
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : E)
  set R₁ : ℝ := max R 0
  have hsupp_sub : ∀ z : E, φ z ≠ 0 → ‖z‖ ≤ R₁ := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR (subset_tsupport φ hz))).trans (le_max_left R 0)
  have ht_ge_one : ∀ n : ℕ, 1 ≤ t n := fun n ↦
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (ht n)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ zero_lt_one.trans_le (ht_ge_one n)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf_gauss : Integrable (fun x : E ↦ |f x| * Real.exp (-‖x‖ ^ 2 / 2)) ν := by
    simpa only [show ∀ x : E, -(1 / 2 : ℝ) * ‖x‖ ^ 2 = -‖x‖ ^ 2 / 2 from fun x ↦ by ring] using
      integrable_abs_mul_exp_neg_mul_norm_sq hμ₀ hμN hf (by norm_num : (0 : ℝ) < 1 / 2)
  set G : ℕ → E → ℝ := fun n x ↦
    (2 * t n) ^ (N / 2) * I₁⁻¹ * ∫ z : E, φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2) ∂ν
  have h1 : Integrable φ ν := hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp
  have hzero_n : ∀ n : ℕ, ∫ x : E, f x * G n x ∂ν = 0 := fun n ↦ by
    have hjoint : Integrable
        (fun p : E × E ↦ f p.1 * φ p.2 * Real.exp (-2 * t n * ‖p.1 - p.2‖ ^ 2)) (ν.prod ν) := by
      refine (hf_gauss.mul_prod (h1.norm.const_mul (Real.exp (R₁ ^ 2)))).mono'
        ((hf.aestronglyMeasurable.comp_fst.mul
          (hφ_diff.continuous.aestronglyMeasurable.comp_snd)).mul (by fun_prop))
        (.of_forall fun p ↦ ?_)
      by_cases hφ0 : φ p.2 = 0
      · simp only [hφ0, mul_zero, zero_mul, norm_zero]; positivity
      · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-2 * t n * ‖p.1 - p.2‖ ^ 2) ≤
            Real.exp (R₁ ^ 2) * Real.exp (-‖p.1‖ ^ 2 / 2) :=
          (exp_neg_two_mul_norm_sub_sq_le (ht_ge_one n) (hsupp_sub p.2 hφ0)).trans
            (mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (by nlinarith [ht_pos n, sq_nonneg ‖p.1 - p.2‖])))
        exact (mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
          (by ring)
    have hLHS : ∫ x : E, f x * G n x ∂ν = (2 * t n) ^ (N / 2) * I₁⁻¹ *
        ∫ x : E, ∫ z : E, f x * φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2) ∂ν ∂ν := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [G]; rw [mul_left_comm (f x), ← integral_const_mul]
      congr 1; exact integral_congr_ae (.of_forall fun z ↦ by ring)
    have hRHS : ∫ z : E, ∫ x : E, f x * φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2) ∂ν ∂ν = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_); dsimp only
      rw [show (fun x : E ↦ f x * φ z * Real.exp (-2 * t n * ‖x - z‖ ^ 2)) =
          fun x : E ↦ φ z * (f x * Real.exp (-2 * t n * ‖x - z‖ ^ 2)) from funext fun x ↦ by ring,
        integral_const_mul, hconv n z, mul_zero]; rfl
    rw [hLHS, (integral_prod _ hjoint).symm.trans (integral_prod_symm _ hjoint), hRHS, mul_zero]
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x : E ↦ f x * G n x) ν := fun n ↦ by
    have hcont : Continuous (G n) := continuous_const.mul (continuous_of_dominated
      (bound := fun z : E ↦ ‖φ z‖)
      (fun x ↦ hφ_diff.continuous.aestronglyMeasurable.mul (by fun_prop))
      (fun x ↦ .of_forall fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [ht_pos n, sq_nonneg ‖x - z‖])))
      h1.norm (.of_forall fun z ↦ by fun_prop))
    exact hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hdom_x : Integrable (fun x : E ↦
      |f x| * (2 ^ (N / 2) * M * Real.exp (R₁ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2))) ν :=
    (hf_gauss.const_mul (2 ^ (N / 2) * M * Real.exp (R₁ ^ 2))).congr (.of_forall fun x ↦ by ring)
  have hlim : Tendsto (fun n ↦ ∫ x : E, f x * G n x ∂ν) atTop (𝓝 (∫ x : E, f x * φ x ∂ν)) :=
    tendsto_integral_of_dominated_convergence _ hG_meas hdom_x
      (fun n ↦ .of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (gaussian_smooth_norm_le ν hM0 hM hsupp_sub (ht_ge_one n) x) (abs_nonneg _))
      (.of_forall fun x ↦
        (gaussian_smooth_tendsto ν hφ_diff.continuous hφ_supp ht_pos ht_top x).const_mul (f x))
  simpa only [smul_eq_mul, mul_comm (φ _)] using
    tendsto_nhds_unique hlim (by simp_rw [hzero_n]; exact tendsto_const_nhds)

/-- **Positive semidefiniteness of Riesz energy.**
On a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E` with
Borel additive Haar measure `ν`, for `0 ≤ μ < N` and `f ∈ L^{2N / (2N - μ)}(E, ν)`,
`0 ≤ ∬ f(x) f(y) ‖x - y‖ ^ (-μ) d(ν × ν)(x, y)`. -/
theorem integral_riesz_self_nonneg {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) :
    0 ≤ ∫ z : E × E, f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (by exact_mod_cast hμ₀.trans_lt hμN)
  rcases hμ₀.eq_or_lt with rfl | hμpos
  · simp only [neg_zero, Real.rpow_zero, mul_one]
    rw [integral_prod_mul f f, ← sq]; exact sq_nonneg _
  · obtain ⟨_, hid⟩ := riesz_self_laplace_gaussian_identity hμpos hμN hf
    have hpref : 0 < Real.Gamma (μ / 2) * ∫ w : E, Real.exp (-‖w‖ ^ 2) ∂ν :=
      mul_pos (Real.Gamma_pos_of_pos (half_pos hμpos)) (integral_exp_neg_norm_sq_pos ν)
    have hrhs : 0 ≤ ∫ p : ℝ × E,
        p.1 ^ (μ / 2 - 1) * (4 * p.1) ^ ((finrank ℝ E : ℝ) / 2) *
          (∫ x : E, f x * Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2) ∂ν) ^ 2
          ∂((volume.restrict (Ioi (0 : ℝ))).prod ν) :=
      integral_nonneg_of_ae <|
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).mono fun p hp ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hp) _)
            (Real.rpow_nonneg (mul_nonneg zero_le_four (le_of_lt hp)) _)) (sq_nonneg _)
    nlinarith

/-- **Injectivity / strict positivity of Riesz energy.**
For `0 < μ < finrank ℝ E` and `f ∈ L^{2N / (2N - μ)}(E, ν)`, if the Riesz self-energy vanishes,
then `f = 0` `ν`-almost everywhere. -/
theorem ae_eq_zero_of_integral_riesz_self_eq_zero {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν)
    (hzero : ∫ z : E × E, f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) = 0) :
    f =ᵐ[ν] 0 := by
  obtain ⟨hG_int, hid⟩ := riesz_self_laplace_gaussian_identity hμ₀ hμN hf
  rw [hzero, mul_zero] at hid
  set τ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hG_nn : 0 ≤ᵐ[τ.prod ν] fun p : ℝ × E ↦
      p.1 ^ (μ / 2 - 1) * (4 * p.1) ^ ((finrank ℝ E : ℝ) / 2) *
        (∫ x : E, f x * Real.exp (-2 * p.1 * ‖x - p.2‖ ^ 2) ∂ν) ^ 2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).mono fun p hp ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hp) _)
        (Real.rpow_nonneg (mul_nonneg zero_le_four (le_of_lt hp)) _)) (sq_nonneg _)
  have hG_zero := (integral_eq_zero_iff_of_nonneg_ae hG_nn hG_int).mp hid.symm
  have hae_t : ∀ᵐ t ∂τ, ∀ z : E, ∫ x : E, f x * Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂ν = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, Measure.ae_ae_of_ae_prod hG_zero]
      with t ht htz
    have htpos : 0 < t := ht
    have hcoeff : t ^ (μ / 2 - 1) * (4 * t) ^ ((finrank ℝ E : ℝ) / 2) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos htpos _).ne'
        (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hconv_ae : (fun z : E ↦ ∫ x : E, f x * Real.exp (-2 * t * ‖x - z‖ ^ 2) ∂ν) =ᵐ[ν] 0 :=
      htz.mono fun z hz ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hcoeff)
    exact fun z ↦ congrFun
      (Measure.eq_of_ae_eq hconv_ae (continuous_gaussian_conv hμ₀ hμN hf htpos) continuous_const) z
  have hex : ∀ n : ℕ, ∃ r : ℝ, (n + 1 : ℝ) ≤ r ∧
      ∀ z : E, ∫ x : E, f x * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂ν = 0 := fun n ↦ by
    have hpos_meas : τ (Ioi (n + 1 : ℝ)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi,
        Set.inter_eq_left.mpr (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ n + 1)), Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    by_contra hall
    exact hpos_meas (measure_mono_null (t := {r : ℝ | ¬ ∀ z : E,
        ∫ x : E, f x * Real.exp (-2 * r * ‖x - z‖ ^ 2) ∂ν = 0})
      (fun r hr hfor ↦ hall ⟨r, le_of_lt hr, hfor⟩) (ae_iff.mp hae_t))
  choose t ht_ge hconv using hex
  exact ae_eq_zero_of_gaussian_conv_zero_seq hμ₀ hμN hf ht_ge hconv

/-- For `0 < μ < finrank ℝ E` and `f ∈ L^{2N / (2N - μ)}(E, ν)`, the Riesz self-energy vanishes if
and only if `f = 0` `ν`-almost everywhere. -/
theorem integral_riesz_self_eq_zero_iff {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) :
    ∫ z : E × E, f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) = 0 ↔ f =ᵐ[ν] 0 :=
  ⟨ae_eq_zero_of_integral_riesz_self_eq_zero hμ₀ hμN hf, fun h0 ↦
    integral_eq_zero_of_ae <| (Measure.quasiMeasurePreserving_fst.ae h0).mono fun _ hz ↦ by
      simp [hz]⟩

/-- **Strict positivity characterization of Riesz energy.**
For `0 < μ < finrank ℝ E` and `f ∈ L^{2N / (2N - μ)}(E, ν)`,
`0 < ∬ f(x) f(y) ‖x - y‖ ^ (-μ) d(ν × ν)(x, y) ↔ ¬ (f =ᵐ[ν] 0)`. -/
theorem integral_riesz_self_pos_iff {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f (rieszSelfExponent E μ) ν) :
    0 < ∫ z : E × E, f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) ↔ ¬ (f =ᵐ[ν] 0) := by
  rw [← integral_riesz_self_eq_zero_iff hμ₀ hμN hf]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (integral_riesz_self_nonneg hμ₀.le hμN hf)
    (Ne.symm h)⟩

end RieszPositivity

/-! ### 4. Difference-of-squares corollary and witnesses -/

section DifferenceOfSquares

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- If `ψ, φ ∈ L^{4N / (2N - μ)}(E, ν)` with `0 ≤ μ < finrank ℝ E`, then `x ↦ (ψ x) ^ 2 - (φ x) ^ 2`
belongs to `L^{2N / (2N - μ)}(E, ν)`. -/
theorem memLp_sq_sub_sq_rieszSelfExponent {ν : Measure E} {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    MemLp (fun x : E ↦ (ψ x) ^ 2 - (φ x) ^ 2) (rieszSelfExponent E μ) ν := by
  set q : ℝ≥0∞ := rieszSelfExponent E μ
  have hq0 : q ≠ 0 := rieszSelfExponent_ne_zero hμ₀ hμN
  have hqt : q ≠ ∞ := rieszSelfExponent_ne_top
  have hsq : ∀ {u : E → ℝ}, MemLp u (bilinearRieszExp E μ) ν →
      MemLp (fun x : E ↦ (u x) ^ 2) q ν := fun {u} hu ↦ by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ (u x) ^ 2) ν := hu.aestronglyMeasurable.pow 2
    rw [memLp_iff_eLpNorm_of_ne_zero hq0,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqt hmeas]
    have heq : ∫⁻ x, ‖(u x) ^ 2‖ₑ ^ q.toReal ∂ν = ∫⁻ x, ‖u x‖ₑ ^ (2 * q).toReal ∂ν :=
      lintegral_congr fun x ↦ by
        rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.toReal_mul]
        norm_num
    rw [heq, ← eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (mul_ne_zero two_ne_zero hq0)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hqt) hu.aestronglyMeasurable,
      two_mul_rieszSelfExponent μ]
    exact hu.eLpNorm_lt_top
  exact (hsq hψ).sub (hsq hφ)

/-- Integrability of the difference-of-squares Riesz energy integrand for
`ψ, φ ∈ L^{4N / (2N - μ)}(E, ν)`. -/
theorem integrable_riesz_sq_sub_sq [FiniteDimensional ℝ E] [BorelSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E)
    {ψ φ : E → ℝ} (hψ : MemLp ψ (bilinearRieszExp E μ) ν)
    (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    Integrable (fun z : E × E ↦
      ((ψ z.1) ^ 2 - (φ z.1) ^ 2) * ((ψ z.2) ^ 2 - (φ z.2) ^ 2) * ‖z.1 - z.2‖ ^ (-μ))
      (ν.prod ν) :=
  integrable_riesz_self hμ₀ hμN (memLp_sq_sub_sq_rieszSelfExponent hμ₀ hμN hψ hφ)

end DifferenceOfSquares

section DifferenceOfSquaresPositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive semidefiniteness of the Riesz self-energy of `ψ ^ 2 - φ ^ 2` for `0 ≤ μ < finrank ℝ E`
and `ψ, φ ∈ L^{4N / (2N - μ)}(E, ν)`. -/
theorem integral_riesz_sq_sub_sq_nonneg {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 ≤ μ) (hμN : μ < finrank ℝ E) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    0 ≤ ∫ z : E × E,
      ((ψ z.1) ^ 2 - (φ z.1) ^ 2) * ((ψ z.2) ^ 2 - (φ z.2) ^ 2) * ‖z.1 - z.2‖ ^ (-μ) ∂(ν.prod ν) :=
  integral_riesz_self_nonneg hμ₀ hμN (memLp_sq_sub_sq_rieszSelfExponent hμ₀ hμN hψ hφ)

/-- For `0 < μ < finrank ℝ E` and `ψ, φ ∈ L^{4N / (2N - μ)}(E, ν)`, the Riesz self-energy of
`ψ ^ 2 - φ ^ 2` vanishes if and only if `(ψ ·) ^ 2 = (φ ·) ^ 2` `ν`-almost everywhere. -/
theorem integral_riesz_sq_sub_sq_eq_zero_iff {ν : Measure E} [ν.IsAddHaarMeasure] {μ : ℝ}
    (hμ₀ : 0 < μ) (hμN : μ < finrank ℝ E) {ψ φ : E → ℝ}
    (hψ : MemLp ψ (bilinearRieszExp E μ) ν) (hφ : MemLp φ (bilinearRieszExp E μ) ν) :
    (∫ z : E × E, ((ψ z.1) ^ 2 - (φ z.1) ^ 2) * ((ψ z.2) ^ 2 - (φ z.2) ^ 2) * ‖z.1 - z.2‖ ^ (-μ)
      ∂(ν.prod ν) = 0) ↔ (fun x : E ↦ (ψ x) ^ 2) =ᵐ[ν] fun x : E ↦ (φ x) ^ 2 := by
  rw [integral_riesz_self_eq_zero_iff hμ₀ hμN (memLp_sq_sub_sq_rieszSelfExponent hμ₀.le hμN hψ hφ)]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mp hx, fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mpr hx⟩

end DifferenceOfSquaresPositivity

section Witnesses

/-- Positive Riesz self-energy witness at `μ = 1 / 2` on `(ℝ, volume)`: the indicator
`f = 1_{(0, 1)}` belongs to `L^{4 / 3}(volume)` and has strictly positive Riesz self-energy. -/
theorem integral_riesz_self_pos_witness_half :
    let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator 1
    MemLp f (rieszSelfExponent ℝ (1 / 2)) volume ∧
      0 < ∫ z : ℝ × ℝ, f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-(1 / 2 : ℝ)) ∂(volume.prod volume) := by
  intro f
  have hf : MemLp f (rieszSelfExponent ℝ (1 / 2)) volume :=
    memLp_indicator_const _ measurableSet_Ioo.nullMeasurableSet 1 (Or.inr measure_Ioo_lt_top.ne)
  refine ⟨hf, (integral_riesz_self_pos_iff (by norm_num) (by norm_num) hf).mpr fun h0 ↦
    (by rw [Real.volume_Ioo]; norm_num : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) ≠ 0)
      (measure_mono_null (t := {x : ℝ | f x ≠ 0}) (fun x hx ↦ by
        change (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x ≠ 0; rw [indicator_of_mem hx]; norm_num)
        (ae_iff.mp h0))⟩

/-- Sharpness witness showing strict positivity fails at `μ = 0` on `(ℝ, volume)`:
`f = 1_{(0, 1)} - 1_{(1, 2)}` belongs to `L¹(volume)`, is not a.e. zero, yet has zero `μ = 0`
Riesz self-energy because `∫ f = 0`. -/
theorem integral_riesz_self_zero_eq_zero_witness :
    let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator 1 - (Ioo (1 : ℝ) 2).indicator 1
    MemLp f (rieszSelfExponent ℝ 0) volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      ∫ z : ℝ × ℝ, f z.1 * f z.2 * ‖z.1 - z.2‖ ^ (-(0 : ℝ)) ∂(volume.prod volume) = 0 := by
  intro f
  refine ⟨(memLp_indicator_const _ measurableSet_Ioo.nullMeasurableSet 1
      (Or.inr measure_Ioo_lt_top.ne)).sub
    (memLp_indicator_const _ measurableSet_Ioo.nullMeasurableSet 1
      (Or.inr measure_Ioo_lt_top.ne)), fun h0 ↦
    (by rw [Real.volume_Ioo]; norm_num : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) ≠ 0)
      (measure_mono_null (t := {x : ℝ | f x ≠ 0}) (fun x hx ↦ by
        have hn : x ∉ Ioo (1 : ℝ) 2 := fun h ↦ by linarith [h.1, hx.2]
        change (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x - (Ioo (1 : ℝ) 2).indicator 1 x ≠ 0
        rw [indicator_of_mem hx, indicator_of_notMem hn]; norm_num) (ae_iff.mp h0)), ?_⟩
  simp only [neg_zero, Real.rpow_zero, mul_one]; rw [integral_prod_mul f f]
  rw [show ∫ x : ℝ, f x = 0 by
    change ∫ x : ℝ, ((Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) x -
      (Ioo (1 : ℝ) 2).indicator (fun _ : ℝ ↦ (1 : ℝ)) x) = 0
    rw [integral_sub ((integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator
        measurableSet_Ioo)
      ((integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo),
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real_def, Measure.real_def, Real.volume_Ioo, Real.volume_Ioo]; norm_num, mul_zero]

end Witnesses

end MeasureTheory
